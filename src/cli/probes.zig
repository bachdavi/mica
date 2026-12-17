//! Source explanations use independent output projections in the declaration's
//! lexical module. A missing read must not suppress its sibling's evidence.
const std = @import("std");
const Ast = @import("../language/Ast.zig");
const query = @import("../query.zig");
const saved_names = @import("../diagnostics/saved_names.zig");
const diagnostic = @import("../diagnostics/source.zig");
const Relation = @import("../storage/Relation.zig");
const DatabaseFile = @import("../storage/DatabaseFile.zig");
const Results = @import("../storage/run_results.zig").Results;
const navigation = @import("explain.zig");
const Report = navigation.Report;
const max_nodes = navigation.max_nodes;
const Text = []const u8;
const Id = Ast.Node.Index;
const fmt = std.fmt.allocPrint;
const Allocator = std.mem.Allocator;

const Probe = struct {
    depth: u8,
    label: Text,
    body: Text,
    /// Offset of the verbatim target inside this projection, if present.
    target_offset: ?usize = null,
    rows: bool = false,
    priority: enum { magnitude, minimum, maximum, witness, counterexample } = .magnitude,
};
const Plan = struct {
    a: Allocator,
    depth: u8,
    limit: usize,
    probes: std.ArrayList(Probe) = .empty,
    locals: Text = "",
    parameters: []const Text = &.{},
    outer_domains: Text = "",
    parameter_bytes: usize = 0,
    prefix: Text = "",
    at: usize,
    target: Text,
    expression_start: usize,
    expression_len: usize,
    truncated: bool = false,

    fn add(p: *Plan, depth: u8, label: Text, expression: Text) !void {
        if (depth > p.depth) return;
        if (p.probes.items.len >= max_nodes) {
            p.truncated = true;
            return;
        }
        const body = try fmt(p.a, "{s} result: {s}", .{ p.locals, expression });
        try p.probes.append(p.a, .{ .depth = depth, .label = label, .body = body, .target_offset = if (depth == 0) body.len - expression.len else null });
    }

    fn operand(p: *Plan, t: *const Ast, id: Id, depth: u8) !void {
        const text = t.getNodeSource(id);
        try p.add(depth, text, text);
        try p.expand(t, id, depth + 1);
    }

    fn expand(p: *Plan, t: *const Ast, root: Id, depth: u8) error{ OutOfMemory, WriteFailed }!void {
        if (depth > p.depth or p.probes.items.len >= max_nodes) return;
        var id = root;
        while (t.nodeTag(id) == .grouped or t.nodeTag(id) == .is_true) id = t.nodeData(id).node;
        const node = t.node(id);
        switch (node.tag) {
            .block => {
                const b = node.data.block;
                const outer = p.locals;
                defer p.locals = outer;
                p.locals = try std.mem.concat(p.a, u8, &.{ outer, t.source[t.tokenStart(node.main_token)..t.tokenStart(t.firstToken(b.body))] });
                try p.expand(t, b.body, depth);
            },
            .add, .logical_and, .logical_or => {
                // Display a long sum as named components instead of partial sums.
                var children: [max_nodes]Id = undefined;
                var start = p.limit;
                var left = id;
                while (start > 1 and t.nodeTag(left) == node.tag) {
                    const pair = t.nodeData(left).node_and_node;
                    start -= 1;
                    children[start] = pair[1];
                    left = pair[0];
                }
                if (p.limit == 1) {
                    p.truncated = true;
                    left = node.data.node_and_node[0];
                }
                try p.operand(t, left, depth);
                for (children[start..p.limit]) |child| try p.operand(t, child, depth);
            },
            .subtract, .multiply, .divide, .remainder, .equal, .not_equal, .less, .less_equal, .greater, .greater_equal, .field_default => {
                for (node.data.node_and_node) |child| try p.operand(t, child, depth);
            },
            .logical_not, .negate => try p.operand(t, node.data.node, depth),
            .conditional => {
                const test_id = node.data.conditional.condition;
                try p.add(depth, "condition", t.getNodeSource(test_id));
            },
            .reducer => {
                const red = node.data.reducer;
                if (red.iteration == 0 or red.variables == 0 or (red.value != 0 and t.nodeTag(red.value) == .reducer_arguments)) return;
                const vars = t.listItems(red.variables) orelse return;
                if (vars.len == 0) return;
                var keys: std.Io.Writer.Allocating = .init(p.a);
                for (vars, 0..) |v, i| try keys.writer.print("key{d}: {s}, ", .{ i, t.tokenSlice(t.nodeMainToken(v)) });
                const end = if (red.default != 0 and t.firstToken(red.default) < red.end) t.firstToken(red.default) - 1 else red.end;
                var binder = t.source[t.tokenStart(red.iteration)..t.tokenStart(end)];
                var locals = p.locals;
                if (red.filter) |where| {
                    // Output locals are scoped *inside* the projection, after
                    // `where`. Bind outer keys used by the filter as singleton
                    // domains instead so the filter sees the same values.
                    for (where + 1..end) |token| {
                        if (query.indexOf(p.parameters, t.tokenSlice(@intCast(token))) == null) continue;
                        binder = try fmt(p.a, "for {s}{s}", .{ p.outer_domains, t.source[t.tokenStart(red.iteration + 1)..t.tokenStart(end)] });
                        locals = locals[p.parameter_bytes..];
                        break;
                    }
                }
                const agg = try t.aggregateName(p.a, id);
                const value = if (red.value == 0) "1" else t.getNodeSource(red.value);
                try p.probes.append(p.a, .{ .depth = depth, .label = "aggregate bindings", .rows = true, .body = try fmt(p.a, "{s} {{ {s}{s} contribution: {s} }}", .{ binder, locals, keys.written(), value }), .priority = if (std.mem.endsWith(u8, agg, "min")) .minimum else if (std.mem.endsWith(u8, agg, "max")) .maximum else .magnitude });
            },
            .exists, .forall => {
                const q = t.fullQuantifier(id).?;
                const rel = q.relation orelse return;
                if (q.variables.len != 1 or q.filter != null) return;
                const key = t.getNodeSource(q.variables[0]);
                const body = if (t.nodeTag(q.body) == .grouped) t.nodeData(q.body).node else q.body;
                try p.probes.append(p.a, .{ .depth = depth, .label = "candidates", .rows = true, .body = try fmt(p.a, "for {s} in {s} {{ {s} candidate: {s}, holds: {s} }}", .{ key, t.getNodeSource(rel), p.locals, key, t.getNodeSource(body) }), .priority = if (node.tag == .exists) .witness else .counterexample });
            },
            else => {},
        }
    }

    fn domain(p: *Plan, t: *const Ast, id: Id, depth: u8) error{ OutOfMemory, WriteFailed }!void {
        if (depth > p.depth or p.probes.items.len >= max_nodes) return;
        if (t.nodeTag(id) == .logical_and) {
            for (t.nodeData(id).node_and_node) |child| try p.domain(t, child, depth);
        } else if (t.fullMembership(id)) |membership| {
            var expr: std.Io.Writer.Allocating = .init(p.a);
            if (membership.arguments.len > 1) try expr.writer.writeByte('(');
            for (membership.arguments, 0..) |arg, i| {
                if (i != 0) try expr.writer.writeAll(", ");
                try expr.writer.writeAll(t.getNodeSource(arg));
            }
            if (membership.arguments.len > 1) try expr.writer.writeByte(')');
            try expr.writer.print(" in {s}", .{t.getNodeSource(membership.name)});
            try p.add(depth, expr.written(), expr.written());
        }
    }

    fn definition(p: *Plan, t: *const Ast, decl: saved_names.Decl, args: []const Text, multiple: bool) !void {
        const d = t.fullDefinition(decl.id).?;
        p.at = t.tokenStart(t.nodeMainToken(decl.id));
        p.prefix = decl.prefix;
        var locals: std.Io.Writer.Allocating = .init(p.a);
        if (d.kind == .require_decl) {
            var body = d.body orelse return;
            var i: usize = 0;
            while (t.fullQuantifier(body)) |q| {
                if (t.nodeTag(body) != .forall) break;
                for (q.variables) |v| {
                    if (i >= args.len) return;
                    try locals.writer.print("let {s} = {s}; ", .{ t.getNodeSource(v), args[i] });
                    i += 1;
                }
                p.locals = locals.written();
                if (q.relation != null) try p.domain(t, body, 1);
                if (q.filter) |filter| try p.add(1, "filter", t.getNodeSource(filter));
                body = q.body;
            }
            return;
        }
        if (args.len > d.parameters.len) return;
        const names = try p.a.alloc(Text, args.len);
        var outer: std.Io.Writer.Allocating = .init(p.a);
        for (args, d.parameters[0..args.len], names) |value, param, *slot| {
            const input = if (t.nodeTag(param) == .key_binding) t.nodeData(param).node else param;
            const name = t.tokenSlice(t.nodeMainToken(input));
            slot.* = name;
            try outer.writer.print("{s} in {{ {s} for micaOnce in 0..1 }}, ", .{ name, value });
            if (t.nodeTag(input) == .typed_binding) {
                try locals.writer.print("let {s}: {s} = {s}; ", .{ name, t.getNodeSource(t.nodeData(input).binding.value), value });
            } else try locals.writer.print("let {s} = {s}; ", .{ name, value });
        }
        p.locals = locals.written();
        p.parameters = names;
        p.outer_domains = outer.written();
        p.parameter_bytes = p.locals.len;
        if (d.domain_checks[0] != 0) try p.domain(t, t.fullQuantifier(d.domain_checks[0]).?.filter.?, 1);
        const body = d.body orelse return;
        if (t.nodeTag(body) == .objective_value) return p.expand(t, t.nodeData(body).reducer.value, 1);
        if (d.kind == .choose_decl) return p.domain(t, body, 1);
        if (t.nodeTag(body) == .equal and (t.tokenTag(t.nodeMainToken(decl.id)) == .keyword_let or t.tokenTag(t.nodeMainToken(body)) == .arrow or
            (d.parameters.len == args.len + 1 and t.nodeTag(d.parameters[args.len]) == .typed_binding and
                std.mem.eql(u8, t.tokenSlice(t.nodeMainToken(d.parameters[args.len])), t.getNodeSource(t.nodeData(body).node_and_node[0])))))
        {
            try p.expand(t, t.nodeData(body).node_and_node[1], 1);
        } else if (d.kind == .definition and d.parameters.len == args.len and t.nodeTag(body) != .rows) {
            if (multiple) try p.add(1, try fmt(p.a, "rule {s}", .{t.getNodeSource(body)}), t.getNodeSource(body));
            try p.expand(t, body, if (multiple) 2 else 1);
        }
    }
};

const Sink = struct {
    report: *Report,
    list: []const Probe,
    next: usize = 0,
    absent: bool = false,
    fn accept(context: *anyopaque, output: query.Output, relation: *const Relation) !void {
        const self: *@This() = @ptrCast(@alignCast(context));
        const report = self.report;
        const probe = self.list[self.next];
        self.next += 1;
        const n = relation.row_count;
        if (probe.depth == 0) self.absent = n == 0;
        // A formula evaluated outside its declared domain can produce
        // hypothetical terms. They did not contribute to a missing fact.
        if (probe.rows and self.absent) return;
        if (probe.rows) try report.add(.{ .depth = probe.depth, .kind = "rows", .label = probe.label, .count = n });
        if (n == 0 and !probe.rows) return report.add(.{ .depth = probe.depth, .kind = "absent", .label = probe.label });
        var top: navigation.Top = .{ .limit = report.limit() };
        const last = output.columns.len - 1;
        for (0..n) |i| {
            const v = relation.value(i, last);
            const x = v.toF64() orelse 0;
            top.offer(i, switch (probe.priority) {
                .minimum => -x,
                .maximum => x,
                .magnitude => @abs(x),
                .witness => if (v == .bool and v.bool) 1 else 0,
                .counterexample => if (v == .bool and !v.bool) 1 else 0,
            });
        }
        for (top.items[0..top.len]) |entry| {
            const v = relation.value(entry.index, last);
            var detail: std.Io.Writer.Allocating = .init(report.a);
            for (output.columns, 0..) |column, j| {
                if (j == last and v.toF64() != null) break;
                if (j != 0) try detail.writer.writeAll(", ");
                if (probe.rows) try detail.writer.print("{s}: ", .{column});
                switch (relation.value(entry.index, j)) {
                    inline else => |value| try std.json.Stringify.value(value, .{}, &detail.writer),
                }
            }
            try report.add(.{ .depth = probe.depth, .kind = if (probe.rows) "binding" else "value", .label = if (probe.rows) try report.a.dupe(u8, output.columns[last]) else probe.label, .detail = detail.written(), .value = v.toF64() });
        }
        report.omitted = report.omitted or n > top.len;
    }
};

pub fn explain(report: *Report, tree: *const Ast, db: *const DatabaseFile, r: *const Results, text: Text, question: navigation.Target, known: bool) !bool {
    if (tree.errors.items.len != 0) return error.InvalidSavedSource;
    const a = report.a;
    const name = question.name;
    const args = question.args;
    const expression = question.tree;
    const id = question.expression;
    const source = expression.getNodeSource(id);
    const expr = std.mem.cutPrefix(u8, source, "model::") orelse source;
    var plan: Plan = .{
        .a = a,
        .depth = report.options.depth,
        .limit = report.limit(),
        .at = tree.source.len,
        .target = text,
        .expression_start = expression.nodeLocation(id).end - expr.len,
        .expression_len = expr.len,
    };
    const member = if (expression.nodeTag(id) == .range_binding) expression.fullMembership(id) else null;
    const target = if (member) |m| expression.getNodeSource(m.name) else name;
    const matches = if (question.op == null or known) try saved_names.find(a, tree, target, .qualified) else &.{};
    const decl = if (matches.len == 0) null else matches[0];
    if (decl) |d| {
        if (tree.nodeTag(d.id) == .expect_decl and args == null and member == null) {
            // An expectation is a closed predicate in its declaring module.
            // Evaluate it alone, without running the model's other checks.
            const body = tree.nodeData(d.id).definition.body;
            plan.at = tree.tokenStart(tree.nodeMainToken(d.id));
            plan.prefix = d.prefix;
            try plan.add(0, name, tree.getNodeSource(body));
            plan.probes.items[0].target_offset = null;
            return evaluate(report, tree, db, r, plan, report.env.err);
        }
    }
    const domain = if (decl) |d| tree.nodeTag(d.id) == .choose_decl or tree.nodeTag(d.id) == .require_decl else false;
    if (domain and !known and member == null) try report.add(.{ .depth = 0, .kind = "absent", .label = text, .detail = "no grounded instances" });
    if (!known and (!domain or member != null)) {
        try plan.add(0, text, expr);
        if (decl == null) try plan.expand(&expression, id, 1);
    }
    if (decl) |d| {
        const def = tree.nodeData(d.id).definition;
        const parameters = if (def.variables == 0) &.{} else tree.listItems(def.variables).?;
        const keyword = tree.tokenTag(tree.nodeMainToken(d.id));
        // A function has no table to preview. Its signature and body are
        // useful on their own; an actual call uses the expression path.
        if (keyword == .keyword_function and args == null and member == null) {
            try report.add(.{ .depth = 0, .kind = "function", .label = name, .detail = tree.getNodeSource(d.id) });
            return true;
        }
        if (args == null and member == null and !domain and keyword != .keyword_let and (def.variables == 0 or (parameters.len != 0 and !def.scalar_arrow))) {
            var buffer: std.Io.Writer.Allocating = .init(a);
            const ok = try query.evaluate(report.env.gpa, report.env.io, .{ .results = r, .inputs = db }, .{ .model = db.model, .mode = .{ .describe = name } }, &buffer.writer, report.env.err);
            if (ok) try report.add(.{ .depth = 0, .kind = "relation", .label = name, .detail = buffer.written() });
            return ok;
        }
        var keys = args orelse &.{};
        if (args != null and !domain and parameters.len > keys.len + 1 and tree.nodeTag(parameters[0]) == .key_binding and tree.nodeTag(parameters[keys.len]) == .typed_binding) {
            plan.probes.clearRetainingCapacity();
            for (parameters[keys.len..]) |param| {
                if (tree.nodeTag(param) != .typed_binding) continue;
                const field = tree.tokenSlice(tree.nodeMainToken(param));
                try plan.add(0, field, try fmt(a, "{s}.{s}", .{ expr, field }));
            }
        }
        if (member) |m| {
            const inputs = try a.alloc(Text, m.arguments.len);
            for (m.arguments, inputs) |arg, *input| input.* = expression.getNodeSource(arg);
            keys = inputs;
        }
        const wildcard = for (keys) |key| {
            if (std.mem.eql(u8, key, "_")) break true;
        } else false;
        if (plan.depth != 0 and !wildcard and tree.nodeTag(d.id) != .entity_decl and (!domain or keys.len != 0)) {
            for (matches) |rule| {
                if (tree.nodeTag(rule.id) != tree.nodeTag(d.id)) continue;
                plan.locals = "";
                try plan.definition(tree, rule, keys, matches.len > 1);
            }
        }
    }
    report.omitted = report.omitted or plan.truncated;
    if (plan.probes.items.len == 0) return true;
    // Removing a surrounding binder or guard can make an individual probe
    // unsafe, ill-typed, or undefined even when the target is valid. Fall
    // back to the root projections; never report partial evidence as a proof.
    const start = report.nodes.items.len;
    var messages: std.Io.Writer.Allocating = .init(a);
    if (try evaluate(report, tree, db, r, plan, &messages.writer)) {
        try report.env.err.writeAll(messages.written());
        return true;
    }
    report.nodes.shrinkRetainingCapacity(start);
    var roots: usize = 0;
    for (plan.probes.items) |probe| {
        if (probe.depth != 0) break;
        roots += 1;
    }
    if (roots == plan.probes.items.len) {
        try report.env.err.writeAll(messages.written());
        return false;
    }
    plan.probes.shrinkRetainingCapacity(roots);
    plan.at = tree.source.len;
    plan.prefix = "";
    if (roots != 0 and !try evaluate(report, tree, db, r, plan, report.env.err)) return false;
    try report.add(.{ .depth = 1, .kind = "unavailable", .label = "could not evaluate subexpressions independently" });
    return true;
}

/// Root projections copy the question verbatim. Other generated code has
/// no user location: attribute it to the whole target, never to a fake file.
const Locations = struct {
    plan: *const Plan,
    starts: []const usize,

    fn render(context: *const anyopaque, err: *std.Io.Writer, start: usize, end: usize, message: Text, kind: query.ModelDiagnostics.Kind, color: bool) !void {
        const self: *const Locations = @ptrCast(@alignCast(context));
        var lo: usize = 0;
        const plan = self.plan;
        var hi = plan.target.len;
        for (self.starts) |base| {
            if (start >= base and start - base < plan.expression_len) {
                lo = plan.expression_start + (start - base);
                hi = plan.expression_start + @min(end - base, plan.expression_len);
                break;
            }
        }
        switch (kind) {
            .err => try diagnostic.render(err, "explain", plan.target, lo, hi, message, color),
            .note => try diagnostic.renderNote(err, "explain", plan.target, lo, hi, message, color),
            .warning => try diagnostic.renderWarning(err, "explain", plan.target, lo, hi, message, color),
        }
    }
};

fn evaluate(report: *Report, tree: *const Ast, db: *const DatabaseFile, r: *const Results, plan: Plan, err: *std.Io.Writer) !bool {
    const a = report.a;
    var injected: std.Io.Writer.Allocating = .init(a);
    const names = try a.alloc(Text, plan.probes.items.len);
    const prefix = try query.freshName(a, tree.source, "micaProbe");
    var starts: std.ArrayList(usize) = .empty;
    try starts.ensureTotalCapacity(a, names.len);
    for (plan.probes.items, names, 0..) |probe, *title, i| {
        const local = try fmt(a, "{s}{d}", .{ prefix, i });
        title.* = try fmt(a, "{s}{s}", .{ plan.prefix, local });
        try injected.writer.print("\noutput {s} {{ ", .{local});
        if (probe.target_offset) |offset| starts.appendAssumeCapacity(plan.at + injected.written().len + offset);
        try injected.writer.print("{s} }}\n", .{probe.body});
    }
    const locations: Locations = .{ .plan = &plan, .starts = starts.items };
    const model = try std.mem.concatWithSentinel(a, u8, &.{ tree.source[0..plan.at], injected.written(), tree.source[plan.at..] }, 0);
    var sink: Sink = .{ .report = report, .list = plan.probes.items };
    var undefined_count: u64 = 0;
    const ok = try query.evaluate(report.env.gpa, report.env.io, .{ .results = r, .inputs = db }, .{
        .model = model,
        .color = report.env.color,
        .model_diagnostics = .{ .context = &locations, .render = Locations.render },
        .mode = .outputs,
        .probe_outputs = names,
        .undefined_count = &undefined_count,
        .relation_sink = .{ .context = &sink, .accept = Sink.accept },
    }, report.env.out, err);
    if (undefined_count == 0) return ok;
    // When several probes ran, a failing operand may be in a branch that
    // the target never evaluated. Retry the root alone before attributing it.
    if (names.len != 1 or plan.probes.items[0].depth != 0) return false;
    report.nodes.shrinkRetainingCapacity(report.start);
    try report.add(.{ .depth = 0, .kind = "undefined", .label = plan.probes.items[0].label, .count = std.math.cast(usize, undefined_count), .detail = "operations without a result" });
    return true;
}
