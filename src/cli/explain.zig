//! Saved-run navigation. Session indexes borrow the run; everything used to
//! answer a single question dies with that question's scratch arena.
const std = @import("std");
const Env = @import("Env.zig");
const Repl = @import("Repl.zig");
const Options = @import("commands.zig").Command.Explain;
const DatabaseFile = @import("../storage/DatabaseFile.zig");
const results = @import("../storage/run_results.zig");
const affine_cache = @import("../storage/affine_cache.zig");
const Relation = @import("../storage/Relation.zig");
const execute = @import("../pipeline/execute.zig");
const solve = @import("../solver/solve.zig");
const Conflict = @import("../solver/Conflict.zig");
const query = @import("../query.zig");
const text_table = @import("../text_table.zig");
const Model = @import("../solver/Model.zig");
const Solver = @import("../solver/Solver.zig");
const verify = @import("../solver/verify.zig");
const backend = @import("../solver/backend.zig");
const Ast = @import("../language/Ast.zig");
const diagnostic = @import("../diagnostics/source.zig");
const Value = @import("../types.zig").Value;
const probes = @import("probes.zig");
const Allocator = std.mem.Allocator;
const Text = []const u8;
const fmt = std.fmt.allocPrint;
const eql = std.mem.eql;
pub const max_nodes = Options.max_nodes;

pub fn command(env: *const Env, options: Options, db: *const DatabaseFile, earlier: ?*const DatabaseFile) !u8 {
    var loaded = try results.fromSnapshot(env.gpa, db);
    defer loaded.deinit();
    var before = if (earlier) |base| try results.fromSnapshot(env.gpa, base) else null;
    defer if (before) |*b| b.deinit();
    var session: Session = .{ .db = db, .r = &loaded.results };
    var baseline: Session = if (earlier) |base| .{ .db = base, .r = &before.?.results } else undefined;
    var buffer: [16384]u8 = undefined;
    var stdin = std.Io.File.stdin().reader(env.io, &buffer);
    const input = env.input orelse &stdin.interface;
    const prompt = options.target == null and env.input == null and !options.jsonl and (std.Io.File.stdin().isTty(env.io) catch false);
    const stream = options.jsonl and options.target == null;
    var repl: ?Repl = null;
    const color_source = env.color and !env.plain_terminal and !options.jsonl and (std.Io.File.stdout().supportsAnsiEscapeCodes(env.io) catch false);
    if (prompt and Repl.enabled(env)) {
        session.source = try Ast.parse(env.arena, db.model);
        repl = try Repl.init(env, &session.source.?);
    }
    while (true) {
        var scratch = std.heap.ArenaAllocator.init(env.gpa);
        defer scratch.deinit();
        const target = options.target orelse blk: {
            if (repl) |*editor| {
                const question = try editor.next(scratch.allocator()) orelse break;
                if (question.len == 0) continue;
                break :blk question;
            }
            if (prompt) {
                try env.err.writeAll("explain> ");
                try env.err.flush();
            }
            const line = input.takeDelimiter('\n') catch |e| switch (e) {
                error.ReadFailed => return e,
                error.StreamTooLong => {
                    _ = input.discardDelimiterInclusive('\n') catch |read_err| switch (read_err) {
                        error.EndOfStream => {},
                        else => return read_err,
                    };
                    const message = try fmt(scratch.allocator(), "Target too long (maximum {d} bytes).\n", .{buffer.len - 1});
                    if (stream) try replyError(env.out, db, null, message) else try env.err.writeAll(message);
                    continue;
                },
            } orelse break;
            const trimmed = std.mem.trim(u8, line, " \t\r");
            if (trimmed.len == 0) continue;
            if (eql(u8, trimmed, "quit")) break;
            break :blk trimmed;
        };
        // A pipe client can wait for each answer before choosing the next
        // target. Keep diagnostics in the same record on failure.
        var request = env.*;
        var diagnostics: std.Io.Writer.Allocating = .init(scratch.allocator());
        if (stream) {
            request.color = false;
            request.err = &diagnostics.writer;
        }
        var report: Report = .{ .env = &request, .a = scratch.allocator(), .options = options, .color_source = color_source };
        const ok = report.answer(&session, if (earlier != null) &baseline else null, target) catch |e| failed: {
            if (e != error.Reported) {
                if (options.target != null or e == error.OutOfMemory or e == error.WriteFailed) return e;
                try request.err.print("Cannot explain target: {t}\n", .{e});
            }
            break :failed false;
        };
        if (stream and !ok) {
            try replyError(env.out, db, target, diagnostics.written());
            continue;
        }
        if (stream) try env.err.writeAll(diagnostics.written());
        try env.out.flush();
        if (options.target != null) return if (ok) 0 else 1;
    }
    return 0;
}

fn replyError(out: *std.Io.Writer, db: *const DatabaseFile, target: ?Text, message: Text) !void {
    try std.json.Stringify.value(.{
        .run = db.id,
        .target = target,
        .@"error" = if (message.len == 0) "Could not explain target." else std.mem.trimEnd(u8, message, "\n"),
    }, .{}, out);
    try out.writeByte('\n');
    try out.flush();
}

const Edge = struct { row: u32, position: u32 };
const Index = struct {
    starts: []u32,
    edges: []Edge,

    fn init(a: Allocator, model: *const Model) !Index {
        const m = model.matrix;
        const starts = try a.alloc(u32, model.variables.len + 1);
        @memset(starts, 0);
        for (m.columns) |col| starts[col] += 1;
        var end: u32 = 0;
        for (starts) |*count| {
            end += count.*;
            count.* = end;
        }
        // Fill backwards, turning cumulative ends into starts in place.
        const edges = try a.alloc(Edge, m.columns.len);
        var row = m.roots.len;
        while (row != 0) {
            row -= 1;
            for (m.starts[row]..m.starts[row + 1]) |pos| {
                const col = m.columns[pos];
                starts[col] -= 1;
                edges[starts[col]] = .{ .row = @intCast(row), .position = @intCast(pos) };
            }
        }
        return .{ .starts = starts, .edges = edges };
    }
};

/// Native indicators need not occur in the matrix. Index their logical
/// links separately, only on the first binary lookup, once per root.
const Controls = struct {
    starts: []u32,
    roots: []u32,

    fn init(a: Allocator, model: *const Model) !Controls {
        const starts = try a.alloc(u32, model.variables.len + 1);
        @memset(starts, 0);
        const alts = model.alternatives;
        for (alts, 0..) |alt, i| {
            if (i > 0 and alts[i - 1].root == alt.root and alts[i - 1].indicator == alt.indicator) continue;
            starts[alt.indicator] += 1;
        }
        var end: u32 = 0;
        for (starts) |*n| {
            end += n.*;
            n.* = end;
        }
        const roots = try a.alloc(u32, end);
        var i = alts.len;
        while (i != 0) {
            i -= 1;
            const alt = alts[i];
            if (i > 0 and alts[i - 1].root == alt.root and alts[i - 1].indicator == alt.indicator) continue;
            starts[alt.indicator] -= 1;
            roots[starts[alt.indicator]] = alt.root;
        }
        return .{ .starts = starts, .roots = roots };
    }
};

fn compareRoot(id: u32, alt: Model.Alternative) std.math.Order {
    return std.math.order(id, alt.root);
}

const Session = struct {
    db: *const DatabaseFile,
    r: *const results.Results,
    index: ?Index = null,
    controls: ?Controls = null,
    inactive: ?std.DynamicBitSetUnmanaged = null,
    source: ?Ast = null,
    tables: std.StringHashMapUnmanaged(Relation) = .empty,
    variables: Families = .{},
    roots: Families = .{},
    sorted_rows: ?bool = null,

    fn table(s: *Session, a: Allocator, name: Text) !?Relation {
        if (s.tables.get(name)) |rel| return rel;
        const entry = s.db.find(name) orelse return null;
        const rel = try s.db.load(a, entry);
        try s.tables.put(a, entry.name, rel);
        return rel;
    }
};

/// Record spans rather than a hash entry for every grounded key. The common
/// case is a sorted family. Check order once, falling back to a filtered
/// scan for interleaved declarations, columns or lazy instances.
const Families = struct {
    const Span = struct {
        start: usize = 0,
        end: usize = 0,
        ordered: bool = true,
        width: ?usize = null,
        // Set only on the returned copy. The session never retains question data.
        keys: ?[]const Value = null,

        fn matches(span: Span, keys: []const Value) bool {
            return span.keys == null or query.keysEqual(keys, span.keys.?);
        }
    };
    names: std.StringHashMapUnmanaged(Span) = .empty,
    ready: bool = false,

    fn select(f: *Families, report: *Report, items: anytype, t: Target) !Span {
        if (t.name.len == 0) return .{};
        if (!f.ready) {
            var i: usize = 0;
            while (i < items.len) {
                const first = items[i];
                // Indicators carry the requirement's name and keys. They are
                // not decision families (unlike the bits of an entity choice).
                if (@TypeOf(first) == Model.Variable and first.origin != .decision) {
                    i += 1;
                    continue;
                }
                const entry = try f.names.getOrPut(report.env.arena, first.name);
                const span = entry.value_ptr;
                if (!entry.found_existing) span.* = .{ .start = i, .width = first.keys.len } else span.ordered = false;
                i += 1;
                while (i < items.len and items[i].declaration == first.declaration) : (i += 1) {
                    if (span.ordered and query.compareKeys(items[i - 1].keys, items[i].keys) == .gt) span.ordered = false;
                }
                span.end = i;
            }
            f.ready = true;
        }
        var span = f.names.get(t.name) orelse return .{};
        const args = t.args orelse return span;
        if (span.width != args.len) return .{ .width = span.width };
        span.keys = try t.typed(report, items[span.start].keys);
        if (!span.ordered) return span;
        const Item = @TypeOf(items[0]);
        const lo, const hi = std.sort.equalRange(Item, items[span.start..span.end], span.keys.?, struct {
            fn compare(key: []const Value, item: Item) std.math.Order {
                return query.compareKeys(key, item.keys);
            }
        }.compare);
        span.end = span.start + hi;
        span.start += lo;
        return span;
    }
};

const Node = struct {
    depth: u8,
    kind: Text,
    label: Text,
    detail: Text = "",
    value: ?f64 = null,
    coefficient: ?f64 = null,
    contribution: ?f64 = null,
    count: ?usize = null,
    slack: ?f64 = null,
};

pub const Target = struct {
    name: Text,
    tree: Ast,
    expression: Ast.Node.Index,
    args: ?[]const Text = null,
    op: ?Ast.Node.Tag = null,
    bound: f64 = 0,

    fn parse(report: *Report, text: Text) !Target {
        const a = report.a;
        const tree = try Ast.parseExpression(a, try a.dupeSentinel(u8, text, 0));
        if (tree.errors.items.len != 0) {
            const failure = tree.errors.items[0];
            const loc = tree.tokens.items[failure.token].loc;
            var message: std.Io.Writer.Allocating = .init(a);
            try tree.renderError(failure, &message.writer);
            try diagnostic.render(report.env.err, "explain", text, loc.start, loc.end, message.written(), report.env.color);
            return error.Reported;
        }
        var id = tree.rootDecls()[0];
        var result: Target = .{ .name = "", .tree = tree, .expression = id };
        switch (tree.nodeTag(id)) {
            .equal, .greater_equal, .less_equal => |op| {
                const pair = tree.nodeData(id).node_and_node;
                result.bound = std.fmt.parseFloat(f64, tree.getNodeSource(pair[1])) catch return result;
                if (!std.math.isFinite(result.bound)) return report.invalid(text, "expected a finite numeric bound", .{});
                result.op = op;
                id = pair[0];
            },
            else => {},
        }
        if (tree.fullRead(id)) |read| {
            const args = try a.alloc(Text, read.arguments.len);
            for (read.arguments, args) |arg, *item| {
                switch (tree.nodeTag(arg)) {
                    .integer, .float, .string, .boolean, .negate => {},
                    else => return result,
                }
                item.* = tree.getNodeSource(arg);
            }
            if (args.len != 0) result.args = args;
            id = read.name;
        }
        result.name = tree.getNodeSource(id);
        result.name = std.mem.cutPrefix(u8, result.name, "model::") orelse result.name;
        return result;
    }

    fn typed(t: Target, report: *Report, keys: []const Value) ![]const Value {
        const values = try report.a.alloc(Value, keys.len);
        for (t.args orelse &.{}, keys, values, 0..) |arg, key, *slot, i| {
            slot.* = parseKey(report.a, arg, key) catch |e| {
                if (e == error.OutOfMemory) return e;
                const start = @intFromPtr(arg.ptr) - @intFromPtr(t.tree.source.ptr);
                const message = try fmt(report.a, "key {d} of '{s}' expects {t}, got {s}", .{ i + 1, t.name, key.ty(), arg });
                try diagnostic.render(report.env.err, "explain", t.tree.source, start, start + arg.len, message, report.env.color);
                return error.Reported;
            };
        }
        return values;
    }

    fn parseKey(a: Allocator, arg: Text, key: Value) !Value {
        return switch (key) {
            .string => .{ .string = if (arg[0] == '"') try std.json.parseFromSliceLeaky(Text, a, arg, .{}) else return error.ExpectedStringKey },
            .bool => .{ .bool = if (eql(u8, arg, "true")) true else if (eql(u8, arg, "false")) false else return error.ExpectedBooleanKey },
            inline .f32, .f64 => |v, tag| @unionInit(Value, @tagName(tag), try std.fmt.parseFloat(@TypeOf(v), arg)),
            inline else => |v, tag| @unionInit(Value, @tagName(tag), try std.fmt.parseInt(@TypeOf(v), arg, 10)),
        };
    }
};

fn formatKeys(a: Allocator, keys: []const Value) !Text {
    var s: std.Io.Writer.Allocating = .init(a);
    for (keys, 0..) |key, i| {
        if (i != 0) try s.writer.writeAll(", ");
        switch (key) {
            inline else => |v| try std.json.Stringify.value(v, .{}, &s.writer),
        }
    }
    return s.written();
}

pub fn label(a: Allocator, item: anytype) !Text {
    // Alternative solves release their model before the report is printed.
    if (item.keys.len == 0) return a.dupe(u8, item.name);
    return fmt(a, "{s}[{s}]", .{ item.name, try formatKeys(a, item.keys) });
}

pub const Report = struct {
    a: Allocator,
    env: *const Env,
    options: Options,
    color_source: bool = false,
    nodes: std.ArrayList(Node) = .empty,
    omitted: bool = false,
    start: usize = 0,

    pub fn limit(self: *Report) usize {
        return @min(self.options.limit, max_nodes);
    }

    pub fn add(self: *Report, node: Node) !void {
        if (node.depth > self.options.depth) return;
        if (self.nodes.items.len - self.start >= max_nodes) {
            self.omitted = true;
            return;
        }
        try self.nodes.append(self.a, node);
    }

    fn invalid(self: *Report, text: Text, comptime message: Text, args: anytype) error{ Reported, OutOfMemory, WriteFailed } {
        const msg = fmt(self.a, message, args) catch return error.OutOfMemory;
        diagnostic.render(self.env.err, "explain", text, 0, text.len, msg, self.env.color) catch return error.WriteFailed;
        return error.Reported;
    }

    fn answer(self: *Report, session: *Session, baseline: ?*Session, text: Text) !bool {
        const t = try Target.parse(self, text);
        var previous: ?f64 = null;
        if (baseline) |base| {
            if (!try self.explain(base, text, t)) return false;
            if (self.nodes.items.len != 0) previous = self.nodes.items[0].value;
        }
        const split = self.nodes.items.len;
        self.start = split;
        if (!try self.explain(session, text, t)) return false;
        const current = self.nodes.items[split..];
        const delta = if (previous != null and current.len != 0 and current[0].value != null) current[0].value.? - previous.? else null;
        const w = self.env.out;
        if (self.options.jsonl) {
            try std.json.Stringify.value(.{
                .target = text,
                .run = session.db.id,
                .status = Solver.statusName(session.r.status),
                .baseline = if (baseline) |base| base.db.id else null,
                .before = self.nodes.items[0..split],
                .nodes = current,
                .delta = delta,
                .truncated = self.omitted,
            }, .{}, w);
            try w.writeByte('\n');
        } else {
            if (baseline) |base| try w.print("Baseline run {d}\n", .{base.db.id});
            for (self.nodes.items, 0..) |node, i| {
                if (i == split) try w.print("Run {d} · {s}\n", .{ session.db.id, Solver.statusName(session.r.status) });
                for (0..node.depth) |_| try w.writeAll("  ");
                try w.print("{s} {s}", .{ node.kind, try text_table.clip(self.a, node.label, 400) });
                if (node.value) |v| try w.print(" = {d}", .{v});
                if (node.count) |n| try w.print(" ({d})", .{n});
                if (node.coefficient) |v| try w.print("  coefficient {d}", .{v});
                if (node.contribution) |v| try w.print("  contribution {d}", .{v});
                if (node.slack) |v| try w.print("  slack {d}", .{v});
                if (node.detail.len != 0) {
                    try w.writeAll("  ");
                    const detail = try text_table.clip(self.a, node.detail, 400);
                    if (self.color_source and (eql(u8, node.kind, "source") or eql(u8, node.kind, "function")))
                        try Repl.highlight(self.a, w, detail)
                    else
                        try w.writeAll(detail);
                }
                try w.writeByte('\n');
            }
            if (delta) |d| try w.print("Change: {d}\n", .{d});
            if (self.omitted) try w.writeAll("Additional results omitted (display limit).\n");
        }
        return true;
    }

    fn source(self: *Report, r: *const results.Results, declaration: u32) !void {
        if (self.options.depth == 0) return;
        for (r.sources) |s| {
            if (s.declaration != declaration) continue;
            const loc = try std.json.parseFromSliceLeaky(struct { file: Text, line: usize, text: Text }, self.a, s.json, .{ .ignore_unknown_fields = true });
            try self.add(.{ .depth = 1, .kind = "source", .label = try fmt(self.a, "{s}:{d}", .{ loc.file, loc.line }), .detail = try text_table.clip(self.a, loc.text, 400) });
            break;
        }
    }

    fn cached(self: *Report, s: *Session, t: Target, text: Text) !bool {
        if (self.options.view == .source or t.op != null or t.name.len == 0) return false;
        const index = try s.table(self.env.arena, try std.mem.concat(self.a, u8, &.{ affine_cache.prefix, t.name })) orelse return false;
        const n = if (t.args) |args| args.len else 0;
        if (index.schema.len != n + 3 or !eql(Relation.Type, index.schema[n..], &.{ .f64, .u32, .u32 })) return false;
        const keys = try self.a.alloc(Value, n);
        var wanted: ?[]const Value = null;
        for (0..index.row_count) |i| {
            for (keys, 0..) |*key, j| key.* = index.value(i, j);
            if (wanted == null) wanted = try t.typed(self, keys);
            if (!query.keysEqual(keys, wanted.?)) continue;
            const data = try s.table(self.env.arena, try std.mem.concat(self.a, u8, &.{ affine_cache.terms, t.name })) orelse return false;
            const start = index.value(i, n + 1).u32;
            const end = index.value(i, n + 2).u32;
            if (start > end or end > data.row_count or !eql(Relation.Type, data.schema, &.{ .u32, .u32, .f64 })) return error.InvalidResults;
            const cols = data.column(1).u32[start..end];
            const cs = data.column(2).f64[start..end];
            const offset = index.value(i, n).f64;
            var total = offset;
            for (cols, cs) |col, c| {
                if (col >= s.r.model.variables.len) return error.InvalidResults;
                if (s.r.has_primal) total += s.r.values[col] * c;
            }
            try self.add(.{ .depth = 0, .kind = "grounded", .label = text, .value = if (s.r.has_primal) total else null, .count = cols.len, .detail = try fmt(self.a, "terms; constant {d}", .{offset}) });
            try self.terms(s.r, cols, cs, 1);
            return true;
        }
        return false;
    }

    fn explain(self: *Report, s: *Session, text: Text, t: Target) !bool {
        const r = s.r;
        const model = &r.model;
        const m = model.matrix;
        if (self.options.resolve) {
            // A bound on one numerical column preserves the grounded model.
            // Lazy cuts, entity choices and general predicates need the normal
            // compiler and solve loop, against the *saved* input tables.
            const lazy = for (r.metrics) |metric| {
                if (eql(u8, metric.name, "rounds")) break true;
            } else false;
            if (lazy or t.op == null or t.name.len == 0) return self.reground(s, text);
        }
        if (eql(u8, text, "infeasibility")) {
            try self.add(.{ .depth = 0, .kind = "diagnosis", .label = Solver.statusName(r.status), .detail = r.diagnosis_note orelse r.conflict_method orelse "", .count = r.conflict_roots.len });
            for (r.conflict_roots[0..@min(self.limit(), r.conflict_roots.len)]) |root| {
                if (root >= model.roots.len) return error.InvalidResults;
                try self.add(.{ .depth = 1, .kind = "conflict", .label = try label(self.a, model.roots[@intCast(root)]) });
            }
            self.omitted = self.omitted or r.conflict_roots.len > self.limit();
            if (r.status == Solver.Status.infeasible and self.options.depth > 0) {
                var lines = try query.diagnosisLines(self.a, r);
                while (lines.next()) |line| if (line.len != 0) try self.add(.{ .depth = 1, .kind = "proof", .label = line });
            }
            return true;
        }
        if (try self.cached(s, t, text)) return true;
        for (m.objectives) |obj| {
            const root = model.roots[obj.root];
            if (!eql(u8, root.name, t.name) or t.args != null or t.op != null) continue;
            if (self.options.view == .source) break;
            const saved = if (r.selected != null and @backingInt(r.selected.?) == obj.root) r.objective else null;
            var total = saved orelse obj.offset;
            if (r.has_primal and saved == null) for (m.objective_columns[obj.start..obj.end], m.objective_values[obj.start..obj.end]) |col, c| {
                total += c * r.values[col];
            };
            try self.add(.{ .depth = 0, .kind = if (obj.maximize) "maximize" else "minimize", .label = root.name, .value = if (r.has_primal) total else null, .count = obj.end - obj.start, .detail = try fmt(self.a, "terms; constant {d}", .{obj.offset}) });
            try self.source(r, root.declaration);
            try self.terms(r, m.objective_columns[obj.start..obj.end], m.objective_values[obj.start..obj.end], 1);
            return true;
        }
        const vars = try s.variables.select(self, model.variables, t);
        var sample: [max_nodes]u32 = undefined;
        var count: usize = 0;
        var nonzero: usize = 0;
        var fixed: usize = 0;
        for (model.variables[vars.start..vars.end], vars.start..) |v, i| {
            if (v.origin != .decision or !eql(u8, v.name, t.name)) continue;
            if (!vars.matches(v.keys)) continue;
            if (count < self.limit()) sample[count] = v.id;
            count += 1;
            nonzero += @intFromBool(r.has_primal and r.values[i] != 0);
            fixed += @intFromBool(v.lower == v.upper);
        }
        if (count != 0) {
            const v = model.variables[sample[0]];
            if (count == 1 and (t.args != null or v.keys.len == 0)) {
                try self.decision(s, v, t);
                return true;
            }
            if (self.options.resolve) return self.reground(s, text);
            if (t.op != null) return self.invalid(text, "select one decision with '{s}[...]' before comparing it", .{t.name});
            try self.add(.{ .depth = 0, .kind = "decision columns", .label = t.name, .count = count, .detail = if (r.has_primal) try fmt(self.a, "{d} nonzero, {d} fixed", .{ nonzero, fixed }) else "no assignment" });
            try self.source(r, v.declaration);
            for (sample[0..@min(count, self.limit())]) |id| try self.variable(r, model.variables[id], 1);
            self.omitted = self.omitted or count > self.limit();
            return true;
        }
        if (self.options.resolve) return self.reground(s, text);
        var known = vars.width != null and (t.args == null or vars.width == t.args.?.len);
        if (t.op == null) {
            const roots = try s.roots.select(self, model.roots, t);
            if (t.args) |args| {
                known = known or roots.width == args.len;
                if (!known and (vars.width != null or roots.width != null)) {
                    if (vars.width != null and roots.width != null and vars.width != roots.width)
                        return self.invalid(text, "'{s}' expects {d} keys for a choice or {d} for a candidate, got {d}", .{ t.name, roots.width.?, vars.width.?, args.len });
                    const width = vars.width orelse roots.width.?;
                    return self.invalid(text, "'{s}' expects {d} key{s}, got {d}", .{ t.name, width, if (width == 1) "" else "s", args.len });
                }
            }
            if (try self.requirement(s, roots, t, text)) return true;
        }
        if (known) try self.add(.{ .depth = 0, .kind = "absent", .label = text, .detail = "no matching grounded instance" });
        if (s.source == null) s.source = try Ast.parse(self.env.arena, s.db.model);
        return probes.explain(self, &s.source.?, s.db, r, text, t, known) catch |e| {
            if (e != error.NoAssignment) return e;
            try self.add(.{ .depth = if (known) 1 else 0, .kind = "unavailable", .label = text, .detail = "no saved assignment" });
            return true;
        };
    }

    fn requirement(self: *Report, s: *Session, roots: Families.Span, t: Target, text: Text) !bool {
        const model = &s.r.model;
        const m = model.matrix;
        var count: usize = 0;
        var first: usize = 0;
        for (model.roots[roots.start..roots.end], roots.start..) |root, i| {
            if (root.kind != .requirement or !eql(u8, root.name, t.name) or !roots.matches(root.keys)) continue;
            if (count == 0) first = i;
            count += 1;
        }
        if (count == 0) return false;
        const root = model.roots[first];
        const family = t.args == null and root.keys.len != 0;
        if (s.sorted_rows == null) s.sorted_rows = std.sort.isSorted(u32, m.roots, {}, std.sort.asc(u32));
        const start = if (s.sorted_rows.?) lowerBound(m.roots, @intCast(first)) else 0;
        // Entity choices share their name with the exactly-one requirement.
        // Its columns are precisely this instance's candidate bits.
        if (!family and s.variables.names.contains(t.name)) {
            const row_id = std.mem.indexOfScalarPos(u32, m.roots, start, @intCast(first)) orelse return error.InvalidResults;
            const candidates = m.columns[m.starts[row_id]..m.starts[row_id + 1]];
            const selected = for (candidates) |col| {
                if (!s.r.has_primal or s.r.values[col] < 0.5) continue;
                const keys = model.variables[col].keys;
                if (keys.len <= root.keys.len) return error.InvalidResults;
                break try formatKeys(self.a, keys[root.keys.len..]);
            } else null;
            try self.add(.{ .depth = 0, .kind = "choice", .label = text, .count = candidates.len, .detail = if (selected) |key| try fmt(self.a, "candidates; selected {s}", .{key}) else "candidates; no assignment" });
        }
        try self.add(.{ .depth = 0, .kind = "requirement", .label = if (family) t.name else try label(self.a, root), .count = count, .detail = "instances" });
        try self.source(s.r, root.declaration);
        if (!family and self.options.depth > 0) try self.alternatives(s.r, @intCast(first), 1);
        var rows: usize = 0;
        for (m.roots[start..], start..) |rid, row_id| {
            if (s.sorted_rows.? and rid >= roots.end) break;
            if (model.roots[rid].declaration != root.declaration or (!family and rid != first)) continue;
            rows += 1;
            if (rows > self.limit()) continue;
            try self.row(s, @intCast(row_id), null);
            if (!family) try self.terms(s.r, m.columns[m.starts[row_id]..m.starts[row_id + 1]], m.values[m.starts[row_id]..m.starts[row_id + 1]], 2);
        }
        try self.add(.{ .depth = 1, .kind = "comparisons", .label = t.name, .count = rows });
        self.omitted = self.omitted or rows > self.limit();
        return true;
    }

    fn alternatives(self: *Report, r: *const results.Results, root: u32, depth: u8) !void {
        if (depth > self.options.depth) return;
        const alts = r.model.alternatives;
        const first = std.sort.lowerBound(Model.Alternative, alts, root, compareRoot);
        var holds = false;
        for (alts[first..], first..) |alt, id| {
            if (alt.root != root) break;
            const excess = if (r.has_primal) verify.alternativeExcess(&r.model.matrix, alt, r.values) else null;
            if (excess == 0) holds = true;
            if (id - first >= self.limit()) {
                self.omitted = true;
                continue;
            }
            const v = r.model.variables[alt.indicator];
            const value = if (r.has_primal) r.values[alt.indicator] else null;
            const state: Text = if (value) |x| if ((x >= 0.5) == alt.active) "active" else "inactive" else "no assignment";
            const result: Text = if (excess) |x| if (x == 0) "; holds" else try fmt(self.a, "; excess {d}", .{x}) else "";
            try self.add(.{
                .depth = depth,
                .kind = if (v.origin == .decision) "indicator" else "internal indicator",
                .label = if (v.origin == .decision) try label(self.a, v) else try fmt(self.a, "column {d}", .{alt.indicator}),
                .value = value,
                .detail = try fmt(self.a, "alternative {d}, active at {d}, {s}{s}", .{ id, @intFromBool(alt.active), state, result }),
            });
            if (depth >= self.options.depth) continue;
            for (alt.comparisons, alt.start..) |cmp, row_id| {
                if (row_id - alt.start >= self.limit()) {
                    self.omitted = true;
                    break;
                }
                try self.add(.{
                    .depth = depth + 1,
                    .kind = "as stated",
                    .label = try fmt(self.a, "row {d}", .{row_id}),
                    .value = if (r.has_primal) alt.statedActivity(&r.model.matrix, row_id, r.values) else null,
                    .detail = try fmt(self.a, "{s} {d} ({t})", .{ if (cmp.upper) "<=" else ">=", cmp.bound, cmp.encoding }),
                });
            }
        }
        if (r.has_primal and !holds and first < alts.len and alts[first].root == root)
            try self.add(.{ .depth = depth, .kind = "violated", .label = "no alternative holds within tolerance" });
    }

    fn variable(self: *Report, r: *const results.Results, v: Model.Variable, depth: u8) !void {
        try self.add(.{ .depth = depth, .kind = @tagName(v.kind), .label = try label(self.a, v), .value = if (r.has_primal) r.values[v.id] else null, .detail = try fmt(self.a, "column {d}, bounds [{d}, {d}]{s}", .{ v.column, v.lower, v.upper, if (v.lower == v.upper) " fixed" else if (!r.has_primal) " no assignment" else "" }) });
    }

    fn decision(self: *Report, s: *Session, v: Model.Variable, t: Target) !void {
        const r = s.r;
        const m = r.model.matrix;
        try self.variable(r, v, 0);
        if (t.op) |op| {
            const held = r.has_primal and switch (op) {
                .equal => r.values[v.id] == t.bound,
                .less_equal => r.values[v.id] <= t.bound,
                .greater_equal => r.values[v.id] >= t.bound,
                else => unreachable,
            };
            try self.add(.{ .depth = 0, .kind = "comparison", .label = if (!r.has_primal) "unavailable" else if (held) "true" else "false" });
            if (self.options.resolve) try self.resolve(r, v, t);
        }
        if (self.options.depth == 0) return;
        try self.source(r, v.declaration);
        if (r.reduced_costs) |rc| try self.add(.{ .depth = 1, .kind = "reduced cost", .label = v.name, .value = rc[v.id] });
        for (m.objectives) |obj| {
            const pos = obj.start + lowerBound(m.objective_columns[obj.start..obj.end], v.id);
            const coefficient = if (pos < obj.end and m.objective_columns[pos] == v.id) m.objective_values[pos] else 0;
            try self.add(.{ .depth = 1, .kind = "objective", .label = r.model.roots[obj.root].name, .coefficient = coefficient, .contribution = if (r.has_primal) coefficient * r.values[v.id] else null });
        }
        if (v.kind == .binary and r.model.alternatives.len != 0) {
            if (s.controls == null) s.controls = try Controls.init(self.env.arena, &r.model);
            const controls = s.controls.?;
            const roots = controls.roots[controls.starts[v.id]..controls.starts[v.id + 1]];
            for (roots[0..@min(roots.len, self.limit())]) |root| {
                try self.add(.{ .depth = 1, .kind = "controls", .label = try label(self.a, r.model.roots[root]) });
                try self.alternatives(r, root, 2);
            }
            self.omitted = self.omitted or roots.len > self.limit();
        }
        if (s.index == null) s.index = try Index.init(self.env.arena, &r.model);
        const index = s.index.?;
        const edges = index.edges[index.starts[v.id]..index.starts[v.id + 1]];
        try self.add(.{ .depth = 1, .kind = "participating rows", .label = v.name, .count = edges.len });
        for (edges[0..@min(edges.len, self.limit())]) |edge| try self.row(s, edge.row, m.values[edge.position]);
        self.omitted = self.omitted or edges.len > self.limit();
    }

    fn row(self: *Report, s: *Session, i: u32, coefficient: ?f64) !void {
        const r = s.r;
        const m = r.model.matrix;
        const lo = m.lower[i];
        const hi = m.upper[i];
        const activity = if (r.has_primal) m.activity(i, r.values) else null;
        var status: Text = if (m.contradicts(i)) "contradiction" else "no assignment";
        var slack: ?f64 = null;
        if (activity) |value| {
            if (s.inactive == null) s.inactive = try verify.inactiveRows(self.env.arena, &r.model, r.values);
            if (s.inactive.?.isSet(i)) {
                status = "inactive indicator";
            } else {
                const comparison = verify.Comparison.at(value, lo, hi);
                status = @tagName(comparison.rank);
                if (std.math.isFinite(comparison.slack)) slack = comparison.slack;
            }
        }
        try self.add(.{ .depth = 1, .kind = status, .label = try label(self.a, r.model.roots[m.roots[i]]), .value = activity, .slack = slack, .coefficient = coefficient, .count = m.starts[i + 1] - m.starts[i], .detail = try fmt(self.a, "terms; row {d} [{d}, {d}]", .{ i, lo, hi }) });
        if (r.shadow_prices) |prices| try self.add(.{ .depth = 2, .kind = "shadow price", .label = "", .value = prices[i] });
    }

    fn terms(self: *Report, r: *const results.Results, cols: []const u32, coeffs: []const f64, depth: u8) !void {
        if (self.options.depth < depth) return;
        const Group = struct { name: Text, count: usize = 0, total: f64 = 0 };
        var groups: std.AutoArrayHashMapUnmanaged(u32, Group) = .empty;
        var top: Top = .{ .limit = self.limit() };
        for (cols, coeffs, 0..) |col, c, i| {
            const value = if (r.has_primal) c * r.values[col] else c;
            if (self.options.view == .grouped) {
                const v = r.model.variables[col];
                const entry = try groups.getOrPut(self.a, v.declaration);
                if (!entry.found_existing) entry.value_ptr.* = .{ .name = v.name };
                entry.value_ptr.count += 1;
                entry.value_ptr.total += value;
            } else top.offer(i, @abs(value));
        }
        for (groups.values(), 0..) |g, i| top.offer(i, @abs(g.total));
        for (top.items[0..top.len]) |item| {
            if (self.options.view == .grouped) {
                const g = groups.values()[item.index];
                try self.add(.{ .depth = depth, .kind = if (r.has_primal) "contribution" else "coefficient sum", .label = g.name, .count = g.count, .value = g.total });
            } else {
                const v = r.model.variables[cols[item.index]];
                const c = coeffs[item.index];
                try self.add(.{ .depth = depth, .kind = "term", .label = try label(self.a, v), .value = if (r.has_primal) r.values[v.id] else null, .coefficient = c, .contribution = if (r.has_primal) c * r.values[v.id] else null, .detail = try fmt(self.a, "column {d}", .{v.column}) });
            }
        }
        self.omitted = self.omitted or top.len < (if (self.options.view == .grouped) groups.count() else cols.len);
    }

    const Comparison = struct {
        report: *Report,
        original: *const results.Results,

        fn accept(ctx: *anyopaque, run: results.Run) !void {
            const c: *Comparison = @ptrCast(@alignCast(ctx));
            try c.report.compare(c.original, run, "regrounded");
        }
    };

    fn reground(self: *Report, s: *Session, text: Text) !bool {
        const r = s.r;
        var context: Comparison = .{ .report = self, .original = r };
        try self.add(.{ .depth = 0, .kind = "requested", .label = text, .value = r.objective, .detail = "saved objective" });
        return execute.counterfactual(self.env.gpa, self.a, self.env.io, s.db, &.{
            .solver = backend.Kind.fromName(r.solver) orelse return error.UnknownSolver,
            .objective = if (r.selected) |sel| r.model.getRoot(sel).name else null,
        }, text, .{ .context = &context, .accept = Comparison.accept }, self.env.err);
    }

    fn resolve(self: *Report, r: *const results.Results, v: Model.Variable, t: Target) !void {
        var model = r.model;
        const variables = try self.a.dupe(Model.Variable, model.variables);
        model.variables = variables;
        const changed = &variables[v.id];
        if (t.op != .less_equal) changed.lower = @max(v.lower, t.bound);
        if (t.op != .greater_equal) changed.upper = @min(v.upper, t.bound);
        if (changed.lower > changed.upper) return self.add(.{ .depth = 0, .kind = "alternative", .label = "infeasible: contradicts saved bounds" });
        var instance = try backend.Instance.init(backend.Kind.fromName(r.solver) orelse return error.UnknownSolver, self.env.gpa, variables.len, self.env.err);
        defer instance.deinit();
        const solver = instance.interface();
        try solver.setOptions(&.{});
        const values = try self.a.alloc(f64, variables.len);
        const outcome = try solve.run(self.env.gpa, solver, &model, values, r.selected);
        if (outcome.result.has_primal and !outcome.verification.passed()) return error.InvalidAlternative;
        var conflict = if (outcome.result.status == Solver.Status.infeasible) try Conflict.analyze(self.env.gpa, &model, solver.vtable.diagnostics) else null;
        defer if (conflict) |*found| found.deinit(self.env.gpa);
        try self.compare(r, .{ .model = &model, .selected = r.selected, .values = values, .result = outcome.result, .diagnosis = if (conflict) |*found| results.diagnosis(found) else null }, "saved matrix");
    }

    fn compare(self: *Report, r: *const results.Results, run: results.Run, method: Text) !void {
        const solved = run.result;
        const variables = run.model.variables;
        const values = run.values;
        try self.add(.{ .depth = 0, .kind = "alternative", .label = Solver.statusName(solved.status), .value = solved.objective, .detail = method });
        if (solved.best_bound) |b| try self.add(.{ .depth = 1, .kind = "best bound", .label = "", .value = b });
        if (run.diagnosis) |diag| {
            var shown: usize = 0;
            for (diag.affected, run.model.roots) |affected, root| if (affected) {
                if (shown >= self.limit()) {
                    self.omitted = true;
                    break;
                }
                try self.add(.{ .depth = 1, .kind = "conflict", .label = try label(self.a, root) });
                shown += 1;
            };
        }
        if (!solved.has_primal) return;
        if (!r.has_primal) return;
        if (solved.objective != null and r.objective != null) try self.add(.{ .depth = 0, .kind = "objective change", .label = "vs saved assignment", .value = solved.objective.? - r.objective.? });
        var top: Top = .{ .limit = self.limit() };
        var count: usize = 0;
        for (variables, values) |item, new| {
            if (item.origin != .decision) continue;
            if (item.id >= r.model.variables.len) return self.add(.{ .depth = 1, .kind = "comparison", .label = "decision domain changed" });
            const original = r.model.variables[item.id];
            if (item.column != original.column or !eql(u8, item.name, original.name) or !query.keysEqual(item.keys, original.keys))
                return self.add(.{ .depth = 1, .kind = "comparison", .label = "decision order or domain changed" });
            const old = r.values[item.id];
            if (@abs(new - old) <= 1e-6) continue;
            top.offer(item.id, @abs(new - old));
            count += 1;
        }
        try self.add(.{ .depth = 1, .kind = "changed columns", .label = "", .count = count });
        for (top.items[0..top.len]) |item| try self.add(.{ .depth = 1, .kind = "alternative", .label = try label(self.a, variables[item.index]), .value = values[item.index], .detail = try fmt(self.a, "was {d}", .{r.values[item.index]}) });
        self.omitted = self.omitted or count > top.len;
    }
};

fn lowerBound(ids: []const u32, id: u32) usize {
    return std.sort.lowerBound(u32, ids, id, compareId);
}

fn compareId(a: u32, b: u32) std.math.Order {
    return std.math.order(a, b);
}

/// Stable top-k by score. Never allocate per term or format discarded keys.
pub const Top = struct {
    const Item = struct { index: usize, score: f64 };
    items: [max_nodes]Item = undefined,
    len: usize = 0,
    limit: usize,

    pub fn offer(self: *Top, i: usize, score: f64) void {
        var pos = self.len;
        while (pos > 0 and self.items[pos - 1].score < score) {
            if (pos < self.limit) self.items[pos] = self.items[pos - 1];
            pos -= 1;
        }
        if (pos < self.limit) {
            self.items[pos] = .{ .index = i, .score = score };
            self.len = @min(self.len + 1, self.limit);
        }
    }
};
