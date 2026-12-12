//! Abstract syntax tree for Mica source code.
//! Node zero is the root; its extra_range contains declarations in source order.
//! Source is borrowed and must outlive the tree. All other storage is owned.
//! Accessors return borrowed views, valid until deinit. Syntax trees with errors
//! support token/diagnostic access only; their nodes may be incomplete.
// API conventions follow std.zig.Ast:
// https://codeberg.org/ziglang/zig/src/branch/master/lib/std/zig/Ast.zig
const std = @import("std");
const assert = std.debug.assert;
const Ast = @This();
const profile = @import("../diagnostics/profile.zig");
const Tokenizer = @import("Tokenizer.zig");
const Parse = @import("Parse.zig");
const progress = @import("../diagnostics/progress.zig");
pub const Token = Tokenizer.Token;
pub const TokenIndex = u32;
pub const TokenList = std.ArrayList(Token);
pub const NodeList = std.MultiArrayList(Node);

source: [:0]const u8,
tokens: TokenList = .empty,
nodes: NodeList = .empty,
extra_data: std.ArrayList(Node.Index) = .empty,
errors: std.ArrayList(Error) = .empty,

pub const Node = struct {
    tag: Tag,
    main_token: TokenIndex,
    data: Data = .{ .none = {} },

    pub const Index = u32;
    pub const SubRange = struct { start: u32, end: u32 };
    pub const Tag = enum {
        root,
        definition,
        var_decl,
        require_decl,
        minimize_decl,
        maximize_decl,
        /// `output name(...) { ... }`: evaluated after the last solve.
        output_decl,
        /// `insert name(...) { ... }` / `remove name(...) { ... }`: rows added to
        /// or removed from the relation `name` after its fixed point.
        insert_decl,
        remove_decl,
        /// `update name(...) { ... }`: rows of the keyed relation `name`
        /// replaced by key after its fixed point.
        update_decl,
        /// `expect name(...) { ... }`: an integrity constraint on data.
        expect_decl,
        /// `entity Name { key id: T, field: T, ... expect c { ... } }`: a keyed
        /// relation and the type of its key. Data is `definition`; `variables`
        /// lists the fields, `body` is 0, `decisions` lists its expectations
        /// (`expect_decl`s whose body `Parse.expectEntityExpectation` wraps in quantifiers
        /// over the entity's rows).
        entity_decl,
        typed_binding,
        /// `key p: T` in a head or an entity: `data.node` is the parameter.
        key_binding,
        external,
        module_decl,
        /// `use tree;`: data.use_decl.tree is an `use_tree`.
        use_decl,
        /// A path that `use` declarations its last segment (`std::sum`, renamed with
        /// `as`), or a group (`std::{sum, count}`): the trees in `items`,
        /// each under `path`. `items` is empty for a path, `alias` 0 for none.
        use_tree,
        /// `module data;`: the module is the file `data.mica`, which
        /// the loader (`file_modules.zig`) wraps in `module data { }`.
        /// `data.node` is the name.
        file_module,
        rows,
        row,
        range,
        range_domain,
        /// `x in relation`, `(a, b) in relation`: node_and_node holds what
        /// `in` binds or tests (a term, a `tuple`, or a binder's
        /// `variables`) and the domain; main_token is `in`.
        range_binding,
        relation_name,
        /// `:name` or `:ns::name` inside a relation name's brackets;
        /// main_token is the colon.
        variables,
        /// `(a, k + 1)` before `in`: two or more terms. main_token is `(`;
        /// data is extra_range.
        tuple,
        call,
        /// `name[key, ...]`: the value of the row of `name` with these keys,
        /// a term. Data is `call`; `end` is the `]`.
        read,
        identifier,
        integer,
        float,
        string,
        boolean,
        logical_or,
        /// `a implies b`, in an expectation: `node_and_node`.
        implies,
        logical_and,
        logical_not,
        equal,
        not_equal,
        less,
        less_equal,
        greater,
        greater_equal,
        add,
        subtract,
        multiply,
        divide,
        /// Truncated integer remainder; its sign follows the dividend.
        remainder,
        negate,
        grouped,
        /// `d.storage`: the field `storage` of the entity row with key `d`.
        /// `node_and_node`: the operand and the field's identifier.
        field,
        /// `s as Location`: `s` with the type `Location` (or a scalar type);
        /// the identity at run time. `node_and_node`: the operand and the
        /// type's identifier.
        cast,
        exists,
        forall,
        /// `name { value for variables where body } else default`:
        /// an aggregate, a term. main_token is the first token of the plain
        /// name before `{` (`sum`, `std::sum`; `aggregateName`);
        /// analysis resolves it to one of `std`.
        reducer,
        /// The body of an objective: `value`, or `value for variables where
        /// body`. Data is `reducer` (no groups, no default, `end` the last
        /// token of the body); main_token is the value's first token.
        objective_value,
        /// `value, second`: the two terms before `for` of a reducer that
        /// takes two (`argmin { item, cost for ... }`). main_token is `,`;
        /// node_and_node holds both.
        reducer_arguments,
        /// `value else default`, an argument of a relation call: `default`
        /// when the call has no row for its other arguments. main_token is
        /// `else`; node_and_node holds value and default.
        defaulted,
        /// `..` as an argument of a call, an external reference, or the head
        /// of a `remove` or `update`: as many `_` as the callee has columns
        /// the other arguments leave over. main_token is `..`; no data.
        rest,
        /// `d.storage else 0.0`, `cost[k] else 0.0`: the field or read where
        /// its row exists, else the default. main_token is `else`;
        /// node_and_node holds the `field` or `read` node and the default.
        field_default,
    };
    pub const Data = union(enum) {
        /// Identifiers and literals retain their spelling in main_token.
        none: void,
        /// Operand of logical_not or grouped.
        node: Index,
        /// Left and right operands of logical operators and comparisons.
        node_and_node: [2]Index,
        /// Children of root, rows, row, relation_name, variables, or tuple.
        /// rows: literal tuples of a definition without parameters; each item
        /// is a row (main token '(' or its only literal) or a range.
        extra_range: SubRange,
        // A zero body denotes an empty relation; root always occupies index 0.
        // Zero variables denotes a definition without parameters (rows body).
        definition: struct {
            name: Index,
            variables: Index,
            body: Index,
            decisions: SubRange = .{ .start = 0, .end = 0 },
            end: TokenIndex,
        },
        /// value is the type node of decisions and annotated definition
        /// parameters.
        binding: struct { name: Index, value: Index },
        external: struct { table: Index, arguments: SubRange, end: TokenIndex },
        module_decl: struct { name: Index, declarations: SubRange, end: TokenIndex },
        use_decl: struct { tree: Index, end: TokenIndex },
        use_tree: struct { path: Index, items: SubRange, alias: Index },
        call: struct { name: Index, arguments: SubRange, end: TokenIndex },
        /// A quantifier, `exists` or `forall`: `variables in relation where
        /// filter { body }`. `variables` is a `variables` node; `relation`
        /// and `filter` are 0 when absent (a `forall` has one at least).
        forall: struct { variables: Index, relation: Index, filter: Index, body: Index },
        /// `value` and `default` are 0 when
        /// absent (`count` has no value).
        reducer: struct { value: Index, variables: Index, body: Index, default: Index, end: TokenIndex },
    };
};

pub const Error = struct {
    tag: Tag,
    token: TokenIndex,
    expected_tag: ?Token.Tag = null,
    /// `reducer_for`: the reducer's name.
    reducer: ?TokenIndex = null,
    /// `term_as_condition`: the term's last token; `token` is its first.
    term_end: ?TokenIndex = null,
    /// `term_as_condition`: the term is a name, a field or a read, which
    /// may hold a bool.
    may_be_bool: bool = false,
    pub const Tag = enum {
        expected_token,
        expected_literal,
        expected_term,
        expected_comparison,
        /// `p(x) and n.icu`: a term where a condition belongs.
        term_as_condition,
        invalid_token,
        /// A definition with parameters whose body is literal rows.
        rows_need_headless,
        /// `module a::b;`
        file_module_qualified,
        objective_head,
        /// `minimize cost { a + b for a, b where ... }`: an objective is a term.
        objective_formula,
        /// `require name(...)` or `expect name(...)`: neither has a head.
        instances_head,
        /// `forall a, b in relation`: several variables need parentheses.
        tuple_parentheses,
        /// `forall x { ... }`: a `forall` states its domain.
        forall_domain,
        /// `forall k + 1 in r`: a binder declares names, not terms.
        binder_term,
        /// `min { ... else 0.0 } else 0.0`: a reducer takes one default.
        reducer_default_inside,
        /// A reducer's value is not followed by `for`; `reducer` names it.
        reducer_for,
        /// `c as f64 * x`: a cast as the operand of an operator, `-` or
        /// `else` needs parentheses; `token` is its `as`.
        cast_parentheses,
        /// `var x() -> (...)`: a decision without keys has no parentheses.
        empty_decision_keys,
        /// `forall x where sum { ... } > 0 { ... }`: an aggregate in a
        /// quantifier's filter needs parentheses; `token` is its name.
        aggregate_in_filter,
        /// A definition without parameters needs at least one row.
        empty_rows,
        /// A head parameter without `: type`; `token` follows the parameter.
        missing_parameter_type,
        /// `term: type` in an external reference; `token` is the colon.
        typed_external_column,
    };
};

pub const ParseOptions = struct {
    /// Off only to migrate sources written before head types were required
    /// (`mica fmt --add-types`); analysis then infers the missing types.
    require_parameter_types: bool = true,
};

/// Like std.zig.Ast.parse, syntax errors are stored in the returned tree.
/// Source must outlive the tree. Nodes are usable only when errors is empty.
pub fn parse(gpa: std.mem.Allocator, source: [:0]const u8) std.mem.Allocator.Error!Ast {
    return parseWithOptions(gpa, source, .{});
}

pub fn parseWithOptions(gpa: std.mem.Allocator, source: [:0]const u8, options: ParseOptions) std.mem.Allocator.Error!Ast {
    const status = progress.start("Parsing", 0);
    defer status.end();
    const block = profile.beginBlockWithBandwidth("ast.parse", source.len);
    defer profile.endBlock(block);
    var p = try Parse.init(gpa, source);
    defer p.deinit();
    p.require_parameter_types = options.require_parameter_types;
    p.parseRoot() catch |err| switch (err) {
        error.ParseError => {},
        error.OutOfMemory => return error.OutOfMemory,
    };
    return p.toAst();
}

pub fn deinit(tree: *Ast, gpa: std.mem.Allocator) void {
    tree.tokens.deinit(gpa);
    tree.nodes.deinit(gpa);
    tree.extra_data.deinit(gpa);
    tree.errors.deinit(gpa);
    tree.* = undefined;
}

pub fn node(tree: *const Ast, index: Node.Index) Node {
    return tree.nodes.get(index);
}

pub fn span(tree: *const Ast, range: Node.SubRange) []const Node.Index {
    return tree.extra_data.items[range.start..range.end];
}

pub fn tokenTag(tree: *const Ast, index: TokenIndex) Token.Tag {
    return tree.tokens.items[index].tag;
}

pub fn tokenStart(tree: *const Ast, index: TokenIndex) usize {
    return tree.tokens.items[index].loc.start;
}

pub fn tokenSlice(tree: *const Ast, index: TokenIndex) []const u8 {
    const loc = tree.tokens.items[index].loc;
    return tree.source[loc.start..loc.end];
}

pub fn nodeTag(tree: *const Ast, index: Node.Index) Node.Tag {
    return tree.nodes.items(.tag)[index];
}

pub fn nodeMainToken(tree: *const Ast, index: Node.Index) TokenIndex {
    return tree.nodes.items(.main_token)[index];
}

pub fn nodeData(tree: *const Ast, index: Node.Index) Node.Data {
    return tree.nodes.items(.data)[index];
}

pub fn rootDecls(tree: *const Ast) []const Node.Index {
    assert(tree.errors.items.len == 0);
    return tree.span(tree.nodeData(0).extra_range);
}

/// Returns the elements of a list node, or null for other node kinds.
pub fn listItems(tree: *const Ast, index: Node.Index) ?[]const Node.Index {
    return switch (tree.nodeTag(index)) {
        .root, .rows, .row, .relation_name, .variables, .tuple => tree.span(tree.nodeData(index).extra_range),
        else => null,
    };
}

/// High-level views hide extra_data ranges and the empty-body sentinel.
pub const full = struct {
    pub const Definition = struct {
        kind: Node.Tag,
        name: Node.Index,
        /// Identifiers, or typed_binding nodes for annotated parameters,
        /// either possibly in a key_binding (`key p: T`).
        parameters: []const Node.Index,
        body: ?Node.Index,
        decisions: []const Node.Index,
        standalone: bool,
        /// `def name { rows }`: no parameters; arity comes from the rows.
        headless: bool,
    };
    pub const Call = struct {
        name: Node.Index,
        arguments: []const Node.Index,
    };
    pub const Quantifier = struct {
        variables: []const Node.Index,
        /// `forall v in relation`, `exists (a, b) in relation`.
        relation: ?Node.Index,
        /// `forall v, w where filter`, `forall v in relation where filter`.
        filter: ?Node.Index = null,
        body: Node.Index,
    };
};

pub fn fullDefinition(tree: *const Ast, index: Node.Index) ?full.Definition {
    const kind = tree.nodeTag(index);
    switch (kind) {
        .definition, .var_decl, .require_decl, .minimize_decl, .maximize_decl, .output_decl, .insert_decl, .remove_decl, .update_decl, .expect_decl => {},
        else => return null,
    }
    const data = tree.nodeData(index).definition;
    return .{
        .kind = kind,
        .name = data.name,
        .parameters = if (data.variables == 0) &.{} else tree.listItems(data.variables).?,
        .body = if (data.body == 0) null else data.body,
        .decisions = tree.span(data.decisions),
        .standalone = tree.tokenTag(data.end) == .semicolon,
        .headless = data.variables == 0,
    };
}

pub fn fullCall(tree: *const Ast, index: Node.Index) ?full.Call {
    if (tree.nodeTag(index) != .call) return null;
    const data = tree.nodeData(index).call;
    return .{ .name = data.name, .arguments = tree.span(data.arguments) };
}

/// The relation and key terms of a `read` node.
pub fn fullRead(tree: *const Ast, index: Node.Index) ?full.Call {
    if (tree.nodeTag(index) != .read) return null;
    const data = tree.nodeData(index).call;
    return .{ .name = data.name, .arguments = tree.span(data.arguments) };
}

pub fn fullQuantifier(tree: *const Ast, index: Node.Index) ?full.Quantifier {
    return switch (tree.nodeTag(index)) {
        .exists, .forall => blk: {
            const data = tree.nodeData(index).forall;
            break :blk .{ .variables = tree.listItems(data.variables).?, .relation = if (data.relation == 0) null else data.relation, .filter = if (data.filter == 0) null else data.filter, .body = data.body };
        },
        else => null,
    };
}

/// The plain name of the aggregate `index` as written, `sum` or
/// `std::sum`, without spaces. Allocated in `gpa`, owned by the
/// caller.
pub fn aggregateName(tree: *const Ast, gpa: std.mem.Allocator, index: Node.Index) std.mem.Allocator.Error![]u8 {
    assert(tree.nodeTag(index) == .reducer);
    var name: std.ArrayList(u8) = .empty;
    errdefer name.deinit(gpa);
    var i = tree.nodeMainToken(index);
    while (true) : (i += 2) {
        assert(tree.tokenTag(i) == .identifier);
        try name.appendSlice(gpa, tree.tokenSlice(i));
        if (tree.tokenTag(i + 1) != .double_colon) break;
        try name.appendSlice(gpa, "::");
    }
    assert(tree.tokenTag(i + 1) == .brace_open);
    return name.toOwnedSlice(gpa);
}

pub fn firstToken(tree: *const Ast, index: Node.Index) TokenIndex {
    var current = index;
    while (true) {
        const n = tree.node(current);
        switch (n.tag) {
            .add, .subtract, .multiply, .divide, .remainder, .range, .range_domain, .range_binding, .defaulted, .field_default, .reducer_arguments, .implies, .logical_or, .logical_and, .equal, .not_equal, .less, .less_equal, .greater, .greater_equal, .field, .cast => current = n.data.node_and_node[0],
            else => return n.main_token,
        }
    }
}

/// Walks the right edge iteratively, including closing delimiters. No source
/// rescanning or recursion proportional to a flat expression chain is needed.
pub fn lastToken(tree: *const Ast, index: Node.Index) TokenIndex {
    var current = index;
    var offset: TokenIndex = 0;
    while (true) {
        const n = tree.node(current);
        switch (n.tag) {
            .root => return @intCast(tree.tokens.items.len - 1),
            .identifier, .integer, .float, .string, .boolean, .rest => return n.main_token + offset,
            .add, .subtract, .multiply, .divide, .remainder, .range, .range_domain, .range_binding, .defaulted, .field_default, .reducer_arguments, .implies, .logical_or, .logical_and, .equal, .not_equal, .less, .less_equal, .greater, .greater_equal, .field, .cast => current = n.data.node_and_node[1],
            .logical_not, .negate => current = n.data.node,
            .grouped => {
                offset += 1;
                current = n.data.node;
            },
            .definition, .var_decl, .require_decl, .minimize_decl, .maximize_decl, .output_decl, .insert_decl, .remove_decl, .update_decl, .entity_decl, .expect_decl => return n.data.definition.end + offset,
            .external => return n.data.external.end + offset,
            // A reducer's default may follow its braces.
            .reducer => if (n.data.reducer.default != 0 and tree.firstToken(n.data.reducer.default) > n.data.reducer.end) {
                current = n.data.reducer.default;
            } else return n.data.reducer.end + offset,
            .objective_value => return n.data.reducer.end + offset,
            .key_binding => current = n.data.node,
            .typed_binding => current = if (n.data.binding.value == 0) n.data.binding.name else n.data.binding.value,
            .rows => {
                const items = tree.span(n.data.extra_range);
                // A rows node cannot contain another rows node, so this call
                // introduces only constant extra stack depth.
                const end = tree.lastToken(items[items.len - 1]);
                return end + @as(TokenIndex, @intFromBool(tree.tokenTag(end + 1) == .semicolon)) + offset;
            },
            .row, .relation_name, .variables, .tuple => {
                const items = tree.span(n.data.extra_range);
                if (items.len == 0) return n.main_token + offset;
                if ((n.tag == .row and tree.tokenTag(n.main_token) == .paren_open) or n.tag == .tuple) offset += 1;
                if (n.tag == .relation_name and tree.tokenTag(tree.lastToken(items[items.len - 1]) + 1) == .bracket_close) offset += 1;
                current = items[items.len - 1];
            },
            .call, .read => return n.data.call.end + offset,
            .module_decl => return n.data.module_decl.end + offset,
            .use_decl => return n.data.use_decl.end + offset,
            .use_tree => {
                const items = tree.span(n.data.use_tree.items);
                if (n.data.use_tree.alias != 0) {
                    current = n.data.use_tree.alias;
                } else if (items.len == 0) {
                    current = n.data.use_tree.path;
                } else {
                    // The `}` after the last tree, past a trailing comma.
                    const end = tree.lastToken(items[items.len - 1]) + 1;
                    return end + @as(TokenIndex, @intFromBool(tree.tokenTag(end) == .comma)) + offset;
                }
            },
            .file_module => return tree.lastToken(n.data.node) + 1 + offset,
            .exists, .forall => current = n.data.forall.body,
        }
    }
}

/// Half-open byte range. Root covers the whole file, including trivia.
pub fn nodeLocation(tree: *const Ast, index: Node.Index) Token.Loc {
    if (index == 0) return .{ .start = 0, .end = tree.source.len };
    return .{
        .start = tree.tokenStart(tree.firstToken(index)),
        .end = tree.tokens.items[tree.lastToken(index)].loc.end,
    };
}

pub fn getNodeSource(tree: *const Ast, index: Node.Index) []const u8 {
    const loc = tree.nodeLocation(index);
    return tree.source[loc.start..loc.end];
}

pub const Location = struct {
    /// Zero-based line and byte column (not Unicode display width).
    line: usize,
    column: usize,
    line_start: usize,
    /// Excludes the line terminator, including both bytes of CRLF.
    line_end: usize,
};

/// O(source prefix length); intended for diagnostics, not per-token iteration.
/// Accepts EOF and recognizes LF, CRLF, and lone CR line endings.
pub fn tokenLocation(tree: *const Ast, index: TokenIndex) Location {
    const start = tree.tokenStart(index);
    var line: usize = 0;
    var line_start: usize = 0;
    var i: usize = 0;
    while (i < start) {
        if (tree.source[i] == '\r' or tree.source[i] == '\n') {
            if (tree.source[i] == '\r' and i + 1 < start and tree.source[i + 1] == '\n') i += 1;
            line += 1;
            line_start = i + 1;
        }
        i += 1;
    }
    var line_end = start;
    while (line_end < tree.source.len and tree.source[line_end] != '\r' and tree.source[line_end] != '\n') : (line_end += 1) {}
    return .{ .line = line, .column = start - line_start, .line_start = line_start, .line_end = line_end };
}

pub fn tokensOnSameLine(tree: *const Ast, a: TokenIndex, b: TokenIndex) bool {
    const text = tree.source[@min(tree.tokenStart(a), tree.tokenStart(b))..@max(tree.tokenStart(a), tree.tokenStart(b))];
    for (text) |c| if (c == '\r' or c == '\n') return false;
    return true;
}

pub fn renderError(tree: *const Ast, diagnostic: Error, writer: *std.Io.Writer) std.Io.Writer.Error!void {
    switch (diagnostic.tag) {
        .invalid_token => return writer.writeAll("invalid token"),
        .forall_domain => return writer.writeAll("a `forall` states its domain: forall x in relation { ... }, or forall x, y where formula { ... }"),
        .binder_term => return writer.writeAll("`forall`, `exists` and `for` declare variables: write names here, e.g. forall k in r { ... } or forall (a, b) in r { ... }; to test a term, write `k + 1 in r` as a formula, e.g. after `where`"),
        .reducer_default_inside => return writer.writeAll("a reducer's default follows its braces: `min { ... } else 0.0`"),
        .tuple_parentheses => return writer.writeAll("`in` binds one variable, or several in parentheses: forall (a, b) in relation { ... }; `forall a, b where ...` takes a filter"),
        .instances_head => return writer.writeAll("a requirement or expectation has no head: `forall` states its instances, e.g. require cap { forall m in machine { load[m] <= machine[m] } }, or forall m, h where machine(m, h) { ... }"),
        .objective_head => return writer.writeAll("an objective has no head: its body is its value, e.g. minimize cost { sum { price[k] * buy[k] for k } }, or minimize cost { fixed + running }"),
        .objective_formula => return writer.writeAll("an objective is one term, without `for` or `where`: add up values over rows in a sum, e.g. minimize cost { fixed + sum { price[k] * buy[k] for k in item } }, and define a relation for anything else"),
        .file_module_qualified => return writer.writeAll("a file module is one name, e.g. `module data;` for data.mica; nest files by declaring `module inner;` in data.mica"),
        .rows_need_headless => return writer.writeAll("literal rows belong in a definition, e.g. def prices(key item: i64, price: f64) { (1, 5.0); (2, 7.5) }"),
        .empty_rows => return writer.writeAll("a definition without parameters lists literal rows and needs at least one; arity comes from the rows"),
        .missing_parameter_type => {
            const name = tree.tokenSlice(diagnostic.token - 1);
            return writer.print("head parameter '{s}' needs a type, e.g. {s}: i64; `mica fmt --add-types` adds inferred ones", .{ name, name });
        },
        .typed_external_column => return writer.writeAll("external columns take their types from the definition; remove the `: type`"),
        .reducer_for => {
            const name = tree.tokenSlice(diagnostic.reducer.?);
            return writer.print("expected 'for', found {s}: '{s} {{' starts an aggregate, {s} {{ value for x where ... }}", .{ tokenSymbol(tree.tokenTag(diagnostic.token)), name, name });
        },
        .empty_decision_keys => return writer.writeAll("a decision without keys has no parentheses: var makespan -> (time: continuous)"),
        .term_as_condition => {
            const start = tree.tokenStart(diagnostic.token);
            const end = diagnostic.term_end.?;
            const term = tree.source[start .. tree.tokenStart(end) + tree.tokenSlice(end).len];
            const shown = term.len <= 40 and std.mem.indexOfAny(u8, term, "\r\n") == null;
            if (shown) try writer.print("expected a condition, found the value `{s}`", .{term}) else try writer.writeAll("expected a condition, found a value");
            try writer.writeAll(": a condition compares terms (`a = b`, `a < b`) or calls a relation");
            if (!diagnostic.may_be_bool) return;
            if (shown) return writer.print("; for a bool, write `{s} = true`", .{term});
            return writer.writeAll("; for a bool, compare it with `true`");
        },
        .cast_parentheses => return writer.writeAll("a cast inside arithmetic, `-` or `else` needs parentheses, so it is clear what it converts: `(c as f64) * x`, `(a + b) as f64`, `-(x as f64)`"),
        .aggregate_in_filter => {
            const name = tree.tokenSlice(diagnostic.token);
            return writer.print("an aggregate in the filter of a `forall` or `exists` needs parentheses, ({s} {{ ... }}): there `{{` starts the body", .{name});
        },
        else => {},
    }
    const expected = switch (diagnostic.tag) {
        .expected_token => tokenSymbol(diagnostic.expected_tag.?),
        .expected_literal => "literal",
        .expected_term => "identifier or literal",
        .expected_comparison => "comparison operator",
        .invalid_token, .term_as_condition, .file_module_qualified, .rows_need_headless, .objective_head, .objective_formula, .instances_head, .tuple_parentheses, .forall_domain, .binder_term, .reducer_default_inside, .reducer_for, .empty_decision_keys, .aggregate_in_filter, .empty_rows, .missing_parameter_type, .typed_external_column, .cast_parentheses => unreachable,
    };
    const found = tree.tokenTag(diagnostic.token);
    try writer.print("expected {s}, found {s}", .{ expected, tokenSymbol(found) });
    // `def count(key: i64)`: a keyword where a name belongs.
    if (diagnostic.tag == .expected_token and diagnostic.expected_tag.? == .identifier and isKeyword(found))
        try writer.print("; {s} is a keyword and cannot be a name", .{tokenSymbol(found)});
}

fn isKeyword(tag: Token.Tag) bool {
    return std.mem.startsWith(u8, @tagName(tag), "keyword_");
}

fn tokenSymbol(tag: Token.Tag) []const u8 {
    return switch (tag) {
        .identifier => "identifier",
        .double_colon => "'::'",
        .keyword_module => "'module'",
        .keyword_use => "'use'",
        .integer => "integer",
        .float => "float",
        .string => "string",
        .keyword_def => "'def'",
        .keyword_var => "'var'",
        .keyword_require => "'require'",
        .keyword_minimize => "'minimize'",
        .keyword_maximize => "'maximize'",
        .keyword_output => "'output'",
        .arrow => "'->'",
        .at => "'@'",
        .keyword_and => "'and'",
        .keyword_or => "'or'",
        .keyword_not => "'not'",
        .keyword_exists => "'exists'",
        .keyword_forall => "'forall'",
        .keyword_in => "'in'",
        .keyword_for => "'for'",
        .keyword_where => "'where'",
        .keyword_else => "'else'",
        .keyword_true => "'true'",
        .keyword_false => "'false'",
        .keyword_implies => "'implies'",
        .keyword_entity => "'entity'",
        .keyword_expect => "'expect'",
        .keyword_insert => "'insert'",
        .keyword_remove => "'remove'",
        .keyword_update => "'update'",
        .keyword_key => "'key'",
        .keyword_as => "'as'",
        .brace_open => "'{'",
        .brace_close => "'}'",
        .paren_open => "'('",
        .paren_close => "')'",
        .comma => "','",
        .semicolon => "';'",
        .colon => "':'",
        .bracket_open => "'['",
        .bracket_close => "']'",
        .equal => "'='",
        .not_equal => "'!='",
        .less => "'<'",
        .less_equal => "'<='",
        .greater => "'>'",
        .greater_equal => "'>='",
        .range => "'..'",
        .period => "'.'",
        .plus => "'+'",
        .minus => "'-'",
        .star => "'*'",
        .slash => "'/'",
        .percent => "'%'",
        .invalid => "invalid token",
        .eof => "end of file",
    };
}

test "module declarations and qualified names retain exact source ranges" {
    var tree = try Ast.parse(std.testing.allocator, "module app :: data { use std::math::{sqrt,exp}; def doc(x: i64) { x = 1 } } def out(x: i64) { app :: data :: doc(x) }");
    defer tree.deinit(std.testing.allocator);
    try std.testing.expectEqual(@as(usize, 0), tree.errors.items.len);
    const declarations = tree.rootDecls();
    try std.testing.expectEqual(@as(usize, 2), declarations.len);
    const ns = tree.node(declarations[0]).data.module_decl;
    try std.testing.expectEqualStrings("app :: data", tree.getNodeSource(ns.name));
    try std.testing.expectEqualStrings("module app :: data { use std::math::{sqrt,exp}; def doc(x: i64) { x = 1 } }", tree.getNodeSource(declarations[0]));
    const children = tree.span(ns.declarations);
    try std.testing.expectEqualStrings("use std::math::{sqrt,exp};", tree.getNodeSource(children[0]));
    const call = tree.fullCall(tree.fullDefinition(declarations[1]).?.body.?).?;
    try std.testing.expectEqualStrings("app :: data :: doc", tree.getNodeSource(call.name));
}

test "model declaration views preserve keys decisions and exact source ranges" {
    const source =
        \\var choice(w: i64, t: i64) -> (x: binary) { candidate(w, t) }
        \\var timing(t: i64) -> (start: continuous, end: continuous) { task(t) }
        \\var scalar -> (x: integer);
        \\require bound { exists x { scalar(x) and x >= 0 } }
        \\minimize cost { scalar[] }
        \\maximize reward { scalar[] }
        \\def worker(w: i64) { @"duckdb://planning.workers"(w, _, 1) }
        \\require ordered { forall t in task { exists s, e { timing(t, s, e) and e >= s } } }
    ;
    var tree = try Ast.parse(std.testing.allocator, source);
    defer tree.deinit(std.testing.allocator);
    try std.testing.expectEqual(@as(usize, 0), tree.errors.items.len);
    const declarations = tree.rootDecls();
    try std.testing.expectEqual(@as(usize, 8), declarations.len);
    var lines = std.mem.splitScalar(u8, source, '\n');
    for (declarations) |decl| {
        try std.testing.expectEqualStrings(lines.next().?, tree.getNodeSource(decl));
    }
    const choice = tree.fullDefinition(declarations[0]).?;
    try std.testing.expectEqual(@as(usize, 3), choice.parameters.len);
    try std.testing.expectEqual(@as(usize, 1), choice.decisions.len);
    try std.testing.expectEqualStrings("binary", tree.getNodeSource(tree.nodeData(choice.decisions[0]).binding.value));
    const timing = tree.fullDefinition(declarations[1]).?;
    try std.testing.expectEqual(@as(usize, 2), timing.decisions.len);
    try std.testing.expectEqualStrings("start: continuous", tree.getNodeSource(timing.decisions[0]));
    const scalar = tree.fullDefinition(declarations[2]).?;
    try std.testing.expect(scalar.standalone and scalar.body == null);
    try std.testing.expectEqual(@as(usize, 0), tree.fullDefinition(declarations[3]).?.parameters.len);
    const external = tree.fullDefinition(declarations[6]).?.body.?;
    try std.testing.expectEqualStrings("@\"duckdb://planning.workers\"(w, _, 1)", tree.getNodeSource(external));
    const arguments = tree.span(tree.nodeData(external).external.arguments);
    try std.testing.expectEqualStrings("_", tree.getNodeSource(arguments[1]));
    try std.testing.expectEqualStrings("1", tree.getNodeSource(arguments[2]));
    const ordered = tree.fullDefinition(declarations[7]).?;
    try std.testing.expectEqual(@as(usize, 0), ordered.parameters.len);
    try std.testing.expectEqualStrings("forall t in task { exists s, e { timing(t, s, e) and e >= s } }", tree.getNodeSource(ordered.body.?));
}

test "views and exact source ranges" {
    const source = "// header\ndef ns :: p(x: i64,y: i64) { (x=1 and y=2) or (x=3 and y=4) }\ndef empty(x: i64) {}\n" ++
        "def q(x: i64) { exists y {ns::p(x,y) and not x = 0} }\n" ++
        "def r(x: i64) { forall y in ns::p {x < y or x >= 2} }\n";
    var tree = try Ast.parse(std.testing.allocator, source);
    defer tree.deinit(std.testing.allocator);
    try std.testing.expectEqual(@as(usize, 0), tree.errors.items.len);
    const defs = tree.rootDecls();
    try std.testing.expectEqual(@as(usize, 4), defs.len);
    const first = tree.fullDefinition(defs[0]).?;
    try std.testing.expectEqualStrings("ns :: p", tree.getNodeSource(first.name));
    try std.testing.expectEqual(@as(usize, 2), first.parameters.len);
    try std.testing.expectEqualStrings("y", tree.tokenSlice(tree.nodeMainToken(first.parameters[1])));
    try std.testing.expectEqualStrings("(x=1 and y=2) or (x=3 and y=4)", tree.getNodeSource(first.body.?));
    const branches = tree.nodeData(first.body.?).node_and_node;
    try std.testing.expectEqualStrings("(x=1 and y=2)", tree.getNodeSource(branches[0]));
    try std.testing.expectEqualStrings("def empty(x: i64) {}", tree.getNodeSource(defs[1]));
    try std.testing.expect(tree.fullDefinition(defs[1]).?.body == null);
    const exists = tree.fullQuantifier(tree.fullDefinition(defs[2]).?.body.?).?;
    try std.testing.expectEqual(@as(usize, 1), exists.variables.len);
    try std.testing.expect(exists.relation == null);
    try std.testing.expectEqualStrings("{ns::p(x,y) and not x = 0}", tree.getNodeSource(exists.body));
    const conjunction = tree.nodeData(exists.body).node;
    const call_index = tree.nodeData(conjunction).node_and_node[0];
    const call = tree.fullCall(call_index).?;
    try std.testing.expectEqualStrings("ns::p(x,y)", tree.getNodeSource(call_index));
    try std.testing.expectEqual(@as(usize, 2), call.arguments.len);
    try std.testing.expectEqualStrings("not x = 0", tree.getNodeSource(tree.nodeData(conjunction).node_and_node[1]));
    const forall = tree.fullQuantifier(tree.fullDefinition(defs[3]).?.body.?).?;
    try std.testing.expectEqualStrings("y", tree.getNodeSource(forall.variables[0]));
    try std.testing.expectEqualStrings("ns::p", tree.getNodeSource(forall.relation.?));
    try std.testing.expect(tree.fullCall(defs[0]) == null);
    try std.testing.expect(tree.fullDefinition(call_index) == null);
    try std.testing.expect(tree.fullQuantifier(call_index) == null);
    try std.testing.expect(tree.listItems(call_index) == null);
    try std.testing.expectEqualStrings(source, tree.getNodeSource(0));
    for (1..tree.nodes.len) |i| {
        const index: Node.Index = @intCast(i);
        try std.testing.expect(tree.firstToken(index) <= tree.nodeMainToken(index));
        try std.testing.expect(tree.nodeMainToken(index) <= tree.lastToken(index));
        try std.testing.expect(tree.nodeLocation(index).end <= source.len);
    }
}

test "scalar rows, nested groups, and empty files" {
    for ([_][:0]const u8{ "", "// comment\n", "def p(x: i64) { x = 1 }", "def p(x: i64) { ((x = 1)) }" }) |source| {
        var tree = try Ast.parse(std.testing.allocator, source);
        defer tree.deinit(std.testing.allocator);
        try std.testing.expectEqual(@as(usize, 0), tree.errors.items.len);
        try std.testing.expectEqualStrings(source, tree.getNodeSource(0));
        for (tree.rootDecls()) |decl| {
            try std.testing.expectEqualStrings(source, tree.getNodeSource(decl));
        }
        try std.testing.expectEqual(Token.Tag.eof, tree.tokenTag(tree.lastToken(0)));
        try std.testing.expectEqualStrings("", tree.tokenSlice(tree.lastToken(0)));
    }
}

test "diagnostics and CRLF, CR, LF, and EOF locations" {
    var tree = try Ast.parse(std.testing.allocator, "// header\r\ndef p(x: i64) {\r  x =\n}");
    defer tree.deinit(std.testing.allocator);
    const diagnostic = tree.errors.items[0];
    const loc = tree.tokenLocation(diagnostic.token);
    try std.testing.expectEqual(@as(usize, 3), loc.line);
    try std.testing.expectEqual(@as(usize, 0), loc.column);
    try std.testing.expectEqualStrings("}", tree.source[loc.line_start..loc.line_end]);
    try std.testing.expect(!tree.tokensOnSameLine(0, diagnostic.token));
    try std.testing.expect(tree.tokensOnSameLine(0, 1));
    var buffer: [128]u8 = undefined;
    var writer = std.Io.Writer.fixed(&buffer);
    try tree.renderError(diagnostic, &writer);
    try std.testing.expectEqualStrings("expected identifier or literal, found '}'", writer.buffered());

    var eof_tree = try Ast.parse(std.testing.allocator, "def p(x: i64) {\n");
    defer eof_tree.deinit(std.testing.allocator);
    const eof = eof_tree.errors.items[0];
    try std.testing.expectEqual(@as(usize, 1), eof_tree.tokenLocation(eof.token).line);
    try std.testing.expectEqual(@as(usize, 0), eof_tree.tokenLocation(eof.token).column);
    writer = std.Io.Writer.fixed(&buffer);
    try eof_tree.renderError(eof, &writer);
    try std.testing.expectEqualStrings("expected identifier or literal, found end of file", writer.buffered());

    var missing = try Ast.parse(std.testing.allocator, "def p x");
    defer missing.deinit(std.testing.allocator);
    writer = std.Io.Writer.fixed(&buffer);
    try missing.renderError(missing.errors.items[0], &writer);
    try std.testing.expectEqualStrings("expected '(', found identifier", writer.buffered());
}
