//! The grammar of `src/language/mica.ebnf`, read from the file itself so that
//! fuzzing generates from, and recognizes with, exactly the grammar the
//! language documents.
//!
//! The EBNF has two levels. Lexical rules (`identifier`, `integer`, `float`,
//! `string` and the rules only they reach) spell one token from characters;
//! every other rule is a sequence of tokens. A generator (`syntax_fuzz.zig`)
//! emits a token per terminal and per lexical rule. `recognize` decides
//! whether a token sequence (as `Tokenizer` splits a source) is a `program`,
//! with an Earley parser over the token-level rules.
//!
//! Lifetimes: `init` copies nothing it is given; every node, name and
//! production lives in the arena that `deinit` frees. `source` must outlive
//! the grammar (terminals and rule names are slices of it).
const std = @import("std");
const assert = std.debug.assert;
const Allocator = std.mem.Allocator;

const Ebnf = @This();

arena: std.heap.ArenaAllocator,
/// Rules in file order; a rule's expression is `nodes[rule.body]`.
rules: []const Rule,
nodes: []const Node,
/// The fewest nested nodes any derivation of a node expands. A generator
/// that ran out of budget takes the shallowest alternative, which ends.
min_height: []const u32,
/// Which rules spell a token from characters.
lexical: []const bool,
/// The terminals of the `keyword` rule, which identifiers exclude.
keywords: []const []const u8,
/// Every distinct token-level terminal (quoted text outside lexical rules).
terminals: []const []const u8,
/// The nodes `program` reaches without entering a lexical rule: those a
/// token sequence is made of.
token_nodes: []const NodeIndex,
/// The alternatives of every choice, option (absent, present) and
/// repetition (none, some) are numbered from `alternative_base[node]`, for
/// coverage; `alternatives` counts them all.
alternative_base: []const u32,
alternatives: u32,
/// The rule each node is part of.
owner: []const RuleIndex,
start: RuleIndex,
/// The BNF that `recognize` parses with: `productions[i]` rewrites `lhs[i]`.
bnf: Bnf,

pub const RuleIndex = enum(u32) { _ };
pub const NodeIndex = enum(u32) { _ };

pub const Rule = struct {
    name: []const u8,
    body: NodeIndex,
};

pub const Node = union(enum) {
    /// Quoted text.
    terminal: []const u8,
    /// `? ... ?`: described in prose; the generator knows each.
    special: []const u8,
    rule: RuleIndex,
    /// `EOF`: the end of the source, a name no rule defines.
    end,
    sequence: []const NodeIndex,
    choice: []const NodeIndex,
    optional: NodeIndex,
    repeat: NodeIndex,
};

/// Lexical classes: a token of one of these kinds stands for the rule of the
/// same name.
pub const Lexical = enum { identifier, integer, float, string };

pub const Error = error{ OutOfMemory, InvalidGrammar };

pub fn init(gpa: Allocator, source: []const u8) Error!Ebnf {
    var arena = std.heap.ArenaAllocator.init(gpa);
    errdefer arena.deinit();
    const a = arena.allocator();
    var reader: Reader = .{ .a = a, .source = source };
    while (true) {
        reader.skip();
        if (reader.index == source.len) break;
        const name = try reader.name();
        try reader.expect('=');
        const body = try reader.choice();
        try reader.expect(';');
        try reader.rules.append(a, .{ .name = name, .body = body });
    }
    try reader.resolve();
    const rules = reader.rules.items;
    const nodes = reader.nodes.items;

    var grammar: Ebnf = .{
        .arena = undefined,
        .rules = rules,
        .nodes = nodes,
        .min_height = undefined,
        .lexical = undefined,
        .keywords = undefined,
        .terminals = undefined,
        .token_nodes = undefined,
        .alternative_base = undefined,
        .alternatives = undefined,
        .owner = undefined,
        .start = rule(rules, "program") orelse return error.InvalidGrammar,
        .bnf = undefined,
    };
    // Lexical: the classes and every rule they reach.
    const lexical = try a.alloc(bool, rules.len);
    @memset(lexical, false);
    for (std.enums.values(Lexical)) |class| {
        const index = rule(rules, @tagName(class)) orelse return error.InvalidGrammar;
        markLexical(rules, nodes, lexical, index);
    }
    grammar.lexical = lexical;
    try grammar.measure(a);
    const keyword = rule(rules, "keyword") orelse return error.InvalidGrammar;
    var keywords: std.ArrayList([]const u8) = .empty;
    switch (nodes[@intFromEnum(rules[@intFromEnum(keyword)].body)]) {
        .choice => |alternatives| for (alternatives) |alternative| switch (nodes[@intFromEnum(alternative)]) {
            .terminal => |text| try keywords.append(a, text),
            else => return error.InvalidGrammar,
        },
        else => return error.InvalidGrammar,
    }
    grammar.keywords = keywords.items;
    const reached = try a.alloc(bool, nodes.len);
    @memset(reached, false);
    var stack: std.ArrayList(NodeIndex) = .empty;
    try stack.append(a, rules[@intFromEnum(grammar.start)].body);
    var token_nodes: std.ArrayList(NodeIndex) = .empty;
    while (stack.pop()) |index| {
        if (reached[@intFromEnum(index)]) continue;
        reached[@intFromEnum(index)] = true;
        try token_nodes.append(a, index);
        switch (nodes[@intFromEnum(index)]) {
            .terminal, .special, .end => {},
            .rule => |r| if (!lexical[@intFromEnum(r)]) try stack.append(a, rules[@intFromEnum(r)].body),
            .sequence, .choice => |children| try stack.appendSlice(a, children),
            .optional, .repeat => |child| try stack.append(a, child),
        }
    }
    grammar.token_nodes = token_nodes.items;
    const base = try a.alloc(u32, nodes.len);
    var count: u32 = 0;
    for (nodes, base) |n, *b| {
        b.* = count;
        count += switch (n) {
            .choice => |alternatives| @intCast(alternatives.len),
            .optional, .repeat => 2,
            else => 0,
        };
    }
    grammar.alternative_base = base;
    grammar.alternatives = count;
    const owner = try a.alloc(RuleIndex, nodes.len);
    for (rules, 0..) |r, i| markOwner(nodes, owner, r.body, @enumFromInt(i));
    grammar.owner = owner;
    grammar.bnf = try Bnf.init(a, &grammar);
    grammar.terminals = grammar.bnf.terminals;
    grammar.arena = arena;
    return grammar;
}

pub fn deinit(grammar: *Ebnf) void {
    grammar.arena.deinit();
    grammar.* = undefined;
}

pub fn ruleNamed(grammar: *const Ebnf, name: []const u8) ?RuleIndex {
    return rule(grammar.rules, name);
}

pub fn node(grammar: *const Ebnf, index: NodeIndex) Node {
    return grammar.nodes[@intFromEnum(index)];
}

pub fn ruleOf(grammar: *const Ebnf, index: RuleIndex) Rule {
    return grammar.rules[@intFromEnum(index)];
}

pub fn isKeyword(grammar: *const Ebnf, text: []const u8) bool {
    for (grammar.keywords) |keyword| if (std.mem.eql(u8, keyword, text)) return true;
    return false;
}

fn rule(rules: []const Rule, name: []const u8) ?RuleIndex {
    for (rules, 0..) |r, i| if (std.mem.eql(u8, r.name, name)) return @enumFromInt(i);
    return null;
}

fn markOwner(nodes: []const Node, owner: []RuleIndex, index: NodeIndex, r: RuleIndex) void {
    owner[@intFromEnum(index)] = r;
    switch (nodes[@intFromEnum(index)]) {
        .terminal, .special, .end, .rule => {},
        .sequence, .choice => |children| for (children) |child| markOwner(nodes, owner, child, r),
        .optional, .repeat => |child| markOwner(nodes, owner, child, r),
    }
}

/// The alternative numbered `id` (see `alternative_base`), in EBNF and cut
/// to a line: `rule: text`.
pub fn describeAlternative(grammar: *const Ebnf, out: *std.Io.Writer, id: u32) std.Io.Writer.Error!void {
    var index: usize = grammar.nodes.len;
    while (index > 0) {
        index -= 1;
        if (grammar.alternative_base[index] <= id and switch (grammar.nodes[index]) {
            .choice, .optional, .repeat => true,
            else => false,
        }) break;
    }
    const n = grammar.nodes[index];
    const offset = id - grammar.alternative_base[index];
    try out.print("{s}: ", .{grammar.rules[@intFromEnum(grammar.owner[index])].name});
    var buffer: [100]u8 = undefined;
    var text: std.Io.Writer = .fixed(&buffer);
    // A full buffer cuts the text.
    switch (n) {
        .choice => |alternatives| grammar.writeNode(&text, alternatives[offset]) catch {},
        .optional => |child| {
            text.writeAll(if (offset == 0) "without [ " else "with [ ") catch {};
            grammar.writeNode(&text, child) catch {};
            text.writeAll(" ]") catch {};
        },
        .repeat => |child| {
            text.writeAll(if (offset == 0) "no { " else "some { ") catch {};
            grammar.writeNode(&text, child) catch {};
            text.writeAll(" }") catch {};
        },
        else => unreachable,
    }
    try out.writeAll(text.buffered());
    if (text.end == buffer.len) try out.writeAll(" ...");
}

fn writeNode(grammar: *const Ebnf, out: *std.Io.Writer, index: NodeIndex) std.Io.Writer.Error!void {
    switch (grammar.nodes[@intFromEnum(index)]) {
        .terminal => |text| try out.print("\"{s}\"", .{text}),
        .special => |text| try out.print("? {s} ?", .{text}),
        .end => try out.writeAll("EOF"),
        .rule => |r| try out.writeAll(grammar.rules[@intFromEnum(r)].name),
        .sequence => |children| for (children, 0..) |child, i| {
            if (i != 0) try out.writeAll(", ");
            try grammar.writeGrouped(out, child);
        },
        .choice => |children| for (children, 0..) |child, i| {
            if (i != 0) try out.writeAll(" | ");
            try grammar.writeGrouped(out, child);
        },
        .optional => |child| {
            try out.writeAll("[ ");
            try grammar.writeNode(out, child);
            try out.writeAll(" ]");
        },
        .repeat => |child| {
            try out.writeAll("{ ");
            try grammar.writeNode(out, child);
            try out.writeAll(" }");
        },
    }
}

fn writeGrouped(grammar: *const Ebnf, out: *std.Io.Writer, index: NodeIndex) std.Io.Writer.Error!void {
    const grouped = switch (grammar.nodes[@intFromEnum(index)]) {
        .sequence, .choice => true,
        else => false,
    };
    if (grouped) try out.writeAll("( ");
    try grammar.writeNode(out, index);
    if (grouped) try out.writeAll(" )");
}

fn markLexical(rules: []const Rule, nodes: []const Node, lexical: []bool, index: RuleIndex) void {
    if (lexical[@intFromEnum(index)]) return;
    lexical[@intFromEnum(index)] = true;
    markNode(rules, nodes, lexical, rules[@intFromEnum(index)].body);
}

fn markNode(rules: []const Rule, nodes: []const Node, lexical: []bool, index: NodeIndex) void {
    switch (nodes[@intFromEnum(index)]) {
        .terminal, .special, .end => {},
        .rule => |r| markLexical(rules, nodes, lexical, r),
        .sequence, .choice => |children| for (children) |child| markNode(rules, nodes, lexical, child),
        .optional, .repeat => |child| markNode(rules, nodes, lexical, child),
    }
}

/// The least fixed point of `min_height`.
fn measure(grammar: *Ebnf, a: Allocator) Allocator.Error!void {
    const infinite = std.math.maxInt(u32);
    const height = try a.alloc(u32, grammar.nodes.len);
    @memset(height, infinite);
    var changed = true;
    while (changed) {
        changed = false;
        for (grammar.nodes, 0..) |n, i| {
            const h: u32 = switch (n) {
                .terminal, .special, .end, .optional, .repeat => 1,
                .rule => |r| height[@intFromEnum(grammar.rules[@intFromEnum(r)].body)] +| 1,
                .sequence => |children| blk: {
                    var deepest: u32 = 0;
                    for (children) |child| deepest = @max(deepest, height[@intFromEnum(child)]);
                    break :blk deepest +| 1;
                },
                .choice => |children| blk: {
                    var shallowest: u32 = infinite;
                    for (children) |child| shallowest = @min(shallowest, height[@intFromEnum(child)]);
                    break :blk shallowest +| 1;
                },
            };
            if (h < height[i]) {
                height[i] = h;
                changed = true;
            }
        }
    }
    grammar.min_height = height;
}

/// Reads the EBNF notation of `mica.ebnf`: `name = expression ;`, with `,`
/// sequence, `|` choice, `[ ]` option, `{ }` repetition, `( )` grouping,
/// quoted terminals, `? ?` special sequences and `(* *)` comments.
const Reader = struct {
    a: Allocator,
    source: []const u8,
    index: usize = 0,
    rules: std.ArrayList(Rule) = .empty,
    nodes: std.ArrayList(Node) = .empty,
    /// Names read before every rule is known: `nodes[i]` names `names[j]`.
    references: std.ArrayList(struct { node: NodeIndex, name: []const u8 }) = .empty,

    fn skip(r: *Reader) void {
        while (r.index < r.source.len) {
            if (std.ascii.isWhitespace(r.source[r.index])) {
                r.index += 1;
            } else if (std.mem.startsWith(u8, r.source[r.index..], "(*")) {
                const end = std.mem.indexOfPos(u8, r.source, r.index + 2, "*)") orelse r.source.len - 2;
                r.index = end + 2;
            } else break;
        }
    }

    fn peek(r: *Reader) ?u8 {
        r.skip();
        return if (r.index < r.source.len) r.source[r.index] else null;
    }

    fn expect(r: *Reader, byte: u8) Error!void {
        if (r.peek() != byte) return r.fail("expected '{c}'", .{byte});
        r.index += 1;
    }

    fn fail(r: *Reader, comptime message: []const u8, args: anytype) error{InvalidGrammar} {
        const line = std.mem.count(u8, r.source[0..@min(r.index, r.source.len)], "\n") + 1;
        std.debug.print("mica.ebnf:{d}: " ++ message ++ "\n", .{line} ++ args);
        return error.InvalidGrammar;
    }

    fn name(r: *Reader) Error![]const u8 {
        r.skip();
        const start = r.index;
        while (r.index < r.source.len and (std.ascii.isAlphanumeric(r.source[r.index]) or r.source[r.index] == '-' or r.source[r.index] == '_')) r.index += 1;
        if (start == r.index) return r.fail("expected a rule name", .{});
        return r.source[start..r.index];
    }

    fn add(r: *Reader, n: Node) Allocator.Error!NodeIndex {
        try r.nodes.append(r.a, n);
        return @enumFromInt(r.nodes.items.len - 1);
    }

    fn choice(r: *Reader) Error!NodeIndex {
        var alternatives: std.ArrayList(NodeIndex) = .empty;
        try alternatives.append(r.a, try r.sequence());
        while (r.peek() == '|') {
            r.index += 1;
            try alternatives.append(r.a, try r.sequence());
        }
        if (alternatives.items.len == 1) return alternatives.items[0];
        return r.add(.{ .choice = alternatives.items });
    }

    fn sequence(r: *Reader) Error!NodeIndex {
        var items: std.ArrayList(NodeIndex) = .empty;
        try items.append(r.a, try r.item());
        while (r.peek() == ',') {
            r.index += 1;
            try items.append(r.a, try r.item());
        }
        if (items.items.len == 1) return items.items[0];
        return r.add(.{ .sequence = items.items });
    }

    fn item(r: *Reader) Error!NodeIndex {
        const byte = r.peek() orelse return r.fail("unexpected end", .{});
        switch (byte) {
            '"', '\'', '?' => {
                const end = std.mem.indexOfScalarPos(u8, r.source, r.index + 1, byte) orelse return r.fail("unterminated", .{});
                const text = r.source[r.index + 1 .. end];
                r.index = end + 1;
                if (byte == '?') return r.add(.{ .special = std.mem.trim(u8, text, " ") });
                if (text.len == 0) return r.fail("empty terminal", .{});
                return r.add(.{ .terminal = text });
            },
            '[', '{', '(' => {
                r.index += 1;
                const inner = try r.choice();
                try r.expect(switch (byte) {
                    '[' => ']',
                    '{' => '}',
                    else => ')',
                });
                return switch (byte) {
                    '[' => r.add(.{ .optional = inner }),
                    '{' => r.add(.{ .repeat = inner }),
                    else => inner,
                };
            },
            else => {
                const text = try r.name();
                const index = try r.add(.end);
                try r.references.append(r.a, .{ .node = index, .name = text });
                return index;
            },
        }
    }

    fn resolve(r: *Reader) Error!void {
        for (r.references.items) |reference| {
            if (rule(r.rules.items, reference.name)) |index| {
                r.nodes.items[@intFromEnum(reference.node)] = .{ .rule = index };
            } else if (!std.mem.eql(u8, reference.name, "EOF")) {
                std.debug.print("mica.ebnf: '{s}' names no rule\n", .{reference.name});
                return error.InvalidGrammar;
            }
        }
    }
};

/// The token-level grammar as BNF: each EBNF node above a lexical rule is a
/// nonterminal (an option `N = ε | x`, a repetition `N = ε | x N`).
/// Terminals are the quoted texts and the four lexical classes.
pub const Bnf = struct {
    /// Symbols below `terminals.len` are terminals; the rest are nonterminals
    /// `symbol - terminals.len`.
    terminals: []const []const u8,
    productions: []const Production,
    /// `by_lhs[n]`: the productions of nonterminal `n`.
    by_lhs: []const []const u32,
    nullable: []const bool,
    start: u32,

    pub const Production = struct { lhs: u32, rhs: []const u32 };

    fn init(a: Allocator, grammar: *const Ebnf) Allocator.Error!Bnf {
        var builder: Builder = .{ .a = a, .grammar = grammar };
        for (std.enums.values(Lexical)) |class| _ = try builder.terminal(@tagName(class));
        // A nonterminal per node and per rule, numbered after the terminals
        // are known: collect terminals first.
        for (grammar.nodes) |n| switch (n) {
            .terminal => |text| _ = try builder.terminal(text),
            else => {},
        };
        // Lexical rules' own terminals are characters, not tokens.
        builder.collectTokenTerminals();
        const t = builder.terminals.items.len;
        // Only sequences, choices, options and repetitions are nonterminals;
        // a terminal or a rule reference stands for its symbol directly.
        const nonterminals = grammar.nodes.len;
        var productions: std.ArrayList(Production) = .empty;
        var rhs: std.ArrayList(u32) = .empty;
        for (grammar.nodes, 0..) |n, i| {
            const lhs: u32 = @intCast(i);
            const self: u32 = @intCast(t + i);
            switch (n) {
                .terminal, .special, .end, .rule => {},
                .sequence => |children| {
                    rhs.clearRetainingCapacity();
                    for (children) |child| if (builder.symbol(child, t)) |symbol| try rhs.append(a, symbol);
                    try productions.append(a, .{ .lhs = lhs, .rhs = try a.dupe(u32, rhs.items) });
                },
                .choice => |children| for (children) |child| {
                    try productions.append(a, .{ .lhs = lhs, .rhs = if (builder.symbol(child, t)) |symbol| try a.dupe(u32, &.{symbol}) else &.{} });
                },
                .optional => |child| {
                    try productions.append(a, .{ .lhs = lhs, .rhs = &.{} });
                    if (builder.symbol(child, t)) |symbol| try productions.append(a, .{ .lhs = lhs, .rhs = try a.dupe(u32, &.{symbol}) });
                },
                .repeat => |child| {
                    try productions.append(a, .{ .lhs = lhs, .rhs = &.{} });
                    if (builder.symbol(child, t)) |symbol| try productions.append(a, .{ .lhs = lhs, .rhs = try a.dupe(u32, &.{ symbol, self }) });
                },
            }
        }
        const lists = try a.alloc(std.ArrayList(u32), nonterminals);
        for (lists) |*list| list.* = .empty;
        for (productions.items, 0..) |production, i| try lists[production.lhs].append(a, @intCast(i));
        const by_lhs = try a.alloc([]const u32, nonterminals);
        for (lists, by_lhs) |list, *out| out.* = list.items;
        // Shift every production's lhs into symbol space.
        for (productions.items) |*production| production.lhs += @intCast(t);
        const nullable = try a.alloc(bool, nonterminals);
        @memset(nullable, false);
        var changed = true;
        while (changed) {
            changed = false;
            for (productions.items) |production| {
                const n = production.lhs - t;
                if (nullable[n]) continue;
                const all = for (production.rhs) |symbol| {
                    if (symbol < t or !nullable[symbol - t]) break false;
                } else true;
                if (all) {
                    nullable[n] = true;
                    changed = true;
                }
            }
        }
        return .{
            .terminals = builder.terminals.items,
            .productions = productions.items,
            .by_lhs = by_lhs,
            .nullable = nullable,
            .start = builder.symbol(grammar.rules[@intFromEnum(grammar.start)].body, t).?,
        };
    }

    const Builder = struct {
        a: Allocator,
        grammar: *const Ebnf,
        terminals: std.ArrayList([]const u8) = .empty,

        fn find(b: *const Builder, text: []const u8) ?u32 {
            for (b.terminals.items, 0..) |existing, i| if (std.mem.eql(u8, existing, text)) return @intCast(i);
            return null;
        }

        fn terminal(b: *Builder, text: []const u8) Allocator.Error!u32 {
            if (b.find(text)) |i| return i;
            try b.terminals.append(b.a, text);
            return @intCast(b.terminals.items.len - 1);
        }

        /// Drop terminals that occur only inside lexical rules (digits,
        /// quotes, escape letters), keeping the four classes first.
        fn collectTokenTerminals(b: *Builder) void {
            var kept: usize = std.enums.values(Lexical).len;
            for (b.terminals.items[kept..]) |text| {
                if (b.tokenLevel(text)) {
                    b.terminals.items[kept] = text;
                    kept += 1;
                }
            }
            b.terminals.shrinkRetainingCapacity(kept);
        }

        fn tokenLevel(b: *const Builder, text: []const u8) bool {
            for (b.grammar.rules, b.grammar.lexical) |r, lexical| {
                if (lexical) continue;
                if (std.mem.eql(u8, r.name, "keyword")) continue;
                if (b.nodeUses(r.body, text)) return true;
            }
            return false;
        }

        fn nodeUses(b: *const Builder, index: NodeIndex, text: []const u8) bool {
            return switch (b.grammar.nodes[@intFromEnum(index)]) {
                .terminal => |t| std.mem.eql(u8, t, text),
                .special, .end, .rule => false,
                .sequence, .choice => |children| for (children) |child| {
                    if (b.nodeUses(child, text)) break true;
                } else false,
                .optional, .repeat => |child| b.nodeUses(child, text),
            };
        }

        /// The symbol a node stands for in a right-hand side: a terminal,
        /// a lexical class, the symbol of a rule's body, or the node's own
        /// nonterminal; none for what derives no token (`EOF`, and the
        /// characters of lexical rules, which tokens never reach).
        fn symbol(b: *const Builder, index: NodeIndex, t: usize) ?u32 {
            return switch (b.grammar.nodes[@intFromEnum(index)]) {
                .terminal => |text| b.find(text),
                .special, .end => null,
                .rule => |r| if (b.grammar.lexical[@intFromEnum(r)])
                    @intFromEnum(std.meta.stringToEnum(Lexical, b.grammar.rules[@intFromEnum(r)].name) orelse return null)
                else
                    b.symbol(b.grammar.rules[@intFromEnum(r)].body, t),
                .sequence, .choice, .optional, .repeat => @intCast(t + @intFromEnum(index)),
            };
        }
    };
};

/// The terminal symbols a token may stand for: its text, and its lexical
/// class (`_` is lexed as an identifier and is also the terminal `"_"`).
pub const Token = struct {
    class: ?Lexical,
    text: []const u8,
};

/// Whether `tokens` is a `program`. A text that is no terminal of the
/// grammar is no program. `scratch` is freed by the caller (an arena).
pub fn recognize(grammar: *const Ebnf, scratch: Allocator, tokens: []const Token) Allocator.Error!bool {
    const bnf = &grammar.bnf;
    const t = bnf.terminals.len;
    // Each token's terminal symbols: at most its class and its text.
    const matches = try scratch.alloc([2]?u32, tokens.len);
    for (tokens, matches) |token, *match| {
        match.* = .{ if (token.class) |class| @intFromEnum(class) else null, null };
        for (bnf.terminals[std.enums.values(Lexical).len..], std.enums.values(Lexical).len..) |text, i| {
            if (std.mem.eql(u8, text, token.text)) match[1] = @intCast(i);
        }
        if (match[0] == null and match[1] == null) return false;
    }
    const Item = struct { production: u32, dot: u32, origin: u32 };
    const Packed = struct {
        pub fn hash(_: @This(), key: u64) u64 {
            return key *% 0x9e3779b97f4a7c15;
        }
        pub fn eql(_: @This(), x: u64, y: u64) bool {
            return x == y;
        }
    };
    // One chart column per position. Only the column being processed can
    // gain a duplicate (scanning advances distinct items to distinct
    // items), so one set of seen items serves every column in turn.
    const sets = try scratch.alloc(std.ArrayList(Item), tokens.len + 1);
    for (sets) |*set| set.* = .empty;
    var seen: std.HashMapUnmanaged(u64, void, Packed, 80) = .empty;
    const key = struct {
        fn of(it: Item) u64 {
            assert(it.dot < 1 << 8 and it.production < 1 << 24);
            return (@as(u64, it.production) << 40) | (@as(u64, it.dot) << 32) | it.origin;
        }
    }.of;
    for (bnf.by_lhs[bnf.start - t]) |p| try sets[0].append(scratch, .{ .production = p, .dot = 0, .origin = 0 });
    for (sets, 0..) |*set, position| {
        if (set.items.len == 0) return false;
        seen.clearRetainingCapacity();
        for (set.items) |it| try seen.put(scratch, key(it), {});
        var i: usize = 0;
        while (i < set.items.len) : (i += 1) {
            const it = set.items[i];
            const production = bnf.productions[it.production];
            if (it.dot == production.rhs.len) {
                // Complete: advance the items of the origin waiting for lhs.
                const origin = &sets[it.origin];
                var j: usize = 0;
                while (j < origin.items.len) : (j += 1) {
                    const waiting = origin.items[j];
                    const rhs = bnf.productions[waiting.production].rhs;
                    if (waiting.dot < rhs.len and rhs[waiting.dot] == production.lhs) {
                        const advanced: Item = .{ .production = waiting.production, .dot = waiting.dot + 1, .origin = waiting.origin };
                        if (!(try seen.getOrPut(scratch, key(advanced))).found_existing) try set.append(scratch, advanced);
                    }
                }
                continue;
            }
            const next = production.rhs[it.dot];
            if (next >= t) {
                // Predict, and step over a nullable symbol (Aycock-Horspool).
                for (bnf.by_lhs[next - t]) |p| {
                    const predicted: Item = .{ .production = p, .dot = 0, .origin = @intCast(position) };
                    if (!(try seen.getOrPut(scratch, key(predicted))).found_existing) try set.append(scratch, predicted);
                }
                if (bnf.nullable[next - t]) {
                    const advanced: Item = .{ .production = it.production, .dot = it.dot + 1, .origin = it.origin };
                    if (!(try seen.getOrPut(scratch, key(advanced))).found_existing) try set.append(scratch, advanced);
                }
            } else if (position < tokens.len) {
                const match = matches[position];
                if (match[0] == next or match[1] == next)
                    try sets[position + 1].append(scratch, .{ .production = it.production, .dot = it.dot + 1, .origin = it.origin });
            }
        }
    }
    for (sets[tokens.len].items) |it| {
        const production = bnf.productions[it.production];
        if (it.origin == 0 and production.lhs == bnf.start and it.dot == production.rhs.len) return true;
    }
    return false;
}
