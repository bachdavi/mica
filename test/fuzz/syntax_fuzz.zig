//! Fast syntax fuzzing from the grammar file itself. Programs are expanded
//! at random from `program` in `src/language/mica.ebnf` (read by `Ebnf.zig`,
//! so every production of the documented grammar can be drawn, and nothing
//! else), then run through the frontend as `mica check` does:
//!
//! - parsing must accept them: the EBNF promises the syntax;
//! - `mica fmt` must give text that parses and formats to itself;
//! - analysis may reject them, but must not crash;
//! - planning must accept what analysis accepts (it may reject by design,
//!   with a diagnostic), and must not crash.
//!
//! The parser must accept a program exactly when the grammar derives it
//! (`Ebnf.recognize`), so the EBNF and the parser describe one language.
//! That is checked on near misses: each program mutated at the token level
//! (a token deleted, duplicated, swapped or replaced by another terminal of
//! the grammar), another with a subtree grafted from elsewhere in the
//! grammar, and the docs' snippets and example models.
//!
//! To get past analysis, an identifier is drawn by where the grammar puts it
//! (`Slot`): a type after `:`, a relation's name from a few shared by the
//! whole program, a path through `std`. `resolveNames` then renames
//! references to what the program declares, and a declaration analysis
//! rejects is dropped and the rest analyzed again (`one`). None of this
//! leaves the grammar. One program in eight is wild: some of its
//! identifiers are any the grammar spells.
//!
//! Regression smoke run:  zig build test-fuzz -Dtest-filter='fuzz mica syntax'
//! Coverage-guided:       zig build test-fuzz --fuzz=1M -Dtest-filter='fuzz mica syntax grammar'
//! More programs:         SYNTAX_PROGRAMS=200000
//! What random programs miss: FUZZ_VERBOSE=1 lists the alternatives of the
//!   grammar no analyzed or planned program took.
//! Why they miss it:      SYNTAX_SURVEY=1 tallies analysis' rejections (and
//!   disagreements of the parser and the grammar) by kind, with an example.
//! Find a crashing program: SYNTAX_SHOW=1 prints each program first.
//! Replay a crash:        SYNTAX_REPLAY=.zig-cache/f/crash zig build test-fuzz -Dtest-filter='fuzz mica syntax replays'
//! (Zig caches passing test runs and ignores the environment: vary the
//! filter, e.g. drop a letter, or run the test binary directly.)
//!
//! Lifetimes: a program's tokens and text live in an arena per program.
const std = @import("std");
const mica = @import("mica");
const assert = std.debug.assert;
const Allocator = std.mem.Allocator;
const Ast = mica.Ast;
const Air = mica.Air;
const Plan = mica.Plan;
const format = mica.format;
const types = mica.types;
const Smith = std.testing.Smith;
const Ebnf = @import("Ebnf.zig");

const ebnf_source = @embedFile("mica_ebnf");

/// Names analysis gives a meaning without a declaration: scalar and decision
/// types, and the `std` library's modules and functions.
const dictionary = blk: {
    var names: []const []const u8 = scalar_types ++ .{ "std", "binary", "integer", "continuous", "super", "solution" };
    for (.{ types.MathFunction, types.StringFunction, types.Builtin, types.Builtin.Module, Air.Aggregate.Kind }) |Function| {
        for (std.meta.tags(Function)) |tag| names = names ++ .{types.stdName(tag)};
    }
    break :blk names;
};

/// What an identifier names, by where the grammar puts it
/// (`Generator.slotHere`).
/// Each class draws from a few names, shared by the whole program, so that
/// a declaration and its uses meet and programs get past analysis.
const Slot = enum {
    relation,
    entity,
    variable,
    module,
    /// After `:` in a head or an entity, after `as`.
    scalar_type,
    /// After `:` in `-> (v: continuous)`.
    decision_type,
    aggregate,
    /// A segment of a `use` path or after `std::`.
    library,
    field,

    fn names(slot: Slot) []const []const u8 {
        return switch (slot) {
            .relation => &.{ "p", "q", "r" },
            .entity => &.{ "E", "F" },
            .variable, .field => &.{ "x", "y", "k", "v" },
            .module => &.{ "m", "n", "o" },
            .scalar_type => scalar_types ++ .{ "E", "F" },
            .decision_type => &.{ "binary", "integer", "continuous" },
            .aggregate => aggregate_names,
            .library => dictionary,
        };
    }
};

const scalar_types = blk: {
    var names: []const []const u8 = &.{};
    for (std.meta.tags(types.Type)) |tag| {
        if (tag != .unknown) names = names ++ .{@tagName(tag)};
    }
    break :blk names;
};

/// The segments that continue a `std` path after `segment`, from the
/// library's tables; null after a segment that ends one.
fn standardNext(segment: []const u8) ?[]const []const u8 {
    const eql = std.mem.eql;
    if (eql(u8, segment, "std")) return comptime blk: {
        var names: []const []const u8 = &.{};
        for (std.meta.tags(types.Builtin.Module)) |module| names = names ++ .{@tagName(module)};
        break :blk names ++ aggregate_names;
    };
    if (eql(u8, segment, "math")) return comptime functionNames(types.MathFunction, null) ++ functionNames(types.Builtin, .math) ++ .{"pi"};
    if (eql(u8, segment, "string")) return comptime functionNames(types.StringFunction, null) ++ functionNames(types.Builtin, .string);
    if (eql(u8, segment, "date")) return comptime functionNames(types.Builtin, .date);
    return null;
}

fn functionNames(comptime Function: type, comptime module: ?types.Builtin.Module) []const []const u8 {
    var names: []const []const u8 = &.{};
    for (std.meta.tags(Function)) |tag| {
        if (module) |m| if (tag.module() != m) continue;
        names = names ++ .{types.stdName(tag)};
    }
    return names;
}

const aggregate_names = blk: {
    var names: []const []const u8 = &.{};
    for (std.meta.tags(Air.Aggregate.Kind)) |tag| names = names ++ .{types.stdName(tag)};
    break :blk names;
};

/// Where choices come from: the coverage-guided fuzzer, or a seeded PRNG
/// for fast deterministic runs.
const Choices = union(enum) {
    smith: *Smith,
    random: std.Random,

    fn below(c: Choices, n: usize, hash: u32) usize {
        assert(n > 0);
        if (n == 1) return 0;
        return switch (c) {
            .smith => |smith| smith.indexWithHash(n, hash),
            .random => |random| random.uintLessThan(usize, n),
        };
    }
};

/// Expands the grammar into tokens. Recursion is bounded by a token budget
/// and a depth: once either runs out, a choice takes its shallowest
/// alternative and options and repetitions are left out, which ends.
const Generator = struct {
    grammar: *const Ebnf,
    choices: Choices,
    a: Allocator,
    tokens: std.ArrayList([]const u8) = .empty,
    /// Identifiers spelled so far, which a wild program draws again.
    names: std.ArrayList([]const u8) = .empty,
    /// The characters of the lexical token being spelled.
    spelling: std.ArrayList(u8) = .empty,
    budget: i64,
    depth: u32 = 0,
    /// Rule expansions so far; the one numbered `graft_at` expands a random
    /// node of the grammar instead, which makes a program that is almost,
    /// but not always, of the grammar.
    expansions: usize = 0,
    graft_at: ?usize = null,
    /// The alternatives taken (`Ebnf.alternative_base`), for coverage,
    /// each with the number of tokens before it.
    taken: std.ArrayList(struct { id: u32, token: u32 }) = .empty,
    /// The tokens of each top-level declaration, `[start, end)`.
    declarations: std.ArrayList([2]u32) = .empty,
    /// The rules being expanded, innermost last.
    rules: std.ArrayList(Ebnf.RuleIndex) = .empty,
    /// A wild program draws some identifiers from anywhere (`lexicalToken`).
    wild: bool = false,
    /// The identifiers drawn for a slot, for `resolveNames`.
    slotted: std.ArrayList(struct { token: u32, slot: Slot, declares: bool }) = .empty,

    const max_depth = 96;

    fn exhausted(g: *const Generator) bool {
        return g.budget <= 0 or g.depth >= max_depth;
    }

    fn take(g: *Generator, id: u32) Allocator.Error!void {
        try g.taken.append(g.a, .{ .id = id, .token = @intCast(g.tokens.items.len) });
    }

    fn token(g: *Generator, text: []const u8) Allocator.Error!void {
        try g.tokens.append(g.a, text);
        g.budget -= 1;
    }

    fn expand(g: *Generator, index: Ebnf.NodeIndex) Allocator.Error!void {
        const hash: u32 = @backingInt(index);
        g.depth += 1;
        defer g.depth -= 1;
        switch (g.grammar.node(index)) {
            .terminal => |text| try g.token(text),
            .special => |text| std.debug.panic("special sequence '{s}' outside a lexical rule", .{text}),
            .end => {},
            .rule => |r| if (g.grammar.lexical[@backingInt(r)]) {
                try g.lexicalToken(r);
            } else {
                defer g.expansions += 1;
                if (g.graft_at == g.expansions) {
                    const nodes = g.grammar.token_nodes;
                    return g.expand(nodes[g.choices.below(nodes.len, 0x67726166)]);
                }
                const top_level = g.rules.items.len == 0 and std.mem.eql(u8, g.grammar.ruleOf(r).name, "declaration");
                const start: u32 = @intCast(g.tokens.items.len);
                try g.rules.append(g.a, r);
                defer _ = g.rules.pop();
                try g.expand(g.grammar.ruleOf(r).body);
                if (top_level) try g.declarations.append(g.a, .{ start, @intCast(g.tokens.items.len) });
            },
            .sequence => |children| for (children) |child| try g.expand(child),
            .choice => |alternatives| {
                const alternative = g.pick(alternatives, hash);
                try g.take(g.grammar.alternative_base[hash] + @as(u32, @intCast(alternative)));
                try g.expand(alternatives[alternative]);
            },
            .optional => |child| {
                const present = !g.exhausted() and g.choices.below(2, hash) == 0;
                try g.take(g.grammar.alternative_base[hash] + @intFromBool(present));
                if (present) try g.expand(child);
            },
            // Each further item with probability 1/2, while the budget lasts.
            .repeat => |child| {
                var count: usize = 0;
                while (!g.exhausted() and g.choices.below(2, hash +% @as(u32, @intCast(@min(count, 3)))) == 0) : (count += 1) {
                    if (count == 0) try g.take(g.grammar.alternative_base[hash] + 1);
                    try g.expand(child);
                }
                if (count == 0) try g.take(g.grammar.alternative_base[hash]);
            },
        }
    }

    fn pick(g: *Generator, alternatives: []const Ebnf.NodeIndex, hash: u32) usize {
        if (!g.exhausted()) return g.choices.below(alternatives.len, hash);
        var lowest: u32 = std.math.maxInt(u32);
        for (alternatives) |alternative| lowest = @min(lowest, g.grammar.min_height[@backingInt(alternative)]);
        var shallow: usize = 0;
        for (alternatives) |alternative| shallow += @intFromBool(g.grammar.min_height[@backingInt(alternative)] == lowest);
        var nth = g.choices.below(shallow, hash);
        for (alternatives, 0..) |alternative, i| {
            if (g.grammar.min_height[@backingInt(alternative)] != lowest) continue;
            if (nth == 0) return i;
            nth -= 1;
        }
        unreachable;
    }

    /// One token of a lexical class, spelled by its rule; an identifier is
    /// a name of its slot instead (in a wild program, not always), and never
    /// a keyword.
    fn lexicalToken(g: *Generator, r: Ebnf.RuleIndex) Allocator.Error!void {
        const name = g.grammar.ruleOf(r).name;
        const hash: u32 = @truncate(std.hash.Wyhash.hash(0, name));
        if (std.mem.eql(u8, name, "identifier")) {
            // A name of the class its place calls for; in a wild program,
            // sometimes any.
            switch (if (g.wild) g.choices.below(16, hash) else 3) {
                0 => if (g.names.items.len != 0) return g.token(g.names.items[g.choices.below(g.names.items.len, hash +% 1)]),
                1 => return g.token(dictionary[g.choices.below(dictionary.len, hash +% 2)]),
                2 => {},
                else => if (g.slotHere()) |slot| {
                    const previous = if (g.tokens.items.len == 0) "" else g.tokens.items[g.tokens.items.len - 1];
                    const declares = switch (slot) {
                        .relation => for ([_][]const u8{ "define", "function", "choose", "output", "require", "expect", "minimize", "maximize" }) |keyword| {
                            if (std.mem.eql(u8, previous, keyword)) break true;
                        } else false,
                        .entity => std.mem.eql(u8, previous, "entity"),
                        else => false,
                    };
                    try g.slotted.append(g.a, .{ .token = @intCast(g.tokens.items.len), .slot = slot, .declares = declares });
                    // A path starts at `std` and continues through the
                    // library (`std::math::sqrt`); an aggregate is `sum` or
                    // `std::sum`; a relation is sometimes a `std` function.
                    const first = !std.mem.eql(u8, previous, "::");
                    if (slot == .library) {
                        if (std.mem.eql(u8, previous, "as")) return g.token(([_][]const u8{ "f", "g" })[g.choices.below(2, hash +% 6)]);
                        const parent = g.libraryParent() orelse return g.token("std");
                        const names = standardNext(parent) orelse dictionary;
                        return g.token(names[g.choices.below(names.len, hash +% 7)]);
                    }
                    const start = switch (slot) {
                        .aggregate => first and g.choices.below(2, hash +% 4) == 0,
                        .relation => first and !declares and g.choices.below(8, hash +% 5) == 0,
                        else => false,
                    };
                    if (start) return g.token("std");
                    // A path names each module once.
                    if ((slot == .module or slot == .relation) and !first) for (slot.names()) |module| {
                        if (!g.inQualifiedName(module)) return g.token(module);
                    };
                    const names = slot.names();
                    return g.token(names[g.choices.below(names.len, hash +% @backingInt(slot) +% 3)]);
                },
            }
        }
        g.spelling.clearRetainingCapacity();
        try g.spell(g.grammar.ruleOf(r).body, 0);
        if (std.mem.eql(u8, name, "identifier") and g.grammar.isKeyword(g.spelling.items)) try g.spelling.append(g.a, '_');
        const text = try g.a.dupe(u8, g.spelling.items);
        if (std.mem.eql(u8, name, "identifier")) try g.names.append(g.a, text);
        try g.token(text);
    }

    /// The segment a library path segment about to be emitted continues:
    /// the one before `::`, or before the `::{` of the group it is in;
    /// null at the start of a path.
    fn libraryParent(g: *const Generator) ?[]const u8 {
        const tokens = g.tokens.items;
        if (tokens.len == 0) return null;
        const previous = tokens[tokens.len - 1];
        if (std.mem.eql(u8, previous, "::")) return if (tokens.len >= 2) tokens[tokens.len - 2] else null;
        if (!std.mem.eql(u8, previous, "{") and !std.mem.eql(u8, previous, ",")) return null;
        var depth: usize = 0;
        var i = tokens.len;
        while (i > 0) {
            i -= 1;
            if (std.mem.eql(u8, tokens[i], "}")) depth += 1;
            if (std.mem.eql(u8, tokens[i], "{")) {
                if (depth == 0) return if (i >= 2 and std.mem.eql(u8, tokens[i - 1], "::")) tokens[i - 2] else null;
                depth -= 1;
            }
        }
        return null;
    }

    /// Whether `name` is a segment of the qualified name being emitted.
    fn inQualifiedName(g: *const Generator, name: []const u8) bool {
        const tokens = g.tokens.items;
        var i = tokens.len;
        while (i >= 2 and std.mem.eql(u8, tokens[i - 1], "::")) {
            if (std.mem.eql(u8, tokens[i - 2], name)) return true;
            i -= 2;
        }
        return false;
    }

    /// What the identifier about to be emitted names, from the rules being
    /// expanded and the token before it.
    fn slotHere(g: *const Generator) ?Slot {
        const previous = if (g.tokens.items.len == 0) "" else g.tokens.items[g.tokens.items.len - 1];
        // The innermost rule other than a name's own.
        var rule: []const u8 = "";
        var i = g.rules.items.len;
        while (i > 0) {
            i -= 1;
            const name = g.grammar.ruleOf(g.rules.items[i]).name;
            if (std.mem.eql(u8, name, "qualified-name") or std.mem.eql(u8, name, "relation-name")) continue;
            rule = name;
            break;
        }
        const eql = std.mem.eql;
        if (eql(u8, rule, "use-tree")) return .library;
        if (eql(u8, previous, "::")) {
            // A path from `std` goes on through the library.
            var start = g.tokens.items.len - 1;
            while (start >= 2 and eql(u8, g.tokens.items[start - 2], "::")) start -= 2;
            if (start >= 1 and eql(u8, g.tokens.items[start - 1], "std")) return .library;
        }
        if (eql(u8, previous, ":")) return if (eql(u8, rule, "decision-binding")) .decision_type else .scalar_type;
        if (eql(u8, previous, "as")) return .scalar_type;
        if (eql(u8, previous, ".")) return .field;
        if (eql(u8, rule, "aggregate")) return .aggregate;
        if (eql(u8, rule, "entity")) return .entity;
        if (eql(u8, rule, "module")) return .module;
        if (eql(u8, rule, "definition") or eql(u8, rule, "decision") or eql(u8, rule, "call") or eql(u8, rule, "read") or eql(u8, rule, "domain")) return .relation;
        if (eql(u8, rule, "operand") or eql(u8, rule, "filter-operand")) return .variable;
        if (eql(u8, rule, "variables") or eql(u8, rule, "binder") or eql(u8, rule, "ranged") or eql(u8, rule, "parameter") or eql(u8, rule, "typed-parameter") or eql(u8, rule, "decision-binding")) return .variable;
        return null;
    }

    /// Characters of a lexical rule; repetitions stay short.
    fn spell(g: *Generator, index: Ebnf.NodeIndex, depth: u32) Allocator.Error!void {
        const hash: u32 = @backingInt(index) +% 0x10000;
        switch (g.grammar.node(index)) {
            .terminal => |text| try g.spelling.appendSlice(g.a, text),
            .special => |text| try g.spelling.append(g.a, g.special(text, hash)),
            .end => {},
            .rule => |r| try g.spell(g.grammar.ruleOf(r).body, depth + 1),
            .sequence => |children| for (children) |child| try g.spell(child, depth + 1),
            .choice => |alternatives| try g.spell(alternatives[g.choices.below(alternatives.len, hash)], depth + 1),
            .optional => |child| if (g.choices.below(2, hash) == 0) try g.spell(child, depth + 1),
            .repeat => |child| for (0..g.choices.below(4, hash)) |_| try g.spell(child, depth + 1),
        }
    }

    /// The special sequences of `mica.ebnf`. A new one must be added here.
    fn special(g: *Generator, text: []const u8, hash: u32) u8 {
        if (std.mem.eql(u8, text, "ASCII A-Z or a-z")) {
            const i: u8 = @intCast(g.choices.below(52, hash));
            return if (i < 26) 'A' + i else 'a' + i - 26;
        }
        if (std.mem.eql(u8, text, "byte >= 0x20 except double quote and backslash")) {
            while (true) {
                const byte: u8 = @intCast(0x20 + g.choices.below(0x100 - 0x20, hash));
                if (byte != '"' and byte != '\\') return byte;
            }
        }
        std.debug.panic("mica.ebnf: unknown special sequence '? {s} ?'; teach syntax_fuzz.zig to draw it", .{text});
    }
};

const Counts = struct {
    programs: usize = 0,
    analyzed: usize = 0,
    planned: usize = 0,
    mutants: usize = 0,
    mutants_accepted: usize = 0,
    /// Per alternative (`Ebnf.alternative_base`), whether a program took
    /// it, and one that passed analysis, and planning; empty when not
    /// measured.
    generated_alternatives: []bool = &.{},
    analyzed_alternatives: []bool = &.{},
    planned_alternatives: []bool = &.{},
    /// `SYNTAX_SURVEY=1`: tally disagreements between the parser and the
    /// grammar, by kind, instead of failing at the first.
    survey: ?*Survey = null,
    /// `SYNTAX_SHOW=1`: print each program before checking it.
    show: bool = false,
};

const Survey = struct {
    gpa: Allocator,
    kinds: std.StringArrayHashMapUnmanaged(struct { count: usize, example: []const u8 }) = .empty,

    /// Count one `kind`, keeping its shortest example. Copies both.
    fn add(survey: *Survey, kind: []const u8, example: []const u8) Allocator.Error!void {
        const entry = try survey.kinds.getOrPut(survey.gpa, kind);
        if (entry.found_existing) {
            entry.value_ptr.count += 1;
            if (example.len < entry.value_ptr.example.len) {
                survey.gpa.free(entry.value_ptr.example);
                entry.value_ptr.example = try survey.gpa.dupe(u8, example);
            }
            return;
        }
        entry.key_ptr.* = try survey.gpa.dupe(u8, kind);
        entry.value_ptr.* = .{ .count = 1, .example = try survey.gpa.dupe(u8, example) };
    }

    fn deinit(survey: *Survey) void {
        for (survey.kinds.keys(), survey.kinds.values()) |kind, value| {
            survey.gpa.free(kind);
            survey.gpa.free(value.example);
        }
        survey.kinds.deinit(survey.gpa);
    }

    fn print(survey: *const Survey) void {
        for (survey.kinds.keys(), survey.kinds.values()) |kind, value| std.debug.print("{d:>7} {s}\n        {s}\n", .{ value.count, kind, value.example });
    }
};

/// Record a disagreement in a survey (and go on), or fail.
fn disagree(gpa: Allocator, counts: *Counts, comptime direction: []const u8, tree: *const Ast, source: []const u8) !void {
    var kind: std.Io.Writer.Allocating = .init(gpa);
    defer kind.deinit();
    try kind.writer.writeAll(direction);
    if (tree.errors.items.len != 0) {
        const e = tree.errors.items[0];
        try kind.writer.print(": {t}", .{e.tag});
        if (e.expected_tag) |expected| try kind.writer.print(" {t}", .{expected});
    }
    if (counts.survey) |survey| {
        try survey.add(kind.written(), source);
        return;
    }
    var message: std.Io.Writer.Allocating = .init(gpa);
    defer message.deinit();
    if (tree.errors.items.len != 0) try tree.renderError(tree.errors.items[0], &message.writer);
    std.debug.print("{s} ({s}):\n{s}\n", .{ direction, message.written(), source });
    return error.ParserAndGrammarDisagree;
}

/// Make references name what the program declares: a relation read or
/// called is renamed to a declared one, an entity type to a declared entity
/// or else a scalar type. Identifiers stay identifiers, so the program
/// stays one the grammar derives.
fn resolveNames(g: *Generator) void {
    var relations: [8][]const u8 = undefined;
    var relation_count: usize = 0;
    var entities: [8][]const u8 = undefined;
    var entity_count: usize = 0;
    for (g.slotted.items) |slotted| {
        if (!slotted.declares) continue;
        const text = g.tokens.items[slotted.token];
        switch (slotted.slot) {
            .relation => if (relation_count < relations.len) {
                relations[relation_count] = text;
                relation_count += 1;
            },
            .entity => if (entity_count < entities.len) {
                entities[entity_count] = text;
                entity_count += 1;
            },
            else => {},
        }
    }
    for (g.slotted.items) |slotted| {
        if (slotted.declares) continue;
        const text = &g.tokens.items[slotted.token];
        switch (slotted.slot) {
            // A relation is read or called by name, and so is an entity.
            .relation, .entity => if (!contains(relations[0..relation_count], text.*) and !contains(entities[0..entity_count], text.*)) {
                const declared = relation_count + entity_count;
                if (declared == 0) continue;
                const pick = g.choices.below(declared, 0x72656c);
                text.* = if (pick < relation_count) relations[pick] else entities[pick - relation_count];
            },
            .scalar_type => if (contains(Slot.entity.names(), text.*) and !contains(entities[0..entity_count], text.*)) {
                text.* = scalar_types[g.choices.below(scalar_types.len, 0x747970)];
            },
            else => {},
        }
    }
}

fn contains(names: []const []const u8, text: []const u8) bool {
    for (names) |name| if (std.mem.eql(u8, name, text)) return true;
    return false;
}

/// Generate one program and check it, a mutant of it, and a grafted one.
fn one(gpa: Allocator, grammar: *const Ebnf, choices: Choices, counts: *Counts) !void {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    var generator: Generator = .{
        .grammar = grammar,
        .choices = choices,
        .a = a,
        .budget = @intCast(8 + choices.below(160, 0xb0d6e7)),
        .wild = choices.below(8, 0x77696c) == 0,
    };
    try generator.expand(grammar.ruleOf(grammar.start).body);
    resolveNames(&generator);
    counts.programs += 1;
    // A declaration analysis rejects is dropped, and the rest analyzed
    // again, a few times: the others still reach analysis and planning.
    // Dropping an item of `{ declaration }` keeps a program of the grammar.
    const dropped = try a.alloc(bool, generator.declarations.items.len);
    @memset(dropped, false);
    var reached: Reached = .syntax;
    for (0..4) |attempt| {
        var kept: std.ArrayList([]const u8) = .empty;
        // `kept_from[i]`: the generator's index of kept token i.
        var kept_from: std.ArrayList(u32) = .empty;
        for (generator.tokens.items, 0..) |text, i| {
            if (declarationOf(generator.declarations.items, @intCast(i))) |d| if (dropped[d]) continue;
            try kept.append(a, text);
            try kept_from.append(a, @intCast(i));
        }
        const source = try join(a, kept.items);
        const outcome = try checkProgram(gpa, source, counts, attempt == 0);
        reached = outcome.reached;
        const offset = outcome.rejected_at orelse break;
        // The token at the offset: tokens are joined by single spaces.
        var at: usize = 0;
        var token: usize = 0;
        while (token + 1 < kept.items.len and at + kept.items[token].len < offset) : (token += 1) at += kept.items[token].len + 1;
        if (kept.items.len == 0) break;
        const d = declarationOf(generator.declarations.items, kept_from.items[token]) orelse break;
        dropped[d] = true;
    }
    if (counts.analyzed_alternatives.len != 0) for (generator.taken.items) |taken| {
        counts.generated_alternatives[taken.id] = true;
        if (declarationOf(generator.declarations.items, taken.token)) |d| if (dropped[d]) continue;
        if (@backingInt(reached) >= @backingInt(Reached.analysis)) counts.analyzed_alternatives[taken.id] = true;
        if (reached == .planning) counts.planned_alternatives[taken.id] = true;
    };
    try checkMutant(gpa, a, grammar, choices, generator.tokens.items, counts);
    // Another program, with one rule expanded as some other node of the
    // grammar.
    var grafted: Generator = .{
        .grammar = grammar,
        .choices = choices,
        .a = a,
        .budget = @intCast(8 + choices.below(160, 0xb0d6e7)),
    };
    grafted.graft_at = choices.below(@max(generator.expansions, 1), 0x67726167);
    try grafted.expand(grammar.ruleOf(grammar.start).body);
    counts.mutants += 1;
    try checkAgreement(gpa, a, grammar, try join(a, grafted.tokens.items), counts);
}

/// The top-level declaration that token `token` is part of.
fn declarationOf(declarations: []const [2]u32, token: u32) ?usize {
    for (declarations, 0..) |range, d| if (range[0] <= token and token < range[1]) return d;
    return null;
}

fn join(a: Allocator, tokens: []const []const u8) Allocator.Error![:0]const u8 {
    var out: std.ArrayList(u8) = .empty;
    for (tokens, 0..) |text, i| {
        if (i != 0) try out.append(a, ' ');
        try out.appendSlice(a, text);
    }
    return out.toOwnedSliceSentinel(a, 0);
}

/// The last stage a program passed.
const Reached = enum { syntax, analysis, planning };

const Outcome = struct {
    reached: Reached,
    /// Where analysis' first diagnostic points, when it rejects the program.
    rejected_at: ?usize = null,
};

/// A program of the grammar must parse, format stably (when `formats`), and
/// pass analysis and planning or be rejected by them with a diagnostic.
fn checkProgram(gpa: Allocator, source: [:0]const u8, counts: *Counts, formats: bool) !Outcome {
    // A crash kills the process before the program is printed: show each.
    if (counts.show) std.debug.print("program: {s}\n", .{source});
    var tree = try Ast.parse(gpa, source);
    defer tree.deinit(gpa);
    if (tree.errors.items.len != 0) {
        try disagree(gpa, counts, "mica.ebnf derives this program, but the parser rejects it", &tree, source);
        return .{ .reached = .syntax };
    }
    if (formats) checkFormat(gpa, source, counts.survey != null) catch |err| {
        const survey = counts.survey orelse return err;
        if (err == error.OutOfMemory) return err;
        try survey.add(@errorName(err), source);
    };
    var air = try Air.analyzeWithOptions(gpa, &tree, .{ .optimize = true });
    defer air.deinit();
    if (air.diagnostics.len != 0) {
        // With a survey, what analysis rejects most shows what keeps
        // random programs shallow.
        if (counts.survey) |survey| {
            // The message with its quoted names left out.
            var kind: std.Io.Writer.Allocating = .init(gpa);
            defer kind.deinit();
            try kind.writer.print("analysis: {t}: ", .{air.diagnostics[0].tag});
            var quoted = false;
            for (air.diagnostics[0].message[0..@min(air.diagnostics[0].message.len, 70)]) |byte| {
                if (byte == '\'') {
                    quoted = !quoted;
                    if (quoted) try kind.writer.writeAll("'_'");
                } else if (!quoted) try kind.writer.writeByte(byte);
            }
            try survey.add(kind.written(), source);
        }
        return .{ .reached = .syntax, .rejected_at = air.diagnostics[0].location.start };
    }
    counts.analyzed += 1;
    var diagnostic: Plan.Diagnostic = .{};
    var plan = Plan.initWithDiagnostic(gpa, &air, &diagnostic) catch |err| switch (err) {
        error.OutOfMemory => return err,
        // Analysis promises an evaluation order (`Air.checkSafety`).
        error.UnplannablePredicate => {
            std.debug.print("accepted by analysis, but: {s}\n{s}\n", .{ diagnostic.message(), source });
            return err;
        },
        else => return .{ .reached = .analysis },
    };
    defer plan.deinit();
    counts.planned += 1;
    return .{ .reached = .planning };
}

/// `mica fmt` of a program that parses parses, and is a fixed point.
/// `quiet` leaves the program to the caller to print.
fn checkFormat(gpa: Allocator, source: [:0]const u8, quiet: bool) !void {
    var diagnostics: std.Io.Writer.Allocating = .init(gpa);
    defer diagnostics.deinit();
    const formatted = format.format(gpa, source, "fuzz.mica", &diagnostics.writer) catch |err| {
        if (err == error.OutOfMemory) return err;
        if (!quiet) std.debug.print("mica fmt failed ({t}): {s}\n{s}\n", .{ err, diagnostics.written(), source });
        return error.FormatFailed;
    };
    defer gpa.free(formatted);
    const again_source = try gpa.dupeSentinel(u8, formatted, 0);
    defer gpa.free(again_source);
    const again = format.format(gpa, again_source, "fuzz.mica", &diagnostics.writer) catch |err| {
        if (err == error.OutOfMemory) return err;
        if (!quiet) std.debug.print("mica fmt output does not format ({t}): {s}\nprogram:\n{s}\nformatted:\n{s}\n", .{ err, diagnostics.written(), source, formatted });
        return error.FormatOutputRejected;
    };
    defer gpa.free(again);
    if (!std.mem.eql(u8, formatted, again)) {
        if (!quiet) std.debug.print("mica fmt is not idempotent\nprogram:\n{s}\nformatted:\n{s}\nformatted again:\n{s}\n", .{ source, formatted, again });
        return error.FormatNotIdempotent;
    }
}

/// Mutate `tokens` once or twice; the parser and the grammar must agree on
/// the result.
fn checkMutant(gpa: Allocator, a: Allocator, grammar: *const Ebnf, choices: Choices, tokens: []const []const u8, counts: *Counts) !void {
    var mutant: std.ArrayList([]const u8) = .empty;
    try mutant.appendSlice(a, tokens);
    for (0..1 + choices.below(2, 0x6d757461)) |_| {
        const len = mutant.items.len;
        const at = choices.below(len + 1, 0x6d757462);
        const terminal = grammar.terminals[choices.below(grammar.terminals.len, 0x6d757463)];
        // A lexical class stands for a token of it.
        const text = switch (std.meta.stringToEnum(Ebnf.Lexical, terminal) orelse {
            try mutateAt(a, &mutant, choices, at, terminal);
            continue;
        }) {
            .identifier => "x",
            .integer => "1",
            .float => "1.5",
            .string => "\"s\"",
        };
        try mutateAt(a, &mutant, choices, at, text);
    }
    const source = try join(a, mutant.items);
    counts.mutants += 1;
    try checkAgreement(gpa, a, grammar, source, counts);
}

fn mutateAt(a: Allocator, mutant: *std.ArrayList([]const u8), choices: Choices, at: usize, text: []const u8) Allocator.Error!void {
    const len = mutant.items.len;
    switch (choices.below(4, 0x6d757464)) {
        0 => if (at < len) {
            _ = mutant.orderedRemove(at);
        },
        1 => if (at < len) try mutant.insert(a, at, mutant.items[at]),
        2 => if (at + 1 < len) std.mem.swap([]const u8, &mutant.items[at], &mutant.items[at + 1]),
        else => if (at < len and len != 0) {
            mutant.items[at] = text;
        } else try mutant.insert(a, at, text),
    }
}

/// The parser accepts `source` exactly when the grammar derives its tokens.
fn checkAgreement(gpa: Allocator, a: Allocator, grammar: *const Ebnf, source: [:0]const u8, counts: *Counts) !void {
    var tree = try Ast.parse(gpa, source);
    defer tree.deinit(gpa);
    const parsed = tree.errors.items.len == 0;
    var tokens: std.ArrayList(Ebnf.Token) = .empty;
    var lexed = true;
    for (tree.tokens.items) |token| {
        const text = source[token.loc.start..token.loc.end];
        switch (token.tag) {
            .eof => break,
            .invalid => lexed = false,
            .identifier => try tokens.append(a, .{ .class = .identifier, .text = text }),
            .integer => try tokens.append(a, .{ .class = .integer, .text = text }),
            .float => try tokens.append(a, .{ .class = .float, .text = text }),
            .string => try tokens.append(a, .{ .class = .string, .text = text }),
            else => try tokens.append(a, .{ .class = null, .text = text }),
        }
    }
    const recognized = lexed and try grammar.recognize(a, tokens.items);
    if (parsed) counts.mutants_accepted += 1;
    if (parsed == recognized) return;
    if (parsed) return disagree(gpa, counts, "the parser accepts this program, but mica.ebnf does not derive it", &tree, source);
    return disagree(gpa, counts, "mica.ebnf derives this mutant, but the parser rejects it", &tree, source);
}

/// The alternatives no analyzed or no planned program took.
fn reportCoverage(grammar: *const Ebnf, counts: *const Counts) !void {
    var buffer: [4096]u8 = undefined;
    var stderr = std.debug.lockStderr(&buffer);
    defer std.debug.unlockStderr();
    const out = &stderr.file_writer.interface;
    var total: usize = 0;
    var analyzed: usize = 0;
    var planned: usize = 0;
    for (grammar.token_nodes) |index| {
        const n = grammar.node(index);
        const width: u32 = switch (n) {
            .choice => |alternatives| @intCast(alternatives.len),
            .optional, .repeat => 2,
            else => continue,
        };
        const base = grammar.alternative_base[@backingInt(index)];
        for (base..base + width) |id| {
            total += 1;
            analyzed += @intFromBool(counts.analyzed_alternatives[id]);
            planned += @intFromBool(counts.planned_alternatives[id]);
            if (counts.planned_alternatives[id]) continue;
            try out.writeAll(if (counts.analyzed_alternatives[id]) "  not planned:  " else "  not analyzed: ");
            try grammar.describeAlternative(out, @intCast(id));
            try out.writeByte('\n');
        }
    }
    var generated: usize = 0;
    for (counts.generated_alternatives) |taken| generated += @intFromBool(taken);
    try out.print("alternatives: {d}, generated {d}, in analyzed programs {d}, in planned programs {d}\n", .{ total, generated, analyzed, planned });
    try out.flush();
}

fn loadGrammar() !Ebnf {
    return Ebnf.init(std.testing.allocator, ebnf_source);
}

/// Checks leaks like `std.testing.allocator`, without its stack trace per
/// allocation, which would take most of the time.
const Checked = std.heap.DebugAllocator(.{ .stack_trace_frames = 0 });

fn target(grammar: *const Ebnf, smith: *Smith) !void {
    var checked: Checked = .init;
    defer if (checked.deinit() == .leak) @panic("leak");
    var counts: Counts = .{ .show = std.process.Environ.containsConstant(std.testing.environ, "SYNTAX_SHOW") };
    try one(checked.allocator(), grammar, .{ .smith = smith }, &counts);
}

test "fuzz mica syntax grammar" {
    var grammar = try loadGrammar();
    defer grammar.deinit();
    try std.testing.fuzz(@as(*const Ebnf, &grammar), target, .{});
}

test "fuzz mica syntax replays a saved input" {
    const path = std.process.Environ.getAlloc(std.testing.environ, std.testing.allocator, "SYNTAX_REPLAY") catch return;
    defer std.testing.allocator.free(path);
    const bytes = try std.Io.Dir.cwd().readFileAlloc(std.testing.io, path, std.testing.allocator, .unlimited);
    defer std.testing.allocator.free(bytes);
    var grammar = try loadGrammar();
    defer grammar.deinit();
    var smith: Smith = .{ .in = bytes };
    try target(&grammar, &smith);
}

test "fuzz mica syntax deterministic programs" {
    var grammar = try loadGrammar();
    defer grammar.deinit();
    const programs = if (std.process.Environ.getAlloc(std.testing.environ, std.testing.allocator, "SYNTAX_PROGRAMS")) |text| blk: {
        defer std.testing.allocator.free(text);
        break :blk try std.fmt.parseInt(usize, text, 10);
    } else |_| 20_000;
    var prng = std.Random.DefaultPrng.init(0x73796e746178);
    var survey: Survey = .{ .gpa = std.testing.allocator };
    defer survey.deinit();
    var counts: Counts = .{};
    if (std.process.Environ.containsConstant(std.testing.environ, "SYNTAX_SURVEY")) counts.survey = &survey;
    counts.show = std.process.Environ.containsConstant(std.testing.environ, "SYNTAX_SHOW");
    var checked: Checked = .init;
    defer if (checked.deinit() == .leak) @panic("leak");
    const verbose = std.process.Environ.containsConstant(std.testing.environ, "FUZZ_VERBOSE");
    counts.generated_alternatives = try std.testing.allocator.alloc(bool, grammar.alternatives);
    defer std.testing.allocator.free(counts.generated_alternatives);
    counts.analyzed_alternatives = try std.testing.allocator.alloc(bool, grammar.alternatives);
    defer std.testing.allocator.free(counts.analyzed_alternatives);
    counts.planned_alternatives = try std.testing.allocator.alloc(bool, grammar.alternatives);
    defer std.testing.allocator.free(counts.planned_alternatives);
    @memset(counts.generated_alternatives, false);
    @memset(counts.analyzed_alternatives, false);
    @memset(counts.planned_alternatives, false);
    for (0..programs) |_| try one(checked.allocator(), &grammar, .{ .random = prng.random() }, &counts);
    if (verbose) try reportCoverage(&grammar, &counts);
    // Every alternative of the grammar was drawn: nothing it allows is out
    // of the generator's reach (with too few programs, raise the count).
    for (grammar.token_nodes) |index| {
        const width: u32 = switch (grammar.node(index)) {
            .choice => |alternatives| @intCast(alternatives.len),
            .optional, .repeat => 2,
            else => continue,
        };
        const base = grammar.alternative_base[@backingInt(index)];
        for (base..base + width) |id| if (!counts.generated_alternatives[id]) {
            var buffer: [256]u8 = undefined;
            var out: std.Io.Writer = .fixed(&buffer);
            grammar.describeAlternative(&out, @intCast(id)) catch {};
            std.debug.print("no program took {s}\n", .{out.buffered()});
            return error.AlternativeNeverGenerated;
        };
    }
    survey.print();
    if (std.process.Environ.containsConstant(std.testing.environ, "FUZZ_VERBOSE"))
        std.debug.print("syntax fuzz: {d} programs, {d} analyzed, {d} planned; {d} mutants, {d} parsed\n", .{ counts.programs, counts.analyzed, counts.planned, counts.mutants, counts.mutants_accepted });
}

// Mica sources written by hand: the docs' snippets and the example models.
// The parser accepts exactly those of them the grammar derives.
test "fuzz mica syntax: signed literals take postfixes before a grouped field default" {
    var grammar = try loadGrammar();
    defer grammar.deinit();
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var counts: Counts = .{};
    try checkAgreement(std.testing.allocator, arena.allocator(), &grammar, "let x = (-1 as E.field) orelse 0;", &counts);
    try std.testing.expectEqual(1, counts.mutants_accepted);
}

test "fuzz mica syntax corpus: the parser and mica.ebnf agree on the docs and examples" {
    var grammar = try loadGrammar();
    defer grammar.deinit();
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var sources: std.ArrayList([:0]const u8) = .empty;
    for ([_][]const u8{ mica.cli.docs.full, mica.cli.docs.cheatsheet, mica.cli.docs.skill, mica.cli.docs.explain_skill }) |doc| {
        var fence: ?usize = null;
        var offset: usize = 0;
        var lines = std.mem.splitScalar(u8, doc, '\n');
        while (lines.next()) |line| {
            const start = offset;
            offset += line.len + 1;
            if (!std.mem.startsWith(u8, line, "```")) continue;
            if (fence) |open| {
                try sources.append(a, try a.dupeSentinel(u8, doc[open..start], 0));
                fence = null;
            } else if (std.mem.eql(u8, std.mem.trim(u8, line[3..], " "), "mica")) {
                fence = @min(offset, doc.len);
            }
        }
    }
    const io = std.testing.io;
    var examples = try std.Io.Dir.cwd().openDir(io, "examples", .{ .iterate = true });
    defer examples.close(io);
    var walker = try examples.walk(a);
    defer walker.deinit();
    while (try walker.next(io)) |entry| {
        if (entry.kind != .file or !std.mem.endsWith(u8, entry.basename, ".mica")) continue;
        if (std.mem.indexOf(u8, entry.path, "/.mica/") != null) continue;
        const text = try entry.dir.readFileAlloc(io, entry.basename, a, .unlimited);
        try sources.append(a, try a.dupeSentinel(u8, text, 0));
    }
    try std.testing.expect(sources.items.len > 20);
    var counts: Counts = .{};
    // `checkAgreement` reads the parser's tokens, which leave out comments.
    for (sources.items) |source| try checkAgreement(std.testing.allocator, a, &grammar, source, &counts);
    // Most of them are programs.
    try std.testing.expect(counts.mutants_accepted * 2 > sources.items.len);
}
