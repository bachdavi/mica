//! Runs every Mica snippet of the public docs (`mica docs`,
//! `--full`, and the bundled skill) through the built `mica` binary, each
//! in a temporary project, as a reader would.
//!
//! Snippets are fenced `mica` blocks, quoted queries in `sh` blocks,
//! and inline code that is a whole query (`output ...`) or a whole what-if
//! (`module what_if { ... }`); inline code counts only when it is a whole
//! output reading `model::`. A snippet reading `model::` is a query, run with
//! `mica query`; any other is a complete model that
//! `mica run` must solve, unless a rule in `rules` gives it a context
//! (files it imports, external data, a reference model to query or extend).
//! Where the docs state a model's results, `expectations` evaluates them
//! over the snippet's run. Every `zig` block (a `mica.zon` or a part of one)
//! must parse as project settings.
const std = @import("std");
const mica = @import("mica");
const assert = std.debug.assert;
const Allocator = std.mem.Allocator;
const DuckDbLibrary = mica.DuckDbLibrary;
const ProjectConfig = mica.ProjectConfig;
const mica_binary = @import("mica_binary");
const snaptest = mica.snaptest;

const Doc = struct { name: []const u8, text: []const u8 };

const docs = [_]Doc{
    .{ .name = "mica.md", .text = mica.cli.docs.full },
    .{ .name = "mica_cheatsheet.md", .text = mica.cli.docs.cheatsheet },
    .{ .name = "SKILL.md", .text = mica.cli.docs.skill },
    .{ .name = "explain/SKILL.md", .text = mica.cli.docs.explain_skill },
};

const Snippet = struct {
    doc: []const u8,
    /// 1-based line of the snippet's first line in `doc`.
    line: u32,
    /// Borrowed from the doc text.
    text: []const u8,
    kind: Kind,

    const Kind = enum { model, query };
};

/// Models that queries, what-ifs, and patches build on: the first fenced
/// model of a doc.
const Reference = enum {
    /// "A complete first model" of the full reference.
    first_model,
    /// "A complete model" of the quick reference.
    quick_reference,

    fn doc(which: Reference) []const u8 {
        return switch (which) {
            .first_model => "mica.md",
            .quick_reference => "mica_cheatsheet.md",
        };
    }
};

const File = struct { path: []const u8, data: []const u8 };
const Database = struct { name: []const u8, sql: []const u8 };

const Context = union(enum) {
    /// A complete model: `mica run` succeeds.
    model,
    /// A model that assumes these declarations.
    model_with: []const u8,
    /// A model (`src/model.mica`) importing these project files.
    files: []const File,
    /// A model reading these DuckDB databases (`data/<name>.duckdb`, created
    /// by `sql`) and CSV files (`data/<path>.csv` named by `path`).
    external: struct { duckdb: []const Database = &.{}, csv: []const File = &.{} },
    /// `mica query --expr` over a run of the reference model.
    query: Reference,
    /// A file importing the reference model as `model.mica`, run with a profile.
    what_if: Reference,
    /// Declarations for the reference model's last module, replacing the
    /// declarations that start with the `replaces` prefixes.
    patch: struct { reference: Reference, replaces: []const []const u8 },
};

/// Contexts of the snippets that are not complete models or queries over the
/// quick reference's model. A rule applies to every snippet containing its
/// anchor; every rule must apply to some snippet.
const Rule = struct { anchor: []const u8, context: Context };

const rules = [_]Rule{
    .{ .anchor = "module data;                 // src/data.mica", .context = .{ .files = &.{
        .{ .path = "src/data.mica", .data = "define item { 1; 2 }\n" },
    } } },
    .{ .anchor = "@\"duckdb://inputs.workers\"", .context = .{ .external = .{
        .duckdb = &.{
            .{ .name = "inputs", .sql = "CREATE TABLE workers(w VARCHAR, team VARCHAR, hours DOUBLE); INSERT INTO workers VALUES ('ana', 'north', 40)" },
            .{ .name = "costs", .sql = "CREATE SCHEMA finance; CREATE TABLE finance.rates(w VARCHAR, cost DOUBLE); INSERT INTO finance.rates VALUES ('ana', 30)" },
        },
        .csv = &.{.{ .path = "demand", .data = "store,day,units\nnorth,mon,3\n" }},
    } } },
    .{ .anchor = "@\"duckdb://inputs.machines\"", .context = .{ .external = .{
        .duckdb = &.{.{ .name = "inputs", .sql = "CREATE TABLE machines(m VARCHAR, kind VARCHAR, hours DOUBLE); INSERT INTO machines VALUES ('A', 'lathe', 40)" }},
        .csv = &.{.{ .path = "demand", .data = "product,units\nwidget,15\n" }},
    } } },
    .{ .anchor = "routeCapacity[", .context = .{ .model_with = "define routeCapacity(w: string, s: string) -> (cap: f64) { (\"north\", \"south\", 10.0) }\n" } },
    .{ .anchor = "module what_if {", .context = .{ .what_if = .quick_reference } },
    .{ .anchor = "module machine_down {", .context = .{ .what_if = .quick_reference } },
    .{ .anchor = "choose unmet(p: string)", .context = .{ .patch = .{
        .reference = .quick_reference,
        .replaces = &.{ "require meetDemand ", "minimize totalHours " },
    } } },
    .{ .anchor = "::amount", .context = .{ .query = .first_model } },
    .{ .anchor = "output tight {", .context = .{ .patch = .{ .reference = .quick_reference, .replaces = &.{} } } },
};

/// A result the docs state for the model snippet containing `anchor`:
/// `mica query --csv` with `arguments` (relation names or `--expr`) over the
/// snippet's run prints `csv`. Every expectation must apply to a snippet
/// that runs as a complete model.
const Expectation = struct { anchor: []const u8, arguments: []const []const u8, csv: []const u8 };

const expectations = [_]Expectation{
    // "A complete first model": three decisions of 2, objective 6.
    .{ .anchor = "output amounts {", .arguments = &.{"total"}, .csv = "value\n6\n" },
    .{ .anchor = "output amounts {", .arguments = &.{"amounts"}, .csv = "k,value\n0,2\n1,2\n2,2\n" },
    .{ .anchor = "function factor(p: Product)", .arguments = &.{"summary"}, .csv = "total\n28\n" },
    .{ .anchor = "output charges {", .arguments = &.{"charges"}, .csv = "warehouse,s,price,total\nA,X,2.5,30\nB,X,1,24\n" },
    // *Partial operations*: `ratio` only for i = 1.
    .{ .anchor = "define ratio(i: i64, r: f64)", .arguments = &.{"ratio"}, .csv = "i,r\n1,0.5\n" },
    // `std::math`: "This complete model has objective 3".
    .{ .anchor = "floor(distance+0.5)", .arguments = &.{"total"}, .csv = "value\n3\n" },
    // Reducers: the total is 18; each distinct cost once is 13.
    .{ .anchor = "define itemCount(n: u64)", .arguments = &.{"total"}, .csv = "t\n18\n" },
    .{ .anchor = "define itemCount(n: u64)", .arguments = &.{ "--expr", "use std::{sum}; output distinct { t: sum { cost for cost where (_, cost) in model::price } }" }, .csv = "t\n13\n" },
    // `cheapest` is 5 for a and b, and 0 for c.
    .{ .anchor = "define cheapest(g: string, c: i64)", .arguments = &.{"cheapest"}, .csv = "g,c\na,5\nb,5\nc,0\n" },
    // `total` is 13, 5 and 0.
    .{ .anchor = "define total(g: string, t: i64)", .arguments = &.{"total"}, .csv = "g,t\na,13\nb,5\nc,0\n" },
    // A read over a stated domain: `total` and `priced` are 9.
    .{ .anchor = "define total -> (t: f64) { t = sum { cost[k] orelse 0.0 for k in item } }", .arguments = &.{"total"}, .csv = "t\n9\n" },
    .{ .anchor = "define priced(t: f64)", .arguments = &.{"priced"}, .csv = "t\n9\n" },
    // Statistics: `best` is cheap for north and fast for south.
    .{ .anchor = "define summary(l: string, best: string", .arguments = &.{ "--expr", "output best { for l, b where (l, b, _, _) in model::summary { l, b } }" }, .csv = "l,b\nnorth,cheap\nsouth,fast\n" },
    // `std::string`: `cleaned` has a row for 1 only.
    .{ .anchor = "define cleaned(row: i64, region: string, quantity: i64)", .arguments = &.{"cleaned"}, .csv = "row,region,quantity\n1,north,12\n" },
};

/// Appends the snippets of `doc` to `snippets`; their text borrows `doc`.
fn extract(a: Allocator, doc: Doc, snippets: *std.ArrayList(Snippet)) !void {
    const Fence = struct { language: []const u8, start: usize, line: u32 };
    var fence: ?Fence = null;
    var offset: usize = 0;
    var number: u32 = 0;
    var lines = std.mem.splitScalar(u8, doc.text, '\n');
    while (lines.next()) |line| {
        number += 1;
        const start = offset;
        offset += line.len + 1;
        if (std.mem.startsWith(u8, line, "```")) {
            if (fence) |open| {
                if (std.mem.eql(u8, open.language, "mica")) try append(a, snippets, doc, open.line, doc.text[open.start..start]);
                fence = null;
            } else {
                fence = .{ .language = std.mem.trim(u8, line[3..], " "), .start = @min(offset, doc.text.len), .line = number + 1 };
            }
            continue;
        }
        if (fence) |open| {
            if (!std.mem.eql(u8, open.language, "sh")) continue;
            const marker: []const u8 = if (std.mem.indexOf(u8, line, "--expr '") != null) "--expr '" else "mica query '";
            const at = std.mem.indexOf(u8, line, marker) orelse continue;
            const argument = line[at + marker.len ..];
            const end = std.mem.indexOfScalar(u8, argument, '\'') orelse continue;
            try snippets.append(a, .{ .doc = doc.name, .line = number, .text = argument[0..end], .kind = .query });
            continue;
        }
        var rest = line;
        while (std.mem.indexOfScalar(u8, rest, '`')) |open| {
            const after = rest[open + 1 ..];
            const close = std.mem.indexOfScalar(u8, after, '`') orelse break;
            const span = after[0..close];
            const what_if = std.mem.startsWith(u8, span, "module what_if {");
            const whole_output = std.mem.startsWith(u8, span, "output ") and isQuery(span);
            if (std.mem.startsWith(u8, span, "for ") and std.mem.endsWith(u8, span, "}") and
                (isQuery(span) or std.mem.indexOf(u8, span, "solution::") != null))
            {
                try snippets.append(a, .{ .doc = doc.name, .line = number, .text = span, .kind = .query });
            } else if (whole_output or what_if) try append(a, snippets, doc, number, span);
            rest = after[close + 1 ..];
        }
    }
    assert(fence == null);
}

fn append(a: Allocator, snippets: *std.ArrayList(Snippet), doc: Doc, line: u32, text: []const u8) !void {
    const kind: Snippet.Kind = if (isQuery(text)) .query else .model;
    try snippets.append(a, .{ .doc = doc.name, .line = line, .text = text, .kind = kind });
}

/// A query, run with `mica query`, reads the saved model under `model::`;
/// a model declares its own outputs without it.
fn isQuery(text: []const u8) bool {
    return std.mem.indexOf(u8, text, "model::") != null;
}

fn reference(snippets: []const Snippet, which: Reference) Snippet {
    for (snippets) |snippet| {
        if (snippet.kind == .model and std.mem.eql(u8, snippet.doc, which.doc())) return snippet;
    }
    unreachable;
}

/// The context of `snippet`, or null when several rules apply.
fn contextOf(snippet: Snippet) ?Context {
    var found: ?Context = null;
    for (rules) |rule| {
        if (std.mem.indexOf(u8, snippet.text, rule.anchor) == null) continue;
        if (found != null) return null;
        found = rule.context;
    }
    return found orelse switch (snippet.kind) {
        .model => .model,
        .query => .{ .query = .quick_reference },
    };
}

/// A temporary project directory; strings belong to the caller's arena.
const Project = struct {
    tmp: std.testing.TmpDir,
    path: []const u8,
    /// Absolute: commands run in the project directory.
    binary: []const u8,

    fn init(a: Allocator) !Project {
        var tmp = std.testing.tmpDir(.{});
        errdefer tmp.cleanup();
        return .{
            .tmp = tmp,
            .path = try tmp.dir.realPathFileAlloc(std.testing.io, ".", a),
            .binary = try std.Io.Dir.cwd().realPathFileAlloc(std.testing.io, mica_binary.path, a),
        };
    }

    fn deinit(project: *Project) void {
        project.tmp.cleanup();
    }

    fn write(project: *Project, sub_path: []const u8, data: []const u8) !void {
        const io = std.testing.io;
        if (std.fs.path.dirname(sub_path)) |directory| try project.tmp.dir.createDirPath(io, directory);
        try project.tmp.dir.writeFile(io, .{ .sub_path = sub_path, .data = data });
    }

    /// Runs `mica args...` in the project; null on success, else its output.
    fn run(project: *Project, a: Allocator, args: []const []const u8) !?[]const u8 {
        return switch (try project.output(a, args)) {
            .stdout => null,
            .failed => |failure| failure,
        };
    }

    /// Runs `mica args...` in the project: its standard output on success,
    /// else everything it printed.
    fn output(project: *Project, a: Allocator, args: []const []const u8) !union(enum) { stdout: []const u8, failed: []const u8 } {
        const argv = try a.alloc([]const u8, args.len + 1);
        argv[0] = project.binary;
        @memcpy(argv[1..], args);
        const result = try std.process.run(a, std.testing.io, .{ .argv = argv, .cwd = .{ .path = project.path } });
        if (result.term.success()) return .{ .stdout = result.stdout };
        return .{ .failed = try std.fmt.allocPrint(a, "$ mica {s}\n{s}{s}", .{ try std.mem.join(a, " ", args), result.stdout, result.stderr }) };
    }
};

/// Evaluates the expectations of `snippet` over the project's latest run;
/// null when each prints what the docs state, else the differences.
fn checkResults(a: Allocator, project: *Project, snippet: Snippet) !?[]const u8 {
    var report: std.Io.Writer.Allocating = .init(a);
    for (expectations) |expectation| {
        if (std.mem.indexOf(u8, snippet.text, expectation.anchor) == null) continue;
        const args = try std.mem.concat(a, []const u8, &.{ &.{ "query", "--csv" }, expectation.arguments });
        switch (try project.output(a, args)) {
            .failed => |failure| try report.writer.print("{s}\n", .{failure}),
            .stdout => |stdout| if (!std.mem.eql(u8, stdout, expectation.csv)) try report.writer.print(
                "$ mica {s}\nexpected:\n{s}found:\n{s}\n",
                .{ try std.mem.join(a, " ", args), expectation.csv, stdout },
            ),
        }
    }
    return if (report.written().len == 0) null else report.written();
}

/// Creates a DuckDB database file at the absolute `path` by running `sql`.
fn createDatabase(a: Allocator, path: []const u8, sql: []const u8) !void {
    const duck = try DuckDbLibrary.load();
    var db: DuckDbLibrary.Database = null;
    if (duck.open(try a.dupeSentinel(u8, path, 0), &db) != .success) return error.DuckDbOpenFailed;
    defer duck.close(&db);
    var connection: DuckDbLibrary.Connection = null;
    if (duck.connect(db, &connection) != .success) return error.DuckDbConnectFailed;
    defer duck.disconnect(&connection);
    var result: DuckDbLibrary.Result = undefined;
    defer duck.destroy_result(&result);
    if (duck.query(connection, try a.dupeSentinel(u8, sql, 0), &result) != .success) {
        std.debug.print("DuckDB: {?s}\n", .{duck.result_error(&result)});
        return error.DuckDbQueryFailed;
    }
}

/// `source` without each declaration that starts with one of `prefixes`
/// (from its line through its matching closing brace and newline).
fn withoutDeclarations(a: Allocator, source: []const u8, prefixes: []const []const u8) ![]const u8 {
    var text = source;
    for (prefixes) |prefix| {
        const at = std.mem.indexOf(u8, text, prefix) orelse return error.DeclarationNotFound;
        const line_start = if (std.mem.lastIndexOfScalar(u8, text[0..at], '\n')) |newline| newline + 1 else 0;
        var depth: usize = 0;
        var end = std.mem.indexOfScalarPos(u8, text, at, '{') orelse return error.DeclarationNotFound;
        while (end < text.len) : (end += 1) {
            if (text[end] == '{') depth += 1;
            if (text[end] == '}') {
                depth -= 1;
                if (depth == 0) break;
            }
        }
        if (end == text.len) return error.DeclarationNotFound;
        const after = if (end + 1 < text.len and text[end + 1] == '\n') end + 2 else end + 1;
        text = try std.mem.concat(a, u8, &.{ text[0..line_start], text[after..] });
    }
    return text;
}

/// Projects with a solved run of each reference model, made on first use.
const References = struct {
    projects: std.EnumArray(Reference, ?Project) = .initFill(null),

    fn deinit(references: *References) void {
        for (&references.projects.values) |*project| if (project.*) |*p| p.deinit();
    }

    /// The project, or the failure output of its run.
    fn get(references: *References, a: Allocator, snippets: []const Snippet, which: Reference) !union(enum) { project: *Project, failed: []const u8 } {
        const slot = references.projects.getPtr(which);
        if (slot.* == null) {
            var project: Project = try .init(a);
            errdefer project.deinit();
            try project.write("mica.zon", ".{}\n");
            try project.write("src/model.mica", reference(snippets, which).text);
            if (try project.run(a, &.{"run"})) |output| {
                project.deinit();
                return .{ .failed = output };
            }
            slot.* = project;
        }
        return .{ .project = &slot.*.? };
    }
};

/// Runs `snippet` in its context; null on success, else what failed.
fn runSnippet(a: Allocator, snippets: []const Snippet, references: *References, snippet: Snippet, context: Context) !?[]const u8 {
    switch (context) {
        .query => |which| {
            const project = switch (try references.get(a, snippets, which)) {
                .project => |project| project,
                .failed => |output| return try std.fmt.allocPrint(a, "the reference model ({t}) failed:\n{s}", .{ which, output }),
            };
            return project.run(a, &.{ "query", "--expr", snippet.text });
        },
        else => {},
    }
    var project: Project = try .init(a);
    defer project.deinit();
    switch (context) {
        .query => unreachable,
        .model => {
            try project.write("mica.zon", ".{}\n");
            try project.write("src/model.mica", snippet.text);
        },
        .model_with => |declarations| {
            try project.write("mica.zon", ".{}\n");
            try project.write("src/model.mica", try std.mem.concat(a, u8, &.{ snippet.text, declarations }));
        },
        .files => |files| {
            try project.write("mica.zon", ".{}\n");
            try project.write("src/model.mica", snippet.text);
            for (files) |file| try project.write(file.path, file.data);
        },
        .external => |sources| {
            var config: std.Io.Writer.Allocating = .init(a);
            try config.writer.writeAll(".{ .external = .{ .duckdb = .{");
            try project.tmp.dir.createDirPath(std.testing.io, "data");
            for (sources.duckdb) |database| {
                const path = try std.fmt.allocPrint(a, "data/{s}.duckdb", .{database.name});
                try createDatabase(a, try std.fs.path.join(a, &.{ project.path, path }), database.sql);
                try config.writer.print(" .{{ .name = \"{s}\", .path = \"{s}\" }},", .{ database.name, path });
            }
            try config.writer.writeAll(" }, .csv = .{");
            for (sources.csv) |file| {
                const path = try std.fmt.allocPrint(a, "data/{s}.csv", .{file.path});
                try project.write(path, file.data);
                try config.writer.print(" .{{ .name = \"{s}\", .path = \"{s}\" }},", .{ file.path, path });
            }
            try config.writer.writeAll(" } } }\n");
            try project.write("mica.zon", config.written());
            try project.write("src/model.mica", snippet.text);
        },
        .what_if => |which| {
            try project.write("mica.zon", ".{ .profiles = .{ .{ .name = \"what_if\", .include = .{\"src/what_if.mica\"} } } }\n");
            try project.write("src/model.mica", reference(snippets, which).text);
            try project.write("src/what_if.mica", snippet.text);
            return project.run(a, &.{ "run", "--profile", "what_if" });
        },
        .patch => |patch| {
            const base = try withoutDeclarations(a, reference(snippets, patch.reference).text, patch.replaces);
            // Before the closing brace of the last module.
            const close = std.mem.lastIndexOfScalar(u8, base, '}') orelse return "the reference model has no module";
            try project.write("mica.zon", ".{}\n");
            try project.write("src/model.mica", try std.mem.concat(a, u8, &.{ base[0..close], snippet.text, base[close..] }));
        },
    }
    if (try project.run(a, &.{"run"})) |failure| return failure;
    return checkResults(a, &project, snippet);
}

test "every Mica snippet of the docs and the skill runs" {
    var arena: std.heap.ArenaAllocator = .init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var snippets: std.ArrayList(Snippet) = .empty;
    for (docs) |doc| try extract(a, doc, &snippets);
    var report: std.Io.Writer.Allocating = .init(a);
    var failures: usize = 0;
    for (rules) |rule| {
        for (snippets.items) |snippet| {
            if (std.mem.indexOf(u8, snippet.text, rule.anchor) != null) break;
        } else {
            failures += 1;
            try report.writer.print("rule '{s}' applies to no snippet; remove it\n\n", .{rule.anchor});
        }
    }
    for (expectations) |expectation| {
        for (snippets.items) |snippet| {
            if (std.mem.indexOf(u8, snippet.text, expectation.anchor) == null) continue;
            if (contextOf(snippet)) |context| if (context == .model) break;
        } else {
            failures += 1;
            try report.writer.print("expectation '{s}' applies to no complete model; remove it\n\n", .{expectation.anchor});
        }
    }
    var references: References = .{};
    defer references.deinit();
    for (snippets.items) |snippet| {
        const context = contextOf(snippet) orelse {
            failures += 1;
            try report.writer.print("{s}:{d}: several rules apply\n\n", .{ snippet.doc, snippet.line });
            continue;
        };
        const failure = try runSnippet(a, snippets.items, &references, snippet, context) orelse continue;
        failures += 1;
        try report.writer.print("{s}:{d} ({t}):\n{s}\n{s}\n", .{ snippet.doc, snippet.line, context, snippet.text, failure });
    }
    if (failures != 0) {
        std.debug.print("{d} of {d} doc snippets failed:\n\n{s}", .{ failures, snippets.items.len, report.written() });
        return error.DocSnippetFailed;
    }
}

test "a run names the failing instances of each conjunct of an expectation, beside operations without a result" {
    var arena: std.heap.ArenaAllocator = .init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var project = try Project.init(a);
    defer project.deinit();
    try project.write("mica.zon", ".{ .model = \"src/model.mica\" }\n");
    try project.write("src/model.mica",
        \\define p { 0; 1; 2; 3 }
        \\define q { 1; 2 }
        \\expect both { forall x in q { x > 1 } and forall y in p { y in q } and exists z { z in p and z > 5 } }
        \\expect ratio { forall x where x in p { 6 / x > 2 } }
        \\expect range { forall x in p { x >= 1 and x < 3 and x != 2 } }
        \\
    );
    const failure = try project.run(a, &.{"run"}) orelse return error.TestUnexpectedResult;
    // The report, without the run's id. `ratio` shows the side of its
    // comparison per failing instance, with no value where `/` has none.
    var messages: std.Io.Writer.Allocating = .init(a);
    var lines = std.mem.splitScalar(u8, failure, '\n');
    while (lines.next()) |line| if (!std.mem.startsWith(u8, line, "Run: ")) try messages.writer.print("{s}\n", .{line});
    try snaptest.snap(@src(),
        \\$ mica run
        \\Compilation time: <snap:ignore>
        \\src/model.mica:4:42: error: '/' has no result for 1 row of 'ratio' (division by zero, overflow, or a non-finite float)
        \\  |
        \\4 | expect ratio { forall x where x in p { 6 / x > 2 } }
        \\  |                                          ^
        \\src/model.mica:3:33: error: expectation both fails for x = 1
        \\  |
        \\3 | expect both { forall x in q { x > 1 } and forall y in p { y in q } and exists z { z in p and z > 5 } }
        \\  |                                 ^
        \\src/model.mica:3:64: error: expectation both fails for 2 instances, e.g. (y = 0), (y = 3)
        \\  |
        \\3 | expect both { forall x in q { x > 1 } and forall y in p { y in q } and exists z { z in p and z > 5 } }
        \\  |                                                                ^
        \\src/model.mica:3:72: error: expectation both fails
        \\  |
        \\3 | expect both { forall x in q { x > 1 } and forall y in p { y in q } and exists z { z in p and z > 5 } }
        \\  |                                                                        ^~~~~~
        \\src/model.mica:4:46: error: expectation ratio fails for 2 instances
        \\  |
        \\4 | expect ratio { forall x where x in p { 6 / x > 2 } }
        \\  |                                              ^
        \\x | 6 / x
        \\--+------
        \\0 | -
        \\3 | 2
        \\src/model.mica:5:34: error: expectation range fails for x = 0
        \\  |
        \\5 | expect range { forall x in p { x >= 1 and x < 3 and x != 2 } }
        \\  |                                  ^~
        \\src/model.mica:5:45: error: expectation range fails for x = 3
        \\  |
        \\5 | expect range { forall x in p { x >= 1 and x < 3 and x != 2 } }
        \\  |                                             ^
        \\src/model.mica:5:55: error: expectation range fails for x = 2
        \\  |
        \\5 | expect range { forall x in p { x >= 1 and x < 3 and x != 2 } }
        \\  |                                                       ^~
        \\src/model.mica: grounding failed: operations without a result (see above) are errors; guard them (e.g. `c != 0.0 and r = l / c`)
        \\
        \\
    ).diff(messages.written());
}

test "a model brings the run's results in with `use solution`; a query has them in scope" {
    var arena: std.heap.ArenaAllocator = .init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var project = try Project.init(a);
    defer project.deinit();
    try project.write("mica.zon", ".{ .model = \"src/model.mica\" }\n");
    const model =
        \\choose make(k: i64) -> (x: continuous) { k in 1..3 and x <= 3.0 }
        \\maximize total { make[1] + make[2] }
        \\module report {
        \\    USE
        \\    output state { for s, v where s in solution::status and v in solution::objective { s, v } }
        \\}
        \\
    ;
    try project.write("src/model.mica", try std.mem.replaceOwned(u8, a, model, "USE", "use super::make;"));
    const failure = try project.run(a, &.{"check"}) orelse return error.TestUnexpectedResult;
    try snaptest.snap(@src(),
        \\$ mica check
        \\src/model.mica:5:40: error: unknown relation 'solution::status'
        \\  |
        \\5 |     output state { for s, v where s in solution::status and v in solution::objective { s, v } }
        \\  |                                        ^~~~~~~~
        \\help: The run's results are no part of the model; add `use solution;` to this file.
        \\
    ).diff(failure);

    try project.write("src/model.mica", try std.mem.replaceOwned(u8, a, model, "USE", "use solution;"));
    var out: std.Io.Writer.Allocating = .init(a);
    for ([_][]const []const u8{
        &.{"run"},
        &.{ "query", "--csv", "--expr", "output state { for s, v where s in solution::status and v in solution::objective { s, v } }" },
    }) |args| switch (try project.output(a, args)) {
        .failed => |text| {
            std.debug.print("{s}\n", .{text});
            return error.TestUnexpectedResult;
        },
        .stdout => |text| try out.writer.writeAll(text[std.mem.indexOf(u8, text, "report::state") orelse 0 ..]),
    };
    try snaptest.snap(@src(),
        \\report::state:
        \\s       | v
        \\--------+--
        \\optimal | 6
        \\(1 row)
        \\s,v
        \\optimal,6
        \\
    ).diff(out.written());
}

test "snippets are fenced Mica, sh --expr arguments, and inline query expressions and what-ifs" {
    var arena: std.heap.ArenaAllocator = .init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const doc: Doc = .{ .name = "doc.md", .text =
        \\Inline `define x { 1 }` is prose; `output result { for k where k in model::x { k } }` is a query.
        \\`module w { }` is prose; `module what_if { }` is a what-if.
        \\```mica
        \\define x { 1 }
        \\```
        \\```sh
        \\mica run
        \\mica query --expr 'output result { for k where k in model::x { k } }'
        \\mica query 'for s in solution::status { s }'
        \\```
        \\```zig
        \\.{ .model = "`output o { for k where k = 1 { k } }`" }
        \\```
        \\
    };
    var snippets: std.ArrayList(Snippet) = .empty;
    try extract(a, doc, &snippets);
    var out: std.Io.Writer.Allocating = .init(a);
    for (snippets.items) |snippet| try out.writer.print("{d} {t}: {s}|\n", .{ snippet.line, snippet.kind, snippet.text });
    try snaptest.snap(@src(),
        \\1 query: output result { for k where k in model::x { k } }|
        \\2 model: module what_if { }|
        \\4 model: define x { 1 }
        \\|
        \\8 query: output result { for k where k in model::x { k } }|
        \\9 query: for s in solution::status { s }|
        \\
    ).diff(out.written());
}

test "a patch removes whole declarations" {
    var arena: std.heap.ArenaAllocator = .init(std.testing.allocator);
    defer arena.deinit();
    const source = "module n {\n    define a { 1 }\n    require r {\n        exists v { v in x and { v } }\n    }\n    define b { 2 }\n}\n";
    try snaptest.snap(@src(),
        \\module n {
        \\    define a { 1 }
        \\    define b { 2 }
        \\}
        \\
    ).diff(try withoutDeclarations(arena.allocator(), source, &.{"require r "}));
}

/// Appends the `zig` blocks of `doc` to `blocks`, each as a whole
/// `mica.zon`: a block holding only some fields (e.g. `.profiles = ...,`)
/// is wrapped in `.{ }`. Leading comment lines are dropped.
const ZonBlock = struct {
    /// 1-based line of the block's first line in its doc.
    line: u32,
    /// A whole `mica.zon`, owned by the caller's arena.
    source: [:0]const u8,
};

fn zonBlocks(a: Allocator, doc: Doc, blocks: *std.ArrayList(ZonBlock)) !void {
    var open: ?struct { start: usize, line: u32 } = null;
    var offset: usize = 0;
    var number: u32 = 0;
    var lines = std.mem.splitScalar(u8, doc.text, '\n');
    while (lines.next()) |line| {
        number += 1;
        const start = offset;
        offset += line.len + 1;
        if (!std.mem.startsWith(u8, line, "```")) continue;
        if (open) |block| {
            var text = doc.text[block.start..start];
            while (std.mem.startsWith(u8, std.mem.trimStart(u8, text, " "), "//")) {
                text = text[(std.mem.indexOfScalar(u8, text, '\n') orelse text.len - 1) + 1 ..];
            }
            const whole = std.mem.startsWith(u8, std.mem.trimStart(u8, text, " \n"), ".{");
            const source = if (whole) try a.dupeSentinel(u8, text, 0) else try std.mem.concatWithSentinel(a, u8, &.{ ".{\n", text, "}\n" }, 0);
            try blocks.append(a, .{ .line = block.line, .source = source });
            open = null;
        } else if (std.mem.eql(u8, std.mem.trim(u8, line[3..], " "), "zig")) {
            open = .{ .start = @min(offset, doc.text.len), .line = number + 1 };
        }
    }
}

test "every mica.zon block of the docs and the skill parses" {
    var arena: std.heap.ArenaAllocator = .init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var report: std.Io.Writer.Allocating = .init(a);
    var count: usize = 0;
    var failures: usize = 0;
    for (docs) |doc| {
        var blocks: std.ArrayList(ZonBlock) = .empty;
        try zonBlocks(a, doc, &blocks);
        for (blocks.items) |block| {
            count += 1;
            var err: std.Io.Writer.Allocating = .init(a);
            _ = ProjectConfig.parse(std.testing.allocator, a, block.source, &err.writer) catch |e| switch (e) {
                error.InvalidConfig => {
                    failures += 1;
                    try report.writer.print("{s}:{d}:\n{s}\n{s}\n", .{ doc.name, block.line, block.source, err.written() });
                    continue;
                },
                else => return e,
            };
        }
    }
    if (failures != 0) {
        std.debug.print("{d} of {d} mica.zon blocks failed:\n\n{s}", .{ failures, count, report.written() });
        return error.DocZonFailed;
    }
    try std.testing.expect(count != 0);
}
