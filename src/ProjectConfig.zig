//! Project settings from `mica.zon`. Parsed strings and slices belong to the
//! caller's arena. Settings resolve in layers: base fields, then the selected
//! profile. The project directory is the nearest one holding `mica.zon`,
//! from the working directory upward (see `locate`).
const std = @import("std");
const assert = std.debug.assert;
const ProjectConfig = @This();
const backend = @import("solver/backend_kind.zig");
const build_options = @import("config");
const snaptest = @import("testing/snaptest.zig");

/// Identifies the problem in run summaries and saved run metadata.
name: ?[]const u8 = null,
/// The mica version that created the project; `mica init` writes it.
mica_version: ?[]const u8 = null,
description: ?[]const u8 = null,
/// Root file of the model. A `module data;` in it adds `data.mica` from
/// the same directory as the module `data`, and so on down the tree.
model: []const u8 = "src/model.mica",
/// More root files, beside `model`: their declarations are top-level too.
/// A profile sets these to add a what-if (`src/scenarios/peak.mica`).
include: []const []const u8 = &.{},
/// Override the file of a `module name;` by fully qualified module name.
modules: []const Module = &.{},
/// Every external source a model reads (`@"<scheme>://..."`).
external: External = .{},
/// Fully qualified objective; required when the model has several.
objective: ?[]const u8 = null,
solver: backend.Kind = .highs,
warm_start: bool = true,
solver_options: []const []const u8 = &.{},
solver_files: SolverFiles = .{},
/// After each run, delete the oldest runs beyond this many; null keeps all.
keep_runs: ?u32 = null,
/// Fully qualified names of requirements allowed to have no instances.
allow_empty_requirements: []const []const u8 = &.{},
/// The most solves of one run. A model with lazy requirements (requirements
/// that read the run's results) is solved again while they add constraint
/// rows; a run that still adds rows after this many solves fails.
max_rounds: u32 = 50,
/// Draw live progress on standard error while `run` and `query` work. Runs
/// always record their progress in `spans.jsonl` in the run directory.
progress: bool = false,
/// Named overrides selected with `mica run --profile <name>`.
profiles: []const Profile = &.{},

pub const Module = struct { name: []const u8, path: []const u8 };

pub const External = struct {
    /// DuckDB input databases, opened read-only. Models read their tables as
    /// `@"duckdb://<database>.<table>"` (or `<database>.<schema>.<table>`);
    /// with a single database, `@"duckdb://<table>"` reads from it too.
    duckdb: []const Database = &.{},
    /// CSV input files with a header row, read as `@"csv://<name>"`.
    csv: []const CsvFile = &.{},
};

pub const Database = struct {
    /// DuckDB catalog name the model qualifies tables with.
    name: []const u8,
    /// Relative to the project directory.
    path: []const u8,
};

pub const CsvFile = struct {
    /// The model reads the file as `@"csv://<name>"`.
    name: []const u8,
    /// Relative to the project directory.
    path: []const u8,
    /// Logical columns in argument order; empty means positional.
    columns: []const []const u8 = &.{},
    optional: bool = false,
    missing_as_empty: bool = false,
    /// Omit rows with unquoted empty fields in the read projection.
    skip_nulls: bool = false,
};

/// Profile overrides of `External`; unset lists keep the base list.
pub const ProfileExternal = struct {
    duckdb: ?[]const Database = null,
    csv: ?[]const CsvFile = null,
};

/// Solver-native files saved with each run besides the solver log.
pub const SolverFiles = struct {
    /// The model as the solver received it.
    model: ?ModelFormat = null,
    /// The solver's own solution file.
    solution: bool = false,

    pub const ModelFormat = enum { mps, lp };
};

/// Unset fields keep the base setting. `solver_options` are appended after the
/// base options when the backend is unchanged, so profile assignments win;
/// `external.duckdb` and `external.csv` each replace the whole list.
pub const Profile = struct {
    name: []const u8,
    description: ?[]const u8 = null,
    model: ?[]const u8 = null,
    /// Replaces `include`.
    include: ?[]const []const u8 = null,
    external: ?ProfileExternal = null,
    objective: ?[]const u8 = null,
    solver: ?backend.Kind = null,
    warm_start: ?bool = null,
    solver_options: []const []const u8 = &.{},
    solver_files: ?SolverFiles = null,
    keep_runs: ?u32 = null,
    max_rounds: ?u32 = null,
    progress: ?bool = null,
};

pub const filename = "mica.zon";

/// `mica init` writes the project name between the two halves.
const template_head =
    \\.{
    \\    .name = "
;
const template_tail =
    \\",
    \\    .mica_version = "
++ build_options.version ++
    \\",
    \\    // .description = "What the model decides.",
    \\    .model = "src/model.mica",
    \\    // Every external source the model reads. References are positional:
    \\    // one term or `_` per column of the source.
    \\    .external = .{
    \\        // DuckDB databases, opened read-only. Read tables as
    \\        // @"duckdb://inputs.items"(id, _, price); with one
    \\        // database, @"duckdb://items"(...) works too.
    \\        .duckdb = .{
    \\            // .{ .name = "inputs", .path = "data/inputs.duckdb" },
    \\        },
    \\        // CSV files with a header row, read as @"csv://demand"(store, qty).
    \\        .csv = .{
    \\            // .{ .name = "demand", .path = "data/demand.csv" },
    \\        },
    \\    },
    \\    .objective = null, // Select automatically when there is one objective.
    \\    .solver = .highs, // .highs or .gurobi
    \\    .warm_start = true, // Offer the last compatible assignment to the solver.
    \\    .solver_options = .{
    \\        // "time_limit=60", // HiGHS; use "TimeLimit=60" for Gurobi.
    \\    },
    \\    // Each run saves the solver log; also save these solver files:
    \\    .solver_files = .{
    \\        .model = null, // .mps or .lp
    \\        .solution = false,
    \\    },
    \\    .keep_runs = null, // Delete the oldest runs beyond this many.
    \\    .max_rounds = 50, // Most solves of a run with lazy requirements.
    \\    // Draw live progress on stderr; runs always record spans.jsonl.
    \\    .progress = false,
    \\    // Select with: mica run --profile quick
    \\    .profiles = .{
    \\        .{
    \\            .name = "quick",
    \\            .description = "Short time limit for development.",
    \\            .solver_options = .{"time_limit=10"},
    \\        },
    \\        .{
    \\            .name = "production",
    \\            .description = "Tight optimality gap.",
    \\            .solver_options = .{"mip_rel_gap=0.0001"},
    \\        },
    \\    },
    \\}
    \\
;

pub const starter =
    \\// Run with: mica run
    \\// Inspect the solution with: mica query plan::make
    \\use std::sum;
    \\
    \\module source {
    \\    // An entity is a thing with a key: `p.hours` reads a field of the
    \\    // product with key `p`.
    \\    entity Product(name: string) { margin: f64, hours: f64 }
    \\    define Product {
    \\        ("widget", 3.0, 2.0);
    \\        ("gizmo", 5.0, 4.0)
    \\    }
    \\}
    \\
    \\module plan {
    \\    use source::Product;
    \\
    \\    // One decision per product. Individual bounds go directly to the
    \\    // solver as variable bounds.
    \\    choose make(p in Product) -> (units: integer) {
    \\        units >= 0
    \\    }
    \\
    \\    // Requirements express relationships and shared resource limits.
    \\    // This one is a single constraint; `forall p in Product { ... }`
    \\    // gives one per product. Read the product's hours with `p.hours`
    \\    // and its decision with `make[p]`.
    \\    require capacity {
    \\        sum { p.hours * make[p] for p in Product } <= 40.0
    \\    }
    \\
    \\    maximize profit {
    \\        sum { p.margin * make[p] for p in Product }
    \\    }
    \\
    \\    // Printed after the solve, decisions at their values.
    \\    output production {
    \\        for p in Product {
    \\            p,
    \\            units: make[p],
    \\        }
    \\    }
    \\}
    \\
;

pub fn load(gpa: std.mem.Allocator, arena: std.mem.Allocator, io: std.Io, dir: std.Io.Dir, err: *std.Io.Writer) !ProjectConfig {
    const source = dir.readFileAllocOptions(io, filename, arena, .unlimited, .of(u8), 0) catch |e| switch (e) {
        error.FileNotFound => return .{},
        else => {
            try err.print("{s}: {s}\n", .{ filename, @errorName(e) });
            return error.InvalidConfig;
        },
    };
    return parse(gpa, arena, source, err);
}

pub fn parse(gpa: std.mem.Allocator, arena: std.mem.Allocator, source: [:0]const u8, err: *std.Io.Writer) !ProjectConfig {
    var diagnostics: std.zon.parse.Diagnostics = undefined;
    const config = std.zon.parse.fromSlice(ProjectConfig, .{
        .gpa = gpa,
        .arena = arena,
        .source = source,
        .diagnostics = &diagnostics,
    }) catch |e| switch (e) {
        error.OutOfMemory => return e,
        error.ParseZon => {
            try err.print("{f}", .{diagnostics.fmt(filename)});
            return error.InvalidConfig;
        },
    };
    if (config.model.len == 0) {
        try err.writeAll("mica.zon: model must be a nonempty file path.\n");
        return error.InvalidConfig;
    }
    try validateDatabases(config.external.duckdb, err);
    for (config.modules, 0..) |mapping, i| {
        if (mapping.path.len == 0 or mapping.name.len == 0) {
            try err.writeAll("mica.zon: a module mapping needs a name and path.\n");
            return error.InvalidConfig;
        }
        for (config.modules[0..i]) |other| if (std.mem.eql(u8, other.name, mapping.name)) {
            try err.print("mica.zon: duplicate module mapping '{s}'.\n", .{mapping.name});
            return error.InvalidConfig;
        };
    }
    try validateCsv(config.external.csv, err);
    if (config.keep_runs) |keep| if (keep == 0) {
        try err.writeAll("mica.zon: keep_runs must be at least 1, or null to keep all runs.\n");
        return error.InvalidConfig;
    };
    if (config.max_rounds == 0) {
        try err.writeAll("mica.zon: max_rounds must be at least 1.\n");
        return error.InvalidConfig;
    }
    for (config.profiles, 0..) |profile, i| {
        if (profile.name.len == 0) {
            try err.writeAll("mica.zon: profile names must be nonempty.\n");
            return error.InvalidConfig;
        }
        if (profile.model) |model| if (model.len == 0) {
            try err.print("mica.zon: profile '{s}': model must be a nonempty file path.\n", .{profile.name});
            return error.InvalidConfig;
        };
        if (profile.external) |sources| {
            if (sources.duckdb) |databases| try validateDatabases(databases, err);
            if (sources.csv) |files| try validateCsv(files, err);
        }
        if (profile.keep_runs) |keep| if (keep == 0) {
            try err.print("mica.zon: profile '{s}': keep_runs must be at least 1.\n", .{profile.name});
            return error.InvalidConfig;
        };
        if (profile.max_rounds) |rounds| if (rounds == 0) {
            try err.print("mica.zon: profile '{s}': max_rounds must be at least 1.\n", .{profile.name});
            return error.InvalidConfig;
        };
        for (config.profiles[0..i]) |earlier| if (std.mem.eql(u8, earlier.name, profile.name)) {
            try err.print("mica.zon: duplicate profile '{s}'.\n", .{profile.name});
            return error.InvalidConfig;
        };
    }
    return config;
}

/// Returns the config with the named profile applied; `profiles` is kept so the
/// result can still list them. Strings borrow self; the merged options slice
/// belongs to arena. Unknown names report the available profiles.
pub fn select(self: ProjectConfig, arena: std.mem.Allocator, name: []const u8, err: *std.Io.Writer) !ProjectConfig {
    const profile = for (self.profiles) |profile| {
        if (std.mem.eql(u8, profile.name, name)) break profile;
    } else {
        try err.print("Unknown profile '{s}'.", .{name});
        if (self.profiles.len == 0) {
            try err.print(" {s} defines no profiles.\n", .{filename});
        } else {
            try err.writeAll(" Available:");
            for (self.profiles) |available| try err.print(" {s}", .{available.name});
            try err.writeByte('\n');
        }
        return error.InvalidConfig;
    };
    var result = self;
    if (profile.model) |model| result.model = model;
    if (profile.include) |include| result.include = include;
    if (profile.external) |sources| {
        if (sources.duckdb) |databases| result.external.duckdb = databases;
        if (sources.csv) |files| result.external.csv = files;
    }
    if (profile.objective) |objective| result.objective = objective;
    if (profile.solver) |solver| result.solver = solver;
    if (profile.warm_start) |enabled| result.warm_start = enabled;
    if (profile.solver_files) |files| result.solver_files = files;
    if (profile.keep_runs) |keep| result.keep_runs = keep;
    if (profile.max_rounds) |rounds| result.max_rounds = rounds;
    if (profile.progress) |progress| result.progress = progress;
    result.solver_options = try self.options(arena, result.solver, profile.solver_options);
    assert(result.solver_options.len >= profile.solver_options.len);
    return result;
}

/// Where a command runs: the project directory and where the user stands in it.
/// Strings belong to the arena passed to `locate`.
pub const Location = struct {
    /// Absolute project directory; the starting directory when no `mica.zon`
    /// was found on the way up.
    root: []const u8,
    /// The starting directory relative to `root`; empty when they are the same.
    subdirectory: []const u8,
    /// Absolute path of `mica.zon`, when there is one.
    config: ?[]const u8,
};

/// Searches `start` (absolute, without symlinks) and its parents for
/// `mica.zon`.
pub fn locate(arena: std.mem.Allocator, io: std.Io, start: []const u8) !Location {
    assert(std.fs.path.isAbsolute(start));
    var directory: []const u8 = start;
    while (true) {
        const candidate = try std.fs.path.join(arena, &.{ directory, filename });
        if (std.Io.Dir.cwd().access(io, candidate, .{})) |_| {
            const rest = start[directory.len..];
            assert(rest.len == 0 or std.fs.path.isSep(rest[0]) or std.fs.path.isSep(directory[directory.len - 1]));
            return .{ .root = directory, .subdirectory = std.mem.trimStart(u8, rest, std.fs.path.sep_str), .config = candidate };
        } else |e| switch (e) {
            error.FileNotFound => {},
            else => return e,
        }
        directory = std.fs.path.dirname(directory) orelse return .{ .root = start, .subdirectory = "", .config = null };
    }
}

/// The settings as `mica config` shows them; `dir` is the project
/// directory, used to flag missing database files.
pub fn render(self: ProjectConfig, io: std.Io, dir: std.Io.Dir, out: *std.Io.Writer) !void {
    const label = "{s: <16}";
    try out.print(label ++ "{s}\n", .{ "name", self.name orelse "-" });
    if (self.mica_version) |version| try out.print(label ++ "{s}\n", .{ "mica_version", version });
    if (self.description) |description| try out.print(label ++ "{s}\n", .{ "description", description });
    try out.print(label ++ "{s}\n", .{ "model", self.model });
    for (self.include, 0..) |path, i| try out.print(label ++ "{s}\n", .{ if (i == 0) "include" else "", path });
    if (self.external.duckdb.len == 0) try out.print(label ++ "none\n", .{"duckdb"});
    var width: usize = 0;
    for (self.external.duckdb) |database| width = @max(width, database.name.len);
    for (self.external.duckdb, 0..) |database, i| {
        try out.print(label ++ "{s}", .{ if (i == 0) "duckdb" else "", database.name });
        try out.splatByteAll(' ', width - database.name.len + 2);
        try out.writeAll(database.path);
        dir.access(io, database.path, .{}) catch try out.writeAll("  (missing)");
        try out.writeByte('\n');
    }
    if (self.external.csv.len == 0) try out.print(label ++ "none\n", .{"csv"});
    width = 0;
    for (self.external.csv) |file| width = @max(width, file.name.len);
    for (self.external.csv, 0..) |file, i| {
        try out.print(label ++ "{s}", .{ if (i == 0) "csv" else "", file.name });
        try out.splatByteAll(' ', width - file.name.len + 2);
        try out.writeAll(file.path);
        dir.access(io, file.path, .{}) catch try out.writeAll("  (missing)");
        try out.writeByte('\n');
    }
    try out.print(label ++ "{s}\n", .{ "objective", self.objective orelse "automatic (the only objective, or feasibility)" });
    try out.print(label ++ "{t}\n", .{ "solver", self.solver });
    try out.print(label ++ "{s}\n", .{ "warm_start", if (self.warm_start) "on" else "off" });
    if (self.solver_options.len == 0) try out.print(label ++ "defaults\n", .{"solver_options"});
    for (self.solver_options, 0..) |option, i| try out.print(label ++ "{s}\n", .{ if (i == 0) "solver_options" else "", option });
    try out.print(label ++ "log", .{"solver_files"});
    if (self.solver_files.model) |format| try out.print(", model ({t})", .{format});
    if (self.solver_files.solution) try out.writeAll(", solution");
    try out.writeByte('\n');
    if (self.keep_runs) |keep| try out.print(label ++ "{d}\n", .{ "keep_runs", keep }) else try out.print(label ++ "all\n", .{"keep_runs"});
    try out.print(label ++ "{d}\n", .{ "max_rounds", self.max_rounds });
    try out.print(label ++ "{s}\n", .{ "progress", if (self.progress) "live on stderr" else "off (runs record spans.jsonl)" });
    if (self.profiles.len == 0) try out.print(label ++ "none\n", .{"profiles"});
    width = 0;
    for (self.profiles) |profile| width = @max(width, profile.name.len);
    for (self.profiles, 0..) |profile, i| {
        try out.print(label ++ "{s}", .{ if (i == 0) "profiles" else "", profile.name });
        if (profile.description) |description| {
            try out.splatByteAll(' ', width - profile.name.len + 2);
            try out.writeAll(description);
        }
        try out.writeByte('\n');
    }
}

/// Writes the starter `mica.zon` with `name` escaped as a Zig string.
pub fn writeTemplate(w: *std.Io.Writer, name: []const u8) std.Io.Writer.Error!void {
    try w.writeAll(template_head);
    try std.zig.stringEscape(name, w);
    try w.writeAll(template_tail);
}

/// Exclusive creation preserves existing project files, including on repeat init.
/// `name` becomes the project name in a newly created `mica.zon`.
pub fn initialize(gpa: std.mem.Allocator, io: std.Io, dir: std.Io.Dir, name: []const u8, out: *std.Io.Writer) !void {
    var config: std.Io.Writer.Allocating = try .initCapacity(gpa, template_head.len + name.len + template_tail.len);
    defer config.deinit();
    try writeTemplate(&config.writer, name);
    try dir.createDirPath(io, "src");
    try create(io, dir, "src/model.mica", starter, out);
    try create(io, dir, filename, config.written(), out);
}

fn create(io: std.Io, dir: std.Io.Dir, path: []const u8, text: []const u8, out: *std.Io.Writer) !void {
    const file = dir.createFile(io, path, .{ .exclusive = true }) catch |e| switch (e) {
        error.PathAlreadyExists => {
            try out.print("Kept existing {s}\n", .{path});
            return;
        },
        else => return e,
    };
    defer file.close(io);
    try file.writeStreamingAll(io, text);
    try out.print("Created {s}\n", .{path});
}

/// Backend options are applied in order, so profile assignments override base
/// assignments with the same name. The returned slice belongs to arena; strings
/// borrow the config. Switching backends drops incompatible base options.
fn options(self: ProjectConfig, arena: std.mem.Allocator, solver: backend.Kind, overrides: []const []const u8) ![]const []const u8 {
    const defaults = if (solver == self.solver) self.solver_options else &.{};
    const result = try arena.alloc([]const u8, defaults.len + overrides.len);
    @memcpy(result[0..defaults.len], defaults);
    @memcpy(result[defaults.len..], overrides);
    return result;
}

/// Catalog names DuckDB reserves or that would read as a schema.
const reserved_names = [_][]const u8{ "memory", "system", "temp", "main" };

fn isIdentifier(name: []const u8) bool {
    if (name.len == 0 or !(std.ascii.isAlphabetic(name[0]) or name[0] == '_')) return false;
    for (name) |ch| if (!std.ascii.isAlphanumeric(ch) and ch != '_') return false;
    return true;
}

/// Names must be unique identifiers so `@"duckdb://<name>.<table>"` is
/// unambiguous.
fn validateDatabases(databases: []const Database, err: *std.Io.Writer) !void {
    for (databases, 0..) |database, i| {
        if (!isIdentifier(database.name)) {
            try err.print("mica.zon: database name '{s}' must be an identifier (letters, digits, underscores).\n", .{database.name});
            return error.InvalidConfig;
        }
        for (reserved_names) |reserved| if (std.ascii.eqlIgnoreCase(reserved, database.name)) {
            try err.print("mica.zon: database name '{s}' is reserved by DuckDB; choose another.\n", .{database.name});
            return error.InvalidConfig;
        };
        if (database.path.len == 0) {
            try err.print("mica.zon: database '{s}' needs a nonempty path.\n", .{database.name});
            return error.InvalidConfig;
        }
        for (databases[0..i]) |earlier| if (std.ascii.eqlIgnoreCase(earlier.name, database.name)) {
            try err.print("mica.zon: duplicate database '{s}'.\n", .{database.name});
            return error.InvalidConfig;
        };
    }
}

/// Names must be unique identifiers, the whole of `@"csv://<name>"`.
fn validateCsv(files: []const CsvFile, err: *std.Io.Writer) !void {
    for (files, 0..) |file, i| {
        if ((file.optional or file.missing_as_empty) and file.columns.len == 0) {
            try err.print("mica.zon: CSV source '{s}' needs .columns when the file or columns may be missing.\n", .{file.name});
            return error.InvalidConfig;
        }
        for (file.columns, 0..) |column, j| {
            if (column.len != 0 and indexOfName(file.columns[0..j], column) == null) continue;
            try err.print("mica.zon: CSV source '{s}' needs distinct nonempty column names.\n", .{file.name});
            return error.InvalidConfig;
        }
        if (!isIdentifier(file.name)) {
            try err.print("mica.zon: CSV name '{s}' must be an identifier (letters, digits, underscores).\n", .{file.name});
            return error.InvalidConfig;
        }
        if (file.path.len == 0) {
            try err.print("mica.zon: CSV source '{s}' needs a nonempty path.\n", .{file.name});
            return error.InvalidConfig;
        }
        for (files[0..i]) |earlier| if (std.mem.eql(u8, earlier.name, file.name)) {
            try err.print("mica.zon: duplicate CSV source '{s}'.\n", .{file.name});
            return error.InvalidConfig;
        };
    }
}

fn indexOfName(names: []const []const u8, name: []const u8) ?usize {
    for (names, 0..) |candidate, i| if (std.mem.eql(u8, candidate, name)) return i;
    return null;
}

test "project config parses defaults, databases, and backend overrides" {
    var arena: std.heap.ArenaAllocator = .init(std.testing.allocator);
    defer arena.deinit();
    var err: std.Io.Writer.Allocating = .init(std.testing.allocator);
    defer err.deinit();
    const config = try parse(std.testing.allocator, arena.allocator(),
        \\.{
        \\    .solver_options = .{ "time_limit=60", "mip_rel_gap=0.01" },
        \\    .external = .{ .duckdb = .{ .{ .name = "inputs", .path = "data/in.duckdb" }, .{ .name = "prices_2026", .path = "p.duckdb" } } },
        \\    .solver_files = .{ .model = .lp },
        \\}
    , &err.writer);
    const same = try config.options(arena.allocator(), .highs, &.{"time_limit=2"});
    const other = try config.options(arena.allocator(), .gurobi, &.{"TimeLimit=2"});
    try snaptest.snap(@src(),
        \\model=src/model.mica solver=highs
        \\databases=inputs:data/in.duckdb,prices_2026:p.duckdb
        \\files: model=lp solution=false
        \\same=time_limit=60,mip_rel_gap=0.01,time_limit=2
        \\other=TimeLimit=2
    ).diff_fmt("model={s} solver={s}\ndatabases={s}:{s},{s}:{s}\nfiles: model={s} solution={}\nsame={s},{s},{s}\nother={s}", .{
        config.model,                          @tagName(config.solver),
        config.external.duckdb[0].name,        config.external.duckdb[0].path,
        config.external.duckdb[1].name,        config.external.duckdb[1].path,
        @tagName(config.solver_files.model.?), config.solver_files.solution,
        same[0],                               same[1],
        same[2],                               other[0],
    });
    var generated: std.Io.Writer.Allocating = .init(arena.allocator());
    try writeTemplate(&generated.writer, "my \"plan\"");
    const parsed = try parse(std.testing.allocator, arena.allocator(), try generated.toOwnedSliceSentinel(0), &err.writer);
    try std.testing.expectEqualStrings("my \"plan\"", parsed.name.?);
    for ([_][:0]const u8{ ".{ .solver = .unknown }", ".{ .typo = 1 }", ".{ .model = \"\" }", ".{ .solver_options = .{ 60 } }", ".{ .solver_files = .{ .model = .csv } }" }) |source| {
        try std.testing.expectError(error.InvalidConfig, parse(std.testing.allocator, arena.allocator(), source, &err.writer));
    }
    err.clearRetainingCapacity();
    for ([_][:0]const u8{
        ".{ .external = .{ .duckdb = .{ .{ .name = \"in-puts\", .path = \"a\" } } } }",
        ".{ .external = .{ .duckdb = .{ .{ .name = \"1st\", .path = \"a\" } } } }",
        ".{ .external = .{ .duckdb = .{ .{ .name = \"Memory\", .path = \"a\" } } } }",
        ".{ .external = .{ .duckdb = .{ .{ .name = \"a\", .path = \"\" } } } }",
        ".{ .external = .{ .duckdb = .{ .{ .name = \"a\", .path = \"x\" }, .{ .name = \"A\", .path = \"y\" } } } }",
        ".{ .profiles = .{ .{ .name = \"p\", .external = .{ .duckdb = .{ .{ .name = \"main\", .path = \"x\" } } } } } }",
        ".{ .external = .{ .csv = .{ .{ .name = \"demand.csv\", .path = \"a\" } } } }",
        ".{ .external = .{ .csv = .{ .{ .name = \"demand\", .path = \"\" } } } }",
        ".{ .external = .{ .csv = .{ .{ .name = \"d\", .path = \"x\" }, .{ .name = \"d\", .path = \"y\" } } } }",
        ".{ .profiles = .{ .{ .name = \"p\", .external = .{ .csv = .{ .{ .name = \"\", .path = \"x\" } } } } } }",
    }) |source| {
        try std.testing.expectError(error.InvalidConfig, parse(std.testing.allocator, arena.allocator(), source, &err.writer));
    }
    try snaptest.snap(@src(),
        \\mica.zon: database name 'in-puts' must be an identifier (letters, digits, underscores).
        \\mica.zon: database name '1st' must be an identifier (letters, digits, underscores).
        \\mica.zon: database name 'Memory' is reserved by DuckDB; choose another.
        \\mica.zon: database 'a' needs a nonempty path.
        \\mica.zon: duplicate database 'A'.
        \\mica.zon: database name 'main' is reserved by DuckDB; choose another.
        \\mica.zon: CSV name 'demand.csv' must be an identifier (letters, digits, underscores).
        \\mica.zon: CSV source 'demand' needs a nonempty path.
        \\mica.zon: duplicate CSV source 'd'.
        \\mica.zon: CSV name '' must be an identifier (letters, digits, underscores).
        \\
    ).diff(err.written());
}

test "project profiles layer over base settings" {
    var arena: std.heap.ArenaAllocator = .init(std.testing.allocator);
    defer arena.deinit();
    var err: std.Io.Writer.Allocating = .init(std.testing.allocator);
    defer err.deinit();
    const config = try parse(std.testing.allocator, arena.allocator(),
        \\.{
        \\    .name = "plan",
        \\    .external = .{ .duckdb = .{ .{ .name = "inputs", .path = "dev.duckdb" } }, .csv = .{ .{ .name = "demand", .path = "demand.csv" } } },
        \\    .solver_options = .{ "time_limit=60", "threads=4" },
        \\    .profiles = .{
        \\        .{ .name = "quick", .solver_options = .{"time_limit=5"} },
        \\        .{
        \\            .name = "gurobi",
        \\            .model = "src/what_if.mica",
        \\            .solver = .gurobi,
        \\            .solver_options = .{"MIPGap=0.01"},
        \\            .solver_files = .{ .model = .mps, .solution = true },
        \\            .external = .{ .duckdb = .{ .{ .name = "inputs", .path = "prod.duckdb" }, .{ .name = "costs", .path = "costs.duckdb" } } },
        \\        },
        \\    },
        \\}
    , &err.writer);
    const quick = try config.select(arena.allocator(), "quick", &err.writer);
    const gurobi = try config.select(arena.allocator(), "gurobi", &err.writer);
    try std.testing.expectError(error.InvalidConfig, config.select(arena.allocator(), "missing", &err.writer));
    try std.testing.expectError(error.InvalidConfig, parse(std.testing.allocator, arena.allocator(), ".{ .profiles = .{ .{ .name = \"a\" }, .{ .name = \"a\" } } }", &err.writer));
    try std.testing.expectError(error.InvalidConfig, parse(std.testing.allocator, arena.allocator(), ".{ .profiles = .{ .{ .name = \"\" } } }", &err.writer));
    try snaptest.snap(@src(),
        \\quick: options=time_limit=60,threads=4,time_limit=5 database=dev.duckdb
        \\gurobi: model=src/what_if.mica solver=gurobi options=MIPGap=0.01 files=mps,true databases=prod.duckdb,costs.duckdb
        \\Unknown profile 'missing'. Available: quick gurobi
        \\mica.zon: duplicate profile 'a'.
        \\mica.zon: profile names must be nonempty.
        \\
    ).diff_fmt("quick: options={s},{s},{s} database={s}\ngurobi: model={s} solver={s} options={s} files={s},{} databases={s},{s}\n{s}", .{
        quick.solver_options[0],      quick.solver_options[1],        quick.solver_options[2],        quick.external.duckdb[0].path,
        gurobi.model,                 @tagName(gurobi.solver),        gurobi.solver_options[0],       @tagName(gurobi.solver_files.model.?),
        gurobi.solver_files.solution, gurobi.external.duckdb[0].path, gurobi.external.duckdb[1].path, err.written(),
    });
    try std.testing.expectEqual(1, gurobi.solver_options.len);
    try std.testing.expectEqualStrings("demand.csv", gurobi.external.csv[0].path);
}

test "project init preserves existing files" {
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    const io = std.testing.io;
    var out: std.Io.Writer.Allocating = .init(std.testing.allocator);
    defer out.deinit();
    try initialize(std.testing.allocator, io, tmp.dir, "shop", &out.writer);
    const created = try tmp.dir.readFileAlloc(io, filename, std.testing.allocator, .unlimited);
    defer std.testing.allocator.free(created);
    try std.testing.expect(std.mem.startsWith(u8, created, ".{\n    .name = \"shop\",\n"));
    try tmp.dir.writeFile(io, .{ .sub_path = filename, .data = ".{ .solver = .gurobi }\n" });
    try tmp.dir.writeFile(io, .{ .sub_path = "src/model.mica", .data = "// user model\n" });
    try initialize(std.testing.allocator, io, tmp.dir, "shop", &out.writer);
    const config = try tmp.dir.readFileAlloc(io, filename, std.testing.allocator, .unlimited);
    defer std.testing.allocator.free(config);
    const model = try tmp.dir.readFileAlloc(io, "src/model.mica", std.testing.allocator, .unlimited);
    defer std.testing.allocator.free(model);
    try snaptest.snap(@src(),
        \\Created src/model.mica
        \\Created mica.zon
        \\Kept existing src/model.mica
        \\Kept existing mica.zon
        \\.{ .solver = .gurobi }
        \\// user model
        \\
    ).diff_fmt("{s}{s}{s}", .{ out.written(), config, model });
}

test "the project is the nearest directory with mica.zon" {
    const io = std.testing.io;
    var arena: std.heap.ArenaAllocator = .init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDirPath(io, "project/src/data");
    try tmp.dir.writeFile(io, .{ .sub_path = "project/mica.zon", .data = ".{}\n" });
    const base = try tmp.dir.realPathFileAlloc(io, ".", a);
    const nested = try locate(a, io, try std.fs.path.join(a, &.{ base, "project/src/data" }));
    const root = try locate(a, io, try std.fs.path.join(a, &.{ base, "project" }));
    const outside = try locate(a, io, base);
    try snaptest.snap(@src(),
        \\nested: root=<base>/project subdirectory=src/data config=<base>/project/mica.zon
        \\root: subdirectory=
        \\outside: root=<base> config=null
        \\
    ).diff_fmt("nested: root=<base>{s} subdirectory={s} config=<base>{s}\nroot: subdirectory={s}\noutside: root=<base>{s} config={?s}\n", .{
        nested.root[base.len..],
        nested.subdirectory,
        nested.config.?[base.len..],
        root.subdirectory,
        outside.root[base.len..],
        outside.config,
    });
}

test "effective settings render for people" {
    const io = std.testing.io;
    var arena: std.heap.ArenaAllocator = .init(std.testing.allocator);
    defer arena.deinit();
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(io, .{ .sub_path = "inputs.duckdb", .data = "" });
    var err: std.Io.Writer.Allocating = .init(std.testing.allocator);
    defer err.deinit();
    const config = try parse(std.testing.allocator, arena.allocator(),
        \\.{
        \\    .name = "plan",
        \\    .external = .{
        \\        .duckdb = .{ .{ .name = "inputs", .path = "inputs.duckdb" }, .{ .name = "costs", .path = "costs.duckdb" } },
        \\        .csv = .{ .{ .name = "demand", .path = "demand.csv" } },
        \\    },
        \\    .solver_options = .{ "time_limit=60", "threads=4" },
        \\    .solver_files = .{ .model = .lp },
        \\    .keep_runs = 20,
        \\    .profiles = .{ .{ .name = "quick", .description = "Short limit." }, .{ .name = "production" } },
        \\}
    , &err.writer);
    var out: std.Io.Writer.Allocating = .init(std.testing.allocator);
    defer out.deinit();
    try config.render(io, tmp.dir, &out.writer);
    try (ProjectConfig{}).render(io, tmp.dir, &out.writer);
    try snaptest.snap(@src(),
        \\name            plan
        \\model           src/model.mica
        \\duckdb          inputs  inputs.duckdb
        \\                costs   costs.duckdb  (missing)
        \\csv             demand  demand.csv  (missing)
        \\objective       automatic (the only objective, or feasibility)
        \\solver          highs
        \\warm_start      on
        \\solver_options  time_limit=60
        \\                threads=4
        \\solver_files    log, model (lp)
        \\keep_runs       20
        \\max_rounds      50
        \\progress        off (runs record spans.jsonl)
        \\profiles        quick       Short limit.
        \\                production
        \\name            -
        \\model           src/model.mica
        \\duckdb          none
        \\csv             none
        \\objective       automatic (the only objective, or feasibility)
        \\solver          highs
        \\warm_start      on
        \\solver_options  defaults
        \\solver_files    log
        \\keep_runs       all
        \\max_rounds      50
        \\progress        off (runs record spans.jsonl)
        \\profiles        none
        \\
    ).diff(out.written());
}
