/**
 * Tree-sitter grammar for Mica, used for syntax highlighting (Zine, Neovim).
 *
 * It follows src/language/mica.ebnf and Parse.zig but is deliberately more
 * permissive: terms and predicates share one expression rule, and Air.zig's
 * semantic checks are not repeated here. A file that Parse.zig accepts must
 * parse here without errors.
 */

const PREC = {
  implies: 1,
  or: 2,
  and: 3,
  not: 4,
  compare: 5,
  add: 6,
  multiply: 7,
  unary: 8,
  postfix: 9,
};

const commaSep1 = (rule) => seq(rule, repeat(seq(',', rule)), optional(','));

module.exports = grammar({
  name: 'mica',

  extras: ($) => [/\s/, $.comment],

  word: ($) => $.identifier,

  // Hard keywords, never identifiers (Tokenizer.zig).
  reserved: {
    global: (_) => [
      'def', 'var', 'require', 'minimize', 'maximize', 'output', 'module', 'use',
      'and', 'or', 'not', 'exists', 'forall', 'in', 'for', 'where', 'else', 'true', 'false',
      'implies', 'entity', 'expect', 'insert', 'remove', 'update', 'key', 'as',
    ],
  },

  // `forall x where p(x) and ok { ... }` and `x > sum { ... }` agree up to
  // the `{`: both are followed, and the one that parses stays. Parse.zig
  // reads no aggregate in a quantifier's filter outside parentheses
  // (`forall x where (sum { ... }) > 0 { ... }`); looser here, the GLR
  // parser accepts both. `name(...)`, `name[key]`, `a::b { ... }` and the
  // bare `a::b` agree up to after the name, as well.
  conflicts: ($) => [
    [$._expression, $.aggregate_name],
    [$._bare_relation_name, $.aggregate_name],
    [$._literal, $._unsigned_literal],
  ],

  rules: {
    source_file: ($) => repeat($._declaration),

    _declaration: ($) =>
      choice($.module_declaration, $.use_declaration, $.definition, $.decision, $.entity),

    // `module data;` is the file data.mica.
    module_declaration: ($) =>
      choice(
        seq('module', field('name', $.module_name), '{', repeat($._declaration), '}'),
        seq('module', field('name', $.identifier), ';'),
      ),

    module_name: ($) => seq($.identifier, repeat(seq('::', $.identifier))),

    // As Rust's `use`: `use a::b;`, `use a::b as c;`,
    // `use a::{b, c::{d, e}};`.
    use_declaration: ($) => seq('use', $.use_path, ';'),

    use_path: ($) =>
      seq(
        $.identifier,
        repeat(seq('::', $.identifier)),
        optional(choice(seq('::', $.use_list), seq('as', $.identifier))),
      ),

    use_list: ($) => seq('{', commaSep1($.use_path), optional(','), '}'),

    definition: ($) =>
      seq(
        field('kind', choice('def', 'require', 'expect', 'minimize', 'maximize', 'output', 'insert', 'remove', 'update')),
        field('name', $.relation_name),
        choice(
          // `def name { (1, 2); (3, 4) }`: literal rows, no parameters.
          $.rows,
          // Not for `require` and `expect`, which have no head; looser than
          // Parse.zig.
          seq(field('parameters', $.parameters), choice($.rows, field('body', $.body))),
          // `expect name { formula }`, `require name { formula }`: a closed
          // formula, no head. `minimize name { value }` too: its body is
          // a term.
          field('body', $.body),
        ),
      ),

    // `entity Plant { key id: string, capacity: f64 }`; expectations of its rows
    // may follow the fields: `expect positive { capacity > 0.0 }`.
    entity: ($) =>
      seq('entity', field('name', $.module_name), '{', commaSep1($.parameter), repeat($.entity_expectation), '}'),

    entity_expectation: ($) => seq('expect', field('name', $.relation_name), field('body', $.body)),

    // `var late(j: string) -> (hours: real) { ... }`; without keys, no
    // parentheses: `var makespan -> (time: real) { ... }`.
    decision: ($) =>
      seq(
        'var',
        field('name', $.relation_name),
        optional(field('parameters', alias($._decision_keys, $.parameters))),
        '->',
        field('decisions', $.parameters),
        choice(';', field('body', $.body)),
      ),

    // A decision's keys: `var x() -> ...` has none, so it drops the parentheses.
    _decision_keys: ($) => seq('(', commaSep1($.parameter), ')'),

    // `rest` belongs to heads of remove and update only; looser than Parse.zig.
    parameters: ($) => seq('(', optional(commaSep1(choice($.parameter, $.rest))), ')'),

    // `key` marks a key column.
    parameter: ($) =>
      seq(
        optional(field('key', $.key)),
        field('name', $.identifier),
        optional(seq(':', field('type', $.type))),
      ),

    key: (_) => 'key',

    type: ($) => $.identifier,

    // Both a body and rows may start with literals (`{ (1, 2) as Op }`,
    // `{ (1, 2); (3, 4) }`): both are followed, and rows win where both parse.
    rows: ($) =>
      prec.dynamic(1, seq('{', $.row, repeat(seq(';', $.row)), optional(';'), '}')),

    row: ($) =>
      choice(
        seq('(', commaSep1($._literal), ')'),
        seq($._literal, optional(seq('..', $._literal))),
      ),

    body: ($) => seq('{', optional($._expression), '}'),

    relation_name: ($) => seq($.identifier, repeat(seq('::', $.identifier))),

    _expression: ($) =>
      choice(
        $.binary_expression,
        $.not_expression,
        $.negation,
        $.call,
        $.read,
        $.external,
        $.aggregate,
        $.exists,
        $.forall,
        $.membership,
        $.parenthesized_expression,
        $.field_access,
        $.field_default,
        $.cast,
        $.identifier,
        $._unsigned_literal,
      ),

    // `d.storage`: a field of the entity row with key `d`.
    field_access: ($) => prec.left(PREC.postfix, seq($._expression, '.', field('field', $.identifier))),

    // `d.storage else 0.0`, `cost[k] else 0.0`: the field or read where its
    // row exists, else the default. `min { ... } else 0.0`: an aggregate's
    // default after its braces.
    field_default: ($) =>
      prec.right(PREC.postfix, seq(field('value', choice($.field_access, $.read, $.aggregate)), 'else', field('default', $._expression))),

    // `s as Location`; `(order, 2) as Op`, a key of an entity with a
    // composite key from its key values.
    cast: ($) => prec.left(PREC.postfix, seq(choice($._expression, $.term_tuple), 'as', field('type', $.type))),

    binary_expression: ($) =>
      choice(
        // `a implies b`: loosest, and nests to the right.
        prec.right(PREC.implies, seq($._expression, field('operator', 'implies'), $._expression)),
        prec.left(PREC.or, seq($._expression, field('operator', 'or'), $._expression)),
        prec.left(PREC.and, seq($._expression, field('operator', 'and'), $._expression)),
        prec.left(
          PREC.compare,
          seq($._expression, field('operator', choice('=', '!=', '<', '<=', '>', '>=')), $._expression),
        ),
        prec.left(PREC.add, seq($._expression, field('operator', choice('+', '-')), $._expression)),
        prec.left(PREC.multiply, seq($._expression, field('operator', choice('*', '/', '%')), $._expression)),
      ),

    not_expression: ($) => prec(PREC.not, seq('not', $._expression)),

    negation: ($) => prec(PREC.unary, seq('-', $._expression)),

    parenthesized_expression: ($) => seq('(', $._expression, ')'),

    call: ($) => seq(field('name', $.relation_name), $.call_arguments),

    // `cost[w, s]`: the value of the row of `cost` with these keys, a term.
    // `std::math::sqrt[x]` applies a function the same way. A name alone
    // reads a relation without keys, as `peak[]` does: `plan::total`.
    // A plain `peak` stays an identifier.
    read: ($) =>
      choice(
        seq(field('name', $.relation_name), $.read_keys),
        field('name', alias($._bare_relation_name, $.relation_name)),
      ),

    // A relation name with `::`; the plain identifier is no read of its own.
    _bare_relation_name: ($) => seq($.identifier, repeat1(seq('::', $.identifier))),

    read_keys: ($) => seq('[', optional(commaSep1($._expression)), ']'),

    call_arguments: ($) => seq('(', optional(commaSep1(choice($._expression, $.default_argument, $.rest))), ')'),

    // `route(w, ..)`: all columns the other arguments leave over.
    rest: (_) => '..',

    // `cost(l, c else 0.0)`: the call's value, or the default without a row.
    default_argument: ($) => seq(field('value', $._expression), 'else', field('default', $._expression)),

    arguments: ($) => seq('(', optional(commaSep1(choice($._expression, $.rest))), ')'),

    // `@"duckdb://inputs.machines"(m, hours)`
    external: ($) => seq('@', field('source', $.string), $.arguments),

    // `sum { value for binder }`; a second argument as in
    // `argmin { item, cost for ... }`. Any plain or qualified name before
    // `{` names an aggregate (`std::sum { ... }`); analysis
    // resolves it.
    aggregate: ($) =>
      seq(
        field('name', $.aggregate_name),
        '{',
        optional(seq(field('value', $._expression), optional(seq(',', field('argument', $._expression))))),
        'for',
        $._binder,
        '}',
      ),

    aggregate_name: ($) => seq($.identifier, repeat(seq('::', $.identifier))),

    // What `forall`, `exists` and an aggregate's `for` share: `x, y` names
    // variables, `x in r` or `(a, b) in r` ranges them over the keys or
    // columns of `r`, and `where` filters. Looser than Parse.zig, which
    // wants a domain or a filter after `forall`.
    _binder: ($) =>
      seq(
        choice(seq(choice($.identifier, $.tuple), 'in', $._domain), commaSep1($.identifier)),
        optional(seq('where', field('condition', $._expression))),
      ),

    exists: ($) => seq('exists', $._binder, $.quantifier_body),

    // `forall j in Job { ... }`, `forall (p, m) in recipe where p != m { ... }`
    // or `forall m, h where machine(m, h) { ... }`.
    forall: ($) => seq('forall', $._binder, $.quantifier_body),

    // `(p, m)`: the variables a binder's `in` binds to a relation's keys or
    // columns; `(k)` too.
    tuple: ($) => seq('(', commaSep1($.identifier), ')'),

    // `(p, m + 1)`: the terms a membership formula tests.
    term_tuple: ($) => seq('(', $._expression, ',', commaSep1($._expression), ')'),

    quantifier_body: ($) => seq('{', $._expression, '}'),

    // `k + 1 in r`, `(a, 1) in r`: terms, as a call's arguments.
    membership: ($) => prec.left(PREC.compare, seq(choice($._expression, $.term_tuple), 'in', $._domain)),

    _domain: ($) => choice($.relation_name, $.range),

    range: ($) => seq($._literal, '..', $._literal),

    // `def p(x: i64) { 1 }` is a row, not a body (`rows`).
    _literal: ($) => choice(seq(optional('-'), choice($.integer, $.float)), $.string, $.boolean),

    _unsigned_literal: ($) => choice($.integer, $.float, $.string, $.boolean),

    boolean: (_) => choice('true', 'false'),

    integer: (_) => /\d(_?\d)*/,

    float: (_) => /\d+(\.\d+([eE][+-]?\d+)?|[eE][+-]?\d+)/,

    string: (_) =>
      token(seq('"', repeat(choice(/[^"\\\r\n]/, /\\(["\\/bfnrt]|u[0-9a-fA-F]{4})/)), '"')),

    identifier: (_) => /[A-Za-z_][A-Za-z0-9_]*/,

    comment: (_) => token(seq('//', /[^\r\n]*/)),
  },
});
