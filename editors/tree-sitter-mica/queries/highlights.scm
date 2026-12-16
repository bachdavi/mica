; Each token gets one capture: Zine turns every capture into a CSS class.

(comment) @comment

(string) @string

[
  (integer)
  (float)
] @number

(boolean) @constant

[
  "define"
  "function"
  "choose"
  "require"
  "expect"
  "minimize"
  "maximize"
  "output"
  "insert"
  "remove"
  "update"
  "entity"
  "as"
  "module"
  "use"
  "exists"
  "forall"
  "in"
  "for"
  "where"
  "let"
  "if"
  "else"
  "orelse"
  "and"
  "or"
  "implies"
  "not"
] @keyword

(local (tuple (identifier) @variable.parameter))

(projected_field name: (identifier) @property ":")

(type
  (identifier) @type)

(module_name
  (identifier) @type)

; The relation's own name: the last identifier of the path.
(definition
  name: (relation_name
    (identifier) @function .))

(output
  name: (relation_name
    (identifier) @function .))

(decision
  name: (relation_name
    (identifier) @function .))

; `entity E { ..., expect positive { ... } }`: an expectation of its rows.
(entity_expectation
  name: (relation_name
    (identifier) @function .))


(call
  name: (relation_name
    (identifier) @function.call .))


; Highlight the same relation in `cost[w, s]`, `(w, s, v) in cost`
; and `for (w, s) in cost`. Only parentheses apply a function.
(read
  name: (relation_name
    (identifier) @variable .))

(membership "in" (relation_name (identifier) @variable .))
(domain_binding "in" (relation_name (identifier) @variable .))


; `sum { ... }`, `std::sum { ... }`: the aggregate's own name,
; the last identifier before `{`. No name is special; any imported one works.
(aggregate
  name: (aggregate_name
    (identifier) @function.builtin .))

(external
  "@" @function)

(parameter
  name: (identifier) @variable.parameter)

[
  "="
  "!="
  "<"
  "<="
  ">"
  ">="
  "+"
  "-"
  "*"
  "/"
  "%"
  "->"
  ".."
  "."
] @operator

[
  "("
  ")"
  "{"
  "}"
  "["
  "]"
] @punctuation.bracket

[
  ","
  ";"
  ":"
  "::"
] @punctuation.delimiter

; `d.storage`: the field name.
(field_access field: (identifier) @property)
