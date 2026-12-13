import Mica.ExecSym

/-!
An exact head `choose x(k in D) -> ...` promises equality of two sets of
key tuples. The declared domain is a data relation. The actual domain is
the projection of the grounded decisions, independent of their assignment.
Checking both inclusions separately preserves the two diagnostic labels.
-/

namespace Mica.Sym

def Model.decisionKeys (m : Model) (r : Rel) : List (List Value) :=
  (m.decisions.filterMap fun d => if d.rel = r then some d.keys else none).eraseDups

theorem mem_decisionKeys {m : Model} {r : Rel} {k : List Value} :
    k ∈ m.decisionKeys r ↔ ∃ d ∈ m.decisions, d.rel = r ∧ d.keys = k := by
  simp [Model.decisionKeys, List.mem_filterMap]

def domainFailures (expected actual : List (List Value)) : List (List Value) :=
  expected.filter fun k => k ∉ actual

theorem mem_domainFailures {a b : List (List Value)} {k : List Value} :
    k ∈ domainFailures a b ↔ k ∈ a ∧ k ∉ b := by
  simp [domainFailures]

theorem exactDomain_iff (expected : List (List Value)) (m : Model) (r : Rel) :
    (domainFailures expected (m.decisionKeys r) = [] ∧
     domainFailures (m.decisionKeys r) expected = []) ↔
    ∀ k, k ∈ expected ↔ ∃ d ∈ m.decisions, d.rel = r ∧ d.keys = k := by
  simp only [← mem_decisionKeys, List.eq_nil_iff_forall_not_mem, mem_domainFailures]
  grind

end Mica.Sym
