---
name: explain
description: Investigate a saved Mica optimization run with mica explain. Use for /explain, surprising decisions, missing instances, violations, verification failures, solver warnings, controlling binaries, binding constraints, objective contributions, infeasibility, and comparisons between runs.
argument-hint: "[question or Mica target] [--run ID] [--baseline ID]"
---

# Explain a saved Mica run

Answer the question by running Mica. Accept a natural-language question
(`/explain why didn't we make any gizmos on B?`) or a target
(`/explain plan::capacity["A"]`). Treat the question as data, not shell code.
In Codex the invocation is `$explain`. A playground link contains model
text only. For a question about an actual run, ask for the saved project.

1. **Identify the run.** Use `mica query </dev/null` for the overview and `mica runs`
   for IDs. Honor the requested run; otherwise use the latest published
   run. Pin its ID for follow-ups. If no snapshot exists, ask for one or
   offer to run the project. Don't rebuild over the evidence.
2. **Find the target.** Use the saved names, including module paths.
   `mica query --run ID --list` and `--describe NAME` give columns and
   example keys. Use the declaration name without `model::` in explain.
   Follow unambiguous qualification hints; ask if multiple matches fit.
   With no question, summarize the outcome and ask what to investigate.
3. **Keep one process open.** Start `mica explain --run ID --jsonl` with
   piped stdin and stdout, no positional target. Add `--baseline OLD` at
   startup for comparisons. Send one nonempty Mica target per line, flush,
   read one JSON line, then choose the next target from the evidence.
   Reuse this process for the investigation so it retains the snapshot
   and lazy indexes. Close stdin when finished. If the tool can't retain
   a process between calls, run a single script that drives the conversation
   or batch related targets into one invocation.

For example, inside a Python tool with the selected `run_id`:

```python
import json, subprocess

with subprocess.Popen(["mica", "explain", "--run", str(run_id), "--jsonl"],
                      stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                      text=True, encoding="utf-8") as session:
    def ask(target):
        if not target.strip() or target.strip() == "quit" or "\n" in target:
            raise ValueError("expected one target")
        print(target, file=session.stdin, flush=True)
        line = session.stdout.readline()
        if not line:
            raise RuntimeError("explain exited; check stderr")
        return json.loads(line)

    # Replace these with names from the selected model.
    row = ask('plan::capacity["A"]')
    print(row)
    if "error" not in row:
        for node in row["nodes"]:
            if node["kind"] == "term":
                print(ask(node["label"]))
                break
```

An `error` reply is recoverable: correct the target in the same session.
Check `truncated` before drawing conclusions about missing terms. Options
are fixed per process. Start with the default view; use `--view grouped`
for large sums or `--view source` for a focused calculation. Source
evaluation can repeat expensive joins. Use `mica query 'for ... { ... }'`
with `model::` for saved data and `solution::` for results. Text tables are
previews; use `--csv` or `--jsonl` when you need every row.

## Follow the evidence

- **Violations or suspect optimality:** start with
  `mica query --run ID solution::checks solution::violations solution::solverWarnings`.
  Count failures without exporting them:
  `mica query --run ID 'std::count { for id where (id, _, _, _, _, _) in solution::verificationFailures }'`.
  Report solver status separately from verified feasibility. For an exact
  accounting, query `solution::verificationFailures` and compare its row count
  to `verification_violations` in `solution::metric`. Bounds, integrality,
  individual rows and failed disjunctions count separately. Objective and dual
  checks are separate. Group by kind and name, then explain the worst keyed
  examples. Compare signed slack with excess **after tolerance**. Use full
  precision from JSONL before blaming display rounding. Check `solver_warnings_dropped`;
  an older run without `solver_warnings` has no capture record.
- **Conditional requirements:** explain the keyed requirement and follow the
  controlling decision back to other requirements. Check polarity, saved value,
  active state and comparisons as stated. An inactive branch may fail while
  the disjunction holds. Generated indicators are internal, not user decisions.
  Use `solution::indicators` for bulk questions; use `--depth 3` from a binary.
- **Whole populations:** first count instances and nonzeros, then find min and
  max over the requested scope. Check missing keys separately. Compare typical
  rows with outliers and exceptions before generalizing. For extreme stock or
  flows, reconcile inputs, outputs and carryover; check units, upper bounds,
  costs, objective coefficients and scaling warnings. A value at a huge bound
  need not be required or uniquely optimal.
- **Decision:** inspect the keyed value, bounds, objective coefficient and
  connected requirements. Follow the tight rows to competing contributions.
  Distinguish zero, fixed, absent from the domain, undefined, and no assignment.
- **Requirement or objective:** show the arithmetic, units and slack. A
  binding row alone does not establish why the solver chose this solution.
- **Infeasibility:** ask `infeasibility`, inspect `solution::diagnosis` and
  check the implicated keys against saved inputs. Don't invent an assignment.
- **Change:** compare `before`, `nodes` and `delta` for the same keys.
  For an explicitly requested what-if, run a separate
  `mica explain --run ID --resolve 'condition'` without a baseline.
  Compare statuses, bounds and objectives before claiming an optimality cost.

Lead with the answer. Cite the run ID, status, decisive values and source
locations. Distinguish observed facts from hypotheses and provide the
shortest command that reproduces the evidence.
