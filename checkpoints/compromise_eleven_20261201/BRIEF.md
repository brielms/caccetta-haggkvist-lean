# Brief: triangle row, degree-11 rung (the climber)

Set 1 Dec 2026 ~21:05 by the coordinator, at the user's request ("walk up the triangle … climb it all the way up").

**Goal.** Prove in Lean (standard axioms, no `sorry`, no `native_decide`) the degree-eleven compromise: in a triangle-free digraph with every out-degree 11, under the induction hypothesis for degrees ≤ 10, some vertex has |N⁺⁺(v)| + in(v) ≥ 22. Through the existing wrapper this is `Supplier 11 22` and closes the triangle case at degree 11 (orders 32, 33 at q = 3), as `recordedTen` / `degree_ten_triangle` did for degree 10. Then continue to degree 12 and up.

**Rules.** State every lemma for free degree where the argument allows, and record which steps are degree-specific and which rules were essential (that is what generalises). Method from degree 10: quotient model, rule-by-rule ablation, split along the solver's minimisers, then paper proof, then Lean. New tool: the 4-core lemma (`checkpoints/squeeze_20261201/sq_FourCore.lean`; 11 = 3·3 + 2).

**Practicalities.** Work only in this folder; compile one file at a time with `lake env lean`, never `lake build`; local runs ≤ 16 threads, ≤ 30 min; Colab sessions named `tri11-…`, stopped when done.

**Output.** Append-only `REPORT.md` here (newest first; proved in Lean / on paper / solver-supported / refuted; exact statement; file).

Parallel agent: the generalist in `../compromise_generic_20261201/` (payment law in free d) reads this folder's REPORT.md.
