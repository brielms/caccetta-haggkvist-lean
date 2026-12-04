# Brief: generic payment law in free d (the generalist)

Set 1 Dec 2026 ~21:08 by the coordinator, at the user's request ("find a generic truth in there to prove it for all n r").

**Goal.** A law in free degree d that proves the triangle case of Caccetta–Häggkvist for every degree and order: in a triangle-free digraph with every out-degree d, some vertex has |N⁺⁺(v)| + in(v) ≥ 2d. The transport step (`LeanCH/CompromiseSurplus.lean`) is already generic in d; the only per-degree input so far is a payment law, proved for d = 7, 8, 9, 10. Find that payment law for free d and its proof mechanism, prove it on paper, formalise it in Lean generic in d.

**Known.** From d = 11 the law is not a two-layer statement (each further layer is again the frame of a rich vertex); look for a recursive or potential-function form along towers; use the tower identity. Dead ends: median orders, least-out-degree selection, arc-minimal counting, gadget reductions to Seymour, tournament completion, two-layer rule sets (memory notes `compromise-skeleton-payment-law.md`, `general-compromise-path.md`, `floor-top-size-state.md`). Test every candidate on interval circulants, C₄[C₄] and other lexicographic products, the 13-vertex planted-bad-vertex graph, and the frame models (`../compromise_generic_20261126/frame_d.py`, `frame_pool.py`) at d = 7–12 before believing it.

**Rules.** Generic statements only; standard axioms; work only in this folder; one-file compiles, never `lake build`; local runs ≤ 16 threads, ≤ 30 min; Colab sessions named `trigen-…`, stopped when done.

**Output.** Append-only `REPORT.md` here (newest first; proved in Lean / on paper / solver-supported / refuted; exact statement; file). Final: best candidate law, status, exact statement to formalise next.

Parallel agent: the climber in `../compromise_eleven_20261201/` (degree 11); read its REPORT.md, do not duplicate its degree-11 proof.
