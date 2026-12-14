# Unified `CH(q = 3)` Capstone: Minimal Anatomy, `SNC` Tail, Razborov Theorem 3.1, Universal Cycle Identity, and the `Psi2Arc` / 4-State Automaton Dual Leaf

**Full `CH(3)` remains open.** [CH3Capstone](DirectCH/CH3Capstone.lean) collects a fast, self-contained `q = 3` closure hub targeting literal `CaccettaHaggkvistFixedQ 3` directly, uniting `CH3SmallR`, `MultiResidualBCCT`, Razborov's forbidden-subgraph theorem (`arXiv:1107.2247`, Theorem 3.1), the universal 3-free cycle identity, and the single-arc / 4-state automaton dual leaf.

## 1. Minimal `CH(3)` counterexample anatomy and `SNC`-deletion tail

* [`literal_CH3_of_no_least3`](DirectCH/CH3Capstone.lean) reduces full literal `CaccettaHaggkvistFixedQ 3` to refuting `LeastLiteralCHCounterexample 3 r n` with $r \ge 9$ and $n \ge 25$.
* [`literal_CH3_of_fourFree`](DirectCH/CH3Capstone.lean) and [`exists_fourCycle_of_least3`](DirectCH/CH3Capstone.lean) close every 4-free digraph directly from `MultiResidualBCCT` ($k = 3$), forcing a directed 4-cycle in every minimal `CH(3)` counterexample.
* [`snc_deletion_tail_bound`](DirectCH/CH3Capstone.lean) proves weighted `SNC`-deletion stochastic dominance: in every 3-free digraph $(D, w)$ ($w > 0$) with $w(O_v) \ge d W$ for all $v$, the low-indegree set
  $$S_t := \{v : w(I_v) \le (1 - 2d) W + t\}$$
  satisfies $w(S_t) > t$ whenever $S_t \neq V$. Specialized to a minimal counterexample, [`low_indegree_tail_card`](DirectCH/CH3Capstone.lean) yields $|S_k| \ge k + 1$ for every $k$ with $S_k \neq V$, and [`exists_inDeg_lt_r_of_least3`](DirectCH/CH3Capstone.lean) forces a vertex with $|I_v| < r \le |O_v|$.

## 2. Exact universal 2-path and cycle `CH(3)` identity

For every arc $u \to v$, define the single-arc functional
$$\psi_2(u, v) := 2\, w(O_u \cap O_v) - w\bigl(I_v \setminus (O_u \cup \{u\})\bigr).$$
With zero forbidden subgraphs, [`universal_twoPath_ch3_identity`](DirectCH/CH3Capstone.lean) proves the exact pointwise identity on every 2-path $u \to v \to z$ of a 3-free digraph:
$$\bigl(w(O_u) + w(O_v) + w(O_z) - W\bigr) + \bigl(w(O_u \cap O_v) - w(O_v \cap O_z)\bigr) = \psi_2(u, v) - w_u + w(O_u \cap Z_v \cap O_z) - w\bigl(Z_v \setminus (O_u \cup O_z)\bigr).$$
Summing around any directed cycle $c : \mathrm{Fin}\, l \to V$ ($l \ge 1$) cancels the telescoping term identically ([`universal_cycle_ch3_identity`](DirectCH/CH3Capstone.lean)).

## 3. Unconditional Razborov Theorem 3.1 inside `CH(q = 3)`

Let `HasRazborovForbidden D` denote the presence of at least one of Razborov's three 4-vertex induced subgraphs (`Twisted Circle`, `In-Pendant`, `Out-Pendant`, `arXiv:1107.2247`, Fig. 1). Using critical arcs $u \to v$ minimizing $|O_u \cap O_v|$ and an exact integer indicator sum over all $x \in \mathrm{Fin}\, n$ (zero density rescaling; $L(u) + L(v) + L(w) = 0 + 2 + 1 = 3$ and $L(x) \le 1$ outside $\{u, v, w\}$):

* [`exists_razborov_forbidden_of_least3`](DirectCH/CH3Capstone.lean): every `LeastLiteralCHCounterexample 3 r n` must contain an induced `Twisted Circle`, `In-Pendant`, or `Out-Pendant`.
* [`ch3_of_not_hasRazborovForbidden`](DirectCH/CH3Capstone.lean) and [`literal_CH3_of_razborov_forbidden_free`](DirectCH/CH3Capstone.lean): full literal `CH(3)` holds for every 3-free digraph avoiding all three induced subgraphs.
* **Collapse of Razborov's 3-subgraph barrier on maximal 3-free digraphs (7-vertex elementary proof):**
  [`not_inPendant_of_shortReturnComplete_not_tc_outPendant`](DirectCH/CH3Capstone.lean) proves that in every maximal 3-free digraph (`ShortReturnComplete D 3`), avoiding just **`{Twisted Circle, Out-Pendant}`** automatically forbids `In-Pendant` (and by exact arc-reversal duality [`not_outPendant_of_shortReturnComplete_not_tc_inPendant`](DirectCH/CH3Capstone.lean), avoiding **`{Twisted Circle, In-Pendant}`** automatically forbids `Out-Pendant`).
* [`ch3_of_shortReturnComplete_not_tc_outPendant`](DirectCH/CH3Capstone.lean), [`ch3_of_shortReturnComplete_not_tc_inPendant`](DirectCH/CH3Capstone.lean), [`literal_CH3_of_shortReturnComplete_not_tc_outPendant`](DirectCH/CH3Capstone.lean), and [`literal_CH3_of_shortReturnComplete_not_tc_inPendant`](DirectCH/CH3Capstone.lean): full literal `CH(3)` holds unconditionally for maximal 3-free digraphs avoiding just two forbidden subgraphs (`{TC, OutPend}` or `{TC, InPend}`).
* [`exists_tc_or_both_pendants_of_least3`](DirectCH/CH3Capstone.lean): upgrades the minimal counterexample anatomy to a strict dichotomy — every `LeastLiteralCHCounterexample 3 r n` must contain **either an induced `Twisted Circle`, or BOTH an induced `In-Pendant` and an induced `Out-Pendant`**.

## 4. Single-leaf `CH(q = 3)` closure: `Psi2Arc` and the 4-state automaton dual

* [`literal_CH3_of_psi2Arc_unweighted`](DirectCH/CH3Capstone.lean): via the lexicographic blowup $C_4[H]$ on $\mathrm{Fin}\, 4 \times \mathrm{Fin}\, n$, full literal `CaccettaHaggkvistFixedQ 3` reduces to the single unweighted arc statement `Psi2ArcUnweighted`:
  $$\exists (u \to v) \in A(D),\qquad 2\,|O_u \cap O_v| \;\le\; |I_v \setminus (O_u \cup \{u\})|.$$
* [`psi2Arc_of_automatonDual`](DirectCH/CH3Capstone.lean) and [`literal_CH3_of_automatonDual`](DirectCH/CH3Capstone.lean): full literal `CaccettaHaggkvistFixedQ 3` reduces directly to the 3-free 4-state automaton dual `Psi2AutomatonDual`: there exists a nonzero nonnegative arc measure $\mu$ on $A(D)$ such that for every vertex $x$,
  $$2\,\mu(I_x \to I_x) \;\le\; \mu(O_x \to O_x) + \mu(Z_x \to O_x).$$
* **Proved frontier of the leaf:** [`psi2Arc_of_eulerian`](DirectCH/CH3Capstone.lean) closes every weighted-Eulerian 3-free digraph (`argmin (w(O_u) + w u)` + weighted `SNC` in $D[O_u]$), [`psi2Arc_of_sink_in_outN`](DirectCH/CH3Capstone.lean) closes every digraph with a sink in some $O_u$, and [`psi1Arc_unconditional`](DirectCH/CH3Capstone.lean) proves the exact factor-1 bound $w(O_u \cap O_v) \le w(I_v \setminus (O_u \cup \{u\}))$ unconditionally for every oriented graph via $\sum_{u \to v} w_u w_v \psi_1 = -\vec{K}_{2,1,w} \le 0$.

## 5. General 2-free `Forward-Sullivan` closure target

* [`ch3_of_forwardSullivan_threeFree`](DirectCH/CH3Capstone.lean) and [`literal_CH3_of_forwardSullivan`](DirectCH/CH3Capstone.lean): full literal `CaccettaHaggkvistFixedQ 3` reduces in one line to `ForwardSullivanUnweighted` on general 2-free oriented digraphs (allowing 3-cycles):
  $$\exists v \in V,\qquad 2\,|O_v| \;\le\; |I_v| + |N^{++}_v|,$$
  since `{v}`, `O_v`, `I_v`, and `N^{++}_v` are pairwise disjoint in every 3-free digraph. On maximal 3-free digraphs, [`secondOutN_eq_nonN_of_shortReturnComplete`](DirectCH/CH3Capstone.lean) proves `secondOutN D v = nonN D v` identically.

## 6. Zero-forbidden-subgraph Razborov 2-path bound, `¬TC` relay closure, sink-in-`O_u` `CH(3)`, and `√d`-Sullivan-2 triangle-free `CH(3)`

* [`exact_razborov_twoPath_bound`](DirectCH/CH3Capstone.lean): removes all forbidden-subgraph assumptions from Razborov Claim 5.6, proving the zero-slack exact 2-path inequality exposing the sole excess set `O_u ∩ Z_v ∩ O_w` and all six integer savings sets.
* [`relay_mem_outN_of_not_tc`](DirectCH/CH3Capstone.lean) and [`relay_mem_inN_of_not_tc`](DirectCH/CH3Capstone.lean): in every 3-free `¬TC` digraph, every 2-step relay between non-adjacent pairs of `O_v` (or `I_v`) stays inside `O_v` (resp. `I_v`); on maximal 3-free `¬TC` digraphs, every `O_v` and `I_v` is itself `ShortReturnComplete`.
* [`ch3_of_not_tc_sink_in_outN`](DirectCH/CH3Capstone.lean), [`literal_CH3_of_not_tc_sink_in_outN`](DirectCH/CH3Capstone.lean), and [`exists_tc_or_sinkless_outN_of_least3`](DirectCH/CH3Capstone.lean): full literal `CH(3)` holds unconditionally for every 3-free `¬TC` digraph where every `O_u` has a sink (including every locally acyclic 3-free `¬TC` digraph — with zero `¬InPend`, zero `¬OutPend`, and zero maximality hypotheses). Every `LeastLiteralCHCounterexample 3 r n` must contain either a `Twisted Circle` or a vertex `u` with sinkless `O_u`.
* [`sqrt_sullivan2_exact_identity`](DirectCH/CH3Capstone.lean), [`ch3_of_no_transitiveTriangle`](DirectCH/CH3Capstone.lean), and [`literal_CH3_of_no_transitiveTriangle`](DirectCH/CH3Capstone.lean): exact `√|I_x|`-weighted Sullivan-2 identity and full literal `CH(3)` for every 3-free digraph without transitive triangles (allowing arbitrary `Twisted Circle`s).
* [`outN_inter_nonN_mono_of_not_outPendant`](DirectCH/CH3Capstone.lean): exact monotonicity `O_v ∩ Z_w ⊆ O_x ∩ Z_w` along every arc `x → v` inside `I_w` under `¬OutPend` alone.

## 7. Reduction of the 1-subgraph Razborov collapse (`Maximal 3-free ∧ ¬TC ⟹ CH(3)`) to `HasPiece4`

* [`common_witness_in_outN`](DirectCH/CH3Capstone.lean) and [`exists_inSplit_of_outPendant`](DirectCH/CH3Capstone.lean): in any maximal 3-free `¬TC` digraph with locally pendant-free out-neighborhoods (`LocalOutPendantFree D`), every `Out-Pendant` produces a `2-vertex` or `1-vertex in-split` on an induced 4-cycle inside `O_h`.
* [`no_twoVertex_inSplit_of_local_free`](DirectCH/CH3Capstone.lean), [`oneVertex_inSplit_of_hit_and_miss`](DirectCH/CH3Capstone.lean), and [`oneVertex_outSplit_of_hit_and_miss`](DirectCH/CH3Capstone.lean): rules out all `2-vertex in-splits` unconditionally, proving `|O_s ∩ C| ∈ {0, 1, 4}` for every `s → h` and induced 4-cycle `C ⊆ O_h` (and the exact transpose `|I_t ∩ C| ∈ {0, 1, 4}` inside `I_h`).
* [`hasPiece4_of_oneVertex_inSplit`](DirectCH/CH3Capstone.lean), [`piece4_spawns_two_inSplits`](DirectCH/CH3Capstone.lean), [`not_pendants_of_shortReturnComplete_not_tc_of_no_piece4`](DirectCH/CH3Capstone.lean), and [`ch3_of_shortReturnComplete_not_tc_of_no_piece4`](DirectCH/CH3Capstone.lean): reduces every `1-vertex in-split` to `HasPiece4 D` (spawning two fresh `1-vertex in-splits` inside `O_1`), reducing the 1-subgraph Razborov collapse to refuting `HasPiece4 D`.
* **Unconditional Single-Forbidden-Subgraph Razborov Theorem (`¬TC` alone closes `CH(3)`):** [`common_witness_in_inN`](DirectCH/CH3Capstone.lean), [`dominates_cycle_of_two_hits_adj`](DirectCH/CH3Capstone.lean), [`dominated_by_cycle_of_two_hits_adj`](DirectCH/CH3Capstone.lean), [`exists_z_of_oneVertex_inSplit`](DirectCH/CH3Capstone.lean), [`no_piece4_of_local_free`](DirectCH/CH3Capstone.lean), [`not_pendants_of_shortReturnComplete_not_tc`](DirectCH/CH3Capstone.lean), [`ch3_of_shortReturnComplete_not_tc`](DirectCH/CH3Capstone.lean), [`literal_CH3_of_shortReturnComplete_not_tc`](DirectCH/CH3Capstone.lean), and [`exists_tc_of_least3`](DirectCH/CH3Capstone.lean) refute `HasPiece4 D` unconditionally for all finite `n`, proving that every finite maximal 3-free `¬TC` digraph avoids BOTH `Out-Pendant` and `In-Pendant` and satisfies full literal `CH(3)`, and forcing every `LeastLiteralCHCounterexample 3 r n` to contain an induced `Twisted Circle`.
