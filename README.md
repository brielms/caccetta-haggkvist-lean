# Caccetta–Häggkvist in Lean

**Conjecture (open):** every loopless digraph on $n \ge 1$ vertices with minimum outdegree $r \ge 1$ has a directed cycle of length at most $q = \lceil n/r \rceil$.

All verified theorems below compile in Lean 4 with **zero `sorry`**, **zero `native_decide`**, and standard axioms strictly within `[propext, Classical.choice, Quot.sound]`, pinned by `#guard_msgs`.

---

## Headline results

> ### 1. 100% of Caccetta–Häggkvist on and above the diagonal ($q = \lceil n/r \rceil \ge r$, zero open cells)
> - **Proved unconditionally for every degree $r \ge 1$ and every order $n \ge r^2 - r + 1$** ($r \le \lceil n / r \rceil$, closing all 37 previously open cells on $q = r$ and $q = r + 1$; [`ch_above_diagonal`](checkpoints/above_diagonal/AboveDiagonalAll.lean), [`ch_of_deg_le_ceilDiv`](checkpoints/above_diagonal/AboveDiagonalAll.lean), [`above_diagonal_all`](checkpoints/above_diagonal/AboveDiagonalAll.lean)).
> - **Clean 6-module stack ([`checkpoints/above_diagonal/`](checkpoints/above_diagonal/AboveDiagonalAll.lean)):** `Core` → `DPFloor` → `RelV` (monotone depth-$b$ reachability potential) → `WideTopExcursion` → `AnalyticTail` ($r \ge 90 \lor q \ge r + 13 \lor q^3 > 89\,r^2$) → `FiniteCerts` (722 zero-import verified cells) → `AboveDiagonalAll`.

> ### 2. Exact finite-$n$ $q = 4$ ($C_4$-free) bound: $21n \le 80r$ ($\alpha = 0.26250$, $n/r \le 80/21$)
> - **Proved unconditionally for every finite loopless digraph** on $n \ge 1$ vertices with minimum outdegree $r$ satisfying $21n \le 80r$ — zero blowup, zero $o(1)$ error, pure-kernel verified ([`LeanCH.Results.ch_q4_21_80`](checkpoints/dist_flag_n4_20261203/PublicDistFlagN4.lean)).
> - Improves the published Liang–Xu (2012) asymptotic bound ($\approx 0.28724$) by **$0.02474$** (closing $66.4\%$ of the gap from Liang–Xu to $1/4 = 0.25000$) and immediately closes the finite $q = 4$ cases $(r = 4, n = 15)$ and $(r = 5, n = 19)$.
> - **Zero-blowup $N = 4$ layered-ball + co-in-ball distance flag-algebra stack ([`checkpoints/dist_flag_n4_20261203/`](checkpoints/dist_flag_n4_20261203/PublicDistFlagN4.lean)):** 3 PSD blocks (`t1`, `t2_(1,4)`, `t2_(2,3)`), 44 pair cuts ($B_k^+$ out-balls & $C_k^-$ co-in-balls), and 706 triple cuts checked across all 29,130 zero-blowup $N = 4$ distance configurations (`475` diagonal repeats included) via `S₄`-collapsed `BinTree` kernel evaluation.

### Additional unconditional results
- **All orders $n$ for degrees $1 \le r \le 9$** ([`degree_one_to_nine`](checkpoints/shen_extension/PublicResults.lean)).
- A loopless digraph on $n\ge 1$ vertices with minimum outdegree at least $r\ge 1$ has a directed cycle of length at most three whenever $17(n-1)\le 50r$. This covers the entire triangle row $2r<n\le 3r$ through degree 17, and all positive orders through 53 at degree 18. The proof combines a strict six-vertex flag certificate with lexicographic products. [Triangle theorems](checkpoints/flag_sos_20261202/PublicFlagSOS.lean) · [Finite-order transfer](checkpoints/flag_sos_20261202/TriangleAmplification.lean)
- For cutoffs $q=5,6,7,8$, respectively, a directed cycle of length at most $q$ exists when $217n\le1000r$, $23n\le125r$, $161n\le1000r$, or $29n\le200r$. [Distance flag theorems](checkpoints/flag_sos_20261202/PublicDistFlagN3.lean)
- For every positive order $n\le3r$, the triangle conclusion holds if the undirected graph of nonadjacent vertex pairs contains no $K_{3,3}$. [Neutral rectangle theorem](checkpoints/triangle_arbitrary_20261202/NeutralRectangle.lean)
- At $r=q+1$, a ring of $q+1$ nonempty blocks with all arcs to the next block forces the CH bound if the ring spans all vertices, or if $q\ge3$ and it misses exactly one vertex. At degree 12 and orders 111 and 112, a directed cycle of length at most ten exists without a block hypothesis. [Spanning rings](checkpoints/subdiagonal/FanRing.lean) · [One exterior vertex](checkpoints/subdiagonal/FanRingOne.lean) · [Degree 12](checkpoints/subdiagonal/TightTen.lean)
- **Subdiagonal sparse-deletion packing ($2 \le q \le r$):** CH holds through $n \le q^2 + (a + 1)(r - q)$ whenever $a(h + 1) \le q$ and $n < a + 2^h$ (e.g. $q = 100, r = 101 \Rightarrow n \le 10{,}007$; [Order.lean](checkpoints/subdiagonal/Order.lean)). The `RelV` layer sum also accepts auxiliary degrees below $q$ for $r > q$, subject to all-root prefix floors ([RelV.lean](checkpoints/above_diagonal/RelV.lean) · [collar_control.py](checkpoints/subdiagonal/collar_control.py)).
- **Unified `S¹(1/3) ∪ Rec(C_{q+1})` all-`(q, r)` closure:** CH and `SmallRow` hold for every $(q, r)$ on all digraphs with modular terminal cyclic clusters and twin-closed walk-sink out-forks, subsuming both classic CH extremal families ([`minOutDeg_lt_of_modular_clusters_and_twin_sinks`](checkpoints/graph_classes_20261130/ClusterNonModularity.lean)).
- **Full conjecture status:** the [capstone](checkpoints/shen_extension/Capstone.lean) replay leaves [16 open Lean contexts](evidence/README.md).

---

## Exact finite-$n$ bound for $q = 4$ ($C_4$-free digraphs)

| Source | Threshold $\alpha = r/n$ | Ratio $n/r$ | Finite-$n$ / zero $o(1)$ | Lean theorem |
|---|---|---|---|---|
| **This repo ($N = 4$ distance flags + $C_k^-$)** | **$21/80 = 0.26250$** | **$3.8095$** | **Yes (exact for all $n \ge 1$)** | [`ch_q4_21_80`](checkpoints/dist_flag_n4_20261203/PublicDistFlagN4.lean) |
| Liang–Xu (2012) | $0.28724$ | $3.4814$ | Asymptotic ($+o(1)$) | — |
| Caccetta–Häggkvist conjecture | $1/4 = 0.25000$ | $4.0000$ | Open | — |

---

## Extending Shen (2000) above the diagonal ($q = \lceil n/r \rceil \ge r$) — 100% closed

![Above-the-diagonal (q ≥ r) coverage map: 100% proved unconditionally (0 open cells)](docs/above-diagonal-q-r.svg)

| Source | Degrees | CH holds for | Lean theorem |
|---|---|---|---|
| **This repo (`RelV` + `WideTopExcursion`)** | **every $r \ge 1$** | **$n \ge r^2 - r + 1$ ($q \ge r$, 100% closed, 0 open)** | [`ch_above_diagonal`](checkpoints/above_diagonal/AboveDiagonalAll.lean) |
| PairBoost v2 (DP + variable $b$ + drop) | $r \ge 43$ / every $r$ | $n \ge r^2 - r + 1$ / $n \ge r^2 + r + 1$ / $43\,r^2 < q^3$ | [`from_degree_43`](checkpoints/kernel_20261201/PublicPairBoost.lean) |
| PairBoost v1 | $r \ge 80$ / every $r$ | $n \ge r^2 - r + 1$ / $n \ge r^2 + 9r + 1$ / $80\,r^2 < q^3$ | [`PublicPairBoost.lean`](checkpoints/kernel_20261201/PublicPairBoost.lean) |
| Base pair count | $r \ge 232$ / every $r$ | $n \ge r^2 - r + 1$ / $n \ge r^2 + 31r + 1$ | [`PublicPairCount.lean`](checkpoints/pair_count_20261130/PublicPairCount.lean) |
| Strip extensions | every $r$ / $r \ge 13$ / $r \ge 6276$ / $r \ge 424\,G^2$ | $n \ge 2r^2 - \{7,8,9,G\}r + 1$ | [`beyond_shen`](checkpoints/shen_extension/PublicResults.lean) |
| [Shen (2000)](https://www.sciencedirect.com/science/article/pii/S0012365X99003234) | every $r$ | $n \ge 2r^2 - 3r + 1$ | — |

---

## Coverage map (small degrees)

![Who closes each order n, by cutoff q = ⌈n/r⌉ and degree r](docs/coverage-q-r.svg)

Each order is credited to the first matching source among [Caccetta–Häggkvist](https://www.sciencedirect.com/science/article/pii/0095895687900098), Hamidoune, [Hoàng–Reed](https://www.sciencedirect.com/science/article/pii/0012365X87901221), [Shen](https://www.sciencedirect.com/science/article/pii/S0012365X99003234), [Hladký–Král’–Norin](https://arxiv.org/abs/0908.2791), [Josh P. (unpublished)](https://github.com/joshp123/solve-a-maths-problem-dont-care-which-make-no-mistakes/blob/main/paper/manuscript.md), and this repo (`of_covered_cell`, certified by [CoverageMap.lean](docs/CoverageMap.lean); [Interactive map](docs/coverage.html)).

---

## Digraph classes & structural theorems

Let $D$ be a nonempty digraph with minimum outdegree $r$ and no directed cycle of length at most $q$.

- **Special digraph classes & cluster-tower obstructions:**
  - *Out-fork-free ($q \ge 3$):* if every two distinct out-neighbours of a vertex are joined by an arc, then $|V(D)| > qr$ (with a small weighted row for every nonnegative rational weighting; [NoOutFork.lean](checkpoints/graph_classes_20261130/NoOutFork.lean)).
  - *Modular clusters & twin sinks (all $q, r$, unifying `S¹(1/3) ∪ Rec(C_{q+1})`)* ([ClusterNonModularity.lean](checkpoints/graph_classes_20261130/ClusterNonModularity.lean), [OutForkDefect.lean](checkpoints/graph_classes_20261130/OutForkDefect.lean), [TerminalClusterDefect.lean](checkpoints/graph_classes_20261130/TerminalClusterDefect.lean), [RecursiveClusterTower.lean](checkpoints/graph_classes_20261130/RecursiveClusterTower.lean)): every non-trivial minimal counterexample exhibits either a non-twin walk-sink out-fork or an exterior-non-modular cyclic terminal cluster at every level of its `TerminalTower`, with explicit quadratic `N⁺(u)` and 2-parent reverse symmetric-difference floors.
  - *Capstone Factor 2 (`hRawFrontier`) defect transfer & slack-branch bounds* ([FlatDefectCollapse.lean](checkpoints/graph_classes_20261130/FlatDefectCollapse.lean), [EntryAndSlackDefect.lean](checkpoints/graph_classes_20261130/EntryAndSlackDefect.lean)): eliminates `m = 1` dropped-arc defects (`(gone a).card ≥ 2` unconditionally for all $2 \le m \le q$), proves flat/slack non-isomorphism, and establishes quantitative heavy-row and strict transfer-bill floors on the 8 `RawRepairAlternative` leaves.
  - *Binary voltage covers ($q \ge r - 2$):* $|V(D)| > qr$ whenever arcs carry $\mathbb{F}_2$-labels summing to $1$ on every cycle of length $\le 2q$ ([GraphCover.lean](checkpoints/graph_classes_20261130/GraphCover.lean)).
  - *Cyclic compositions:* cyclic compositions inherit the compromise inequality from their layers for arbitrary layer sizes and internal degrees ([cg_CyclicPotential.lean](checkpoints/compromise_generic_20261201/cg_CyclicPotential.lean)).
- **Graded ball laws, ABCZ harmonic potential & blow-up transfer** ([PublicGradedKernel.lean](checkpoints/kernel_20261201/PublicGradedKernel.lean), 30 public theorems):
  - *ABCZ harmonic potential (`abcz_harmonic_bound`):* $\frac{q+1}{2} \le \sum_{x \in W} \frac{1}{d^+_W(x) + 1}$ for every nonempty sinkless $q$-free digraph $W$.
  - *Graded ball growth:* exact linear and 1-Lipschitz ball growth through radius $q/2 - O(\sqrt{q})$ (`graded_linear_of_T_le_half_q_sub_sqrt`, `graded_lipschitz_of_T_le_half_q_sub_sqrt`), full-radius linear bound $\frac{65}{144} q^2$ (`graded_linear_full_ge_65_144`), open constant-degree ball bound $\frac{19}{24} q r$ (`graded_const_full_ge_19_24`), and exact non-increasing laws at $T \le 2, 3$.
  - *Pivot contraction & blow-up transfer:* depth-$k$ pivot contraction giving $(1 - o(1)) q r$ unconditionally (`ch_pivot_contraction_bound`), plus vertex/power-graph blow-up transferring CH to strict weighted domination (`blowup_ch_implies_weighted_dom_gt`, `power_blowup_ch_implies_weighted_dom_gt`) and graded boundary-bleed (`graded_boundary_bleed_bound`).
- **Minimum-order counterexample bounds ($r \ge 8$, present in all 16 open capstone contexts):**
  - Every vertex of a minimum-order $r$-outregular source satisfies $|B_4(u)| \ge 4r + 1$ for $q \ge r$ ([LayerFourthFloor.lean](checkpoints/shen_extension/LayerFourthFloor.lean)) and $|B_5(u)| \ge 5r + 1$ for $q \ge r + 2$ ([LayerFifthFloor.lean](checkpoints/shen_extension/LayerFifthFloor.lean), [R10FifthPatterns.lean](checkpoints/shen_extension/R10FifthPatterns.lean)), with dual witnesses $|B_{q-i}(v)| \le (q-i)r$ ([Replay evidence](evidence/README.md)).

---

## Detailed theorem index

<details>
<summary><strong>Sub-Shen strips, near-diagonal rows, and degree 9 / 11 laws</strong></summary>

Every theorem in the first two tables is in [PublicResults.lean](checkpoints/shen_extension/PublicResults.lean) (for a loopless digraph $D$ on $n \ge 1$ vertices with minimum outdegree $r$ and $q = \lceil n/r \rceil$).

**Strips below the Shen range ($q = 2r - g$):**

| Theorem | Gaps $g$ | Largest $n$ (rounded down) |
|---|---|---|
| `strip_window` | $1 \le g$, $3g \le 2r$ | $qr - (g - 1)^2 / 2$ |
| `strip_window_eighth` | $2g + 2 \le r$, $g^2 \le 8r$ | $qr - ((g + 2)^2 + 1) / 8$ |
| `strip_window_tight` | $1 \le g$, $3g \le 2r$ | $qr$ ($g \le 3$); $qr - g(g - 3)/2$ ($g \ge 4$); for even $g \ge 4$ also $qr + 1 - (g - 2)^2 / 2$ |
| `strip_window_eighth_tight` | $2g + 2 \le r$, $g^2 \le 8r$ | $qr - (g(g + 4) - 7) / 8$ |

**Computable rows near $r = q$:**

| Theorem | Degree | Largest $n$ |
|---|---|---|
| `flat_row` | $r = q$ | `FlatRule.flatBound q` |
| `collar_row` | $r = q + 1$ | `CollarRule.collarBound q` |
| `tight_row` | $r = q + 2$ | `TightRule2.tightBound2 q` |
| `thin_row` | any $r$ | `ThinRule.thinBound q r` |

**Generic laws from the degree-9 & degree-11 proofs:**
- *Degree-9 laws (free $q$, in [PublicResults.lean](checkpoints/shen_extension/PublicResults.lean)):* `fragment_budget`, `full_row`, `equal_layers`, `supplier_row` ($r = q + 3, q \ge 6$), and `layer_profile_row` ($r = q + 1, q \ge 8$).
- *Degree-11 compromise frame charges:* under compromise failure at $r = 11$, an eight-column frame pays $\ge 20$ ([el_Eight.lean](checkpoints/compromise_eleven_20261201/el_Eight.lean)) and a nine-column frame with no returning column pays $\ge 11$ ([el_NineNoReturn.lean](checkpoints/compromise_eleven_20261201/el_NineNoReturn.lean)).
- *Capstone dominance & weight bounds:* terminal-row termination and SCC common-exit weight margin ([DominanceCycle.lean](checkpoints/graph_classes_20261130/DominanceCycle.lean), [CommonExitMargin.lean](checkpoints/graph_classes_20261130/CommonExitMargin.lean)).

</details>

<details>
<summary><strong>Layer-profile, half-depth, and excursion laws (generic in q, r)</strong></summary>

- **Climb registry:** near-flat BFS profile laws and sound climb registry (`registered_climb_sound`, [PublicShapeRegistry.lean](checkpoints/laws_external_20261130/PublicShapeRegistry.lean)).
- **Half-depth laws** ([PublicFrontier.lean](checkpoints/laws_external_20261130/PublicFrontier.lean)): `one_unit_half_depth`, `two_unit_half_depth`, `peak_before_failure`, `level_of_no_residual`, `order_of_winding`, `odd_region_order`.
- **Excursion & Law (D) bounds** ([PublicExcursion.lean](checkpoints/laws_external_20261130/PublicExcursion.lean)): `excursion_payment`, `two_unit_diagonal_fan`, `law_D_strip_exact_growth`, `law_D_first_subdiagonal_exact_growth`, `history_before_all_tail_dip`, `single_return_triangle`, `puncture_deficit`.
- **Level & window certificates** ([PublicLevels.lean](checkpoints/laws_external_20261130/PublicLevels.lean)): `failure_pays_earlier_excess`, `excursion_level_floor`, `geometric_level_floor`, `local_window_no_dip`, `no_dip_height_four_prices`, `returning_rows`, `tight_boundary_iff_exact_growth_three`, `law_D_tight_first_subdiagonal_small`.
- **Successor & prefix assembly** ([PublicAssembly.lean](checkpoints/laws_external_20261130/PublicAssembly.lean)): `ch_of_successor_floors`, `ch_of_direct_or_joint`, `ch_of_paired_checks`, `all_prefix_rule_sound`, `acyclic_shell_retained_order`, `position_pair_price`, `retained_suffix_order`.

</details>

<details>
<summary><strong>Research notes & counterexamples</strong></summary>

- Signed layer-payment arithmetic obstruction and recovery condition: [LayerPaymentAssembly.lean](checkpoints/shen_extension/LayerPaymentAssembly.lean).
- Counterexample to the joint in-degree and second out-neighbourhood bound (GD): [docs/gd-counterexample.md](docs/gd-counterexample.md).
- Plan A strip-kernel research log (graded ball laws, discovery labs, core-surplus pair boost): [checkpoints/kernel_20261201/kn_REPORT.md](checkpoints/kernel_20261201/kn_REPORT.md).

</details>

---

## Verify

```bash
lake exe cache get
bash checkpoints/shen_extension/check_capstone.sh --build-only
lake env lean checkpoints/above_diagonal/AboveDiagonalAll.lean
lake env lean checkpoints/dist_flag_n4_20261203/PublicDistFlagN4.lean
lake env lean checkpoints/graph_classes_20261130/ClusterNonModularity.lean
lake env lean checkpoints/shen_extension/PublicResults.lean
lake env lean checkpoints/kernel_20261201/PublicPairBoost.lean
lake env lean checkpoints/kernel_20261201/PublicGradedKernel.lean
lake env lean checkpoints/pair_count_20261130/PublicPairCount.lean
bash checkpoints/shen_extension/check_capstone.sh --replay   # exits 1: the 16 open contexts
```

CI checks branches without touching `main` via `git push origin HEAD:verify/<name>` (errors and `#guard_msgs` notices appear as public check-run annotations). On `main`, the full capstone replay runs only when a file in its import closure changed since the last passing replay ([replay_inputs.py](checkpoints/shen_extension/replay_inputs.py)); pass `full: true` via workflow dispatch to force it.

Vendored Apache-2.0 proof: [notice](checkpoints/shen_extension/vendor/seymour/README.md).
