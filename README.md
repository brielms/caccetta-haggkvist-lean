# Caccetta–Häggkvist in Lean

**Conjecture (open):** every loopless digraph on $n \ge 1$ vertices with minimum outdegree $r \ge 1$ has a directed cycle of length at most $q = \lceil n/r \rceil$.

All verified theorems below compile in Lean 4 with **zero `sorry`**, **zero `native_decide`**, and standard axioms strictly within `[propext, Classical.choice, Quot.sound]`, pinned by `#guard_msgs`.

---

## Headline results

> ### 1. 100% of Caccetta–Häggkvist on and above the diagonal ($q = \lceil n/r \rceil \ge r$, zero open cells)
> - **Proved unconditionally for every degree $r \ge 1$ and every order $n \ge r^2 - r + 1$** ($r \le \lceil n / r \rceil$, closing all 37 previously open cells on $q = r$ and $q = r + 1$; [`ch_above_diagonal`](checkpoints/above_diagonal/AboveDiagonalAll.lean), [`ch_of_deg_le_ceilDiv`](checkpoints/above_diagonal/AboveDiagonalAll.lean), [`above_diagonal_all`](checkpoints/above_diagonal/AboveDiagonalAll.lean)).
> - **Clean 6-module stack ([`checkpoints/above_diagonal/`](checkpoints/above_diagonal/AboveDiagonalAll.lean)):** `Core` → `DPFloor` → `RelV` (monotone depth-$b$ reachability potential) → `WideTopExcursion` → `AnalyticTail` ($r \ge 90 \lor q \ge r + 13 \lor q^3 > 89\,r^2$) → `FiniteCerts` (722 zero-import verified cells) → `AboveDiagonalAll`.

> ### 2. 100% of the first subdiagonal ($r = q + 1$, every $q \ge 1$, zero open cells)
> - **Proved unconditionally for every $q \ge 1$** ([`chdegAt_subdiag1_all`](checkpoints/subdiagonal/SubdiagonalAll.lean)), together with the all-$q$ bi-regular closure ([`biregular_subdiag1_ch_all`](checkpoints/subdiagonal/SubdiagonalAll.lean)), complete-fan dichotomy ([`subdiag1_forces_complete_fan_all_ge_9`](checkpoints/subdiagonal/SubdiagonalAll.lean)), and sharp collar floor ([`pAlt_all_ge_9`](checkpoints/subdiagonal/SubdiagonalAll.lean)).

> ### 3. Exact finite-order bounds for $3 \le q \le 8$
> - **$q = 3$.** Every nonempty loopless digraph with minimum outdegree $r\ge1$ has a directed cycle of length at most three if $17(n-1)\le50r$. This covers $n\le3r$ through degree 17 and all $n\le53$ at degree 18. [Six-vertex certificate and finite-order transfer](checkpoints/flag_sos_20261202/FlagSOSN6T4_17_50.lean)
> - Minimum outdegree $r$ with $171n\le500r$ forces a directed cycle of length at most three at every finite order. The five-vertex proof checks 457 adjacency types, including repeated vertices. [Lean theorem](checkpoints/fisher_ssnc/FiveTriangle.lean) · [Five-vertex certificate](checkpoints/fisher_ssnc/FiveResults.md) · [Four-vertex CDF bounds](checkpoints/fisher_ssnc/CdfResults.md)
> - **$q = 4$.** If $21n \le 80r$ (equivalently $n/r \le 80/21$), there is a directed cycle of length at most four. The threshold $0.26250$ improves Liang–Xu’s $0.28724$ by $0.02474$, closing $66.4\%$ of the gap to $1/4$. [`ch_q4_21_80`](checkpoints/dist_flag_n4_20261203/PublicDistFlagN4.lean)
> - **$q = 5$.** If $43n \le 200r$ (equivalently $n/r \le 200/43$), there is a directed cycle of length at most five. The threshold $0.21500$ improves Liang–Xu’s $0.24817$ by $0.03317$, closing $68.9\%$ of the gap to $1/5$. [`ch_q5_43_200`](checkpoints/dist_flag_univ_20261203/PublicDistFlagUniv.lean)
> - **$q = 6$.** If $9n \le 50r$ (equivalently $n/r \le 50/9$), there is a directed cycle of length at most six. The threshold $9/50$ is $1/75$ above the conjectured $1/6$. [`ch_q6_9_50`](checkpoints/dist_flag_univ_20261203/PublicDistFlagUniv.lean)
> - **$q = 7,8$.** The sufficient inequalities are $161n\le1000r$ and $29n\le200r$, respectively. [Distance flag theorems](checkpoints/flag_sos_20261202/PublicDistFlagN3.lean)
> - The proofs for $q=4,5,6$ use distance layers and one-step subset expansion cuts. [Four-vertex distance flags](checkpoints/dist_flag_n4_20261203/PublicDistFlagN4.lean) · [Universal distance flags](checkpoints/dist_flag_univ_20261203/PublicDistFlagUniv.lean)

> ### 4. All-$q$ weighted generalized Seymour and outdegree bounds
>
> On every digraph of directed girth greater than $q\ge3$, some vertex has at least $R(q)$ times its first-neighborhood weight in its positive out-ball of radius $q-1$. For $m=\lfloor q/2\rfloor\ge1$, the full radius $2m$ gives a single density bounding every column of $I+R(2m+1)A$ by one. In particular $1+R(2m+1)\delta^+\le n$, with $R(2m+1)=2^{1/m}/(2^{1/m}-1)$. [Weighted growth](checkpoints/fisher_ssnc/AllQGrowth.lean) · [Outdegree theorem](checkpoints/fisher_ssnc/OutdegreeGrowth.lean)

### Additional unconditional results
- **All orders $n$ for degrees $1 \le r \le 9$** ([`degree_one_to_nine`](checkpoints/shen_extension/PublicResults.lean)).
- At cutoff three, the independent local-counting proofs reach $r=17,\ n\le51$ and $r=18,\ n\le53$. At the remaining order 54 for degree 18, a counterexample has maximum indegree 19 and satisfies the positive-return path constraint. [Degree 17](checkpoints/compromise_seventeen_20261202/sv_Triangle.lean) · [Degree 18](checkpoints/compromise_eighteen_20261202/et_Order53.lean) · [Maximum indegree](checkpoints/compromise_eighteen_20261202/max20/Exclude20.lean) · [Path count](checkpoints/compromise_eighteen_20261202/low19/PathIncomeLaw.lean)
- **Subdiagonal sparse-deletion packing ($2 \le q \le r$):** CH holds through $n \le q^2 + (a + 1)(r - q)$ whenever $a(h + 1) \le q$ and $n < a + 2^h$ (e.g. $q = 100, r = 101 \Rightarrow n \le 10{,}007$; [Order.lean](checkpoints/subdiagonal/Order.lean)). The `RelV` layer sum also accepts auxiliary degrees below $q$ for $r > q$, subject to all-root prefix floors ([RelV.lean](checkpoints/above_diagonal/RelV.lean) · [collar_control.py](checkpoints/subdiagonal/collar_control.py)).
- **Unified `S¹(1/3) ∪ Rec(C_{q+1})` all-`(q, r)` closure:** CH and `SmallRow` hold for every $(q, r)$ on all digraphs with modular terminal cyclic clusters and twin-closed walk-sink out-forks, subsuming both classic CH extremal families ([`minOutDeg_lt_of_modular_clusters_and_twin_sinks`](checkpoints/graph_classes_20261130/ClusterNonModularity.lean)).
- At $r=q+1$, a spanning ring of $q+1$ nonempty blocks with all arcs into the next block forces the CH bound. For $q\ge3$ the result also holds with one exterior vertex. On a minimal source, each native $(q+1)$-cycle has a bounded exterior excursion and a successor cycle. [Block theorem](checkpoints/subdiagonal/FanRing.lean) · [One exterior vertex](checkpoints/subdiagonal/FanRingOne.lean) · [Excursion](checkpoints/subdiagonal/ExteriorExcursion.lean) · [Successor exchanges](checkpoints/subdiagonal/CycleSpliceDescent.lean)
- The triangle bound holds at every degree on graphs whose nonadjacency graph contains no $K_{3,3}$. [Neutral rectangle theorem](checkpoints/triangle_arbitrary_20261202/NeutralRectangle.lean)
- At order $3d+1$, a triangle-free oriented graph of minimum outdegree $d$ in which every vertex has $|B_3^+(v)|+3\le3d^+(v)$ satisfies $\sum_v|B_2^+(v)|<n(2d-1)$. [Counting and equality](checkpoints/gate6/MissedTargetCounting.lean) · [Recursive catalog rule](checkpoints/gate6/MissedTargetReplay.lean)
- For every $q\ge2$, suppose the weighted small-row inequality holds on every smaller $q$-free graph. In a $q$-free graph of minimum outdegree at least $d$ and order at most $qd+1$, every vertex reaches the entire graph within $q$ steps. At $q=3$ and order $3d+1$, this rules out the preceding singleton inequalities at an attained minimum. [Unit-weight diameter and branch closure](checkpoints/gate6/MissedTargetReplay.lean)
- The degree-ten compromise argument gives a directed cycle of length at most three on every loopless graph with minimum outdegree at least ten and order 21 through 30. [Frame count](LeanCH/CompromiseTenSubsetCount.lean) · [Degree-ten transfer](checkpoints/shen_extension/CompromiseTenTransfer.lean)
- **Full conjecture status:** the [capstone](checkpoints/shen_extension/Capstone.lean) replay leaves [16 open Lean contexts](evidence/README.md).

---

## Exact finite-$n$ bounds for $3 \le q \le 8$

| Cycle length cutoff $q$ | Sufficient lower bound on $r/n$ | Upper cutoff for $n/r$ | Method or literature comparison | CH target $1/q$ | Lean theorem |
|---|---|---|---|---|---|
| **$q = 3$** | **$(17/50)(1-1/n)$** ($r\ge1$) | $50/17 + 1/r$ | Six-vertex flag bound and lexicographic products | $1/3$ | [Finite-order theorem](checkpoints/flag_sos_20261202/FlagSOSN6T4_17_50.lean) |
| **$q = 3$** | **$171/500 = 0.342$** ($N=5$, rooted cuts and squares) | **$2.92398$** | HKN $0.34650$, [Xiang preprint](https://hexagonmath.org/2612.00396v1) $0.3385$ | $1/3$ | [Finite triangle theorem](checkpoints/fisher_ssnc/FiveTriangle.lean) |
| **$q = 4$** | **$21/80 = 0.26250$** ($N = 4$ + $C_k^-$) | **$3.8095$** | Liang–Xu (2012) $0.28724$ (asymp.) | $0.25000$ | [`ch_q4_21_80`](checkpoints/dist_flag_n4_20261203/PublicDistFlagN4.lean) |
| **$q = 5$** | **$43/200 = 0.21500$** ($N = 3$ universal) | **$4.6512$** | Liang–Xu (2012) $0.24817$ (asymp.) | $0.20000$ | [`ch_q5_43_200`](checkpoints/dist_flag_univ_20261203/PublicDistFlagUniv.lean) |
| **$q = 6$** | **$9/50 = 0.18000$** ($N = 3$ universal) | **$5.5556$** | — (elementary $1/5 = 0.20000$) | $0.16667$ | [`ch_q6_9_50`](checkpoints/dist_flag_univ_20261203/PublicDistFlagUniv.lean) |
| **$q = 7$** | **$161/1000$** | $6.2112$ | Three-vertex distance flags | $1/7$ | [Cutoff seven](checkpoints/flag_sos_20261202/PublicDistFlagN3.lean) |
| **$q = 8$** | **$29/200$** | $6.8966$ | Three-vertex distance flags | $1/8$ | [Cutoff eight](checkpoints/flag_sos_20261202/PublicDistFlagN3.lean) |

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

- At cutoff three, a two-sided equitable partition with at most two cells gives the weighted CH inequality for every nonnegative real weighting and the degree bound $3r<|V(D)|$. Its rational small-row form applies to substitution quotients and fibers. [Two-cell theorem](checkpoints/fisher_ssnc/TwoCellSmallRow.lean)

- **Weighted neighborhood laws.** Fisher's weighted tournament theorem extends to arbitrary nonnegative vertex weights. Both weighted neighborhood laws are closed under nonempty substitution and hold on finite circle digraphs of radius one third, and on triangle-free hosts with tournament out-neighborhoods or maximum missing degree one. Weighted Sullivan also holds on locally out-tournament graphs with a missing matching and on round-decomposable local tournaments. The two-sided local-tournament census covers every order through nine. [Fisher proofs and certificates](checkpoints/fisher_ssnc/README.md) · [Weighted CH equivalence](checkpoints/fisher_ssnc/Pivot.md) · [New classes and deletion certificates](checkpoints/fisher_ssnc/ReductionResults.md)

- **Special digraph classes & cluster-tower obstructions:**
  - *Out-fork-free ($q \ge 3$):* if every two distinct out-neighbours of a vertex are joined by an arc, then $|V(D)| > qr$ (with a small weighted row for every nonnegative rational weighting; [NoOutFork.lean](checkpoints/graph_classes_20261130/NoOutFork.lean)).
  - *Modular clusters & twin sinks (all $q, r$, unifying `S¹(1/3) ∪ Rec(C_{q+1})`)* ([ClusterNonModularity.lean](checkpoints/graph_classes_20261130/ClusterNonModularity.lean), [OutForkDefect.lean](checkpoints/graph_classes_20261130/OutForkDefect.lean), [TerminalClusterDefect.lean](checkpoints/graph_classes_20261130/TerminalClusterDefect.lean), [RecursiveClusterTower.lean](checkpoints/graph_classes_20261130/RecursiveClusterTower.lean)): every non-trivial minimal counterexample exhibits either a non-twin walk-sink out-fork or an exterior-non-modular cyclic terminal cluster at every level of its `TerminalTower`, with explicit quadratic `N⁺(u)` and 2-parent reverse symmetric-difference floors.
  - *Capstone Factor 2 (`hRawFrontier`) & single-pivot clean-parent identities* ([FlatDefectCollapse.lean](checkpoints/graph_classes_20261130/FlatDefectCollapse.lean), [EntryAndSlackDefect.lean](checkpoints/graph_classes_20261130/EntryAndSlackDefect.lean), [CleanParentIdentities.lean](checkpoints/graph_classes_20261130/CleanParentIdentities.lean)): eliminates `m = 1` dropped-arc defects (`(gone a).card ≥ 2` unconditionally for all $2 \le m \le q$), proves flat/slack non-isomorphism and quantitative heavy-row / strict transfer-bill floors on the 8 `RawRepairAlternative` leaves, and establishes rank-1-canceled inverse-matrix difference identities, unconditional doubly-clean elimination, bipartite subset-merge bounds, and exact $H_1 \to Y$ distance $q - 2$ at clean fresh parents in `SharedArcPivotMerge`.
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
- The Euclidean tensor-pricing comparison bounds a shared label on disjoint vertex sets and computes the alternating-cut rank for a four-site walk. [Tensor pricing](docs/tensor_spectrum_feasibility.md)
- Counterexample to the joint in-degree and second out-neighbourhood bound (GD): [docs/gd-counterexample.md](docs/gd-counterexample.md).
- Plan A strip-kernel research log (graded ball laws, discovery labs, core-surplus pair boost): [checkpoints/kernel_20261201/kn_REPORT.md](checkpoints/kernel_20261201/kn_REPORT.md).

</details>

---

## Verify

```bash
lake exe cache get
bash checkpoints/shen_extension/check_capstone.sh --build-only
lake env lean checkpoints/fisher_ssnc/FiveTriangle.lean
lake env lean checkpoints/flag_sos_20261202/PublicFlagSOS.lean
lake env lean checkpoints/flag_sos_20261202/PublicDistFlagN3.lean
lake env lean checkpoints/above_diagonal/AboveDiagonalAll.lean
lake env lean checkpoints/subdiagonal/SubdiagonalAll.lean
lake env lean checkpoints/dist_flag_n4_20261203/PublicDistFlagN4.lean
lake env lean checkpoints/dist_flag_univ_20261203/PublicDistFlagUniv.lean
lake env lean checkpoints/graph_classes_20261130/ClusterNonModularity.lean
lake env lean checkpoints/shen_extension/PublicResults.lean
lake env lean checkpoints/kernel_20261201/PublicPairBoost.lean
lake env lean checkpoints/kernel_20261201/PublicGradedKernel.lean
lake env lean checkpoints/pair_count_20261130/PublicPairCount.lean
bash checkpoints/shen_extension/check_capstone.sh --replay   # exits 1: the 16 open contexts
```

CI checks branches without touching `main` via `git push origin HEAD:verify/<name>` (errors and `#guard_msgs` notices appear as public check-run annotations). On `main`, the full capstone replay runs only when a file in its import closure changed since the last passing replay ([replay_inputs.py](checkpoints/shen_extension/replay_inputs.py)); pass `full: true` via workflow dispatch to force it.

The `capstone-replay` CI artifact contains the exact named leaves, their goals and hypotheses, and a per-rule table of indexed inputs, complete matches and emitted propositions. Open `inspection/index.html` in the replay directory. CI also checks the finite compromise certificates in parallel and verifies their assembled theorems against the corresponding checked objects. [Replay workflow](.github/workflows/replay.yml) · [Certificate workflow](.github/workflows/compromise.yml)

Vendored Apache-2.0 proof: [notice](checkpoints/shen_extension/vendor/seymour/README.md).
