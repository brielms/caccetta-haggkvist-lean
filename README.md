# Caccetta–Häggkvist in Lean

**Conjecture (open):** every loopless digraph on $n \ge 1$ vertices with minimum outdegree $r \ge 1$ has a directed cycle of length at most $q = \lceil n/r \rceil$.

> **Main breakthrough — 100% of the Caccetta–Häggkvist conjecture on and above the diagonal ($q = \lceil n/r \rceil \ge r$, equivalently $n \ge r^2 - r + 1$) is now proved unconditionally in Lean 4 — ZERO open cells anywhere in $q \ge r$:**
> - **Proved for every degree $r \ge 1$ and every order $n \ge r^2 - r + 1$** ($r \le \lceil n / r \rceil$, closing all 37 previously open cells on $q = r$ and $q = r + 1$; [`ch_above_diagonal`](checkpoints/above_diagonal/AboveDiagonalAll.lean), [`ch_of_deg_le_ceilDiv`](checkpoints/above_diagonal/AboveDiagonalAll.lean), [`above_diagonal_all`](checkpoints/above_diagonal/AboveDiagonalAll.lean)).
> - **Clean 6-module proof stack ([`checkpoints/above_diagonal/`](checkpoints/above_diagonal/AboveDiagonalAll.lean)):** `Core` → `DPFloor` → `RelV` (monotone depth-$b$ reachability potential) → `WideTopExcursion` (flat-prefix core closure, complete fan, shaved suffix, first-excursion `dropZeroCheck`) → `AnalyticTail` (symbolic closure of all $r \ge 90 \lor q \ge r + 13 \lor q^3 > 89\,r^2$) → `FiniteCerts` (722 zero-import verified cells closing the entire finite box) → `AboveDiagonalAll`.
> - **Standard axioms only:** `[propext, Classical.choice, Quot.sound]`, pinned by `#guard_msgs` (zero `sorry`, zero `native_decide`).

Also proved unconditionally (all Lean-verified with standard axioms only: `[propext, Classical.choice, Quot.sound]`, pinned by `#guard_msgs`):
- For $2\le q\le r$, sparse row deletions give CH through $n\le q^2+(a+1)(r-q)$ whenever $a(h+1)\le q$ and $n<a+2^h$. At $q=100$, $r=101$ this reaches $n=10{,}007$. [Packing theorem](checkpoints/subdiagonal/Order.lean)
- The RelV layer sum accepts auxiliary degrees below $q$ even for $r>q$. It still requires the all-root prefix floors. Alternating complete fans lose $\lfloor j/2\rfloor$ vertices at radius $j$ on a graph above the critical order. [Layer sum](checkpoints/above_diagonal/RelV.lean) · [Reproducible example](checkpoints/subdiagonal/collar_control.py)
- On the first subdiagonal $r=q+1$, a ring of $q+1$ nonempty blocks with every arc to the next block forces $n>qr$ in a $q$-free graph if the ring spans all vertices, or if $q\ge3$ and it misses just one vertex. Other arcs are allowed. For arbitrary degrees the same exclusion holds on a minimal counterexample using the lower-degree induction. [Spanning rings](checkpoints/subdiagonal/FanRing.lean) · [One exterior vertex](checkpoints/subdiagonal/FanRingOne.lean)
- Every putative counterexample on $r=q+1$, $q\ge3$, contains an actual $(q+1)$-cycle with two distinct vertices sending arcs to a common vertex outside the cycle. That vertex sends arcs back to at most two cycle vertices. The same local pattern occurs one vertex above the critical order in the circulant with steps $1,\ldots,r$ on $qr+1$ labels. On the cycle $0,r,\ldots,qr$, the two vertices $qr$ and $0$ reach $1$, whose sole cycle head is $r$. [Labelled receiver theorem](checkpoints/subdiagonal/FanRingOne.lean)
- At every degree and cutoff $q\ge2$, the minimal-source descent gives an exterior walk of length at most $q$ on each native $(q+1)$-cycle. Two cycle vertices send arcs to its start, and its end sends arcs to two distinct vertices of that same cycle. The start also selects a successor cycle in the same graph. [Bounded excursion](checkpoints/subdiagonal/ExteriorExcursion.lean)
- For full CH, it suffices to construct the block family in `ch_of_confined_minimal_children` on each surviving minimal child. Such a family has $q+1$ disjoint source blocks and disjoint receiver sets. The existence of this family remains open. [Reduction and precise escape bound](checkpoints/subdiagonal/BlockExits.lean)
- Exact finite-order flag-algebra bounds cover cutoffs $3 \le q \le 8$. At $q=3$, a directed cycle of length at most three exists whenever $17n \le 50r$. [Triangle bounds](checkpoints/flag_sos_20261202/PublicFlagSOS.lean) · [Distance bounds](checkpoints/flag_sos_20261202/PublicDistFlagN3.lean)
- **All orders $n$ for degrees $1 \le r \le 9$** ([`degree_one_to_nine`](checkpoints/shen_extension/PublicResults.lean)).
- At cutoff $q=3$, the degree-11 proof covers $23\le n\le 33$, the degree-17 proof covers $1\le n\le 51$, and the degree-18 proof covers $1\le n\le 53$. [Degree 11](checkpoints/compromise_eleven_20261201/el_Triangle.lean) · [Degree 17](checkpoints/compromise_seventeen_20261202/sv_Triangle.lean) · [Degree 18](checkpoints/compromise_eighteen_20261202/et_Order53.lean)
- **Full conjecture:** the [capstone](checkpoints/shen_extension/Capstone.lean) replay leaves [16 open Lean contexts](evidence/README.md).

---

## Extending Shen (2000) above the diagonal ($q = \lceil n/r \rceil \ge r$) — 100% closed

![Above-the-diagonal (q ≥ r) coverage map: 100% proved unconditionally (0 open cells)](docs/above-diagonal-q-r.svg)

| Source | Degrees | CH holds for | Lean theorem |
|---|---|---|---|
| **briel (RelV + WideTopExcursion)** | **every $r \ge 1$** | **$n \ge r^2 - r + 1$ ($q \ge r$, 100% closed, 0 open!)** | [`ch_above_diagonal`](checkpoints/above_diagonal/AboveDiagonalAll.lean) |
| briel (PairBoost v2: DP + var $b$ + drop) | $r \ge 43$ / every $r$ | $n \ge r^2 - r + 1$ / $n \ge r^2 + r + 1$ / $43\,r^2 < q^3$ | [`from_degree_43`](checkpoints/kernel_20261201/PublicPairBoost.lean) |
| briel (PairBoost v1) | $r \ge 80$ / every $r$ | $n \ge r^2 - r + 1$ / $n \ge r^2 + 9r + 1$ / $80\,r^2 < q^3$ | [`PublicPairBoost.lean`](checkpoints/kernel_20261201/PublicPairBoost.lean) |
| briel (base pair count) | $r \ge 232$ / every $r$ | $n \ge r^2 - r + 1$ / $n \ge r^2 + 31r + 1$ | [`PublicPairCount.lean`](checkpoints/pair_count_20261130/PublicPairCount.lean) |
| briel (strip extensions) | every $r$ / $r \ge 13$ / $r \ge 6276$ / $r \ge 424\,G^2$ | $n \ge 2r^2 - \{7,8,9,G\}r + 1$ | [`beyond_shen`](checkpoints/shen_extension/PublicResults.lean) |
| [Shen (2000)](https://www.sciencedirect.com/science/article/pii/S0012365X99003234) | every $r$ | $n \ge 2r^2 - 3r + 1$ | — |

---

## General `(n, r)` exact finite-$n$ flag-algebra bounds ($q = 3..8$)

For a finite loopless digraph on $n \ge 1$ vertices with minimum outdegree at least $r$, each displayed inequality guarantees a directed cycle of length at most $q$.

| Cutoff $q$ | Exact finite-$n$ inequality | $\alpha = p/q$ | Maximum $n/r$ (approx.) | Method | Lean theorem |
|---|---|---|---|---|---|
| **$q = 3$** | **$17\,n \le 50\,r$** | **$0.3400$** | **$2.9412$** | $N = 6$ Flag SOS ($t = 0, 2, 4$, rank 144) | [`ch_triangle_17_50`](checkpoints/flag_sos_20261202/PublicFlagSOS.lean) |
| $q = 3$ | $171\,n \le 500\,r$ | $0.3420$ | $2.9240$ | $N = 6$ Flag SOS ($t = 2$, rank 51) | [`ch_triangle_171_500`](checkpoints/flag_sos_20261202/PublicFlagSOS.lean) |
| $q = 3$ | $1721\,n \le 5000\,r$ | $0.3442$ | $2.9053$ | $N = 5$ Flag SOS (rank 27) | [`ch_triangle_1721_5000`](checkpoints/flag_sos_20261202/PublicFlagSOS.lean) |
| **$q = 4$** | **$269\,n \le 1000\,r$** | **$0.2690$** | **$3.7175$** | Zero-blowup $N = 3$ layered-ball distance flag LP | [`ch_q4_269_1000`](checkpoints/flag_sos_20261202/PublicDistFlagN3.lean) |
| **$q = 5$** | **$217\,n \le 1000\,r$** | **$0.2170$** | **$4.6083$** | Zero-blowup $N = 3$ layered-ball distance flag LP | [`ch_q5_217_1000`](checkpoints/flag_sos_20261202/PublicDistFlagN3.lean) |
| **$q = 6$** | **$23\,n \le 125\,r$** | **$0.1840 < 1/5$** | **$5.4348$** | Zero-blowup $N = 3$ layered-ball distance flag LP | [`ch_q6_23_125`](checkpoints/flag_sos_20261202/PublicDistFlagN3.lean) |
| **$q = 7$** | **$161\,n \le 1000\,r$** | **$0.1610 < 1/6$** | **$6.2112$** | Zero-blowup $N = 3$ layered-ball distance flag LP | [`ch_q7_161_1000`](checkpoints/flag_sos_20261202/PublicDistFlagN3.lean) |
| **$q = 8$** | **$29\,n \le 200\,r$** | **$0.1450$** | **$6.8966$** | Zero-blowup $N = 3$ layered-ball distance flag LP | [`ch_q8_29_200`](checkpoints/flag_sos_20261202/PublicDistFlagN3.lean) |

---

## Coverage map (small degrees)

On the triangle row, every positive order $n\le 3r$ is covered at arbitrary degree when the graph of nonadjacent pairs contains no $K_{3,3}$. [Lean theorem](checkpoints/triangle_arbitrary_20261202/NeutralRectangle.lean) · [Unrestricted triangle work](checkpoints/triangle_arbitrary_20261202/REPORT.md)

![Who closes each order n, by cutoff q = ⌈n/r⌉ and degree r](docs/coverage-q-r.svg)

Each order is credited to the first matching source among [Caccetta–Häggkvist](https://www.sciencedirect.com/science/article/pii/0095895687900098), Hamidoune, [Hoàng–Reed](https://www.sciencedirect.com/science/article/pii/0012365X87901221), [Shen](https://www.sciencedirect.com/science/article/pii/S0012365X99003234), [Hladký–Král’–Norin](https://arxiv.org/abs/0908.2791), [Josh P. (unpublished)](https://github.com/joshp123/solve-a-maths-problem-dont-care-which-make-no-mistakes/blob/main/paper/manuscript.md), and this repo (`of_covered_cell`, certified by [CoverageMap.lean](docs/CoverageMap.lean); [Interactive map](docs/coverage.html)).

---

## Digraph classes & structural theorems

Let $D$ be a nonempty digraph with minimum outdegree $r$ and no directed cycle of length at most $q$.

- **Special digraph classes:**
  - *Out-fork-free ($q \ge 3$):* if every two distinct out-neighbours of a vertex are joined by an arc, then $|V(D)| > qr$ (with a small weighted row for every nonnegative rational weighting; [NoOutFork.lean](checkpoints/graph_classes_20261130/NoOutFork.lean)).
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
- Plan A strip-kernel research log (graded ball laws, Colab discovery labs, core-surplus pair boost): [checkpoints/kernel_20261201/kn_REPORT.md](checkpoints/kernel_20261201/kn_REPORT.md).
- [Euclidean tensor pricing for the triangle case](docs/tensor_spectrum_feasibility.md). The Lean comparison recovers a classical neighborhood bound and computes the alternating-cut rank of a four-site walk when adjacency is invertible.

</details>

---

## Verify

```bash
lake exe cache get
bash checkpoints/shen_extension/check_capstone.sh --build-only
lake env lean checkpoints/above_diagonal/AboveDiagonalAll.lean
lake env lean checkpoints/flag_sos_20261202/PublicFlagSOS.lean
lake env lean checkpoints/flag_sos_20261202/PublicDistFlagN3.lean
lake env lean checkpoints/shen_extension/PublicResults.lean
lake env lean checkpoints/kernel_20261201/PublicPairBoost.lean
lake env lean checkpoints/kernel_20261201/PublicGradedKernel.lean
lake env lean checkpoints/pair_count_20261130/PublicPairCount.lean
bash checkpoints/shen_extension/check_capstone.sh --replay   # exits 1: the 16 open contexts
```

CI checks branches without touching `main` via `git push origin HEAD:verify/<name>` (errors and `#guard_msgs` notices appear as public check-run annotations). On `main`, the full capstone replay runs only when a file in its import closure changed since the last passing replay ([replay_inputs.py](checkpoints/shen_extension/replay_inputs.py)); pass `full: true` via workflow dispatch to force it.

Vendored Apache-2.0 proof: [notice](checkpoints/shen_extension/vendor/seymour/README.md).
