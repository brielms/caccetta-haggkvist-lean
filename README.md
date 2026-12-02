# Caccetta–Häggkvist in Lean

Goal: every loopless digraph on n vertices with minimum outdegree r has a directed cycle of length at most ⌈n/r⌉. **Open.** The [capstone](checkpoints/shen_extension/Capstone.lean) replay leaves [16 Lean contexts](evidence/README.md).

## Results ([Lean](checkpoints/shen_extension/PublicResults.lean))

- CH is proved for all orders n for 1 ≤ r ≤ 9 (`degree_one_to_nine`; degree nine alone is `degree_nine`).
- A loopless digraph of order 23 through 32 and minimum outdegree eleven has a directed cycle of length at most three. Order 33 remains open in this proof. [Order theorem](checkpoints/compromise_eleven_20261201/el_Order.lean).
- Under compromise failure at degree eleven, an eight-column frame pays at least twenty and a nine-column frame with no returning column pays at least eleven. [Eight columns](checkpoints/compromise_eleven_20261201/el_Eight.lean), [nine columns](checkpoints/compromise_eleven_20261201/el_NineNoReturn.lean).
- Cyclic compositions inherit the compromise inequality from their layers, with arbitrary layer sizes and internal degrees. [Lean](checkpoints/compromise_generic_20261201/cg_CyclicPotential.lean).
- Extension of the [Shen](https://www.sciencedirect.com/science/article/pii/S0012365X99003234) bound (`beyond_shen`; the last two rows are `from_degree_232` and `above_diagonal_32`, and `cubic_region` covers r ≤ ⌈n/r⌉ with 231·r² < ⌈n/r⌉³; [Lean](checkpoints/pair_count_20261130/PublicPairCount.lean)):

| | Degrees | CH holds for |
|---|---|---|
| Shen | every r | n ≥ 2r² − 3r + 1 |
| briel | every r | n ≥ 2r² − 7r + 1 |
| briel | r ≥ 13 | n ≥ 2r² − 8r + 1 |
| briel | r ≥ 6276 | n ≥ 2r² − 9r + 1 |
| briel | r ≥ 424·G² | n ≥ 2r² − G·r + 1 |
| briel | r ≥ 232 | n ≥ r² − r + 1 |
| briel | every r | n ≥ r² + 31r + 1 |

Above the diagonal (q ≥ r) every remaining open case has r ≤ 231 and r ≤ q ≤ r + 31: a finite set of (q, r) (`strip_frontier`, [Lean](checkpoints/pair_count_20261130/PublicPairCount.lean)).

Layer-profile laws for near-flat BFS profiles (flat, one wide layer, rise-and-dip, restart, packing, donor banks) and a sound climb registry generic in q, r (`registered_climb_sound`, [Lean](checkpoints/laws_external_20261130/PublicShapeRegistry.lean)).

Half-depth laws, generic in q, r ([Lean](checkpoints/laws_external_20261130/PublicFrontier.lean)):
- With a regular first layer, a BFS prefix of depth at most ⌈q/2⌉ whose layers exceed r by at most one or two vertices in total has no layer below r (`one_unit_half_depth`, `two_unit_half_depth`); for any budget X ≤ r/4, a deficient punctured ball is preceded by one more than X above its floor (`peak_before_failure`).
- An empty decidable `Residual` gives the next punctured-ball floor (`level_of_no_residual`); an M-sheeted cover with r + 32 ≤ M·q gives |V| > q·r (`order_of_winding`); at odd q the decidable `Region q r` implies |V| > q·r (`odd_region_order`).
- A layer of width w with tail closure a < w followed by a dip t < r pays w + t ≥ q + r + a (`excursion_payment`); a two-unit rise at half depth followed by a dip leaves r − 1 vertices, each seen by r rows of the wide layer (`two_unit_diagonal_fan`); exact ball growth at order q·r + 1 gives Law (D) in D and its reverse for 1 ≤ r ≤ q (`law_D_strip_exact_growth`) and for r = q + 1 (`law_D_first_subdiagonal_exact_growth`) ([Lean](checkpoints/laws_external_20261130/PublicExcursion.lean)).
- Before the first dip out of an entirely tail-closed layer, if the last signed excess E satisfies r + E + 2 ≤ 2q, every earlier excess is at most E + 1 and every earlier dip has width r − 1 (`history_before_all_tail_dip`); a shell returning through one vertex into a ranked core forces a triangular core size (`single_return_triangle`); CH at degree m bounds the next layer below a punctured ball of at most q·m vertices (`puncture_deficit`).
- A short successor pays r times the sum of every earlier signed excess, repaid excursions included (`failure_pays_earlier_excess`); decidable level predicates give the next ball floor for every terminal excess and history (`excursion_level_floor`, `geometric_level_floor`); excess at most T with window prices, including heights three (r ≥ 5) and four (r ≥ 11), gives no dip (`local_window_no_dip`, `no_dip_height_four_prices`) ([Lean](checkpoints/laws_external_20261130/PublicLevels.lean)).
- A shell of width w < q + d − l above a deficit d has at least min(w, d − l) rows with more than l earlier heads (`returning_rows`); at q = 3 boundary regularity is exact ball growth (`tight_boundary_iff_exact_growth_three`); Law (D) in D and its reverse at tight order for r = q + 1, q = 3, 4 (`law_D_tight_first_subdiagonal_small`).
- CH at (q, r) from the successor floors beyond K, each from an arithmetic test or a joint level certificate, or from a paired bounded/large-excess induction (`ch_of_successor_floors`, `ch_of_direct_or_joint`, `ch_of_paired_checks`); the all-prefix width rule is sound (`all_prefix_rule_sound`) ([Lean](checkpoints/laws_external_20261130/PublicAssembly.lean)).
- An acyclic terminal shell with h retained rows pays q·d < |puncture| + h + h(d − t) (`acyclic_shell_retained_order`); each earlier excess is priced at its own ramp position (`position_pair_price`); smaller-degree CH holds on a retained flat suffix (`retained_suffix_order`).

![Who closes each order n, by cutoff q = ⌈n/r⌉ and degree r](docs/coverage-q-r.svg)

Sources: [Caccetta–Häggkvist](https://www.sciencedirect.com/science/article/pii/0095895687900098) · Hamidoune · [Hoàng–Reed](https://www.sciencedirect.com/science/article/pii/0012365X87901221) · [Shen](https://www.sciencedirect.com/science/article/pii/S0012365X99003234) · [Hladký–Král’–Norin](https://arxiv.org/abs/0908.2791) · [Josh P. (unpublished)](https://github.com/joshp123/solve-a-maths-problem-dont-care-which-make-no-mistakes/blob/main/paper/manuscript.md). Each order is credited to the first of these that covers it, and to briel only when none does, so the Lean proofs also cover many orders shown under an earlier name. The comparison is with these sources only. The briel orders are certified by [CoverageMap.lean](docs/CoverageMap.lean).

## Two classes of digraphs

Let $D$ be a nonempty digraph with minimum outdegree $r$ and no directed cycle of length at most $q$.

- For $q\ge3$, if every two distinct out-neighbours of a vertex are joined by an arc, then $|V(D)|>qr$. The proof also gives a vertex with a small weighted row for every nonnegative rational weighting. [Out-fork theorem](checkpoints/graph_classes_20261130/NoOutFork.lean)
- For $q\ge r-2$, the same strict order bound holds if the arcs have binary labels whose sum is odd on every directed cycle of length at most $2q$. The double cover preserves outdegree and has no directed cycle of length at most $2q$. [Voltage-cover theorem](checkpoints/graph_classes_20261130/GraphCover.lean)

In a strict capstone model, follow an arc from $x$ to $y$ whenever $y$ also points to every other out-neighbour of $x$. Every such path terminates. From any starting vertex one can reach a row where each successor misses at least one other head. For a proper subset of rows, the outgoing weight lost along any strongly connected collection of comparisons must also cover the strict row margin after multiplication by $q$. [Terminal-row theorem](checkpoints/graph_classes_20261130/DominanceCycle.lean) · [Weight bound](checkpoints/graph_classes_20261130/CommonExitMargin.lean)

## Also proved

Every theorem named here is in the [same file](checkpoints/shen_extension/PublicResults.lean), with the standard axioms only. In the first two tables D is a loopless digraph on n ≥ 1 vertices with minimum outdegree r.

**Strips below the Shen range.** Write q = 2r − g. D has a directed cycle of length at most q when n is at most the bound, rounded down:

| Theorem | Gaps g | Largest n |
|---|---|---|
| `strip_window` | 1 ≤ g, 3g ≤ 2r | q·r − (g − 1)²/2 |
| `strip_window_eighth` | 2g + 2 ≤ r, g² ≤ 8r | q·r − ((g + 2)² + 1)/8 |
| `strip_window_tight` | 1 ≤ g, 3g ≤ 2r | q·r for g ≤ 3; q·r − g(g − 3)/2 for g ≥ 4; for even g ≥ 4 also q·r + 1 − (g − 2)²/2 |
| `strip_window_eighth_tight` | 2g + 2 ≤ r, g² ≤ 8r | q·r − (g(g + 4) − 7)/8 |

**Rows near r = q.** D has a directed cycle of length at most q when n is at most the bound, a computable function of q:

| Theorem | Degree | Largest n |
|---|---|---|
| `flat_row` | r = q | `FlatRule.flatBound q` |
| `collar_row` | r = q + 1 | `CollarRule.collarBound q` |
| `tight_row` | r = q + 2 | `TightRule2.tightBound2 q` |
| `thin_row` | any r | `ThinRule.thinBound q r` |

**Laws from the degree-nine proof, for every q.** These closed the last orders at r = 9 and are stated with q free. D is a digraph on N vertices with no directed cycle of length at most q.

- Fragment budget (`fragment_budget`). Every vertex has at least 2 + t out-neighbours and each vertex of a set S has exactly r, with r + 2 ≤ 2q and r + 1 + t ≤ N. For radii i, j ≥ 3 with i + j ≤ q: N·(2(i + j) + 2t) + 2·|S|·(r + 3 − (i + j)) ≤ N·(N − 1).
- Full row (`full_row`). Same setting with r + 5 ≤ 2q. A vertex with exactly r out-neighbours reaches at least r + 5 + t other vertices within i steps, for each i ≥ 4.
- Equal layers (`equal_layers`). Let u ≠ v have the same set of vertices at distance exactly j, with 2j ≤ q + 2 and v within q steps of u. Then every vertex within j − 1 steps of v is within j − 1 steps of u, and is not u.
- Row r = q + 3, q ≥ 6 (`supplier_row`). Every outdegree is q + 3, and u has q + 3 vertices at distance two and q + 2 at distance three. Take the vertices whose out-neighbours are that third layer plus one more vertex, which itself points to all of the layer. At least two of them reach 3(q + 3) or more other vertices within three steps.
- Row r = q + 1, q ≥ 8 (`layer_profile_row`). Every outdegree is q + 1. No vertex has exactly q + 2, q and q vertices at distances two, three and four.

**The coverage map.** CH holds at every (n, r) whose cell in the map is nonzero (`of_covered_cell`); this is what the picture above draws. [Interactive map](docs/coverage.html).

## Bounds on a minimum-order counterexample

For a hypothetical counterexample of order $n$ and minimum outdegree $r$, fix `q = ⌈n/r⌉`. The capstone chooses a minimum-order source at that cutoff with outdegree exactly $r$ at each vertex. Write $B_i(u)$ for the vertices reachable from $u$ in at most $i$ steps, including $u$. For $r \ge 8$ the following bounds hold at **every vertex** of this source.

| Cutoff | Ball size | Lean proof |
|---|---|---|
| $q \ge r$ | $\lvert B_4(u)\rvert \ge 4r+1$ | [Fourth-ball theorem](checkpoints/shen_extension/LayerFourthFloor.lean) |
| $q \ge r+2$ | $\lvert B_5(u)\rvert \ge 5r+1$ | [Fifth-ball theorem](checkpoints/shen_extension/LayerFifthFloor.lean) |

The fifth-ball proof uses the R10 layer theorems to eliminate three of the four remaining width profiles. [R10 proofs](checkpoints/shen_extension/R10FifthPatterns.lean)

In each row there is a vertex $v$ of the same source with $\lvert B_{q-i}(v)\rvert \le (q-i)r$. This supplies a specific vertex at which to test the next bound. Both estimates and both witnesses appear in all 16 open contexts. The coverage image records orders with a proved cycle bound. [Replay evidence](evidence/README.md)

## Research notes

- The signed layer payment permits a first cumulative shortfall at two consecutive narrow shells. [Arithmetic obstruction and sufficient recovery condition](checkpoints/shen_extension/LayerPaymentAssembly.lean).

- [Counterexample to the joint in-degree and second out-neighborhood bound (GD)](docs/gd-counterexample.md).

## Check

```bash
lake exe cache get
bash checkpoints/shen_extension/check_capstone.sh --build-only
lake env lean checkpoints/shen_extension/PublicResults.lean
lake env lean checkpoints/pair_count_20261130/PublicPairCount.lean
bash checkpoints/shen_extension/check_capstone.sh --replay   # exits 1: the open goals
```

CI compiles a branch without touching main: `git push origin HEAD:verify/<name>` (results, including Lean errors, appear as public check-run annotations).
On main the full capstone replay runs only when a file it reads changed since its last passing replay ([replay_inputs.py](checkpoints/shen_extension/replay_inputs.py)); run the workflow by hand with `full: true` to force it.

Vendored Apache-2.0 proof: [notice](checkpoints/shen_extension/vendor/seymour/README.md).
