# Fisher follow-up on weighted second neighborhoods

The two-hop skew family has a smallest triangle-free obstruction of order six. Tournament-completion mixtures recover 492 of 493 Seymour failures of the original Fisher game, and 490 of 493 for the Sullivan target on those same inputs. On the 1,936 distinct saturated graphs tested at orders 4–14, every maximizing symmetric equilibrium of the Seymour cost matrix supplied a witness. The Lean results below prove substitution closure and several unconditional non-tournament classes.

## Two-hop skew games

Let A[u,z] = 1 for an arc from u to z, and let B = N₂ indicate exact directed distance two. We tested $K=(B-B^T)+a(A-A^T)+b(A^2-(A^2)^T)$. Each failure count below means that **every equilibrium** violates the indicated target. We checked the intersection of the equilibrium face with the target inequalities, using integer primal and dual LP certificates. The subset of 493 is always the original Fisher–Seymour failure set. [Full parameter grid](skew_summary.json) · [Per-entry outcomes](skew_cases.jsonl.gz)

| Equilibrium | (a,b) | Seymour failures / 2,821 | Sullivan failures / 2,821 | Seymour failures / 493 | Sullivan failures / 493 |
|---|---|---:|---:|---:|---:|
| Kᵀp ≥ 0 | (1,0) | 2,593 | 2,690 | 441 | 487 |
| Kᵀp ≥ 0 | (1/2,0) | 2,627 | 2,664 | 477 | 489 |
| Kᵀp ≥ 0 | (1,1) | 2,774 | 2,784 | 492 | 493 |
| Kp ≥ 0 | (1,0) | 240 | 459 | 176 | 238 |

The last sign agrees with the first-pass Fisher convention for the one-hop summand. At this sign and (1,0), the selected solver equilibrium failed Seymour 2,042 times. Allowing any equilibrium reduced that count to 240.

For the requested sign, adjacency row masks **[2,36,40,17,1,24]** encode a six-vertex triangle-free graph. Bit j of row i means i → j. The exact nonlinear-real queries for the existence of a, b, p subject to the game and target constraints both returned UNSAT, with Seymour and Sullivan tested separately. For minimality, a sink supplies a point mass at (a,b) = (−1,−1). Every remaining triangle-free oriented graph has a shortest induced directed cycle of length at least four. Through order five there is one rooted case at order four and ten at order five after rotation of the marked cycle. All have explicit witnesses. This proves minimality in vertex count for each target. [Small-order certificates](small_skew.jsonl.gz) · [Exact queries](exact_search.py)

## Tournament-completion hull

A feasible mixture satisfies all target columns. An optimal mixture attains the unrestricted LP optimum. Selected membership asks whether the particular stored optimal vector belongs to the hull. The recorded unknowns are solver timeouts or column-generation limits. [Membership outcomes](hull_summary.json) · [Mixtures and separators](hull_cases.jsonl.gz)

| Question on the 493 inputs | Yes | No | Unknown |
|---|---:|---:|---:|
| Seymour feasible | 492 | 1 | 0 |
| Seymour optimal | 182 | 191 | 120 |
| Selected Seymour optimum | 122 | 211 | 160 |
| Sullivan feasible | 490 | 3 | 0 |
| Sullivan optimal | 191 | 232 | 70 |
| Selected Sullivan optimum | 173 | 235 | 85 |

The 256 completions of C₆ + (5→2) collectively contain both stored optima in their convex hull. On C₅(1,2) with 0→2 deleted, the hull contains the stored Seymour optimum and a feasible Sullivan point, and excludes every Sullivan optimum. With 0→1 deleted, the hull contains feasible points for both and misses both optimal faces.

* **Three missing edges suffice for failure of the Seymour hull.** The graph with rows [60,17,56,34,40,64,30] has unrestricted Seymour optimum 1/15, attained at (0,4,0,3,2,4,2)/15. The column separator (1,0,0,0,0,0,4)/5 has negative payoff on all eight completions, ranging from −1/15 to −1/45. Its unrestricted Sullivan optimum is 2/23. We replayed all positive mixtures and enumerated every completion in each of the four full-hull exclusions. [Independent replay and exact separating LPs](followup_audit.json)
* **One missing edge suffices for failure of the Sullivan hull.** The graph [58,80,99,54,68,18,9] is missing the pair {5,6}. The first completion's Fisher point has slacks (−2/9,0) at targets (5,6), and the second has (1,−1/3). Every mixture fails. The unrestricted Sullivan optimum is 6/97, attained by (0,0,9,22,18,16,32)/97. The full hull failed on 95 of 2,600 random one-hole inputs. On a separate batch, adding both endpoint point masses to the completion hull still failed in 58 of 2,200 cases. [One-hole certificates](star_sweep.json) · [Four-strategy separator](matching_stress.json)
* Orienting each missing edge by skew exact-two-hop dominance gave 120 Seymour and 6 Sullivan successes among 493. Using the skew two-walk count gave 180 and 6. Reversing those rules gave 109 and 3, or 87 and 0, respectively. Label order broke ties. [Completion rules](completion_hulls.py)

A tournament has a unique normalized Fisher equilibrium. For two equilibria their mean is positive throughout the union of their supports. Skew symmetry and complementary slackness put both restrictions in the kernel of the same principal matrix. Every even principal minor is nonzero, since modulo two the matrix has zero diagonal and ones off the diagonal and is invertible in even dimension. The kernel on the support therefore has dimension one.

## Saturation, costs and equilibria

In the repository's `QFree D V 3` and `Sat 3 D V`, exact second neighbors are precisely the missing neighbors. Thus B = J − I − A − Aᵀ. With C = I + A + 2Aᵀ and D₃ = I + 3Aᵀ, the two slack vectors at a density p are **1** − Cp and **1** − D₃p. Both LPs passed on all 99 archived saturated graphs of order at most 14, and on all 1,860 separately generated saturated graphs. The sets overlap on 23 labelled graphs. A complete counterexample search over graph orientations and real weights returned UNSAT at every order 1–8 for the Seymour inequality. The four-cycle minimum-order search additionally returned UNSAT at order 9. Together these exclude every counterexample through order 9. Orders 10–14 timed out. [Four-cycle search outcomes](cycle_orders.jsonl) [Saturation identities in Lean](Saturation.lean) · [Order-by-order results](orders.jsonl) · [Sample LPs](skew_summary.json)

The two costs have the same quadratic form, $E(p)=\sum_i p_i^2+3\sum_{i\to j}p_i p_j$. Of the 99 archived graphs, 63 had a common optimal strategy for the two LPs. The selected small-row optimum violated Seymour on 36. The selected Seymour optimum violated small-row on 25.

* **Energy minimization.** On an adjacent pair with both masses positive, holding their sum fixed makes E strictly concave along the transfer, so a minimum has independent support. On an independent support the minimum is uniform, with energy the reciprocal of its size. Thus all global minimizers are uniform on maximum independent sets. On C₄, either minimizer puts half its mass on opposite vertices and has worst Seymour load 3/2. The uniform four-vertex distribution has load 1 everywhere. Only 1 of the 99 graphs admitted any feasible energy minimizer. A selected minimax strategy of the symmetrized cost was feasible on 5 of 99.
* **Payoff-maximizing symmetric Nash equilibrium of the original C.** Such a p satisfies Cp ≤ $v\mathbf{1}$, with equality at every positive coordinate. All 1,936 distinct graphs admitted a feasible equilibrium. A separate exact feasibility search for v > 1 excluded **every** violating equilibrium on each of those graphs. If players minimize C as a cost, 73 of the 99 archived graphs have no feasible symmetric equilibrium and 26 do. [Rational Nash points](sat_nash.jsonl.gz) · [All-equilibria exclusions](nash_bad.jsonl.gz)
* **Support criterion.** At a maximizing equilibrium, Cp ≤ **1** iff some supported vertex has incoming mass at most its missing mass. Indeed, $(Cp)_i=1+p(N^-(i))-p(\mathrm{missing}(i))$, and every support coordinate equals v. If an equilibrium violated the bound, reversing its induced support would give outgoing mass strictly exceeding missing mass at every vertex. Triangle-safe additions preserve these strict inequalities and give a saturated obstruction on the same support. This reduces the universal Nash question to the saturated Seymour question on supports. [Lean support criterion](Saturation.lean)

For the strengthened bounded searches, let G = A − Missing. At minimum counterexample order, maximize t subject to Gw ≥ $t\mathbf{1}$ on the simplex. The optimum is positive. Any feasible positive-margin distribution has full support, since removing zero coordinates preserves the strict inequalities on that support. At an extreme optimum all rows bind. Complementary slackness gives Gᵀp = $t\mathbf{1}$ for an optimal opponent, also of full support by the same argument after reversal. Rescale to make both right-hand sides one. Every coordinate is then at least one, since deleting a coordinate of mass less than one would preserve every remaining strict row. The graph can be saturated on the same vertex set. A missing pair and two length-two paths between its endpoints then give an induced four-cycle. Summing the four tight rows on that cycle requires an exterior vertex receiving more arcs from the cycle than its number of missing adjacencies there. The reversed equalities require an exterior vertex of the opposite type. These two vertices are distinct by triangle-freeness. [Minimum-order search](critical_orders.py) · [Four-cycle search](cycle_orders.py)

## Verified non-tournament classes

Write `Law A c` for the pointwise inequality $(1+c)w(N^+)\leq w(N^{++})+c\,w(N^-)$. The values c = 0, 1 give the two requested laws.

| Lean theorem | Scope and construction |
|---|---|
| `law_substitution` | Every nonempty block may have its own internal digraph. Multiply quotient and conditional block densities. At target (i,z), the new slack is the quotient slack at i plus $p_i$ times the internal slack at z. Iteration gives arbitrary finite substitution trees. [Substitution.lean](Substitution.lean) |
| `law_of_permutation`, `law_circleArc` | Directed cycles of length at least three and every finite induced unit-circle digraph with clockwise distances strictly below a radius r ≤ 1/2 satisfy both laws. This covers $C_{q+1}$ for q ≥ 2, S¹(1/3), and their finite recursive substitutions. [Substitution.lean](Substitution.lean) · [Circle.lean](Circle.lean) |
| `weighted_seymour_missing_star` | All missing pairs may share a center, with arbitrarily many spokes. A safe orientation of every spoke makes Fisher's cut bound certify weighted Seymour in the original graph. This gives a formal Fisher-based proof for the weighted star class proved by Ghazal. [SafeCompletion.lean](SafeCompletion.lean) · [Ghazal](https://doi.org/10.1002/jgt.20634) |
| `law_of_triangleFree_missing_star`, `law_of_triangleFree_missing_matching` | Triangle-free graphs missing a star have a sink. With maximum missing degree one, minimum-outdegree vertices form a terminal induced subgraph. Every successor there beats every other successor of its predecessor. Both laws follow. [SafeCompletion.lean](SafeCompletion.lean) · [NearMatching.lean](NearMatching.lean) |
| `law_of_dominated_head`, `law_of_noOutFork_three` | When each nonempty out-neighborhood has a vertex beaten by every other member, a stationary density on successor orbits certifies both duals. Every triangle-free `NoOutFork` host has this property. The class permits triangles whenever the local dominated-head hypothesis holds. [LocalHeads.lean](LocalHeads.lean) |

In 2,600 distinct triangle-free matching deletions, the minimum-degree construction returned 2,081 sinks and 519 terminal four-cycles. All 2,600 witnesses passed both column inequalities. [Matching stress results](matching_stress.json)

On 2,200 mutated locally out-tournament inputs, each target had an admissible equilibrium of the original Fisher game. The triangle-free theorem applies to CH hosts. Unrestricted `NoOutFork` and unrestricted weighted Sullivan for tournaments minus one edge remain open in this track. Completion-hull counterexamples exclude candidate constructions for those laws. [Local tests](local_rules.json) · [Substitution and near-tournament stress tests](class_stress.json)

## Reproduction

The original `duals.jsonl.gz` supplies the labelled benchmark. Run the following from this directory with Python, NumPy, SciPy, SymPy and `z3-solver`. HiGHS proposes LP bases, checked with integer or rational arithmetic. Bounded real-arithmetic searches preserve unknown outcomes. Wall-clock solver limits can affect which hard cases return unknown.

```sh
python skew_followup.py
python completion_hulls.py
python exact_search.py
python exact_search.py parameters
python small_skew.py
python critical_orders.py
python cycle_orders.py
python local_rules.py
python star_sweep.py
python matching_stress.py
python followup_audit.py
python nash_bad.py
```
