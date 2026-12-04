# Fisher duals for weighted second neighborhoods

On 2,821 benchmark entries, the exact optimal Seymour and Sullivan margins were all nonnegative. In 493 entries, every losing strategy of Fisher's game failed at least one Seymour column. The directed six-cycle with the extra arc from 5 to 2 already exhibits this incompatibility. The general weighted Sullivan law remains open.

The follow-up establishes substitution closure and several non-tournament classes, gives a smallest obstruction for the two-hop skew family, and audits saturated one-hop equilibria. [Follow-up results and theorem names](Followup.md)

The Nash follow-up proves the four-way weighted CH equivalence and records a smallest obstruction to fractional one-hole Fisher pricing. It also connects weighted Seymour on all oriented graphs to the project’s earlier positive-weight theorem. [Nash, one-hole Sullivan, and NoOutFork](Pivot.md)

The CH homotopy gives a same-vertex semidegree theorem and sharp one-parent extensions. The locally out-tournament results include unrestricted-in-order weighted Sullivan for missing stars. [Theorems, interval certificates and census](Homotopy.md)

## A single missing edge

Take the cyclic tournament on vertices 0 through 4 with steps 1 and 2 modulo 5. Each deletion below starts from that same tournament. The numerator vectors are in vertex order. The last column gives the exact minimum L¹ distance from the displayed Fisher strategy to the entire Seymour optimal face.

| Deleted arc | Selected Fisher strategy | Its Seymour margin | One optimal Seymour strategy | Seymour optimum | Sullivan optimum | Distance |
|---|---|---:|---|---:|---:|---:|
| None | (1,1,1,1,1)/5 | 0 | (1,1,1,1,1)/5 | 0 | 0 | 0 |
| 0 → 1 | (1,1,2,0,2)/6 | 0 | (5,6,7,3,9)/30 | 1/30 | 1/33 | 4/15 |
| 0 → 2 | (1,0,1,0,0)/2 | −1/2 | (1,1,0,1,0)/3 | 0 | 1/24 | 4/3 |

The second deletion removes the only intermediate on some two-step paths and changes which columns are tight. A different Fisher equilibrium on this graph still achieves Seymour feasibility. For 36 nested tournament-deletion sequences, the corresponding counts were as follows. The Fisher strategy at each stage is the basic optimum returned by HiGHS for that stage's skew game.

| Number of deleted edges | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Selected Fisher strategy violates Seymour | 0 | 1 | 3 | 4 | 7 | 7 | 10 | 10 | 11 |
| No Fisher strategy satisfies Seymour | 0 | 0 | 1 | 1 | 1 | 2 | 4 | 4 | 5 |
| Selected Fisher strategy is Seymour-optimal | 36 | 26 | 20 | 17 | 14 | 13 | 11 | 12 | 12 |

## An exact obstruction to the Fisher construction

Write `A[u,z] = 1` for an arc from u to z and let B be the exact two-step matrix. A losing probability vector p satisfies (A − Aᵀ)p ≥ 0, or p(N⁺(z)) ≥ p(N⁻(z)) for every z. This is the sign used in Fisher's proof. [Fisher, *Squaring a tournament* (1996)](https://www.math.ru.nl/OpenGraphProblems/TimV/%5BDavid%20Fisher%5D%20Proof%20for%20tournaments.pdf)

On the directed six-cycle 0 → 1 → 2 → 3 → 4 → 5 → 0, add the arc 5 → 2. The graph is strongly connected and triangle-free. Its Seymour optimum is **1/34**, attained by (4,4,8,7,6,5)/34. Its Sullivan optimum is **5/98**, attained by (15,10,21,15,23,14)/98. The matching opponent vectors are (4,4,5,6,7,8)/34 and (10,15,14,23,15,21)/98.

To test for a common Fisher and Seymour witness, concatenate the columns of Aᵀ − A and B − A. Weight the resulting twelve columns by (5,0,6,1,9,0,0,1,0,0,0,2)/24. Every row then equals −1/24. The row strategy (4,2,6,4,5,3)/24 attains this upper bound. Lean proves the resulting impossibility for every normalized real distribution in `six_no_losing_seymour`. [Fisher.lean](Fisher.lean)

## What the dual support shows

The uniform distribution attains margin zero for both laws on C₄, C₇(1,2), C₁₀(1,2,3), C₁₃(1,…,4) and C₁₆(1,…,5). On the independent blow-up C₄[1,1,2,3], the complete optimal face consists of distributions with mass **1/4 in each block**. There are six extremal optima, one per choice of a representative in each block. They have minimum entropy two bits. The hybrid C₄[1,1,1,C₇(1,2)] has an optimum (7,7,7,1,1,1,1,1,1,1)/28 for both laws. The independent rank audit recovers the complete faces of C₄, C₇(1,2) and C₄[1,1,2,3]. [Named certificates](summary.json) · [Face audit](reductions.json)

Complementary slackness requires every column in the opponent's support to be tight. The selected Seymour row strategy had support containing a slack column in 1,459 entries. Its support failed to out-dominate in 1,610 entries, and in 1,056 it contained a vertex on no cycle of the induced support. These counts concern the selected basic optimum, including graphs that admit other optima.

## Constructive results

For a target z, let S be its first in-neighborhood, B its exact second in-neighborhood, and R the remaining vertices, including z. Let d = p(S) − p(B). Write M(R,S) for the sum of p(u)p(v) over missing pairs with u in R and v in S.

* Every losing density satisfies **p(R)d ≤ M(R,S)** and **max(0,d)² ≤ M(R,S)**. Summing the skew-game inequalities on R cancels all internal arcs. Each missing pair between R and S can contribute to the deficit. The losing strategy (1/2,0,1/2,0) on C₄, with target 1, attains equality in both bounds.
* A losing density supported on a clique certifies both displayed neighborhood laws. On a tournament, one such distribution simultaneously supplies a lower and an upper certificate of zero for each game. In an arbitrary oriented graph with a terminal induced tournament, its losing distribution extends by zero and certifies both laws.
* For independent-twin blow-ups, every split of the quotient mass preserves **each column slack exactly**. For an induced subgraph with a feasible certificate, extension by zero succeeds exactly when every newly added column passes. Paths through new intermediate vertices can improve old slacks. [Lean proofs](Fisher.lean)
* For every q ≥ 2, the assumed pointwise inequality bounds (q − 1) times the outgoing mass by the mass in exact layers 2 through q − 1 plus the incoming mass. On a `QFree` host, the latter incoming set is disjoint from the radius-(q − 1) ball. Adding the root and first layer gives the repository's `SmallRow q D V`. The q = 3 specialization and exact distance-two membership are separate guarded theorems. [SullivanBridge.lean](SullivanBridge.lean)

## Adversarial tests

The main benchmark contains 2,803 distinct labelled graphs in 2,821 entries. Orders are 5 through 16, with C₄ as an additional control. The 2,200 distinct hill-climb proposals include 1,129 triangle-free and 1,071 general-oriented instances. The search favors decreases in the selected Fisher strategy's worst Seymour column and scores rejected proposals too. Zero margins occurred in 1,497 Seymour and 702 Sullivan entries.

| Candidate | Seymour failures | Sullivan failures | Entries tested |
|---|---:|---:|---:|
| Fisher losing strategy | 1,664 | 1,558 | 2,821 |
| Opposite skew-game strategy | 2,755 | 2,778 | 2,821 |
| Uniform distribution | 2,717 | 2,814 | 2,821 |
| Missing edges weighted by skew exact two-hop indicators, α = 1 | 1,471 | 1,489 | 2,821 |
| Same, α = 2 | 1,441 | 1,446 | 2,821 |
| Missing edges weighted by skew two-walk counts, α = 1 | 1,500 | 1,669 | 2,821 |
| Same, α = 2 | 1,623 | 1,698 | 2,821 |
| Row strategy of I + 3Aᵀ | 2,409 | 2,418 | 2,821 |
| Column strategy of I + 3Aᵀ | 2,216 | 1,780 | 2,821 |
| Delete a minimum-outdegree vertex, extend the child optimum by zero | 2,136 | 2,460 | 2,821 |
| Delete a sink of a maximum-outdegree root's out-neighborhood, extend by zero | 1,251 | 1,467 | 1,886 eligible |
| Contract a non-twin nonadjacent pair by union of incidences, split equally | 624 | 815 | 1,417 eligible |

The last experiment checks one eligible pair per graph and excludes contractions creating a digon. Independent-twin splitting preserved both column vectors on every benchmark entry. A separate batch checked 2,200 terminal-tournament hosts. At each of q = 3, 4 and 5, another 2,200 distinct strongly connected q-free inputs passed both the coefficient-wise packing check and the generalized Sullivan LP. The feasibility of the generalized law for all q-free hosts remains open. [Exact replay results](reductions.json)

## Reproduction

Use Python with NumPy, SciPy and SymPy in this directory. Run the two scripts in order.

```sh
python discover.py
python reductions.py
```

The first script encodes each adjacency row as a bit mask with bit j representing a head at j. Each optimum includes integer numerator vectors `p` and `w`. Divide each vector by its own sum. For the recorded payoff matrix M and margin t, replay checks pᵀM ≥ t and Mw ≤ t in exact rational arithmetic, including equality of the two bounds. HiGHS proposes a basis. Large-denominator cases use the active integer equations for exact reconstruction. A negative result for the concatenated game excludes every common strategy. Counts for explicit candidate games use their selected equilibria. [Discovery script](discover.py) · [Certificate archive](duals.jsonl.gz) · [Replay script](reductions.py)
