# Weighted CH, symmetric equilibria, and one-hole Sullivan

For every nonempty induced subgraph, pointwise weighted CH, a feasible minimax dual, the maximizing symmetric Nash value bound, and the support-equalizer value bound are equivalent. The Lean proof works for arbitrary finite real payoff matrices on their induced subgames. The two all-order Sullivan problems studied here are tournaments with one missing edge and oriented graphs with tournament out-neighborhoods. Both passed their exhaustive finite censuses. The proposed adjustments to the one-hole Fisher game have a smallest counterexample on seven vertices. [Four-way theorem](FourWay.lean) · [One-hole results](critical_hole.json) · [NoOutFork results](critical_fork.json)

## Symmetric equilibria and weighted CH

Use A[u,v] = 1 for u → v. Write M[u,v] = 1[u=v] + qA[u,v] − 1. The row load at x is x(u) + q x(N⁺(u)). The column load at p is p(v) + q p(N⁻(v)). They equal one plus the corresponding row or column of M. The following four statements are equivalent when imposed on every nonempty induced subgame.

1. Every probability vector has a row load at most one.
2. Some probability vector has every column load at most one.
3. Every payoff-maximizing symmetric Nash equilibrium of I + qAᵀ has value at most one.
4. Every probability vector whose occupied column loads are equal has common value at most one.

Minimax gives the first equivalence. A dual on every principal submatrix supplies a supported nonpositive column by subtracting a multiple of a submatrix certificate until a coordinate vanishes. This proves the equalizer bound. Conversely, take a smallest induced game where the row statement fails. Its minimax value for M is positive. Every maximizing column strategy there has full support, since deleting a zero coordinate preserves the positive row margins. Complementary slackness makes all column loads of the opposing strategy equal. That strategy is a violating symmetric Nash equilibrium. The proof uses heredity alone. It applies in particular to reversal-closed classes and to the one-sided NoOutFork class. [FourWay.lean](FourWay.lean) · [PrincipalNash.lean](PrincipalNash.lean)

On an arbitrary graph, a maximizing equilibrium of I + qAᵀ with value at most one gives SmallRow q and qδ⁺ ≤ n − 1. Saturation identifies the Seymour and Sullivan column slacks with one minus their loads. For q ≥ 3, every support equalizer for I + qAᵀ on a q-free NoOutFork host has value at most one. The three-cost bounds also hold on triangle-free hosts missing a star or a matching. [Nash.lean](Nash.lean) · [NashClasses.lean](NashClasses.lean) · [NashQClasses.lean](NashQClasses.lean)

| Exact support-equalizer test | Distinct labelled inputs | Values above one, forward / reverse |
|---|---:|---:|
| q = 3, saturated and triangle-free, orders 4–14 | 1,936 | 0 / 0 |
| q = 3, nonsaturated and triangle-free | 2,600 | 0 / 0 |
| q = 4, directed girth greater than four | 2,400 | 0 / 0 |

If a supported load has value v > 1 at every supported vertex, each such vertex has positive incoming mass, since its own mass is at most one. A minimum failing row game also has no sink. For a supported arc i → j this gives q p(i) ≤ v − p(j) < v. Thus the proposed coordinate bound is strict on that minimum host.

The exact-real test sets x = p/v and requires 0 < Σx < 1, x ≥ 0, and each positive coordinate's load equal to one. It covers both maximizing and minimizing equilibria. A directed triangle has no four-cycle and has q = 4 uniform value 5/3. Of the 1,936 saturated inputs, 1,124 have independence number at most two. These are counts in the benchmark. [Exact results](nash_pivot_summary.json) · [Per-graph records](nash_pivot_cases.jsonl.gz) · [Independent graph and weight checks](pivot_replay.json)

## Weighted Seymour in the existing project

The earlier Shen checkpoint already proves weighted Seymour for every oriented graph with strictly positive real weights. The compatibility module adds a small common positive mass to extend the result to weights with zeros. It gives the Fisher track's pointwise and dual Seymour law on every nonempty finite oriented graph, including unrestricted NoOutFork. It also proves directly that every support equalizer of I + A + 2Aᵀ on a triangle-free oriented graph has value at most one. The independent Fisher constructions have their own imports. Weighted Sullivan uses a different matrix, and its all-order bounds for the two classes remain open. [Earlier weighted theorem](../shen_extension/TiedDual.lean) · [Compatibility proof](SeymourCompatibility.lean) · [Pointwise–dual equivalence](Substitution.lean)

## The fractional one-hole game

Let K = A − Aᵀ on the graph with missing pair {a,b}. Give a → b weight θ ∈ [−1,1] and b → a weight −θ. Also test an arbitrary real price φ from each member of B to b, with its negative on the reverse arcs. Here B consists of predecessors u of a for which a is the unique intermediate from u to b after adding a → b. Both choices of the endpoint called b were tested. The skew correction from B to b has rank at most two.

The full real parameter test uses linear arithmetic and support choices. When p(b) > 0, substitute s = θp(b) and t = φp(b). Off-center rows are linear, nonnegative, and tight on positive coordinates. Skew symmetry forces the center row to vanish. When p(b) = 0, the off-center shifts vanish and the center supplies one scalar inequality. Each positive construction was checked in the original inequalities with rational weights. [Lean change of variables](FractionalStar.lean) · [Exact implementation](fractional_hole.py) · [Rational replay](fractional_replay.json)

| Cases | θ gives a feasible Sullivan witness | Either blocker correction gives a feasible witness | Either correction attains the unrestricted optimum |
|---|---:|---:|---:|
| 201 failures of the proper-subtournament recipe | 201 / 201 | 201 / 201 | 0 / 201 |
| Seven-vertex graph with optimum 6/97 | 1 / 1 | 1 / 1 | 0 / 1 |
| All one-hole isomorphism classes through order 8 | 100,660 / 100,708 | 100,662 / 100,708 | Unmeasured |
| Fresh seeded one-hole trials | 5,196 / 5,200 | 5,196 / 5,200 | Unmeasured |

On the 6/97 example, θ = −1/2 and p = (0,0,0,0,1,2,2)/5 give a feasible witness. The unrestricted optimal p is (0,0,9,22,18,16,32)/97. All 202 unrestricted optimal values were checked against both a primal and an opposing rational strategy. [Optimal face records](fractional_hole.jsonl) · [Summary](fractional_summary.json) · [Earlier induced-face comparison](direct_one_hole.json)

**Smallest obstruction to the construction.** Outgoing row masks (20,76,56,81,34,11,53) encode arcs by bit position, numbered from zero. The hole is {0,1}. This is the unique seven-vertex failing isomorphism class for θ. There are 47 further θ failures at eight. The unrestricted Sullivan optimum is **5/312**, attained by (26,170,27,83,147,71,100)/624. Even an unbounded φ on B = {5} fails for this graph. Reversing the hole gives an empty blocker set. An independent checker used the original bilinear equations for all 48 failures and both corrections. All 144 decisions agreed with the linearized method. [Complete census](critical_hole.jsonl.gz) · [Independent exclusions and optimum](pivot_crosscheck.json)

A short certificate strengthens the smallest exclusion. If s is the Sullivan slack vector, then
`(10,75,0,48,54,62,76) · s = 269p₀ − 6` and
`(6,337,70,148,308,0,103) · s = 222p₆ − 20` for every probability vector p.
Feasibility forces p₀ ≥ 6/269 and p₆ ≥ 10/111. The slack at vertex 6 is `s₆ = 2(Kp)₆ − p₀`. Every losing strategy of a skew game has zero payoff on its positive support. Consequently **any** skew correction preserving row 6 misses the entire Sullivan feasible set. The Lean certificate also gives the primal and opposing witnesses for the exact optimum. [SevenHole.lean](SevenHole.lean)

Deleting an arc changes the Seymour payoff by at most two outer products and the Sullivan payoff by at most three. A five-vertex example has a Sullivan 3-by-3 minor of determinant −1. Both weighted laws hold at every order if all missing pairs have endpoints in distinct strong components, since a terminal component is a tournament. [Arc deletion identity](ArcDeletion.lean) · [Rank example](deletion_audit.json) · [Terminal-component proof](TerminalTournament.lean)

## Unrestricted NoOutFork

Every one of the 45,571 isomorphism classes through order seven has a **single** density that is losing in the original Fisher game and satisfies both weighted laws. Exact integer column checks replayed the underlying two-law certificates. There are 43,779 hosts with an in-fork somewhere in the graph. For every losing Fisher density, its positive support on a NoOutFork host has both tournament in-neighborhoods and tournament out-neighborhoods. Weighted in- and out-degrees agree on the support. Comparing their squared moments cancels the repeated-vertex and transitive-triangle terms and equates weighted in-fork and out-fork counts. [Exhaustive common-density records](critical_fork.jsonl.gz) · [Support theorem](ForkSupport.lean) · [Independent support check](support_structure.json)

Using the Fisher strategy in each out-neighborhood as a transition kernel gave a stationary density satisfying both laws on 2,585 of 2,600 inputs. The remaining 15 admit no such stationary density for either law. A single tournament completion also fails in this class. Replace one vertex of a directed four-cycle by a cyclic triangle. The resulting six-vertex NoOutFork graph contains triangles. All 16 completions fail to supply a Fisher witness for either target. Each target forces all four quotient-block masses equal, since its four-cycle slacks sum to zero. Within the triangle its three slacks then force equal masses. The unique density is (1,1,1,3,3,3)/12. At a singleton, the other five vertices have total mass 9/12, which no tournament can divide into two equal integer multiples of 1/12. [Stationary-flow tests](neighborhood_summary.json) · [Exact completion checks](pivot_crosscheck.json)

## Capped order search

All 15 four-cycle blocker cases closed at orders 9, 10, and 11 for the saturated triangle-free Seymour inequality. At eleven the enumerator examined 18,489,838 ordered-by-type profile multisets after choosing the least canonical blocker pair. It visited 22,846,669 nodes and tested 10,942 completed orientations by exact determinants after pruning. The profile totals were independently recomputed by a Python recurrence for all 45 order/type results. The simpler enumerator separately closed all cases at nine and ten. The order-twelve SMT run was capped after nine timeouts. Eleven is the exhaustive computational frontier of this search. The all-order Seymour corollary above gives a separate proof. [Native enumeration](native_fast.jsonl) · [Baseline](native_orders.jsonl) · [Profile audit](pivot_crosscheck.py) · [Partial SMT results](pruned_orders.jsonl)

At minimum order, both Gx = 1 and Gᵀy = 1 must have full-support solutions, where G = A − Missing. Every coordinate is at least one, since dropping a smaller coordinate leaves every retained row strictly positive. A singular G would let a kernel perturbation move one of the positive solutions to the boundary with all rows unchanged. With nonsingular G, determinant signs and Cramer's rule decide both systems. Transferring the mass of a dominated column, finding a uniform dual on a subset, or finding a vertex adjacent to everyone excludes a minimum-order strongly connected counterexample. The cycle-type quotient uses rotations, reversal and permutations of the remaining vertices. [Minimum-order reduction](Followup.md) · [Enumerator source](native_orders.py)
