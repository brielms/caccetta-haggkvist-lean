# Five-vertex triangle bound and the coefficient-three endpoint

## Four-vertex endpoint experiment

For a vertex-minimal coefficient-three obstruction write \(\nu=y/s\), \(\rho=1/(3s)\), and \(\delta=3\rho-1\). The four marks have indegree caps \(1-2\rho,\ 1-2\rho+3\delta/4,\ \rho,\ 2/5\), and cumulative masses \(\delta/2,\ 3\delta/4,\ \delta,\ \rho-1/5\). The first share comes from the vertex floor and an OAI-good fibre. The other shares follow from the two restricted Seymour inequalities. The experiment uses these four thresholds throughout. [CDF and fission argument](CdfResults.md)

| Four-vertex test | Certified feasible | Certified infeasible |
|---|---:|---:|
| Minimum outdegree, justified coefficient-three cuts | 1951/5639 | 18808/54361 |
| Exact outdegree, all 130 ordinary and 347 marked cuts strengthened | 1951/5639 | 18808/54361 |

The polynomial witnesses cover the entire interval from \(1/3\) through **1951/5639** in both systems. The uniform minimum-degree dual proves **\(\rho<18808/54361\)** for a genuine minimal coefficient-three obstruction. Its improvement over \(5414/15625=0.346496\) is **0.000512666360**. The first excluded point on the grid of millionths is exactly **0.345984**. The two endpoints are Farey neighbors. Their difference is exactly \(1/306541679\), and every rational strictly between them has denominator at least \(5639+54361=60000\). Thus \(18808/54361\) is exactly the lowest excluded rational above one third of reduced denominator at most 59,999 in each test. For real thresholds the normalized laws range over a compact set and the constraints vary continuously here. The transition is an infimum. Its exact algebraic value remains open. [Integer witnesses and separators](endpoint_bonus_data.json.gz)

### Which cuts transfer

For a nonempty set of clones of mass \(m\) with proper projection on the base graph, the coefficient-three child and the hereditary internal row give boundary at least \(\rho-m/3-1/(3h)\), where \(h=4^k\) is the fibre order. With full projection every base fibre has a predecessor occupied by the set, so its boundary has mass exactly \(1-m\). In particular the entire clone set has boundary zero.

A rooted cut can use the stronger limiting coefficient in either case if its positive-mass source profiles are covered by at most two tagged out-neighborhoods. The tagged seed adds at most \(1/h\) at finite order. The limiting source mass is at most \(2\rho\). The prior endpoint bound gives \(\rho<3/7\), so \(2\rho\le3(1-\rho)/2\), which implies \(1-m\ge\rho-m/3\). The counts by minimum cover size \(0,1,2,3\) are \(18,70,36,6\) ordinary and \(46,191,96,14\) marked. The uniform exclusion uses the stronger coefficient on 124 ordinary and 333 marked rows, with the original expansion bound on every row. The second test also strengthens the six and fourteen remaining rows. [Mask audit](endpoint_bonus.py) · [Uniform minimum-degree model](bonus_minimum.py)

### Exact feasibility to the right of one third

Start from a rational marked law at density \(h_0\) and independently retain each arc with probability \(\rho/h_0\). Four-label probabilities are polynomials of degree at most six. Equalizer, subset and scaled cap rows have degree at most seven. On each interval the replay reconstructs the degree-seven Bernstein coefficients from eight rational evaluations. It checks all 4,387 scalar rows and all 27 reduced matrix blocks coefficient by coefficient. Nonnegative Bernstein basis functions sum to one. The full Gram matrices follow from the conditional outdegree null vectors, which the replay checks separately. The omitted one-root state has coefficient \(1-\rho\). For a two-root block the two omitted states give determinant \(1-\rho\).

The thinned cap for each original mark is at most the required cap throughout the interval. The endpoint cumulative masses dominate the required masses, so portions of eligible marks can be reassigned in increasing cap order. This gives feasible flag moments arbitrarily close to \(1/3\) from above, including their first-order variation. A feasible truncated moment law supplies a test of the relaxation. Realizability on a triangle-free host would be a further condition. [Polynomial replay](bonus_interval.py)

## Finite unconditional five-vertex theorem

For every finite loopless digraph of order \(n>0\) with minimum outdegree at least \(r\),
\[
             171n\le500r \quad\Longrightarrow\quad
             \text{a directed cycle of length at most three}.
\]
Thus every triangle-free oriented graph has \(\delta^+/n<171/500=0.342\). Hladký, Král’ and Norin proved the published threshold \(0.3465\). Xiang reports \(0.3385\) in an order-six preprint using a feedback-arc theorem. The five-vertex certificate here uses rooted subset expansion and conditional squares. [Lean theorem](FiveTriangle.lean) · [HKN](https://arxiv.org/abs/0908.2791) · [Xiang’s certificates](https://github.com/xccElephant/caccetta-haggkvist-f6)

The discovery model has 36,696 ordered five-vertex types, or 457 isomorphism types, of which 317 have five distinct vertices. It includes 27,831 distinct four-root subset cuts, the lower-order cuts, conditional Gram blocks, and the proved CDF variance inequality. Separation at \(171/500\) selects 147 linear terms and 109 rank-one squares. The CDF multiplier is zero. The maximum coefficient averaged over a relabeling orbit is exactly
\[
                  -12722827296118740320527839715/6 .
\]
The search at \(341/1000\) reached its 55-iteration budget. The certified five-vertex result is \(171/500\). [Discovery model](five_flags.py) · [Compact rational certificate](five_best.json.gz)

For the proof, take a smallest counterexample and sample five vertices with replacement. The smaller graphs give boundary at least \(r_0(n-|S|)\) on any nonempty vertex subset at the fixed threshold \(r_0=171/500\). Lean checks that each source contains a tagged vertex and that every possible outward step lands in its target. A conditional square is nonnegative after summing the two independent extensions of a root tuple. Summing the certificate over all ordered samples therefore gives a nonnegative integer. Symmetrization over the 120 permutations gives the same sign, while every orbit has strictly negative sum. The coverage check includes directed-triangle exclusions, orientation, and all collisions. [Subset soundness](FiveCuts.lean) · [Square and induction proof](FiveBound.lean) · [Orbit coverage](FiveOrbit.lean)

There is also a consequence for the first experiment. The fission limit of a minimal endpoint has weighted minimum outdegree tending to \(\rho\). Independent blow-ups realize rational vertex weights as proportions of unweighted vertices, and preserve triangle-freeness. Applying the five-vertex theorem and passing to the limit gives \(\rho\le171/500\) and \(s\ge500/513\). Full coefficient-three CH would require \(s\ge1\).

## Replay

Run `python checkpoints/fisher_ssnc/five_replay.py` from the repository root. The inputs are integers and rationals, and the verification uses NumPy, SciPy, SymPy, CVXPY, and threadpoolctl. The search programs run as plain Python files. `five_export.py` regenerates the Lean integer data and Gram checks. `five_orbits.py` regenerates the orbit catalogue and evaluation shards. The branch CI build runs the five-vertex theorem and guards its axioms against `[propext, Classical.choice, Quot.sound]`. [Exact replay](five_replay.py)
