# Maximum indegree 19 at order 54

We are testing the cases in which a vertex of indegree 19 has zero, one or two neutral vertices with an outgoing edge to one of its eighteen heads. Degree 18 has been proved through order 53. No case is counted as closed here before kernel verification.

## Confined cell unions

For two adjacent zero-return roots the six ordinary cells have sizes `t, 17−t, 18−t, t−2, t+1, 18−t` for `7 ≤ t ≤ 11`. Every arc allowed between cells satisfies the restrictions at both roots. For each union `B` of cells, take `A` to contain all cells in `B` whose full set of possible heads lies within `B`. Include the two roots as singleton cells. For a vertex `u` with a head in `A`, the general neighborhood budget gives

    2 |out(u) ∩ A| + 3 |in(u) ∩ B| + 3·18 + 1 ≤ 3 (|B| − 1[u ∈ B]).

This follows by applying the lower triangle rungs inside the nonempty set of heads of `u` in `A`, of size at most 18. The same calculation applies to one-root cells after splitting returns. [General budget](../../compromise_generic_20261201/cg_NeighbourhoodBudget.lean) and [probe](confined_cuts.py).

For the two-root cases, pick one vertex in the common-head cell and one in the cell of second-root heads neutral to the first. In each cell of size `s`, some member has at most `⌊(s−1)/3⌋` heads inside. Both have at most sixteen possible heads outside their own cell. At sizes 7, 8, and 9 the chosen member must therefore hit all sixteen of those external heads. At sizes 10 and 11 it misses at most one. The witness model tags both selected vertices and enforces the forced arcs. For single-root cases it tags a low-internal-outdegree row vertex and a low-internal-outdegree nonreturning neutral. [Probe](witness_cells.py).

The dedicated durable Colab session is `tri18-low19-descent`. The two batches use [run-cuts.sh](run-cuts.sh) and [run-witness.sh](run-witness.sh), with separate per-case logs, exit markers and integer certificate files in `/content/low19-*`. The cell-union batch was launched with PID 2874. No Lean consequence is claimed yet for the five overlap cases or the three single-root return counts.

## 20:25 UTC checkpoint

All five paired overlaps produced exact three-label linear certificates. In overlap order 7, 8, 9, 10, 11 the integer minima were 99874, 99904, 99910, 99883 and 99824. The full input coefficients and execution logs are preserved in [paired-three.tgz](paired-three.tgz). At each of 0, 1 and 2 returns the single-root model remained feasible, including after selecting two vertices of low internal degree from different cells.

A second derivation handles all five paired cases with one vertex at a time. Distinguish which cells receive at least one head from that vertex. Gate each joint cell budget on the presence of a head, sum weighted directed edge counts once from their sources and once from their targets, and compare with the prescribed populations of all eight cells. The five LPs remained infeasible even with only minimal fully confined unions. They used 14, 13, 13, 14 and 16 candidate gates respectively. Omitting both anchor cells from all unions made each LP feasible. [Source](port_cover.py), [integer Lean emitter](emit_ports.py), [global graph assembly](Zero.lean).

[CellBudget.lean](CellBudget.lean) has passed the durable Lean check. The color conservation argument, graph-to-profile conversion and arithmetic checks for the five overlaps are awaiting complete Lean replay. Once all pass, [Zero.lean](Zero.lean) will imply at most two zero-return maxima. An individual zero-return maximum can coexist with positive-return maxima under this conclusion.

For the positive-return cases, the nonreturning-neutral population has size 15 or 14. Repeated smaller-rung induction gives a peeling order on these vertices. A vertex chosen first sends at least 13 heads into the parents for return count 1, or 12 for count 2. The next probe uses consecutive blocks of the peeling order, including summed losses over each block, together with the second-neighbor floor 15 and the verified row bounds for opposite path sets. [Probe](positive_segments.py) and [driver](run-segments.sh).

## Positive-return path sums

Lean checked [PositiveMass.lean](PositiveMass.lean). Write `P(b)` for the number of directed two-step paths from the root to a nonreturning neutral `b`, and `Q(b)` for the paths back. With one return, some `b` satisfies `P(b)+Q(b) ≥ 21`. With two returns, some `b` satisfies `P(b)+Q(b) ≥ 20`. The underlying bound `nonreturn_mass` holds in every regular triangle-free orientation and keeps the degree and number of returning neutrals free.

Three-label integer certificates improve both bounds to 22 within the computational model. At the conjectured cap 21, the exact minima are 99888 for one return and 99902 for two returns. Each model remained feasible at cap 22. The vertex with large path sum can differ from the vertex with few heads inside the nonreturning class. [Maximum-score probes](run-maxscore.sh) distinguish those choices. Four-label segment and cone tests returned no integer certificate in either positive case. In the two-return case HiGHS and Clarabel reached their run limits.

The single-vertex conservation theorem [PortBalance.lean](PortBalance.lean), the color-free joint-cell budget [PortRow.lean](PortRow.lean), the finite [cell specification](CellSpec.lean) and the three-vertex averaging identity [TripleCount.lean](TripleCount.lean) have passed Lean. The five smaller one-vertex duals are preserved under [ports](ports). The five overlap certificates and the [combined graph proof](Zero.lean) passed Lean with their final axiom guards. At most two maximum-indegree vertices have zero returns. At least three vertices attain the maximum, so some maximum has one or two returns. [Lean receipt](zero-replay.log)


The [path-count identity](PathIncomeLaw.lean) applies to arbitrary outdegree $d$ and order $3d-e$. At order $3d$, if a maximum has indegree $d+1$ and at most two returning neutral vertices, some nonreturning neutral vertex $b$ lies at the other end of at least $d+4$ directed two-step paths, summing both directions between the maximum and $b$. This gives 22 paths at degree 18. The identity assumes neither a numerical path certificate nor a fixed order. The remaining step is to exclude a graph with this positive-return maximum.

The final two degree-specific LP jobs were interrupted after running for over 18 minutes against a requested four-minute solver limit. Neither gave a solver result. All completed logs and certificates, the interrupted logs, and the saturated path-count input script are in the [archived search receipts](search-receipts.tgz), SHA-256 `45f022f108b166cf7f988e73a3952f1e7fef4b36427a60e78abbea79ad46f585`. The durable session `tri18-low19-descent` was released after the archive digest matched the downloaded copy. The verified bounds above use the separate Lean replay.
