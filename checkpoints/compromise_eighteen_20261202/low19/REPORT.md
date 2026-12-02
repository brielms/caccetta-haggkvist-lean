# Maximum indegree 19 at order 54

We are testing the cases in which a vertex of indegree 19 has zero, one or two neutral vertices with an outgoing edge to one of its eighteen heads. Degree 18 has been proved through order 53. No case is counted as closed here before kernel verification.

## Confined cell unions

For two adjacent zero-return roots the six ordinary cells have sizes `t, 17−t, 18−t, t−2, t+1, 18−t` for `7 ≤ t ≤ 11`. Every arc allowed between cells satisfies the restrictions at both roots. For each union `B` of cells, take `A` to contain all cells in `B` whose full set of possible heads lies within `B`. Include the two roots as singleton cells. For a vertex `u` with a head in `A`, the general neighborhood budget gives

    2 |out(u) ∩ A| + 3 |in(u) ∩ B| + 3·18 + 1 ≤ 3 (|B| − 1[u ∈ B]).

This follows by applying the lower triangle rungs inside the nonempty set of heads of `u` in `A`, of size at most 18. The same calculation applies to one-root cells after splitting returns. [General budget](../../compromise_generic_20261201/cg_NeighbourhoodBudget.lean) and [probe](confined_cuts.py).

For the two-root cases, pick one vertex in the common-head cell and one in the cell of second-root heads neutral to the first. In each cell of size `s`, some member has at most `⌊(s−1)/3⌋` heads inside. Both have at most sixteen possible heads outside their own cell. At sizes 7, 8, and 9 the chosen member must therefore hit all sixteen of those external heads. At sizes 10 and 11 it misses at most one. The witness model tags both selected vertices and enforces the forced arcs. For single-root cases it tags a low-internal-outdegree row vertex and a low-internal-outdegree nonreturning neutral. [Probe](witness_cells.py).

The dedicated durable Colab session is `tri18-low19-descent`. The two batches use [run-cuts.sh](run-cuts.sh) and [run-witness.sh](run-witness.sh), with separate per-case logs, exit markers and integer certificate files in `/content/low19-*`. The cell-union batch was launched with PID 2874. No Lean consequence is claimed yet for the five overlap cases or the three single-root return counts.
