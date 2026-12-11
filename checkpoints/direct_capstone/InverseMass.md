# Literal CH on one invertible binary matrix

[`literal_CH_iff_inverse_mass`](DirectCH/ExactSupport.lean) is an equivalence for the literal conjecture. It reduces the question to a scalar inequality at every cutoff. The inequality itself is open.

Fix $q\ge3$ and $m\ge2q+3$. Take any maximal $q$-free digraph on $m$ vertices with both minimum degrees at least two. Let $A$ be its ordinary binary adjacency. Suppose $A$ is invertible and both
$$
a=A^{-1}\mathbf 1,\qquad b=A^{-\mathsf T}\mathbf 1
$$
are strictly positive. The target is
$$
\boxed{\quad\mathbf 1^{\mathsf T} A^{-1}\mathbf 1 > q.\quad}
$$
The sum is over all entries of the inverse. Intermediate entries of the inverse may have either sign. Only the row and column sums have specified signs.

## Getting the least support

The starting point is fractional total domination. St-Louis, Gendron and Hertz prove its equivalence to CH and obtain a nonsingular adjacency matrix with exact outgoing loads in [*Total Domination and the Caccetta–Häggkvist Conjecture*, Theorems 5 and 6](https://www.gerad.ca/~alainh/Caccetta.pdf). The Lean argument below uses a signed feasibility argument and a rounding step. It also keeps the reverse weights strictly positive and minimizes the cutoff first for the shortcut arguments.

[`UnitLoads.Failure`](DirectCH/UnitLoads.lean) asks for $q\ge2$, a nonempty $q$-free digraph, and positive real weights $w$ with
$$
Aw\ge\mathbf 1,\qquad \sum_i w_i\le q.
$$
A literal counterexample gives such a vector by taking $q=\lceil n/r\rceil$ and $w_i=1/r$. Conversely, multiply $w$ by a constant $s$ so large that every $sw_i>m$. Round each entry up to obtain an integer vector $z$. Total rounding error is at most $m$, so every vertex satisfies
$$
z_i+qz(N^+(i))>\sum_jz_j .
$$
The [integer blowup](DirectCH/Obstructions.lean) turns this into a counterexample to literal CH. This argument includes equality in the original total bound.

Minimize $q$ and then $m$ over all weighted failures. Add arcs until the support is maximal $q$-free. All lower bounds persist. The weighted sum of the incoming loads, with weights $w$, equals the corresponding outgoing sum. At $q=2$ the incoming and outgoing neighborhoods at a vertex are disjoint and miss the vertex itself. All outgoing loads are at least one, so all incoming loads would be less than one. Thus $q\ge3$. The [fractional result through twice the girth](TwoCycleBoundary.md) gives $m\ge2q+3$.

## Why the two balances are exact

The original lower bounds impose no signs on a new vector $z$. Nonetheless **every real vector** satisfying $Az\ge\mathbf 1$ and $\sum z_i\le q$ must be strictly positive. Otherwise the segment from $w$ to $z$ first meets the boundary of the positive orthant at a feasible nonnegative vector. Removing its zero coordinates gives a smaller support. This is [`First.signed_positive`](DirectCH/UnitLoads.lean).

In particular every nonzero direction $c$ with $Ac\ge0$ has strictly positive sum. A direction with nonpositive sum could be followed from $w$ until a coordinate vanishes. Applying this observation to both signs of a kernel vector proves invertibility. Applying it to $A^{-1}e_i$ gives $b_i>0$ at every column of the inverse. Applying it to $w-a$ if nonzero gives $\sum a_i\le\sum w_i$. Therefore $a$ is feasible and strictly positive too. Finally $b^{\mathsf T}Aa$ gives $\sum b_i=\sum a_i=W$.

Both orientations now give first failures. Moving a unit between comparable columns would weakly increase every row at zero total cost, which is impossible. The outgoing and incoming neighborhoods therefore both form antichains. Maximality gives a shortest cycle through every arc $x\to y$. Pick $z\to x$ with $z\not\to y$. The short return from $y$ to $z$ must have length exactly $q-1$.

## Shortcuts and shortest cycles

[Bypass](DirectCH/Bypass.lean) removes a vertex $x$ and adds all shortcuts $u\to v$ through it. A surviving predecessor inherits the outgoing load of $x$, and all other rows retain their exits. A walk of length at most $q$ can use at most one necessary shortcut, since two such uses would already close a short walk at $x$. Hence the new graph is $(q-1)$-free.

Applying minimality of the cutoff gives [`First.price`](DirectCH/LoadGeometry.lean)
$$
a_x<W-q+1\le1,\qquad b_x<W-q+1\le1 .
$$
In particular every row and column has at least two entries.

[`First.pair_cycle`](DirectCH/PairBypass.lean) applies the shortcut twice. Whenever $x\ne y$ and $a_x+a_y\ge W-q+1$, removing both leaves at most $q-1$ total mass. There must now be a closed walk of length at most $q-1$. Lifting the second shortcut gives a closed walk through $y$ of length at most $q$ in the first shortened graph. Lifting the first gives a closed walk through both vertices of length exactly $q+1$ in the original graph. The same holds using $b$ in reverse. In particular both successors of any degree-two row lie together on a shortest cycle. The common parent is outside this cycle, since a shortest cycle has no chord.

At order $2q+3$, [`low_degrees_at_twice_add_three`](DirectCH/ExteriorOrder.lean) forces a degree-two row and a degree-two column in such a least support. The full fractional inequality at that order is also proved when either minimum degree is at least three. The case with low degrees on both sides remains open.

## Arbitrary orders under a rank or packing bound

[BlockCovers](DirectCH/BlockCovers.lean) works directly on the original graph at $q=\lceil n/r\rceil$. If a real matrix $M$ has row sums at least $n/q$, satisfies $M_{ij}\le A_{ij}$ for $i\ne j$ and $qM_{ii}<1$, then it suffices for each nonsingular principal submatrix of $M$ to have order at most $2q+2$. This allows signed entries and overlapping factorizations.

To see this, start with unit vertex weights. On a singular principal support choose a kernel direction with nonpositive sum and at least one negative coordinate. Follow it to the first zero and delete the zero coordinates. All surviving row loads are unchanged and total mass has not increased. The final nonsingular support lies in the proved weighted range. Its weighted witness contradicts the load threshold, using the strict diagonal comparison.

For $M=A$, a nonzero principal determinant has a nonzero permutation term. Its cycles form a packing on the entire principal subset. Thus literal CH holds at arbitrary graph orders if every collection of vertex-disjoint directed cycles covers at most $2q+2$ vertices.
