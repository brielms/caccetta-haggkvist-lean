# How many nonedges are linked by two steps?

[AdaptiveDensity](AdaptiveDensity.md) strengthens the lower bound here to more than $5r^2/4$ unordered linked pairs.

Let $D$ be an orientation with no directed triangle. Count a pair of
distinct nonadjacent vertices if one endpoint reaches the other in
two steps. Write $X$ for **both orders** of the counted pairs.
Given nonnegative weights $w$, set $g=\sum_{(i,j)\in X} w_i w_j$.

Suppose some weight is positive and every positive-weight vertex has
outgoing weight at least $r>0$. Then
\[
                r^2(r^2+g)(r^2+2g)<2g^3.                    \tag{1}
\]
In particular the **unordered** pairs have total weight greater than
$328649\,r^2/342702$, about $0.958994\,r^2$. Zero-weight vertices
may be present. They can serve as intermediates in the definition
of $X$.

[GapLiteral](DirectCH/GapLiteral.lean) proves (1) and the resulting
literal cycle tests. For the integer version take all weights one
and use the given minimum outdegree. A graph with too few linked
nonedges must contain a short cycle. One may also upper bound $g$
by the number of all ordered nonedges. The weighted test permits
a separate lower bound on the weighted exits and works on any
nonempty support.

For example, take three independent classes of size $r$ with complete
joins in cyclic order. Add $r$ independent vertices that send to
all three classes. At $r\ge3$ the order is $4r$ and there are
$4r(r-1)$ ordered nonedges, but no nonedge links the endpoints of
a two-step path. Thus (1) detects a cycle even though counting every
nonedge would miss it.

## Proof

Take $0<\alpha<1$ satisfying the [cubic test](PathCubic.md)
$2\alpha^3-7\alpha^2+8\alpha-2\ge0$. We show
\[
                        (1-\alpha)r^2<\alpha g.              \tag{2}
\]
Fix the graph and minimize $g$ over all weights meeting the same
floor $r$. [GapMinimum](DirectCH/GapMinimum.lean) gives a minimizer.
Each weight can be capped at $r$ with no increase in cost and no
loss of feasibility. The feasible set in this box is closed since
we can require total weight at least $r$ and permit any vertex
of weight zero to drop its row constraint.

Use $w$ for the minimizing weights and let $b\ge r$ be the least
outgoing weight among vertices with positive weight. Let $S$ be the
nonempty set of positive-weight vertices attaining $b$.

* For $i\in S$ take the positive-weight successors of $i$.
  The forward cubic result on this set gives a vertex $j$ with
  internal outgoing weight at most $\alpha(b-w_j)$. Its other
  positive-weight exits are nonneighbors of $i$ linked by the path
  through $j$. Thus the row cost $(Xw)_i>(1-\alpha)b$.
  See [GapLinked](DirectCH/GapLinked.lean).
* On the reversal of $D[S]$ the same cubic result and finite
  minimax give a probability $p$ supported on $S$ such that
  $(Ap)_i\le\alpha$ for each $i\in S$, where $A$ is adjacency.
  See [GapPrices](DirectCH/GapPrices.lean).

Consider the direction $v=\alpha w-bp$. It vanishes outside the
positive support, and $Av$ is nonnegative on $S$. For sufficiently
small positive $t$ the weights $w+tv$ still meet the original
floor, since the remaining positive rows have slack.
[GapDirection](DirectCH/GapDirection.lean) uses the symmetry of $X$
to expand the cost along this line. Minimality gives
$v^\top Xw\ge0$, so
\[
            \alpha g\ge b\,p^\top Xw>(1-\alpha)b^2.
\]
This proves (2) on the minimizer and therefore on every feasible
weighting. See [GapFloor](DirectCH/GapFloor.lean).

Take $\alpha=171351/500000$ for the stated numerical bound. To get
(1), substitute $\alpha=r^2/(r^2+g)$. At this value (2) would be an
equality, so the cubic must be negative. Clear the denominator.

## Checks and limitation

The [exact checker](check_linked_gaps.py) covers tight interval
circulants, the cyclic classes above and positive integer weights
on asymmetric graphs. On Colab, (1) also held on 34,950 assignments
to 11,650 prime graphs and on 1,176 seeded examples.

The uniform count passes on the 27-vertex triangle control. Restricting
weight to vertices 1, 10 and 20 detects a triangle. On the seven-vertex
tight circulant, artificially multiplying the exits by $1.001$ still
leaves room in (2). This test alone cannot detect such a small change.
The computations supply no premise of the proofs.

At order $3r$ and constant outdegree $r$, the number of ordered
nonedges is $3r(r-1)$. To settle this case by a universal count it
would suffice to prove $g\ge3r^2$ in every triangle-free orientation
of minimum outdegree $r$. This stronger bound is open here.
