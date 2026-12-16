# A density restriction for the stationary level approach

[The level test](StationaryLevel.md) is strictly weaker than Target C and
works on the individual four-periodic controls. Here is a counterexample
to its extension to **all** strongly connected 3-free out-regular graphs.
Even primeness can be imposed. The construction is far outside $n\le3r$.
It does not refute the restricted premise of `literal_CH3_of_stationary_level`.

This is a paper argument with a [rational certificate](check_level_limits.py).
The script verifies the block equations, all level sums and the error
bounds. It does not instantiate the full graph. The argument in this
file has not been formalized in Lean.

## Two different failures

For a positive stationary vector $p$, sorted in decreasing order, let
a level mean a nonempty prefix ending at a tie boundary. The score of
a set is the sum of
$f(i)=d^-(i)+|N^{++}(i)|-2r$ over its vertices. Scaling $p$ by a
positive constant changes no levels.

Use the four-periodic construction on $12t+4$ slots with external
steps $1,\ldots,4t+1$. For a size vector $z$ put $x=t\sum z_i$,
$r=x+\max z_i$ and $d_i=r-x-z_{i+1}$. Use an internal interval
circulant of degree $d_i$ in each slot of type $i$. Both inputs
satisfy $3d_i<z_i$. As in [PeriodFour](PeriodFour.md), they are
strongly connected, 3-free and $r$-out-regular. Each type has
surplus $f_i=\sum z_j-z_i-3z_{i+1}$. The checker computes positive
stationary values $h_i$ with $(r-d_i)h_i=x\bar h+z_{i-1}h_{i-1}$,
where $\bar h$ is their size-weighted mean.

| graph | $t$ | sizes | order | outdegree | useful failure |
|---|---:|---|---:|---:|---|
| $A$ | 298 | $8,7,6,7$ | 25,060 | 8,352 | whole graph has negative score |
| $B$ | 1 | $8,10,8,11$ | 148 | 48 | highest level has negative score |

Blow up each vertex of $B$ into 174 independent twins, replacing
each arc by a complete directed join. Call the result $B'$. The
degree of both graphs is now $R=8352$. A uniform independent
blowup scales each indegree, outdegree and second outdegree by the
blowup factor and preserves the stationary values per clone, up to
normalization. Thus each level score scales by its square.

## Ordering the components

Normalize each component’s maximum stationary value to one.
Start with $B'$. Its highest level is type zero, with score
$-32\cdot174^2$. Between this level and its next level insert
30 groups of copies of $A$. In group $j$, multiply the stationary
values by $(1900-j)/1900$. The small relative spread of the weights
on $A$ makes the 30 ranges strictly disjoint and puts them in the
required interval. They are checked as fractions.

Let $q<0$ be the total score of the levels already inserted and
$P>0$ the sum of all positive contributions in one copy of $A$.
Take $\lfloor-9q/(10P)\rfloor$ copies for the next group. The
running total stays strictly negative even if every positive
contribution in the group comes first. Each completed group makes
the total more negative. After group 30 even the sum of all
remaining positive contributions of $B'$ cannot erase this deficit.

There are 3,168 copies of $A$. Independently sorting the 124 exact
levels gives largest prefix sum $-98892$.

## Connecting the graph without changing the stationary values

Blow up every vertex into $K=10^8$ independent twins. Each previously
computed score is now multiplied by $K^2$.

In each component fix one old arc $u\to v$ with $u$ of highest
stationary value. Select one clone of $v$ as its receiving vertex.
For each copy in group $j$ make the following directed changes.

* From 1,900 distinct clones of its $u$, redirect their arcs to
  the copy’s receiving vertex to the receiving vertex of $B'$.
* From $1900-j$ clones of the $u$ of $B'$, redirect their arcs to
  the receiving vertex of $B'$ to the receiving vertex of the copy.
  Use distinct tails across all copies.

There are enough unused clones. Each receiving vertex loses and
gains exactly the same incoming stationary mass because
$1900\cdot(1900-j)/1900=1900-j$. Outdegrees stay fixed at $KR$.
The stationary vector therefore stays unchanged, including all ties.

Inside each component all original connections can still be followed
using unmarked intermediate clones. To connect any two prescribed
clones, choose a base walk of length at least two and avoid the
receiving and sending clones at intermediate steps. The new arcs
connect the components in both directions. No new arc ends at a tail
of another new arc. A closed walk crossing components must use at
least two new arcs, and at length at most three these would have to
be consecutive. This proves strong connectivity and 3-freeness.

Let $M$ be the number of redirected arcs and $D$ the largest indegree
before the $K$-fold blowup. The increase in **any** set’s score is at
most
$$
 M(2+K(R+D)).
$$
Indegree gains total at most $M$. Deleting a direct arc can reveal
at most one second neighbor at that tail. Every other new second
neighbor requires a two-step path using a new arc. Such an arc gives
at most $KR$ paths as first step and at most $KD$ as last step,
since its tail has unchanged indegree. The certificate verifies that
this bound is strictly less than $98892 K^2$.

The resulting graph has order $7,941,583,200,000,000$ and degree
$835,200,000,000$. Its stationary law is unique and all levels have
strictly negative score. By `StationaryLevel.iff_transform` this rules
out **every** nonnegative nonzero monotone transform of that law on
this graph.

## Optional prime extension

For any strong 3-free $r$-out-regular graph with $r>0$, replace each
vertex by a cyclic interval graph of order $s=3k+1$ and degree
$k\ge1$. Replace each arc by the complete directed join **minus**
the equal-index matching. The new outdegree is $(s-1)r+k$.
A closed walk of length at most three either stays in one fiber or
projects to such a walk after removing internal moves. Strong
connectivity follows from the internal cycles and the nonempty joins.

To see primeness, a set of at least two vertices inside one fiber is
distinguished by a vertex of a successor fiber matching exactly one
of their indices. If a module meets two fibers it must contain every
fiber it meets in full. Otherwise, across a partial fiber there are
internal arcs in both directions between its two parts by strong
connectivity. With respect to a fixed module vertex in the other
fiber, one direction is impossible by orientation of the base graph.
An outside vertex witnessing that internal direction distinguishes
the two module vertices. Finally, the deleted matching forces a
module containing an entire fiber to contain every successor fiber,
and hence the whole graph.

The stationary value at an old vertex is repeated on all its copies,
up to global normalization. The new indegree is $(s-1)d^-(i)+k$.
There are $k$ internal second neighbors, one omitted matching vertex
per successor, and all $s$ copies of each old second neighbor. Each
omitted matching vertex is reached via an internal step, and any two
external steps can use an intermediate index different from both
endpoint indices. Consequently the new per-vertex score is
$$
 s f(i)+3r-d^-(i).
$$
A level of old score $B$ lifts to a level of score at most
$s^2 B+3srn$. The checker verifies strict negativity on the example
above at $k=10^8$. This calculation also shows how to preserve the
CH density in the other direction. Any hypothetical strong regular
failure of order $n\le3r$ would lift to a prime regular failure with
$3r'-n'\ge3k-n$, arbitrarily large as $k$ grows.

## What the example cannot do at the CH threshold

In an oriented graph with $n\le3r$ and minimum outdegree $r$ every
set $S$ of size $a\le n/2$ sends at least
$$
 ar-\binom a2 \ge ar/4
$$
arcs outside. Indeed at most one orientation of each internal pair
is allowed. By contrast each copy of $A$ in the connected example
has only 1,900 outgoing arcs to the rest of the graph. The checker
verifies the strict violation of this cut bound. Thus an argument
for the remaining level inequality can use a quantitative constraint
that the construction necessarily violates. A proof dropping both
density and cut expansion cannot establish the general level claim.
