# A growing number of disjoint cycles in outgoing neighborhoods

**Update.** The [fourth-root bound](RimGrowth.md) improves the order
requirement to $57\,600\,k^4b^4\le n$ for $b\ge16$ and $nk<2^b$.

Let $D$ be loopless on $n>0$ vertices, with minimum outdegree at
least $r>0$ and $n\le 3r$. A rim is a directed cycle contained in
some outgoing neighborhood. In a packing the vertex sets of the
cycles are disjoint. Centers may coincide or lie on other cycles.

**Theorem.** For any positive integers $k,b$ with
$$
 nk < 2^b,\qquad 4\,000\,000\,k^8 b^4 \le n,
$$
either $D$ has a directed cycle of length at most $\lceil n/r\rceil$
or it contains at least $k$ disjoint rims.
See [WheelPack](DirectCH/WheelPack.lean), in particular
`literal_CH3_of_few_disjoint_rims`.

Thus along any sequence of counterexamples of increasing order the
packing number grows at least as $\Omega(n^{1/8}/\sqrt{\log n})$.
For example take $b=\lceil 2\log_2(n+1)\rceil$ and the integer part of
$(n/(4\,000\,000\,b^4))^{1/8}$ for $k$ once this is positive.
The asymptotic statement here is a consequence of the finite Lean
theorem. For small orders the [two-rim theorem](WheelThree.md#pairwise-intersection-is-enough)
is stronger. CH(3) remains open when there are many disjoint rims.

## Why many cycles in one neighborhood suffice

Suppose $D$ is 3-free and has no packing of $k$ rims. Write $O_i,I_i,E_i$
for successors, predecessors and distinct nonneighbors. Set $d=kb$.
Every nonempty $T\subseteq O_i$ contains a vertex with at most $d$
successors in $T$. Otherwise color all vertices independently with
$k$ equally likely colors. The probability that any vertex of $T$
misses any color among its successors in $T$ is at most
$$
 nk(1-1/k)^d \le nk\,2^{-b}<1.
$$
In a successful coloring, each color occurs in $T$ and its class in
$T$ has no sink, yielding $k$ disjoint rims.
[WheelColor](DirectCH/WheelColor.lean) counts the colorings directly.

## Where a price reduction is necessary

For $T\subseteq O_i$ put $B_i(T)=O(T)\cap E_i$ and
$$
 f_i(T)=r+|T|-|O_i|-|B_i(T)|.
$$
All outgoing neighbors of any $x\in T$ belong to $O_i\cup B_i(T)$
by 3-freeness. Thus $x$ has at least $f_i(T)$ successors in $T$.
In particular $f_i(T)\le d$. Taking $T=O_i$ gives $|E_i|\ge r-d$,
so $|I_i|\le r+d$. Summing indegrees gives at most $nd/L$ vertices
with $|I_i|+L<r$, for any $L>0$.

Call $T$ deficient if some $f_i(T)>0$. Such a set contains a rim.
It also has small diameter in the following sense, proved in
[WheelCover](DirectCH/WheelCover.lean). For $x,y\in T$,
$$
 |O_x\setminus O_y|=|O_x\cup O_y|-|O_y|
 \le |O_i|+|B_i(T)|-r < |T|.
$$

## Bounding the union of deficient sets

Let $U$ contain all vertices of deficient sets of size at most $L$.
[WheelRegion](DirectCH/WheelRegion.lean) allows the choice
$$
 |U|\le k(60L+2d)+nd/L.
$$
Take a maximal disjoint family of deficient sets of size at most $L$.
It has fewer than $k$ members. Every deficient set of size at most $L$
intersects a member. Group the sets by a member they intersect, then
set aside the low-indegree vertices counted above. In a group any two remaining vertices
$i,y$ satisfy $|O_i\setminus O_y|\le 3L$ by a chain of three comparisons.

Here is the count in [WheelBall](DirectCH/WheelBall.lean).
Suppose a group $P$ has pairwise differences bounded by $a$ and
$|I_i|+a\ge r$ throughout. For any $i\in P$, each vertex in
$P\cap O_i$ sees all but at most $a$ members of that intersection.
Orientation implies $|P\cap O_i|\le 2a$. By averaging, choose $i$
with $|I_i\cap P|\le 2a$ as well.

Put $Y=E_i\cap P$. Every $y\in Y$ misses at most $a$ members of
$O_i$. By orientation at most $2a$ vertices of $O_i$ send to more
than half of $Y$. Delete those vertices from $O_i$. If $O_i$ is now empty
then $n\le 3r\le 6a$. Otherwise some remaining vertex has at most
$d$ successors among the remaining vertices. Its successors all
belong to $O_i\cup E_i$, so
$$
 r\le d+2a+|E_i|-|Y|/2,\qquad |E_i|\le r+a-1.
$$
Including $i$ and the two small intersections gives the convenient
bound $|P|\le20a+2d$. Use $a=3L$ for each group.

## The three prices

For $d\le l\le L$ take the union $H$ of a maximal disjoint family of
deficient sets of size at most $l$. Then $|H|\le kl$. Give vertex $j$
intermediate price $1-x_j$, with
$$
 x_j=\begin{cases}
 1&j\in H,\\
 d/l&j\in U\setminus H,\\
 d/L&\text{otherwise}.
 \end{cases}
$$
To check a row, first discard the vertices of price zero in $H$.
The remaining set $S$ reaches no more gaps than the original set.
If deficient it has size greater than $l$ and either lies in $U$ or
has size greater than $L$. In either case $x(S)\ge d\ge f_i(S)$.
Thus the row hypothesis in the [mixed path inequality](PathCubic.md)
holds with allowance $|O_i|-r$.

Put $X=\sum_j x_j$. Expanding that inequality and using $n\le3r$
and the minimum degree gives
$$
 2n\le 2\sum_j x_j(|I_j|-|E_j|)+\sum_j x_j x(E_j)
 \le 4dX+X^2 .
$$
On the other hand,
$$
 X\le kl+\big(k(60L+2d)+nd/L\big)d/l+nd/L.
$$
These bounds are [WheelLoss](DirectCH/WheelLoss.lean) and
[WheelScale](DirectCH/WheelScale.lean). With $s=\lfloor\sqrt n\rfloor$,
take $l=800kd^2$ and $L=4ds$. The hypothesis gives $s\ge2000k^2d^2$.
The three terms in the upper bound are at most $2s/5$, $8s/25$ and
$11s/40$, respectively. Hence $X\le s$ and $4d<s$, contradicting
$2n\le 4dX+X^2$.
