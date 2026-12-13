# Outgoing arcs on short cycles

**CH(3) remains open.** The [cubic improvement](CubicSeparation.md)
also controls arbitrary loopless digraphs, even when every vertex
lies on a short cycle. In oriented graphs the coefficient on triangle
arcs can be improved further.

Write $O_i$ for the successors of $i$. Let $R_i$ consist of the
$j\in O_i$ with $j\to i$ or $j\to k\to i$ for some $k$.
An arc counts once however many returns it has. For nonnegative
vertex weights of total $W$ write $d_i=w(O_i)$ and $r_i=w(R_i)$.

## Two transfers at the same degree coefficient

For any real $c\ge0$, the following statements are equivalent over
finite nonempty graphs.

* Every 3-free graph of order $n$ satisfies $\delta^+\le c(n-1)$.
* Every loopless digraph, at any nonnegative weights, has a vertex with
  $d_i\le c(W-w_i)+(1-c)r_i$.
* The preceding statement holds for unit weights.
* Every oriented graph, at any nonnegative weights, has a vertex with
  $d_i\le c(W-w_i)+r_i/2$.

The statements specialize back to the degree bound since $r_i=0$
everywhere on 3-free graphs. See [ShortArcBound](DirectCH/ShortArcBound.lean)
and [ShortArcOriented](DirectCH/ShortArcOriented.lean). In particular,
for an absolute $\eta>0$ they hold at $c=b-\eta$, with $b$ the cubic
root between $0.342$ and $0.343$. On an oriented graph of minimum
outdegree $r$ this forces at least
$$
                     2(r-c(n-1))
$$
distinct outgoing arcs on directed triangles **at one vertex**.
This estimate has content when $r>c(n-1)$.

[ShortArcThree](DirectCH/ShortArcThree.lean) proves that at $c=1/3$
the first three statements are equivalent to the literal CH conclusion
for $n\le3r$. In particular it suffices to prove the following
unweighted inequality for one vertex of every loopless digraph:
$$
                3|O_i|+1\le n+2|R_i|.
$$
Equivalently, twice the number of outgoing arcs with no short return
is at most the number of other vertices outside the outgoing row.
The oriented version at the same cutoff is
$6d_i\le 2(W-w_i)+3r_i$.

## Iterating a violation

Normalize the outer prices $w$ to sum to one. Given any 3-free inner
digraph $H$ with probability weights $u$, use the product weights
$w_i u_x$ on pairs $(i,x)$. For arcs from $(i,x)$ to $(j,y)$ use
the following rules.

* If $j\in O_i\setminus R_i$, allow every $x,y$.
* If $j=i$ or $j\in R_i$, require $x\to y$ in $H$.
* For every other $j$, place no arc.

A closed walk of length at most three would project in the outer
graph to repetitions and arcs that all have short returns. Thus
**every** step must be an inner arc, contradicting the choice of $H$.

At inner outgoing mass $s$, the product row has mass
$$
           f_i(s)=d_i-r_i+s(r_i+w_i).
$$
All slopes lie in $[0,1]$. If the proposed bound fails everywhere
then $\epsilon=\min_i(f_i(c)-c)>0$. For $s\le c$ one has
$f_i(s)\ge s+\epsilon$, and for $s\ge c$ one has $f_i(s)>c$.
Start with the one-vertex empty graph and iterate. In finitely many
steps all rows exceed $c$. Rounding the prices upward after scaling
and taking independent copies turns the strict excess into an
ordinary finite degree violation.
[ShortArcProduct](DirectCH/ShortArcProduct.lean) proves the iteration.
The last step uses the probability bound in
[CubicWeighted](DirectCH/CubicWeighted.lean).

## Keeping half of the arcs on triangles

For an oriented outer graph give each vertex two copies of equal
weight $w_i$. Join the copies of the same vertex in both directions.
Between different fibers keep all four lifts of every arc outside
$R_i$. For arcs in $R_i$ keep just the two lifts that change the bit.

Only the within-fiber digons have short returns. A triangle across
three fibers would have to change the bit three times. A triangle
on two fibers would require a digon in the original graph.
At either copy of $i$ the outgoing mass is $2d_i-r_i+w_i$ and
the returning mass is $w_i$. Apply the loopless result to obtain
$$
       2d_i-r_i+w_i\le c(2W-w_i)+(1-c)w_i.
$$
Canceling the copy weight gives the fourth statement. At $c=1/3$
this charges each returning arc only $1/2$, compared with $2/3$
in the general loopless case.

## What this iteration can achieve

For any fixed outer graph the slope bound means that $f_i(s)-s$
is nonincreasing. If every row improves some $s>1/3$, every row
also improves $1/3$. The same construction would then give an
actual CH counterexample. Thus searching for a universal amplifier
by iterating a single outer graph with these rules cannot prove
the sharp bound. The transfer instead permits a direct attack on
the incidence inequality in the presence of triangles.
