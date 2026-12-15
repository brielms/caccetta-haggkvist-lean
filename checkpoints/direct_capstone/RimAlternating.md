# When vertex discounts need the reserve credit

The [shortfall LP](RimGrowth.md) requires $x(T)\ge f_i(T)$ on every
set of successors of every parent. Here is an infinite family where
the minimum total price is $n/5$. Even the best shared vertex
discounts $0\le x_j\le1$ have quadratic cost before reserves. Two
ways to avoid this loss are to price arcs separately or to keep the
vertex prices and use gap reserves.

The graphs are strongly connected, prime, 3-free and out-regular,
with **$n=3r+4$** and all indegrees between $r-1$ and $r+2$.
They lie just outside the CH(3) test. The argument below is on paper.
[The checker](check_rim_alternating.py) verifies the charges and the
routing by exact arithmetic on Colab.

## Graph

Fix $t\ge1$ and put
$$
       m=3t+2,\qquad n=5m,\qquad r=5t+2 .
$$
Alternate $m$ directed four-cycles $H_i$ and $m$ singletons $L_i$
in the cyclic order $H_0,L_0,H_1,L_1,\ldots$, using indices modulo
$m$. Each block sends to the next $2t+1$ blocks, with one change.
In the last join from $L_i$ to $H_{i+t+1}$ keep only the arcs to
positions 0 and 1. The four-cycle sends $a$ to $a+1$ modulo four.

Each row has $r$ heads. The first two positions in each quartet have
indegree $r$, the other two have $r-1$, and a singleton has $r+2$.
All consecutive joins are complete, giving strong connectivity.
A cycle using a crossing arc must advance at least $2m$ block
positions, exceeding $3(2t+1)$. The internal cycles have length four.

For primeness, an outside vertex has to see all members of a module
in the same way. If the module contains two singletons, it contains
all of them. Indeed the singletons have steps $1,\ldots,t$. Choose
the shorter forward distance between the two. If this exceeds one,
the next singleton after the first distinguishes the pair, so we have
a consecutive pair. Given $L_i,L_{i+1}$, the vertex $L_{i+t+1}$
distinguishes them. All intermediate singletons distinguish $L_i$
from $L_{i+t+1}$. This extends the consecutive interval around the
circle. Every quartet vertex then distinguishes some pair of
singletons, giving the entire graph.

Two distinct quartets send to different intervals of $t+1$
singletons. Any module meeting both must contain at least two
singletons, by the symmetric difference. If a module contains one
singleton $L_j$ and a member of $H_i$, their outgoing singleton
intervals must agree except at $L_j$ to avoid a second singleton.
This requires $j=i$. But position 0 of $H_{i+t+1}$ receives from
$L_i$ and not from $H_i$, forcing a second quartet. Finally, within
one quartet every proper nontrivial subset has a distinguisher in
the directed four-cycle. The entire quartet is distinguished by
the partial incoming join.

## Shared vertex prices

For a graph with equal outdegree $r$ put $g_j=|I_j|-|Z_j|$ and
use $E$ for the ordered gap matrix. Before reserves or missing
square diagonals are credited, the [bill](GraphDiscounts.md) is
$$
                     B(x)=2g^\top x+x^\top E x .
$$
The row of $L_i$ reaches only three gaps through $H_{i+1}$, namely
positions 2 and 3 of $H_{i+t+1}$ and $L_{i+t+1}$.
Thus $x(H_i)\ge1$ for every $i$.

The values of $g$ are $-3,-3,-5,-5$ on a quartet and $+1$ on
a singleton. Each quartet has $t+1$ other quartets wholly nonadjacent
to it. For $a_i=x(H_i)\ge1$ and $a_i a_j\ge1+(a_i-1)+(a_j-1)$,
$$
 B(x)\ge m(t-9)+(2(t+1)-10)\sum_i(a_i-1).
$$
In particular for $t\ge4$ the minimum is **$m(t-9)$**.
Assigning one at position 2 of each quartet and zero elsewhere
attains it. This choice is feasible by the arc construction below,
since it only reduces the remaining demands further. The same
argument gives the exact LP minimum $\sum x_i=m$ for all $t$.

## Arc prices

In the [arc bound](FocusBounds.md) give price zero to just the arc
from each $L_i$ to position 2 of $H_{i+1}$, and one to all other arcs.
Here are disjoint target sets paying the demands at each parent.
It suffices by rotation to use the rows of $H_0$ and $L_0$.
For a group
$$
                 (L_a,H_{a+1})\longrightarrow
                 (H_{a+t+1},L_{a+t+1})
$$
give $L_a$ one of positions 0 and 1, and give the four heads in the
quartet the other four targets.

* A parent in $H_0$ pays its single internal head by the opposite
  position of $H_0$. Use the groups for $0\le a<t$ and pay the
  remaining $L_t$ from the first two positions of $H_{2t+1}$.
* At $L_0$, the three paying heads in $H_1$ use the three gaps
  above. Use the groups for $1\le a<t$. For $L_t$ and positions
  0 and 1 of $H_{t+1}$ use the last group with two heads removed.

Thus all subset tests pass with only $m$ lost arcs. The bill with
all gap prices one is $2m$. We may also set both prices to zero
on a gap missing a two-step walk in either direction. This saves
$20m$ and gives a bill **$-18m$**.

To count this saving, put $q=2t+1$, so $2m=3q+1$. A partial join
creates two unordered gaps per singleton whose reverse distance
$q\cdot2+1$ cannot be covered. At forward distance $2q$ the only
intermediate block is $q$ positions ahead. Each quartet vertex
therefore misses the last two targets in the corresponding quartet,
another eight unordered gaps per index. There are no other losses.
For block distances from $q+1$ to $2q-1$, use the first step
$q-1$ and the remaining distance for the second step. If the second
step is $q$ and the intermediate block is a singleton, use first
step $q$ instead, choosing one of the available quartet vertices.
The internal opposite pairs have both two-step walks. Counting both
orders gives $2(2+8)m=20m$. Even with this saving the shared price
bill without reserves is at least $m(t-29)$ for $t\ge4$.

## A uniform reserve fits almost everywhere

Alternatively keep the shared price $x=1/4$ on all quartet vertices
and zero on the singletons. The retained demands are $3/4$ and one.
Give each ordered gap a reserve $1/5$, except for the three tight
targets in each singleton row, which receive reserve zero.

In the groups above the retained demands can be multiplied by $5/4$:
the singleton sends $5/4$ into the first two positions and the
quartet sends $15/4$ into the remaining capacity. All quartet heads
can use all five targets. The smaller last group still fits.
At a quartet parent the internal head needs only $15/16$, and
the final singleton needs $5/4$ from two targets. At a singleton
parent the first quartet costs exactly three at the original price.
For any other target set that quartet aside as the protected set
in [the reserve rule](DirectCH/PathDiscount.lean). The other groups
use disjoint capacity outside its three targets, also outside the
targets reached by any subset of the protected quartet.

Now $B(x)=m(t-27/4)$. There are $25m(t+1)$ ordered gaps.
At most $6m$ terms in the product of opposite reserves are zero.
Consequently, even ignoring savings from missing square diagonals,
$$
                B(x)-\sum_{ij\in E}s_{ij}s_{ji}
                 \le m(t-27/4)-\frac{25m(t+1)-6m}{25}
                 =-\frac{751}{100}m.
$$
The quadratic cost of sharing a price across many incoming arcs
is fully paid by the opposite reserves on this family. The open
problem is to ensure sufficient reserve credit on a general failure.
