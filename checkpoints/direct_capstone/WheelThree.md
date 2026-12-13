# Short cycles inside outgoing neighborhoods

Let $D$ be a finite loopless digraph of order $n>0$ and minimum
outdegree at least $r>0$, with $n\le 3r$. Write $O_i$ for the set
of successors of $i$. A **rim** is a directed cycle whose vertices
all belong to one $O_i$. The center $i$ points to every rim vertex.

[WheelThree](DirectCH/WheelThree.lean) proves that $D$ contains a
directed cycle of length at most $\lceil n/r\rceil$ in each of the
following cases. None requires an indegree bound or regularity.

* **No short rim.** For some integer $q>0$ with $2q(q-1)\ge r$,
  no outgoing neighborhood contains a rim of length at most $q+10$.
  Take the least such $q$ to get the shortest test.
* **A common set meeting every rim.** One set of $k$ vertices
  meets every rim, with $k^2<n+2k$.
* **A common set meeting just the short rims.** For an integer
  $q\ge4$ with $q^2\ge r$, one set of $k$ vertices meets every
  rim of length at most $q+10$, where $8k\le q$ and $16k^2\le n$.

Here the set $H$ of size $k$ is removed from the **rim vertices**
in every neighborhood. The test includes centers in $H$. In Lean,
$Hits(D,H,L)$ means the relation induced on $O_i\setminus H$
has no positive closed walk of length at most $L$, for every $i$.
Taking $L=n+10$ tests acyclicity. The conclusions concern cycles
in the original graph. These results leave the general case of
CH(3) open.

For example, if $n=3r$, the third result with
$q=\max(4,\lceil\sqrt r\rceil)$ requires only a single set of
at most $\lfloor\sqrt r/8\rfloor$ hitting the short rims. Conversely,
a 3-free counterexample must retain at least one short rim after
**any** such deletion, and a set hitting all its rims must have
size at least $1+\sqrt{n+1}$.

## A continuous bound

Suppose $D$ is 3-free. Set $\mu=1+3r-n$. Denote the number of arcs
by $m$ and the number of ordered distinct nonedges inside $H$ by $Q$.
For $0\le a\le 1$ assume that every nonempty $S\subseteq O_i\setminus H$
has a vertex with at most $(1-a)|S|$ successors in $S$. Then
[Wheel.Thin.pressure](DirectCH/WheelBound.lean) gives

$$
\begin{aligned}
 2a(n+k)\mu + a^3 Q + 2a(1+a)(m-nr)
 \ \le\ & (1-a)^2 n(n-1-2r)\\
 &+2a(2-a-a^2)rk+a^2(1+a)k(k-1).
\end{aligned}
$$

The literal theorem with a positive margin uses the weaker inequality
obtained by dropping $Q$ and $m-nr$ from the left.

## Where the square in the deletion cost comes from

Write $I_i,E_i$ for the predecessors and distinct nonneighbors of $i$,
and $h_i=|O_i|-r$. Give every endpoint unit weight. As intermediate
weights take $v_j=a$ off $H$ and zero on $H$.

For any $T\subseteq O_i$ put $S=T\setminus H$, and let $B_i(T)$ be
the nonneighbors of $i$ reached by an arc from $T$. If $S$ is nonempty,
take a vertex of small internal load there. By 3-freeness, its other
successors lie among $O_i\setminus S$ and $B_i(T)$. Thus
$$
 r\le(1-a)|S|+|O_i|-|S|+|B_i(T)|,
 \qquad v(T)\le |B_i(T)|+h_i.
$$
The second inequality holds for empty $S$ as well.
[WheelLocal](DirectCH/WheelLocal.lean) proves this comparison.

Set $I_H=\sum_{i\in H}|I_i|$, $E_H=\sum_{i\in H}|E_i|$, and
$M=n(n-1)-2m$. Applying the [mixed path inequality](PathCubic.md)
with these two prices yields
$$
       2a(m-I_H)\le (1+a^2)M-2a^2E_H+a^2Q+2(m-nr).
$$
In the term $I_H-aE_H$ we may use the very same row test, now on
the entire outgoing neighborhood. It gives
$$
 |E_i|\ge ar-a|O_i\cap H|-(1-a)h_i.
$$
Since $|I_i|+|E_i|+|O_i|=n-1$, this implies
$$
 |I_i|-a|E_i|\le(2-a-a^2)r-\mu+a(1+a)|O_i\cap H|-a^2 h_i .
$$
Summing over $H$ counts $(k(k-1)-Q)/2$ internal arcs. Substitution
gives the displayed continuous bound.
[WheelCosts](DirectCH/WheelCosts.lean) contains these two counts.

At $a=1$ the linear term in $rk$ disappears. Sinks in acyclic
induced subgraphs allow this choice and force
$(n+k)\mu\le k(k-1)$. This proves the second case.

For short rims take $a=1-1/q$. The [additive ten bound](RadiusGirth.md)
on each induced $S$ gives the required small internal degree. With
$k=0$ the continuous bound implies
$2q(q-1)\mu\le n-1-2r\le r-1$, proving the first case. For the
third case we may assume $2r\le n$, since the two-cycle bound
already resolves smaller orders. The three terms on the right
are then respectively less than $n$, at most $3n/8$ and at most
$n/8$. Their sum is below $3n/2$, while $a\ge3/4$ and $\mu\ge1$
force the left side to be at least $3n/2$.
