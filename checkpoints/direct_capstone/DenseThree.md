# Dense sets and cycles in their complement

Let $D$ be a loopless digraph on $n>0$ vertices with minimum
outdegree at least $r>0$. Write $e(B)$ for the number of arcs
inside a set $B$ of size $b$, and $Q(B)$ for the number of
**ordered** pairs of distinct nonadjacent vertices of $B$.
In a 3-free graph $Q(B)=b(b-1)-2e(B)$.

## The two bounds on the same feedback vertex set

Suppose $n\le3r$. If $B$ meets every directed cycle and every two
distinct vertices of $B$ are adjacent, then $D$ has a directed cycle
of length at most $\lceil n/r\rceil$. In particular a tournament
can serve as $B$ regardless of its size.

More generally, in a 3-free counterexample every feedback vertex
set $B$ must satisfy **both** inequalities
$$
 e(B)>\max\{b^2/12,n^2/84\},\qquad
 qQ(B)\ge \max\{1,b+2r-n\}^2 .
$$
Here $q=6$ always works, and $q=2$ works if $B$ itself is acyclic.
This $q$ is a coefficient, independent of the length cutoff three.
The first bound comes from the [ordered count](RankThree.md).
[DenseThree](DirectCH/DenseThree.lean) proves the joint statement
and the literal cycle theorems. The interval between these two
bounds remains open. In particular the result does not settle all
partitions into two acyclic sets.

## A dense set forces a rim outside it

The following estimates need no acyclicity hypothesis on the
complement. Assume $D$ is 3-free and $B$ is nonempty. Suppose every
member of $B$ has at least $u$ incoming neighbors outside $B$.
One can always use $u=0$. If for an integer $d\ge0$
$$
 qQ(B)< (b+2r+u-n-d)_+^2,
$$
then some $i\in B$ has a **nonempty** set $T_i=O_i\setminus B$
of external successors with
$$
 \delta^+(D[T_i]) >
 d+(|I_i\setminus B|-u)+(|O_i|-r).
$$
Here $O_i,I_i$ denote successors and predecessors. In particular
$T_i$ contains a directed cycle. The two extra terms in
[DenseForce](DirectCH/DenseForce.lean) make it possible to work
with the actual degrees throughout.

[DenseLimits](DirectCH/DenseLimits.lean) gives three applications.

* The inequality forcing $T_i$ is impossible for
  $d=\lfloor171351(r-1)/500000\rfloor$ by the
  [cubic degree bound](PathCubic.md) on $T_i$.
  This is a test of a subset using only its size, missing pairs and
  incoming degrees from the complement.
* If every $T_i$ is free of cycles through length $k+10$,
  $k>0$, the same holds for $d=\lfloor r/k\rfloor$ by the
  [additive ten bound](RadiusGirth.md).
* For a feedback vertex set take $d=0$. If $b\le r$, the complement
  has a sink within that complement. All its at least $r$ successors
  are in $B$, so $b=r$ and one can take $u=1$. If $b>r$ and $n\le3r$,
  the threshold is already at least one. This explains the constant
  one in the joint bound.

## Proof by weighted deletion

For nonnegative weights $w$ let $g_i$ be the weight of the nonneighbors
of $i$ inside $B$, excluding $i$ itself, and $a_i=w(O_i\cap B)$.
Put $Q_w(B)=\sum_{i\in B}w_i g_i$.
[DenseEnergy](DirectCH/DenseEnergy.lean) proves that whenever
$t_i\ge0$ and $h\le g_i+2a_i+t_i$ throughout a nonempty $B$,
$$
                  (h_+)^2\le qQ_w(B)+\sum_{i\in B}t_i^2 .
$$
Choose a vertex $x$ with $a_x\le g_x$ by weighted Seymour
on the current set. This gives $h\le 3g_x+t_x$. On an acyclic
set choose a sink, giving $h\le g_x+t_x$ instead.

Delete $x$. Each remaining row loses at most $2w_x$, because
a vertex cannot be both a successor and a nonneighbor.
The ordered missing mass drops by exactly $2w_xg_x$.
For $c=3$ or $1$ respectively, the scalar inequality
$$
 (h_+)^2\le ((h-2w_x)_+)^2+4cw_xg_x+t_x^2
$$
follows by completing a square. With $q=2c$ this is precisely
the induction step. On the last singleton $h\le t_x$.

To supply the rows, let $W=w(V)$ and suppose all outgoing weights
are at least $L$. For $i\in B$ let $m_i$ be the least internal
outgoing weight in $T_i$, zero if it is empty. The successors of
a minimizing vertex lie in $T_i$, $O_i\cap B$ or the nonneighbors
of $i$, by 3-freeness. Separating the incoming weight and counting
the total mass gives
$$
 w(B)+2L-W\le
 g_i+2a_i+m_i-w(I_i\setminus B)-(w(O_i)-L).
$$
The same inequality for empty $T_i$ follows from $a_i=w(O_i)$.
[DenseCut](DirectCH/DenseCut.lean) also permits subtracting a common
tolerance from the left side and charging only the squares of the
remaining positive errors. Setting all weights to one gives the
forcing result above.
