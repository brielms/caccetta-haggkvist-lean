# Closing the fractional inequality at order $2q+1$

[Exterior search](DirectCH/CycleExterior.lean) · [Critical balances and certificate](DirectCH/BoundaryCertificate.lean) · [Counting chains](DirectCH/BoundaryChains.lean) · [Literal and extremal consequences](DirectCH/SharpTwo.lean)

**Theorem.** For $q\ge3$ and $2\le m\le 2q+1$, every fractional matrix supported on a $q$-free digraph on $m$ vertices satisfies the fractional matrix inequality. In particular the [weighted degree product](PairedCuts.md) holds throughout this range.

The [previous order bound](CycleExterior.md) leaves the boundary $m=2q+1$. Suppose this is the first failure. Pass to a maximal critical obstruction without changing the order. Every arc lies on a cycle of length $q+1$, and no two outgoing neighborhoods are comparable by inclusion. The incoming neighborhoods have the same property.

## A lower bound from the critical weights

Write $b$ for the number of outdegree-one vertices and $E=\sum_i\max(d^+(i)-2,0)$. Every vertex has a predecessor and a successor. The unique arc from a singleton row must also be the unique arc in its column, by incomparability. The converse holds by reversal. Thus there are also $b$ singleton columns, and the total indegree excess above two equals $E$.

The positive critical weights $r,w$ have totals $t,1$, respectively. They satisfy
$$
 r_i+q_0w(N^+(i))=t,\qquad
 w_j+q_0r(N^-(j))=1,\qquad 2\le q_0<q .
$$

Let $C$ be the sum of the $r$-weights on singleton rows and the $w$-weights on singleton columns. Adding the two equations at each matched pair gives $(q_0+1)C=b(t+1)$. Also $q_0r_i\le1$ and $q_0w_j\le t$. Summing the critical balances and charging those ceilings to the excess gives
$$
 (m-1)(t+1)+q_0 C\le (2q_0+E)(t+1).
$$
Since $0\le C\le t+1$, integrality gives $m+b\le 2q+1+E$ and $m\le2q+E$. At the boundary **$E\ge b$ and $E>0$**. Reversing also gives a vertex of indegree at least three.

We have $b<q$. Otherwise the singleton rows and columns plus one additional row and column supply a [zero-one certificate](CycleExterior.md#the-certificate-through-order-twice-the-cutoff).

## An upper bound from the graph

Call a vertex a branch if its outdegree is at least two. From each vertex $x$, walk backwards through arcs whose tails have outdegree one. There is at most one choice at every step. The walk terminates since these $b<q$ rows cannot contain a cycle. Write $d(x)$ for the number of steps taken. The endpoint $s$ has a predecessor $a$ which is a branch.

If $i$ is a singleton row with successor $f(i)$, then $d(f(i))=d(i)+1$. All vertices outside the image of the singleton rows have $d=0$. Summing these identities and cancelling the contributions of the singleton rows gives
$$
 \sum_{x\ \mathrm{branch}}d(x)=b.
$$

Choose a shortest cycle through $a\to s$, indexed so $c_q=a$ and $c_0=s$. The chain of forced successors gives $c_k=x$ with $k=d(x)$. The exterior $T$ now has exactly $q$ vertices.

The refined spacing lemma proves
$$
 d^+(x)\le k+2.
$$
If equality holds and $k+1<q$, it also gives $d^-(s)\le2$.

To see the refinement, let $S$ be all exterior successors of $c_k$. Chordlessness gives $|S|=d^+(x)-1$. Suppose $|S|\ge k+1$. Use the [exterior moves](CycleExterior.md#exits-from-a-reachable-set) starting with all of $S$. For the resulting closed set $U$, the distance to any reached vertex is at most $1+|U|-|S|$, because all initial successors are reached in one step. When $|U|>|S|$, at most one vertex can require that many steps. Only the last vertex added can attain the bound.

The last-exit argument now gives $q+|S|\le k+2|U|$. Thus $2|U|>q$. Some $u\in U$ must point to $c_0$, since otherwise the reverse search would need more than half the exterior inside $T\setminus U$. This exit has index $q$, so
$$
 q+|S|\le k+|U|+1.
$$
Consequently $U=T$ and $|S|=k+1$. If $k+1<q$, only the last vertex added could realize that exit. Together with the cycle predecessor $a$, this gives at most two predecessors of $s$.

Summing the degree bound gives **$E\le b$**. The global lower bound forces equality on every chain.

## Excluding equality

Take a vertex $s$ of indegree at least three. It has no singleton predecessor. Follow its singleton successors until a branch $x$ is reached. The chain is tight, so the indegree conclusion forces $d(x)+1\ge q$. Since $d(x)\le b<q$, this implies
$$
 b=E=q-1,\qquad d^+(x)=q+1 .
$$

There are $q+2$ nonsingleton columns. The large row $x$ misses exactly one of them, say $z$. Every other nonsingleton row must meet $z$ by incomparability with $x$. The excess is exhausted, so each remaining nonsingleton row and each remaining nonsingleton column has degree two, apart from $x$ and $z$.

Give weight $q+1$ to the singleton rows and $x$, and weight one to the other rows. Use the analogous weights on the singleton columns and $z$. Both totals are $(q+1)^2$. The charge in a singleton row is $(q+1)+q(q+1)$. The large row pays the same amount. Each remaining row pays $1+q((q+1)+1)$. The column calculation is identical. These are exact paired certificates, contradicting criticality.

## Consequences

* Literal CH holds at every cutoff for minimum outdegree two. At order $2q+1$, minimum outdegree at least two and $q$-freeness force every outdegree and indegree to equal two. For each column, trim every row to two arcs while preserving that entire column. The existing extremal rigidity theorem applies to each trimming. Reversing then fixes the outdegrees. The spectral gap and maximality follow as well.
* [Successor covers](DirectCH/SuccessorCover.lean) apply the weighted inequality at arbitrary degree $r$ and order $n$. Set $q=\lceil n/r\rceil$. Suppose there are at most $2q+1$ prescribed sets of at least $r$ vertices such that every vertex points to every member of at least one of these sets. Assign a qualifying type to each vertex. A type points to every type occurring in its prescribed set. Any positive closed walk of types lifts to a closed walk of the same length in the original graph. Weight each used type by its number of assigned vertices. A weighted witness would require $1+qr\le n$, contradicting the ceiling choice. No disjointness of the prescribed sets is required.

The fractional inequality at larger orders and the unrestricted literal conjecture remain open here.
