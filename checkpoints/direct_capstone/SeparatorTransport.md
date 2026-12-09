# Deleting arcs by their return cycles and their separator distances

Let $M=I+qA$, and let $H$ be the undirected graph of nonedges. Write
$v(D)=\min_{p\in\Delta}\max_h(M^\top p)_h$. Throughout, maximal means
that adding either orientation of any nonedge creates a cycle of length at
most $q$. The following reductions apply at every $q\ge3$.

## Every indispensable arc lies on an induced shortest cycle

**Theorem.** For any arc $i\to j$ in a maximal $q$-free digraph, exactly
one of the following holds.

1. The arc belongs to an induced directed cycle of length $q+1$.
2. $N^-(i)\subseteq N^-(j)$ and $N^+(j)\subseteq N^+(i)$. Deleting $i$
   preserves $v(D)$, and every ordinary certificate of the child extends
   by zero at $i$.

To prove this, suppose $x\in N^+(j)\setminus N^+(i)$. The pair $i,x$
is nonadjacent, since the reverse arc would make a triangle. Maximality
gives a return from $x$ to $i$ of length at most $q-1$. Appending it to
$i\to j\to x$ forces length exactly $q+1$. A repetition or a chord
would give a shorter directed cycle. Reversing the digraph proves the
claim for a failed predecessor inclusion. Conversely, the predecessor of
$i$ and the successor of $j$ on such a cycle witness both failures, by
chordlessness.

In the second case row $j$ of $M$ is bounded by row $i$, and column $i$
is bounded by column $j$. Transfer all root mass at $i$ to $j$ to get
the child inequality in one direction. In the other direction, extend a
child law by zero. Its restored head $i$ costs at most its head $j$.
These operations prove equality at every load threshold. In particular,
in an order-minimal ordinary obstruction one can assume **every arc** lies
on an induced $(q+1)$-cycle.

## Exact deletion test across an arbitrary separator

Split $V\setminus T=K\sqcup L$ into nonempty sides with every cross pair
adjacent in $D$. The size and minimality of $T$ are unrestricted. For
$i\in K$, put $R_i=N^+(i)\cap L$. Use outgoing rows on the other side
as well. Write $d(a,b)$ for directed distance, allowing infinity, and
$d_*(a,b)=\min(d(a,b),q-1)$.

**Theorem.** If $R_j\subsetneq R_i$ on the same side, then $i\to j$
with both neighborhood inclusions of the preceding theorem **if and only if**
every $t\in T$ satisfies

$$
d_*(i,t)\le d_*(j,t),\qquad d_*(t,j)\le d_*(t,i).
$$

Thus the rows that are maximal under this deletion order, together with
the separator, retain the exact ordinary minimax value. To specify the
order, direct an order edge from the discarded row $i$ to the retained
row $j$. Along a chain the cross row strictly shrinks and both distance
comparisons compose. One can delete every nonsurviving row using a
surviving terminal row as witness. All inclusions persist under restriction.

**Proof.** Any internal arc $a\to b$ forces $R_b\subseteq R_a$ by the
triangle condition. If $R_b\subsetneq R_a$, a distinguishing cross
vertex provides a path $a\to\ell\to b$. If $a\to b$ is absent,
maximality therefore supplies a path $b\leadsto a$ of length exactly
$q-1$. Every such path meets $T$. At $q=3$ an internal intermediate
vertex would force the opposite row inclusion, and a cross intermediate
vertex would lie in $R_b\setminus R_a$. At $q\ge4$, a path avoiding
$T$ would put the cross arc $a\to\ell$ in a strongly connected
component of $D-T$ meeting both sides. A shortest directed cycle meeting
both sides there has no cross chord. Each side consequently has at most
two cycle vertices, contradicting $q$-freeness.

Suppose now that the displayed comparisons hold. If $i\to j$ were absent,
take $t$ internal to the just-proved return $j\leadsto i$. Its prefix
has length at most $q-2$, so it can be replaced by $i\leadsto t$ of at
most the same length, giving a forbidden closed walk. Hence $i\to j$.
If $x\in K$ points to $i$, then $R_j\subsetneq R_i\subseteq R_x$.
A missing $x\to j$ would give a return $j\leadsto t\leadsto x$ of length
$q-1$. Replace the prefix by $i\leadsto t$ and close with $x\to i$,
again within $q$ steps. This proves the predecessor inclusion inside $K$.
For $j\to x$ in $K$, use $R_x\subseteq R_j\subsetneq R_i$.
A missing $i\to x$ gives $x\leadsto t\leadsto i$. Replace the suffix
by $t\leadsto j$ and close with $j\to x$. Across the cut both
inclusions follow from the rows. On $T$ they follow because $1<q-1$.
Conversely, the two neighborhood inclusions allow replacement of the
first arc of every $j\leadsto t$ path by one from $i$, and the last arc
of every $t\leadsto i$ path by one into $j$. This proves necessity.

At cutoff three the signatures are just incoming and outgoing incidences
with $T$. For strictly nested rows, even the adjacency has an exact
boundary test,

$$
i\to j\quad\Longleftrightarrow\quad
N^+(j)\cap T\cap N^-(i)=\varnothing .
$$

Consequently a surviving prime obstruction must have a separator
distance inequality reversed for **every** strictly nested cross row
on **every** complete cut. Incomparable and equal rows can survive
together, as can strict rows with incompatible separator signatures.
