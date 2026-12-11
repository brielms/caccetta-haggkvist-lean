# Spacing between branches of a shortest directed cycle

[Lean proof](DirectCH/CycleExterior.lean) · `PurePSDCriticalObstruction.double_order` · `mSubFracCopos_le_twice_cutoff`

**Every maximal critical obstruction has order at least $2q+1$.** Consequently, at every cutoff $q\ge3$ and order $2\le m\le 2q$, the full fractional matrix inequality holds for every matrix in the box of every $q$-free digraph. The proof uses the two neighborhood antichains, shortest return walks and a pair of explicit zero-one weights.

## A combinatorial spacing lemma

Let $D$ be $q$-free. Assume that for each ordered pair $x\ne y$ there is a successor of $x$ that is not a successor of $y$. Assume the corresponding statement for predecessors as well. A **branch** is a vertex of outdegree at least two.

Write $g=q+1$ and let $c_0,\ldots,c_{g-1}$ form a directed cycle, with $c_g=c_0$. Write $T$ for the exterior, $h=|T|=m-g$. If $c_q$ and $c_k$ are branches, then

$$
 q\le k+h,\qquad\text{or equivalently}\qquad k+1\ge 2g-m .
$$

Thus after a branch, the next branch along the cycle is at least $2g-m$ steps away.

### Exits from a reachable set

Any walk of length $d+1$ from $c_i$ to $c_{j+1}$, with $0\le i,j\le q$, satisfies

$$
 j\le i+d,\qquad i+d\le q\ \Longrightarrow\ i\le j.
$$

Otherwise the cycle completes the walk to a closed walk of length at most $q$. Taking $d=0$ also proves chordlessness.

Inside $T$ allow a move $u\leadsto v$ when either $u\to v$ or there is an index $j$ with $u\to c_{j+1}$ and $c_j\to v$. The second move crosses one cycle edge backwards. It is used only for reachability in this auxiliary relation.

Suppose $B\subseteq T$ is closed under these moves and $c_a$ points to a member of $B$. When $|B|\le q$, the lemma `closed_region` produces a nonempty closed $U\subseteq B$ such that

$$
 q<a+2|U|,\qquad
 u\in U,\ u\to c_{j+1}\ \Longrightarrow\ j\le a+|U|.
$$

To prove this, start at $c_a$ and collect the vertices reachable by the allowed moves into $B$. Every reached vertex needs at most $|U|$ moves. After $d$ moves the current vertex is the end of a genuine walk of length $\ell$ from some $c_i$ with $i+\ell\le a+d$. For a direct edge increase $\ell$ by one. For a move through an exit $c_{j+1}$ the walk bound gives $j\le i+\ell$, so reset the starting index to $j$ and the walk length to one. This gives the exit bound.

If $q\ge a+2|U|$, take the largest exit index $j$ from $U$. There is an exit because $D[U]$ has a sink and every vertex has a successor. If $u\to c_{j+1}$ realizes this exit, then $c_j$ has a successor outside the cycle by the outgoing antichain condition. Closure puts that successor in $U$. From $c_j$ reach a sink of $D[U]$ in at most $|U|$ steps. This sink has a successor different from $c_{j+1}$, again by the antichain condition. That successor must be on the cycle. Since $j+|U|\le q$, the walk bound forces its exit index to exceed $j$, a contradiction.

Starting at a branch indexed zero with $B=T$ gives $q<2h$ using only the outgoing antichain. This is the earlier three-halves order bound.

### Using the reverse graph

Assume $k+h<q$. The branch $c_k$ has an exterior successor. Take $a=k$ and $B=T$ above. No vertex of the resulting $U$ can point to $c_0=c_{q+1}$ because its exit index would be $q$.

The branch $c_q$ points to $c_0$ and to another vertex. By the incoming antichain condition $c_0$ must have a predecessor different from $c_q$. That predecessor lies in $T\setminus U$. The reverse auxiliary moves are exactly the reversals of the forward moves. Hence $T\setminus U$ is closed in reverse. Starting at $c_0$ on the reversed cycle gives $W\subseteq T\setminus U$ with $q<2|W|$. But

$$
 2q < k+2|U|+2|W|\le k+2h\le 2q .
$$

This proves the spacing lemma. Both uses of closure count actual exterior vertices.

## The certificate through order twice the cutoff

A maximal critical obstruction has the two antichains and a directed $g$-cycle through every arc. It has at least one branch, since otherwise every outdegree and indegree is at most one, and unit weights give a [paired certificate](PairedCuts.md).

Assume $m\le 2q$. Let $L$ consist of the vertices with exactly one successor. Denote the successor of $i\in L$ by $f(i)$. The outgoing antichain implies that $i$ is the **only** predecessor of $f(i)$. In particular $f$ is injective on $L$. Write $J=V\setminus f(L)$.

Every vertex of $J$ has a predecessor and it must be a branch. Use the cycle through this arc. Spacing excludes a branch at its head, so $J\subseteq L$.

* If $m=2q$, counting gives $|L|\ge q$.
* If $m<2q$, spacing also excludes a branch two steps after a branch. Thus $f(J)\subseteq L$. Since $J$ and $f(J)$ are disjoint, $2|J|\le |L|$. The earlier $2m\ge3(q+1)$ gives $|L|\ge q+1$.

Select all rows in $L$ and one additional row. Select all columns in $f(L)$ and one additional column. Each row has at most one selected successor, and each column has at most one selected predecessor. Both indicator vectors have total $|L|+1\ge q+1$, so the two paired constraints hold at every vertex. This contradicts criticality.

Finally, a first failing fractional matrix is still in the box of any maximal completion. Extracting a critical obstruction on that completion proves the stated range by strong induction. This result concerns the full fractional condition. The proof leaves orders $m\ge2q+1$ open in general.
