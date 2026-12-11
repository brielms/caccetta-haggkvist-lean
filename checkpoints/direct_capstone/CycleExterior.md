# Vertices outside a shortest cycle

**Theorem.** Let $D$ be a finite digraph with no nonempty closed directed walk of length at most $q$. Assume that for distinct $x,y$ there is a successor of $x$ which is not a successor of $y$. If some vertex of a directed $(q+1)$-cycle has two different successors, at least $\lceil(q+1)/2\rceil$ vertices lie outside that cycle.

[Lean proof](DirectCH/CycleExterior.lean) · `CycleExterior.order_of_branch`

## Counting new vertices at each branch

Put $g=q+1$. Index the cycle by $c_0,\ldots,c_{g-1}$, starting at the branching vertex and writing $c_g=c_0$. The vertices are distinct, and the only arc from $c_i$ to a cycle vertex goes to $c_{i+1}$. A useful version of this observation applies to any walk of length $d+1$ from $c_i$ to $c_{j+1}$, with $0\le i,j\le q$.

$$
 j\le i+d,\qquad i+d\le q\ \Longrightarrow\ i\le j.
$$

Otherwise following the cycle from $c_{j+1}$ back to $c_i$ closes a walk of length at most $q$. In particular $d=0$ forces $j=i$.

Let $T$ be the exterior and put $h=|T|$. Assume $2h\le q$. Choose the largest $i$ for which there exists $U\subseteq T$ with the following properties.

* $i\le |U|$, and $c_i$ has a successor in $T$.
* Every arc from $U$ into $T$ ends in $U$.
* An arc from $U$ to $c_{j+1}$ requires $j\le i$.

The choice $i=0,U=\varnothing$ is available. Enlarge $U$ to a set $R\subseteq T$ closed under exterior successors, also including every exterior successor of $c_i$. Each vertex newly added can be reached from $c_i$ in at most $|R|-|U|$ steps. Indeed, start with $U$, add the direct neighbors first, and then add one vertex at a time along an arc. No arc out of $U$ itself can introduce a new exterior vertex. This is the counting step in `explore`.

Some reachable vertex $z\in R$ is a sink in $D[R]$. To see this, consider the vertices reachable inside $R$ from the exterior successors of $c_i$. A sink exists since $|R|\le q$, and its distance from $c_i$ is at most $|R|$. The outgoing neighborhoods of $z$ and $c_i$ are incomparable, so $z$ has a successor different from $c_{i+1}$. It must be a cycle vertex $c_{k+1}$. The walk bound gives $k>i$, since $i+|R|\le 2h\le q$.

Now take the largest exit index $j$ of $R$. We have $j>i$, and an arc $u\to c_{j+1}$ realizing this index must start in $R\setminus U$. The first walk bound gives
$$
 j\le i+(|R|-|U|)\le |R|.
$$
Since $u$ and $c_j$ both point to $c_{j+1}$, the antichain condition forces $c_j$ to have another successor. This successor must be exterior. Thus $(j,R)$ satisfies all three conditions, contradicting maximality of $i$.

## Consequence for the fractional matrix condition

A maximal critical obstruction has incomparable outgoing neighborhoods and a directed $(q+1)$-cycle through every arc. It must have a branch. Otherwise every outdegree is at most one, and the antichain condition forces every indegree to be at most one as well. The two constant unit vectors then give a [paired certificate](PairedCuts.md) because $q+1\le m$.

The theorem therefore forces $2m\ge 3(q+1)$. At the first order where fractional copositivity fails, the same failing matrix belongs to the fractional box of a maximal completion. The critical-core extraction on that completion makes the order bound applicable. Strong induction proves `mSubFracCopos_of_twice_order_lt` for every $q\ge3$, $m\ge2$ satisfying $2m<3(q+1)$. This is an unconditional range for the fractional matrix statement, which is stronger than the literal degree conclusion in this range. The counting argument alone leaves larger orders open.
