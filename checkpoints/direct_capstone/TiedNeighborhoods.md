# The near-regular bound from the tied vertices

Suppose a nonempty 3-free digraph $D$ has minimum outdegree at least $r>0$ and minimum indegree at least $r-1$. Put
$$
T=\{v:d^+(v)=r,\ d^-(v)=r-1\}.
$$
Then **$n\ge3r+1$** if either of the following holds in the subgraph induced by $T$.

* Every incoming neighborhood induces an acyclic digraph.
* Every outgoing neighborhood induces a tournament.

There is no bound on $|T|$ or $r$. In the first condition, acyclicity is stated by the finite source criterion. Every nonempty subset of the neighborhood contains a vertex with no predecessor in that subset. [TiedClosure](DirectCH/TiedClosure.lean) gives both the order bound and the literal ceiling theorem `literal_CH3_of_tied_neighborhoods`. The argument still leaves the case where both conditions fail, as well as larger indegree losses.

## Which vertices can have positive price?

Write $P_i,O_i,Z_i$ for the parents, children and nonneighbors of $i$, all excluding $i$. Suppose $n\le3r$. Choose the [expanding probability](ExpandingProbability.md) $p$, with support $S$. For each $i$ we have
$$
p(P_i)\le p(Z_i),\qquad |O_i|-|Z_i|=1+2d^+(i)+d^-(i)-n\ge0 .
$$
Double counting gives
$$
0\le\sum_i p_i(|O_i|-|Z_i|)=\sum_k(p(P_k)-p(Z_k))\le0 .
$$
Consequently $S\subseteq T$, and $p(P_k)=p(Z_k)$ at **every** vertex.

[The subset argument](DirectCH/TiedNeighborhoods.lean) gives more. Apply expansion to $P_k\cap S$. Its outside parents are all in $Z_k$, and they must exhaust the mass there. Every $s\in Z_k\cap S$ therefore has a path $s\to t\to k$ with $t\in S$.

Below, write $I_i=P_i\cap S$, $B_i=O_i\cap S$, $N_i=Z_i\cap S$. The path property prevents $k\to i$ with $i\in S$ and $B_i\subseteq O_k$. In fact every $x\to k$ would then point to $i$. Otherwise $i\to t\to x$ through $S$ would give $k\to t\to x\to k$. This implies $P_k\cup\{k\}\subseteq P_i$, contradicting $d^-(i)=r-1$. In particular $I_k$ is nonempty for every $k$.

## From sources to a permutation

The first condition provides a source in every $I_i$ for $i\in S$. The second does too. Here is the [argument for that implication](DirectCH/TiedOrientation.lean).

For fixed $i\in S$, no member of $I_i$ points into $N_i$, since its children would include a nonadjacent pair. For $x\in N_i$ put $K_x=B_x\cap I_i$. These sets are nonempty by the two-step property. Also $N_i$ is nonempty by the equality of masses. If $x\to y$ in $N_i$ then $K_x\subseteq K_y$ by the tournament condition at $x$. Choose $x$ maximizing $|K_x|$. Every $a\in I_i\setminus K_x$ now receives from $K_x$. Indeed, in a path $x\to b\to a$ through $S$ the intermediate vertex cannot be in $B_i$ by triangle-freeness, and $b\in N_i$ would give $K_b=K_x$. The source of the transitive tournament $K_x$ is a source in $I_i$, since a predecessor there would create a digon or a triangle. Moreover it points to every other parent, since a path back to the source from a nonadjacent parent would stay inside $I_i$. Thus $I_i$ itself is a tournament. Reversing the argument on $S$ gives the converse implication between the two tournament conditions.

Let $M$ be the vertices of $S$ minimizing $p(I_i)$. For $i\in M$ choose a source $j=f(i)$ in $I_i$. All members of $I_j$ belong to $N_i$. By minimality,
$$
p(I_i)\le p(I_j)\le p(N_i)=p(I_i).
$$
Thus $j\in M$ and $I_j=N_i$. If $z\in S$ were a common successor of $i,j$, all its active children would avoid $I_i$ and $I_j=N_i$, so $B_z\subseteq O_i$. This contradicts the preceding path argument applied to $i\to z$. We have proved
$$
I_{f(i)}=N_i,\qquad B_i\subseteq N_{f(i)} .
$$
Two distinct vertices choosing the same source would have the same nonneighbors, hence would be adjacent. The arc between them would give a common successor with their source. Therefore $f$ [permutes the minima](DirectCH/TiedParents.lean).

## Three steps replace one parent

[Count arcs](DirectCH/TiedRotation.lean) inside $M$ by both endpoints. The inclusions above must be equalities after restriction to $M$. Thus, writing $g=f^3$,
$$
I_{g(i)}\cap M = B_{f(i)}\cap M =
((I_i\cup\{i\})\setminus\{f(i)\})\cap M .
$$
Any nonempty $C\subseteq M$ closed under $g$ contains both $i$ and $f(i)$ for some $i$. Otherwise choose $i\in C$ with the most parents in $C$. Then $g(i)$ has one more.

[This rule forces $S=M$](DirectCH/TiedRigidity.lean). For $s\in S\setminus M$, take $C$ to be its parents in $M$. If $i\to s$, then $s$ is nonadjacent to $f(i)$ and points to $f^2(i)$. If $g(i)$ did not point to $s$, it would be nonadjacent to $s$, forcing $s\to f^4(i)$. But $i\to g(i)$ by the rule, so either $f^4(i)=i$ or $f^4(i)\to i$. Both are impossible. Thus $C$ is closed under $g$ and has no consecutive pair, so it is empty. No vertex of $M$ can reach the exterior in two steps through $S$ either. Consequently $s$ must point to every minimum, contradicting $I_{f(i)}=N_i$.

For nonadjacent $u,v\in M$, the set of their common successors in $M$ is closed under $g^{-1}$ by the same rule. It is therefore closed under $g$ and cannot contain a consecutive pair. Thus each $I_i$ for $i\in S$ is a tournament, and so is each $B_i$. The three masses at each active vertex equal a common $d$ and $p_i=1-3d>0$ there.

## The contradiction counts all heads

If $k\to i$ with $i\in S$, then $I_k\subseteq I_i\cup N_i$. Both sets on the right are tournaments since $N_i=I_{f(i)}$, with no arcs from $I_i$ to $N_i$. Take a source $a$ in $I_k$. Then $I_a\subseteq N_k$, so $p(I_k)\ge d$.

Suppose two nonadjacent members $i,j$ of $S$ share any successor $t$. They must have a common parent $k$ in the full graph. Otherwise the two closed incoming neighborhoods and the closed outgoing neighborhood of $t$ are disjoint and have at least $r+r+(r+1)$ vertices. The two closed outgoing neighborhoods of $i,j$ restricted to $S$ are disjoint by the tournament property. Both avoid $I_k$. Their combined mass with $I_k$ is at least
$$
2(1-3d+d)+d=2-3d>1.
$$
Hence $I_t$ is a tournament for every $t$, including vertices outside $S$.

If $p(I_t)>d$, take its source $u$. Then $I_t\subseteq\{u\}\cup B_u$, and uniformity forces equality. All active outside parents of this set are in $I_u$, by the tournament property on incoming neighborhoods. Thus $p(I_t)\le p(I_u)=d$ by expansion, a contradiction. Finally
$$
r=\sum_{i\in S}p_i d^+(i)=\sum_t p(I_t)\le nd<n/3 .
$$
