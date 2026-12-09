# Deleting arcs by their return cycles and their separator distances

Let $M=I+qA$, and let $H$ be the undirected graph of nonedges. Write
$v(D)=\min_{p\in\Delta}\max_h(M^\top p)_h$. Throughout, maximal means
that adding either orientation of any nonedge creates a cycle of length at
most $q$. The following reductions apply at every $q\ge3$. The marked
square rule, exact witnesses and search results are in the companion note.
[Return budgets and stationary trajectories](ReturnBudgets.md)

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

## Stationary transport on short directed paths

On a strong maximal $q$-free digraph of order at least two, let $R$ allow a positive-length hop
of at most $q-1$ arcs. Its matrix is $J-I-A^\top$. Both directions of each
nonedge are allowed by maximality, and the reverse of an arc is excluded
by girth. For a distribution $p$, stationarity on $R$ means that there
is a nonnegative flow supported on $R$ with both marginals $p$.

**Local Hall test.** Write $I=N^-(h)$, $O=N^+(h)$, and $Z=N_H(h)$.
Let $\tau_h$ be the minimum $p$-weight of a vertex cover of the bipartite
graph of nonedges between $I$ and $O$. Then

$$
p\text{ is stationary on }R
\quad\Longleftrightarrow\quad
p_h\le p(Z)+\tau_h\quad\text{for every }h.
$$

Indeed the transportation cut condition rules out $S,C$ with no allowed
hop from $S$ to $C$ and $p(S)+p(C)>1$. Such a cut must intersect, and
$S\cap C$ can contain at most one vertex, since $R$ has a direction on
every pair. Call it $h$. Then $S-\{h\}\subseteq O$ and
$C-\{h\}\subseteq I$. A cross pair cannot point from $O$ to $I$ by
triangle-freeness. The forbidden rectangle therefore consists exactly
of choosing subsets of $O,I$ with all cross arcs pointing from $I$ to
$O$. Their discarded endpoints form a vertex cover of the cross nonedges.
The greatest cut excess at $h$ is precisely $p_h-p(Z)-\tau_h$.

**Theorem for an order-minimal obstruction.** Suppose ordinary CH at
cutoff $q$ fails and choose a smallest ordinary obstruction, completed
on the same vertex set. Write $t=v(D)>1$. Its optimal root law $p$ and
optimal price $w$ are both strictly positive. Each is stationary on the
short-hop relation for its respective orientation, $p$ on $D$ and $w$ on
the reversed digraph. In fact the local Hall inequalities above are strict.

Here is the induction proving the transport conclusion. Every proper
induced digraph, in either orientation, has an ordinary CH certificate by
minimality. Every maximizing price is positive, since a zero coordinate
would exhibit a smaller obstruction by restricting to the support. Take
an optimal extreme point of the LP in $(w,t)$. With every $w_i>0$, its
$n$ independent active inequalities must be the $n$ root costs. Thus
$Mw=t\mathbf1$, and complementary slackness gives $M^\top p=t\mathbf1$.
The integral matrix $M$ is invertible since $\det M\equiv1\bmod q$.
If $p_i=0$, then $\mathbf1^\top M^{-1}e_i=0$. Starting at $w$ and adding
a positive multiple of $M^{-1}e_i$ until a price vanishes preserves
optimality, a contradiction. Both orientations therefore have the same
positive equalizer structure. Such a minimal obstruction is strong by
restricting to a sink strongly connected component.

Fix a head $h$, with $k=p_h$, $e=p(I)=(t-k)/q$. A successor of $h$ gives
$qk\le t$. For every nonempty proper set $S$, local CH in the reverse
digraph, evaluated at prices $p|_S$, gives a vertex $u\in S$ with
$p_u+q\,p(N^-(u)\cap S)\le p(S)$. Apply this first to $I$. Its only
external predecessors lie in $Z$. Then apply it to $I\cup Z$.
All external predecessors of this second set lie in $O$. This gives

$$
q^2 p(Z)\ \ge\ (q-1)t+k,\qquad
(q-1)p(O)\ \ge\ t-1+k .
$$

In particular $p(Z)\ge(1-1/q+1/q^2)k$ and $p(O)>k/(q-1)$.
Consider a cover of the nonedges between $I$ and $O$. If it covers all
of $O$, its weight plus $p(Z)$ exceeds $k$ by these two inequalities.
Otherwise take an uncovered $b\in O$. Every uncovered vertex of $I$
points to $b$. The head equality at $b$ gives
$p(I_{\rm uncovered})\le t/q-k$. Hence the cover contains at least
$e-(t/q-k)=(1-1/q)k$ mass in $I$. Adding $p(Z)$ again exceeds $k$.
This proves the theorem. Apply the argument in reverse for $w$.

The local proof also applies to any strong maximal support with a positive
equal-head law at $t=1$ for which all proper reverse induced subgraphs
satisfy CH. The second inequality then gives $p(O)\ge k/(q-1)$, still
enough for strictness. Tight circulants give examples with equality in
the ordinary head constraints.

The transport law obtained here has worst head load $t$. Proving
$t\le1$ still requires a CH argument. The theorem shows exactly how far
the minimal-obstruction induction itself repairs the failed arc-chain
construction.

For comparison, a law stationary using **only nonedges** is exactly a
fair-pair mixture. Symmetrize its edge flow, or send the mass of each
fair pair half in either direction. The full Hall test in this case is
$p(\operatorname{Iso}(H-T))\le p(T)$ for every $T\subseteq V$.
Indeed isolated vertices of $H-T$ form an independent set with neighbors
in $T$, and any independent $K$ is contained in the isolates left by
deleting $N_H(K)$. The independent-set version follows from the usual
bipartite transport condition by replacing a violating set $S$ with
$S\setminus N_H(S)$. For a singleton to violate this test at a minimal
obstruction the first displayed bound forces $p_h>t/(q+1)$. Two such
heavy atoms cannot be adjacent in $D$, by their head loads.

## At cutoff four and above, all clique Hall cuts are paid

**Theorem.** Let $D$ be any strong $q$-free digraph of order at least two, $q\ge4$, with a
nonnegative probability law $p$ satisfying
$p_h+q\,p(N^-(h))=t$ at every vertex. Suppose every proper induced
subgraph of the reverse digraph admits an ordinary CH certificate at
cutoff $q$. Then $p$ is a mixture of uniform nonedge pairs. In particular,
at any order-minimal ordinary CH obstruction the optimal fair-pair load
equals the ordinary optimum, in both orientations. This conclusion holds
at $t<1$, $t=1$, and $t>1$ under the stated equal-head and child hypotheses.

**Proof.** Put $S_j=\{u:1\le d(u,h)\le j\}$ and $s_j=p(S_j)$. One has
$s_1=(t-p_h)/q$. If $j<q$, the head $h$ cannot point into $S_j$, and
every other predecessor outside $S_j$ is in $S_{j+1}\setminus S_j$.
Pricing the reverse child on $S_j$ gives

$$
t\le s_j+q(s_{j+1}-s_j).
$$

When $s_j=0$ the local price bound is immediate as well. The second
and third reverse layers consist entirely of nonneighbors when $q\ge4$.
With $a=1-1/q$, applying the recurrence twice proves

$$
p(N_H(h))\ \ge\ s_3-s_1
\ \ge\ (1-a^2)(t-s_1)
\ \ge\ \frac{(2q-1)(q-1)}{q^3}\,t\ >\ \frac{t}{q}.
$$

The last strict inequality is $q^2-3q+1>0$. Every atom is at most $t/q$
by pricing one of its successors.

It remains to control an entire clique, since an atom bound alone does
not prove Hall. Let $K$ be independent in $H$ and put $T=N_H(K)$.
Triangle-freeness orders $K$ transitively. Write $b$ for its source and
$d$ for its sink, allowing $b=d$. Every predecessor of $b$ outside $T$
is adjacent to every element of $K$ and points to $d$. These predecessors
are disjoint from $K\setminus\{d\}$, which also points to $d$. Meanwhile
$N_H(b)$ and $N^-(b)\cap T$ are disjoint subsets of $T$. Subtracting the
two head equalities gives the following cut bound, valid already for $q=3$:

$$
p(T)-p(K)\ \ge\ p(N_H(b))
       -\frac{p_b+(q-1)p_d}{q}.
$$

At $q\ge4$ the first term is strictly larger than every atom. All
independent-set Hall inequalities follow. A bipartite transportation
flow on $H$, symmetrized, gives the desired fair pairs.

**What survives at three.** Only the second reverse layer is forced into
$N_H(b)$. The same cut calculation gives

$$
p(T)-p(K)\ \ge\ \frac{2}{9}(t-p_b-3p_d).
$$

A Hall violation therefore requires $p_b+3p_d>t$. For a nonsingleton
clique the head at $d$ also gives $3p_b+p_d\le t$, so $p_d>p_b$ and
$p_d>t/4$. For a singleton the same heavy-atom condition follows
directly. Thus every possible deficient clique has a unique heavy sink,
and all heavy atoms form a clique in $H$. In particular every positive
equal-head law satisfying the child hypotheses and $\max_h p_h\le t/4$
has a fair-pair realization at three as well.

One can keep the entire error term in this calculation. Let $J$ be
the vertices outside $K\cup T$ that fall strictly between the source
and sink in their orientation towards $K$. Their relations have a
single cut by triangle-freeness. Partition the predecessors of $b$
and $d$ into the common preceding vertices, the clique, $J$, and $T$.
This gives the identity

$$
p(T)-p(K)=p(N_H(b))+p(T\cap N^+(b))+p(T\cap N^-(d))+p(J)
             -\frac{p_b+(q-1)p_d}{q}.
$$

Thus at three a deficient sink must outweigh the *entire incoming mass*
$p(N^-(b))=(t-p_b)/3$ of its source. Any of the three explicit additional
masses can pay the residual. The singleton case has all three equal to zero.

## An unconditional fair-pair theorem for nearly equal head loads

**Theorem.** Let $q\ge4$ and let $D$ be a $q$-free digraph in which every
vertex has an outgoing arc. For *any* probability law $p$, put
$L_i=p_i+q\,p(N^-(i))$, $t=\max_i L_i$, and
$\ell=\min_{p_i>0} L_i$. If $\ell\ge 8t/9$, then $p$ is a mixture of
fair nonedge pairs. Thus at any ordinary optimum satisfying this test
the pair optimum is exactly the ordinary one. In particular every
equal-head law has a fair-pair realization. This theorem requires neither
maximality nor an inductive CH hypothesis.

Use the repository's existing four-cycle bound with $\rho=21/80$.
On any nonempty weighted four-free child $S$ of positive mass, there
exists a supported $u\in S$ such that
$p_u/4+p(N^-(u)\cap S)\le\rho p(S)$. To see the weighted conclusion,
replace each supported vertex by a block of $\lfloor m p_i\rfloor$
vertices, for sufficiently large $m$. Give the size-$b$ block cyclic
steps $1,\ldots,\lfloor(b-1)/4\rfloor$ and insert all base arcs between
blocks. A directed cycle of length at most four would give an internal
cycle or project to a positive closed walk of length at most four. Apply
the four-cycle theorem to the reversed lift, divide by $m$, and take a
subsequence using the same minimizing block. [Lean theorem for the lift](../dist_flag_n4_20261203/PublicDistFlagN4.lean)

Work on the induced support of $p$. Every atom is at most $t/q$, by an
outgoing arc in the original digraph. Each supported vertex has a
supported predecessor since otherwise $L_i=p_i\le t/q<\ell$. Use the
first two nonempty reverse balls $S_1,S_2$ at $b$, as above. The weighted
bound on each ball and $q\ge4$ give
$s_{j+1}\ge(1-\rho)s_j+\ell/q$ for $j=1,2$. Consequently

$$
q\,p(N_H(b))\ \ge\ (2-\rho)\bigl(\ell-\rho(L_b-p_b)\bigr).
$$

The clique endpoint argument with actual loads gives
$q[p(T)-p(K)]\ge q\,p(N_H(b))+L_b-L_d-p_b-(q-1)p_d$.
It suffices to check cliques within the support. Substitution yields

$$
q[p(T)-p(K)]\ \ge\
\bigl(2-\rho+(1-\rho)^2\bigr)\ell
-\left(1+\frac{(1-\rho)^2+q-1}{q}\right)t .
$$

The first coefficient is $14601/6400$ and the second is less than $2$.
Since $(14601/6400)(8/9)>2$, every nonempty clique cut has strictly
positive slack. The transport criterion finishes the proof.

This leaves two distinct questions. The observed optimal-value equality
on completions with large head slack still needs an argument on those
optimal faces. On a minimal ordinary CH obstruction all heads are already
equal, so fair transport is now guaranteed. Proving that its load is at
most one remains the CH obligation.
