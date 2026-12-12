# The one-unit indegree theorem at cutoff three

[ContactClosure.lean](DirectCH/ContactClosure.lean) proves
`LeanCH.DirectCapstone.literal_CH3_near_regular`.

Let $G$ be a loopless digraph on $n>0$ vertices, $r>0$. If
\[
 n\le 3r,\qquad \delta^+(G)\ge r,\qquad \delta^-(G)\ge r-1 ,
\]
then $G$ contains a directed cycle of length at most $\lceil n/r\rceil$.
There is no restriction on the set of vertices attaining either bound.

The same file proves the prime classification in `Contact.prime_classification`
and its recursive version `Contact.Law.interval_tree`. A 3-free graph with a
strictly positive expanding law that balances incoming and missing mass
at every vertex has a recursive decomposition by tight intervals. A
singleton is a leaf. At any other node the classes have equal mass and
all joins between distinct classes are exactly those of
$C_{3d+1}(1,\ldots,d)$ for some $d\ge 1$.

## Starting the induction

Write $O_i,I_i,Z_i$ for the successors, parents and distinct nonneighbors
of $i$. For a set $S$, write $\partial S=O(S)\setminus S$.
The incoming expansion condition on $p$ is
$p(U)\le p(I(U)\setminus U)$ whenever $U\subseteq I_i$.
A graph is 3-free if it has no loop, digon or directed triangle.

1. [TiedNested](TiedNested.md#what-a-general-failure-would-give) reduces a
   failure of the degree theorem to an exceptional prime graph without a
   tight interval labeling. In particular the price is positive at every
   vertex, every ordered nonedge has a two-step path, and every arc is
   on a directed square.
2. [Contact](Contact.md) chooses a least exceptional graph. Every
   compatible reverse law is positive, since a smaller support would
   already have an interval tree which lifts to the full graph.
3. [ContactBalance](ContactBalance.md) proves that the two probabilities
   coincide. Write $w$ for their common value. For every vertex $i$,
   \[
                   w(O_i)=w(I_i)=w(Z_i).
   \]
   In each outgoing neighborhood $S=O_l$ we also have
   $w(O_i\cap S)\ge w(Z_i\cap S)$ for every $i\in S$.

The remaining argument below excludes this least exception.

## Deletion for an arbitrary set

Take **any** set $S$, and write $B=\partial S$. Among all $H\subseteq B$
maximize
\[
             w(H)-w(\partial H\setminus S)
\]
and choose a largest maximizer. If $H\ne B$, delete the arcs from $S$ to
$B\setminus H$. Each changed row $i$ has a nonempty set $T_i$ of lost
successors. The comparison with $H\cup T_i$ in
[SeymourMaxCut](DirectCH/SeymourMaxCut.lean) gives a strict outgoing
surplus over the actual second neighbors of $i$ after deletion. This is
the same union and intersection argument as for a single root. All
successors of vertices in $S$ lie in $S\cup B$, and at least one arc
changes by the definition of $B$. The restricted-support theorem in
[ContactDeletion](DirectCH/ContactDeletion.lean) rules this out.

Thus $B$ attains the maximum. Comparison with $\varnothing$ gives
\[
                 w(\partial(S\cup\partial S))\le w(\partial S).
\]
See `Primitive.boundary_decreases` in
[SeymourSetCuts](DirectCH/SeymourSetCuts.lean).

## A common set with exactly its own boundary mass

Fix $l$ and put $S=O_l$. Apply the weak inequality inside $S$.
[ContactFamily](DirectCH/ContactFamily.lean) produces a nonempty
strongly connected family $A\subseteq S$ of vertices satisfying
$w(O_i\cap S)=w(Z_i\cap S)$. Every vertex in $S\setminus A$ sends
an arc into $A$. This uses the smaller-order classification and
`Tree.parents_nonempty` inside the reversed induced graph.

For $i\in A$ put $U_i=O_i\cap Z_l$. Each $U_i$ is nonempty by the
square through $l\to i$. On subsets of $Z_l$ put
$C(H)=(H\cup\partial H)\setminus S$. The defect bound gives
$w(C(H))\ge 2w(H)$ with equality for every $U_i$. The local equality
case also gives
\[
                  C(U_i)=\{z\in Z_l\cup I_l:z\not\to i\}.
\]
Since $C$ preserves unions and $C(X\cap Y)\subseteq C(X)\cap C(Y)$,
two equality sets have an equality intersection. Positivity gives
equality of the two sets in the inclusion. Iterate to get the same
conclusion for any nonempty subfamily.

Here is why $T=\bigcap_{i\in A}U_i$ is nonempty. Pick $z\in Z_l$ with
a largest set $J$ of parents in $A$. If $J$ is proper, some
$u\in A\setminus J$ sends an arc to a member of $J$. Hence $z$ cannot
hit $u$, by triangle-freeness. It cannot hit any member of $J$ either.
So $z$ belongs to $C(\bigcap_{i\in J\cup\{u\}}U_i)$, and the intersection
is nonempty. Any member has more parents in $A$ than $z$ did.

No member of $T$ can send an arc into $S$. All vertices of $A$ hit
$T$, and each other vertex of $S$ hits $A$. Therefore equality
$w(C(T))=2w(T)$ gives $w(\partial T)=w(T)$.
[SeymourCommon](DirectCH/SeymourCommon.lean) supplies these steps.

## The common parents are a module

Let $P$ be the vertices that point to all of $T$, and let
$R=\partial(T\cup\partial T)$. Then $A\subseteq P$ and
$w(R)\le w(\partial T)=w(T)$. For $x\in P$ we have
\[
           T\subseteq O_x\setminus P,\qquad I_x\setminus P\subseteq R.
\]
Indeed an exterior parent $y$ cannot lie in $T$ or $\partial T$,
by the exclusions of digons and triangles. Since $y\notin P$, it
misses some $t\in T$. The two-step path $t\to z\to y$ places $y$
in $R$.

Every $x\in P$ therefore sends at least as much weight outside $P$ as it
receives from outside. Summing with coefficients $w_x$ gives equality,
because the total incoming and outgoing masses agree at each vertex
and the internal arcs cancel. All inequalities are equalities.
Strict positivity implies that every member of $P$ has exterior
successor set $T$ and exterior parent set $R$.
[ContactModule](DirectCH/ContactModule.lean) proves that primeness
forces $|P|\le 1$ since $T$ is nonempty.

It follows that $A$ is a singleton. Every other member of $O_l$ hits
it, so it is a sink in $O_l$. This holds for every $l$, contradicting
[the sink-cycle theorem](ContactBalance.md#a-cycle-of-local-sinks-suffices).
This proves `Primitive.impossible`, closes the induction and gives the
stated literal cycle theorem.

## Independent positive prices in place of an indegree bound

[ContactCertificate](DirectCH/ContactCertificate.lean) and
[ContactWeighted](DirectCH/ContactWeighted.lean) use the classification
without any degree hypothesis. Assume $D$ is nonempty and 3-free.
Suppose there are positive prices $w$ with $w(O_i)\ge w(Z_i)$
for every vertex. Then there is a probability $p$ such that
\[
            p_i+3p(I_i)\le1
            \quad\text{with equality exactly when }p_i>0.
\]
The reversed cut law gives a tree on its positive support. At an
interval split with cell mass $m$, passage to the assigned cell
subtracts $3dm$ from each side. A vertex without local contacts
in the tested direction has strict slack. At a singleton the active
vertex has equality, while every outside vertex has strict slack.

For **any** nonnegative weights $z$, multiply the certificate by
$z_i$ and sum. Transposition gives
\[
           \sum_i p_i\bigl(z_i+3z(O_i)\bigr)\le\sum_i z_i .
\]
Thus some row satisfies the shifted bound. If $z>0$ and every
row meets or exceeds the right side, every row has equality.
The witness prices $w$ and the test weights $z$ are independent.

Taking $z$ constant gives `literal_CH3_of_weighted_balance`.
Taking both weights constant gives `literal_CH3_of_degree_balance`
under the pointwise condition
$2d^+(i)+d^-(i)\ge n-1$. This allows extra outdegree to
compensate for an indegree below $r-1$.

The general cutoff-three case without a price hypothesis and the
higher cutoffs are separate questions.
