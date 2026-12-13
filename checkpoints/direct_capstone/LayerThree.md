# Counting the targets of a group at every threshold

Let $D$ be loopless on $n>0$ vertices with minimum outdegree at least
$r>0$ and $n\le 3r$. For a nonempty group $Y$ of $m$ vertices put
$$
 A_Y=(O(Y)\cup O(O(Y)))\setminus Y .
$$
Here $O$ denotes the union of the outgoing neighborhoods. Call $Y$
sparse for this statement if one of the following holds.

* $Y$ induces fewer than $m$ arcs.
* $m\ge2$, the induced graph on $Y$ is strongly connected, and it
  induces fewer than $3m/2$ arcs.

**Theorem.** If $A_Y$ is acyclic for any such $Y$, then $D$ has a
directed cycle of length at most $\lceil n/r\rceil$.
Equivalently, in a 3-free counterexample every such $A_Y$ contains a
cycle. This applies to independent sets, induced directed paths and
induced directed cycles of arbitrary length.

**Feedback sets.** Suppose $B$ meets all directed cycles. It suffices
to have a sparse group $Y\subseteq B$ such that every vertex in
$B\setminus Y$ points to every vertex of $Y$. There is no density
condition on the rest of $B$. Indeed, in a 3-free graph this complete
join excludes $B\setminus Y$ from both outgoing layers. Thus
$A_Y\subseteq V\setminus B$. This includes the case of any transitive
tournament with its vertices replaced by nonempty independent sets,
by using the last set as $Y$.

See [LayerShell](DirectCH/LayerShell.lean) and the literal statements
in [LayerThree](DirectCH/LayerThree.lean). The general case of CH(3)
remains open. For instance an acyclic complement alone says nothing
about whether the required group exists inside $B$.

## A cut allowing incomplete joins

Assume $D$ is 3-free. Take disjoint $A,Y$ with $A$ acyclic.
Write $C=V\setminus(A\cup Y)$, and count
$$
 L=\sum_{y\in Y}|O_y\setminus A|,
 \qquad M=\sum_{z\in C}|Y\setminus O_z|.
$$
The first count includes the internal arcs of $Y$. The second
charges the missing directions from $C$ to $Y$, including arcs in
the opposite direction. [LayerCut](DirectCH/LayerCut.lean) and
[LayerStrong](DirectCH/LayerStrong.lean) prove
$$
 \boxed{L+M\ge m,\qquad
 L+M\ge 3m/2\quad\text{if }Y\text{ is strongly connected and }m\ge2.}
$$
For a strongly connected group with $m\le r$ the bound improves to
$2m-1$. Taking $A=V\setminus B$ tests every subset $Y$ of a single
feedback set $B$. These tests use the positions of the missing arcs
that were summed together in the [density bounds](DenseThree.md).

## The two exclusions

Let $a=|A|$. For $1\le p\le m$, put
$$
 S_p=\{x\in A:|I_x\cap Y|\ge p\},\qquad N_p=|S_p|.
$$
Here $I_x$ denotes the incoming neighborhood. For nonempty $S_p$
choose a sink $x$ in it and put $P=I_x\cap Y$. Write
$F_p=|O_x\cap C|$, taking $F_p=0$ for an empty tier.

* **Inside $Y$.** The vertex $x$ misses all of
  $\Gamma^-_Y(P)=P\cup(I(P)\cap Y)$, by the digon and triangle
  exclusions. Consequently it needs at least
  $r-m+|\Gamma^-_Y(P)|-F_p$ successors in $A$.
* **Inside $A$.** Every member of $S_p$ misses at least $p$ targets
  in $Y$. Every successor of $x$ also misses at least $p$ targets in
  $Y$, since it cannot point to a member of $P$. All these vertices
  therefore have internal outdegree at least $t=(r+p+a-n)_+$ in
  $A$. In a sink order on $A$, the first $t$ vertices have internal
  outdegree below $t$. None belongs to $S_p$ or to $O_x\cap A$.
  These last two sets are themselves disjoint by choice of $x$.

Counting the three disjoint sets in $A$ and using $n\le3r$ gives
[LayerStep](DirectCH/LayerStep.lean)'s inequality
$$
  N_p+p+|\Gamma^-_Y(P)|\le r+m+F_p.
$$
In particular $N_p+2p\le r+m+F_p$. The proof works with any set of
$t$ vertices below the specified degree threshold. It also permits
a nonsink $x$ by adding $|O_x\cap S_p|$ to $F_p$.

## Why the charges sum

Each $z\in O_x\cap C$ misses all $p$ or more parents of $x$ in $Y$.
So $z$ is charged at most $|Y\setminus O_z|$ times and
$\sum_p F_p\le M$. When $A=A_Y$, every such $F_p$ is zero, even
when $M$ is large. Also $L=e(Y)$ in this case.

Every arc from $Y$ to $A$ contributes once to $\sum_p N_p$, giving
$\sum_p N_p\ge mr-L$. When $m\le r$, the bound for $N_p$ holds
even for empty tiers. Summing yields $L+\sum_p F_p\ge m$.
For strongly connected $Y$ and $p<m$ the closed predecessor set has
at least $p+1$ members, even if $P=Y$. This gains another $m-1$.
[LayerProfile](DirectCH/LayerProfile.lean) also accepts a separate
lower bound on $|\Gamma^-_Y(P)|$ at each threshold.

For larger groups, [LayerBudget](DirectCH/LayerBudget.lean) pairs
$p$ with $m+1-p$. Two nonempty tiers contribute at most $2r-2$
plus their charges. If either is empty the pair contributes at most
$a\le 3r-m$. This proves the same basic bound for $m\ge r+2$.
In the only remaining case $m=r+1$, $a=2r-1$, one has $A\cup Y=V$.
The [sparse feedback estimate](RankThree.md) gives $12e(Y)>m^2$,
and the [cubic estimate](PathCubic.md) implies $m\ge12$, which
suffices. If $r+m>n$, then $a<r$ and each member of $Y$ already
contributes to $L$.

For the stronger bound, when $m\ge r+3$ an empty tier leaves the
pair at most $2r-3$ targets. Two nonempty tiers save at least one
extra unit by strong connectivity. When $r<m\le r+2$ one can sum
$N_p+2p+1\le r+m+F_p$ with an allowance of three at each of the
last two thresholds. The six units are absorbed since $m\ge12$.
If $r+m>n$, either every member loses two exits or $A\cup Y=V$
and the sparse feedback bound applies with $m\ge18$.
