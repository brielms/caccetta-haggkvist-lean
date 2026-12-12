# A two-sided pruning bound for length-two paths

Let $D$ be a finite 3-free digraph. Write $A$ for the set of arcs,
$E$ for the **ordered** nonedges, and $O_i,I_i,Z_i$ for the successors,
parents and distinct nonneighbors of a vertex $i$. For $w\ge0$ use
$M(Q)=\sum_{(i,j)\in Q}w_iw_j$ on ordered pairs, and write $W=\sum_iw_i$.

## The two comparisons

For each $i$, choose any upper bound $b_i$ satisfying
\[
 w(T)-w(O(T)\cap Z_i)\le b_i\qquad (T\subseteq O_i).
\]
Write $d_i$ for the least such bound, and $d=\sum_iw_i d_i$.
For a set $X\subseteq E$, put $X_i=\{j:(i,j)\in X\}$ and
\[
 \gamma(X)=\sum_i w_i\big(w(X_i)-w(O(X_i)\cap I_i)\big).
\]
Call $X,Y$ compatible when $X\cap Y^\top=\varnothing$. The condition
permits $X$ alone to contain both directions. Put $G_*$ equal to the
maximum of $\gamma(X)+\gamma(Y)$ over compatible pairs.

[PathWeighted](DirectCH/PathWeighted.lean) proves, without any
regularity or maximality assumption,
\[
 \boxed{2(M(A)-M(E))+\gamma(X)+\gamma(Y)\le2\sum_i w_i b_i.} \tag{1}
\]
In particular $G_*\le 2d-2(M(A)-M(E))$.

[PathClose](DirectCH/PathClose.lean) uses the exact identity
\[
 M(A)-M(E)=\sum_i w_i\big(w_i+3w(O_i)-W\big).
\]
Consequently **$2d\le G_*$ forces a small shifted row**. If all
$w_i+3w(O_i)=W+c$, the two sides instead satisfy $2d-G_*\ge 2cW$.

At a first shifted failure take the row sums of $(I+3A-J)^{-1}$,
where $A$ now denotes adjacency. These are strictly positive, and
$c=1$. The reverse graph has the column sums and the same $W$.
[PathFirst](DirectCH/PathFirst.lean) reduces literal CH at cutoff
three to paying the deficit twice in **either** orientation on a
saturated first failure. This last inequality is open in general.

## The pruning argument

Let $C_X$ be the last arcs of paths from $X_i$ back to $i$, so
$\gamma(X)=M(X)-M(C_X)$. Start with unit weights. In the vendored
[pruning theorem](../shen_extension/vendor/seymour/OAI/Combinatorics/SecondNeighborhood/Pruning.lean)
use the reversals of $A\setminus C_X$ as left roots and
$A\setminus C_Y$ as right roots. A conflict is a directed square
$i\to y\to z\to v\to i$.

* The opposite pair $(y,v)$ is in $E$ and avoids $X$ and $Y^\top$
  by the two charge exclusions.
* The center $(z,i)$ is in $E$. After pruning, the two images are
  disjoint. On $E$ they count the missing endpoints reached through
  retained first arcs in each of the two families.
* The pruning theorem pays for deleted roots from opposite pairs
  and uncovered centers. Every uncovered center subtracts one from
  the combined image bound, cancelling that allowance exactly.

The resulting subrelations $U,V\subseteq A$ satisfy
\[
 2|A|+|X|+|Y|+|B(U)|+|B(V)|\le
 2|E|+|C_X|+|C_Y|+|U|+|V|,
\]
where $B(U)$ records ordered nonedges reached using first arcs in $U$.
See [PathPrune](DirectCH/PathPrune.lean). More generally one can use
a directed mask containing all actual second neighbors and both
directions of each selected pair. Opposite pairs lie in the intersection
of the mask and its transpose, and centers lie in the union. Their
combined capacity is twice the mask size.

For integer prices use independent copies. A selected first arc to a
copy of $j$ costs at most the total price over $j$. A path through that
copy reaches every copy of each missing endpoint. The directed mask
avoids charging pairs within one fiber. These steps are in
[PathLift](DirectCH/PathLift.lean), [PathRows](DirectCH/PathRows.lean)
and [PathInteger](DirectCH/PathInteger.lean). Rounding prices up to
multiples of $1/N$ costs at most $|V|/N$ per row. Passing to the limit
gives (1).

An independent consequence in [PathReverse](DirectCH/PathReverse.lean)
is $G_*(D,w)\le2\max_Z\gamma_{D^{\rm op}}(Z)$. Select all ordered
nonedges left unreached by first arcs attaining the row deficits. In
the reversal only unused arcs can be charged.

## A literal shortfall theorem

Put $f_i=w(O_i)-w(Z_i)$, $h_i=w_i+3w(O_i)-W$ and $L=\{i:f_i\le0\}$.
Taking $X_i=Z_i$ for $i\in L$ and $X_i=\varnothing$ elsewhere yields
\[
 \sum_{i\in L} w_i h_i+\gamma(Y)
 \ \le\ 2\sum_i w_i\big(b_i-\max(0,f_i)\big) \tag{2}
\]
for every $Y\subseteq E$ whose heads avoid $L$. The return arcs at
each selected pivot cost at most $w(I_i)$, and
$w(Z_i)-w(I_i)=h_i-2f_i$. The proof in
[PathBalance](DirectCH/PathBalance.lean) uses only (1) and these
identities. Weighted Seymour gives $L\ne\varnothing$ for positive
prices. On a maximal 3-free graph, every ordered nonedge has a
two-step path. A strict shifted failure there must have a proper
nonempty cut with a larger deficit than either endpoint choice.

For unit prices and minimum outdegree at least $r$ with $n\le3r$,
allow a nonnegative integer shortfall $e_i$ in the matching from
$O_i$ to $Z_i$ along arcs, measured from the smaller side. Equivalently
every $T\subseteq O_i$ satisfies
\[
 |T|\le |O(T)\cap Z_i|+(|O_i|-|Z_i|)_++e_i .
\]
[PathLiteral](DirectCH/PathLiteral.lean) proves
$2\sum_i e_i\ge(1+3r-n)|L|$ on a 3-free graph. Hence a strictly
smaller total, or zero total, proves the literal cycle bound.
At $n=3r$ with constant outdegree $r$, $L$ consists exactly of
the vertices with indegree less than $r$.

## Why keep both selections

The [exact checker](check_path_prune.py) uses integer minimum cuts.
On its 22-vertex maximal 3-free example the forward and reverse
shifted equations admit positive solutions. For the displayed
integer forward prices, $W=889979740$ and $w_i+3w(O_i)=889062124$.
The row deficit is $d=1496096894056416$. The best single selection
has value $2591588162561280$, falling short of $2d$ by
$400605625551552$. Two compatible selections give
$4028309865164544$, exceeding $2d$ by $1036116077051712$.

The network has two copies of the arcs with capacities $w_iw_j$.
Between them split each ordered nonedge $(i,j)$ with capacity $w_iw_j$.
Connect the first layer to this pair from last arcs of paths
$j\to k\to i$, and connect the pair to last arcs of paths
$i\to h\to j$ in the other layer. Use capacity greater than $W^2$
on these links. Putting the gap entirely on one side of a cut selects
it for one family and charges all required arcs. Cutting its split
arc pays for omitting the gap. The optimum saving is therefore
$M(E)$ minus the minimum cut.

All numerical checks were performed on Colab. The Lean results use
no numerical premise from these checks.
