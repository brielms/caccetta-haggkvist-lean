# Two positive laws at a least exceptional graph

[ContactPrimitive](DirectCH/ContactPrimitive.lean) proves
`primitive_iff_exceptional`. A prime exception to the interval
classification exists if and only if there is a least one with positive
expanding laws in **both** directions and simultaneous cut inequalities.
[ContactClosure](ContactClosure.md) excludes a least exception. As in
[TiedNested](TiedNested.md), the application is at $n\le 3r$ with
$\delta^+\ge r$ and $\delta^-\ge r-1$.

Write $O_i,I_i,Z_i$ for the successors, parents, and distinct nonneighbors
of $i$. For a set $A$ write $\partial^+ A=O(A)\setminus A$ and
$\partial^- A=I(A)\setminus A$. All weights of sets are sums.

## Simultaneous cuts

Suppose $D$ is 3-free, $p>0$ has total mass one, and $p(I_i)\ge p(Z_i)$
for every $i$. [SeymourCutTies](DirectCH/SeymourCutTies.lean) constructs
a probability $w$ satisfying

* $w(O_i)=w(Z_i)$ everywhere and $p(I_i)=p(Z_i)$ whenever $w_i>0$.
* $w(U)\le w(\partial^+U)$ for every $U\subseteq O_i$.
* For every disjoint $X,L$ with no arc from $L$ to $X$,
  $p(X)>p(\partial^- X)$ implies $w(L)\le w(\partial^+ L)$.

The third assertion uses the same $w$ for every cut. In the reversed
orientation add one auxiliary vertex for each cut, with parents $L$
and successors $X$. For any positive prices of the auxiliary vertices,
scale the old prices until no auxiliary vertex can be a weighted Seymour
witness. Three-freeness keeps the old second neighborhoods under control.
[SeymourCuts](DirectCH/SeymourCuts.lean) uses finite minimax to obtain
the simultaneous conclusion. Pairing the resulting row inequalities
with $p$ gives the equalities above.

Take $w_i>0$, $Y\subseteq Z_i$ and a set $U$ of zero-$w$ vertices
containing every intermediate vertex on every $i\to x\to y$ with
$y\in Y$. Put $X=I_i\cup Y$ and $L=\{i\}\cup(O_i\setminus U)$.
The boundary on either side lies in $(Z_i\setminus Y)\cup U$.
The $w$-mass of $L$ strictly exceeds the boundary mass. Hence
\[
                         2p(Y)\le p(U).
\]
The factor two comes from adding $Y$ to one side and removing it
from the other. This is `Coupled.twice`.

## Charging shared intermediaries

Suppose $H_y$ lists positive-$w$ vertices $i$ for which $y\in Z_i$.
If $i\in H_y$ and $i\to x\to y$, require $w_x=0$, $i\in K_x$ and
$|K_x|\le |H_y|$. Require also that $K_x\ne\varnothing$ implies
$H_x\ne\varnothing$. At each $i$, the previous estimate is a weighted
Hall inequality on targets and intermediaries. Weight targets by
$1/|H_y|$ and intermediaries by $1/|K_x|$. The cardinality condition
orders these reciprocals along every admissible path. Summation over
$i$ gives
\[
 2\sum_{H_y\ne\varnothing}p_y
 \ \le\ \sum_{K_x\ne\varnothing}p_x
 \ \le\ \sum_{H_y\ne\varnothing}p_y .
\]
By strict positivity every $H_y$ is empty.
[SeymourDefects](DirectCH/SeymourDefects.lean) proves this as
`Coupled.eliminate`.

## Lifting through the positive support

A `Tree` is a singleton or a partition into equal-mass cells indexed
by $C_{3d+1}(1,\ldots,d)$ with exactly the prescribed complete joins
between cells and a tree inside each cell. Assume the positive support
$S$ of $w$ has such a tree. For any vertex $x$ let $J_x,K_x,N_x$ be
its successors, parents, and nonneighbors in $S$. Then $w(J_x)=w(N_x)$,
and every $t\in N_x$ has a path $x\to j\to t$ through $j\in S$.
This follows by expansion of $J_x$ and positivity on $S$. At a
recursive step $S$ denotes the active vertices in the current cell.

1. For $x$ outside $S$ with both $J_x$ and $K_x$ nonempty, use the
   first occupied label $b$ following a gap of at least $d$ vacant
   labels. If the last occupied label is $b+s$, then $s\le 2d$.
   The following $d$ cells are wholly in $N_x$, and the remaining
   cells up to $b$ exclusively are in $K_x$. Only cell $b$ can
   contain additional parents. See [ContactShape](DirectCH/ContactShape.lean).
2. Let $H_x$ be the nonneighbors in cells $b+1,\ldots,b+s$. They
   have mass strictly below $d$ cell masses. If $i\in H_y$ and
   $i\to x\to y$, then $x$ lies outside $S$ and its parent set $K_x$
   fits inside $H_y$. A vertex without interior gaps receives at
   least $d$ full cells, so this $x$ itself has an interior gap.
   Apply the preceding counting argument with empty service lists
   for vertices with no gaps. [ContactRepair](DirectCH/ContactRepair.lean)
   eliminates all interior gaps simultaneously.
3. The span is now $d$ or $d-1$. Assign $x$ to $b$ or $b-1$,
   respectively. All contacts outside that assigned cell agree with
   the interval. The balance, reachability and required two-step
   paths stay within a cell as proved in
   [ContactInheritance](DirectCH/ContactInheritance.lean).
4. Recursion gives every assigned outside vertex a parent in its
   own cell. A vertex $y$ without parents in $S$ would have
   $w(N_y)=w(S)/2$. Every $i\in N_y$ must reach $y$ in two steps
   by the factor-two inequality. Each intermediary forces $d$
   full cells and part of a following cell into $N_y$, with another
   member of that last cell in $J_y$. Two distinct such windows cost
   more than half of $S$ and a single one covers less than half.
   [ContactWindow](DirectCH/ContactWindow.lean) and
   [ContactParents](DirectCH/ContactParents.lean) formalize the
   contradiction, including $d=1$.
5. At the root, strong connectivity excludes outside vertices with
   $J_x$ empty. Every crossing arc now projects to a forward step.
   When every ordered nonedge has a two-step path, all required joins
   are complete. Primeness then forces singleton cells. See
   [ContactLift](DirectCH/ContactLift.lean) and
   [ContactProjection](DirectCH/ContactProjection.lean).

## Why minimality removes every zero

[ContactQuotient](DirectCH/ContactQuotient.lean) takes a local
positive law with exact incoming balance and subset expansion to a
prime quotient. A reverse Seymour witness inside each class and
expansion on the quotient give opposite inequalities on each row.
[ContactCell](DirectCH/ContactCell.lean) restricts the law to any
cell of an interval quotient by adjoining the $d$ preceding cells to
the tested set. Their mass cancels against the $d$ nonadjacent cells.
[ContactClassification](DirectCH/ContactClassification.lean) consequently
gives an interval tree on every smaller positive support if every
smaller prime instance is classified.

On a least prime exception $D,p$, apply this to the reverse law on
its support. A single zero would give a smaller support and hence a tree.
Lifting would make $D$ a tight interval, a contradiction. Thus every
compatible reverse law is strictly positive. The argument also gives
`projection_of_weak` for a strong graph under a weak parent inequality
once the classification is known through its order.

## Completion of the classification

[Forced balance](ContactBalance.md) and the [common-parent argument](ContactClosure.md)
exclude the two-law obstruction. The subset expansion
proved here counts neighbors outside the tested subset. For a proper
$U\subset O_i$, this can include vertices in $O_i\setminus U$.
An argument using only $O(U)\cap Z_i$ would require a separate proof.
