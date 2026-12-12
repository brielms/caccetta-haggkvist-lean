# Allowing zeros in the weak law

Write $O_i$ for the successors and $Z_i$ for the distinct nonneighbors
of $i$. Let $D$ be finite and 3-free. Suppose $w\ge0$ is nonzero and
\[
                     w(O_i)\ge w(Z_i)\qquad(i\in V).
\]
Put $S=\{i:w_i>0\}$. For a second nonnegative vector $z$, assume that
each nonempty $T\subseteq O_i\setminus S$ with $i\in S$ contains a $j$
satisfying $z_j+3z(O_j\cap T)\le z(T)$. Then there is a vertex $x$ with
\[
              w(O_x)=w(Z_x),\qquad z_x+3z(O_x)\le z(V).
\]

[ContactZeros](DirectCH/ContactZeros.lean) proves this as
`small_row_nonnegative`. Two consequences are formalized there.

* At a least-order shifted failure at cutoff three, proper-set
  minimality gives the assumption on $z$ for the violating weights.
  Hence **no nonzero weak law exists**, even on a proper support.
  This also applies to the reverse graph by shifted minimality.
* For literal CH with $n\le3r$, $\delta^+\ge r>0$, it suffices that the
  unpriced successors of each priced vertex induce an acyclic graph.
  Every nonempty subset then has a sink, giving the assumption for
  $z\equiv1$. The unpriced set as a whole can have cycles.

## Induction on the priced support

[ContactLocate](DirectCH/ContactLocate.lean) proves the stronger
statement with a test set $R$ containing $S$. The weak inequalities
are required only on $R$, and all test weights and test sets are
restricted to $R$. The selected vertex is in $S$ or has a parent in $S$.

If any vertex outside $S$ has no exit into $S$, take all such vertices.
Each receives from all of $S$ by the weak inequality. They cannot send
to a vertex that hits $S$, by triangle-freeness. Apply the assumed
bound to this set. The singleton support case that remains is immediate.

If $S$ has a nonempty proper part $T$ with no exits to $S\setminus T$,
keep as test vertices only those with no exits to $S\setminus T$.
Restriction of prices to $T$ preserves the weak inequality. At a tie
on $T$, every removed price belongs to a parent or to the vertex itself.
Thus the tied vertex cannot hit any discarded test vertex. This is
[ContactRestrict](DirectCH/ContactRestrict.lean).

## A strong block with incomplete joins

For strong $S$, [ContactBlocks](DirectCH/ContactBlocks.lean) gives a
partition into $3d+1$ cells of equal price $m>0$ for some $d\ge1$.
Every crossing arc advances at most $d$ places on the circle, and every
vertex reaches each of the next $d$ cells. Joins need not be complete.

Assign to $R_a$ those vertices whose exits into $S$ have labels in
$[a,a+d]$ and include label $a+d$, using cyclic intervals. These sets
are disjoint and contain their own priced cells $S_a$. For $x\in R_a$
let $J=O_x\cap S_{a+d}$. A weighted Seymour witness $v\in J$ has at
most as much outgoing as missing mass inside $J$. In $S$, it misses
at least the $d$ opposite cells. Hence $w(O_v\cap(S\setminus J))\ge dm$.
Every one of those successors is a nonneighbor of $x$ in the cells
from $a+d$ through $a+2d$. See [ContactLast](DirectCH/ContactLast.lean).

Outside $S_a$ the outgoing mass of $x$ in $S$ is at most $dm$, and
the missing mass is at least $dm$. The weak law therefore restricts
to $S_a$ throughout $R_a$. At a local tie, $x$ hits the next $d$
cells in full and receives from the preceding $d$ cells in full.
Induction gives such a representative $x_a$ that meets the shifted
test on $R_a$ and either belongs to $S_a$ or receives from $S_a$.

## Paying for vertices across cells

For fixed $y\in R$ let $P=\{a:x_a\to y,\ y\notin R_a\}$ and let $J$
be the labels hit by $y$ in $S$. A label in $J$ cannot advance to a
label of $P$ in one interval step, by the full incoming contacts and
the prohibition of triangles.

Suppose $|P|>d$. [ContactBand](DirectCH/ContactBand.lean) shows that
$J$ fits in a window $[a,a+d]$ ending at an occupied label, with one
exception. Two separated occupied labels would force two disjoint
missing windows costing at least $2dm$. Since the two cells together
weigh only $2m$, both must be hit in full. This contradicts membership
of one of the two labels in $P$ by the representative's own-cell
contact. See [ContactPair](DirectCH/ContactPair.lean).

In the window case $y\in R_a$, so $a\notin P$. If $a$ is occupied,
the two endpoints confine $P$ to the $d$ preceding labels. Otherwise
$y$ has no exits to $S_a$. Its local inequality is a tie, so it hits
all of $S_{a+1}$ and $a+1\notin P$. The same confinement follows,
again a contradiction. This proves $|P|\le d$ in
[ContactCharge](DirectCH/ContactCharge.lean).

Sum the shifted tests of the representatives. Their disjoint sets cost
at most $z(R)$ in total and all exterior contributions cost at most
$3d\,z(R)$. One of the $3d+1$ representatives passes the full test.
[ContactTally](DirectCH/ContactTally.lean) formalizes the count.

The remaining cutoff-three case has no nonzero weak law in either
direction. The argument does not rule out that case or settle the
higher cutoffs.
