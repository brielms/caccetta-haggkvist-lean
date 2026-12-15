# Choosing the deleted set after seeing the prices

Let $G$ be a loopless digraph of order $n>0$, minimum outdegree at
least $r>0$, with $n\le 3r$. Write $A$ for its adjacency matrix,
$O_i$ and $I_i$ for its successors and predecessors, and $Z_i$ for
the other vertices nonadjacent to $i$ in both directions. Let $E$
be the symmetric matrix of these distinct nonneighbors.

## An all-order certificate

Give the rows arbitrary nonnegative prices $p_i$. Define
$$
 m_j(p)=p(Z_j)-p(I_j).
$$
After seeing $p$, choose a nonempty set $S$ of vertices to retain.
Require
$$
 \sum_{j\in S}m_j(p)\le0,\qquad
 |O_i\setminus S|\le47\quad(i\in S).
$$
If this is possible for every $p$, then $G$ has a directed cycle of
length at most $\lceil n/r\rceil$. This is
**literal_CH3_of_adaptive_omissions** in [GapPlay](DirectCH/GapPlay.lean).
There is no bound on the number of vertices deleted globally. For a
special case one may delete up to 47 vertices in total. Then the
best choice removes the largest positive margins, keeping at least
one vertex.

[GapRecursion](DirectCH/GapRecursion.lean) replaces 47 by recursion.
At a move, choose a finite nonempty family of nonzero nonnegative
vectors $f_a$. For every $p\ge0$ some member must have
$\sum_j f_a(j)m_j(p)\le0$. For each $i$ with $f_a(i)>0$, provide
child proofs for **every nonempty subset** of its successors on
which $f_a$ vanishes. Each child is strictly smaller since it
excludes $i$. Its family of vectors can be chosen independently.
The leaves use the established [small orders](DirectCH/RowOrders.lean).
**Plan.sound** and **literal_CH3_of_gap_plan** prove the recursion
valid. The universal existence of such plans is open.

## What is fixed

By **response_iff_mixture** in [GapColumnGame](DirectCH/GapColumnGame.lean),
the price test is equivalent to existence of a single probability
distribution $q$ on the profiles such that
$$
 w=\sum_a q_a f_a,\qquad Aw\ge Ew.
$$
Indeed the payoff against row $i$ is $((A-E)f_a)_i$, so the price
test says exactly that a pure response to every mixed row strategy
has nonnegative payoff. Apply finite minimax.

If $w_i>0$, some profile with $q_a>0$ has $f_a(i)>0$. Every
successor omitted by $w$ was also omitted by that profile.
[GapAdaptiveRows](DirectCH/GapAdaptiveRows.lean) uses this inclusion
to carry the child proofs through the mixture. The 47 case uses
[IntegralRows](DirectCH/IntegralRows.lean) on those children only.
If $G$ is 3-free, the [contact theorem](ContactZeros.md) applied
to $w$ with test vector $\mathbf 1$ then gives a row with
$3|O_i|+1\le n$, a contradiction. The usual cutoff argument
handles $n\le 2r$.

## Continuous discounts

[GapFractionalPlay](DirectCH/GapFractionalPlay.lean) proves
**literal_CH3_of_fractional_omissions**. Fix any real budget $b<48$.
For each nonnegative price vector $p$, choose arbitrary real discounts
$0\le d_j\le1$ with at least one zero. Require only
$$
 \sum_j(1-d_j)m_j(p)\le0,\qquad
 \sum_{j\in O_i}d_j\le b\quad\text{whenever }d_i<1.
$$
No finite list of choices is required. The same budget must work
for all prices.

To see why this suffices, write $w=1-d$ and choose a fixed
$0<t\le1$ with $b<48(1-t)$. Keep zero weights at zero. For a positive
weight with nonpositive margin, round up to one. For a positive
margin, round down to $t$ if $w_j\ge t$ and down to zero otherwise.
Each product $w_jm_j(p)$ can only decrease. At least one weight
survives. In any surviving row each omitted successor originally
cost more than $1-t$ in discounts, so there are at most 47. The
rounded vectors form a finite family on three levels, to which the
mixture argument applies. The rounded vector only needs the bound
on the number omitted. Its total discount can change.

## Two sets can beat every fixed set

[check_gap_omissions.py](check_gap_omissions.py) gives a strongly
connected oriented graph on 27 vertices with every outdegree 9.
It contains directed triangles. Its role is to compare certificates.
With zero-based indices take
$$
 S=\{5,9,10,12,13,14,22\},\qquad T=\{22\}.
$$
The vector $(A-E)(\mathbf1_S+\mathbf1_T)$ is entrywise nonnegative.
Consequently either $S$ or $T$ passes the price test, for every $p$.
The checker also proves by exhaustive branching that every nonempty
fixed set $R$ has a negative row in $(A-E)\mathbf1_R$. That row
alone supplies a price vector defeating $R$. Each branch uses the
exact upper bound obtained by retaining every undecided successor
and omitting every undecided nonneighbor. At an upper bound of zero
these choices are forced. This finite example is checked in Python,
separately from the general Lean proof.

## Poisson equation on a first failure

The [strong out-regular reduction](DirectCH/Q3ClosureCore.lean)
supplies a 3-free $r$-out-regular graph with $n\le3r$, strong
connectivity and the small-row conclusion on every nonempty proper
subset. This last condition pays for every omitted child. In
particular $Aw\ge Ew$ is impossible for any nonzero $w\ge0$.
Thus there is a single probability vector $p$ with $m_j(p)>0$ at
every vertex, by **GapPotential.strict**.

For the stationary distribution $\alpha$ of $A/r$, use all of $Z_i$
in the forcing, including vertices unreachable in two steps. By
[GapPotential](DirectCH/GapPotential.lean),
$$
 c=\sum_i\alpha_i(r-|Z_i|)
   =2r+1-n+\sum_i\alpha_i |I_i|\ge3r+1-n,\qquad
 h_i-\frac1r\sum_{j\in O_i}h_j=|Z_i|-r+c,\quad \min_i h_i=0.
$$
For $d_j\le r$ with strict inequality somewhere, use $w_j=r-d_j$.
[GapDiscount](DirectCH/GapDiscount.lean) proves $Aw\ge Ew$ is
equivalent to
$$
 r(h_i-c)\le \sum_{j\in O_i}(h_j-d_j)+\sum_{j\in Z_i}d_j
 \qquad\text{for every }i .
$$
For example $d_j=\min(h_j,r)$ makes both terms on the right
nonnegative. A first failure must violate that rule at some row.
[GapColumnBound](DirectCH/GapColumnBound.lean) gives both literal
bridges, via a column chosen after $p$ or via a discount vector.
The inequality for a suitable $d$ is unproved in general.

## Limit of a stronger numerical proposal

A tempting bound on arbitrary strongly connected 3-free out-regular
graphs is $n\min_j m_j(p)+2c\le0$ for every probability $p$.
The same checker verifies an exact counterexample at $(n,r)=(20,6)$
with value $3965286281955065/9977919019155882$. Replacing each vertex
by $C_7(1,2)$ and lifting each vector uniformly multiplies this value
by seven, exceeding even 2. Both graphs have $n>3r$. These examples
rule out the proposal on the unrestricted domain. They leave the
CH(3) range open.

## A limit for unequal positive unit loads

A different proposed estimate replaces the drift by the common mass
$W$ of strictly positive vectors $x,y$ satisfying $Ax=A^\top y=\mathbf1$.
The estimate is $W\min_j m_j(p)\le W-3$ for every probability $p$.
It fails on a strongly connected maximal 3-free graph even with
$x_i+(A^\top x)_i<4/3$ and $y_i+(Ay)_i<4/3$ at every vertex.

Use row masks $(18,132,200,17,32,70,137,24)$ on eight vertices.
Replace vertex $i$ by $C_{3k_i+1}(1,\ldots,k_i)$, with
$k=(2,2,2,1,9,7,6,4)$. Join the fibers completely along each original
arc. Distribute respective masses $(55,34,13,18,67,69,58,13)/327$
uniformly inside the fibers to obtain $p$. On the resulting 107 vertices
the exact checker gives
$$
 W=\frac{78824101}{24748906},\qquad
 \min_j m_j(p)=\frac{19}{327},\qquad
 W\min_j m_j(p)-(W-3)=\frac{60977}{578063733}>0 .
$$
The graph has nontrivial modules and $W>3$. This does not refute a bound
restricted to prime graphs or the minimal case $W\le3$.
