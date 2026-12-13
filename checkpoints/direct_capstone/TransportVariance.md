# Reweighting opposite arcs by the imbalance at their endpoints

[TransportEndpoints](DirectCH/TransportEndpoints.lean) and
[TransportVariance](DirectCH/TransportVariance.lean) prove a sufficient
condition for a small shifted row. The condition survives all ten
[reversal controls](TransportReversal.md) in both orientations. The
universal inequality required for literal CH remains open.

[Matched and unused requests](TransportFlow.md) uses a lower bound on
first-band prices and permits independent endpoint budgets. It handles
the 44-vertex example below in both directions.

## The bound for independent weights

Let $D$ be $q$-free, $q\ge3$, and write $A$ for adjacency and $E$ for
the ordered distinct nonedges. Let $w>0$ and put
\[
   O=Aw,\quad I=A^\top w,\quad H=\mathrm{Id}+qA-J,\quad
   s=(q-1)O-I=Ew+Hw .
\]
Use the [same links](TransportAffinity.md) at each separation $t$.
The requests on the two copies of the arcs may now differ. Arc $i\to j$
on the left requests $a_i w_j$ and arc $k\to l$ on the right requests
$w_k b_l$, where $a,b\ge0$ are arbitrary. Suppose $d_t$ is a lower
bound on the cost of every nonnegative price pair $h,g$ with
$h_{ij}g_{kl}\ge 1$ on the links at $t$.

The price construction on the two distance bands charges $a_i w_k$
and $w_j b_l$ on the two diagonals. Since the bands are disjoint and
$E$ is symmetric, summing gives
\[
 \sum_t d_t \le a^\top E w+w^\top E b=(a+b)^\top(s-Hw).
\]
Thus $\sum_t d_t\ge(a+b)^\top s$ forces $(Hw)_i\le0$ at some
$i$ with $a_i+b_i>0$, provided $a+b$ is nonzero. This works for a
general positive vector $w$. Only the final application uses the
inverse equalizer.

## A fixed choice of the two endpoint weights

If some $s_i\le0$ the row is already small. Otherwise put
\[
 x_i=\frac{(q-2)O_i}{s_i},\qquad y_i=\frac{(q-2)I_i}{s_i},
 \qquad a_i=w_i x_i^2,\qquad b_i=w_i y_i^2 .
\]
Let $L$ denote the total loss from these requests and $V$ the following
measure of degree imbalance.
\[
 \begin{aligned}
 L&=(q-2)(a^\top O+b^\top I)-\sum_t d_t,\\
 V&=\sum_i w_i s_i\left[(x_i+1)(x_i-1)^2+(y_i+1)(y_i-1)^2\right].
 \end{aligned}
\]
Then
\[
 \boxed{L-V=(a+b)^\top s-\sum_t d_t\ \ge\ (a+b)^\top Hw.}
\]
Indeed $x^2(x-1)=(x+1)(x-1)^2+x-1$ and
$s_i(x_i+y_i-2)=q(I_i-O_i)$. The linear terms cancel because
$w^\top I=w^\top O$. This explains the squared factors in $a,b$.

The open direction is **$L\le V$ for a suitable choice of scores**.
Any such payment contradicts strict positivity of $Hw$.
The theorem `literal_CH_of_endpoint_variance` needs this only in
one orientation of a completed stable first failure where the two
older transport tests miss. In the forward direction use $w=H^{-1}\mathbf1$.
In the reverse direction use $w=H^{-\top}\mathbf1$ and reverse the arcs.
One can choose the [exact optimal scores](TransportReversal.md)
by successive minimum-ratio cuts when both requests are positive.

## What happens when the variance vanishes

With $s>0$ we have $V=0$ exactly when $O=I$. Then $x=y=\mathbf1$,
and there is no room for any loss. At cutoff three the existing
[contact theorem](DirectCH/ContactWeighted.lean) already rules this
case out on a first failure. More precisely, $Hw=\mathbf1$ gives
\[
                  (Ew)_i=2O_i-I_i-1 .
\]
If $O_i-I_i\le1$ for every $i$, then $Ew\le Aw$, which is the weak law
excluded by `ShiftFirst.no_base_three`. Consequently at least one
$i$ has $O_i-I_i>1$. Applying this to the reversed graph gives a
second witness for the reverse equalizer. In particular $L/V$ is
well-defined in both directions at a first failure at three.

## Why order minimality is essential

Testing arbitrary strongly connected, maximal three-free graphs with
positive equalizers gives a counterexample. Use the eleven bit rows
\[
 (10,1540,264,640,41,133,1041,322,593,1120,52)
\]
as a block $B$. Form $C_4[B]$ by replacing each vertex of a directed
square by $B$, keeping every join complete. This graph has 44 vertices.
Its shifted margin is negative. On the graph and its reverse, take
$w$ proportional to $(\mathrm{Id}+3A)^{-1}\mathbf1$ with total one.

The [exact checker](check_transport_endpoints.py) marks twelve arcs
in each block and uses price $5/6$ on them, $6/5$ on their partners
and one elsewhere, on both copies. The marked arcs have no partners
among themselves. Every link has price product at least one.
The price cost is smaller than $(a+b)^\top s$ by **more than $1/2100$**
in each orientation. Thus even optimal scores fail. In this construction
adding exterior mass to both loads reduces the relative imbalance.
No square through an internal arc can leave its block, so the cuts
on those internal arcs persist.

[TransportPrime](DirectCH/TransportPrime.lean) excludes this construction
at every cutoff. In fact let $S$ be any proper set with at least two
members, and $w$ any positive vector with $Hw>0$ on a first failure.
Restrict the prices to $S$. Minimality gives some $x\in S$ with
\[
 w_x+q\, w(N^+(x)\cap S)\le w(S).
\]
Move all of $w(S)$ to $x$. Its row does not decrease. Since another
vertex of $S$ now has weight zero, minimality again forces a nonpositive
row on the remaining support. That row must be outside $S$, at a
vertex $i$ missing $x$. Its lost mass satisfies
\[
                    q\, w(N^+(i)\cap S)\ge (Hw)_i>0 .
\]
In particular $i$ distinguishes $x$ from some $y\in S$. For the
inverse weights the right side is exactly one. Reversal gives the
same conclusion with all directions reversed. Each direction alone
excludes any proper nonsingleton module.

## Scope of the evidence

The checker also verifies the two separation conditions and a strictly
positive surplus for all ten earlier controls in both directions.
For each proportional block of requests of masses $M,N$, an integral
minimum cut certifies the flow and the checker rounds $2\sqrt{MN}$
down. Discarding links across a split only weakens this lower bound.
The smallest certified surplus exceeds $0.00282$ with total weight one.

The new root implication `literal_CH_of_separated_variance`
combines the two separation conditions, the contact gap, both original
transport losses and stability. What remains is to construct payments
with $L\le V$ on at least one orientation under these hypotheses. The
finite checks provide no such universal construction.
