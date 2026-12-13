# A signed linear test for CH(3)

**The universal construction is open.** [TangentLinear](DirectCH/TangentLinear.lean)
proves `literal_CH3_of_linear_test`. Its hypothesis involves only
linear feasibility problems with integer coefficients on each graph.
There is no parameter search in this test.

As in [TangentThree](TangentThree.md), it is enough to treat prime,
strongly connected, completed 3-free graphs through the specified order.
Either orientation may be used. Set
$$
H=I+3A-J,\qquad F=I+2A+A^\top-J.
$$

## What to construct

One can give a nonzero **signed** common right null vector of $H,F$.
Otherwise look for **two signed matrices** $C,B$ and form
$$
U=CH+HB,\qquad W=CF+FB.
$$
Require $U\le0$ entrywise, with one of the following two conditions.

* **Controlled asymmetry.** $U\ne0$ and
  $U^\top+2(W-W^\top)\le0$ entrywise. In particular, $W$ may be
  **any symmetric matrix**. Its entries can have both signs.
* **Two nonpositive images.** $W\le0$ entrywise and at least one
  of $U,W$ is nonzero. This allows $U=0$.

These are separate feasibility tests. For example, in the first case
replace $U\ne0$ by $\sum_{ij}U_{ij}\le-1$ by homogeneity.
For a common null vector one can normalize a nonzero coordinate to one.

The [earlier simultaneous probability](RowThree.md) is included. More
generally any signed $z\ne0$ with $Hz,Fz\le0$ suffices. If both vanish
use the common kernel. Otherwise put $z$ in one column of $B$ and set
everything else to zero. This is `pass_of_signed`. In particular,
the new test accepts a certificate that need not be a distribution.

## Where the contradiction comes from

By the previous descent, a failure forces two **distinct**, strictly
positive probabilities $x,y$ with
$$
M_s x=0,\quad y^\top M_s=0,\qquad
M_t=(1-t)H+tF,\quad 0\le s<1.
$$
Both kernels are lines. A nonzero common null vector belongs to both
lines because $M_{3-s}=M_s^\top$, forcing equality after normalization.

For arbitrary $C,B$, evaluate $CM_t+M_tB$ first between $y,x$ at $s$
and then between $x,y$ at $3-s$. Both evaluations vanish. With
$$
a=y^\top Ux,\quad b=y^\top Wx,\quad c=x^\top Uy,\quad d=x^\top Wy,
$$
[TangentActions](DirectCH/TangentActions.lean) proves
$$
(1-s)a+sb=0,\qquad (s-2)c+(3-s)d=0.
$$
The second equation uses only transposition. No graph bound at
$3-s$ is needed.

If $U\le0$ is nonzero, strict positivity of both laws gives $a,c<0$.
At zero the first equation is already impossible. Otherwise $b>0$,
whereas $d=(2-s)c/(3-s)\le c/2$ since $s<1$.
The asymmetry bound gives $c+2(b-d)\le0$, hence $b\le0$, a contradiction.
The nonpositive case gives $b\le0$ directly. If $U=0$ and $W\le0$
is nonzero then $d<0$ contradicts the second equation even at $s=0$.

## Exact control

Run [check_tangent_linear.py](check_tangent_linear.py) on Colab with
[check_tangent_three.py](check_tangent_three.py) and
[check_skew_three.py](check_skew_three.py). On the 10-vertex prime control
with distinct positive laws at $1.444<s<1.445$, the first certificate is
$$
C=(e_1+e_8)(e_1-e_2)^\top,\qquad B=0
$$
with zero-based indices. The second certificate has $-4\le U_{ij}\le0$
and $W=W^\top$ with minimum $-2$ and maximum $2$.

This example also rules out requiring $B=C^\top$ in the symmetric test.
Indeed in that case $CM_t+M_t B=(1-t/3)U+(t/3)U^\top$ for **all** $t$.
A nonpositive nonzero $U$ contradicts the two positive laws even at
the root above one. Independent left and right multipliers avoid that
obstruction. The examples do not separate the full test from every
possible simultaneous probability on the same graph.
