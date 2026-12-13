# From CH(3) to a singular matrix between CH and Seymour

**The universal bound remains open.** [SkewThree](DirectCH/SkewThree.lean)
proves `literal_CH3_of_skew`. Its hypothesis `Skew.Through n` is a
graph-only test on completed 3-free graphs through order $n$.
It does not assume a first failure, a nonnegative inverse or a
choice of cut prices.

For a 3-free digraph put
$$
H=I+3A-J,\quad K=A-A^\top,\quad
M_t=H-tK,\quad Q(z)=z^\top H z,\qquad 0\le t\le1.
$$
The first endpoint tests the shifted degree. The last endpoint is
$M_1=A-E$, where $E$ records distinct nonadjacent pairs. Weighted
Seymour from [SeymourPack](DirectCH/SeymourPack.lean) precludes
$M_1x>0$ for positive $x$.

## Two ways to exclude the same graph

A failure of literal CH(3) would force **one** completed 3-free
graph of at most the original order with both properties below.

1. At some $0<s\le1$ there are distinct nonnegative probability
   vectors $u,v$ with
   $$
   M_su=0,\qquad v^\top M_s=0,\qquad
   \boxed{v^\top A u\ge u^\top A v}.
   $$
   At least one earlier matrix $M_t$ with $0\le t<s$ is invertible.
   If $s=1$, both $u$ and $v$ have a zero coordinate, possibly at
   different vertices. This is `Skew.Crossing`. The name does not
   assert a simple root or a sign change of the determinant.

2. For **every** finite $c\ge0$ there are $0\le r<1$ and $x,y>0$
   with
   $$
   M_r x=\mathbf 1,\quad M_r^\top y=\mathbf 1,\quad
   \sum x_i=\sum y_i=W,\quad Q(y-x)>c W .
   $$
   In fact $Q(x)=Q(y)=W$ and $Q(y+x)<(4-c)W$.
   The parameter and the equalizers may vary with $c$.

Thus one can rule out the first property or prove a finite upper
bound for $Q(y-x)/W$ on graphs that have it. The constant may depend
arbitrarily on the graph. The reduction includes multiple roots and
limits in which either vector has zeros.

## Why the bound would suffice

[SkewFirst](DirectCH/SkewFirst.lean) minimizes the order across
**all** parameters at which some positive vector gives strictly
positive rows. A literal counterexample starts at zero. After
minimization the starting parameter $t$ can be different. Completing
the graph preserves strictness since the two arc coefficients
$3-t$ and $t$ are nonnegative.

At any strictly feasible parameter of that graph, $M_r z\ge0$
forces $z\ge0$ even for signed $z$. Otherwise move along a positive
strict vector to the boundary of the orthant. Restricting to the
positive coordinates gives a smaller strict example. Consequently
the matrix is invertible and its inverse is nonnegative. Row and
column sums of the inverse supply $x,y>0$.

[SkewBarrier](DirectCH/SkewBarrier.lean) fixes $b=c+1$ and a constant
$a>0$ large enough for the starting vector after scaling. Maximize $r$
subject to $z\ge0$, $M_r z\ge\mathbf1$, $\sum z_i\le a\exp(br)$.
Compactness gives a last feasible parameter, at least $t$ and
strictly below one. At this parameter the equalizer $x$ fits the same
bound since the inverse is nonnegative.

[SkewStep](DirectCH/SkewStep.lean) solves $M_r d=Kx+\mathbf1$. Then
$$
M_{r+h}(x+h d)=\mathbf1+h(\mathbf1-h Kd),\qquad
\sum_i d_i=W+y^\top Kx.
$$
For all sufficiently small positive $h$, the vector stays positive
and the rows stay above one. If $y^\top Kx\le cW$, its total mass
grows by a factor at most $1+bh\le\exp(bh)$, contradicting maximality.
No derivative of an optimizer is needed.
[SkewContrast](DirectCH/SkewContrast.lean) uses
$M_r-M_r^\top=(3-2r)K$ to obtain $Q(y-x)=(3-2r)y^\top Kx$.

[SkewLimit](DirectCH/SkewLimit.lean) normalizes both vectors by $W$.
Among normalized pairs with common row value $e\ge0$, parameter at
least $t$ and nonnegative difference energy, minimize $e$ on a compact
set. The difference energy is bounded there. Its ratio to $e$ can be
arbitrarily large by the preceding step, so the minimum is zero.
Invertibility at $t$ gives $s>t$. Equal null vectors would also be
annihilated by $K$ and hence by $M_t$. The sign of the directed arc
comparison follows from the same difference identity at value zero.

Finally [SkewContact](DirectCH/SkewContact.lean) excludes a positive
right null vector at one. The coupled contact law gives a probability
$p$ with $p^\top H\le0$ and $p^\top M_1=0$. By linearity this rules
out strict feasibility throughout the interval. Reversing the
orientation excludes a positive left null vector as well.

## Exact controls

Run [check_skew_three.py](check_skew_three.py) on Colab. The checker
uses exact polynomial root isolation on a first set of 25 graphs, including
the 20-vertex price obstruction. Six pencils each have a single root
in $(0,1]$. For each such root, two cofactors in a column of the
adjugate of the matrix or its transpose have opposite signs throughout
the isolating interval. The nonzero cofactor gives corank one, so one
required nonnegative null vector is impossible. The other 19 pencils
have no root in that interval.

Three further completed 3-free graphs show why the signed arc test
matters even after both support tests. In each case the only root
in $(0,1]$ is one, both null spaces are one-dimensional, and their
probability vectors have zeros. The exact sign is wrong for a crossing.

| Order | Right support | Left support | $v^\top A u-u^\top A v$ |
|---:|---:|---:|---:|
| 8 | 7 | 7 | $-1/49$ |
| 9 | 4 | 4 | $-3/16$ |
| 21 | 13 | 20 | $-57/2975$ |

The simpler conjecture that the game value always increases is false.
On the 11-vertex control with masks
$(10,1540,264,640,41,133,1041,322,593,1120,52)$, the normalized
positive left and right strategies give values
$-492271/2952242$ at zero and $-5712641377865/34245857413838$
at $1/10$. The latter is smaller. Both are negative.
