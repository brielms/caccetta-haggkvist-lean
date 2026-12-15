# Using a step inside a block

**CH(3) remains open.** Two [four-step routes](DirectCH/TransitPaths.lean)
recover the walk construction on substitutions of the 13-vertex graph
where [four steps fail](DirectCH/OpenThirteen.lean). One step is an
edge within block 8. Its entrance and exit distributions may differ.
The inequality for this step is itself equivalent to the sharp weighted
degree bound when tested on four copies of a graph around a directed square.

## Pricing the step

Write $O_u=w(N^+(u))$ and $W=\sum w_x$. The price on an arc is
$$
 T_w(u,v)=2O_u+\psi_2(u,v)+O_v+w_v-W.
$$
[TransitSub](DirectCH/TransitSub.lean) calls a graph `Good` if
every strictly positive $w$ admits an arc with $T_w(u,v)\le0$.
`Through` asks the same question within one block, ignoring external
neighbors. These definitions impose no condition on a walk's endpoint
distribution.

The formula comes from replacing a three-step section of a walk by
an entrance, an internal edge and a departure. For a substitution let
$W_i$ denote the mass in block $i$, and $a_u$ the outgoing mass within
the block of $u$. On a crossing edge $u\to v$ from $i$ to $j$ the
[exact splitting formula](DirectCH/BlockTransit.lean) is
$$
 \psi^D_2(u,v)=\psi^B_2(i,j)+(a_u+w_u-W_i)+2a_v,
$$
where the base $B$ uses the block masses. On an internal edge $u\to v$
the corresponding formula is
$$
 \psi^D_2(u,v)=\psi^B_2(i,i)+\psi^{D_i}_2(u,v).
$$
The diagonal term is $2W(N_B^+(i))-W(N_B^-(i))$. It is a column
calculation and requires no self-loop. Adding the entrance adjustment
$2a_u$ and departure adjustment $a_v+w_v-W_i$ produces exactly $T^{D_i}_w$.

Applying the first formula to $T$ itself gives a second useful identity
$$
 T^D_w(u,v)=T^B_W(i,j)+(3a_u+w_u-W_i)+(3a_v+w_v-W_j).
$$
In particular `Good.subst` proves closure under substitutions with
the [internal column bound](OpenLinks.md#how-the-four-links-extend-to-substitutions)
$s_x+3s(N^-_{D_i}(x))\le1$ for a probability $s$ in each block.
Averaging shows that each block has a representative with
$3a_u+w_u\le W_i$. The same representative works at each visit.

## The two routes

Use zero-based labels in the [13-vertex graph](DirectCH/OpenThirteen.lean).
The quotient routes, each of mass one, are
$$
 3\to4\to1\to2\to5,\qquad 3\to7\to8\to8\to0.
$$
Counting the repeated 8 by the diagonal formula gives the total charge
$$
 (-1,0,-1,0,0,-1,-1,-1,0,-4,-5,-5,-5).
$$
In particular each terminal column has slack one. At an ordinary
internal visit the adjustment is at most zero by the representative
bound. At the initial vertex it is nonpositive, and at the final
vertex it is at most $2W_i/3$. Inside block 8 choose a real arc using
`Through`. Consequently the two lifted walks have nonpositive total
price for every positive price vector. If no four-link mixture existed,
[the sparse alternative](ArcProjection.md) would give a positive vector
charging **every** four-step walk at least one, a contradiction.

`Transit.open_of_through` proves this for any graph with the stated
route pattern and column inequalities. `Thirteen.restored` applies
it to the 13-vertex base. The substitution hypotheses include
3-freeness, correct edges between blocks and the internal column bound.
The following results supply the additional test on block 8.

* [TransitCycle](DirectCH/TransitCycle.lean) covers an internally closed
  directed cycle, allowing incoming arcs from elsewhere in the block.
  It also covers a mass-preserving permutation along arcs that have
  no common successor in the block.
* [TransitMatching](DirectCH/TransitMatching.lean) uses three arcs whose
  tails have disjoint internal outgoing neighborhoods. Each head must
  avoid sending arcs into the union. Select the tail of least outgoing
  mass. Three times that mass fits inside the union, while the chosen
  head spends outside it.
* [TransitTen](DirectCH/TransitTen.lean) uses the stationary obstruction
  [on ten vertices](DirectCH/PotentialTen.lean) as block 8.
  The four arcs of $1\to2\to4\to8\to9$ have total $T$ coefficients
  $(0,-3,0,0,0,-1,-3,-4,0,-1)$. Their sum proves `Ten.transit`.
  In the expanded graph each visit uses just one of those edges.
  `Ten.repair` works for arbitrary other blocks subject to the substitution
  hypotheses.

## A nonstationary example with 58 vertices

[The exact Colab checker](check_transit.py) replaces block 8 by the
ten-vertex graph and each of the other twelve blocks by a directed
square. Each of four copies of the first route uses a common offset
in the squares. Four copies of the second route do the same, each
with a different internal edge in block 8.

All eight walks together pay every column. Every arc has a common
successor. The checker gives $w\ge0$ and $h$ with
$\psi_2(u,v)+h_u-h_v\ge112$ on all 1,052 arcs, excluding stationarity.
It also checks a signed $y$ with $Cy\ge0$ and $y_0<0$, ruling out
the unit column at vertex 0. The example therefore lies outside the
full-frame class. Separate integer witnesses exclude stationary $T$
solutions on the six- and ten-vertex blocks. These explicit potential
checks are external to Lean.

## The exact connection to CH(3)

For every 3-free $H$ on `Fin n`, [TransitExit](DirectCH/TransitExit.lean)
proves `Transit.Four.iff_sharp`,
$$
 \operatorname{Good}(C_4[H])
 \quad\Longleftrightarrow\quad
 \forall w>0\ \exists u,\quad 3w(N^+_H(u))+w_u\le W .
$$
To see the forward direction, copy the same $w$ around the square
and write $F_u=3O_u+w_u-W$. A crossing edge has price $F_u+F_v$.
An internal edge has price at least $F_u$. A strictly positive degree
obstruction therefore prices every arc strictly positively.
For the converse sum arbitrary prices over the four copies of each
vertex, obtaining $z$. For any $u$, the four crossings that preserve
the label $u$ have total price $2(3z(N^+_H(u))+z_u-\sum z)$.
The two column calculations are checked in [TransitFour](DirectCH/TransitFour.lean).

`literal_CH3_of_four_transit` consequently suffices with `Good` on
$C_4[H]$ only for $H$ from `LeastSharpWeightedCH3`. **This premise
is open.** Invoking `Good.subst` there would require the internal column
bound on $H$ itself. Averaging against the failing weights would already
contradict their strict degree inequalities. The substitution theorem
does not furnish this missing bound.
