# Fractional column covers and the first-band bound

This continues [CrossCuts](CrossCuts.md). The quantitative exclusion
at three uses proper-support minimality. Finding a paying direction in
the remaining cases is open.

## What the dual has to pay

Fix a separation $t$, its complementary separation $s=q-1-t$, and
the band $E_t$. Put $P=D^t$ and $Q=D^s$ for the walk relations.
Let $X$ attain the forward deficits $b_i$ under $P$, and let $c_j$
bound the backward deficits under $P^\top$. Use the same vertex weights
$w$ on both sides. Write $F=\sum_i w_i b_i$ and $G=\sum_j w_j c_j$.
For each head $j$ and subset $T$ of the tails entering $j$ in $X$ put

$$
h_j(T)=w\{l:(j,l)\in E_t,\ \exists i\in T,\ lQi\}.
$$

[CrossCover](DirectCH/CrossCover.lean) proves the following equivalence
for every real $r$, including $r=0$.

* Every nonnegative price vector $a$ and nonnegative overload vector
  $d$ satisfying $a(T)\le h_j(T)+d_j$ on every such cut satisfies
  $\sum_i a_i b_i\le r+\sum_j w_jd_j$.
* There are nonnegative weights $z_{j,T}$ satisfying
  $$
  \sum_T z_{j,T}\le w_j,\qquad
  \sum_{j,T:i\in T} z_{j,T}\ge b_i,\qquad
  \sum_{j,T}z_{j,T}h_j(T)\le r.
  $$

The column supply constraint comes from allowing a priced overload.
The earlier zero-overload problem has no such dual constraint.
`cover_of_upper` uses a finite minimax game with a homogenizing
coordinate. A separate row rules out a zero coordinate in a strict
failure. The column bounds force the normalizing probability to be
positive, so no limit argument or strict positivity of the fees is
needed.

Write $m(S)=\sum_{(i,j)\in S}w_iw_j$. The pruning inequality in
[CrossDiscount](DirectCH/CrossDiscount.lean) gives the first assertion
with $r=G-(m(A)-m(E_t))$. Therefore `cover_budget` proves that a
cover exists at that cost bound. Any lower bound of $G+r_t$
on every such cover gives $m(A)+r_t\le m(E_t)$. We can sum these
bounds across separations, even if some $r_t$ are negative.
`literal_CH_of_cross_covers` records the remaining sufficient hypothesis
on the stable first failure. It allows either orientation and either
shifted inverse sum.

## Collision at three

Take $q=3$ and $w=(I+3A-J)^{-1}\mathbf 1$ on a completed first
failure. Now $X$ and $Y$ maximize the forward and backward deficits,
respectively. Here $Y$ is written in original arc order. Set
$C_i=\{j:(i,j)\in X\cap Y\}$ and let $d_i$ be the forward deficit
restricted to $C_i$. For every nonempty $T\subseteq C_i$, proper
support minimality and the definition of $d_i$ give

$$
w(T)-w(R_i(T))\le
\min\left\{d_i,\frac{w(T)-w_i}{3}\right\}
\le \frac{d_i}{3d_i+w_i}\,w(T).
$$

At general $q$ the same estimate with $q$ replacing $3$ holds for
the first band. `first_last` applies it to the cover for the opposite
end of the range of separations.

For the cutoff-three test set
$\rho_j=\max(\{0\}\cup\{d_i/(3d_i+w_i):j\in C_i\})$
and $a_j=(1-\rho_j)w_j$. These prices cover the restricted rows.
`Best.discount` extends the result to the entire reversed selection
by submodularity. Applying weak duality to the reverse cover and
using $m(A)-m(E)=\sum_i w_i$ gives `three_gap` in
[CrossCollision](DirectCH/CrossCollision.lean),

$$
\boxed{\sum_i w_i+\sum_j a_j c_j\le F.}
$$

Consequently $F\le\sum_j a_jc_j$ gives a contradiction, even for a
nonempty overlap. Taking the uniform choice $a_j=2w_j/3$ gives the
simpler `exclude_dominant` case $3F\le2G$. Both conclusions require
the forward equalizer of the first failure. One cannot reverse the
graph in this argument and keep the old equalizer without checking
the first-band hypothesis again.

## Exact checks and the limit of price reductions

Run [check_cross_cover.py](check_cross_cover.py) on Colab with
assertions enabled. On the 28 cutoff-three controls from the earlier
checker, 18 pass the simple comparison $3F\le2G$, and 24 pass the
first-band formula. The checker verifies the child bound directly
on the tested subsets. For the opposite direction it uses the
elementary discount $\min(1,d_i/\min_{j\in C_i} w_j)$ on nonempty
rows, which requires no reversed child bound. One of the two explicit
prices pays on all 28 inputs. The controls have negative shifted
margin. The calculations only test the comparisons.

The order-14 control `BLOCK` has a proper module
$M=\{0,7,8,9,10,11,12,13\}$. Its integer weights give $F=578619$,
$G=577371$. For the computed selections, even optimizing over all
$0\le a\le w$ with nonnegative overloads cannot pay either direction.
Indeed for any tested cut at $i$, the loss in the objective is at least

$$
\min(w_i,\min_{j\in T} b_j)\,[w(T)-h_i(T)]_+,
$$

where $b$ is the demand vector on the priced side. This follows
because the reductions on $T$ plus the overload at $i$ must cover
the shortfall. In the direction with a lead of $F-G=1248$, column
6 and $T=M$ already cost $135\cdot34=4590$. In the other direction
there is no lead, and column 0 with $T=\{6\}$ costs at least 3366.
Allowing increases achieves an exact surplus of 1806 in each
direction. The checker includes both price vectors and checks every
column subset. The example does not settle the corresponding question
for prime graphs.
