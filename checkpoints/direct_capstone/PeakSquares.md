# One positive Seymour score and the shifted cap

**CH(3) remains open.** [RowPeak](DirectCH/RowPeak.lean) forces
a single exceptional vertex at a first failure of the simultaneous
row problem. [PeakSquares](DirectCH/PeakSquares.lean) contradicts
these prices given a single semidefinite certificate. The missing
step is a general way to produce a certificate or exclude the prices.

Write $H=I+3A-J$ and $F=I+2A+A^\top-J=A-E$, with $E$ the indicator
of distinct nonneighbors. In comparison with [RowSquares](RowSquares.md)
the cap on $F$ drops from one to zero, except at a single vertex.

## What is forced in Lean

For every $r>0$ there are two nonnegative prices $x,y$ and a vertex $i$.

* $Hx\le\mathbf1$, $Fx\le0$, and $(1-H_kx)F_kx=0$ at every $k$.
* $Hy\le\mathbf1$, $H_i y<0$, $F_i y>0$.
  At all $k\ne i$ we have $F_k y\le0$ and $(1-H_k y)F_k y=0$.
* The change satisfies
  $$
                  \|F(y-x)\|^2 < r F_i y .
  $$

These are `RowTop.spike`. Consequently it suffices to exhibit, for each
possible $i$, multipliers $d$ with $d_i>0$ such that
$$
             \sum_k d_k(H_k y-1)F_k y\ge0
$$
whenever $y\ge0$, $Hy\le\mathbf1$, $H_i y\le0$, $F_i y\ge0$ and
$F_k y\le0$ off $i$. No sign is required on the other multipliers.
Only the term at $i$ would survive, and it is strictly negative.
This is `Separation.excludes`.

## Why a negative shifted score exists

Use [RowTop](DirectCH/RowTop.lean) with caps $(\mathbf1,0)$.
The strengthened `attained` theorem supplies the greatest feasible
price $x$ and a winning selector $B$ realizing it. Thus $H_k x=1$
on the set $T$ of selected shifted rows, and $F_k x=0$ elsewhere.
There is a strict price $z>0$ with $Bz>0$. Weighted Seymour implies
$T$ is nonempty.

Suppose $Hx\ge0$. Since $x^\top Hx=x^\top Fx\le0$, the price $x$
vanishes throughout $T$. Hence $x^\top Fz\ge0$. But
$$
                 F^\top x=2Fx-Hx\le-Hx ,
$$
so $x^\top Fz\le-z^\top Hx<0$. This proves $H_i x<0$ somewhere.

Raise just the Seymour cap at $i$ to $\epsilon>0$ and take the new
greatest price $y$. The old selector is still a winning matrix and
it used $F$ at $i$. Thus
$$
                   x\le y\le x+\epsilon B^{-1}e_i .
$$
For small enough $\epsilon$, $H_i y$ stays negative, forcing
$F_i y=\epsilon$. The box bounds every entry of $F(y-x)$ by a fixed
constant times $\epsilon$. This gives the squared estimate without
assuming that the winning selector stays the same or that $F$ is
invertible.

## One certificate for all vertices

Choose $d_i\ge1$, $a_i,b_i\ge0$ with $a_i+b_i>0$, a vector $z\ge0$
and entrywise nonnegative matrices $R,N,W,M$. For unrestricted
signed $u,t$ put $h=Hu$, $f=Fu$, and
$L=\operatorname{diag}(a)H-\operatorname{diag}(b)F+R$.
Require
$$
 \|Lu\|^2+f^\top N f+u^\top W(t\mathbf1-h)+u^\top M u+t z^\top u
 \le \sum_i d_i(h_i-t) f_i .
$$
This is an SDP. Move the square to a Schur complement with identity
block. The remaining coefficients are affine in the unknowns.
The linear-in-$t$ equality is $F^\top d+W\mathbf1+z=0$.

If $Fx\ne0$, evaluate at $(x,1)$. Every term on the right vanishes.
The left terms are nonnegative. At any $k$ with $F_kx<0$,
$H_k x=1$, forcing $(Lx)_k>0$. This excludes that case.

If $Fx=0$, evaluate at $(y,1)$ instead. The right side is at most
$-F_i y$. Only the $N$ term could be negative, and with
$c=\sum_{jk}N_{jk}$ it is at least $-c\|Fy\|^2$.
Use $r=1/(1+c)$ in the change estimate to contradict the bound.
The proof handles either case with the same certificate.

`literal_CH3_of_peak_certificates` permits this certificate, the
signed separation above, or either earlier test on each completed,
strongly connected prime graph through the target order.

## Exact irregular control

[check_peak_squares.py](check_peak_squares.py) verifies a certificate
on the 15-vertex graph of [RateThree](RateThree.md) with integers on
Colab. It uses $a=\mathbf1$, $b=z=0$, $M=0$. Let
$$
 p=(1,3,4,4,1,4,1,4,4,0,4,1,1,4,4)^\top .
$$
Here $Hp\le0$, $Fp\le0$ with disjoint negative supports.
Set $R=-(Hp)e_0^\top$ using zero-based indices. The seven entries of
$W$ satisfy $0\le W\le E\operatorname{diag}(d)$, so they lie solely
on nonedges. The eight entries of $N$ allow the two-sided estimate
above. The symmetric residual annihilates $p$. Its principal block
off coordinate zero has 14 strictly positive leading minors, and
$p_0=1$, proving positive semidefiniteness on the whole space.

There are two concrete barriers on the same graph. The checker supplies
integer vectors $v,y$ for both.

* The unshifted inequality $\sum_i d_i H_i u F_i u\ge0$ on $u\ge0$,
  $Fu\le0$ fails for **every** strictly positive $d$. At $u=p$ the
  products vanish. Along $p+\epsilon v$ the directional derivatives
  at $0,6,12$ are $-154,-312,-50$ and every other derivative is zero.
  The segment through $\epsilon=1/100$ stays feasible.
* On $u=y+kp$ for $k\ge100$, one has $u\ge0$, $Hu\le18\mathbf1$,
  $Fu\le0$. Every $(H_i u-18)F_i u$ is constant while
  $-\sum_i F_i u$ grows without bound. A positive lower bound proportional
  to the total deficit at fixed cap is impossible. The correction
  $L=H+R$ avoids this obstruction because $Lp=0$.

## A possible construction problem

For the checked support pattern, write $D=\operatorname{diag}(d)$,
$Z=ED-W$. Then $0\le Z\le ED$ and $Z\mathbf1=A^\top d$.
The quadratic test reduces to making
$$
 (A^\top D-Z)(I+3A)-F^\top N F-L^\top L
$$
positive semidefinite after symmetrization. The $J$ term cancels by
the row sums. The first task is to distribute each incoming mass among
nonneighbors within their capacities. That is possible at a positive
$d$ with $F^\top d\le0$. Choosing the distribution to control the
quadratic form simultaneously is open. The unrestricted Lean
certificate permits more general $W$ and zero entries in $a$.
