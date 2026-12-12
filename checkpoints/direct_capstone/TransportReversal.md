# Exact transport prices and a reversal test

The two [transport tests](TransportAffinity.md) can fail simultaneously
on a prime, strongly connected, maximal triangle-free orientation with
positive forward and reverse equalizers. This refutes the extension to
arbitrary positive equalizers. The version on first shifted failures
remains open. The counterexample has negative shifted margin.

[Endpoint variance](TransportVariance.md) gives a different choice of
requests that passes all ten controls below. A four-block example
forces a restriction on the proposed extension to larger graph classes.

## Computing the sharp score

Fix one separation. Let $X,Y$ be the two sets of arcs, $R$ the partner
relation and $a,b$ the positive requests. The score is the minimum of
\[
                  \sum_{i\in X}a_i h_i+\sum_{j\in Y} b_j g_j
\]
over $h,g\ge0$ satisfying $h_i g_j\ge1$ on each link $iRj$.
There is an exact finite procedure.

1. Pick a nonempty $U\subseteq X$ minimizing $b(N(U))/a(U)$,
   write $W=N(U)$, and let $s$ be the square root of that ratio.
2. Add $2\sqrt{a(U)b(W)}$ to the score. Remove $U$ and $W$.
   Repeat on the remaining graph until the left side is empty.

[TransportMinimum](DirectCH/TransportMinimum.lean) proves that
successive ratios cannot decrease. Indeed, a cheaper residual cut
could be added to the first cut to improve its ratio. On $U,W$ the
one-sided expansion inequality gives the stated contribution as a
lower bound. For the matching upper bound assign $h=s$ on $U$ and
$g=1/s$ on $W$. When $s=0$, $W$ is empty. Any targets left over
at the end take price zero. Each link joins either a single block
or a later source to an earlier target, so its product is at least
one. [TransportOptimum](DirectCH/TransportOptimum.lean) proves
existence, attainment and exactness. This also proves independence
from tie breaking.

## A two-arc obstruction at order eleven

Number vertices from zero, with bit $j$ of a row indicating arc $i\to j$.
The rows are
\[
       (14,1796,264,640,41,133,1041,322,592,1120,52).
\]
Put $H=I+3A-J$ and take the positive integer vectors $p,w$ in
[TransportEleven](DirectCH/TransportEleven.lean). Both sums are
$T=2731903$. They satisfy $Hw=H^\top p=-377030\mathbf1$.
Writing $x=p-w$, we have
\[
            D=\|x\|^2=123775258932,\qquad Q=x^\top Hx=65293997220.
\]

For $0\le t\le1$, set $u=(1-t)p+tw$ and $v=(1-t)w+tp$.
The loss is $L=2u^\top Av-d$ for a valid score $d$.
The proposed allowance is
\[
          3L\le (1-2t)^2 D - 2(2t-t^2) Q.                          \tag{1}
\]
To obtain it, write $E=J-I-A-A^\top$ and $Hw=H^\top p=m\mathbf1$.
Expanding $3(2u^\top Av-u^\top Eu-v^\top Ev)$ gives $6mT$ plus
the right side of (1). Dropping $6mT$ would contradict a positive
margin via the transport inequality. The separate and averaged
tests are $t=0$ and $t=1/2$.

Let $S=\{(1,10),(6,10)\}$. Its opposite arcs on directed squares are
\[
                    N=\{(2,8),(4,0),(5,0),(5,7)\}.
\]
Use reciprocal prices $1/2$ on $S$, $2$ on $N$, and one elsewhere
on both copies. [TransportDefect](DirectCH/TransportDefect.lean)
then gives $L\ge c(S)-2c(N)$ for $c_{ij}=u_i v_j$. Three times
this lower bound minus the right side of (1) is
\[
     101886868926 -109501304895t -675965466756t^2.
\]
It is positive up to $t=1/5$. From $1/5$ through one we have
$(1-2t)^2\le2t-t^2$ and $D<2Q$, so even $L\ge0$ suffices.
[TransportMix](DirectCH/TransportMix.lean) verifies the strict
failure of (1) **for every mix and every valid score**.

## Why maximization matters

For a first shifted failure at cutoff $q$ now use $H=I+qA-J$,
$P=H^{-1}$, $w=P\mathbf1$, $p=P^\top\mathbf1$, $T=\sum w$.
These are the unnormalized inverse prices with $Hw=\mathbf1$.
Among completed first failures at this order and cutoff choose
one with least $T$. Its normalized margin is $1/T$.

Suppose another $q$-free relation on the same labels admits $y>0$
of total $T$ with $H'y\ge\mathbf1$ and some strict row. Completion
only improves the rows. The completed relation is again a first
failure. Its nonnegative inverse gives $y\ge(H')^{-1}\mathbf1$,
with strict inequality somewhere because the original vectors
have distinct images. This contradicts minimality of $T$.
[TransportStable](DirectCH/TransportStable.lean) proves this argument.

At the eleven-vertex control, reversing $2\to3$ preserves
three-freeness and raises the minimum of $(I+3A)w$ from $2354873$
to at least $2403454$ at fixed total, using a different positive
vector. Lean checks the comparison directly. This improvement
does not produce a positive shifted margin.

## A move with three columns

Choose distinct $i,j,k$ such that reversing $i\to j$ is legal.
For $b\ge0$ define
\[
 a=\frac{p_i+b p_k}{p_j},\qquad z=P_{\cdot i}+bP_{\cdot k}-aP_{\cdot j},
 \qquad R=1-qz_j .
\]
Test
\[
 R>0,\qquad Rw+q w_j z>0,\qquad Rw_i+q w_j z_i>a w_j.             \tag{2}
\]
These are affine tests on $b$ for a fixed triple. Take
$h=q w_j/R$ and $y=w+hz$. Then $\sum z=0$ and $h=qy_j$.
The change in row $i$ is canceled exactly by removing the arc.
At $j$ the new arc gives $q y_i>ha$. The extra row $k$ receives
$hb\ge0$. This is the improvement proved in
[TransportMove](DirectCH/TransportMove.lean).

The remaining question in `literal_CH_of_three_columns` is whether
a legal triple satisfying (2) always exists on a completed first
failure with both optimal transport losses above their allowances.
[TransportReversal](DirectCH/TransportReversal.lean) also accepts
an arbitrary improving price change on a legal single reversal.
Neither universal assertion has been proved.

## Exact checks

[The Colab checker](check_transport_reversal.py) includes eight
different labelled graphs from the search where both transport
tests fail. It checks strong connectivity, primality, maximality,
both losses and a reversal on each. Seven repairs use $b=0$.
The remaining order-twelve example uses $i=4,j=5,k=8,b=5$.

The converse experiment also matters. In a first exploratory sample
of 442 asymmetric controls, 402 admitted a verified two-column move
and 40 were verified using three columns. A further search targeting
failures of (2) found two controls where no move works. The checker
includes both. It intersects the strict affine inequalities for every
auxiliary vertex on each legal reversal, 14 arcs at order seventeen
and 20 at order thirteen. Both graphs pass the separate transport
test. Thus neither transport alone nor the move alone covers the
larger class of positive equalizers. The combined test survived these
examples. Only the eight simultaneous misses and the two controls
without a move are bundled here.

For these negative-margin controls the checker uses
$K=(I+3A)^{-1}$ and $w=K\mathbf1,\ p=K^\top\mathbf1$.
The zero-sum direction constructed with $K$ satisfies the same
equations for $H$ because $Jz=0$. All comparisons in the checker
are rational, with integer bounds on the square roots. No search
result is used as an assumption in Lean.
