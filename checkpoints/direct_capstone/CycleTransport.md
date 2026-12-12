# Matching positions on short closed walks

[Two allocations on opposite arcs](TransportAffinity.md) sharpens the
quadratic loss on unbalanced blocks, proves a sufficient condition in
terms of weighted return counts and gives a second choice of prices
at a first failure.

Two arcs need not be adjacent to be matched. At cutoff $q\ge3$ let
$A$ be the arcs and let $t$ range from $1$ through $q-2$. A plan sends
nonnegative amounts $f_t(ij,kl)$ between arcs, supported on
\[
 i\to j\ \xrightarrow{\ t\ }\ k\to l\
          \xrightarrow{\ q-1-t\ }\ i .
\]
An arrow with a number denotes a walk of exactly that length. Write
$L_t(e)=\sum_z f_t(e,z)$ and $R_t(e)=\sum_z f_t(z,e)$. Different
positions can use different plans.

## The unweighted theorem

On every $q$-free digraph of order $n$ and minimum outdegree at least
$r$, **every plan** satisfies
\[
 \boxed{
 \sum_{t=1}^{q-2}\sum_{e\in A}
   \big((1-L_t(e))^2+(1-R_t(e))^2\big)
       \ \ge\ 2n(1+qr-n).}                                      \tag{1}
\]
Thus for $q=\lceil n/r\rceil$ a strict upper bound below the right
side proves literal CH. [SquarePlan](DirectCH/SquarePlan.lean)
contains both statements.

At three, take a single symmetric assignment between opposite arcs
of directed squares. It suffices to have
$\sum_{e\in A}(1-L_1(e))^2<n$ whenever $n\le3r$. In particular a
perfect fractional matching of these arcs, or one leaving fewer
than $n$ arcs uncovered and giving all other arcs load one, suffices.
See [SquareClose](DirectCH/SquareClose.lean).

The estimate allows nonintegral loads, unequal loads and unused arcs.
Constructing a plan with sufficiently small error in general remains open.

## Why reciprocal prices exist

Consider a finite set of sources $X$ with positive weights $w$.
Let $c(T)$ be the total price of the targets of $T$.
Pick a nonempty $T\subseteq X$ maximizing
\[
                      \frac{c(X)-c(X\setminus T)}{w(T)}.
\]
Give its members that rate, record the witness $X$, remove $T$
and repeat on the remaining sources. Each rate is nonnegative.
The cost drops telescope to $\sum_{j\in X}w_j h_j=c(X)$.
For each source $j$ its witness $U$ contains $j$ and satisfies
\[
            c(U)-c(U\setminus B)\le h_j w(B)\qquad (B\subseteq U).
\]
[SquareRate](DirectCH/SquareRate.lean) proves the construction for
any monotone cost with $c(\varnothing)=0$.

Fix a position $t$. For the row of $i$, take sources $j$ with
$i\to j$ and targets $k$ reachable from $j$ in $t$ steps such that
$(i,k)$ belongs to the allowed diagonal mask. For the column of $l$,
take sources $k$ with $k\to l$ and targets $j$ that reach $k$ in
$t$ steps with $(j,l)$ in the mask. Use $v$ on $j$ and $u$ on $k$
in both calculations. The resulting rates are $h_{ij},g_{lk}$.

If $f_t(ij,kl)>0$, take the corresponding witnesses $U,W$.
Let $X\subseteq U$ and $Y\subseteq W$ be precisely the points
incident to at least one $t$-step transition from $U$ to $W$.
Both sets are nonempty. Every such transition completes a closed
walk using the same return from $l$ to $i$. Thus both diagonals are
allowed. Removing $X$ from $U$ loses every target in $Y$.
Removing $Y$ from $W$ loses every target in $X$. Hence
\[
        u(Y)\le h_{ij}v(X),\qquad v(X)\le g_{lk}u(Y),
        \qquad h_{ij}g_{lk}\ge1 .
\]
This is [SquarePrice](DirectCH/SquarePrice.lean). It only needs a
condition on the two masks for the linked rows.

## Paying for squared errors

For each used pair, $\sqrt{h_{ij}}+\sqrt{g_{lk}}\ge2$. Multiply by
the sent amount and sum over all pairs. For every requested mass $c>0$
and actual load $m$, completion of the square gives
\[
 c+2m(\sqrt h-1)\le ch+(c-m)^2/c .
\]
The two linear terms together contribute a nonnegative amount.
The terms $ch$ sum to at most the prices of the respective masks.
[SquareRoute](DirectCH/SquareRoute.lean), [SquareEnergy](DirectCH/SquareEnergy.lean)
and [SquareOpposite](DirectCH/SquareOpposite.lean) prove the resulting
inequality for four independent price vectors.

The mask at position $t$ contains the distinct nonadjacent pairs
connected by a walk of length $t+1$ forward and $q-t$ backward.
A shorter forward walk would close a walk of length at most $q$.
Consequently these masks are disjoint over $t$ and their total
capacity is bounded by that of the ordered nonedges $E$.
See [SquareBand](DirectCH/SquareBand.lean).

Take arc requests $c_{ij}=u_i v_j$ at both margins.
Denote the two summed errors over all positions by $\mathcal D$.
With $A$ and $E$ also denoting their indicator matrices this gives
\[
             2(q-2)u^\top A v\le u^\top E u+v^\top E v+\mathcal D.
\]
Unit prices give (1) since $|E|=n(n-1)-2|A|$.

## The shifted inverse test

At a first shifted failure put $H=I+qA-J$, $w=H^{-1}\mathbf1$,
$p=H^{-\top}\mathbf1$. Both vectors are positive with common total $T$.
Use $u=p,v=w$. By the two shifted equations the last comparison becomes
\[
             \mathcal D\ \ge\ 2T+\frac{q-2}{q}\sum_i(p_i-w_i)^2 .
\]
[SquareInverse](DirectCH/SquareInverse.lean) proves the identity and
the bound. `literal_CH_of_inverse_transport` reduces the full
conjecture to paying the errors from the separation term alone on
saturated first failures.

## Controls

The [exact checker](check_cycle_transport.py) uses integral network
flows and rational arithmetic. On the tight circulant of order $qr+1$
pair step $s$ with step $r+1-s$, using jumps of $r$ in the other
$q-1$ positions. This fills both margins at every position and
partitions the gaps. Colab checked $3\le q\le10$, $1\le r\le9$.

For the square tests the checker minimizes the weighted squared error
and verifies the signs of all feasible coordinate derivatives, with
zero derivative on the positive entries. Convexity makes this a global
certificate. The two margins coincide by symmetry and uniqueness of
the optimal loads. The table reports the optimal **one-sided** error
minus $\|p-w\|^2/6$ after normalization to total one.

| Order | Common shifted margin | Error minus separation term |
|---:|---:|---:|
| 15 | $-0.003792$ | $+0.001120$ |
| 19 | $-0.000404$ | $-0.000013$ |
| 22 | $-0.001031$ | $+0.000611$ |

In particular the proposed upper bound fails without the first-failure
hypotheses. On the 27-vertex triangle control all unit requests are
matched exactly while $3|A|-n(n-1)=27$. Dropping the exclusion of
shorter walks would therefore make (1) false. None of these numerical
results are premises of the Lean proofs.
