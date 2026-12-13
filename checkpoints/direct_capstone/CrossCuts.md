# Paying for a cut using the opposite columns

[CrossCut](DirectCH/CrossCut.lean) and [CrossPayment](DirectCH/CrossPayment.lean)
give a certificate for a small row at any cutoff. [CrossOverlap](DirectCH/CrossOverlap.lean)
proves an unconditional case where no search for prices is needed. The general
selection problem remains open.

## What cancels

At $q=3$, fix positive vertex weights $w$. Write $A$ for the arcs,
$E$ for the ordered nonedges and $m(S)=\sum_{(i,j)\in S} w_iw_j$.
For $X\subseteq A$ put

$$
R(X)=\{(i,k)\in E:\exists j,\ (i,j)\in X,\ j\to k\},\qquad
f(X)=m(X)-m(R(X)).
$$

Write $g$ for the same function with the graph reversed, reading its
argument in the original arc order. Choose maximizers $X$ of $f$ and
$Y$ of $g$ by maximizing separately in each row. Let $C=X\cap Y$.

The key estimate, in the notation above, is

$$
\boxed{2(m(A)-m(E))\le
\max_{T\subseteq C} f(T)+\max_{T\subseteq C}g(T).}
$$

Here is the cancellation. Apply asymmetric pruning to the reversed
copies of $X$ and $A$. A conflict between $i\to j$ and $k\to l$
forces $j\to k$ and $l\to i$. The two diagonals are in $E$ and
$R(X)$, respectively. The row deficits on the two copies are bounded
by $\max_{T\subseteq X}g(T)$ and $g(Y)$. Thus

$$
m(A)-m(E)+f(X)\le g(Y)+\max_{T\subseteq X}g(T).
$$

Coverage is submodular, so $g(T)+g(Y)\le g(T\cap Y)+g(T\cup Y)$.
Maximality of $Y$ lets us replace $T$ by $T\cap Y$ without losing
anything. Adding the reversed inequality cancels both full deficits.
In Lean these steps are `compare`, `Best.restrict` and `overlap`.
The argument for $q=3$ can take all of $E$ as the mask. The general
statement also works with smaller masks containing the required diagonals.

For arbitrary $q\ge3$, put $s=q-1-t$ for each $1\le t\le q-2$.
The two transitions have lengths $t,s$. The mask $E_t$ consists of
ordered gaps with a walk of length $t+1$ out and $q-t$ back. Then
$E_s=E_t^\top$. The forward maximizer at $t$ is intersected with
the reversed maximizer at **$s$**, and conversely. If the maximizers
can be chosen disjoint at every complementary pair, `Split.small`
proves

$$
(q-2)m(A)\le \sum_t m(E_t)\le m(E),\qquad
\exists i,\quad w_i+q\,w(N^+(i))\le\sum_j w_j.
$$

The last step uses the weighted average of the rows. On a shifted
first failure every row exceeds this bound by one. `exclude_split`
therefore ends in `False`.

## Covering a nonempty intersection

The unrestricted certificate uses a separate nonnegative price
$a_i$ for each selected tail. Write $P=D^t$, $Q=D^s$ for the two
walk relations. Fix any selected arc set $X$. For each column $j$
and $T\subseteq\{i:(i,j)\in X\}$, impose

$$
a(T)\le b_j+w\{l:(j,l)\in E_t,\ \exists i\in T,\ lQ i\}.
$$

One target can pay only once within a column, including when several
selected arcs draw on it. Compute the ordinary reverse deficit $d_l$
for incoming arcs at $l$, using $P^\top$ and $E_t^\top$. Put
$u_i=w(X_i)-w(R_t(X)_i)$, where $R_t$ uses $P$ in place of adjacency.
Then `Pays.band_le` gives

$$
m(A)+r_t\le m(E_t),\qquad
r_t=\sum_i a_i u_i-\sum_j w_j(b_j+d_j).
$$

The proof separates the two kinds of roots with a Boolean tag.
Only opposite tags interact. Each diagonal appears twice in the
tagged masks, exactly canceling the factor two in the pruning bound.
The proof allows different selected sets, prices and transitions
at the two ends.

A nonnegative **sum** of the $r_t$ suffices. Individual terms can be
negative. The Lean theorem `literal_CH_of_cross_cuts` allows either
orientation for the column tests and either shifted inverse weight
vector at a stable, completed first failure. Existence of such
certificates in general is the missing step.

## Exact controls

Run [check_cross_cuts.py](check_cross_cuts.py) in Colab with assertions
enabled. For each input orientation the checker takes the positive
forward equalizer and keeps this same weight when testing the other
direction. It takes a smallest maximizing set in each row, sets $b=0$
and visits the tails in decreasing order of $u_i$. Each $a_i$ is
raised to the least residual capacity among column cuts containing $i$.
Ties use vertex index. All cut comparisons use integers. The program
also checks the band inequality independently for each separation.

| Controls | Orientations | Disjoint selections | Greedy payment |
|---|---:|---:|---:|
| $q=3$, orders 11 through 22 | 28 | 14 | 28 |
| $q=4,5,6$, substituted cycles | 6 | 0 | 6 |
| $q=3$ through $7$, six additional inputs per cutoff | 30 | 25 | 30 |

The last group uses $F=C_{3q-1}(1,3)$, a directed $(q+1)$-cycle and
$B=C_{2q+1}(1,2)$. Replacing one vertex of $B$ by $F$ gives the
overlapping case at each cutoff, with 235 common selections counted
across the separations at $q=7$.

For the order-22 input the two orientations have 55 and 76 shared
arcs. Both achieve a normalized surplus of
$746477068758720/792063937610467600$. On the order-13 input from
`NO_MOVE` the payment is exact with zero surplus. These graphs have
negative shifted margin. They test the construction on available
controls and do not instantiate the first-failure hypotheses.

For fixed $X$, the next question can also be posed as a finite
linear program. With $b=0$, maximize $\sum_i a_i u_i$ under the
displayed column constraints. Its dual assigns nonnegative weights to
column cuts so that each tail receives total weight at least $u_i$.
The objective is the weighted sum of their target capacities. A lower
bound on every such fractional cover would avoid dependence on the
greedy order. Neither that lower bound nor universal success of the
greedy rule is assumed by the unconditional overlap theorem.

[CrossCover](CrossCover.md) proves the duality statement with column
overloads, gives a quantitative exclusion at three using the first-band
bound and records a case that requires increasing prices.
