# Pivot, threshold and terminal tests

This continues [DualCollision](DualCollision.md) and
[CrossCover](CrossCover.md). The three-cycle bound remains open.

## A prime obstruction at fixed canonical weights

Run [check_cross_pivot.py](check_cross_pivot.py) on Colab with
assertions enabled. The 16-vertex graph `PRIME` is strongly connected,
prime, 3-free and maximal. Both normalized shifted equalizers are
positive. In the forward direction let $w$ be the integer multiple
of $(I+3A)^{-1}\mathbf 1$ used by the checker. Its mass is 3820949,
and $w_i+3O_i-W=-619995$ at every vertex. Here $O_i,I_i$ are the
outgoing and incoming weights. This is a control with negative margin.

For these weights the **unique** nonempty maximizing cuts are the
forward singleton at 1 selecting 12 and the backward singleton at 12
selecting 1. All remaining rows have only the empty maximizer. Both
cuts select the same arc in the original order, but the two positive
deficits are at different vertices.

| Selected root | Deficit | Price cap before overload | Maximum payment | Required |
|---|---:|---:|---:|---:|
| 1 forward | 71590 | 216196 | 15477471640 | 19027521584 |
| 12 backward | 37936 | 429979 | 16311683344 | 18193309880 |

These are upper bounds even with unrestricted nonnegative prices
and paid overload. The only positive demand fits in the supply of
its one column. Putting precisely that demand on the singleton cut
gives the dual certificate, and the greedy price attains it.
Thus both directions of the maximizing-cut cover test fail at this
fixed $w$. Using the reverse equalizer instead, the greedy test
succeeds with surplus 89980152554726554 in its own integer scaling.

Neither survivor in the earlier note is refuted. Even the additive
links without a floor suffice on this graph. The checker verifies
a flow on seven opposite-arc pairs for each orientation. Doubling
its mass gives 1955312 against an allowance of 1612523 forward,
and 2265352138 against 1802045914 in reverse.

## Why this pattern cannot survive minimality

Let $b_i,c_i$ be upper bounds on the two row deficits, let
$\delta_i=I_i-O_i$, and suppose $w_i+3O_i-W=r$ is constant.
Testing the entire row in each direction gives
$b_i\ge\delta_i+r$ and $c_i\ge 2\delta_i+r$. The weighted
imbalances cancel, so [CrossPivot](DirectCH/CrossPivot.lean) proves

$$
rW\le\sum_i w_i\min(2b_i-r,c_i).
$$

For a shifted first failure the canonical scaling has $r=1$.
Consequently **some vertex has both deficits positive**. This
rules out the pattern above, regardless of the size of the graph.
The common vertex and the intersection of the selected arc sets
are different tests.

## Strict expansion and terminal subsets

[CrossExterior](DirectCH/CrossExterior.lean) uses order minimality
and separation of outgoing neighborhoods. If $2\le |U|<n$ and
every arc leaving $U$ ends in $B$, then

$$
W+1 < w(U)+q w(B).
$$

Otherwise every row inside $U$ satisfies the weak shifted inequality.
The integer-shift perturbation `prescribe_except` makes every row
strict if any one is strict. Order minimality therefore forces
equality throughout $U$. But reverse `split_heads` supplies an
outside vertex reached from one member and missed by another.
The latter row uses strictly less than the allowance, a contradiction.

For $S\subseteq N^+(i)$ let $R_i(S)$ be its first-band targets.
If $\varnothing\ne U\subseteq S$ sends no arc to $S\setminus U$,
the only exterior targets of $U$ are in
$(N^+(i)\setminus S)\cup R_i(S)$. Therefore

$$
w_i+q\bigl(w(S)-w(R_i(S))\bigr)\le w(U)
$$

with strict inequality for $|U|\ge2$. This includes the first-band
bound when $U=S$. For $q=3$ and $S=N^+(i)$ one obtains

$$
w_i+3(\delta_i+1)\le w(U).
$$

A sink strongly connected component always supplies such a $U$.
`exclude_terminal_total` rules out any simultaneous choice with
$\sum_i w_iw(U_i)\le\sum_i w_i^2$.

The order-44 surgery of [DualCollision](DualCollision.md) limits
what this can prove on general weights. At its positive forward
equalizer even the minimum of $w(U)-w_i-3\delta_i$ over all
vertices and nonempty terminal choices is positive. The checker
computes this by testing each vertex's reachable set inside the row.
Every nonempty terminal set contains one of these reachable sets.
The reverse equalizer of this example has a negative entry, which
prevents its use as a two-positive-equalizer obstruction.

## The same prices at every threshold

[CrossSuffix](DirectCH/CrossSuffix.lean) proves for every real $t$
and $X_i(t)=\{j\in N^+(i):h_{ij}<t\}$,

$$
\sum_{j\in X_i(t)}w_jh_{ij}=w(R_i(X_i(t))),\qquad
X_i(t)\in\arg\max_{T\subseteq N^+(i)}
\{t w(T)-w(R_i(T))\}.
$$

The proof works with the witness axioms of `Rates` and submodular
coverage. Adding the witness of a cheapest unused source costs at
most its price times the newly added weight. An overcharged set
could therefore be enlarged all the way to an overcharged full
row, contradicting exact total cost. Starting from a tight set, the
same step preserves tightness and can add only equally cheap sources.
This proves the claim even when prices tie.

[CrossThreshold](DirectCH/CrossThreshold.lean) gives an arc-specific
floor. If every possible witness containing $j$ has a nonempty
terminal part of mass at most $M$, then

$$
q h_{ij}\ge q-1+\min(1,w_i/M).
$$

One can take the maximum mass of a strongly connected component
reachable from $j$ within $N^+(i)$. Indeed a sink component reachable
from $j$ in the witness is contained in such a component of the full
row. Taking the whole outgoing mass recovers the earlier floor.

[CrossLinks](DirectCH/CrossLinks.lean) supplies one pair of prices
with the simultaneous one-unit budget margin, floor, linear and
product links. The reverse price on $k\to l$ is written `g l k`.
[CrossThree](DirectCH/CrossThree.lean) connects these to the literal
cycle conclusion at cutoff three. Either A or B would imply
`CollisionThrough`, which [CrossTwenty](CrossTwenty.md) disproves
for every bound of at least 20. The weaker `NoPairThrough` only needs to exclude
the actual cut prices at a completed first failure, with a shared
pivot and the terminal inequalities available. This test remains open.
