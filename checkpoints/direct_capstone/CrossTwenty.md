# One obstruction to both universal price tests

[CrossRefutation](DirectCH/CrossRefutation.lean) proves
`Twenty.not_through`. For every $n\ge20$, `CrossCut.CollisionThrough n`
is false. The same prices disprove the two conjectures A and B in
[DualCollision](DualCollision.md). This leaves CH(3) and the specific
first-failure problem `NoPairThrough` open.

## Exact data

Use the circulant on $\mathbb Z/20\mathbb Z$ with steps
$S=\{3,5,7,9,16,18\}$. Give even vertices weight 7 and odd vertices
weight 13. Each vertex has the same incoming mass as outgoing mass.
Consequently the allowance $2O_i-I_i$ equals $O_i$.

For an arc of step $s$, take $h$ from the row indexed by the tail
parity and $g$ from the row indexed by the head parity. Lean writes
the latter as $g(l,k)$ for $k\to l$. Divide all price entries by 40000.

| Parity | 3 | 5 | 7 | 9 | 16 | 18 | Allowance | Cost numerator |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Even | 40181 | 40181 | 39721 | 39721 | 40181 | 40181 | 66 | 2639986 |
| Odd | 40281 | 40281 | 40281 | 39821 | 39821 | 39821 | 54 | 2159994 |

Both endpoint budgets are strict. The smallest row slack is
$6/40000$. On every directed square, opposite prices satisfy both
$h+g>2$ and $hg>1$. The price floor is strict on every arc.
For every nonempty subset $T$ of an outgoing row, the minimum of
$3w(R_i(T))-2w(T)-w_i$ is at least 4. The example therefore survives
a requirement of strict expansion even on singleton cuts.

## How the example was found

At balanced weights put both prices initially at 1. Look for signed
directions with strictly negative weighted sums in every row and
column and nonnegative sum across each opposite pair. The search
found a periodic direction. Its entries in step order are

$$
(9,9,-14,-14,9,9),\qquad (14,14,14,-9,-9,-9).
$$

The weighted directional sums are $40\cdot9-26\cdot14=-4$ and
$21\cdot14-33\cdot9=-3$. Adding 20 times the direction to 40001
leaves both budgets strict. On an opposite pair with directions $x,y$,
the product numerator is at least
$40001^2-280^2=40000^2+1601$, since $x+y\ge0$.

## What can still be used

Here $W=200$, and the shifted margins $w_i+3O_i-W$ are $5$ and
$-25$. In a first failure the canonical weights give margin $1$
at every vertex. The new weights do not even have constant margin.
Scaling them to supply an absolute unit of budget slack does not fix
this difference.

The prices also violate an exact cut-price identity. At an odd pivot
there are seven holes of total weight $200-13-2\cdot54=79$.
Maximality makes every hole reachable in two steps, so `Rates.total`
for a genuine forward cut price would give 79 on the whole row.
The displayed price has cost below 54. In fact every odd row fails
this identity. The graph is also prime, as checked independently
by the integer script. Reversing every edge preserves the obstruction
via the map $i\mapsto -i$ modulo 20, which preserves parity.
Consequently neither primeness nor a choice of orientation at these
weights rules out this example.

## Checks

* [CrossTwenty](DirectCH/CrossTwenty.lean) verifies freeness, maximality,
  the weighted budgets, and the price floor using natural numbers.
* [CrossParity](DirectCH/CrossParity.lean) transports the checks by even
  translations and verifies the opposite-arc inequalities.
* [CrossBandCheck](DirectCH/CrossBandCheck.lean) checks the six Boolean
  membership choices in each representative row and verifies the
  reachability of every target counted.
* [CrossRefutation](DirectCH/CrossRefutation.lean) lifts the inequalities
  to real weights and proves the negation of the unrestricted test.
* [check_cross_twenty.py](check_cross_twenty.py) independently checks
  primeness, 1260 nonempty cuts and 1100 rooted directed squares in integers.
  Run on Colab with assertions enabled.
