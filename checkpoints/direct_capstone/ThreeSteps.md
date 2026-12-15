# Three-step walks and the last two vertices of each block

The [circular width theorem](CyclicWidth.md) and the
[three-pair theorem](DirectCH/TurnPairs.lean) are checked in Lean.
The broader three-step theorem below is a **paper argument**.
Its geometric reduction to the checked cases still needs formalization.
The unrestricted CH(3) problem remains open.

## The three-pair certificate in Lean

Choose six distinct vertices grouped into three ordered pairs
$(E_i,L_i)$, indexed cyclically by $i=0,1,2$. Suppose the graph
is 3-free and the following conditions hold.

* The only permitted internal arc is $E_i\to L_i$.
* Between pairs all arcs go from pair $i$ to pair $i+1$, and those
  arcs form a partial matching for each $i$.
* Each outside vertex receives arcs from at most one of the three
  pairs. It may receive from both members of that pair.

Other outgoing rows are arbitrary. There is a common price law for
all nonnegative weights, supported on the six vertices.
[Chart.integer](DirectCH/TurnPairs.lean) proves the integer column
inequalities. The same file gives the probability law and rules the
configuration out of a first shifted failure.

Here is the finite calculation. Give pair $i$ total mass one, split
as $e_i$ on $E_i$ and $1-e_i$ on $L_i$. Write $a_i,b_i$ for the
mass received from the preceding pair by $E_i,L_i$, respectively.
It suffices that

$$3a_i+e_i\le3,\qquad 3b_i+2e_i\le2.$$

These are the two required column bounds allowing the internal arc.
Every other column is paid since its incoming mass is at most one.
Divide by three for a probability.

There are seven partial matchings on two ordered pairs. For each
triple without a transversal directed triangle the Lean kernel checks
that one of the following choices, up to cyclic rotation, suffices.

$$
(0,0,0),\quad (5,3,0)/9,\quad (9,1,3)/25,\quad
(15,11,5)/23,\quad (0,0,1)/3,\quad (0,1,3)/9.
$$

## A bound on three successive advances

Label $n>0$ vertices cyclically by the integers modulo $n$. In a
3-free digraph, a sink alone gives the desired price. Otherwise
let $f(i)$ be the farthest clockwise successor of $i$, and let
$d_i$ be the clockwise distance to it, so $1\le d_i<n$.
For each $i$ put

$$H_i=d_i+d_{f(i)}+d_{f^2(i)}.$$

**Claim.** It suffices to have a single cycle $S$ of $f$ with
$H_i\le n+1$ for all $i\in S$. Under this condition the graph
has a probability $p$ with $p_j+3p(I_j)\le1$ for all $j$.
In particular this works if every three-edge walk advances at
most $n+1$ in total. Individual advances can exceed $(n+1)/3$.

**Proof.** Put $L=|S|$ and $T=(\sum_{i\in S}d_i)/n$. The number
$T$ of turns is an integer. No $H_i$ equals $n$, since then the
three successive edges return to $i$. We have

$$3nT=\sum_{i\in S}H_i\le L(n+1).$$

If $3T<L$, the uniform probability on $S$ works. Indeed a fixed
label is crossed exactly $T$ times by the intervals $(i,f(i)]$
along the cycle, so the incoming count from $S$ is at most $T$.
The cut-counting argument is also used in [ArcTurns](DirectCH/ArcTurns.lean).

If $3T>L$, integrality gives $n\le n(3T-L)\le L\le n$.
All inequalities are equalities. Thus $S$ is the entire vertex set
and every $H_i=n+1$. Now $f^3$ advances each vertex by one.
Commuting with this translation forces $f$ itself to be a fixed
translation. Its advance is $(n+1)/3$. Apply
[law_of_narrow](DirectCH/CyclicWidth.lean).

### Exactly one turn on average

It remains to handle $3T=L$. Write $L=3k$ with $k\ge2$ by 3-freeness.
The permutation $f^3$ splits $S$ into three cycles of length $k$.
On each cycle of $f^3$ the increments $H_i-n$ sum to zero. Indeed,
the three-edge stretches starting on that cycle partition the
edges of $S$, so their lengths sum to $nT=nk$.

Unwrap each such cycle using these integer increments. Start at a
minimum of the partial sums. Before returning, the $k$ heights are
nonnegative and distinct, because their residues modulo $n$ give
distinct vertices relative to the start. Each increment is at most
one. The heights must therefore be $0,1,\ldots,k-1$ in order.
After reaching height $j$ any nonnegative smaller height would be
a repeat. Thus each cycle occupies a block of consecutive labels
with no intervening outside vertex. On that block $f^3$ moves one
place forward and sends the last vertex back to the first.

The map $f$ permutes the three blocks cyclically and preserves the
cyclic order inside them since it commutes with $f^3$. It sends
each block to the next one clockwise. In the other direction a
cut just before any block would be crossed by two blocks of tails,
giving $T=2k$ instead of $k$.

Choose the penultimate and last vertices $E_i,L_i$ of each block.
All successors of a chosen vertex lie in the interval up to its
$f$-image. In particular they can only be later vertices of the
same block, vertices of the gap following that block, or vertices
of a prefix of the next block. An outside target in a gap is
therefore reached from at most one chosen pair. The same holds
at every unchosen position of a block, since both chosen vertices
of that block occur later.

Within a block the only possible chosen arc is $E_i\to L_i$.
To hit the last vertex of the next block, a row must end there.
To hit its penultimate vertex it must end there or at the last
vertex. The latter possibility is excluded. Indeed $f^3(E)=L$
in the target block, so the unique row of $S$ ending at $L$ is
$f^2(E)$, which cannot point to $E$ by 3-freeness. Every arc
between chosen pairs thus goes to the actual $f$-image of its
tail. These arcs are partial matchings. Apply the three-pair
certificate. This finishes the paper argument.

## Exact checks and a limit on reuse

Run [check_three_steps.py](check_three_steps.py) on Colab with
assertions enabled. It checks all 343 triples of partial matchings,
including the 283 without a triangle. It also verifies a direct
choice of prices for all 757,965 triples of rotation offsets
summing to 1 modulo $k$ for $2\le k\le131$. This range is a check
on the formulas. The argument above has no upper bound on $k$.

The same script tests a different question about [deletion
prices](DonorPrices.md). The 12-vertex parent with row masks

`(22, 2076, 40, 176, 2144, 960, 3968, 2817, 1537, 1027, 15, 260)`

is prime, saturated and 3-free. Label 11 is a safe deletion.
In the displayed order, the 11-vertex child lies in exactly two
of the templates obtained by prescribing the long arcs and then
including every permitted shorter arc. For the words `10001001111` and `10101001111`
the respective generated prices, extended by zero, have total
slack $-25110/307476$ and $-26001/289656$. The alternative child
price

$$ (48,45,72,0,33,36,16,0,47,54,0,0)/351 $$

has total slack $579/351$ and nonnegative individual slacks away
from 11. The circular certificate for a child can need adjustment
to pay for an insertion. This example concerns the two prices in
one order, and does not obstruct the weighted bound on the child.

## Why the layouts alone do not suffice

With `--limits`, [check_three_steps.py](check_three_steps.py)
checks two saturated prime graphs with positive equalizers in both
directions. In each orientation it enumerates every cyclic order up to
rotation. From the vertices satisfying the three-step bound it removes
any vertex whose farthest successor is no longer present. The survivors
are nonempty exactly when there is an eligible cycle. The search also
enumerates the ordered three-pair choices independently of the cyclic
order.

Neither graph admits either layout, even after reversing all arcs.
The table gives alternative nonnegative column prices on the original
orientation, before normalization.

| Outgoing row masks | Price vector |
|---|---|
| `78,148,136,208,288,69,130,272,33` | `1,0,1,0,1,1,1,1,1` |
| `2,396,552,736,37,513,17,880,628,65` | `3,2,1,2,0,0,3,0,1,0` |

The checker verifies these prices and corresponding reverse prices
using integer arithmetic. Thus absence of these layouts does not
prevent a weighted CH certificate. The tests leave open other
reductions, including the use of blocks.
