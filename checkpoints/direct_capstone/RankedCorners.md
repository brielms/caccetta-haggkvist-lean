# Choosing opposite paths by priority

**The general bound is open.** On a fixed 3-free graph, one verified
linear certificate gives the following two inequalities for every
nonnegative vertex weighting $w$. They hold at the **same** vertex $l$.
$$
\begin{aligned}
 2w(O_l)&\le w(I_l)+w(N^{++}(l)\cap N^{--}(l)),\\
 3w(O_l)+w_l&\le w(V).
\end{aligned}
$$
Here $O_l,I_l$ are the successor and predecessor sets. Both second
neighborhoods use exact distance two. The proof is
[Robust.weighted](DirectCH/RankedSullivan.lean). The ordering in the
certificate is fixed before seeing $w$. The pivot and its replies may
depend on $w$.

## The single-pivot test

Fix a priority order on the successors of each vertex $j$. For every
arc $i\to j$, let $j$ select its first successor $k$ which is a
nonneighbor of $i$. Leave the arc unassigned if there is no such $k$.
Write $S_{ik}$ for all $j$ making this choice. More generally Lean
allows ties, with a tied first choice making no selection.

Now **independently** on every arc $k\to l$ choose a reply $i\in O_l$
maximizing $w(S_{ik})$. Use zero for an empty maximum. Put
$$
 M_l=\sum_{k\in I_l}\max_{i\in O_l} w(S_{ik}),\qquad
 B_l=w(I_l)+M_l-2w(O_l).
$$
Neither side needs to be a matching. Different arcs into $l$ may use
the same reply. The entire cost of the choice at $j$ is that the order
must be consistent among the different predecessors of $j$.

Suppose $D$ is 3-free. A collected $j$ gives a directed square
$i\to j\to k\to l\to i$, so $j,l$ are opposite nonadjacent vertices.
If another $k'\ne k$ also collected $j$ using reply $i'$, the crossed
squares with the replies exchanged would still exist. In particular
$k'$ was available at $i$, and $k$ was available at $i'$. Each would
have to precede the other in the order at $j$. This proves
$$
      M_l\le w(N^{++}(l)\cap N^{--}(l))\le w(Z_l),
$$
where $Z_l$ denotes the distinct nonneighbors of $l$. Consequently
$$
             B_l\le w(V)-w_l-3w(O_l).
$$
See [RankedCorners](DirectCH/RankedCorners.lean) and
[RankedPivot](DirectCH/RankedPivot.lean).

For a loopless digraph on $n>0$ vertices with minimum outdegree at
least $r>0$, `literal_CH3_of_ranked_pivot` gives the literal ceiling
bound as soon as $B_l>n-1-3r$ for unit weights at **one** pivot.
At $n=3r$ this means $B_l\ge0$ by integrality.
For a first shifted failure use $w=(I+3A-J)^{-1}\mathbf1$.
All balances must be at most $-1$. A single balance greater than
$-1$, in either orientation with its own inverse weights, would
contradict this. This is the remaining hypothesis in
`literal_CH3_of_pivot_rule`.

## A linear certificate that works for all weights

For a fixed ordering set $z_l\ge0$ with $\sum_l z_l=1$. At each
$k\to l$ split **up to** $z_l$ among replies $i\in O_l$ as
$y_{lki}\ge0$. Thus $\sum_i y_{lki}\le z_l$ separately for every
incoming arc. Require one inequality per vertex $j$.
$$
 2\sum_{l\in I_j}z_l
   \le \sum_{l\in O_j}z_l
      +\sum_{k\to l}\sum_{i\in O_l} y_{lki}\,[j\in S_{ik}].
 \tag{1}
$$
[RankedLaw](DirectCH/RankedLaw.lean) proves that (1) is **equivalent**
to $\forall w\ge0,\ \exists l,\ B_l(w)\ge0$. Multiplying by $w_j$
and summing gives $0\le\sum_l z_l B_l(w)$. For the converse, take
finite minimax with row actions consisting of a pivot and a reply at
each incoming arc. Only the separate marginals of the reply choices
are needed in (1). This avoids listing all reply functions in the LP.

The dual search in [check_ranked_corners.py](check_ranked_corners.py)
maximizes $\lambda$ over probability prices $w$, with one variable
$b_{kl}\ge0$ per arc and constraints
$$
 b_{kl}\ge w(S_{ik})\quad(i\in O_l),\qquad
 2w(O_l)-w(I_l)-\sum_{k\in I_l} b_{kl}\ge\lambda .
$$
A strictly positive $\lambda$ gives a separating weight for this
ordering. The checker accepts only integer column inequalities
after a common rescaling of (1), or an integer weight with all pivot
balances strictly negative. The floating solver proposes witnesses.
A failed order does not rule out a different order or a single
successful pivot at the particular weights of a shifted failure.

## Remaining graph-only problem

[`literal_CH3_of_prime_ranked_laws`](DirectCH/RankedSullivan.lean)
uses only the following sufficient target. Consider a prime 3-free
digraph completed so that every missing arc has a short return.
Every proper nonsingleton set must be distinguished from outside
by incoming arcs, and separately by outgoing arcs. Assume both
$u+3Au=c\mathbf1$ and $v+3A^\top v=d\mathbf1$ have strictly positive
solutions. No comparison of $c,d$ with the total masses is assumed.
Find **some** orders with a certificate (1) in the graph or its
reverse. The reduction uses [TransportPrime](DirectCH/TransportPrime.lean)
and the positive inverse laws on a least failure.

The hypothesis is stronger than necessary. It asks for one order
working for all prices. `literal_CH3_of_pivot_rule` permits changing
the order to suit the prices. A certificate in the reverse orientation
establishes the weighted bounds there. Its use in the literal reduction
is justified by reversal of the first shifted failure.

## How the ordering is chosen in the checks

Let $A$ be the binary adjacency matrix. For an arc $j\to k$ put
$$
 R_{jk}=(A^3)_{kj},\qquad b_{jk}=|I_j\cap Z_k|,\qquad
 d_k=|O_k|,\qquad c_{jk}=|O_k\cap Z_j|.
$$
The first priority is decreasing $R_{jk}/(b_{jk}d_k)$. This is the
fraction of pairs $l\in O_k$, $i\in I_j\cap Z_k$ with $l\to i$.
Further trials use $R_{jk}/b_{jk}$, $R_{jk}$, then
$R_{jk}/(b_{jk}c_{jk})$. Replace a zero denominator by one and break
ties by increasing vertex index. For a given ordering the test uses
only the adjacency and counts of directed paths.

Run the script on Colab with its sibling imports available, without
`-O`. Use `--rows '[4,9,56,144,224,194,3,65]'` to print an ordering and
an exact witness. The default checks cover the following cases.

* On this eight-vertex graph the 576 distinct routing patterns have
  a sharp split. If vertex 2 first chooses 3, all 192 patterns fail
  (1). If it first chooses 4 or 5, all 384 pass. Vertices are numbered
  from zero. Patterns yielding the same choices at all incoming arcs
  were counted once.
* The 15-vertex control from `CASES[5]` is prime and has both positive
  equalizers. Density alone fails in the given orientation. Average
  return count repairs it, as does density in reverse.
* The 18-vertex control has both positive equalizers. The first
  priority fails in **both** orientations. The second succeeds in
  both. Its first 12 vertices form a module. The 22-vertex prime
  control fails the first three priorities in the given orientation
  and passes the fourth. Its equalizers have negative entries.
* The [44-vertex example](DualCollision.md) passes all four orders in
  both orientations. On $C_{3r+1}(1,\ldots,r)$ for $1\le r\le9$ all
  unit balances are zero. On $C_{3r}(1,\ldots,r)$ for $2\le r\le9$ the
  single-pivot test detects a cycle. In the 27-vertex bank control
  the best balance is $34$ at vertex $20$.

With `--draws 4800`, all 530 sampled positive forward equalizers from
three seeds gave certificates (1) for the first priority. These are
samples, potentially repeated across seeds or up to isomorphism.
Each certificate proves a statement for **every** nonnegative weight
on its graph. The checker is separate from Lean.

In the separate `--stress 2800` run there was no positive equalizer
filter. These were completed graphs, including substitutions and
perturbations. The first ordering gave 2,788 certificates in the
given orientation. Trying that ordering on the reverse gave another
11. The remaining input was repaired by the second priority in the
given orientation. The samples are not necessarily distinct.

## Choosing the order after seeing the weights

The quantifiers matter even for a prescribed numerical priority with
a few ties. Fix a finite list of actions. An action $a$ consists of
a pivot $l_a$ and a priority order $p_a$ at each head. The same pivot
can have multiple actions. The condition
$$
            \forall w\ge0\quad\exists a,\quad B_{l_a}(p_a,w)\ge0
$$
is `Flexible` in [RankedLaw](DirectCH/RankedLaw.lean).
`flexible_iff` proves that (1) extends exactly to this setting. Give
each action a mass $z_a$ with total one, and a separate split of
at most $z_a$ for each arc entering $l_a$. Add the signed column
contributions over actions before requiring them to be nonnegative.
No single ordering has to satisfy all columns by itself.

### A strict separation on a prime graph

Use the outgoing bitmasks, numbered from zero,
`[12,3077,3592,896,7,1041,2065,272,114,480,200,168]`. This is
`PRIME12B` in the checker. It is 3-free, completed, prime and
distinguished from outside on both sides. Both orientations have
a strictly positive equalizer with common shifted row $1624$ and
total weight $1716$.

The first priority $R/(bd)$ above allows exactly four distinct
routing patterns after all possible tie breaks. **Every pattern
fails alone. Every pair succeeds together.** This holds separately
in each orientation. Explicit separating prices for the four
patterns in the given orientation start from
$$
 (87,75,130,169,169,18,43,87,130,75,18,43).
$$
Independently swap coordinates 5 and 6 and coordinates 10 and 11.
For each pattern one of these four weights gives $B_l=-1$ at all
12 vertices. The checker verifies these equalities and integer
joint certificates for all six pairs. The separation is within
the class of density orders. The second priority $R/b$ also works
as a single fixed order. At the forward equalizer itself the best
balance under the first priority with index tie breaking is $92$.

A second example, `PRIME12A`, has 64 distinct routing patterns
compatible with density. Exactly 44 pass the all-weights test in
each orientation. Here choosing the tie break in advance does work
provided one chooses it well.

### Removing the orders altogether

For a pivot $l$, choose a function $f$ giving one reply $f(k)$ for
each $k\to l$. Let
$$
 C_l(f)=\bigcup_{k\in I_l,\,f(k)\in O_l}
                  (O_{f(k)}\cap I_k).
$$
Each vertex in the union is counted once. By
[RankedReturns](DirectCH/RankedReturns.lean), for any 3-free graph
the adaptive test over unrestricted orders is equivalent to
$$
 \forall w\ge0\quad\exists l,f,\qquad
                  2w(O_l)\le w(I_l)+w(C_l(f)).
 \tag{2}
$$
Indeed the maximizing replies for an ordering collect disjoint
subsets of this union. Conversely, for each covered $j$ select
one $k$ witnessing its coverage. Put this $k$ first at $j$.
The square forces $k$ to be a nonneighbor of $f(k)$, so the
choice is available. This realizes the entire union at that pivot.

`adaptive_iff_return` converts (2) to a distribution on $(l,f)$.
For every fixed vertex $j$ it must satisfy
$$
  2\Pr[l\to j]\le\Pr[j\to l]+\Pr[j\in C_l(f)].
 \tag{3}
$$
This removes both the priority orders and the weights from the
target. `literal_CH3_of_return_laws` suffices for full CH(3) if one
can construct such a law in either orientation of every graph in
the prime reduction above. That universal construction remains open.

### Seven actions, including partial covers

On `PRIME12B` in the displayed orientation, choose a row of this
table uniformly. Each list specifies $f(k)$ in order of increasing
label of the incoming neighbor $k$ of the pivot.

| Pivot $l$ | Replies |
|---|---|
| 0 | 3, 3, 2, 2 |
| 2 | 9, 9, 11 |
| 3 | 8, 9, 9, 9 |
| 9 | 8, 5 |
| 8 | 1, 6, 6 |
| 6 | 11, 4, 4 |
| 4 | 2, 2, 2, 2 |

The pivots in this order induce $C_7(1,2)$. Adding the seven
right sides of (3) minus the seven left sides, before dividing by
seven, gives the vector $(0,1,0,0,0,0,0,1,0,0,4,0)$.
Thus this is an integer certificate for **all** vertex weights.

It is essential to permit $C_l(f)\subsetneq Z_l$. The pivots with
an available full cover are exactly $0,2,3,4,7,8$. Give the vertices
weights $(1,11,21,21,21,1,1,1,21,11,1,1)$. Even crediting every
nonneighbor at each of these six pivots, the best balance is $-8$.
No distribution supported on full covers can meet (3). The table
uses partial covers at pivots 6 and 9.

The checker verifies the table directly and finds the full-cover
pivots by processing incoming neighbors successively. For each $k$
extend every current set by $O_i\cap I_k$ in turn for each
$i\in O_l$. Retain only inclusion-maximal unions. This preserves
every possible maximal final union, since taking a union with the
same additional set preserves inclusion.

### Unequal pivot probabilities are necessary

Consider the oriented 3-free graph with bitmasks
`[44,1,24,176,130,208,6,66]`. Suppose $z$ is the distribution of
the pivot in (3). Since every covered $j$ is a nonneighbor of the
pivot, one necessarily has
$$
     z_j+3(A^\top z)_j\le1\quad\text{for every }j.
$$
For each of the 255 nonempty subsets $S$, the checker finds a $j$
with $[j\in S]+3|I_j\cap S|\ge |S|+1$. This holds for the reversed
graph as well. Thus even allowing random replies, no uniform choice
of the pivot from a subset works in either orientation.

Here is a certificate in the displayed orientation with total
multiplicity 12. Each reply list again follows the incoming labels
in increasing order.

| Pivot | Multiplicity | Replies |
|---|---|---|
| 0 | 3 | 5 |
| 1 | 3 | 0, 0, 0 |
| 2 | 1 | 4, 3 |
| 4 | 1 | 7, 1, 7 |
| 5 | 2 | 7, 6 |
| 7 | 2 | 1, 6, 6 |

The column slacks before normalization are $(0,0,2,0,2,1,0,1)$.
This example requires unequal masses across pivots. It uses just
one reply list per pivot in its support.

## Combining orders under substitution

This calculation is on paper. Replace every vertex of a 3-free graph
by a nonempty 3-free block. Between blocks put all arcs prescribed by
the outer graph. Start with strict orders at each head of the outer
graph and of every block. At a head in block $J$, keep the internal
order and then list the external successor blocks in the order at $J$.
Within each external block list a fixed representative first.

For a pivot $l$ in block $L$, let $W$ be the vector of block sums.
With these orders one has the exact identity
$$
 B_l^{\rm full}(w) = B_L^{\rm outer}(W) + B_l^{\rm inside}(w|_L).
$$
Indeed a directed square is either entirely inside one block or
visits four distinct blocks. Otherwise contracting its internal
arcs gives an outer closed walk of length two or three. On an
internal first arc the external successors of the head are already
successors of the tail. On an external first arc the internal
successors of the head are already successors of the tail. Thus
internal replies are unchanged. In an external square, every
eligible outer endpoint gives an entire block of eligible endpoints.
Only the representative collects anything. For that representative,
the possible reply values are exactly the outer ones with the block
masses. Both the incoming and outgoing terms also split additively.

If the outer and all inner orders work for every nonnegative weighting,
choose a successful outer pivot at $W$, then a successful internal
pivot in its block. This gives a successful order at arbitrary depth.
The checker verifies the identity on three templates with two weight
vectors each.

For the tight interval graph $C_{3r+1}(1,\ldots,r)$, **every strict
ordering** works for all nonnegative weights. Use the same reply
$i=l+r$ for each incoming arc at $l$. One has $O_i=Z_l$ and $Z_i=I_l$.
Every $j\in O_i$ can select at least $j+r\in Z_i$. Hence the replies
collect all of $Z_l$ between them. Summing the resulting balances
over $l$ gives zero, since each vertex occurs in exactly $r$ of
each of the three windows. This yields an initial family for the
substitution argument.

## Why allow losses at intermediate steps

The global score is $\sum_l w_l M_l$. Its difference from the arc mass
is $\sum_l w_l B_l$. With a single common priority order, process the
endpoints $k$ in that order. The contribution of $k$ is
$$
 \sum_{l\in O_k} w_l\max_{i\in O_l}w(S_{ik})
     -\sum_i w_i w(S_{ik}).
$$
When every arc has an available selection these contributions sum to
the score difference. For each next $k$ the sets $S_{ik}$ depend only
on the set of endpoints already processed, so a subset dynamic program
can optimize either the sum or the smallest contribution.

On the ten-vertex control `GREEDY`, with integer forward weights of
total $83231$, the best possible minimum contribution is $-216546627$.
Every common ordering must take a loss somewhere. Maximizing the next
contribution greedily gives total $-338754150$, whereas the optimal
total is $366295139$. Even on the greedy order, one pivot has balance
$24891$. Thus the single-pivot test survives a negative global score
difference.

## Higher cutoffs

For $q\ge3$ and $1\le t\le q-2$ replace $j\to k$ by a walk of length
$t$ and $l\to i$ by one of length $q-1-t$. Use separate priorities
for each $t$. The same exchange argument works. A credited $(j,l)$
has distances $t+1$ and $q-t$ in the two directions, exactly by
$q$-freeness. Distinct positions cannot charge the same ordered
pair. [RankedExit](DirectCH/RankedExit.lean) proves that the sum of
the scores is at most the ordered gap mass. At $q=\lceil n/r\rceil$
the literal cycle follows if $(q-2)|A|$ minus this total for unit
weights is less than $n(1+qr-n)$. The existence of sufficiently
good priorities in general is open.
