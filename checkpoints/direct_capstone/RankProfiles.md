# A sharp rank comparison for cyclic lists

Let $q=L+1\ge2$. Make $q$ lists of $m$ vertices each, numbered cyclically.
Lists may overlap and slots in a list may repeat a vertex. Count exits
from each slot to slots of the next list with multiplicity. Within each
list order the slots by decreasing exit count. Write $d_i(x)$ for the
number of slots **missed** by rank $x=0,\ldots,m-1$ of list $i$.

Put
\[
 P=\sum_{i,x}(2d_i(x)-2x-1)_+,\qquad
 N=\sum_{i,x}(2x+1-2d_i(x))_+ .
\]
These are twice the areas above and below the diagonal when a slot
occupies the interval $[x,x+1]$ at height $d_i(x)$.

**Theorem.** In any digraph without a closed walk of length $q$,
\[
                           N\le(q-1)^2 P .                 \tag{1}
\]
The same bound holds for any profile of integer upper bounds $d_i(y)$
that covers the actual misses at every rank $x\le y$. The comparison
also permits any finite set of list indices with a permutation whose
$q$-th power is the identity. In that case $P,N$ sum over those lists.

[RankMidpoint](DirectCH/RankMidpoint.lean) proves (1). A strict reversal
of (1) forces a closed walk of exactly the prescribed length.

## Consequences for minimum outdegree

Suppose the outdegrees are at least $r$ and $m\le r$. An exit to a
vertex represented in the next list hits at least one slot. Thus the
number of exits **outside** the next list bounds the number of missed
slots from above. [RankLiteral](DirectCH/RankLiteral.lean) proves the
literal ceiling bound for $q\le\lceil n/r\rceil$ if either test succeeds.

* In each list put an upper bound $d_i(y)$ on the outside exits
  at ranks $0,\ldots,y$. Check $(q-1)^2P<N$.
* Divide each nonempty list into consecutive blocks, possibly of
  different sizes. In a block of length $b$ after $a$ earlier slots,
  allow at most $a+t$ outside exits per vertex, where $qt<b$.

For the second test, the constant bound $a+t$ on this block contributes
$t^2$ to $P$ and $(b-t)^2$ to $N$. The latter is strictly larger than
$(q-1)^2t^2$. The chosen bounds increase from block to block.
[RankBlocks](DirectCH/RankBlocks.lean) proves this by concatenation.

For example, this settles graphs with $n=qr$ partitioned into $q$
classes of size $r$ in cyclic order, where each vertex can exit to
the next class, to earlier blocks of its own class and within its own
block of size $b$ to fewer than $b/q$ vertices. In particular, the
within-class digraphs can be acyclic, using singleton blocks, or
ordered joins of smaller regular tight intervals. The tests allow
other arcs if the same bounds on outside exits hold.

## Counting crossings

Let $c_i(x)$ count parents of slot $(i,x)$ in the previous list. Pick
a sequence of trial ranks $y_0=x,y_1,\ldots,y_L$ with $y_L<c_i(x)$.
At least one step must satisfy
\[
                          y_{t+1}<d_{i+t}(y_t).
\]
Otherwise we can follow a walk staying at or below these ranks. On
the last step, at most $y_L$ missed slots cannot cover all $c_i(x)$
parents. One more arc closes a forbidden walk. See
[RankSlots](DirectCH/RankSlots.lean) and [RankWalk](DirectCH/RankWalk.lean).

Write $P_f=\sum(f_i(x)-x)_+$ and $N_f=\sum(x-f_i(x))_+$ for the
unadjusted integer heights. For every $k\ge0$ use two sequences.

1. When $c_i(x)>x+Lk$, use $y_t=x+tk$.
   A crossing uses a slot where $d$ exceeds its rank by more than $k$.
2. When $d_i(x)+Lk<x$ and $c_i(x)+k\ge x$, drop first to $x-Lk-1$
   and then increase by $k$ each time. The initial step cannot be a
   crossing. One of the remaining $L-1$ steps again has an excess
   greater than $k$.

For fixed $t,k$, both maps from starting slots to the indicated
slots are injective on their domains. Summing over heights gives
\[
        P_c\le L^2 P_d,\qquad N_d\le L(N_c+(L-1)P_d).
\]
The same edges counted at both ends give
$P_c+P_d=N_c+N_d+qm$ for $q$ lists and exact misses. An upper bound on
misses makes the left side at least the right side. Hence
\[
                     q N_d+Lqm\le q L^2 P_d .
\]
See [RankProfile](DirectCH/RankProfile.lean),
[RankCross](DirectCH/RankCross.lean) and [RankArea](DirectCH/RankArea.lean).

Repeat each slot $B$ times and multiply each bound by $B$.
The doubled unadjusted sums differ from $B^2 P,B^2 N$ by at most $B$
per original slot. [RankRepeat](DirectCH/RankRepeat.lean) and
[RankMidpoint](DirectCH/RankMidpoint.lean) use one sufficiently large
finite $B$ to rule out any integer violation of (1).

## Sharpness and controls

For each $q$, take the acyclic graph on integer keys with arcs from
smaller to larger keys. In list $i$ at position $x$ use the key
$x-((x-i)\bmod q)$. The number of missed slots in the next list is
the current key plus one, clipped to $[0,m]$. Apart from the two end blocks, each
block of $q$ positions therefore contributes $1$ to $P$ and $(q-1)^2$
to $N$. The ratio tends to $(q-1)^2$ as $m$ grows.

The [exact checker](check_rank_profiles.py) verifies this construction
at cutoffs two through ten. On the 27-vertex triangle control a partition
into three nine-vertex lists gives $P=11,N=52$ and a directed triangle.
On $C_{3r+1}(1,\ldots,r)$ use three consecutive lists of length $r$,
leaving out one vertex. The score $N-4P$ is $-2r$. Scaling the counted
arc masses by $1.001$ makes it positive already at $r=1000$.
This change lies outside the incidence hypotheses. The checks ran on
Colab and supply no premise of the Lean proofs.

The general CH conjecture remains open. The proof does not construct
qualifying lists for an arbitrary digraph from minimum outdegree alone.
