# Induction on deletion count at three

**CH(3) remains open.** [DeletionExit](DirectCH/DeletionExit.lean) proves
two equivalences with `CaccettaHaggkvistFixedQ 3`.
One step can remove a single vertex or a nonempty proper set of any
size. A bound on the outdegree range guarantees a single step.
The issue is to continue when this range grows.

## The two rules

Fix any $\varepsilon>0$. For a nonempty 3-free digraph $D$ of order $n$
and $0<t<\varepsilon$, write
$$
 a=1+t,\qquad z=1+3t,\qquad b_i=z^{-d^+(i)},\qquad B=\sum_i b_i.
$$
Each of the following statements, quantified over all such $D,t$,
is equivalent to literal CH at three.

* **One vertex** (`literal_CH3_iff_deletion_rule`). Some $j$ satisfies
  $$
               3t\,b(I_j)\ \le\ tB+b_j. \tag{1}
  $$
* **Several vertices** (`literal_CH3_iff_batch_deletion`). If $n>1$,
  some $\varnothing\ne T\subsetneq V$ satisfies
  $$
   \sum_{i\notin T} b_i z^{|O_i\cap T|} \ \le\ a^{|T|}B. \tag{2}
  $$

Here $O_i,I_i$ are the outgoing and incoming neighborhoods.
The singleton case of (2) is exactly (1), since removing $j$ drops
$b_j$ and increases the sum on its predecessors by $3t\,b(I_j)$.
The formula prices a row even if it loses more than a third of the
deleted vertices.

## Why the induction works

Use $P(D)=a^n B$. [DeletionSteps](DirectCH/DeletionSteps.lean) proves
$$
   P(D-T)=a^{n-|T|}\sum_{i\notin T} b_i z^{|O_i\cap T|}.
$$
Thus (2) keeps $P$ from increasing. The proof recurses on the number
of survivors. Every step removes at least one vertex. If $P<1$ at
the start, the process must stall, since a single loopless vertex
has $P=a>1$. In fact every graph with $P<1$ has $3d^+(i)>n$ throughout,
by $z\le a^3$.

[DeletionScale](DirectCH/DeletionScale.lean) supplies the start.
From a literal failure one first obtains an out-regular 3-free graph
of degree $r$ with $3r>n$ by the [strict reduction](MaskedArcs.md).
Choose $t$ so small that $n(1+t)^n<3r$. Then
$$
      a^n\le 1+nt\,a^n<1+3rt\le z^r.
$$
Replace each vertex by $k$ independent copies and each arc by a complete
join. The resulting energy is $nk(a^n/z^r)^k$, below one for sufficiently
large $k$. The same $t$ works through every deletion.

In the other direction literal CH gives the unweighted bound
$\delta^+\le(n-1)/3$. The [rounding argument](DirectCH/CubicWeighted.lean)
on the reverse graph with probabilities $b_i/B$ gives a vertex with
$3b(I_j)\le B$, proving (1).

## The first steps are unconditional

Suppose $P<1$. If (1) fails at every vertex, weighted Seymour on the
reverse graph supplies $j$ with $b(I_j)$ at most the mass of the
nonneighbors. The partition at $j$ then gives
$$
             3t\,b(O_j)+(3t+2)b_j<tB.
$$
For any common lower bound $c>0$ on the prices, $3b(O_j)>nc$.
Consequently $(3t+2)c<t\sum_i(b_i-c)$.
If all outdegrees lie in $[r,r+k]$, use $c=z^{-(r+k)}$ and
$b_i\le z^k c$. The resulting contradiction proves
`Peel.step_band` whenever
$$
                  tn\big((1+3t)^k-1\big)\le 3t+2. \tag{3}
$$
In particular the initial regular graph admits a deletion. After $k$
individual deletions from it the surviving outdegrees differ by at
most $k$. Condition (3) with the current order guarantees another step.
It can fail well before the end. The proof still needs either a choice
that controls the price spread beyond this point or a larger set
satisfying (2).

## Two checks outside Lean

The [exact checker](check_deletion_steps.py) ran on Colab.

* For $C_4[C_4]$, all 65,534 nonempty proper sets were checked.
  The smallest $T$ with $3|O_i\cap T|\le |T|$ at every survivor has
  size 12. The best maximum excess over $\lfloor |T|/3\rfloor$ is one
  at sizes 3, 6 and 9. At $t=1/8,1/16,1/32$ a greedy choice minimizing
  the next energy permits 15 successive singleton deletions.
  This graph starts above one and tests the deletion mechanism only.
* Three-freeness matters. In the cyclic tournament on 81 vertices at
  $t=1/3$, $P=81(4/3)^{81}/2^{40}<1$. Every induced tournament of
  order $1\le m<81$ has mean outdegree $(m-1)/2$. AM–GM gives
  $P\ge m(4/3)^m2^{-(m-1)/2}>1$, checked by squaring for each $m$.
  No batch works there.
