# One unmatched vertex per row suffices

Let $G$ be a loopless digraph on $n>0$ vertices with minimum
outdegree at least $r>0$ and $n\le3r$. Choose any spanning
$r$-out-regular subgraph $D$. In row $i$, make a bipartite graph
from the successors $O_i$ to the distinct nonneighbors $Z_i$ of
$i$ in $D$, with edges $j\to k$ from $D$. Match as many vertices
as possible. Count unmatched vertices **on the smaller side**.

**Theorem.** If this count is at most one in every row of $D$,
then $G$ has a directed cycle of length at most $\lceil n/r\rceil$.
This includes $n=3r$ with no restriction on the indegrees of $D$.

[GapMoment](DirectCH/GapMoment.lean) proves
**literal_CH3_of_one_unmatched_per_row**. The [earlier
theorem](GapBalance.md) required an additional indegree bound at
$n=3r$. The unrestricted assertion of CH(3) remains open.

## A more general result

Let $e_i$ bound the smaller-side count and put
$L=\{i:r\le|Z_i|\}$. By **literal_CH3_of_unmatched_moments** it
suffices that
$$
       6854\sum_i e_i +100\sum_i e_i^2 <6960n+3040|L|.               \tag{1}
$$
Taking every $e_i=1$ gives $6954n$ on the left. Even if the $|L|$
term is dropped, the test allows some rows to have two unmatched
vertices. For example, if every row misses at most two and at most
one row in 1200 misses two, the extra cost is at most $7154n/1200<6n$.

The Lean input to both theorems is the Hall inequality. In each
row set $p_i=(r-|Z_i|)_+$ and $B_i(S)=Z_i\cap\bigcup_{j\in S}O_j$.
The assumption is exactly
$$
           |S|-|B_i(S)|\le p_i+e_i\qquad(S\subseteq O_i).
$$
Indeed the maximum of the left side is the number of unmatched
vertices on the left. Subtracting $p_i$ removes the unavoidable
mismatch of the two side sizes.

## Proof at the boundary

Assume there is no required cycle. The small-cutoff reduction lets us
assume $D$ is 3-free. At $n<3r$ the existing first-moment inequality
in [GapMatching](DirectCH/GapMatching.lean) already rules out (1).
Fix $n=3r$ for the rest of the argument. Write $d_i=|I_i|-r$ with
$I_i$ the predecessors of $i$. Then $p_i=(d_i+1)_+$.

Use the [coverage rates](EchoMixed.md) $h_{ij}$ forward and
$g_{ji}$ on the reverse graph, all vertex weights one. Set
$$
\begin{aligned}
  x_{ij}&=(1-h_{ij})_+,& F_i&=\sum_{i\to j}x_{ij},\\
  y_{ij}&=(1-g_{ji})_+,& G_j&=\sum_{i\to j}y_{ij},\\
  T&=\sum_{i\to j}x_{ij}y_{ij}.
\end{aligned}
$$
The first sum fixes $i$, the second fixes $j$. $F_i,G_j$ are the
maximum Hall deficiencies in their respective rows by exactness on
the set of prices below one. Let $F,G,P,S,Q$ be the sums of
$F_i,G_i,p_i,e_i,e_i^2$, respectively. Put $H=n-|L|$.
The full reverse row gives $G_j\ge 2p_j-1$ when $p_j>0$. Thus
$$
                  F\le P+S,\qquad G\ge2P-H.                        \tag{2}
$$

### Counting in both directions

[GapHinge](DirectCH/GapHinge.lean) gives
$$
           G-T\le F-n,\qquad F-T\le G-n,\qquad T\ge n.             \tag{3}
$$
This version of the [hinge inequality](CutStraddle.md) allows zero
rates, which can occur after trimming. To see the first inequality,
let $q_{ki}$ be the maximum reciprocal forward rate along paths
$k\to l\to i$, or zero when there is no such path. A path ending
at a gap has a positive first rate by the coverage witness. On
$i\to j\to k$ with $k\in Z_i$ one has $q_{ki}\le g_{ji}$ by the
opposite-arc bound on a directed square. Transfer the test
$y_{ij}\le(1-q_{ki})_+$ through the forward coverage cuts. The
result bounds $\sum h_{ij}y_{ij}$ by the sum of $(1-q_{ki})_+$
on ordered gaps. A second transfer at the clipped reciprocal
shows $\sum\min(1,h_{ij})\le\sum\min(1,q_{ki})$. The two gap
terms together sum to the number of ordered gaps, $nr-n$.
Now $1-x_{ij}\le h_{ij}$ gives (3) in the first direction. Exchange
orientations and add to obtain $T\ge n$.

### The new share bound

For **each** arc $i\to j$ with $p_j>0$,
[GapParent](DirectCH/GapParent.lean) proves
$$
               G_j\ge 1,\qquad (p_i+1)y_{ij}\le G_j.               \tag{4}
$$
Take the reverse price witness $U\subseteq I_j$ containing $i$.
Let $b$ count its reached gaps. The rate witness and the maximum
deficiency give $b\le g_{ji}|U|$ and $|U|\le b+G_j$. In
particular $y_{ij}(b+G_j)\le G_j$. The predecessors of $i$ are
in $I_j$ or the reached gaps, and $i$ itself cannot be its own
predecessor. Hence $b\ge|I_i|+1-|I_j|$. If $p_i>0$ then
$b+G_j\ge d_i+1-d_j+2d_j+1\ge p_i+1$. If $p_i=0$, $G_j\ge1$
suffices. This proves (4).

Define $z_{ij}=y_{ij}/G_j$ when $p_j>0$, and zero otherwise.
Then $\sum z_{ij}=H$, $0\le z_{ij}\le y_{ij}$, and
$(p_i+1)z_{ij}\le1$.

### The cost of a large forward discount

Put $f_i=p_i+e_i$. [GapFraction](DirectCH/GapFraction.lean) proves
$$
 x_{ij}\le 0.3427,\qquad
 x_{ij}-0.304\le 0.01(f_i-2)_+x_{ij}.                             \tag{5}
$$
The first bound uses [DuplexDegree](DuplexDegree.md) on the
forward witness. It implies the second at $f_i>15$. Otherwise a
witness of deficiency $a\le f_i$ induces minimum outdegree at least
$a$, so it has at least $3a+1$ vertices by
[IntegralRows](DirectCH/IntegralRows.lean). Therefore
$x_{ij}\le f_i/(3f_i+1)$. The remaining quadratic is
$f_i^2-10.8f_i+30.4=(f_i-5.4)^2+1.24$.

Charge $x_{ij}(y_{ij}-z_{ij})$ at the first rate of (5), and
$x_{ij}z_{ij}$ at the second. By (4) the sum on one arc satisfies
$$
 10000 x_{ij}y_{ij}+387z_{ij}
 \le 3427 y_{ij}
        +100\,\frac{(f_i-2)_+}{p_i+1}x_{ij}.
$$
The last term sums over one row using $F_i\le f_i$ and
$$
    \frac{(f_i-2)_+ f_i}{p_i+1}
       \le p_i-{\bf1}_{p_i>0}+e_i^2-e_i.
$$
For $p_i\ge1$ and $f_i\ge2$, clearing denominators leaves
$p_i(e_i-1)(e_i-2)+e_i-1\ge0$. This uses integrality.
The remaining cases follow immediately from $e_i^2\ge e_i$.

[GapRebate](DirectCH/GapRebate.lean) now yields
$$
       10000T+387H\le3427G+100(P-H+Q-S).
$$
Equations (2) and (3) imply $P\le T+S-n+H$ and
$G\le2T+2S-2n+H$. Substituting and using $T\ge n$ gives
$10000n\le3040H+6854S+100Q$, contradicting (1).
