# Two allocations on opposite arcs

[TransportDegree](DirectCH/TransportDegree.lean) and
[TransportWalk](DirectCH/TransportWalk.lean) give two sufficient
conditions for the literal cycle bound at every positive minimum
outdegree. [TransportSum](DirectCH/TransportSum.lean) gives a choice
between two weighted tests on each minimal shifted failure.
The remaining universal test is open.

[Exact scores and reversals](TransportReversal.md) proves how to
compute the best score, shows why all blends can fail outside the
first-failure setting and gives a local improvement criterion.

## An expansion threshold

Let $D$ have $n$ vertices and minimum outdegree at least $r>0$.
For $q\ge3$, let $1\le t\le q-2$. On two copies of the arcs join
$e=(i,j)$ on the left to $z=(k,l)$ on the right when
\[
                     j\to^t k,\qquad l\to^{q-1-t}i .
\]
The exponents specify exact walk lengths. Denote the partners of
an arc set $S$ by $N_t(S)$. If $D$ has no closed walk of positive
length at most $q$ and for some $s\ge0$
\[
                       |N_t(S)|\ge s^2 |S|
                       \quad\text{for every }t,S ,
\]
then
\[
          n\ge 1+\left(2+(q-2)\frac{2s}{1+s^2}\right)r.             \tag{1}
\]
It suffices to test the left sides. Swapping the copies interchanges
$t$ and $q-1-t$. The strict reverse of (1) at $q=\lceil n/r\rceil$
gives literal CH by `literal_CH_of_arc_expansion`.

At $n=qr$ set $x=1/((q-2)r)$. If a short cycle is absent, some
nonempty $S$ at some separation satisfies
\[
          \frac{|S|-|N_t(S)|}{|S|+|N_t(S)|}\ \ge\ \sqrt{2x-x^2}.
\]
Indeed take $s^2$ to be the smallest ratio $|N_t(S)|/|S|$ over the
finite collection. This ratio is at most one by taking all arcs.
Now square $2s/(1+s^2)\le1-x$ from (1). In particular at three
the lower bound is $\sqrt{2/r-1/r^2}$.

### Checking counts of returns instead of all cuts

Choose a nonnegative matrix $B$ supported on arcs.
The load of $i\to j$ is $B_{ij}(B^q)_{ji}$. With unit arc weights
this counts walks of length $q$ from $j$ back to $i$. If every
load lies in $[s^2 M,M]$, $M>0$, expansion follows. Indeed mark
a second arc at separation $t$ and assign the pair mass
\[
                  B_{ij}(B^t)_{jk}B_{kl}(B^{q-1-t})_{li}.
\]
Both marginals give the same loads, so all the mass from $S$ fits
inside the capacity of $N_t(S)$. Thus at the actual ceiling the
condition $(q-2)r(1-s)^2<1+s^2$ suffices for the cycle conclusion.
This is `literal_CH_of_return_spread`. The tests do not require
indegree regularity.

For example replace each vertex of $C_9(1,2,3)$ by three independent
vertices with all the prescribed joins. Then $n=27$, $r=9$ and
$q=3$. The minimum and maximum return counts are 27 and 63.
Taking $s=13/20$ passes both inequalities. Using only the worst
relative error after scaling by the midpoint would give
$9((63-27)/(63+27))^2>1$, too large for the earlier error test.
This comparison concerns bounds using the two extrema alone.

## Proof by reciprocal prices

Use the [opposite arc prices](CycleTransport.md) with requests
$c_{ij}=u_i v_j$ for positive $u,v$. At each separation they give
nonnegative numbers $h_e,g_z$ with $h_e g_z\ge1$ on every linked
pair. A score $d_t$ is valid if for **every** such pair of price
vectors
\[
                 d_t\le \sum_e c_e h_e+\sum_z c_z g_z .
\]
The disjoint distance bands in
[TransportBand](DirectCH/TransportBand.lean) give
\[
             \sum_t d_t\le u^\top E u+v^\top E v,                  \tag{2}
\]
where $E$ indicates distinct nonneighbors. There are two ways
to supply a score.

1. **Expansion.** If the right neighbors of any left subset have
   at least $s^2$ times its requested mass, and conversely, write
   $a=2s/(1+s^2)$. On every link $h_e+s^2g_z\ge2s$, so
   $(a-h_e)_+\le s^2(g_z-a)_+$. Compare the weighted sums by
   applying expansion at every positive level. The reverse comparison
   pays $(a-g_z)_+$ as well. Together these give the score
   $2a\sum_e c_e$. See [TransportCuts](DirectCH/TransportCuts.lean)
   and [TransportCover](DirectCH/TransportCover.lean). Taking unit
   requests in (2) and counting both ends of every arc gives (1).
2. **Separate allocations.** Give a linked pair two amounts $F_{ez}$
   and $G_{ez}$, both nonnegative. Require only $\sum_z F_{ez}\le c_e$
   and $\sum_e G_{ez}\le c_z$. Its score is $2\sqrt{F_{ez}G_{ez}}$,
   by $2\sqrt{F_{ez}G_{ez}}\le F_{ez}h_e+G_{ez}g_z$.
   [TransportAffinity](DirectCH/TransportAffinity.lean) also allows
   a certified lower bound on each square root, or independent
   one-sided expansion tests on disjoint blocks.

The distinction matters when a block has different left and right
masses $A,B$. If the two sides match in proportion, the loss from
$A+B$ is $(\sqrt A-\sqrt B)^2$. The earlier least-squares loss on
that block was $(A-B)^2/(A+B)$. Their ratio for unequal positive
masses is $(A+B)/(\sqrt A+\sqrt B)^2$.

The starting point was the weighted energy comparison in
[Arithmetic tensor geometry, lines 3011–3055](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L3011-L3055).
The transport argument here uses the graph's reciprocal prices.
It requires no tensor theorem.

## Choosing prices at a first failure

Put $H=I+qA-J$ with $A$ the adjacency matrix,
$w=H^{-1}\mathbf1,\ p=H^{-\top}\mathbf1,\ T=\sum w=\sum p$.
For requests from $u,v$ write
\[
 L(u,v)=2(q-2)u^\top A v-\sum_t d_t,\qquad R(x)=x^\top H x .
\]
At a first failure the two proved inequalities are
\[
 \begin{aligned}
 L(p,w)&\ge2T+(q-2)\|p-w\|^2/q,\\
 L(p+w,p+w)&\ge8T-2R(p-w).
 \end{aligned}
\]
The second uses $R(p+w)+R(p-w)=2R(p)+2R(w)=4T$. The signed
difference is evaluated on the original graph. For each completed
first failure it would suffice to give scores meeting **either**
upper bound obtained by dropping the positive term containing $T$.
This is `literal_CH_of_either_test`. The choice may depend on
the graph. Neither bound has been established universally.

## Controls

[The exact checker](check_cycle_transport.py) reuses the optimal
quadratic flow. If its amount on a link is $f_{ez}$ and the two
loads are $x_e,y_z$, use $F_{ez}=f_{ez}c_e/x_e$ and
$G_{ez}=f_{ez}c_z/y_z$ on positive entries. The squared prices
$x_e/(2c_e-x_e)$ and $y_z/(2c_z-y_z)$ certify the reverse bound,
with equality on used links. Integer square roots enclose every
score between rationals.

The table shows loss minus the proposed upper bound using separate
prices or their average, with both original prices normalized to
total one. These are two-sided losses. The controls have negative
shifted margins and do not meet the first-failure hypotheses.

| Order | Separate | Average |
|---:|---:|---:|
| 9 | −0.009703 | +0.014555 |
| 15 | −0.000092 | −0.001817 |
| 19 | −0.000077 | −0.000193 |
| 22 | +0.000430 | −0.000984 |

The 27-vertex triangle control supports perfect matching despite
a strict violation of (2) for unit requests. At tight interval
circulants perfect matching gives equality. Multiplying just the
counted arc mass by $1.001$ breaks this equality. The modified
counts lie outside the incidence hypotheses.

## Why the direct tensor test loses the degree information

For a $q$-free graph put $B=I+A$. The product of the entries
$B_{i_j i_{j+1}}$ around a cyclic list of $q$ indices is one on the
diagonal and zero elsewhere. Thus for $0<a<q$ the entrywise product
of $B^a$ with the transpose of $B^{q-a}$ is the identity. Decomposing
both factors into rank-one matrices gives
$n\le\operatorname{rank}(B^a)\operatorname{rank}(B^{q-a})$.
The same identity holds with $I+qA$. In that case both ranks are
always $n$ over the rationals because the determinant is one modulo
$q$. This particular rank test therefore gives no degree bound on
the shifted matrices. The walk calculation above keeps the arc
labels and the individual return counts.
