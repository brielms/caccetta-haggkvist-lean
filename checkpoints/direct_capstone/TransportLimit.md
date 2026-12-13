# An exact limit for simultaneous endpoint updates

The simultaneous update has an exact limiting ratio $\rho$.
It equals the least common upper bound one can achieve on the endpoint
loads by choosing reciprocal prices. A fixed distribution on endpoints
attains the corresponding maximin value. For any completed first
shifted failure, Lean proves $\rho<1$. **The missing step for CH is a
lower bound of one under the first-failure hypotheses.**

## Prices and the update

Fix positive $w$ and write $s=(q-1)Aw-A^\top w$. Assume $s>0$.
At each separation $1\le t\le q-2$, use [the same links as before](TransportAffinity.md)
between two copies of the arcs. A price pair $h,g\ge0$ is feasible if
$h_e^{(t)}g_z^{(t)}\ge1$ for every linked pair $e,z$.
There is no extra floor in this optimization. Form a vector $p$ indexed
by two copies of the vertices, with
\[
 p_{L,i}=\frac{\sum_{t,j:i\to j}w_j h^{(t)}_{ij}}{s_i},
 \qquad
 p_{R,l}=\frac{\sum_{t,k:k\to l}w_k g^{(t)}_{kl}}{s_l}.
\]
Write $\mathcal P$ for the set of these load vectors.

Start with any $x_0>0$. At round $n$ minimize $x_n^\top p$ over
$\mathcal P$ and multiply each coordinate of $x_n$ by the selected
$p_i$ to obtain $x_{n+1}$. The minimization separates over $t$.
For an arc $i\to j$ the two requests are
$x_{n,L,i}w_j/s_i$ and $w_i x_{n,R,j}/s_j$. Thus the existing
[minimum-ratio cut algorithm](TransportReversal.md) supplies the step.

[TransportLoads](DirectCH/TransportLoads.lean) proves the cost identity.
[TransportRadius](DirectCH/TransportRadius.lean) proves existence of
positive trajectories whenever the minimizing loads are positive, and
in particular on every completed first failure. In the latter case each
arc has a partner by the first-band argument, and each vertex has both
types of incidence.

## Limit, finite bounds and maximin

Let $Z_n=\sum_i x_{n,i}$ and $r_n=Z_{n+1}/Z_n$. Then
\[
 \boxed{\quad
 r_n \nearrow \rho =
 \inf_{p\in\mathcal P}\max_i p_i =
 \max_{\alpha\ge0,\ \sum\alpha=1}\ \inf_{p\in\mathcal P}\alpha^\top p .
 \quad}
\]
In particular the limit is independent of the positive initialization.

The argument applies whenever two feasible vectors $p,r$ admit a
feasible $v$ with $v_i^2\le p_i r_i$. Here one takes the geometric
mean of the two sets of arc prices. The link inequalities are
preserved and Cauchy–Schwarz gives the coordinate bounds. Apply this to
two successive rounds. The first round minimizes its cost, so
\[
 Z_{n+1}\le\sum_i x_{n,i}\sqrt{p_{n,i}p_{n+1,i}}
            \le\sqrt{Z_n Z_{n+2}}.
\]
Every feasible $p$ gives $r_n\le\max_i p_i$. To prove sharpness, combine
$N=2^k$ rounds by repeated geometric means. Some feasible $v$ then
satisfies $v_i^N x_{0,i}\le x_{N,i}$ for every $i$. Consequently
\[
 r_{N-1}\le\rho\le
 \left(\frac{Z_0}{\min_i x_{0,i}}\right)^{1/N} r_{N-1}.
\]
With equal starting weights the factor is $(2|V|)^{1/N}$.
[TransportJoint](DirectCH/TransportJoint.lean) and
[TransportLimit](DirectCH/TransportLimit.lean) prove these statements.
[TransportMaximin](DirectCH/TransportMaximin.lean) takes a convergent
subsequence of $x_n/Z_n$. Its limit pays at least $\rho$ against
every feasible load vector, giving a single attaining distribution.

### Relation to the earlier alternating update

For the [alternating budgets](TransportIteration.md), Lean proves
$\sqrt{C_{n+2}/C_{n+1}}\le\rho$ at every step with positive iterates.
Indeed a ceiling $r>0$ on both load vectors allows the arc prices to
be rescaled by $1/r$ on the left and $r$ on the right. The resulting
ceilings are $1$ and $r^2$. The certified left update then satisfies
$2C_{n+2}\le C_{n+2}+r^2 C_{n+1}$. Log-convexity extends the comparison
to right updates. [TransportCompare](DirectCH/TransportCompare.lean)
proves this upper bound. Equality for the limiting alternating ratio
has not been established.

### The threshold on a first failure

Use $w=(\mathrm{Id}+qA-J)^{-1}\mathbf1$. The ordered nonedge matrix
$E$ satisfies $Ew=s-\mathbf1$. For $M>0$ with $M\ge\max_i s_i$, the
diagonal bound on the two requests gives
\[
 Z_{n+1}\le Z_n-\sum_i\frac{x_{n,L,i}+x_{n,R,i}}{s_i}
           \le(1-1/M)Z_n .
\]
This proves $\rho\le 1-1/M$. The implication `literal_CH_of_joint_radius`
in [TransportThreshold](DirectCH/TransportThreshold.lean) needs the
opposite inequality $\rho\ge1$ only on the stable, completed, prime
first failures satisfying both separation conditions.

## A lower bound for every size of the delayed family

For a normalized inner weight $w$, take endpoint vectors $a,b\ge0$
each of total one. At each separation, let $d_t$ be a certified lower
bound for requests $a_i w_j,w_k b_l$ on the inner graph. Let $e_t$
pay for unit requests on a loopless outer graph $G$ with $m$ vertices
and $L$ arcs. Replace every outer vertex by a copy of the inner graph,
with complete joins, and copy $w$ into every block. Let
$C=\sum_i (a_i+b_i)s_i$ on the inner graph. For positive product
allowances, [TransportRepeat](DirectCH/TransportRepeat.lean) proves
\[
 \rho_{\rm product}\ \ge\
 \frac{m\sum_t d_t+\sum_t e_t}{m C+2(q-2)L}.
\]
Each block supplies its internal payment. For the exterior payment,
average the prices on each join against the requested endpoint weights.
Each outer link lifts to every choice of the four labels, because the
two connecting walks have positive length. The averaged prices still
satisfy the link inequality. The allowance identity counts each outer
arc once at each endpoint and holds even for an irregular outer graph.

Here is the application to the family whose alternating update can
take arbitrarily long to gain. At $q=3$ use the block $B$ with rows
$(10,1540,264,640,41,133,1041,322,593,1120,52)$, numbered from zero.
Put all left mass at 5 and all right mass at 9. Two disjoint links
are enough. They pair $(5,2)$ with $(3,9)$ and $(5,7)$ with $(1,9)$.
For $N=2952242$ and $W=Nw$ the checker verifies
\[
 2\lfloor\sqrt{W_2W_3}\rfloor+2\lfloor\sqrt{W_7W_1}\rfloor
 =1465518,\qquad N(s_5+s_9)=1402722.
\]
The two reciprocal inequalities and AM–GM give the first quantity
as an integer lower bound on the scaled score.

For $G=C_{3r+1}(1,\ldots,r)$, pair an arc of step $d$ with the arc of
step $r+1-d$ starting $r$ steps after its head. The remaining return
also has length $r$ in circular coordinates. This is a bijection of
arcs, so $e_1=2L$. The product allowance at a label $i$ is $r+s_i$.
The general Lean theorem and this application on paper give
\[
 \boxed{\displaystyle
 \rho_{G[B]}\ge 1+\frac{62796}{1402722+5904484r}>1\qquad(r\ge1).}
\]
Thus a fixed certificate works for this whole family. The number of
updates needed for a particular initialization can still grow. These
graphs have proper modules and negative shifted margin.

## Exact computational checks

Run [check_transport_limit.py](check_transport_limit.py) in Colab with
assertions enabled. The conic solver suggests prices and endpoint
masses. The upper certificate rounds the left prices to positive
rationals and reconstructs the right prices from the link inequalities.
The lower certificate uses positive rational endpoint weights and
independent minimum cuts with square roots rounded down.

For the repeated blocks the program also uses a smaller computation.
For left and right endpoint masses $A_0,B_0$ per block, the outer
payment per block is $2r\sqrt{A_0B_0}$ by the same arc pairing and
rescaling. For the upper bound take uniform exterior prices $c,1/c$.
No square containing an internal arc can cross a join. Otherwise its
projection, omitting internal steps, would be a positive closed walk
of length at most three on the outer graph. The direct computation at
order 44 checks the reduced computation independently.

| Control | Lower | Upper |
|---|---:|---:|
| $B$ | 1.194972866 | 1.194972887 |
| $r=1$, order 44 | 1.036509199 | 1.036509230 |
| $r=16$, order 539 | 1.002769454 | 1.002769513 |
| $r=128$, order 4235 | 1.000350492 | 1.000350589 |
| [Unequal-flow control](TransportFlow.md), $q=4$ | 1.001609028 | 1.001609103 |
| Same construction, $q=5$ | 1.000511321 | 1.000511905 |
| Same construction, $q=6$ | 1.000262404 | 1.000262532 |

These intervals use outward rounding. The instance calculations and
the application to the circulants are separate from the Lean proof
of the general theorems. No numerical result is used as a premise.
