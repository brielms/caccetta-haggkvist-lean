# Signed reserves and total shortfalls at cutoff three

[Mass-preserving routing](MassPrices.md) retains the individual
opposite losses in a linear program, including when the aggregate
penalties below are too large.

**Theorem.** Let $G$ be a loopless digraph on $0<n\le3r$ vertices
with minimum outdegree at least $r>0$. Assume that every nonempty
subset $S$ of an outgoing neighborhood contains a vertex with at
most three successors in $S$. Then there is a directed cycle of
length at most $\lceil n/r\rceil$.

This is [literal_CH3_of_local_three](DirectCH/GapLocal.lean).
There is no bound on the order, the indegrees or the number of
disjoint cycles in outgoing neighborhoods. To check the hypothesis,
repeatedly remove a vertex of current outdegree at most three in
each neighborhood. If all are removed, take the first removed member
of any specified subset. If the procedure stalls, the remaining set
violates the hypothesis. **The unrestricted case of CH(3) is open.**

## Unequal bounds

One can assign each vertex $i$ a different local limit $e_i$ in
place of three. Put $\delta=1+3r-n$. Either test below suffices,
by **literal_CH3_of_local_degree_list**.

* $342699\sum_i e_i<1000000\,n\delta$.
* For some integer $0\le m\le15$, every $e_i\le m$ and
  $m\sum_i e_i<(3m+1)n\delta$.

For example, at $n=3r$ it suffices for all the limits to be at most
four and their average to be below $13/4$. The first test permits
arbitrarily large individual limits.

A more general test uses the actual graph. Trim to any spanning
subgraph with exactly $r$ exits per row. Write $O_i,I_i,Z_i$ for
successors, predecessors and distinct nonneighbors there. Let
$B_i(T)=Z_i\cap\bigcup_{j\in T}O_j$ and
$$
                   D_i=\max_{T\subseteq O_i}(|T|-|B_i(T)|).
$$
By **literal_CH3_of_gap_caps** it suffices to have $D_i\le e_i$
on this subgraph. Equivalently, a maximum matching from $O_i$ to
$Z_i$ along arcs leaves at most $e_i$ heads unmatched. A graph
without short cycles and satisfying the local degree list has these
caps on every trimming. Indeed a witness $j$ of internal outdegree
at most $e_i$ in $T$ has all its other successors in
$(O_i\setminus T)\cup B_i(T)$.

## The weighted comparison

Fix a 3-free graph, positive weights $w$ and positive demands $v$.
Let $A$ be adjacency, $E$ the ordered gap matrix, and $F\le E$ the
pairs with two-step paths in both directions. Use any $c\ge0,x_i$
such that for all $i$ and $T\subseteq O_i$,
$$
          v(T)\le(1+c)w(B_i(T)),\qquad
          v(T)\le w(B_i(T))+x_i.                              \tag{1}
$$
The unused capacity bound is
$$
           K(v,x)=w^\top Ew-w^\top Av+\sum_i w_i x_i.
$$
Use a second assignment $a,d,y$ satisfying (1) with the same
endpoint weights $w$. [GapBalance](DirectCH/GapBalance.lean) gives
$$
  w^\top Av+w^\top Aa
  \le w^\top Ew+v^\top F a+d K(v,x)+c K(a,y).                 \tag{2}
$$
The two coefficients multiply the unused capacity of the opposite
assignment. There is no assumption that the demands are at most $w$.

To prove this, compute the [coverage rates](EchoMixed.md) $h_{ij}$
for demands $v$ and endpoint weights $w$. For a gap $ik$ let
$p_{ik}$ be the maximum $1/h_{ij}$ over $i\to j\to k$, zero if there
is no such path. Set $s_{ik}=1-p_{ik}$. The ratio in (1) implies
$s_{ik}\ge-c$. The absolute bound in (1) gives
$$
              \sum_{ik\in E} w_i w_k (s_{ik})_+\le K(v,x).
$$
Here is the key clipping step of [GapClip](DirectCH/GapClip.lean).
Transfer the test $\min(1,1/h_{ij})$ along the arcs to get
$$
 \sum_{k\in Z_i}w_k\min(1,p_{ik})
       \ge \sum_{j\in O_i}v_j\min(1,h_{ij})
       \ge v(O_i)-x_i .
$$
The second inequality uses tightness on the subset $h_{ij}<1$
and the absolute cut bound there. Subtract from $w(Z_i)$ and sum.
Now the signed product satisfies
$s_{ik}s'_{ki}\ge-d(s_{ik})_+-c(s'_{ki})_+$.
Insert this in the [independent price comparison](DirectCH/EchoMixed.lean)
to obtain (2).

## Why this rules out the local class

Set $v=a=w$, $x=y$ and $c=d$. With $\Delta=w^\top(A-E)w$,
equation (2) gives
$$
                      (1+c)\Delta\le c\sum_i w_i x_i.          \tag{3}
$$
For unit weights on the trimmed graph $\Delta=n\delta$.
If $|T|-|B_i(T)|\le\beta |T|$ with $0\le\beta<1$, take
$c=\beta/(1-\beta)$ and $x_i=e_i$. Thus $n\delta\le\beta\sum e_i$.

Every positive shortfall $f$ on $T$ forces minimum internal outdegree
at least $f$. The [degree bound](DuplexDegree.md) gives
$\beta=342699/1000000$. When $f\le m\le15$, the
[integer result](DegreeTail.md) instead gives $3f+1\le|T|$, so
$\beta=m/(3m+1)$ works. This proves the two tests in
[GapOrders](DirectCH/GapOrders.lean). With $m=3$ the right side is at
most $9n/10$ while $n\delta\ge n$.

On a first shifted failure take $w=(I+3A-J)^{-1}\mathbf1$ and
$W=\sum w_i$. Then $\Delta=W$. Proper support minimality gives
$3w(B_i(T))\ge2w(T)+w_i$ for every nonempty cut. The common ratio
can use $1/(1+c)=(2+\min w_i/W)/3>2/3$. Hence any absolute
bounds must satisfy $\sum_i w_i x_i>3W$. See
[first_cost](DirectCH/GapTarget.lean).

## Only the unmatched part of the smaller side

[UnmatchedMoments](UnmatchedMoments.md) removes the indegree
restriction at $n=3r$. It proves the cycle conclusion if a
maximum matching misses at most one vertex on the smaller side
in each row. It also allows varying counts via their first two
moments. The first-moment bound below remains useful for $n<3r$.

[GapExtra](DirectCH/GapExtra.lean) improves the
[earlier bound](DirectCH/PathLiteral.lean) on the additional
shortfall. For each row in an $r$-out-regular spanning subgraph,
match $O_i$ to $Z_i$ using arcs from the first set to the second.
Let $e_i$ now bound the number left unmatched on the **smaller**
side by a maximum matching. Equivalently,
$$
        D_i\le (r-|Z_i|)_+ + e_i.
$$
Let $L=\{i:r\le |Z_i|\}$. At $n\le3r$, any counterexample must satisfy
$$
       2\sum_i e_i\ \ge\
       \delta\left(\frac{657301}{342699}n+|L|\right).          \tag{5}
$$
The earlier result gave just $\delta |L|$ on the right.
If $D_i\le15$ for every row, replace the fraction in (5) by $31/15$.
See [GapMatching](DirectCH/GapMatching.lean).

In particular **one unmatched vertex on the smaller side per row**
suffices to force the cycle when $n<3r$. At $n=3r$ it suffices as
well if every indegree on the chosen subgraph is at most $r+13$,
since then $(r-|Z_i|)_+\le14$. This is
**literal_CH3_of_one_unmatched**. The first bound (5) also gives
the conclusion at $n=3r$ with no upper limit on indegrees if
$342699|L|>28097n$ and each $e_i\le1$.

Here is the weighted proof. Write
$$
 u_i=w(O_i)-w(Z_i),\qquad \sigma_i=w_i+3w(O_i)-\sum_jw_j,\qquad
 P=\sum_i w_i (u_i)_+,\qquad S=\sum_i w_i e_i .
$$
Take $x_i=(u_i)_++e_i$ in (1) with $v=w$ and $0\le c\le1$.
Put $L=\{i:u_i\le0\}$ and $Y=\sum_{i\in L}w_i\sigma_i$.
Equation (3) gives $(1+c)\Delta\le c(P+S)$.
In the [asymmetric pruning bound](DirectCH/CrossCut.lean) use
the full weights with allowances $x_i$ in one direction.
In the other direction keep $w_i/(1+c)$ outside $L$ and zero
on $L$, requiring no allowances. Since
$w(I_i)-w(Z_i)=2u_i-\sigma_i$, this gives
$$
              2P-\Delta+Y\le(1+c)(P+S-\Delta).
$$
Eliminating $P$ yields $2cS\ge\Delta+cY$.
On the first shifted failure $\sigma_i=1$ and $c<1/2$, hence
$2S>2W+w(L)$. On regular rows at unit weights,
$\sigma_i=\delta$ and $c=\beta/(1-\beta)$, giving (5).

## A linear program and its limits

Fix the first demands $v=w$ and choose the smallest $c,x_i$
satisfying (1). With $g=A^\top w-Ew$, the remaining sufficient
test in **Transfer** is
$$
        g^\top a-dK(w,x)-cK(a,y)\ge g^\top w,                  \tag{4}
$$
with $a>0,d\ge0,y$ satisfying (1). All remaining constraints are
linear. The left side is at most $-g^\top w$ by (2).
Thus (4) implies $\Delta\le0$. Proving it for the canonical weights
in either orientation of every completed first failure would close
the conjecture. The Lean implication is
**literal_CH3_of_shortfall_transfer**, with that hypothesis still open.

[check_gap_prices.py](check_gap_prices.py) ran on Colab with
`--sample --substitute`. The solver proposes prices or dual multipliers.
The checker verifies them using integers and rational numbers. The
14 base controls and 542 sampled positive equalizers with nonzero
slack passed (4). The sample can contain repetitions. All these
controls have $g^\top w<0$, so this gives no instance of the
first-failure hypothesis.

On substituting one control inside another, the row targets split
into disjoint internal and external parts. The external targets are
identical for heads of the same block. It suffices to enumerate whole
blocks there since the demands are nonnegative. Of 945 substitutions
with positive weights, 803 passed and 142 failed (4). Taking separate
$c,d$ for inner and outer pairs, with the same demands, left four
failures. The split works because reversing a gap preserves its
inner or outer status. This refinement and the examples are outside
Lean.

For the negative checks the solver even allows zero demands.
In a row part of weight $u$ write $b_S=w(B(S))$, $Z$ for its gap
mass and $R$ for its set of heads. The solver uses variables
$U\ge Z-b_S-a(R\setminus S)$ and $a(S)\le(1+d)b_S$.
Multiply these constraints by $\lambda_S,\mu_S\ge0$ respectively.
For each part require $\sum\lambda_S\le c u$. In each ratio group
require $\sum b_S\mu_S\le K(w,x)$ for that group. If the summed
coefficients of $a$ dominate $g$, this proves the upper bound
$\sum_{S}((b_S-Z)\lambda_S+b_S\mu_S)$ on the left side of (4).
The checker rounds, enforces the budgets and pays any remaining
coordinate deficits explicitly.

The four failures used the 17-vertex control numbered 8 as template.
With zero-based labels, the replaced vertex and inserted control
were $(15,7),(1,7),(4,7),(15,8)$. The normalized upper bounds on
the margin in (4), dividing by $|\Delta|$, were approximately
$-0.05172,-0.01222,-0.00753,-0.000315$. On the same four graphs the
prices from the split calculation succeeded when we used
$$
        \sum_{ik\in E} w_iw_k\max(0,-s_{ik}s'_{ki})
$$
in place of the two aggregate penalties. The respective normalized
margins were $0.4469,0.4594,0.4542,0.4514$. This calculation retains
the actual location of opposite losses and drops all favorable
products. Whether it always suffices on a first failure is open.
