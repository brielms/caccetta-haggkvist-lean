# Choosing the head after seeing the charges

A fixed assignment of masses and receipts can be replaced by a
**single vertex chosen as a function of the charges**. The quantifier
exchange is exact. It is proved in Lean, including for zero mass at
some heads. A proof that the resulting test always succeeds on a
first failure of CH(3) is still missing.

## The test

Use the notation of [DegreeTilt](DegreeTilt.md). In particular the
weight vector $w>0$ and the first rates are fixed before this test.
Write $W=\sum_j w_j$, $D_j=w(I_j)-w(O_j)$, and $s_{ki}=1-Q_{ki}$.
Suppose the graph is 3-free and $w_i+3w(O_i)$ is constant.

Allow the following real charges on ordered gaps and arcs.
$$
  \min(0,s_{ki})\le t_{ik}\le\max(0,s_{ki}),\qquad
  z_{ij}\le t_{ik}\quad (i\to j\to k,\ k\in Z_i).
$$
Then the test is
$$
 \boxed{\ \forall t,z\quad\exists j:\quad
 W\left(\sum_{i\to j} w_i z_{ij}-2D_j\right)
 \ \le\ \sum_{ik\in E} w_i w_k t_{ik}.\ }                       \tag{1}
$$
It suffices to use $z_{ij}=\min_{k\in B_i(\{j\})}t_{ik}$. Every such
set is nonempty by positivity of the first rates. Thus the remaining
question is a weighted vertex inequality for a real array on gaps.
A proposed refutation of (1) requires one simultaneous strict linear
system, with a strict reverse inequality for **every** vertex.

[GapHead](DirectCH/GapHead.lean) proves **head_iff**, identifying
this condition with [Repairs](MassPrices.md). The theorem
**literal_CH3_of_head_test** needs (1) in either orientation of
a completed first shifted failure, with the forward equalizer for
that orientation. These are the same hypotheses on the graph as
for the earlier mass-preserving problem.

## Proof of the exchange

Let $g_j=w(I_j)-w(Z_j)$, $\Delta=g^\top w$ and
$B=\sum_{ik\in E}w_iw_k t_{ik}$. For fixed $t,z$ define
$v_j=g_j-\sum_{i\to j}w_i z_{ij}$. Without the equalizer hypothesis
the test is $B+Wv_j\ge\Delta$. For equalized rows one has
$g_j=2D_j+\Delta/W$, giving (1).

If $a,p$ form a fixed repair then for every allowed $t,z$
$$
  \Delta
  \le g^\top a-\sum_{ik\in E} w_iw_k(p_{ik}-1)t_{ik}
  \le B+\sum_j a_j v_j
  \le B+W\max_j v_j .
$$
The middle inequality uses the cover test for the sign-reversed
charges. This direction is [GapScore](DirectCH/GapScore.lean).

Conversely fix $t$ and use the largest possible $z$. Put all $W$
on the chosen head $j$ and for each incoming arc $i\to j$ route to
a single minimizer of $t_{ik}$. This attains $B+Wv_j$ against $t$.
There are finitely many such pure actions. Each action has affine
payoff against the box of gap charges. Any probability distribution
on the corners has mean in that box, so the best response to the
mean works against the distribution. By finite minimax a single
mixture of pure actions works against all corners. Both the head
masses and the receipts mix linearly. For this fixed mixture choose
the adverse corner, independently on each gap. The charge becomes
the positive-part cost of the original repair. See
[GapAdapt](DirectCH/GapAdapt.lean) and
[GapResponse](DirectCH/GapResponse.lean), especially
**repair_of_responses** and **responds_iff**.

## Why a short fixed list cannot replace the response

Here is a family at every $r\ge2$. It is a paper argument with
finite checks. On $\mathbb Z/(3r+2)$ take the positive steps
$$
                   1,\ldots,r-1,\quad r+1 .
$$
There is no digon. A triple summing to $3r+2$ would need a step
of size $r$ since the maximum triple sum is $3r+3$. Thus the graph
is 3-free. At vertex zero the gaps are
$$
                   r,\quad r+2,\ldots,2r,\quad 2r+2 .
$$
For $1\le j\le r-1$ the head $j$ reaches both $r$ and $r+j+1$.
The last head $r+1$ reaches every gap except $r$. Hence every
nonempty set of heads reaches at least one more gap than its size,
and all gaps have paths in both directions. The full row minimizes
the coverage ratio with unit weights. Every rate is $(r+1)/r$, so
every opposite reserve is $\sigma=1/(r+1)$.

These graphs are prime. If a module contains a pair, rotate and
order it as $0,d$ with $1\le d\le (3r+2)/2$. If $d>1$, vertex 1
distinguishes the pair and must belong to the module. From any
consecutive pair $x,x+1$, the three vertices $x+r,x+r+1,x+r+2$
are forced by the same argument. Thus the set of starts of
consecutive pairs is closed under adding both $r$ and $r+1$.
It is the entire cyclic group.

Now $D=0$ and all charges $t$ are nonnegative. In row $i$ assign
each head $j$ to the distinct gap $j+r+1$. Summing the inequalities
for $z$ over the arcs gives at most $\sum_{ik\in E}t_{ik}$. A vertex
minimizing the incoming charge therefore satisfies (1).

In contrast, fix a nonempty candidate list $S$ with $2|S|<n$.
For each $j\in S$ use row $i=j-1$. Through $j$ this row reaches
exactly the two gaps $i+r,i+r+2$. Put charge $\sigma$ on these
two gaps and on $i\to j$, leaving every other charge zero. For
each candidate the left side of (1) is $n\sigma$, whereas the right
side is only $2|S|\sigma$. So **no such list suffices**.

Equivalently, in any fixed mass repair the gain change is zero,
forcing zero loss. As the reserves are positive, every gap receipt
is at most one. The same two targets force $a_j\le2$ at every
vertex, so the support has size at least $\lceil n/2\rceil$.
These examples are two vertices beyond $n=3r$. They disprove
a bounded-list shortcut on prime equalizers, without exhibiting
a CH counterexample.

## A switch from positive to negative imbalance

For a concrete example use base control 11 with sixteen vertices,
$W=183731747$ and $C=153103385$. Label the vertices from zero.
Use $z$ at its upper limit for each arc. At $t=0$ the only successful
heads in (1) are $0,2,4,10$, precisely the four with $D_j>0$.

Now give 47 ordered gaps positive charges with denominator 30, leaving
all other charges zero. The list in **switch** in the checker below
is verified directly against the first rates. Define the margin
$$
   m_j=B+W\left(2D_j-\sum_{i\to j} w_i z_{ij}\right).
$$
Here $30B=57928075773952166$. In the same order as above,
$$
 (30m_0,30m_2,30m_4,30m_{10})
 =(-116238178850169,-271604316357827,-80456053658425,-464789429204471).
$$
All the other heads except 8 succeed. Each has $D_j<0$.
Thus restricting attention to heads with nonnegative imbalance
would lose even the adaptive response. This calculation uses
integer margins and needs no optimization solver.

## How small could the coefficient be for arbitrary weights?

This is a separate stress test. Change the coefficient of $D_j$
in (1) to a constant $\lambda$ and allow arbitrary positive
weights. Any positive universal constant for this stronger problem is
**at least $3/2$**. The example below uses weights that do not
satisfy the equalizer condition. It does not set a lower bound for
the narrow CH(3) application.

Take bit rows
$(1282,268,1696,496,1313,1089,1409,1041,1028,249,2048,522)$.
Put mass $M\ge 4$ on vertices $0,4,7,10$ and one on the rest.
The heavy vertices form a transitive tournament. Use the following
charges and zero elsewhere.

| Ordered gaps | Charge |
|---|---:|
| $(1,4),(11,0),(11,4),(11,7)$ | $1-M$ |
| $(1,7),(5,7),(8,7)$ | $1-2M/3$ |
| $(0,11),(4,11),(7,11)$ | $1-1/M$ |

To verify the intervals, in row 4 the heavy head 0 reaches only 1.
In rows 0, 4 and 7, head 10 reaches only 11. These singletons
force reciprocal rate at least $M$ for the indicated targets.
In row 7 the two heads 0 and 4 reach respectively $\{1,8\}$ and
$\{5,8\}$. Each has weight $M$ and head 10 reaches a disjoint
target. Their joint rate is $3/(2M)$. In row 11 the heads are
1, 3 and 9. Only 3 and 9 reach heavy gaps. Each of the two reaches
at least two heavy gaps, and their union contains three. When a
cheapest group first includes one of them, removing that head or
both such heads from the group would save at least $M$ per removed
head. The first such rate is therefore at least $M$. Subsequent rates
are no smaller.

For the largest possible arc charges write $L_j=\sum_{i\to j}w_i z_{ij}$.
Here $W=4M+8$, $B=-6M^2+10M-3$ and, in vertex order,
$$
\begin{aligned}
 \lim D/M &= (1,1,-2,-2,-1,-1,-3,-3,1,-3,3,1),\\
 \lim L/M &= (0,0,-4/3,-2,0,0,-2/3,0,0,-1,3,0).
\end{aligned}
$$
For any $1\le\lambda<3/2$ every limit of
$(\lambda D_j-L_j+B/W)/M$ is strictly negative. For $0<\lambda<1$
multiply the charges at $\lambda=1$ by $\lambda$, preserving strict
failure. With $M=1000$
and $\lambda=149/100$ even the largest margin
$B+W(\lambda D_j-L_j)$ is $-153479/25$. The integer and rational
checks in **concentrated** use the actual coverage rates.

## Finite checks

[check_head_response.py](check_head_response.py) checks the family
at $r=2,\ldots,12,17,23,35,51$. It also tests the best single head
fixed before seeing the charges. For a fixed $j$, initially charge
every negative sign for a missing receipt. In each row entering $j$
the full demand $W$ can fill all reachable targets, so remove their
missing-receipt charges. Any excess goes to a target with the smallest
positive-part rate. This gives the optimal fixed-head cost.

On Colab, controls 8 and 11 (zero-based) out of the 14 base controls
had no successful fixed head. The best margins divided by $W^2$
were $-0.00045039$ and $-0.04424220$ respectively. Both admit mixtures
by the exact degree tests in [DegreeTilt](DegreeTilt.md). The
optional `--sample` sweep found a successful fixed head in all
542 sampled positive equalizers. The sample may contain repetitions.
