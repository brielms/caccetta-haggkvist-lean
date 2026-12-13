# The cubic threshold cannot be approached

**Proof draft, not Lean checked.** This gives a strict improvement in
principle, with no numerical value for the improvement. It does not
reach CH(3). The Lean inputs are the [mixed path inequality](DirectCH/PathRatio.lean)
and the [cubic bound](DirectCH/PathCubic.lean).

Let $b$ be the root in $(1/3,7/20)$ of $2b^3-7b^2+8b-2=0$. Put
$$
 t=1-b,\qquad a=\frac{t^2}{1+t}.
$$
The cubic says $2tb=(1+t^2)(1-2b)$. In particular
$b-t(1-2b)>0$ and $t^2+t>1$.

**Claim.** Some absolute $\eta>0$ satisfies
$\delta^+(D)\le (b-\eta)(n-1)$ on every nonempty $n$-vertex
digraph without closed directed walks of lengths one, two or three.

The proof examines the sets that must absorb small changes in the
two prices. Changing the intermediate price identifies vertices
outside these sets. Changing the endpoint price forces the sets at
those vertices to have size $a$. A successor outside that set then
has three disjoint sets of forbidden targets, leaving too little
space for its outdegree.

## Setting and two consequences of the cubic

Suppose the claim fails. By the cubic bound the ratios for $n>1$
approach $b$ from below along a sequence with $n\to\infty$. Bounded
orders cannot suffice because $b$ is irrational by the rational root
test. Trim each graph to constant outdegree. Use uniform probability
measure, denote set measures by $|S|$, and integrate with respect to
that probability throughout. Each outdegree in these units is $d=b+o(1)$.

Write $O_i,I_i,E_i$ for successors, predecessors and distinct
nonneighbors. Put $h_i=|I_i|$ and $e_i=|E_i|=t-h_i+o(1)$.
All estimates involving arbitrary vertices or subsets are uniform
unless exceptions are specified. We pass to subsequences as needed.
No graph limit is required.

1. For nonempty $S$, the closed outgoing neighborhood
   $\Gamma S=S\cup\bigcup_{j\in S}O_j$ satisfies
   $|\Gamma S|\ge d+t|S|$. Apply the cubic inside $S$ to get a
   vertex with internal outdegree at most $b|S|$.
2. If every vertex of $S$ has internal outdegree at least
   $b|S|-o(1)$ then $\int_S |O_j\cap S|\,dj=b|S|^2+o(1)$.
   Put $r=|S|$, let $L$ be that integral and take a common
   lower bound $f=b r-o(1)$. Apply PathPrune.ratio within $S$
   with ratio $t$, vertex prices $1/n$ and row allowance
   $|O_j\cap S|-f$. For a nonempty subset $U$ of the internal
   successors of $j$, some vertex of $U$ has internal load in $U$
   at most $b|U|$. Its other successors inside $S$ lie among the
   internal successors of $j$ outside $U$ and the nonneighbors
   of $j$ reached from $U$, by three-freeness. This proves the
   allowance. The empty set costs nothing. Hence
   $$
    2tL\le (1+t^2)(r^2-2L)+2(L-fr).
   $$
   Solving for $L$ gives $L\le br^2+o(1)$ by the cubic, as in
   [AdaptiveLocal](DirectCH/AdaptiveLocal.lean) with the exact root.

## One set per row pays for three perturbations

For $S\subseteq O_i$ put $B_i(S)=E_i\cap\bigcup_{j\in S}O_j$.
Then $\Gamma S\subseteq O_i\cup B_i(S)$ by three-freeness, so
$$
 g_i(S)=|B_i(S)|-t|S|\ge 0
$$
by consequence 1, including the empty case directly. This is
submodular because $B_i$ preserves unions and size is modular.

Choose $\epsilon,\lambda\to0$ with $|d-b|+1/n=o(\epsilon)$
and $\epsilon=o(\lambda)$. In each row choose $T_i\subseteq O_i$
minimizing $g_i(T)-\lambda|T|$. Write
$$
 Y_i=B_i(T_i),\quad s_i=|T_i|,\quad
 l_j=\int 1_{j\in T_i}\,di,\qquad y_j=\int 1_{j\in Y_i}\,di.
$$
Thus $0\le g_i(T_i)\le\lambda$ and $|Y_i|=ts_i+o(1)$.
If $g_i(S)\le\epsilon$ then
$$
 \lambda|S\setminus T_i|\le g_i(S\cup T_i)-g_i(T_i)
 \le g_i(S)-g_i(S\cap T_i)\le\epsilon.
$$
Consequently $|B_i(S)\setminus Y_i|\le t\epsilon/\lambda+\epsilon$.
This avoids differentiating a maximum with possibly nonunique optimizers.

Let $A(u,v),E(u,v)$ be the integrals of $u_i v_j$ over arcs and
ordered nonedges respectively. Apply PathPrune.mixed_gaps with
nonnegative prices $u_i/n,v_i/n$ to get
$$
 2A(u,v)-E(u,u)-E(v,v)
 \le 2\int u_i\max_{S\subseteq O_i}
    \left(\int_S v-\int_{B_i(S)}u\right)\,di.
$$
At $u=1,v=t$ the left side is $o(\epsilon)$ by the cubic.
For any set $Z$ change one price at a time. Any maximizing set
has $g_i(S)\le\epsilon$, since the empty choice pays zero.
Expand the left side and divide by $2\epsilon$. The quadratic
errors are $O(\epsilon)$.

| change | resulting upper bound |
| --- | --- |
| $v=t-\epsilon 1_Z$ | $\int_Z(te_i-h_i)\le o(1)$ |
| $v=t+\epsilon 1_Z$ | $\int_Z(h_i-te_i)\le \int_Z l_i+o(1)$ |
| $u=1-\epsilon 1_Z$ | $\int_Z(e_i-td)\le \int_Z y_i+o(1)$ |

For instance the last row uses
$-g_i(S)+\epsilon |B_i(S)\cap Z|\le\epsilon(|Y_i\cap Z|+o(1))$.
Taking $Z=V$ in the second row gives
$\int s=\int l\ge b-t(1-2b)-o(1)>0$ with a fixed positive margin.

## Geometry of large selected sets

Consider any $T=T_i$ of size $r$ bounded away from zero. Put
$C=(O_i\setminus T)\cup Y_i$. Then
$$
 |C|=b(1-r)+o(1),\qquad O_j\subseteq T\cup C\quad(j\in T).
$$
Every $j\in T$ has internal outdegree at least $br-o(1)$.
By consequence 2 the mass of missing arcs from $T$ to $C$ is $o(1)$.
No vertex of $C$ receiving from all but $o(1)$ of $T$ can point to
any member of $T$. That member would send to at least $br-o(1)$ of
$T$, producing a triangle. The exceptional vertices of $C$ have
total mass $o(1)$ by Markov's inequality with a tolerance tending
to zero sufficiently slowly.

For all but $o(1)$ of the vertices $j\in T$,
$$
 s_j\le br+o(1),\qquad
 |T_j\setminus T|+|Y_j\setminus T|=o(1).                    \tag{1}
$$
Indeed choose $j$ missing only $o(1)$ of $C$, so $|O_j\cap T|=br+o(1)$.
Put $U=T_j$. If $U$ contains any of the good vertices of $C$,
let $B$ consist of all those good vertices in $U$. Then
$\Gamma B$ misses $T$ and lies in $O_j\cup Y_j$.
Consequence 1 gives
$$
 d+t|B|\le d+t|U|-br+o(1).
$$
But $|U|-|B|\le br+o(1)$ and $t<1$, a contradiction.
Thus $|U\setminus T|=o(1)$. If $U\cap T$ is nonempty, its closed
neighborhood has size at least $d+t|U|-o(1)$ and lies in both
$T\cup C$ and $O_j\cup Y_j$. Since $O_j$ misses only $o(1)$ of
$C$ and is disjoint from $Y_j$, this forces $|Y_j\setminus T|=o(1)$.
If $U\cap T$ is empty then $|Y_j|=o(1)$ directly.


## The part outside the selected sets

After taking a subsequence, choose a partition $P,R$ with
$\int_P l=o(1)$ and the following implication along all further
subsequences.
$$
 Q\subseteq R,\quad \int_Q l=o(1)\quad\Longrightarrow\quad |Q|=o(1).
 \tag{2}
$$
Indeed, by a diagonal subsequence let the masses of $\{l\le 1/m\}$
converge for all positive integers $m$. Let $p$ be the decreasing
limit of these limits. Choose $P=\{l\le 1/m_n\}$ with $m_n\to\infty$
sufficiently slowly that $|P|\to p$. Split $Q$ at the fixed threshold
$1/m$ and then let $m$ tend to infinity. This proves (2).
For bounded nonnegative functions on $R$, a vanishing integral
against $l$ thus implies a vanishing unweighted integral, by testing
level sets.

In fact $p>0$. We have $b-t(1-2b)>b^2$ because $b>1/3$.
Fix $\gamma$ strictly between $b^2$ and $b-t(1-2b)$.
The second price test gives a positive lower bound on
$|\{s>\gamma\}|$. But (1) and $s_i\le d$ give
$\int_{\{s>\gamma\}} l=o(1)$. Indeed for every fixed $\rho>0$,
rows of size at least $\rho$ send negligible selected mass there,
and all smaller rows together send at most $\rho$. Now apply (2)
to the intersection with $R$.

Also, $\int_R |Y_j\cap P|\,dj=o(1)$. Indeed
$$
 \int l_j|Y_j\cap P|\,dj
 \le \int |T_i\cap P|\,di
   +\int\int_{j\in T_i}|Y_j\setminus T_i|\,dj\,di=o(1).
$$
The first term is $\int_P l$, and the second vanishes by (1), again
discarding small rows first. Now apply (2).

## Three disjoint forbidden sets for one vertex

The first two perturbations on arbitrary subsets of $P$ give
$h_i=a+o(1)$ in $L^1(P)$ because $h_i-te_i=(1+t)h_i-t^2+o(1)$.
Since $t^2-a=ta$, the third perturbation gives
$$
 ta|P|-o(1)\le\int_P y=\int_P |Y_i\cap P|\,di+o(1).
$$
Choose $i\in P$ with $h_i=a+o(1)$ and $|Y_i\cap P|\ge ta-o(1)$.
This is possible since $p>0$ and we may discard a negligible set
of atypical indegrees before averaging.

Since $|Y_i|=ts_i+o(1)$ we have $s_i\ge a-o(1)$.
For $T=T_i$ and $C=(O_i\setminus T)\cup Y_i$, almost every
vertex of $Y_i\cap P$ receives from all but $o(1)$ of $T$ and
has indegree $a+o(1)$. Thus $s_i=a+o(1)$. Moreover, writing
$Z=Y_i\cap P$, the arc mass from $V\setminus T$ to $Z$ is $o(1)$.

Now $|O_i\setminus T|=b-a+o(1)$ has positive limit. Choose
$k\in O_i\setminus T$ receiving from all but $o(1)$ of $T$
and sending only $o(1)$ to $Z$. The first property holds off
a negligible set by near completeness from $T$ to $C$. The
second follows from the preceding arc count.

* $k$ cannot send to $I_i$ because $i\to k$.
* $k$ cannot send to $T$ because every member of $T$ has at
  least $ba-o(1)$ of its exits in $T$, as proved above.
* Its exits in $Z$ have negligible mass.

These three sets are disjoint subsets of the predecessors,
successors and nonneighbors of $i$, respectively. Consequently
$$
  1\ge d+|I_i|+|T|+|Z|-o(1)\ge b+(2+t)a-o(1).
$$
This is impossible. In fact $b+(2+t)a-1=t(t^2+t-1)/(1+t)>0$
because $t>13/20$.

## Scope

The same improvement applies to the weighted fraction with the root
weight removed. If a nonnegative weighting violates it strictly at
every vertex, pass to its positive support, normalize, and approximate
by positive rationals preserving strictness. A singleton cannot
violate it. Let $c>b-\eta$ be the minimum outgoing fraction there.
In a lexicographic power use independent product prices. For any word
the mass of its successors, counted at the first different coordinate,
is at least $c$ times one minus its own mass by telescoping. The
largest mass tends to zero. Clearing denominators by independent
blowup now contradicts the unweighted bound. A short cycle cannot
arise in either construction, by projecting to the first varying
coordinate of a closed walk.

The argument uses the exact equality $2tb=(1+t^2)(1-2b)$ when
dividing the price inequalities by $\epsilon$. Below the cubic
threshold this step leaves an error which need not vanish. The
proof gives no iteration of the improvement down to $1/3$.
