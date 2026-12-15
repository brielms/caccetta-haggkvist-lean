# The cubic threshold cannot be approached

**Update.** [DuplexDegree](DuplexDegree.md) gives the explicit coefficient
$0.342699$ by counting the two directions of uncovered nonedges and
raising the intermediate prices on a set of exterior targets.

**Lean proves a uniform strict improvement at cutoff three.** The
coefficient is separated from the old cubic root by an absolute
positive amount. The proof does not give a useful new decimal
threshold. CH(3) remains open.

Let $b$ be the root in $(1/3,7/20)$ of $2b^3-7b^2+8b-2=0$. Put
$$
 t=1-b,\qquad a=\frac{t^2}{1+t}.
$$
The cubic says $2tb=(1+t^2)(1-2b)$. In particular
$b-t(1-2b)>0$ and $t^2+t>1$.

**Theorem.** Some absolute $\eta>0$ satisfies
$\delta^+(D)\le (b-\eta)(n-1)$ on every nonempty $n$-vertex
digraph without closed directed walks of lengths one, two or three.

The proof examines the sets that must absorb small changes in the
two prices. Changing the intermediate price identifies vertices
outside these sets. Changing the endpoint price forces the sets at
those vertices to have size $a$. A successor outside that set then
has three disjoint sets of forbidden targets, leaving too little
space for its outdegree.

## Lean statements

[CubicExclusion](DirectCH/CubicExclusion.lean) proves the following
results in `LeanCH.DirectCapstone.PathPrune.Separation`.

* `root_exists` places a zero of the cubic in $[0.342,0.343]$.
* `strict_degree` gives the theorem above.
* `strict_weighted` gives a vertex $i$ with
  $w(O_i)\le(b-\eta)(\sum_j w_j-w_i)$ for every nonnegative weighting.
* `strict_cycle` gives a directed cycle of length at most
  $\lceil n/r\rceil$ in every loopless digraph of order $n>0$
  and minimum outdegree at least $r>0$ when $r>(b-\eta)(n-1)$.

Each statement uses one $\eta>0$ independent of the graph, order and
root in the indicated interval. A common value can be taken by
decreasing the constants. The proof below uses limiting language
for clarity. The [finite version](#finite-counting-argument-in-lean)
uses explicit estimates and induction on a natural number.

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

## Finite counting argument in Lean

[CubicFrame](DirectCH/CubicFrame.lean) specifies a regular graph
with vertex prices summing to one, each at most $\delta^{16}$,
and $b-\delta^{16}\le d\le b$, with $0<\delta\le10^{-6}$.
The proof finds **one** $\delta$ excluding every such graph.

1. [CubicPrice](DirectCH/CubicPrice.lean) uses $\lambda=\delta^6$
   and $\epsilon=\delta^{10}$. The three integral tests hold with
   error $\delta$. In fact the perturbed local comparisons in
   [CubicPriceChoice](DirectCH/CubicPriceChoice.lean) have no error.
   Optimality at $T_i$ applied to $S\cup T_i$ gives
   $|B_i(S)\setminus Y_i|\ge(t+\lambda)|S\setminus T_i|$, and
   $|B_i(S)\cap Y_i|\ge t|S\cap T_i|$. Use
   $(1-\epsilon)(t+\lambda)\ge t$ on the first part.
2. [CubicArea](DirectCH/CubicArea.lean) bounds the missing mass
   from $T_i$ to its exterior by $10\delta^6$ in each row.
   [CubicTrap](DirectCH/CubicTrap.lean) then gives
   $|T_i\cap\{s\ge0.121\}|\le\delta$ and
   $\int_{T_i}|Y_j\cap Z|\,dj\le |T_i\cap Z|+\delta$ for every $Z$.
3. [CubicPivot](DirectCH/CubicPivot.lean) implements the three
   forbidden sets with fixed constants. If $h_i\ge0.259$ and
   $h_j\le0.262$ on $Z$, then $|Y_i\cap Z|\le0.168$.
4. Write $P_x=\{j:l_j\le x\}$. For $0<x\le10^{-12}$ and
   $\delta\le x/10^8$, [CubicDemand](DirectCH/CubicDemand.lean)
   gives $\int s\ge0.134$ and $|P_x|\ge0.01$.
   On $Z=P_x\cap\{h\le0.262\}$ the third test requires at least
   $0.169|Z|-\delta$ of incoming $Y$ mass. The first two tests
   control the exceptional indegrees. For $y\ge10^8 x$ the trapping
   estimate limits the supply from outside $P_y$ to $(x+\delta)/y$.
   The pivot limits supply from inside $P_y$ to
   $0.168|P_y|+1000\delta$. Combining the estimates gives
   [CubicLevels.gain](DirectCH/CubicLevels.lean),
   $
      |P_y|\ \ge\ |P_x|+10^{-5}.
   $
5. Starting at a final threshold $10^{-12}$, choose earlier
   thresholds successively smaller by a factor $10^8$. Induction
   gives a positive common tolerance for any finite number of steps.
   With $100001$ steps the last set would have mass greater than one.
   This accounts for the extremely small improvement obtained here.
6. [CubicDegree](DirectCH/CubicDegree.lean) first deduces the
   coefficient $b-\delta^{16}/4$ with the full order $n$. Indeed
   the old bound $r\le b(n-1)$ makes $1/n\le\delta^{16}$ automatic
   in any violation. A lexicographic product argument then gives
   the same coefficient with $n-1$. [CubicWeighted](DirectCH/CubicWeighted.lean)
   uses independent copies with integer multiplicities and weighted
   products to obtain the weighted theorem.

## Scope

For the weighted implication with the root weight removed, suppose a nonnegative weighting violates it strictly at
every vertex. Pass to its positive support, normalize, and approximate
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
