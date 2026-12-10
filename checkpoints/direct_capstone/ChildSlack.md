# A single equalizer and quantitative child slack

Use a positive price $w+sAw=t\mathbf1$ on a maximal 3-free digraph. Write $W=\sum w_i$, $d_i=w(N^+(i))$, $e_i=w(N^-(i))$, and $E=\sum w_i d_i$. A critical probability price has $t=W=1$. With the released-head successor stages from [DiagonalCuts](DiagonalCuts.md), put $P_i=\max_S w(S)\lambda_i(S)$ and $L=\sum w_iP_i$. Each pivot uses at most the mass of its nonneighbors. Consequently
$$
L\le W^2-\|w\|^2-2E=(s-2)E+W(W-t).
$$
At a normalized crossing, $L\ge E$ forces $s\ge3$. The extra term $W(W-t)$ matters when testing a rational coefficient below three on a graph whose normalized crossing is elsewhere.

## What the child actually pays

Fix a stage $S\subseteq X=N^+(i)$ and its largest minimum-ratio set $K$. Write $k=w(K)$, $D=X\setminus(K\cup N^+(K))$, and $U=N^+(K)\setminus K$. For a probability certificate $a+3A_K^\top a\le\mathbf1_K$, put
$$
T(a)=\sum_{x\in K}a_x w(N^+(x)\cap K),\qquad
u_h(a)=w_h\bigl(1-a(N^-(h)\cap K)\bigr)\quad(h\in U).
$$
For **every** such $a$ the following is an equality:
$$
g_t(K):=w(K)+s w(U)-t
= w(K)-\sum_x a_xw_x-3T(a)
  +(3-s)T(a)+s\sum_{h\in U}u_h(a). \tag{1}
$$
Indeed $\sum_x a_x(w_x+s d_x)=t$. To put $w(K)-v_3(K,w)$ in the first term, choose a minimizer of $\sum a_x w_x+3T(a)$ and use that *same* law in the other terms. Mixing the optimized first term with another law can overestimate $g_t(K)$.

The stage identity is
$$
s\,w(S)\lambda_i(S)
=(s-1)w(S)+\frac{w(S)}{k}\bigl(w_i+s\,w(D)+g_t(K)\bigr).
\tag{2}
$$
It follows by splitting $U$ into the reached successors outside $K$ and the reached nonneighbors. At a critical price below three all three terms on the right of (1) are nonnegative. Retaining the full union gap and the bonus recovers the exact stage amount. A truncated bound must be proved on its own.

## Exact replay

Each row below counts **negative** values of $s(L-E)$ or its specified lower bound. The three seeds produce 1,176 labelled positive forward equalizers, including 237 with a nonpositive reverse solution. The original 29 unpaired examples are already in the 228. The child LP checker verifies primal and dual prices with rational arithmetic.

| Seed | Forward laws | Full stage one | Internal stage one | Best stage, internal | Best stage, internal + one missed head | Full best stage |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 79467 | 228 | 5 | 9 | 2 | 0 | 0 |
| 95529 | 433 | 9 | 15 | 2 | 0 | 0 |
| 16721 | 515 | 6 | 14 | 4 | 0 | 0 |

“One missed head” keeps $s\max_{h\in U}u_h(a)$ in (1). In calculating every multi-stage bound the checker takes the best lower bound for each pivot *before* summing over pivots. At $s=5/2$ the three corpora retained 219, 417 and 496 positive recomputed prices. The full best stage passed all 1,132. Omitting the $(3-s)T(a)$ bonus while keeping the entire union gap failed on two labelled cases. These are tests at a prescribed coefficient. On uniform tight circulants $K=X$, its sink gives $v_3=1/n$ and the internal credit is exactly $(r-1)/n$.

## A lower bound from each exterior head

For $h\in U$, let $S_h=K\cap N^-(h)$ and put
$$
\ell_h=\min_{b\in\mathcal C_3(K)}b(K\setminus S_h).
$$
Every admissible law misses at least $\ell_h$ at $h$. Consequently (1) gives
$$
g_t(K)\ \ge\ w(K)-v_3(K,w)+(3-s)T(a)+s\sum_{h\in U} w_h\ell_h, \tag{3}
$$
where $a$ minimizes the internal price. Each exterior minimum can use its own optimizer. This estimate paid the eight remaining internal-only failures and all 1,176 best-stage inequalities. It was strictly smaller than the full best-stage amount on 105 graphs. At $s=5/2$ it also paid all 1,132 recomputed positive prices with the bonus included.

**Exactness on tight children.** If $w|_K>0$ and $v_3(K,w)=w(K)$, (3) is equality for every parent equalizer. Indeed every child law has nonnegative head slacks and their weighted sum is zero, since even the minimum price is $w(K)$. Thus every law solves $(I+3A_K^\top)b=\mathbf1$. The determinant is one modulo three, so the feasible law is unique. In Cramer's rule every numerator is also one modulo three, by reduction to the identity matrix with one column replaced by $\mathbf1$. The law is therefore positive at every vertex. It attains every exterior minimum simultaneously, and every head that misses any child vertex supplies a strictly positive credit. In particular the conclusion holds for every feasible $r$-out-regular child of order $3r+1$, since summing its head loads already gives $1+3r$.

The prime circulant on $\mathbb Z/29$ with differences $\{8,10,12,15,18,26,27\}$ separates (3) from keeping the largest missed head. Use unit prices. The graph is strong, maximal 3-free and has connected nonbipartite nonedge graph. At every pivot $K=X$ is the only stage. Its seven vertices have two incoming and two outgoing arcs each inside $K$. The unique law is uniform. Of the fourteen exterior heads, seven are hit by two roots and seven by three, so their *total* missed mass is $9$, while the largest individual miss is $5/7$. The internal-only bound for $3(P_i-d_i)$ is $-6$. One head gives $-27/7$ at every pivot. Equation (3) gives $+21$, the full amount. For the constant balanced mark the corresponding three global bounds are $-957,-5829/7,+609$. The exact support, bottleneck, child law and marked prices are checked in the replay.

There is a stronger bound for the reached nonneighbors themselves. Write $R_i(K)=N^+(K)\setminus(X\cup\{i\})$. Define $\underline r_i(K)$ by
$$
s\underline r_i(K)=t-\min_{a\in\mathcal C_3(K)}
\sum_{x\in K}a_x[ w_x+s\,w(N^+(x)\cap X)]
+s\sum_{h\in R_i(K)} w_h\ell_h . \tag{4}
$$
For any child law, subtracting its displayed internal price from $t$ gives its average outgoing mass into $R_i(K)$ times $s$. The difference from $s\,w(R_i(K))$ is exactly $s\sum_{h\in R_i(K)} w_h(1-a(S_h))$. Insert the minimizing law and bound each miss below by $\ell_h$. This proves $\underline r_i(K)\le w(R_i(K))$. It also dominates (3) in the stage identity: using the old minimizing law already retains its entire missed mass at heads in $X\setminus K$. All other missed-head bounds are identical.

Integrated at outgoing and incoming marked levels, both (3) and (4) paid all 939 constant and 6,200 nonconstant probes. Formula (4) recovers the full integrated price for **every** mark on $C_{3r+1}(1,\ldots,r)$ with unit weights. For a nonempty $K\subseteq X$ choose its last vertex in circular order. Its point mass is feasible, attains the minimum in (4), and reaches every head of $R_i(K)$. The same argument applies in reverse. The bijection from an arc $(i,i+k)$ to the ordered diagonal $(i,i+k+r)$ then pays each arc's mark from a distinct diagonal. Summing gives the required balanced-mark price for this equality control at every $r$.

At general cutoff $q$ the forward stage checker allows only chords from the **tail** of the marked arc on a directed $(q+1)$-cycle containing the arc. Distinct pivots use distinct ordered heads. Thus its total throughput is at most the ordered nonedge mass, and throughput at least $(q-2)E$ forces $s\ge q$ at a normalized crossing. At $q=4$ the first stage fell short on 2 of 121 positive equalizers and the best stage passed all 121. At $q=5$ the respective counts were 1 of 150 and 150 of 150.

For comparison, on the 939 paired coefficient-three prices the exact best-stage mixed forward throughput $L_+$ fell below $E_{pw}$ on 92, 163 and 174 graphs in the three runs. Using (3) for $L_+$ raised those counts to 93, 180 and 192. For the original two-sided target $\max(L_+,L_-)+R\ge2E_{pw}$, first-stage (3) failed on 4, 8 and 3 graphs. With the best stage, even the internal-only bound passed all 939 paired prices. The prime 29-vertex control above shows exactly why that last observation cannot establish a theorem for arbitrary order. The paired replay also checks $2s(R-E_{pw})=(s-2)\|p-w\|^2+s(p-w)^\top B_2(p-w)$ after normalizing each price. This follows from $s(R-E_{pw})=-(p-w)^\top(I+sA)(p-w)$ and $\mathbf1^\top(p-w)=0$.

## Where a cyclic child pays

The ten-vertex graph with row masks $(2,212,560,385,104,73,392,772,517,49)$ has forward price
$(68,194,38,83,38,83,38,38,83,83)$ and $t=650$. The best-stage internal bound sums to $-2280$. At pivot 1 its minimizing set is the directed four-cycle on $\{2,4,6,7\}$. Retaining one missed head raises the global bound to $21873$. In this graph the cyclic pivot is a large **donor**. Vertex 0 has a singleton bottleneck and a weighted deficit of $2856$.

The nine-vertex ordered witness in [DiagonalCuts](DiagonalCuts.md) shows the opposite pattern. Pivot 6 has a cyclic bottleneck $\{0,1,7,8\}$ and a weighted deficit of $498128$. Its incoming neighbors 4 and 5 have weighted surpluses $581660$ and $486180$. Restricting payments to one forward bottleneck step leaves $154919970/631$ unpaid on this graph.

An integer max-flow audit gave the following counts of graphs with unpaid deficit. Join $i$ to each member of its first bottleneck for the forward test. The undirected test allows the same incidence in either direction. A two-step payment still consumes the receiving pivot's surplus exactly once.

| Seed | One forward step | One undirected step | Up to two undirected steps |
| --- | ---: | ---: | ---: |
| 79467 | 29 | 1 | 0 |
| 95529 | 108 | 2 | 0 |
| 16721 | 127 | 7 | 0 |

## Transfers at the normalized interior crossing

Return now to $W=t=1$, and write $b_i=w_i(P_i-d_i)$. At each arc $v\to i$ let $m_{vi}=w(N^+(i)\setminus N^+(v))$. These are exactly the available return heads $R_v(\{i\})$. Define the arc budgets
$$
c_{vi}=w_v\,\frac{w_i}{d_v}\,m_{vi},\qquad
C_i=\sum_{v\to i}c_{vi},\qquad Q_{vi}=c_{vi}/C_i
$$
with zero entries off the arcs. Assume the positive-budget arcs are strongly connected. This holds on the strongly connected supports with no outgoing-neighborhood domination.

**Tail budget.** At the released-head stage that removes $i$ from the successors of $v$, the minimizing set $K$ contains $i$. Its union of return heads has mass at least $m_{vi}$. The stage amount is $w(S)w(R_v(K))/w(K)\ge m_{vi}$ because $K\subseteq S$. Consequently $\sum_i c_{vi}\le w_vP_v$. Vertices can receive and forward transfers using these preassigned budgets.

Here is an explicit candidate that uses only return prices and inverses on proper subsets. For each $i$ take
$$
T_i=\max\!\left(0,\max_{i\in S\subsetneq V}
  \big[-(I-Q_{SS})^{-1}b_S\big]_i\right),\qquad
\tau(v,i)=Q_{vi}T_i. \tag{12}
$$
The matrix $Q$ is column stochastic and irreducible. Each proper principal inverse exists and is nonnegative, as the reversed chain can escape from the subset. Feasibility requires $T_i\le C_i$ and $b+T-QT\ge0$. Both conditions can be tested on (12) without assuming a sign for $\sum b_i$.

When $\sum b_i\ge0$, (12) gives the least nonnegative requests with $b+T-QT\ge0$. To see existence, take a positive stationary vector $\pi$ of $Q$ with sum one, solve $(I-Q)y=(\sum b_i)\pi-b$, and add a multiple of $\pi$ to make $y\ge0$. Monotone iteration of $T\mapsto(QT-b)_+$ from zero stays below $y$ and converges to the least feasible vector. Every feasible vector dominates each principal expression in (12). The least vector has a zero coordinate: otherwise equality holds everywhere, $\sum b_i=0$, and a small positive multiple of $\pi$ can be subtracted. On its positive coordinates the principal system is an equality. This proves the formula. The finite algorithm starts with negative-balance vertices and adds a vertex whenever its request becomes positive after solving the current principal system. A block extension with nonnegative inverse can only increase existing requests.

The donor-only obstruction is exact. On the ten-vertex masks above, let $s$ be the unique root above one of $8s^4-31s^3+13s^2-11s+9=0$. It lies in $(3.496,3.497)$. Group vertices as $\{0\},\{1\},\{2,4,6,7\},\{3,5,8,9\}$, with respective normalized atom weights $u,v,x,y$. In these groups the successor counts are $(0,1,0,0),(0,0,4,0),(0,0,1,2),(1,0,1,1)$. With $D=8s^4+s^2-2s-1$ the four weight numerators are
$$
((s-1)(3s^2+2s+1),\ 8s^3-3s^2+2s-1,\ (s-1)(2s^2+1),\ 3s^3+s-1).
$$
The reverse price is $(v,u,y,x)$ on the same groups. Vertex 0 needs $u(v-4x)$. Vertex 1 cannot reach 0 in two steps. Each $x$ vertex has $P\le w(Z)=u+x+y<x+2y=d_x$. At a $y$ pivot the two child sources of weights $x,y$ share return heads of total $x+y$, and the remaining source of weight $u$ reaches the disjoint head of weight $v$. Thus $P_y=\max(u+x+y,v)=v$. Even spending all four $y$ surpluses on 0 leaves
$$
u(v-4x)-4y(v-u-x-y)
=\frac{15s^5-23s^4-18s^3-10s^2-5s+5}{D^2}>0 .
$$
The numerator has positive coefficients after translation by three. This yields an exact unpaid amount of approximately $0.00242893$ even allowing donors up to two forward steps. Formula (12) pays this graph with the stated arc budgets.

Across the original three seeded corpora the following are counts of violations. The first column counts normalized crossings with positive prices in both directions. The coefficient-three filter only reproduces the original graph samples. Every price used below was recomputed at its own crossing.

| Seed | Crossings | $s=3$ | $L<E$ | All high pivots deficient | Donors up to two steps | Donors split by $m_{vi}$ among deficient successors | Budgets violated by (12) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 79467 | 199 | 86 | 0 | 0 | 0 | 1 | 0 |
| 95529 | 349 | 97 | 0 | 0 | 0 | 12 | 0 |
| 16721 | 391 | 113 | 0 | 0 | 2 | 11 | 0 |

The two donor failures are relabellings of the displayed graph. The 939 sampled crossings comprise 296 at three and 643 above three. The numerical tolerance is $2\cdot10^{-8}$, with integerization at scale $10^{12}$ for the stage ratios. At a hypothetical crossing below three, the exact identity is $\sum b_i=(s-3)E-\sum_i w_i(w(Z_i)-P_i)<0$. Thus a proof of nonnegative balances for (12) there must derive the global sign from the proper-child hypotheses. The empirical budget check alone cannot provide it.

Run the normalized transfer checker for the symbolic ten-vertex obstruction. The corpus arguments are the three seed and attempt counts at the end of this file.

## The terminal component of a deficient cut

Fix $K\subseteq X$, a terminal strongly connected component $C$ of $D[K]$, and $U=N^+(K)\setminus K$. Set
$$
\beta=t-s w(U)=w_i+s\bigl(w(K)+w(D)-w(R_i(K))\bigr),\qquad
m_x=w(U\setminus N^+(x)).
$$
A vertex $x\in C$ has every successor in $C\cup U$. Its equalizer equation therefore gives
$$
w_x+s\,w(N^+(x)\cap C)=\beta+s m_x. \tag{5}
$$
For a singleton terminal component this gives $w_x=\beta+s m_x$. In particular a first-stage rate below one with a sink in $K$ gives an arc to a strictly heavier successor. Weighted deficits can occur even at these singleton cuts.

**Cyclic reserve at the critical coefficient.** Suppose $2<s<3$, $|C|>1$, and $a$ is a coefficient-three certificate on $C$. Set $\varepsilon=2(3-s)/9$. Every $x\in C$ has an outgoing arc in $C$, so the head constraint at its successor gives $a_x\le1/3$. At every head,
$$
a_x+s(A_C^\top a)_x\le s/3+(1-s/3)a_x\le1-\varepsilon.
$$
Average (5) with $a$ and price these head constraints by $w|_C$. This proves
$$
\beta+s\sum_{x\in C}a_xm_x\le(1-\varepsilon)w(C). \tag{6}
$$
Even a missed head seen only from outside the support of $a$ yields a credit. Choose $y$ maximizing $m_x$ and set $\theta=\varepsilon/[2(s-1+\varepsilon)]$. The law $(1-\theta)a+\theta e_y$ has every load at coefficient $s$ at most $1-\varepsilon/2$, since the point mass has maximum load $s$. Hence
$$
\beta+s\bigl[(1-\theta)\sum_xa_xm_x+\theta m_y\bigr]
+\tfrac12\varepsilon w(C)\ \le\ w(C). \tag{7}
$$
Both the exterior and internal credits in (7) are strictly positive on a prime maximal support. To see the exterior claim, the following observation works at every $q\ge2$. If all members of a set $C$ have identical outgoing neighbors outside $C$ in a maximal $q$-free graph, then $C$ is a module. For an outside $z$ reached from $C$, every member points to $z$. For $z$ unreached, suppose $z\to c'$ and $z$ is nonadjacent to $c\in C$. Maximality supplies a path $c\leadsto z$ of length at most $q-1$. At its first exit from $C$, replace its initial segment by the single arc from $c'$ to that same outside vertex. Following the suffix and $z\to c'$ produces a forbidden closed walk. This proves the observation. A proper nontrivial $C$ in a prime graph consequently has an outside head reached by some members and missed by others. For a terminal component that head belongs to $U$, giving $m_y>0$ at positive prices.

At a deficient first stage $\beta>w_i$. Equations (5)–(7) put strictly more mass than $w_i$ in **each** terminal component. This can be summed over the distinct terminal components of one $K$. Components reached from different pivots may overlap. Counting such a component in full for each pivot would overspend it.

## A cyclic cut sufficient for full CH(3)

[Both sides of the nonneighbors](CyclicPivots.md) gives the joint reverse-block completion, a common-target cut and the prime one-pivot obstruction to omitting the $A,Z,Z$ triangle constraint.

There is a way to isolate the cyclic case directly for the literal, unweighted statement. Take an order-minimal counterexample and trim to $r$ arcs out of each vertex. Choose a pivot $i$ of indegree $e_i\ge r$, which exists by averaging. If $e_i\ge2r$ then counting $\{i\},X,N^-(i)$ already gives $n\ge3r+1$. Otherwise the following is a sufficient remaining lemma: **at some such pivot**, every nonempty $K\subseteq X$ whose terminal components all have size greater than one satisfies
$$
r\,|R_i(K)|\ \ge\ (2r-e_i)|K|. \tag{8}
$$
Every other $K$ has a sink $x$. Its $r$ successors belong to $(X\setminus(K\cup D))\cup R_i(K)$, which gives $|R_i(K)|\ge|K|+|D|$. This pays (8) for every cut containing a sink, even if other parts of the cut have cycles. If (8) holds on the remaining cuts, it gives a Hall routing at common rate $(2r-e_i)/r$. Taking $K=X$ gives $|R_i(X)|\ge2r-e_i$. Since no arc goes from $X$ to $N^-(i)$, counting $\{i\},X,N^-(i),R_i(X)$ gives $n\ge3r+1$.

There is a further restriction on any violating $K$ at such a pivot. Put $h=|K|+|D|-|R_i(K)|$. It is positive. For every terminal component $C$, each $x\in C$ has **exactly** $h+|U\setminus N^+(x)|$ successors in $C$, by $r$-out-regularity. Minimality of the literal counterexample yields
$$
|C|\ge 1+3\left(h+\min_{x\in C}|U\setminus N^+(x)|\right). \tag{9}
$$
This use of minimality only invokes unweighted CH on the smaller graph $C$. The real-price reserve (6) uses the different, proper-child certificate hypothesis of the weighted critical reduction.

In the weighted version one pivot with $P_i+e_i\ge2d_i$ suffices at a normalized crossing, since $P_i+e_i\le W-w_i-d_i=(s-1)d_i$. Using only the first-stage bound (3), such a pivot existed even among the heaviest vertices of $\{i:e_i\ge d_i\}$ in all 1,176 coefficient-three and all 1,132 coefficient-$5/2$ replays. These data include prices with $W>t$.

## A single budget for all parents of a shared child

Suppose every $i\in B$ points to every $x\in C$, where both sets are nonempty. Then $N^-[B]\cap N^+[C]=\varnothing$. A common vertex would give a loop, a digon, or a triangle. In particular this disjointness holds when several pivots have the same terminal child, and for any nonempty intersection of their children.

**Shared-parent inequality.** Assume $1<s\le3$, write $\delta_i=e_i-d_i$, and suppose the proper reverse children admit coefficient-three certificates. Define
$$
J_C=sW-t-s\,w(N^+[C])
    =sW-2t-(s-1)w(C)-g_t(C).
$$
Using only the forward equalizer $w$, one has
$$
s\sum_{i\in B} w_i\delta_i+
\frac{s-1}{2}\left[w(B)^2+\sum_{i\in B}w_i^2\right]
+s\sum_{j=1}^{|B|}w_{i_j}\,w\!\left(V\setminus(N^-[B_j]\cup N^+[C])\right)
+\sum_{j=1}^{|B|} w_{i_j}\gamma_j
\le J_C w(B). \tag{10}
$$
Here $i_1,\ldots,i_{|B|}$ are in decreasing order of $\delta$, $B_j$ is the first $j$ vertices, and the nonnegative $\gamma_j$ is specified below. In particular every prefix of high-indegree parents satisfies $(s-1)w(B_j)+s\delta_{i_j}\le J_C$. At a normalized critical price, $sW-2t=(s-2)W$; each unit of forward child slack $g_t(C)$ reduces the shared budget by one.

**Proof.** Choose any reverse child law $b$ on $B_j$. Its local loads at $s$ are at most one. Each exterior predecessor receives at most $s$ in total. Pricing those heads by the same $w$ shows
$$
\gamma_j=w(B_j)+s\,w(N^-(B_j)\setminus B_j)
  -\sum_{i\in B_j} b_i(w_i+s e_i)\ \ge0.
$$
Since $w_i+s e_i=t+s\delta_i$, disjointness gives the exact identity
$$
J_C=(s-1)w(B_j)+s\sum_{i\in B_j}b_i\delta_i+\gamma_j
   +s\,w\!\left(V\setminus(N^-[B_j]\cup N^+[C])\right).
$$
Use $\sum b_i\delta_i\ge\delta_{i_j}$, multiply by $w_{i_j}$ and sum over $j$. The equality $2\sum_j w_{i_j}w(B_j)=w(B)^2+\sum_i w_i^2$ gives (10). This also works at larger cutoffs if reverse children pay at that cutoff and the support remains triangle-free.

In the **literal out-regular reduction** there is an integer form requiring only unweighted CH on smaller graphs. Put $h_C=r-|N^+(C)\setminus C|$. A proper reverse child on $B$ has a vertex with internal indegree at most $\lfloor(|B|-1)/3\rfloor$ by minimality. Thus $|N^-[B]|\ge |B|+\min_{i\in B}e_i-\lfloor(|B|-1)/3\rfloor$. The disjoint region $N^+[C]$ has exactly $|C|+r-h_C$ vertices. On a counterexample $n\le3r$ this forces
$$
\min_{i\in B}(e_i-r)+|B|-\left\lfloor\frac{|B|-1}{3}\right\rfloor
+|C|-h_C\le r. \tag{11}
$$
For example, a child with $|N^+[C]|\ge2r-1$ can have at most one parent of indegree at least $r$. If $C$ is terminal in a violating $K$, then $h_C\ge h>0$ from (9), because every member of $C$ has its exterior successors in $U$. In particular, if every vertex of this $C$ has one internal successor, each has exactly $r-1$ exterior successors, while their union has size $r-h_C\le r-1$. They all have the same exterior successors. Thus a bare directed cycle of any length can only play this role through a set with identical outgoing neighborhoods outside itself. The module observation excludes such a terminal cycle when the out-regular parent is also maximal and prime.

The replay checks the prefix identity on the full common-parent sets of 239 first-stage cyclic components across the coefficient-three graphs, including 45 with several common parents. At $s=5/2$ the counts were 208 and 34. Components are counted once per labelled graph. Equations (10) and (11) control a common child once for the whole family of its parents. What remains in (8) is to combine the charges for **different** cyclic terminal components with partial overlaps, or prove that some high-indegree pivot already pays all its cyclic cuts.

## Overlapping balanced marks

Integrate (1) at the outgoing and incoming positive level sets of an endpoint-balanced mark. In the notation of [the overlap inequality](DiagonalCuts.md), keeping the actual endpoint maxima, all missed-successor credits and $w(K)-v_3$ gives at $s=3$
$$
3\left[\sum_{(u,h)}p_uw_h\max(F_{uh},G_{uh})+R-2E_{pw}\right]
-3\sum_{\text{two orientations}}\sum_i \rho_i\int\sum_{h\in U}u_h(a_K)\,d\ell .
$$
Here $\rho$ is the outer price for that orientation. This follows by integrating (2) for the marked source subsets, or directly by substituting (1) into the two forward/backward cut identities. Constant marks fail this internal-only bound on respectively 18, 71 and 77 paired graphs. On the ordered nine the exact value is $-4458012$. Retaining the largest missed head at each level gives $5048316$ there and pays all 939 sampled constant marks.

For nonconstant tests the checker moves the arc mass alternately up and down each fundamental cycle of the bipartite tail/head incidence graph until one arc is emptied, trying both directions. This preserves both marginals exactly. The stronger internal-only bound still failed on 53 of 1492, 394 of 2238, and 365 of 2470 such probes. Keeping one missed head per level paid all 6200 probes. General balanced marks form a continuum; these finite tests establish neither a universal one-head bound nor the constant-mark inequality on a hypothetical critical support.

Run `python checkpoints/direct_capstone/check_child_slack.py` for the exact witnesses. For the original full replay add `--attempts 7000 --marks --discharge`. The two additional runs use `--attempts 13500 --seed 95529` and `--attempts 17000 --seed 16721`. Use `--coefficient 5/2` to recompute forward prices below three, or `--cutoff 4 --attempts 7000` to check the four-cutoff tail chords.
