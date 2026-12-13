# An explicit degree bound from the two directions of a nonedge

**Theorem.** Every nonempty finite digraph without a directed closed
walk of length one, two or three has
$$
             \delta^+\le 0.34270185\,(n-1).
$$
For arbitrary nonnegative vertex weights $w$, some vertex $i$ has
$w(O_i)\le 0.34270185\,(w(V)-w_i)$. Here $O_i$ denotes the set of
successors of $i$. There is no indegree assumption.

For a loopless digraph with $n,r>0$ and minimum outdegree at least $r$,
`literal_CH3_of_duplex` proves the cycle bound $\lceil n/r\rceil$ when
$34270185(n-1)<100000000r$. The interval from $1/3$ up to the new
coefficient remains open.

[DuplexDegree](DirectCH/DuplexDegree.lean) proves the rational coefficient
and checks that its distance below the [cubic root](PathCubic.md) exceeds
$4/10^8$. The previous [strict improvement](CubicSeparation.md) used an
iteration through 100001 levels. Here the contradiction comes from
opposite bounds on the mass of a single set of selected arcs.

## The product inequality

Write $A$ for the arcs and $E$ for the **ordered** distinct nonadjacent
pairs. Write $m(F)=\sum_{ij\in F}w_iw_j$ and $Z_i$ for the nonneighbors
of $i$, excluding $i$ itself. Work with positive weights.

Use the [coverage prices](DirectCH/SquareRate.lean) $h_{ij}$ at the
outgoing row $i$, charging for targets
$B_i(S)=O(S)\cap Z_i$ from $S\subseteq O_i$. On the reverse graph use
$g_{ji}$ at the incoming row $j$ for $i\to j$. Thus
$$
 \sum_{j\in S}w_j h_{ij}\le w(B_i(S)),\qquad
 \sum_{i\to j}w_i g_{ji}\le w(Z_j)
 \quad\text{(the second sum fixes }j\text{)}.
$$
[CrossSuffix](DirectCH/CrossSuffix.lean) gives equality in the first
inequality on every strict sublevel set of $h_{ij}$. For a square
$i\to j\to k\to l\to i$,
[SquarePrice](DirectCH/SquarePrice.lean) gives $h_{kl}g_{ji}\ge1$.

Suppose $h_{ij}\ge t>0$ on all arcs. For every ordered nonedge set
$$
 p_{ik}=\max_{i\to j\to k}\frac1{h_{ij}},\qquad q_{ik}=1-tp_{ik},
$$
with the empty maximum zero. Then
$$
 \boxed{\quad
  2t\,m(A)+\sum_{ik\in E}w_iw_k q_{ik}q_{ki}
       \le(1+t^2)m(E).\quad}                                      \tag{1}
$$
In particular all the products on the left are nonnegative, even
without completing the graph.

Here is the transfer proving (1). Fix $i$. For every path $i\to j\to k$
with $k\in Z_i$, the opposite-arc estimate gives $g_{ji}\ge p_{ki}$.
Consequently
$$
 \frac{(2-tg_{ji})_+}{h_{ij}}\le p_{ik}(2-tp_{ki}).
$$
At every positive threshold the source superlevel set has all its
targets in the target superlevel set. Apply the first coverage inequality
there and sum over levels. This is
[DuplexTransfer](DirectCH/DuplexTransfer.lean) and
[DuplexPath](DirectCH/DuplexPath.lean). It gives
$$
 2 w(O_i)-t\sum_{j\in O_i} w_jg_{ji}
 \le\sum_{k\in Z_i}w_k p_{ik}(2-tp_{ki}).
$$
Multiply by $w_i$, sum over $i$, and apply the incoming budget.
Expanding the product and swapping the ordered pairs gives (1) in
[DuplexProduct](DirectCH/DuplexProduct.lean).

## More than 0.232 of the ordered pairs must be selected

Normalize $w(V)=1$ and assume all outgoing weights equal
$d\ge 0.34270185$. Put
$$
 \beta=0.342702,\qquad t=1-\beta,\qquad u=t+0.004 .
$$
The cubic bound gives $d\le\beta$. For any nonempty $S\subseteq O_i$,
some $j\in S$ has at most $\beta w(S)$ outgoing mass in $S$. All its
other exits lie in $(O_i\setminus S)\cup B_i(S)$ by three-freeness.
Thus $w(B_i(S))\ge t w(S)$, which gives $h_{ij}\ge t$ by the defining
witness of each price.

Select $T_i=\{j\in O_i:h_{ij}<u\}$. Put $s_i=w(T_i)$ and
$L=\sum_i w_i s_i$. Then $w(B_i(T_i))\le u s_i$. Outside this target
set $q_{ik}\ge1-t/u\ge0.006$. The pairs missed in **both** orders
have mass at least $m(E)-2uL$. Hence
$$
 0.006^2(m(E)-2uL)+2td\le(1+t^2)m(E).
$$
Using $m(E)=1-2d-\sum_iw_i^2\le1-2d$ gives $L>0.232$.
[DuplexCut](DirectCH/DuplexCut.lean) and
[DuplexSupply](DirectCH/DuplexSupply.lean) use exact rationals.

## At most 0.232 can be selected

Fix $i$, write $S=T_i$, $s=s_i$, and put
$C=(O_i\setminus S)\cup B_i(S)$. Each $j\in S$ has all its exits
in $S\cup C$. Write $D_j=w(O_j\cap S)$. Then
$$
 D_j\ge (1-u)s+w(C\setminus O_j).
$$
The [local surplus inequality](DirectCH/AdaptiveLocal.lean) inside
$S$ bounds $\sum_{j\in S}w_j(D_j-(1-u)s)$ by
$(1+1/(t(1+t)))\cdot0.004s^2\le0.008s^2$. Thus
[DuplexInterior](DirectCH/DuplexInterior.lean) gives
$$
 \sum_{j\in S}w_j D_j\le0.347s^2,\qquad
 \sum_{k\in C}w_k\,w(S\setminus I_k)\le0.008s^2 ,
$$
where $I_k$ is the set of parents of $k$.

Suppose $s\ge0.016$. The vertices $k\in C$ missing more than $s/3$
of their parents in $S$ have total mass at most $0.024s$.
All remaining $k\in C$ have **no exit to** $S$. Indeed, an exit
$k\to l\in S$ would force $k$ to miss as parents the entire set
$O_l\cap S$, of mass at least $(1-u)s>s/3$.

For $j\in S$, let $B$ be the part of $T_j$ in this latter set of
vertices with no exit to $S$. If $B$ is nonempty, its closed outgoing
neighborhood weighs at least $d+t w(B)$ by the cubic bound inside $B$.
It lies in $O_j\cup B_j(T_j)$ and misses $O_j\cap S$. This gives
$$
 D_j\le t(s_j-w(B))+0.004s_j,\qquad s_j-w(B)\le D_j+0.024s .
$$
Together with $D_j\ge(1-u)s$, $s_j\le\beta$ and $s\ge0.016$
these are inconsistent. Hence $B$ is empty, and
[DuplexBoundary](DirectCH/DuplexBoundary.lean) gives
$s_j\le D_j+0.024s$ for every $j\in S$.

Summing over $j$ and using $s\le d$ now gives
$$
 \sum_{j\in S} w_j(d-s_j)
 \ge ds-0.371s^2\ge0.225(s-0.016).
$$
The final bound by $0.225(s-0.016)$ holds also for smaller $s$,
since then the left side is nonnegative. Average over $i$.
Each $j$ can only be selected by its parents. Applied to the entire
outgoing row, the expansion estimate gives
$w(Z_j)\ge td$, hence $w(I_j)\le1-(1+t)d\le0.433$. Consequently
$$
        0.225(L-0.016)\le0.433(d-L).
$$
Since $d\le0.342702$, this implies $L\le0.232$, the contradiction
in [DuplexCollision](DirectCH/DuplexCollision.lean).

## Passing to the literal bound

Trim to constant outdegree and take uniform weights to get the
coefficient for the full order. The [lexicographic product
argument](DirectCH/CubicDegree.lean) replaces the order by the order
minus one. The same [weighted lift](DirectCH/CubicWeighted.lean)
as for the strict cubic improvement gives arbitrary nonnegative weights.
All the decimal constants here are exact.
