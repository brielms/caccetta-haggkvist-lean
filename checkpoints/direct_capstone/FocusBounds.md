# Arc prices and expansion at cutoff three

**Theorem.** Let $D$ have no directed closed walk of lengths one,
two or three. Assume minimum outdegree at least $r>0$ and $n\le3r$.
For any disjoint sets $A,B$ with $|A|\ge r$ and **no** arcs from
$A$ to $B$,
$$
                  1267r+400|B| < 600n.                       \tag{1}
$$
See [rectangle](DirectCH/FocusLiteral.lean). Thus every $r$-set $S$
has more than $(867r-200n)/400$ external successors. At $n=3r$
this is strictly more than $0.6675r$.

In particular, $A=O_i$ and $B=I_i\cup\{i\}$ qualify by the exclusions
of digons and triangles. The contrapositive for a loopless graph is
`literal_CH3_of_one_indegree`. At minimum outdegree $r>0$ and
$0<n\le3r$, **one** indegree $h$ with $400(h+1)+1267r\ge600n$
forces a directed cycle of length at most $\lceil n/r\rceil$.
The theorem `literal_CH3_of_missed_rectangle` uses the general
pair of sets. Neither requires constant outdegree.

For example at $n=3000,r=1000$, a vertex of indegree at least 1332
suffices. So does a set of 1000 vertices with at most 667 external
successors. These tests apply at the exact order $3r$ but do not
exhaust it. **Full CH(3) remains open.**

## Separate demands on individual arcs

Let $E$ be the ordered nonedges between distinct vertices. Given
a nonnegative weighting $w$, put $m_w(E)=\sum_{(i,k)\in E} w_iw_k$.
For $U\subseteq O_i$, let $B_i(U)$ be the union of the successors of
$U$ restricted to the nonneighbors $Z_i$ of $i$.

Choose nonnegative arc demands $a_{ij}$ and nonnegative diagonal
prices $p_{jl}$ satisfying two conditions.

* For every $i$ and $U\subseteq O_i$,
  $\sum_{j\in U} a_{ij}\le w(B_i(U))+b_i$.
* For every square $i\to j\to k\to l\to i$, $a_{ij}\le p_{jl}$.

[ArcLayer.bound](DirectCH/ArcLayers.lean) proves
$$
 2\sum_{i\to j}w_i a_{ij}\le
 m_w(E)+\sum_{(j,l)\in E}p_{jl}p_{lj}+2\sum_i w_i b_i.         \tag{2}
$$
The second condition only charges actual opposite corners.

[PriceSlices](DirectCH/PriceSlices.lean) takes all finitely many
prices, including the vertex weights. At each vertex put a copy
at each price level with mass the increment from the preceding
level, starting at zero. The copies up to any given price have
exactly that mass. For $i\to j$ use all root pairs up to weights
$w_i,a_{ij}$. Allow the original transitions between all copies.
The two diagonal masks for a square have masses $w_kw_i$ and
$p_{jl}p_{lj}$ over their respective ordered pairs.
An arbitrary subset of copies in the row projects to a set $U$
and has mass at most $\sum_{j\in U}a_{ij}$. It sees all the
endpoint copies up to $w_k$ at every $k\in B_i(U)$. This proves
the row hypothesis of [weighted pruning](DirectCH/PathWeighted.lean).
Summing that inequality gives (2) with real weights.

## Normalization and an exterior set

We may trim to $r$ outgoing arcs per vertex and restrict $A$ to any
$r$-subset $S$. The property of missing $B$ is preserved. Give each
vertex mass $1/r$, so all outgoing masses are one and $w(S)=1$.
The argument works more generally for arbitrary positive weights
with these two properties. Write $W=\sum_i w_i\le3$,
$\beta=0.342702$, $t=1-\beta$, $v=3-W$, and put
$$
 f=133/400-v/2,\qquad \eta=1.92(\beta-f).
$$
By the cubic bound $W\ge1/\beta$, hence $0\le v\le0.083$.

Let $C$ be any set disjoint from $S$ containing all external
successors of $S$. We show $w(C)>1-f$. Taking
$C=V\setminus(S\cup B)$ and clearing denominators proves (1).

Suppose instead that $w(C)\le1-f$. Every $j\in S$ has
$D_j=w(O_j\cap S)\ge f+w(C\setminus O_j)$.
The cubic inside $S$ also gives $w(C)\ge t$.
Write $m_k=w(S\setminus I_k)$. Double counting and
[the local surplus inequality](DirectCH/AdaptiveLocal.lean) give
$$
  \sum_{k\in C}w_km_k\le\sum_{j\in S}w_j(D_j-f)\le\eta.
$$
Take $G=\{k\in C:m_k\le f\}$ and write $x=w(C\setminus G)$,
$g=w(G)$. No $k\in G$ points to $j\in S$, as it would miss
$j$ and all of $O_j\cap S$ as parents, costing more than $f$.
In particular
$$
          g\ge t-x,\qquad \sum_{k\in G}w_km_k\le\eta-fx.       \tag{3}
$$

## Concentrating a price increase on one vertex

Put $\theta=f-tx$. The estimates below give $\theta>0$ and $g>0$.
For each $k\in G$ use (2) separately with no allowances and
$$
 a_{ij}=t w_j+\theta [i\in S,\ j=k],\qquad
 p_{jl}=t w_j+\theta [j=k,\ l\notin G].
$$
A square using the increase must have $l\notin G$ since $l$ points
to a member of $S$. The two factors on a diagonal cannot both use
the increase, so no quadratic term in $\theta$ occurs.

[FocusCuts](DirectCH/FocusCuts.lean) proves feasibility. At any
row $i$, the cubic gives $t w(U)\le w(B_i(U))$ for all $U\subseteq O_i$.
When $i\in S$ and $k\in U$, put $X=U\cap S$, $Y=U\cap G$. The
closed outgoing neighborhood of $X$ inside $S$ has mass at least
$f+t w(X)$ if $X$ is nonempty, using the internal floor and the
cubic on $X$. It lies in $(O_i\cup B_i(U))\cap S$. That region
already has mass at least $f$ when $X$ is empty. Similarly $Y$
is nonempty and its closed outgoing neighborhood has mass at least
$1+t w(Y)$, all outside $S$. Adding the two disjoint estimates and
subtracting $w(O_i)=1$ gives
$$
 w(B_i(U))\ge f+t(w(X)+w(Y))\ge t w(U)+\theta,
$$
since $U\setminus(X\cup Y)\subseteq C\setminus G$.

Let $\Delta(W)=(1+t^2)(W^2-2W)-2tW$.
[FocusPressure](DirectCH/FocusPressure.lean) expands (2), obtaining
$$
 2\theta\big(w(S\cap I_k)-t w(Z_k\setminus G)\big)\le\Delta(W).
$$
The sets $G$, $S\cap I_k$, $O_k\setminus G$, $Z_k\setminus G$
are disjoint. With $a=\beta+tv$ this yields
$$
 2\theta\big(a+tg-(1+t)m_k-t w(O_k\cap G)\big)\le\Delta(W).
$$

## Averaging and closing the inequality

By the [degree tail theorem](DegreeTail.md) with $\alpha=13/25$,
choose masses $0\le z_k\le w_k$ on $G$ of total mass $\alpha g$
with $\sum z_k w(O_k\cap G)\le\alpha\beta g^2$.
[FocusTail](DirectCH/FocusTail.lean) sums the last inequality
against $z$ and bounds the missed mass using (3). Hence
$$
 H(v,x,g)=2(f-tx)\left[(a+t^2g)g-\frac{1+t}{\alpha}(\eta-fx)\right]
                  -\Delta(3-v)g\le0.                          \tag{4}
$$

[FocusScalar](DirectCH/FocusScalar.lean) proves the opposite sign.
Put $L=0.059+3.5v$. We have $0\le x\le\eta/f\le L<t$ and $f-tL>0$.
The quadratic in $g$ is nondecreasing for $g\ge t-x$.
Write $H(v,x,t-x)=p_0+p_1x+p_2x^2-2t^3x^3$. On $0\le v\le0.083$,
the three polynomials $p_0$, $p_0+Lp_1$, $p_2-2t^3L$ are positive.
The linear and higher parts therefore give $H(v,x,t-x)>0$.
Lean checks the signs using products of $v$ and $0.083-v$.
[FocusBounds](DirectCH/FocusBounds.lean) combines this with (4).

[check_focus_bounds.py](check_focus_bounds.py) checks the constants
independently using exact rational Bernstein coefficients on Colab.
