# Two equalizers at a square diagonal

Let $D$ be a maximal $q$-free support at the first critical coefficient of an order-minimal counterexample. Use the positive probability laws from [the pivot theorem](PivotRouting.md) with $w+sAw=p+sA^\top p=\mathbf1$. Write
$$
\mu_{ij}=p_iw_j\quad(i\to j),\qquad E=p^\top Aw,\qquad R=p^\top A^\top w.
$$
At three, an arc may use either diagonal of any square containing it. In the ordered version the two choices along $y\to i\to j\to h$ are $(i,h)$ and $(y,j)$ when the endpoints are nonadjacent. At general $q$, allow any chord incident to either endpoint of the arc on a directed $(q+1)$-cycle containing it. Such a cycle is induced, since either orientation of a chord would create a cycle of length at most $q$.

## A capacity bound independent of the reverse-mass inequality

**Theorem.** Give each unordered nonedge $\{u,h\}$ capacity $p_up_h+w_uw_h$. Let $\Delta$ be the minimum unmet demand when arc $i\to j$ requests $(q-2)p_iw_j$. If
$$
\Delta\ \le\ \frac{s-2}{2s}\,\|p-w\|_2^2 ,
\tag{1}
$$
then $s\ge q$. The statement works with any specified eligibility relation between arcs and nonedges.

**Proof.** Put $E_{vv}=v^\top Av$. The critical equations give $sE=1-p^\top w$, $sE_{ww}=1-\|w\|^2$ and $sE_{pp}=1-\|p\|^2$. For each $v=p,w$, summing over unordered nonedges gives $2\sum v_uv_h=(s-2)E_{vv}$. Thus the total new capacity is exactly
$$
C=(s-2)\left(E-\frac{\|p-w\|^2}{2s}\right).
$$
Subtract $C$ from the total demand $(q-2)E$. The result is $(q-s)E+(s-2)\|p-w\|^2/(2s)$, a lower bound on unmet demand. Since $E>0$, (1) gives the conclusion.

For the ordered capacities $p_uw_h$ the total is instead $(s-2)E-(R-E)$. Consequently $\Delta_{\rm ord}\le R-E$ also suffices. In particular, individual ordered Hall cuts can fail without losing the implication. The sign itself has the exact expression $s(R-E)=-(p-w)^\top(I+sA)(p-w)$, obtained by expanding and using both equalizers.

## A deficient ordered cut with spare total capacity

At coefficient three the maximal prime graph with zero-based outgoing row masks
$(14,132,24,48,96,322,387,268,5)$ has integer equalizers
$$
w=(631,625,2182,4,2290,730,1528,631,625),\qquad
p=(625,631,1528,730,2290,4,2182,625,631).
$$
Both sum to $9246$ and both flat prices are $9064$. Below, masses use these integer numerators. The ordered capacities total $24\,261\,800$ against demand $23\,436\,704$. Remove the five arcs $(0,3),(3,5),(5,1),(5,8),(7,3)$. Their total demand is $542\,900$. The remaining eighteen arcs miss exactly $(0,5),(7,5),(3,1),(3,8)$, each of capacity $456\,250$. The remaining closed cut therefore has surplus
$$
825\,096+542\,900-4(456\,250)=-457\,004 .
$$
It minimizes surplus. Every vertex is both an active tail and an active head. All four opposite orientations are available. Sharing the two orientations of each diagonal gives minimum **nonempty** surplus $796\,250$ with the original directed demands. The capacity in (1) gives $796\,322$. The original ordered deficit is already below $R-E=857\,676$. These comparisons at coefficient three test the mechanisms. The normalized interior crossing on this graph is at $s\simeq3.0718250753$.

It matters which products one shares. On the seven-vertex graph $(18,4,88,17,32,66,9)$ the symmetric arc supply $p_iw_j+w_ip_j$ exceeds even the total unordered capacity $2\sum_{\{u,h\}}(p_uw_h+p_hw_u)$ by $1965$. A second nine-vertex graph, $(258,100,112,385,33,72,136,273,6)$, distinguishes the two individually successful capacities. Its equalizers sum to $735$. Taking the **smaller at each diagonal** of $p_up_h+w_uw_h$ and $p_uw_h+p_hw_u$ produces a six-arc cut short by $19\,170$, despite a global surplus of $4050$. The former capacity alone gives minimum nonempty surplus $10\,296$ and the latter gives $7902$.

## What a closed arc cut tells the proper children

Use ordered diagonal sets, or include both orientations of each unordered diagonal. Let $Z=\Gamma(L)$ and $B$ be the relation of marked arcs. Every directed two-step walk on which either step is marked has its endpoints in $A\cup Z$. In particular $BA\cup AB\subseteq A\cup Z$ in Boolean relation notation. Conversely all eligible diagonals of an arc satisfying the two endpoint inclusions lie in $Z$. A minimizing cut with positive arc masses contains every such arc, since adding one strictly reduces its surplus.

**Two-sided subset bound.** For any vertex set $S$, put $H=N^+(S)\cup Z^+(S)$ and $U=B^+(S)$. Then $N^+[U]\subseteq H$. With $U\ne\varnothing$ proper, the forward child bound gives
$$
s\,w(H)\ge1+(s-1)w(U).
$$
If $H\ne V$, applying the reverse child bound to $V\setminus H$ gives
$$
(s-1)p(H)\ge s\,p(U).
$$
Indeed $N^-[V\setminus H]$ is disjoint from $U$. The inequalities are strict when the respective child, $U$ or $V\setminus H$, has size at least two. Both estimates apply with $U$ enlarged to the set of all vertices whose closed out-neighborhood lies in $H$, whenever the indicated children are proper. This lets a cut use an arbitrary group of marked tails. The nine-vertex cut above explains why a proof that always takes *all* active tails can lose the proper-child hypothesis.

## Cut and kernel replays

The coefficient-three replay uses the same 7000 proposals and returns the same 228 labelled positive forward equalizers as the pivot checker. Exactly 199 also have a positive reverse equalizer. The other 29 have a negative entry in the reverse solution. Of the 199 paired laws, 86 have flat price equal to their total and 113 have smaller flat price. These are counts of labelled graphs.

| Coefficient-three test | Result |
| --- | ---: |
| $R-E$ on the 199 probability pairs | 86 zero, 113 positive |
| Ordered matching | 196 of 199 feasible |
| Original directed supply, sharing both ordered capacities | 199 of 199 feasible |
| Original directed supply, capacity $p_up_h+w_uw_h$ | 199 of 199 feasible |
| Symmetric arc supply and doubled mixed capacity | 106 of 199 feasible |
| Original $w_iw_j$ supply, $2w_uw_h$ capacity | 228 of 228 feasible |

We forced each arc into the cut in turn and took a minimum nonempty surplus, breaking ties by cardinality and arc order. For the ordinary matching, 86 minima are zero and use the entire arc family, and 142 are positive and proper. Among the 228 selected minima, 24 use an unordered diagonal reached only backwards and 100 contain a forward diagonal hit from both ends. For the ordered matching, 86 zero minima are directed Hamilton cycles inside tight circulants, 110 positive minima consist of one arc, and the three negative minima are relabellings of the cut above. On the ordinary seven-vertex example the two-arc minimum has surplus $8936$, active-tail square credit $2084$ and missed-successor credit $10200$ in pivot inequality (5). On the ordinary ordered-failure graph the minimum is a single arc with surplus $739\,304$, including $12\,224$ of backward-only capacity. On uniform $C_7(1,2)$ the full ordinary cut has seven doubly reached diagonals. The opposite corners are already among the seven paid diagonals.

For integer flat price $t$ and $W=\sum w_i$, the difference between head capacity and row supply in each prospective exact local kernel is
$$
s\,w(V\setminus N^+[u])-(s-1)(W-w_u)=W-t .
$$
Thus exact marginals only apply directly to the 86 normalized samples. For the other samples use upper bounds on the head margins, retaining stochastic rows. On the 86 normalized examples the half-forward, half-backward kernel LP reaches the ordered capacities on every graph (nonnegative supported kernels). With upper bounds it reaches them on 188 of 199 paired examples. Pooling diagonal orientations raises the half-split count to 193 of 199. Using the forward kernel alone for same-weight ordinary matching succeeds on 105 of 228.

We also located positive normalized crossings numerically from the pencil $sA-(J-I)$ and checked both null vectors and their residuals. The 199 paired examples give 86 crossings at three and 113 above three. The reverse difference was nonnegative on all 199, ordered matching succeeded on 196 and pooled matching on 199. No positive crossing was found on the other 29. At 98 of the 113 crossings above three the local kernel marginals themselves are infeasible. The critical-kernel theorem assumes proper children valid at a *larger* cutoff than $s$; that hypothesis is unavailable in these numerical controls above three.

## All cutoffs on the tight circulants

**Theorem.** On $C_{qr+1}(1,\ldots,r)$ with uniform weights, the endpoint-incident chord matching is exact for every $q\ge3$ and $r\ge1$.

**Proof.** Map copy $\ell=1,\ldots,q-2$ of arc $i\to i+k$ to the ordered chord $(i,i+k+\ell r)$ modulo $qr+1$. The offsets $k+\ell r$ cover $r+1,\ldots,(q-1)r$ exactly once per root. The cycle starting at $i$ with successive increments $k$, then $q-1$ increments $r$, then $r+1-k$, contains the arc and every assigned chord. The increments are positive and sum to $qr+1$, and the cycle is induced. Forgetting orientation uses each unordered nonedge twice, meeting its capacity.

In exact integer max-flow tests at $s=q$ the ordinary endpoint-incident matching succeeded on 121 of 121 positive forward equalizers at $q=4$ and 150 of 150 at $q=5$. The capacity $p_up_h+w_uw_h$ with directed $(q-2)p_iw_j$ demands also succeeded for every paired positive price, respectively 110 and 146 graphs. General feasibility of (1) on hypothetical critical supports with $2<s<q$ remains open.

Run `python checkpoints/direct_capstone/check_diagonal_cuts.py` for the encoded witnesses. Use `--replay 3 --cuts --kernels --critical` for the complete coefficient-three replay and `--replay 4` or `--replay 5` for the higher-cutoff experiments. Integer capacities and cuts are exact. Kernel and crossing searches use numerical LP and eigenvalue tolerances.
