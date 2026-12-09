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

## An ordered repair on two vertices

The total arc demand determines the cutoff. Its allocation among the arcs can change. If $b$ is the divergence of $\mu$ (outgoing minus incoming mass), then
$$
\sum_{i\to j}\mu_{ij}(\phi_i-\phi_j)=b^\top\phi .
$$
At a normalized crossing $b=(p-w)/s$. At an integer flat price $t$ with both laws on the same scale, $b=t(p-w)/s$. On the first nine-vertex example choose $\phi_5=109/125$, $\phi_6=121/125$ and zero elsewhere. Then $b^\top\phi=0$ since $726\cdot109=654\cdot121$. Replace each request by $\mu_{ij}(1-\phi_i+\phi_j)$. All requests are positive, the total is unchanged, and the original ordered capacities suffice. The exact minimum nonempty surplus becomes $415\,600/125$; at denominator $126$ in this same construction it drops below zero. In particular all 199 paired examples admit an ordered matching after a total-preserving vertex adjustment.

## A potential reduces the remaining Hall tests to marks with fixed endpoint marginals

The following result works for arbitrary arc-to-diagonal incidences. Let $c_d$ be their capacities, let $\mu>0$ have total $E$, and fix a demand factor $k$. For real functions $a_i,b_j$ on the tails and heads, set
$$
t_{ij}=a_i+b_j,\qquad \bar t=\sum_{i\to j}\mu_{ij}t_{ij}/E,\qquad
d_{ij}=\mu_{ij}(k-t_{ij}+\bar t).
$$

**Theorem.** There are $a,b$ for which the capacities route all positive requests $[d_{ij}]_+$ if and only if
$$
\sum_d c_d\max_{ij\sim d}z_{ij}\ \ge\ kE
\tag{2}
$$
for every nonnegative array of arc marks satisfying
$$
\sum_{j:i\to j}\mu_{ij}z_{ij}=\sum_{j:i\to j}\mu_{ij},\qquad
\sum_{i:i\to j}\mu_{ij}z_{ij}=\sum_{i:i\to j}\mu_{ij}.
\tag{3}
$$
The maximum at an unused diagonal is zero. If (2) fails, it fails for marks with at most $2n-1$ distinct positive levels.

**Proof.** The Hall constraints for signed $d$ are $\sum_{e\in L}d_e\le c(\Gamma L)$ for every family $L$. They also pay $[d]_+$, by applying the signed constraint to the positive members of each family. Eliminating the free potentials by finite-dimensional Farkas duality gives nonnegative multipliers $\lambda_L$. If they witness failure, normalize $\sum_L\lambda_L\mu(L)=E$, and put $z_e=\sum_{L\ni e}\lambda_L$. Cancellation of each free tail and head variable says exactly (3). At each diagonal, $\max_{e\sim d}z_e\le\sum_{L:d\in\Gamma L}\lambda_L$, so the witness violates (2). Conversely, expand $z$ into its nested positive level sets. Integrating their Hall constraints gives (2), since (3) cancels both potentials and the common mean. For the level bound, fix that chain and choose its nonnegative coefficients to minimize the left side subject to (3). Both sides are linear on this chain. An optimal basic solution uses at most the rank of the tail and head marginal equations, which is at most $2n-1$.

For ordered capacities take $k=q-2-(R-E)/E$. For the capacity $p_up_h+w_uw_h$ take $k=q-2-(s-2)\|p-w\|^2/(2sE)$. In either case $kE-\sum c_d=(q-s)E$. Thus a proof of (2) for the normalized marks in (3) suffices for full CH. No conjectured sign enters either implication.

There is a quantitative gain from (3) at three. For each ordered nonedge $(u,h)$ let $X_{uh}=N^+(u)\cap N^-(h)$ and put
$$
F_{uh}=\max_{x\in X_{uh}}z_{ux},\qquad G_{uh}=\max_{x\in X_{uh}}z_{xh},
\qquad O(z)=\sum_{(u,h)}p_uw_h\min(F_{uh},G_{uh}).
$$
Write $P=p^\top w$, $d_i=(Aw)_i$, $e_j=(A^\top p)_j$, and define
$$
V(z)=\frac12\sum_{i\to j}\mu_{ij}
\left(\frac{w_i}{d_i}+\frac{p_j}{e_j}\right)|z_{ij}-1|.
$$
Every marked family with
$$
s\, O(z)\ \le\ (s-2)E+2P+V(z)+s(R-E)
\tag{4}
$$
pays its ordered test (2) for $q=3$, including families with overlapping diagonals.

**Proof.** Apply pivot inequality (1) in [the pivot theorem](PivotRouting.md) to the outgoing arcs above each positive mark level, multiply by the tail weight $p_i$, and integrate. It gives $s\sum p_uw_h F_{uh}\ge(s-1)E+\sum_i p_iw_i\max_j z_{ij}$. The reverse argument gives the same bound with $G$ and incoming maxima. Under (3) every row and every column has weighted mean mark one. Its maximum exceeds one by at least half its weighted mean absolute deviation. Adding the bounds therefore contributes at least $2P+V(z)$ in endpoint credits. Subtract $sO(z)$ to obtain the bound on the maximum of $F$ and $G$. This proves (4)'s implication. The omitted missed-successor terms from the pivot bounds are nonnegative and may also be kept.

The remaining weighted inequality is (2) on overlapping, endpoint-balanced marks for which the available credits in (4) do not pay the overlap. The constant mark $z=1$ is admissible. Discharging only nonconstant marks would leave the total-capacity obstruction.

At coefficient three the LP for (2) attained the price of the constant marks on all 199 pairs, for both the ordered and the same-law capacities. The same-law tests at four and five gave the same result on all 110 and 146 paired samples. Thus in these experiments the least price after freeing both endpoint potentials was exactly the total capacity. This numerical observation gives no lower bound on the total capacity at a hypothetical crossing below the cutoff.

## A constructive test for the constant mark at three

Fix a pivot $i$. Start with all successors $S=N^+(i)$. For each nonempty $K\subseteq S$, let $R_i(K)$ be the nonneighbors of $i$ reached by one step from $K$. At a stage compute
$$
\lambda_i(S)=\min_{\varnothing\ne K\subseteq S}
                 \frac{w(R_i(K))}{w(K)}.
$$
Record the amount $\lambda_i(S) w(S)$. Discard the **largest minimizing set of successors**, keep every head available, and repeat until $S$ is empty. Let $P_i^+$ be the largest recorded amount. Compute $P_j^-$ by the same rule in the reverse graph with $p$.

**Routing theorem.** Put $L_+=\sum_i p_iP_i^+$ and $L_-=\sum_j w_jP_j^-$. Both amounts are attainable using only actual square diagonals with the ordered capacities $p_uw_h$. Consequently the following single scalar estimate on a hypothetical critical support suffices for literal CH(3):
$$
\boxed{\max(L_+,L_-)+R-E\ \ge\ E.} \tag{5}
$$

**Proof.** At a recorded stage the successors $j\in S$ can send $\lambda_i(S)w_j$ each to $R_i(S)$ with head capacities $w_h$, by the defining Hall inequalities. Multiplying by $p_i$ and using the best stage per pivot pays $L_+$. Different pivots own different ordered cells. The reversed construction pays $L_-$ using the same capacities. Their maximum is therefore at most the total ordered capacity $H=(s-1)E-R$. Inserting (5) gives $(s-3)E\ge0$. This construction changes the supply on individual arcs. Its sufficient condition for CH uses the mass actually routed.

The deletion rule is unambiguous. At rate $\lambda_i(S)$ the function $K\mapsto w(R_i(K))-\lambda_i(S)w(K)$ is nonnegative and submodular. Its zero sets are closed under union, giving a unique largest zero set $K_0$. For any nonempty $T\subseteq S\setminus K_0$, strict positivity on $K_0\cup T$ gives
$$
w(R_i(T)\setminus R_i(K_0))>\lambda_i(S)w(T).
$$
Rates therefore strictly increase on the surviving successors. The heads in $R_i(K_0)$ are available again at the next stage, since the pivot uses just one of the candidate routings.

This last choice matters. Permanently reserving the discarded heads fails on four of the 199 paired examples. On the first nine-vertex graph its margin in (5) is $-1\,751\,374\,102/43\,739$. With heads available again the margin is $+748\,998$. At pivot 5, removing successor 6 gives successors 1 and 8 access to heads 0 and 7 as well as head 2. Their common rate becomes $1722/625$, giving throughput $3444$. No head is used twice in the routing actually selected. The revised rule has 86 equalities and 113 strict positive margins on the 199 paired examples. It also passed all 349 paired samples from seed 95529 (13,500 proposals, 97 equalities) and all 391 from seed 16721 (17,000 proposals, 113 equalities), with exact integer prices. The 199 interior crossings passed the same test numerically.

The proper-child inequalities give a way to attack (5) at the *actual minimizing sets*. For a stage $S$ with minimizer $K_0$, write $D_i(K_0)=N^+(i)\setminus(K_0\cup N^+(K_0))$ and $g_w(K)=s\,w(N^+[K])-(s-1)w(K)-1$. Then
$$
w_i+s\,w(D_i(K_0))+g_w(K_0)
 \ \le\ \left(\frac{sP_i^+}{w(S)}-(s-1)\right)w(K_0).
$$
Indeed the left side is exactly $s w(R_i(K_0))-(s-1)w(K_0)$; now use the stage rate. The child slack $g_w$ is zero for singletons and strictly positive on proper sets of size at least two at the first critical coefficient. The analogous inequalities hold at the reverse pivots. The unproved step is to bound at least one of the two weighted sums of local deficits by $R-E$, using these stage constraints. In the forward orientation that sum is $\sum_i p_i(d_i-P_i^+)$. Pivots with excess throughput contribute with their full negative sign.

[A single equalizer and quantitative child slack](ChildSlack.md) gives the forward-only cutoff test, the exact child-price decomposition and the audits of individual deficit payments.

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

Allowing per-arc splits in the original kernels gave seven additional ordered witnesses and three additional pooled witnesses. The ordered search left the three labelled Hall failures and one eleven-vertex graph unresolved by the split search; the three ordered Hall failures are exact impossibilities. At the normalized crossings, the original ordered kernels gave 99 half-split witnesses and one additional per-arc witness, with 98 infeasible local marginal systems and one unresolved split.

We also located positive normalized crossings numerically from the pencil $sA-(J-I)$ and checked both null vectors and their residuals. The 199 paired examples give 86 crossings at three and 113 above three. The reverse difference was nonnegative on all 199, ordered matching succeeded on 196 and pooled matching on 199. No positive crossing was found on the other 29. At 98 of the 113 crossings above three the local kernel marginals themselves are infeasible. The critical-kernel theorem assumes proper children valid at a *larger* cutoff than $s$; that hypothesis is unavailable in these numerical controls above three.

**Why an arbitrary per-arc split cannot fix the first nine-vertex example by itself.** Even when the two orientations share their final capacity, each separate forward kernel can send at most $\frac32p_uw_h$ into ordered cell $(u,h)$; the backward kernel has the same cap. This bound still holds if a row can choose its direction after seeing its exit. The eighteen marked arcs can reach only the small orientation on the four exceptional diagonals, of natural mass $2524$ each. The other nine unordered diagonals have total capacity $22\,426\,704$. The maximum receipt from the marked family is consequently at most $22\,426\,704+3\cdot4\cdot2524$, short of its demand by $436\,812$. The obstruction concerns the separate local head bounds at this flat price.

**Joint head budgets.** Within the forward layer, combine the two local head budgets at $(u,h)$ and $(h,u)$ whenever $\{u,h\}$ is a nonedge, giving $\frac{s}{s-1}(p_uw_h+p_hw_u)$. Do the same independently in the backward layer. Keep every stochastic row and its original incidence set, and retain the individual head caps at reverse arcs. For the outgoing arc demands $\mu_{ij}$ and the final unordered capacities $p_up_h+w_uw_h$, this gives half-split witnesses on 195 of 199 samples. Choosing a split per arc supplies the other four. On the nine-vertex example, taking splits in twentieths and rounding each stochastic row to denominator $10^7$ gives an integer-audited maximum load below $999/1000$. The checker verifies every allowed incidence, every row sum, every local margin and every final diagonal. These pooled kernels retain the mass constraints at each unordered diagonal. They can move mass between its two orientations.

## All cutoffs on the tight circulants

**Theorem.** On $C_{qr+1}(1,\ldots,r)$ with uniform weights, the endpoint-incident chord matching is exact for every $q\ge3$ and $r\ge1$.

**Proof.** Map copy $\ell=1,\ldots,q-2$ of arc $i\to i+k$ to the ordered chord $(i,i+k+\ell r)$ modulo $qr+1$. The offsets $k+\ell r$ cover $r+1,\ldots,(q-1)r$ exactly once per root. The cycle starting at $i$ with successive increments $k$, then $q-1$ increments $r$, then $r+1-k$, contains the arc and every assigned chord. The increments are positive and sum to $qr+1$, and the cycle is induced. Forgetting orientation uses each unordered nonedge twice, meeting its capacity.

The same residue classes give explicit exact-marginal kernels. At pivot zero write any other vertex as $k+\ell r$, $1\le k\le r$, $0\le\ell\le q-1$. The row stays with probability $\ell/(q-1)$ and advances by $r$ with the remaining probability. The last row in each class stays with probability one. Each head at level $\ell\ge1$ receives $1-(\ell-1)/(q-1)+\ell/(q-1)=q/(q-1)$. At $q=3$ the outgoing rows alone give the ordered matching, and reflecting the construction gives the reverse kernel.

**Strict support changes the ordered kernel claim.** At $q=3$ and $r\ge2$, the $n$ step-one arcs can reach only the $n$ ordered diagonals of offset $r+1$. They use the full capacity of this layer. Every step-$k$ arc, $2\le k\le r$, has a forward incidence into that same layer by appending step $r+1-k$, and a backward incidence by prepending that step. If both kernels are positive on every allowed incidence, any split of that arc sends a positive amount into the exhausted layer. Thus arbitrary per-arc splits cannot realize the ordered matching with strictly positive kernels, even though the displayed sparse kernels realize it exactly. These tight circulants are at $s=q$.

In exact integer max-flow tests at $s=q$ the ordinary endpoint-incident matching succeeded on 121 of 121 positive forward equalizers at $q=4$ and 150 of 150 at $q=5$. The capacity $p_up_h+w_uw_h$ with directed $(q-2)p_iw_j$ demands also succeeded for every paired positive price, respectively 110 and 146 graphs. General feasibility of (1) on hypothetical critical supports with $2<s<q$ remains open.

Run `python checkpoints/direct_capstone/check_diagonal_cuts.py` for the encoded witnesses. Use `--replay 3 --cuts --kernels --critical` for the complete coefficient-three replay and `--replay 4` or `--replay 5` for the higher-cutoff experiments. Integer capacities and cuts are exact. Kernel and crossing searches use numerical LP and eigenvalue tolerances.
