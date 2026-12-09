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

At general cutoff $q$ the forward stage checker allows only chords from the **tail** of the marked arc on a directed $(q+1)$-cycle containing the arc. Distinct pivots use distinct ordered heads. Thus its total throughput is at most the ordered nonedge mass, and throughput at least $(q-2)E$ forces $s\ge q$ at a normalized crossing. At $q=4$ the first stage fell short on 2 of 121 positive equalizers and the best stage passed all 121. At $q=5$ the respective counts were 1 of 150 and 150 of 150.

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

## Overlapping balanced marks

Integrate (1) at the outgoing and incoming positive level sets of an endpoint-balanced mark. In the notation of [the overlap inequality](DiagonalCuts.md), keeping the actual endpoint maxima, all missed-successor credits and $w(K)-v_3$ gives at $s=3$
$$
3\left[\sum_{(u,h)}p_uw_h\max(F_{uh},G_{uh})+R-2E_{pw}\right]
-3\sum_{\text{two orientations}}\sum_i \rho_i\int\sum_{h\in U}u_h(a_K)\,d\ell .
$$
Here $\rho$ is the outer price for that orientation. This follows by integrating (2) for the marked source subsets, or directly by substituting (1) into the two forward/backward cut identities. Constant marks fail this internal-only bound on respectively 18, 71 and 77 paired graphs. On the ordered nine the exact value is $-4458012$. Retaining the largest missed head at each level gives $5048316$ there and pays all 939 sampled constant marks.

For nonconstant tests the checker moves the arc mass alternately up and down each fundamental cycle of the bipartite tail/head incidence graph until one arc is emptied, trying both directions. This preserves both marginals exactly. The stronger internal-only bound still failed on 53 of 1492, 394 of 2238, and 365 of 2470 such probes. Keeping one missed head per level paid all 6200 probes. General balanced marks form a continuum; these finite tests establish neither a universal one-head bound nor the constant-mark inequality on a hypothetical critical support.

Run `python checkpoints/direct_capstone/check_child_slack.py` for the exact witnesses. For the original full replay add `--attempts 7000 --marks --discharge`. The two additional runs use `--attempts 13500 --seed 95529` and `--attempts 17000 --seed 16721`. Use `--coefficient 5/2` to recompute forward prices below three, or `--cutoff 4 --attempts 7000` to check the four-cutoff tail chords.
