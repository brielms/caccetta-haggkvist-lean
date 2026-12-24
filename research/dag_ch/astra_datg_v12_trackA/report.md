# DATG v12 · Track A — Recovering the interior of a directed walk

**Phases 1 and 3 | Paper proofs and independent finite checks**

Which features of directed paths survive a chosen observation, and how stable is their recovery?

Start with an ordered pair and a distribution on its paths. The cost of recovering arc rewards depends on how parallel paths share arcs. The cost of finding a path in a sample depends on how whole sets of interior vertices overlap. The cost of realizing a hidden path in a dense graph depends on how many other paths its new vertices will force.

| Where | Main result [PROVED] | Data needed |
|---|---|---|
| §§1–3 | Spectral bounds at every radius, geometric-time amplification and two-sided alternating-cycle estimates | Directed routes, witness masses and cuts |
| §4 | Invertible orientation measurement at every finite resolvent time and exact projection loss | Ordered endpoint covariance and a path reversal score |
| §§5–6 | A covariance estimate for sampling a complete witness, within a factor $2^{r-1}$ after optimization | Joint interior occupancy |
| §7 | Necessary and sufficient conditions for a uniform semidegree floor and for uniform near-regularity | Rectangles in finite distance samples along each proposed path |
| §§8–9 | Uniform error for signed repair, parabolic tests and Huber-Tilt, including reoptimization of fractional marks | Miss profiles, importance weights and, for reoptimization, triangle prices |

Tags cover each whole result, its proof and examples. Definitions set conventions. **[PROVED]** means a paper proof here. **[PROGRAM]** marks a further target. No proof depends on a finite search. The final section describes the [verifier](verify_trackA.py).

We use the [vision report, I, IV and V](../astra_datg_v12_vision/report.md), the [geometric resolvent](../datg_ext3_analytic_resolvent/report.md), the [complementary pencil](../datg_ext4_complementary_gbar/report.md) and the [tournament variational functional](../datg_ext2_tournament_flag_datg/report.md) as starting points. The alternating graph below has tails and heads as its parts, distinct from the [four-part gap complexes](../datg_ext1_cohom_prime_ch4/report.md). Precedents include [Sinclair on multicommodity flow](https://people.eecs.berkeley.edu/~sinclair/flow.pdf), [Di et al. on path relations](https://arxiv.org/abs/2305.15683), [Diaconis and Janson on exchangeable graph limits](https://arxiv.org/abs/0712.2749) and [Frankston et al. on fractional expectation thresholds](https://arxiv.org/abs/1910.13433). We make no priority claim.

## 1. Parallel walks as a weighted routing problem

Let $P$ be a finite row kernel with positive stationary probability $\pi$, $D_{ij}=\pi_iP_{ij}$ on its support $A$, and $\|f\|_D^2=\sum_A D_e f_e^2$. A walk $w$ has arc counts $c_w$, reward $F_w=c_w^\top f$, transition product $p_w$ and ordered endpoints $e(w)$. Include the empty walk at each vertex. Use masses $m_w=\pi_{w_0}t^{|w|}p_w$, $0<t<1$, through length $k$ for $\mathcal C^{(k)}_t$ (the proposed $\mathcal C^{(k)}$ uses $t=1/2$). Use all lengths and multiply masses by $1-t$ for $\mathcal C_t$. The finite comparison below works for arbitrary finite walk lists, positive masses and positive diagonal arc metrics.

### 1.1 [PROVED] A computable load at incomplete radii

For endpoint cell $a$ write $z_a=\sum_{w\in a}m_w$, $\bar F_a=\sum_{w\in a}m_wF_w/z_a$, omitting empty cells. Then
$$
 C(f)=\min_h\sum_w m_w(F_w-h_{e(w)})^2
 =\sum_a\sum_{\{v,w\}\subset a}\frac{m_vm_w}{z_a}(F_v-F_w)^2. \tag{1}
$$
The pair sum is unordered over distinct walks. The left side is the sum of cell masses times conditional reward variances. Completing the square gives the minimizer $\bar F$, and expansion gives the pair sum. Adding walks can only increase the form. For vector features $x_w$ this proves
$$
 G=\sum m_w x_wx_w^\top=J^\top\operatorname{diag}(z)^{-1}J+C,\qquad
 J_{a,:}=\sum_{w\in a}m_w x_w^\top. \tag{2}
$$
Refinement subtracts from $C$ exactly the within-cell covariance of the finer means, by applying (2) to those means. Geometric second moments exist for arc counts since $\sum \ell^2t^\ell<\infty$.

Let $F_k$ now denote the span of parallel count differences, $N=F_k^\perp$ in ordinary coordinates. Let $\lambda_k$ be the minimum of $C(f)/\operatorname{dist}_D(f,N)^2$ off $N$, the least positive generalized eigenvalue by $D$-orthogonal projection. Zero-rank forms have no positive eigenvalue. Gap bounds presume positive rank.

For each source $o$ take shortest paths $p_i^o$ to vertices within radius $k$, including the empty path at $o$. Form
$$
 b_{o,ij}=c_{p_i^o\,ij}-c_{p_j^o},\qquad |p_i^o|<k ,
$$
where $p_i^o\,ij$ appends one arc. They span $F_k$ since adding these comparisons along a walk telescopes to its difference from its reference. Keep independent columns $B$ spanning these comparisons and pivot arcs $I$ making $B_I$ square invertible. For an arbitrary walk list simply take a basis from all comparisons. Put $T=(B_I^\top)^{-1}$. Route row $e$ of $T$ by replacing each comparison by its signed pair of walks. Collect coefficients of identical walks into $K_{ew}$. One can substitute any signed sum with the same count difference and zero total in each cell. For any prices $d_w>0$ put
$$
 L=\max_w\frac{\sum_{e\in I}D_e |K_{ew}|\sum_v |K_{ev}|d_v}{m_w d_w}.
 \qquad \boxed{\lambda_k\ge L^{-1}.} \tag{3}
$$
One may also project the routing output onto $N^{\perp_D}$ (zero-extend from $I$ first), then sum over all arcs.

**Proof.** The reward supported on $I$ with coordinates $T B^\top f$ has the same comparison values as $f$, hence differs from it by an element of $N$. Its coordinates are $\sum_wK_{ew}(F_w-\bar F_{e(w)})$ since cell totals vanish. Projection preserves the representative property. Apply
$(\sum K_w u_w)^2\le(\sum |K_w|d_w)(\sum |K_w|u_w^2/d_w)$
and charge each walk its total load. This works before all cycle relations have appeared. $\square$

### 1.2 [PROVED] Directed prefix congestion without matrix inversion

Choose a probability $a_o$ on roots from which every vertex is accessible within $k-1$. For each such root and arc $e=ij$ route a unit on prefixes $w:o\to i$ of length $<k$ by probabilities $x_{oe}(w)$. Place traffic $a_oD_e x_{oe}(w)$ in slot 0 at $w$ and slot 1 at $we$. Let $L_s$ be the largest total slot-$s$ traffic at a walk divided by its mass. Then
$$
 \lambda_k\ge(\sqrt{L_0}+\sqrt{L_1})^{-2},\qquad
 \boxed{\lambda_k\ge\frac{\sum_o\pi_o\beta_o}{(1+1/\sqrt t)^2}},\quad
 \beta_o=\min_i\frac{\sum_{0\le\ell<k}t^\ell P^\ell_{oi}}{\pi_i}. \tag{4}
$$
Use (3) if the numerator vanishes. Both directions of routing are available by stationary reversal.

**Proof.** Gradients telescope and belong to $N$. For each $o$, subtract the gradient of $h_i=\bar F_{oi}$. The residual on $ij$ is $(F_{we}-h_j)-(F_w-h_i)$. Average its squared norm over the routed traffic and use the triangle inequality in weighted Euclidean space on the two slots. This also shows the kernel here consists exactly of gradients. For the second bound put $Z_{oi}=\sum_{\ell<k}t^\ell P^\ell_{oi}$ and take $x_{oe}(w)=t^{|w|}p_w/Z_{oi}$, $a_o=\pi_o\beta_o/\sum\pi\beta$ on contributing roots. Summing over extensions in slot 0 gives load $a_o\pi_i/(\pi_o Z_{oi})$. In slot 1 the last arc is determined, giving the same expression divided by $t$. Reversing paths preserves stationary masses by telescoping, transporting the metric by arc reversal. $\square$

### 1.3 [PROVED] Geometric amplification and quantitative bands

For $0<u<t<1$,
$$
 (1-t)\mathcal C_t\succeq(1-u)\mathcal C_u
 \succeq(1-u)^2\mathcal C^{(k)}_u . \tag{5}
$$
Thus a full-radius route at fixed $u$ gives a lower bound growing as $1/(1-t)$ in the gradient quotient of any irreducible chain, including periodic ones.

**Proof.** Draw $K$ with $\Pr(K=j)=(1-v)v^j$, $v=(t-u)/(1-u)$. Concatenate $K+1$ independent geometric-$u$ lengths with a compulsory step between blocks. For $g(z)=(1-u)/(1-uz)$ the length generating function is $(1-v)g(z)/(1-vzg(z))=(1-t)/(1-tz)$. Run a stationary chain independently of these lengths. Reveal $K$ and block endpoints, leaving block lengths hidden. The product of block path masses and separator transition probabilities factors given these data, so conditional variances add. Each block has stationary marginal conditional on $K$. Refinement therefore leaves $\mathbb E(K+1)\mathcal C_u=(1-u)\mathcal C_u/(1-t)$ on average. Truncation in (1) proves the other inequality.

For the $j$th largest eigenvalue in the $D$ metric, if $\dim F_{k-1}<j\le\dim F_k$,
$$
 (1-t)/L_k(t)\le\lambda_j(\mathcal C_t)
 \le\frac{4t^k}{D_{\min}}\left(k^2+\frac{2kt}{1-t}+\frac{t(1+t)}{(1-t)^2}\right). \tag{6}
$$
Here $L_k$ is (3). For the lower bound restrict to the positive subspace of the truncation. On $F_{k-1}^\perp$ predict with a shortest reference. Errors vanish below $k$, and above are at most $2\ell\|f\|_D/\sqrt{D_{\min}}$. Sum the geometric tail by differentiating $\sum t^j=1/(1-t)$ twice. Intersect these subspaces with the ordered spectral subspaces to obtain (6). For fixed routes and prices $t^kL_k(t)$ is bounded, giving the small-time orders with explicit constants. $\square$

## 2. The alternating-cycle loss

Assume irreducibility. Write $P^*_{ji}=D_{ij}/\pi_j$, $L=\mathbf1\pi$, $S=(I-P+L)^{-1}-L$. The inverse exists since a harmonic real function achieves a maximum and hence is constant by propagation along positive transitions. Work in the gauge
$$
 B=P\odot r,\qquad B\mathbf1=0,\quad \pi B=0,\qquad
 X_{ij}=D_{ij}r_{ij}.
$$
Thus $X$ has zero row and column sums. The metric is $\sum_A X_e^2/D_e$. For a raw reward $f$, remove drift $\mu=\sum D_e f_e$ and put $r_{ij}=f_{ij}-\mu+h_j-h_i$, $h=S((P\odot f)\mathbf1-\mu\mathbf1)$. This gives row centering by $(I-P)S=I-L$. The second centering $\pi B=0$ is an additional restriction. The spectrum below is for $r$ in this gauge.

### 2.1 [PROVED] Identification of the coefficient

Write $R_t=(I-tP)^{-1}$, $S_t=R_t-L/(1-t)$, $\epsilon=1-t$, $\|T\|_{\rm HS(\pi)}^2=\sum_{ij}\pi_iT_{ij}^2/\pi_j$. Then
$$
 \mathcal C_t(r)=\frac t\epsilon\|r\|_D^2
 -\epsilon^2 t^2\sum_{ij}\pi_i\frac{(S_t B S_t)_{ij}^2}{(\epsilon R_t)_{ij}}
 =\frac t\epsilon\|r\|_D^2-\epsilon^2\|SBS\|_{\rm HS(\pi)}^2+O_P(\epsilon^3)\|r\|_D^2. \tag{7}
$$
At fixed length the increments are martingale differences of stationary second moment $\|r\|_D^2$. Marking one transition gives the first moments by terminal state given the start, $\epsilon tR_tBR_t=\epsilon tS_tBS_t$. Apply (2). On the centered space the inverse is smooth near one, so $S_t=S+O_P(\epsilon)$ and $\epsilon R_t=L+O_P(\epsilon)$ with positive limiting entries. Finite dimension gives the uniform remainder.

### 2.2 [PROVED] Directed four-corner routing

Make a bipartite graph with tail and head copies of every vertex and one edge per arc. Let $A_c$ be its edges on undirected cycles. Removing a bridge and summing divergences on one component shows $X$ vanishes on bridges. Conversely alternating signs on any simple cycle give a nonzero admissible $X$. Suppose $A_c\ne\varnothing$. Let $\lambda_{\rm alt}$ be the least quotient of $\|SBS\|_{\rm HS(\pi)}^2$ in the stated metric.

For $z=(u,v)$ put $m_z=\pi_u\pi_v$. Define a row on ordered pairs by
$$
 J_{ij}Y=\pi_i\pi_j\sum_{a,b}P_{ia}P^*_{jb}
 (Y_{ij}-Y_{aj}-Y_{ib}+Y_{ab}).
$$
For each $e\in A_c$ keep $K_e=J_e$ or choose any bipartite cut separating its ends. Orient all edges tail to head and let $\sigma_h$ be $+1,-1,0$ for exit, entry, no crossing. Take
$K_e=-\sum_{h\in A_c\setminus\{e\}}(\sigma_h/\sigma_e)J_h$.
Rowwise mixtures are allowed. For prices $d_z>0$ define
$$
 L_A=\max_z\frac{1}{m_zd_z}
 \sum_{e\in A_c}\frac{|K_{ez}|}{D_e}\sum_v |K_{ev}|d_v .
$$
Independently, route each ordered pair $i,j$ along any distribution of directed walks of finite second length moment. Set
$\rho=\max_e D_e^{-1}\sum_{ij}\pi_i\pi_j\mathbb E[|w|c_w(e)]$.
Every nonzero admissible reward satisfies
$$
 \boxed{\max\{L_A^{-1},\ \tfrac1{16}\min_{ij\in A_c}P_{ij}/\pi_j\}
 \le\lambda_{\rm alt}\le\frac{\|SBS\|_{\rm HS(\pi)}^2}{\|r\|_D^2}
 \le \rho^4\max_{ij\in A_c}P_{ij}/\pi_j.} \tag{8}
$$

**Proof.** Set $T=SBS$, $Y_{ij}=T_{ij}/\pi_j$. Since $(I-P)T(I-P)=B$, multiplying by $\pi_i$ and expanding gives $X_{ij}=J_{ij}Y$. The cut sum of $X$ vanishes by both centerings. Thus $K_eY=X_e$, and the weighted square estimate of (3) proves the load bound since $\sum m_zY_z^2=\|T\|_{\rm HS(\pi)}^2$. Jensen and stationarity give $\|P\|_{2,\pi}\le1$. Multiplication on either side costs at most the operator norm in Hilbert–Schmidt norm, by acting on columns or adjoint rows in orthonormal coordinates. Thus $\|B\|_{\rm HS(\pi)}\le4\|T\|_{\rm HS(\pi)}$, and $\|B\|_{\rm HS(\pi)}^2=\sum D_{ij}r_{ij}^2 P_{ij}/\pi_j$.

For centered $g$, telescope along the routes and square to obtain
$2\|g\|_\pi^2=\sum\pi_i\pi_j(g_i-g_j)^2\le\rho\sum D_{ij}(g_i-g_j)^2=2\rho\langle g,(I-P)g\rangle_\pi$.
Hence $\|S\|\le\rho$ by Cauchy–Schwarz and $S\mathbf1=0$. Apply it twice. $\square$

## 3. Exact controls and sharpness

### 3.1 [PROVED] Periodic layers, diamonds and the cycle

Use $h\ge3$ cyclic layers, sizes $n_i\ge1$. On entry to layer $i$ draw afresh from a positive law $\mu_i$. Stationary mass is $\mu_i/h$. For $2\le k<h$ the positive spectrum, with multiplicities, is
$$
 2\sum_{\ell=2}^k(\ell-1)t^\ell \quad [\textstyle\sum_i(n_i-1)],\qquad
 \sum_{\ell=2}^k\ell t^\ell \quad [\textstyle\sum_i(n_i-1)(n_{i+1}-1)]. \tag{9}
$$
When eigenvalues coincide, their multiplicities add. In particular one split layer gives a weighted fan of diamonds with gap $2t^2$ at radius two, however small a branch probability. On a nonempty alternating space the entire alternating spectrum is $h$.

**Proof.** Split the reward on join $i$ as $a_i+u_i(x)+v_i(y)+W_i(x,y)$ by subtracting the mean and the two centered conditional means under the product law. The interaction $W_i$ has both conditional means zero. These components are orthogonal. Endpoint layers determine the length. For $\ell\ge2$ subtracting the endpoint mean leaves the interior terms $u_j+v_{j-1}$ and every traversed interaction. They are pairwise orthogonal after integration, by independence and by centering at a variable appearing in only one term. Lengths zero and one leave nothing. Averaging starting layers gives the form
$h^{-1}\sum_{\ell=2}^k t^\ell[(\ell-1)\sum_j\|u_j+v_{j-1}\|^2+\ell\sum_i\|W_i\|^2]$.
The sum map on two identical Hilbert spaces has squared singular value two on the diagonal. This proves (9). Alternating rewards are just the interactions, so $PB=BP=0$, $SBS=B$ and $P_{ij}/\pi_j=h$ on support.

For all singleton layers there is no relation before $h$. At $k=h$ the only positive eigenvalue is $h^2t^h/(1+t^h)$, and for geometric time it is $h^2t^h/(1-t^h)^2$. Indeed the sum around the cycle is the only reward modulo gradients. Test the unit constant reward, orthogonal to gradients by stationarity. At radius $h$ only empty versus full lap competes. In geometric time, given the residue of the length modulo $h$, the extra lap count has law $(1-t^h)t^{hj}$ for $j\ge0$. Its variance follows by two differentiations. $\square$

### 3.2 [PROVED] A chord and a fixed additive reversibilization

On $0\to1\to2\to3\to0$ add $0\to2$, sending $p=1-\eta$ to 1 and $\eta$ to 2, $0<\eta<1$. The stationary vector is $(1,p,1,1)/(3+p)$. Then
$$
 \lambda_2=\frac{t^2(2\eta+p)}{tp+\eta},\qquad
 \frac{t^2\eta}{(1+1/\sqrt t)^2}\le\lambda_3
 \le9\pi_0\eta\sum_{\ell=1}^3\ell t^\ell. \tag{10}
$$
Indeed the unique radius-two comparison has coefficient $\pi_0t^2p\eta/(tp+\eta)$ and squared dual norm $(2/p+1/\eta)/\pi_0$. At radius three root 0 contributes $\pi_0\beta_0=t^2\eta$. Test the unit constant reward and predict displacement modulo four in $\{0,1,2,3\}$. Only a chord can cause error, at most three, and its use has probability at most $\ell\pi_0\eta$ by stationarity. Thus the new band collapses while the previous one stays separated. The bipartite support is a forest since only one tail has degree above one.

On $\mathbb Z/3$ step $+1$ with $p=1-\eta$ and $-1$ with $0<\eta\le1/2$. The stationary law is uniform and $(P+P^*)/2$ is fixed. Nevertheless
$$
 \frac{3t\eta}{(1+1/\sqrt t)^2}\le\lambda_2
 \le t\eta+(8p\eta+\eta^2)t^2,\qquad
 \lambda_{\rm alt}=\frac{2p\eta}{3(1-p\eta)^2}. \tag{11}
$$
All $\beta_o=3t\eta$. Predict the constant reward by clockwise displacement $0,1,2$. A negative single step costs one squared, a mixed pair four, two negative steps one. For the alternating form, the support is one bipartite six-cycle. Its flows are $+x,-x$ on the two directions. Substitution gives $\|B\|_{\rm HS(\pi)}^2/\|r\|_D^2=6p\eta$. On centered vectors $(I-P)^*(I-P)=3(1-p\eta)I$ by multiplying and using the sum of the two nonidentity shifts equals $-I$ there. This proves (11) and rules out a strictly positive lower bound from that symmetric kernel alone.

### 3.3 [PROVED] Sharp alternating constant

Use four states $(g,s)$, $g=0,1$, $s=\pm1$. Flip the sign in the same group with probability $1-\eta$, otherwise change groups and choose a fair sign, $0<\eta\le1/2$. This symmetric kernel has uniform stationarity. Group contrasts have eigenvalue $1-2\eta$ and the two within-group sign vectors have eigenvalue $-(1-\eta)$. Hence $\|I-P\|=2-\eta$. In (8) replace $16$ by $(2-\eta)^4$ using the same proof. The reward $ss'$ on group $0\to1$, zero elsewhere, is alternating and its $B$ is a multiple of the outer product of the two sign vectors. Thus
$$
 \lambda_{\rm alt}=2\eta/(2-\eta)^4,
$$
since the minimum density ratio is $2\eta$ and is attained on this support. The universal factor $1/16$ cannot increase.

## 4. Orientation under resolvent time

### 4.1 [PROVED] What is recoverable at any finite time

For $s\ge0$, with $a=e^{-s}>0$, $u=1-a$, $R=(I-uP)^{-1}$, use $Q=aPR$, the law at a positive geometric length, $\Pr(N=\ell)=a u^{\ell-1}$ for $\ell\ge1$. It has derivative $Q^2-Q$ by differentiation. Keep the ordered bilinear covariance
$\operatorname{Cov}(g(X_0),h(X_N))=\langle g,(Q-L)h\rangle_\pi$.
Its antisymmetric difference has matrix $A_s=Q-Q^*$ in this pairing. One has
$$
 A_s=a R(P-P^*)R^*,\qquad
 \frac{a}{(1+u)^2}\|P-P^*\|_{\rm HS(\pi)}
 \le\|A_s\|_{\rm HS(\pi)}
 \le\frac1a\|P-P^*\|_{\rm HS(\pi)}. \tag{12}
$$
Multiplying on both sides by the inverse resolvents proves the identity. Use $\|R^{-1}\|\le1+u$, $\|R\|\le1/a$ by contraction. The full ordered data with $\pi$ recover $P=Q(aI+uQ)^{-1}$ since $aI+uQ=aR$. The skew part alone detects every failure of detailed balance and changes sign under reversal. Its removal costs exactly $\|A_s\|_{\rm HS(\pi)}^2/4$ in squared distance to the self-adjoint subspace by orthogonality. This distinguishes labeled forward and reverse kernels. Isomorphic reversals cannot be distinguished by an isomorphism invariant.

In contrast, $\pi_i p_w$ equals the reversed stationary mass under $P^*$ by telescoping, so (1) with reversed arc coordinates loses this distinction entirely. For a concrete binary external probe on the deterministic $h$-cycle with $h\ge3$, sum $\pi_i(Q_{ij}-Q^*_{ij})$ over original arcs. The answer is $a(1-u^{h-2})/(1-u^h)$ by summing lengths $1$ and $h-1$ modulo $h$, and its negative on the reverse with the same mask.

### 4.2 [PROVED] Exact reversal information discarded inside cells

Let $p(w)$ be the forward stationary positive-geometric path law, $p'(w)=p(w^{\rm rev})$, $m=(p+p')/2$ and $\xi=(p-p')/(p+p')$ on the union of supports. This is the conditional mean of a fair forward/reverse sign after seeing the path. For any observation $E$ define
$$
 I(E)=\frac12\sum_b\frac{(p(E=b)-p'(E=b))^2}{p(E=b)+p'(E=b)} .
$$
Omit null cells. Then $I(\text{path})-I(E)=C_m(\xi\mid E)$ by (2). At ordered endpoints $p_{ij}=\pi_iQ_{ij}$ and $p'_{ij}=p_{ji}$. Unordering the endpoints loses precisely $I(\text{ordered})$, since the unordered score is zero.

For $0<u<1$ and an irreducible nonreversible chain, even the ordered loss is strictly positive. On any directed cycle of length $\ell$ based at $i$ with products $v,v'$ in opposite directions, it is at least
$$
 \pi_i a u^{\ell-1}(v-v')^2/(v+v') \tag{13}
$$
when $v\ne v'$. The endpoint score vanishes on the diagonal, so the two paths alone contribute (13). A one-way arc lies on a directed cycle by irreducibility. Otherwise, if every simple cycle had equal products, then all closed walks would by splitting repetitions. Products of forward/backward ratios from a fixed root would define path-independent positive weights satisfying detailed balance. Their normalization is stationary and unique since the harmonic kernel has dimension one, a contradiction. At $u=0$ the endpoints reveal the whole step. This separates identifying the oriented kernel across experiments from inferring the direction of a single trajectory.

## 5. Sampling an entire witness

On any finite digraph $H_r(i,j)$ records a positive walk of length at most $r$. Distances in laws and games below are off diagonal, with zero diagonal masks. For a positive-return test one can instead take $i=j$ here. Supply the endpoints for free. For a reachable nonarc at $r\ge2$ let $\mathcal H$ be the distinct sets of interior vertices of simple paths of length at most $r$ (simple cycles for returns). One can keep all such sets or discard nonminimal ones. Put $d=r-1$. A sampled flag $\widehat H_r$ is one iff the sampled set contains a member. Indeed removing repetitions shortens a walk, retaining a positive simple return when required. An arc is certain and an unreachable pair has no discrepancy. Other freely supplied roots can be deleted from every requirement, with an empty requirement meaning certain success. Set those cases aside before using packing or inverse-moment formulas. In §§5–6 the nontrivial case has a nonempty family of nonempty requirements.

### 5.1 [PROVED] Exact calibration and useful one-sided tests

Write $t_J=\Pr(J\subseteq S)$ for the sampling design. For $b$ independent draws from $\nu$, and for a uniform $b$-subset of $n$ vertices respectively,
$$
 t_J=\sum_{L\subseteq J}(-1)^{|L|}(1-\nu(L))^b,\qquad
 t_J=(b)_{|J|}/(n)_{|J|},
$$
where $(b)_j$ is falling factorial, zero for $j>b$, and zero draws miss every vertex. In either design the exact miss probability is
$$
 M=\sum_{\mathcal B\subseteq\mathcal H}(-1)^{|\mathcal B|}t_{\cup\mathcal B}. \tag{14}
$$
These follow by inclusion-exclusion on absent vertices and then on present sets, or by counting subsets. In particular the iid radius-two answer is $(1-\nu(W))^b$ for middle set $W$. With any design,
$$
 \max(0,1-\sum_{E\in\mathcal H}t_E,\Pr(S\cap T=\varnothing))\le M
$$
for every transversal $T$ meeting all witnesses, by the union bound and necessity of touching $T$.

Write $\nu_{\rm dis}$ for the maximum number of disjoint members, $\tau$ for minimum transversal cardinality and $\tau^*$ for minimum total nonnegative vertex prices with sum at least one on each member. Then
$\nu_{\rm dis}\le\tau^*\le\tau\le d\nu_{\rm dis}$ by summing prices on disjoint members and using their union for a maximal packing. For independent vertex inclusion probabilities $p_v$,
$$
 M\le\prod_{E\in\mathcal P}(1-\prod_{v\in E}p_v)
$$
for every disjoint packing $\mathcal P$, by independence. For iid sampling one can use the same bound with $p_v=1-e^{-\lambda\nu_v}$, **divided by** $\Pr(\operatorname{Pois}(\lambda)\le b)$, for any $\lambda>0$. Indeed randomizing the count as Poisson gives independent counts by expanding the multinomial probability times $e^{-\lambda}\lambda^j/j!$. The conditional miss decreases in the count, proving the division. Thus if $\nu_v\ge c$ on a maximum packing the numerator is at most $\exp[-(\tau^*/d)(1-e^{-\lambda c})^d]$.

For iid blocks of $j\ge1$ draws put $\theta_j=\Pr(\text{one block contains a member})$. Then
$$
 M\le(1-\theta_j)^{\lfloor b/j\rfloor},\qquad
 \theta_j\ge j!\sum_{|E|=j}\prod_{v\in E}\nu_v. \tag{15}
$$
The block events are independent and the displayed permutations disjoint. This counts abundance even for highly overlapping paths. For a root-pair distribution $\omega$, write $\Omega_r=\sum\omega_{ij}H_r(i,j)M_{ij}$, giving arcs miss zero. If $L_r(x)$ is the $\omega$-mass of reachable nonarcs with $\theta_j<x$, then $\Omega_r\le L_r(x)+(1-x)^{\lfloor b/j\rfloor}$ for $0\le x\le1$. Alternatively a mean $\bar\theta$ on reachable nonarcs gives conditional mean miss at most $1-\bar\theta$ for $b\ge j$ by one block. A mean alone gives no exponential rate, as a mixture of values zero and one shows. The same bounds apply per row by choosing $\omega$ conditional on a root. The discrepancy probability for any finite list of flags is at most the sum of their errors under the common sampling coupling. This bounds total variation since any event can change only on a discrepancy.

## 6. Covariance as a witness measurement

### 6.1 [PROVED] Packing, fractional cover and reconstruction

Take any path law $\gamma$ in the specified fiber and write $E$ for the random interior set, $x_v=[v\in E]$, $p=\mathbb E x$, $K=\operatorname{Cov}x$, $l=\mathbb E|E|$. These are (2) divided by the fiber mass. One may use all positive walks through radius $r$ with endpoints excluded from the set. Each contains a simple witness and every simple witness occurs for full support. For a reachable nonarc,
$$
 D_*:=l-\operatorname{tr}K=\sum_v p_v^2,\qquad
 \nu_{\rm dis}\ge1/D_*,\qquad
 \tau^*=\frac1{\min_\gamma\|p\|_\infty}. \tag{16}
$$
The minimum ranges over all laws, allowing zero weights, on a list containing every minimal member. The bounds for a single law remain valid without full support.

**Proof.** Bernoulli variances give the identity. Two independent sets meet with probability at most their expected intersection $D_*$. In the quadratic expression for meeting probability, merge the weights of any two intersecting sets, putting both on the one with smaller interaction with the remaining sets. Their mutual and self terms are unchanged. Iterate to disjoint support, where the meeting probability is a sum of squares at least $1/\nu_{\rm dis}$. For the last formula let $a$ be the minimum maximum coordinate in the convex hull of incidence vectors. Any cover $y$ has $1\le p\cdot y\le a\sum y$ at a minimizer. Conversely separate this compact hull from the open orthant $\{z:z_v<a\ \forall v\}$. Explicitly take closest points between the hull and $\{z:z_v\le a-\epsilon\}$, and normalize their difference from box to hull. The difference is nonnegative by coordinate clipping, and its inner product is minimized on the hull at the closest point by differentiation along segments. Normalize to sum one and pass to a subsequential limit as $\epsilon\downarrow0$. This gives $y\ge0$ of sum one with $y\cdot x\ge a$ on every member. Divide by $a>0$. $\square$

There is a converse when individual witnesses have controlled mass. If every minimal member has probability at least $\xi>0$ in the interior-set law, some vertex $v$ satisfies
$$
 1-p_v\le\operatorname{tr}K/l,\qquad
 P_b\le \Pr(v\in S)+\frac{\operatorname{tr}K}{l\xi}
 \max_{E\text{ minimal},\ v\notin E} t_E, \tag{16a}
$$
where an empty maximum is zero and $P_b$ denotes success. Indeed $\sum p_v^2\le l\max p_v$ and at most $(1-\max p_v)/\xi$ minimal sets avoid a maximizer. Apply the union bound. If $\operatorname{tr}K<l\xi$, this vertex is mandatory and $\nu_{\rm dis}=\tau=\tau^*=1$. At zero trace every coordinate is deterministic, hence on full support there is a single interior set and success equals its inclusion probability. These statements concern the set feature, so they allow many path orders with the same set.

For simple paths between distinct endpoints this is also an arc covariance calculation. Let $M$ sum incoming arc counts at each nonendpoint. Then $x=Mc_w$, so $zK=M C_{\rm simple} M^\top$ for unnormalized cell mass $z$. For the full walk covariance the right side with all walks in that cell dominates $zK$ by (1). At the shortest possible length there is equality. Thus a radius truncation, a fiber restriction and a linear pushforward suffice at geodesic radius. Without simplicity use set features in (2), since repeated visits are different from occupancy.

There is an exact inverse at geodesic radius for distinct endpoints. Give every shortest path positive probability. Join positive-mean interior vertices $v,w$ when $(K+pp^\top)_{vw}>0$ for $v\ne w$. The maximal cliques are precisely the shortest-path interiors. Indeed each vertex has a fixed layer equal to its distance from the start. A clique has distinct layers. In increasing layer order splice the prefix to its first vertex, the segments between consecutive vertices from paths containing the pair, and the suffix after its last vertex. For a singleton use any path containing it. The lengths telescope to the shortest distance, so the resulting walk is simple. Every clique therefore extends to a path clique and all path cliques have the same size. With full support any error in each raw pair moment and mean smaller than half the smallest positive such entry still allows exact threshold recovery at that half-margin. At arbitrary radius full-support **arc means** also recover the union of usable arcs by positivity. Searching this union cannot create a spurious short path since every retained arc belongs to the original graph.

### 6.2 [PROVED] A two-sided finite-sample estimate from joint occupancy

For $J\ne\varnothing$ put $p_J=\Pr_\gamma(J\subseteq E)$. These are means of joint occupancy features in (2), with $p_{\{v,w\}}=K_{vw}+p_vp_w$ for distinct vertices. For $b$ iid draws restrict to members with $|E|\le b$ and $\nu_v>0$ on $E$. If none are available, success $P_b=0$. Otherwise set
$$
 \mathcal E_b(\gamma)=1+\sum_{J\ne\varnothing}
 \frac{p_J^2}{(b)_{|J|}\prod_{v\in J}\nu_v},\qquad
 \boxed{\frac1{\min_\gamma\mathcal E_b}\le P_b\le
 \min\left(1,\frac{2^d}{\min_\gamma\mathcal E_b}\right).} \tag{17}
$$
Omit zero numerators. Every trial law gives the lower bound $1/\mathcal E_b(\gamma)$. At radius three first and second occupancy moments already evaluate this entire trial bound.

**Proof.** For each set $E$ of size $h$, count injections of its vertices into the $b$ ordered slots with correct labels and divide by $(b)_h\prod_{v\in E}\nu_v$, giving $Y_E$ of mean one. For $E,F$ of sizes $h,k$, two injections can share slots only for a subset $J$ of their common vertices on a successful assignment. Their contribution to $\mathbb E Y_EY_F$ is
$$
 \frac{(b)_{h+k-j}}{(b)_h(b)_k}\prod_{v\in J}\nu_v^{-1}
 \le\frac1{(b)_j}\prod_{v\in J}\nu_v^{-1},\qquad j=|J|.
$$
Indeed after sharing $j$ slots, avoiding the other $h-j$ slots only reduces the choices for $F$. Average over independent $E,F$ from $\gamma$. The resulting second moment of $Y=\sum\gamma_EY_E$ is at most $\mathcal E_b$. Since $Y$ vanishes on failure, $1=(\mathbb E Y)^2\le P_b\mathbb E Y^2$. Conversely choose the first successful member in a fixed order conditional on success. For its law $p_J P_b\le\Pr(J\subseteq S)\le(b)_j\prod_J\nu_v$ by counting injections. Include the empty term and sum to get $P_b\mathcal E_b\le\sum_J p_J=\mathbb E 2^{|E|}\le2^d$. Compactness gives the minimum. $\square$

For independent inclusion with probabilities $s_v>0$ on usable vertices, replace the energy by
$$
 \mathcal E_{\rm ind}(\gamma)=1+\sum_{J\ne\varnothing}p_J^2
 \prod_{v\in J}(s_v^{-1}-1). \tag{18}
$$
This time the second moment is exact. Use $Y_E=[E\subseteq S]/\prod_E s_v$ and expand $\prod_{E\cap F}s_v^{-1}$. The same selector proof gives the same factor $2^d$ since $\Pr(J\subseteq S)=\prod_J s_v$. For common $s$, the excess above one lies between
$(s^{-1}-1)D_*$ and $(s^{-d}-1)D_*/d$ by the chord bound on $s^{-j}$ for $0\le j\le d$, applied to intersection size. For $d\ge2$ the second-order term is exactly $(s^{-1}-1)^2\sum_{v<w}(K_{vw}+p_vp_w)^2$. Thus the first-order covariance control can be improved without enumerating paths.

### 6.3 [PROVED] Calibration, sharp scales and limits of the measurement

At radius two $l=1$ and $D_*=\sum p_v^2$. Under uniform sampling of $n$ vertices the success is
$1-(1-c/n)^b\ge1-(1-1/(nD_*))^b$ for $c$ possible middles. Equality holds for uniform routing by Cauchy–Schwarz. A single middle has zero covariance. For $c\ge2$ middles and $0<\delta<1$, giving one weight $1-\delta$ and sharing $\delta$ over the rest, $\operatorname{tr}K\le2\delta$ despite unchanged survival. Conversely take $c$ disjoint chains of $d$ interior vertices each between the same endpoints. Uniform routing gives $D_*=d/c$, $\operatorname{tr}K=d(1-1/c)$, and independent-inclusion success $1-(1-s^d)^c$. For uniform iid draws and $b\ge d$,
$$
 \frac1{1+c^{-1}\sum_{j=1}^d\binom dj n^j/(b)_j}
 \le P_b\le\min(1,c(b)_d/n^d).
$$
Indeed each nonempty contributing subset belongs to just one chain, and the upper bound counts injections. For fixed $d$, $c\to\infty$, these bounds give transition scale $n c^{-1/d}$ (at smaller order success vanishes, at larger order it tends to one). Large trace alone does not guarantee survival. Adding a common mandatory vertex to all chains leaves trace unchanged and bounds iid success by $b/n$.

Even with full support, large **additive** variance need not mean many disjoint paths. For example, after a mandatory bottleneck, pass through $j$ successive binary layers with complete forward joins and independent fair choices, then exit. Reward visits to the first vertex of each binary layer by one. The conditional variance is $j/4$, yet the packing number is one. In the opposite direction the weighted diamond of (9) has a fixed radius-two arc gap while its middle-law trace can vanish. The distinction is between a metric-normalized gap and the size of a particular feature.

For any deterministic sequence converging in all finite off-diagonal distance samples through $R$, take uniform distinct roots and independent uniform auxiliary draws. For fixed $b$, repeats or hits on a root cost at most $\binom{b+2}2/n$. Thus sampled success converges to success in the label-one graph of the limit restricted to these $b+2$ labels. Increasing $b$ gives intrinsic success by increasing union over finite witnesses. In the other order all vertices are eventually drawn at fixed $n$ by the union bound $n(1-1/n)^b$, so the limit is supplied success. The difference is exactly the limiting mass of supplied but nonintrinsic cells, since each sampled witness forces the supplied mark. The same proof applies to joint flags under the common coupling. A complete join from $m$ sources to one relay and from it to $m$ sinks gives gap $1/4$ at radius two. Section 7 gives this phenomenon even with exact regularity.

### 6.4 [PROVED] An exact low-abundance criterion for commuting limits

Fix $r\ge2$ and use $\theta_d$ with $d=r-1$ in (15). For any sequence of finite inputs, root laws and iid auxiliary laws, write $L_n(x)$ for the mass of reachable nonarcs with $\theta_d<x$, and $\Omega_{n,b}$ for mean discrepancy. Then
$$
 (1-\tbinom bd x)_+L_n(x)\le \Omega_{n,b}
 \le L_n(x)+(1-x)^{\lfloor b/d\rfloor}\quad(b\ge d,\ 0<x\le1),
 \qquad
 \boxed{\lim_{b\to\infty}\limsup_n\Omega_{n,b}
 =\lim_{x\downarrow0}\limsup_n L_n(x).} \tag{18a}
$$
A successful sample has a successful subset of $d$ slots, padding a shorter witness if needed. The union bound over slot subsets proves the lower estimate for misses. The upper one is (15). For the lower limit first take $\limsup_n$ and send $x$ to zero at fixed $b$. For the upper limit first send $b$ to infinity at fixed $x$ after $\limsup_n$. Monotonicity gives the stated limits. In the uniform convergent setting of §6.3, this is an exact formula for the supplied-minus-intrinsic mass. The two limits commute precisely when the right side vanishes. In particular any uniform low-mass estimate $L_n(x)\le Cx^\gamma$ with $C,\gamma>0$ gives the explicit rate $Cx^\gamma+e^{-x\lfloor b/d\rfloor}$ for every choice of $x$.

### 6.5 [PROVED] From an arc spectral gap to the survival of a random rooted flag

The following estimate uses the **least positive arc eigenvalue itself**, with no requirement to know any conditional covariance matrix. Select any nonempty collection of ordered reachable nonarc cells with distinct endpoints. Use positive masses on a nonempty list of simple paths through radius $r$ in each selected cell. Normalize the total mass to one, giving cell weights $z_a$. Write $C$ for the resulting arc covariance, $N$ for its kernel, and $\bar l$ for mean interior size. For any positive arc metric $D$ use the head rewards $h_v(ij)=[j=v]$ and define
$$
 B_D=\sum_v\operatorname{dist}_D(h_v,N)^2,\qquad
 T_b=\frac1d\sum_{j=1}^d\binom dj\frac{\sigma^{-j}}{(b)_j},
 \qquad d=r-1.
$$
Suppose $b\ge d$ and the iid design gives probability at least $\sigma>0$ to each vertex used internally. If $\lambda$ is any certified lower bound on the positive gap of $C$ (take zero for rank zero), then
$$
 \boxed{\sum_a z_a\Pr(\widehat H_r(a)=1)
 \ \ge\ \frac1{1+T_b(\bar l-\lambda B_D)}.} \tag{18b}
$$
For independent common inclusion $s>0$ replace $T_b$ by $(s^{-d}-1)/d$. In particular (3) is an input to a sampling bound. One can select geodesic cells of a given length directly from the radius filtration. The gap used here is for the **selected path list**, including its mass normalization. Discarding other cells can change its kernel and gap.

**Proof.** In each cell the sum of a head reward equals the interior indicator plus the fixed indicator of the terminal label. Hence
$$
 \sum_a z_a D_{*,a}=\bar l-\sum_v C(h_v)\le\bar l-\lambda B_D .
$$
For independent paths from the same cell with intersection size $I$, $\sum_{|J|=j}p_J^2=\mathbb E\binom Ij\le\binom dj\mathbb E I/d$. Indeed $\binom ij/i=\binom{i-1}{j-1}/j$ is increasing for positive integer $i$ and the zero case is immediate. Since $\mathbb E I=D_{*,a}$, (17) at the actual conditional law gives success at least $1/(1+T_b D_{*,a})$. The independent case follows from (18). Unlisted paths only increase success. Average and apply convexity and monotonic decrease of $x\mapsto1/(1+T_bx)$ on $x\ge0$. This proves (18b). For disjoint equal-size chains of maximum width, $I$ is zero or $d$, so the intersection estimate is exact. In a cell with a unique path the variance term correctly contributes zero. $\square$

## 7. Realizing missing witnesses with large degrees

Fix integers $q\ge2$, $1\le R\le q$. QFree$(q)$ excludes positive closed walks of length at most $q$. A decoration on distinct labels takes values $1,\ldots,R,\infty$, with $\infty$ meaning beyond cutoff. Require the truncated triangle inequality whenever the sum is at most $R$ and total label weight greater than $q$ on every simple directed cycle, including digons. Set $H_k=[d\le k]$ off diagonal and zero on it. An infinite law is exchangeable under finite permutations and dissociated if restrictions to disjoint finite index sets are independent. Approximants are deterministic finite graphs of growing order, converging in every fixed ordered sample of distinct uniform vertices, with ambient distances.

### 7.1 [PROVED] A necessary and sufficient finite-sample criterion

Let $0\le\alpha\le1$. On a restriction to $m$ labels perform the following test at tolerance $\eta>0$.

1. Every in- and outdegree of the label-one graph is at least $(\alpha-\eta)m$.
2. For **each** finite label $d_{xy}=l\ge2$, find $l-1$ pairs of sets $I_a,O_a$ of labels. Each set has size at least $(\alpha-\eta)m$, $x\in I_1$, $y\in O_{l-1}$, and
$$
                 I_a\times O_b\subseteq H_{2+b-a}
                 \qquad(1\le a\le b<l). \tag{19}
$$
Here inclusion in a mask means inclusion in its ones. Choices can be independent for different ordered pairs.

The law has QFree$(q)$ approximants of minimum semidegree at least $(\alpha-o(1))n$ **iff** it is dissociated, exchangeable, obeys the two decoration rules almost surely and passes this test with probability tending to one as $m\to\infty$ for each $\eta>0$. For uniform near-regularity, meaning every in- and outdegree is $(\alpha+o(1))n$ uniformly, impose also the upper bound $(\alpha+\eta)m$ in step 1. No extra upper test on the sets is needed.

**Necessity.** Uniform sampling gives exchangeability. Two fixed independent samples intersect with probability at most the product of their sizes divided by $n$, giving dissociation. Concatenating paths proves both decoration rules. Before sampling, fix a shortest path for each distinct ordered pair at distance at most $R$ in the approximant. For a sampled pair take the traces on the sample of the full in- and outneighborhoods of each internal vertex. They satisfy (19) by walking along the path segment, including exclusion of the diagonal by $R\le q$.

Here are quantitative details for simultaneous validity. Sample with replacement, charging $\binom m2/n$ for collisions. Conditional on the one or two designated draws, each tested neighborhood count among the others is a sum of independent indicators of a fixed neighborhood. For $M\le m$ centered independent summands bounded by one, its sixth moment is at most $C m^3$, $C=1+2^6+3^6$, by expansion. Only tuples with at most three distinct indices survive, since a singleton has zero mean. For $m\ge8/\eta$ and degree errors at most $\eta n/4$ in the required directions, a failure requires deviation at least $\eta m/2$. The conditional failure probability is at most $64C/(\eta^6m^3)$. There are at most $2m+2(R-1)m(m-1)$ tests. First let $n\to\infty$ at fixed $m$, then $m\to\infty$. The desired event depends only on the finite decoration, so the union bound passes to the law.

**Sufficiency.** Restrict the law to $m$ labels. For an $s$-label pattern the empirical injective frequency has its prescribed mean and variance at most $s^2/m$ since disjoint embeddings are independent. For tolerances $1/j$ choose successively large $m$ and passing templates approximating the first $j$ patterns of an enumeration to within $1/j$, by the variance bound and a union bound. For near-regularity shrink each set, retaining required endpoints, to size at most $\max(1,\lceil\alpha m\rceil)$, keeping the lower bound. Shrinking preserves (19).

Replace labels by $k=m^3$ independent twins each, with complete joins for label one. For each $x,y$ of finite length $l\ge2$ make a private chain of $l-1$ new vertices in order. At position $a$ all twins of $I_a$ enter the vertex, which sends to all twins of $O_a$. Add just these edges and the consecutive chain arcs. There are $p\le(R-1)m(m-1)$ new vertices. An old vertex of template degree $u$ has corresponding degree in $[ku,ku+p]$. A relay's two degrees are $k|I_a|$ and $k|O_a|$ with at most one extra each. Dividing by $n=km+p$ proves the degree claims.

Every segment between consecutive old vertices contracts to a label of weight at most its length, by (19) or a direct join. Relay-only cycles are impossible. A repetition of a contracted label along a walk of length at most $q$ would give a forbidden weighted cycle by taking a minimal repetition. Thus there is no short return, and for length at most $R$ the triangle rule proves that no old distance was shortened. The required paths attain every finite label. In an $s$-sample the chance of a relay is at most $sp/n$, and the chance of a repeated old class at most $\binom s2(k-1)/(n-1)$, both vanishing. This proves convergence and both equivalences. $\square$

At $\alpha=0$ the rectangle test for a floor is automatic. Use only the required singleton memberships and otherwise empty sets. At $R=2$ every supplied two-cell needs a **single** all-one rectangle through it with both sides large. For higher $R$, testing only the individual $I_a\times O_a$ would omit paths entering and leaving at different positions.

### 7.2 [PROVED] Sharp bottlenecks and a distinction from exact balance

Take two disjoint cyclic systems $A,B$ of $h>q$ classes each, every class of mass $c=1/(2h)$ with complete joins advancing one. Introduce a cost-two step from $S\subseteq A_0$ to $T\subseteq B_0$, both of mass $\beta\in(0,c]$. For $R\ge2$ sample independent types and supply truncated shortest positive costs. Distinct labels of the same type have distance $\infty$ at this cutoff. The cost-two step goes only one way. Thus all cycles stay within a system and the decoration rules hold. All typical degrees have density $c$.

The largest possible floor is **exactly $\beta$**. For $x\in S,y\in T$ a rectangle through $(x,y)$ in $H_2$ has row set in $S\cup B_{-1}\cup B_{-2}$ and column set in $T\cup A_1\cup A_2$. There is no $B$ to $A$ entry. Therefore the rows lie in $S$ or the columns lie in $T$. Sample proportions converge in probability by the variance bound for independent indicators, so (19) forbids any larger floor. Realize the types with rounded class sizes and one relay $S\to z\to T$. This achieves $\beta$ and exactly the required old distances. Countably many disjoint matched shortcuts $S_j\times T_j$ with equal positive side masses $\beta_j\downarrow0$ and $\sum_j\beta_j\le c$ forbid every positive floor by applying the same argument at any fixed $j$. They remain realizable at floor zero by §7.1.

At $\beta=c$ the one-relay graphs are uniformly near-regular. For $R\ge3$ **no Eulerian approximants with a positive semidegree floor** exist. In particular no exactly regular approximants exist, since their degree density would have to tend to $c$ by the one-arc density.

**Proof of the obstruction.** Any approximants admit partitions $A',B'$ for which almost every vertex has at least $cn/2$ own-side successors and predecessors, $H_3(B',A')$ has $o(n^2)$ entries and $H_2(A',B')$ has at least $(c^2-o(1))n^2$ entries. To justify the partition, condition on $2h$ distinct ordered anchors with the decoration of one full labeled copy of the two cycles including its unique cross two-cell. This event has positive limit probability. In the type law the two directed cycles must each occupy an entire cyclic system, and the cross two-cell fixes which system and phase is which. Classify each other vertex by the unique anchor sending to it, assigning failures arbitrarily and including the anchors in their classes. In the limiting conditional law there are no failures, the class masses are $c$, the adjacency between additional vertices agrees with the complete joins, reverse three-cells are absent and the designated forward two-cells present. One and two additional draws give convergence of the conditional expected failure and pair-error proportions to zero and mean square class-size errors to zero. Choose anchors with sum of these nonnegative errors tending to zero. The adjacency errors imply the asserted typical degrees by summation.

Suppose a floor $\delta n$ holds eventually, $\delta>0$. Take $0<\zeta<\min(c,\delta)/4$. Let $X$ consist of vertices with at least $\zeta n$ successors in $A'$, $Y$ those with at least $\zeta n$ predecessors in $B'$. The adjacency approximation gives $X=A'+o(n)$, $Y=B'+o(n)$ in symmetric difference. They are disjoint and no arc goes from $Y$ to $X$, since either violation gives at least $\zeta^2 n^2$ reverse cells at radius two or three. Each vertex outside both receives at least $(\delta-\zeta-o(1))n$ arcs from $X$ and sends at most $(\zeta+o(1))n$ there. Balance across the cut $X$ forces no remaining vertices and no $X\to Y$ arcs. This contradicts the forward two-cell count. $\square$

### 7.3 [PROVED] A sufficient condition for exact regularity

Here is a general way to trim the construction when the ordinary joins have enough edges across nearly balanced cuts. Suppose $\alpha>0$ and the near-regular templates in §7.1 can be chosen with a fixed $0<\kappa<1$ such that their label-one matrices satisfy
$$
 e(U,V)\ge\kappa m^2
 \quad\text{if}\quad |U|,|V|\ge\alpha m/8,\quad
 \big||U|+|V|-m\big|\le\kappa m . \tag{20}
$$
Then there are exactly regular QFree$(q)$ approximants with degree divided by order tending to $\alpha$.

**Proof.** In the constructed $n$-vertex graph the same estimate holds with thresholds $\alpha n/4$, $\kappa n/2$ and lower bound $\kappa n^2/2$ for large $m$. Indeed discard $o(n)$ relays and independently pick a uniform twin per class on each side. The two selected subset sizes have expectations equal to the old subset sizes divided by $k$ and variances at most $m$. Thus (20) applies with probability tending to one uniformly over these cuts. The expected template edge count is the old rectangle edge count divided by $k^2$.

Protect a subgraph $F$ consisting of each chain with all first edges from its designated source class and last edges to its designated target class. Its maximum in- or outdegree is $o(n)$ by the bounds $k$ on endpoint joins and $p$ on old incidences. Choose $\epsilon=o(1)$, $\epsilon\ge1/n$, so all graph degrees lie in $(\alpha\pm\epsilon)n$ (allow endpoints) and protected degrees are at most $\epsilon n$. Put $d=\lfloor(\alpha-\sqrt\epsilon)n\rfloor$. A $d$-regular subgraph containing $F$ exists iff for every row set $U$ and column set $V$,
$$
 e_G(U,V)\ \ge\ d t+e_F(U^c,V^c),\qquad t=|U|+|V|-n . \tag{21}
$$
Indeed send the remaining row demands $d-d_F^+$ through the unit unprotected arcs to the remaining column demands $d-d_F^-$. These demands are nonnegative for large $n$. Taking source-side rows $U$ and source-side columns $V^c$ gives (21) by subtracting the total demand from cut capacity. Starting with zero flow, augment one unit on any residual source-to-sink path (including reverse arcs for used flow). If none exists, the reachable set has all exits saturated and all entries zero, so the current value equals this cut. This proves integral sufficiency as well as necessity.

For $t\ge\kappa n/8$, sum degrees on $U$ and subtract the possible entries into $V^c$ to get $e_G(U,V)\ge\alpha nt-2\epsilon n^2$, sufficient since $e_F\le\epsilon n^2$. For $t\le-\kappa n/8$ the right side is nonpositive eventually. In between, the transferred expansion suffices for $|U|,|V|\ge\alpha n/4$ since $d\le n$. If $l=|U|<\alpha n/4$ put $s=|V^c|$. The left side minus the right is at least
$$
 ((\alpha-\epsilon)n-d)l+(d-l-\epsilon n)s\ge0
$$
by at most $ls$ exits to $V^c$ and at most $\epsilon ns$ protected entries there. Transpose for small $V$. Trimming deletes $o(n^2)$ arcs. All finite old labels of length at least two survive by their protected chains. Only deleted direct pairs can change among old classes, and deletion cannot create a short cycle. This proves convergence. $\square$

### 7.4 [PROVED] Explicit exactly regular laws with invisible witnesses

For $2\le R\le q$ fix a finite nonempty set $J$ of distinct integers at least three, $p=|J|$, $h>q\max J$. Take $h$ cyclic classes of size $a>2p$. From each complete join to the next class delete $p$ disjoint perfect matchings (use cyclic shifts). For each $i$ and $j\in J$ add one relay taking every vertex of class $i$ to every vertex of class $i+j$. Every old vertex loses and gains $p$ in each direction, and each relay has both degrees $a$. Thus the order is $h(a+p)$ and the graph is exactly $a$-regular. Every cycle visits old vertices. After contraction each step advances by $1$ or $j$, so a walk closing in at most $q$ steps cannot make a full turn.

The limiting distances are the truncated shortest positive costs (again $\infty$ within a class) with advance one costing one and each $j$ costing two. Every two ordinary consecutive joins connect all endpoint pairs since $a>2p$, and longer ordinary runs do too by induction. A single ordinary join next to a relay can choose a free intermediate endpoint. Consequently only deleted direct pairs might lose their prescribed distance. They have vanishing density. The ordinary limiting adjacency has only advance one, while the supplied two-ball contains every advance $j$. Each such two-cell has precisely one middle vertex. Its miss probability on $b$ iid uniform draws is $(1-1/[h(a+p)])^b$. The two iterated limits in §6.3 differ by $p/h$ at radius two.

For an example meeting (20) as well, take $h>3q$ equal classes with ordinary advances one and two, and add one relay at phase 3 taking classes 0 and 1 to classes 5 and 6. All jumps are at most three, so there is no short return. The relay has both degree densities tending to $2/h$ like ordinary vertices. The supplied two-cell from 0 to 6 is hidden. Near-regular templates are obtained by taking growing equal classes, recording the ambient distances and omitting the relay. Traces of the actual neighborhoods give (19) with errors at most one. To see (20), if no fixed $\kappa$ worked along the growing templates, pass to limiting row and column fractions $x_i,y_i$ in the classes for cuts with vanishing rectangle density, both sides bounded below and $\sum_i(x_i+y_i)=h$. Each support edge has $x_i y_j=0$, hence $x_i+y_j\le1$. Summing over the two-regular bipartite support forces equality on every edge. The fractions on each edge are therefore zero and one. The bipartite support is connected since consecutive tails share a head, forcing one side empty, a contradiction.

## 8. From missed flags to signed transport and nonlinear scores

Use a probability vector $w$ (all objectives scale quadratically for unnormalized weights). Use zero diagonal balls in this section. For integers $q\ge3$, $1\le r<q$, $s=q-r$, take the normalized symmetric part of the complementary pencil and the skew part
$$
 E=\frac{q\operatorname{sym}A-\operatorname{sym}H_r-\operatorname{sym}H_s}{q-2},
 \quad U=A-A^\top,\quad \operatorname{sym}M=(M+M^\top)/2 .
$$
For loopless digraphs $|E_{ij}|,|U_{ij}|\le1$. Indeed in each direction the unsymmetrized numerator is $q-2$ on arcs and between $-2$ and zero elsewhere, with at most one negative unit for $q=3$. Set $g_i=(a_i,b_i)=w_i((Uw)_i,(Ew)_i)$, $h=\sum b_i$, $\psi(\phi)=1+\phi^2/4$,
$$
 D_\phi=\psi(\phi)h-\sum_i|a_i+\phi b_i|,\qquad
 \Delta_W=\max(0,\sup_{\phi\in W}D_\phi).
$$
Use $W=[-2,2]$ or any nonempty closed subset, including $2\sqrt{1-4/q}\le|\phi|\le2$ for $q\ge4$. These are error results, with no assumption on the truth of a universal parabolic inequality.

### 8.1 [PROVED] The simultaneous value and sharp changes

For $h>0$ sort the distinct knots $\{-2,2\}\cup\{a_i/b_i:b_i\ne0,\ |a_i/b_i|\le2\}$. Give knot $z_j$ mass $p_j$ equal to the sum of lengths of adjacent intervals divided by eight. The full $\Delta$ is exactly the minimum $\sum_j|e_j|$ with
$$
 h p_j(z_j,1)=\sum_i c_{ij}g_i+(e_j,0),\qquad \sum_j|c_{ij}|\le1. \tag{22}
$$
For $h\le0$ the test cost is zero, with no positive target required.

The pencil in the notation used here is $M^{(q,r)}(\lambda)=(q-2)E+\lambda U$. For $0<\phi<2$, $\lambda=(q-2)/\phi$ and $s_\phi=(2+\phi)/(2-\phi)$, put $S_\pm=\sum_i w_i[\pm(M^{(q,r)}(\lambda)w)_i]_+$. Then
$$
 S_+-s_\phi^2 S_-=\tfrac12(s_\phi^2-1)\lambda D_\phi.
$$
Indeed $S_+-S_-=\lambda\phi h$, $S_++S_-=\lambda\sum_i|a_i+\phi b_i|$, and $\phi(s_\phi^2+1)/(s_\phi^2-1)=\psi(\phi)$. Thus every bound on $D_\phi$ also bounds the clipped excess after this explicit rescaling. Negative angles use the reversed digraph by transposition of all ball masks.

**Proof of (22).** A uniform point on $[-2,2]$ rounded to adjacent knots with barycentric probabilities has these masses. The expected absolute displacement from each knot is unchanged by linearity between knots, equal by integration to $\psi(z_j)$. Adding a horizontal generator $(d,0)$ gives exactly a total budget $d$ for the $e_j$. Feasibility implies that the sum of absolute evaluations of targets under any linear functional is bounded by the corresponding sum on generators, by the triangle inequality. For functionals $(1,\phi)$ these inequalities are piecewise linear with breaks at negative knots. Outside $[-2,2]$ the target sum is $h|\phi|$ and summing before taking absolute values suffices since $\sum a_i=0$. For vertical tests use $h\le\sum|b_i|$. At negative knots the condition is $D_\phi\le d$, also sufficient throughout for the original parabolic tests by convexity between knots when $h>0$.

To see that absolute tests suffice, if the target array is outside the compact convex set of outputs, its difference from its nearest point strictly separates it by differentiation along segments. For separating vectors $v_j$, the support value on outputs is $\sum_g N(g)$ over generators, $N(g)=\max_j|v_j\cdot g|$. This is the support function of a centrally symmetric planar polygon. It is a sum of absolute linear functionals. Indeed take one edge vector from each opposite pair in cyclic order and add their centered segments with endpoints plus and minus half those vectors. As the supporting normal rotates, the maximizing endpoints switch in edge order, giving the same oriented boundary edges and center as the polygon. A point or segment is immediate. Summing the absolute tests gives $\sum_j v_j\cdot y_j\le\sum_jN(y_j)\le\sum_gN(g)$ for targets $y_j$, a contradiction. This proves (22).

Replace ambient balls by smaller masks containing adjacency. Put $m_k=\sum w_iw_j(H_k-\widehat H_k)_{ij}$ and $d=(m_r+m_s)/(q-2)$. Then
$$
 (1-|\phi|/2)^2 d\le \widehat D_\phi-D_\phi
 \le(1+|\phi|/2)^2 d . \tag{23}
$$
Indeed each $b_i$ increases, their increases sum to $d$, and absolute sums change by at most $|\phi|d$. Thus the increase of any $\Delta_W$ is between zero and $4d$. The statement controls the optimum cost even if the knots move. It does not bound the displacement of a chosen optimizer.

### 8.2 [PROVED] Huber-Tilt with inherited or witness-dependent marks

Let $T$ be a tournament, $0\le X\le T$ with mark sum at most one on each cyclic triangle. For $H_c(z)=\max_{|v|\le1}(cvz-c^2v^2/2)$, the functional of Extension 2 is
$$
 \Psi=2w^\top Xw+\|w\|_2^2/2-\sum_i H_{w_i}(((X-X^\top)w)_i)
 =\sum_i w_i F((Xw)_i,(X^\top w)_i,w_i),
$$
$$
 F(p,q,c)=\min_{|v|\le1}[(1-v)p+(1+v)q+(1+v^2)c/2]. \tag{24}
$$
This follows by collecting terms, including $c=0$. The minimizer for $c>0$ clips $(p-q)/c$ to $[-1,1]$. Thus $F$ is nondecreasing in $p,q$, positively homogeneous and 3-Lipschitz in the maximum norm. On probability inputs it lies in $[0,1]$ by $v=0$ and oriented support.

For $0\le X'\le X$,
$$
 0\le\Psi(X,w)-\Psi(X',w)\le4\sum_{ij}w_iw_j(X-X')_{ij}. \tag{25}
$$
The coefficients of the first two variables lie in $[0,2]$. Thus masking proposed marks by a reachability flag costs at most four times its missing mass. Truncation preserves the triangle constraints. The same estimate holds for the maximum over feasible marks with prescribed allowed support, by truncating an optimizer. Plain inherited marks need no reachability hypothesis. In (25) the witness graph may be separate from the host.

### 8.3 [PROVED] Explicit sample theorem, including atomic weights

Draw $m\ge1$ roots iid from $\nu$ dominating $w$ and independently $b\ge0$ auxiliary vertices from any design. Use the graph induced on their union. Collapse repeated roots to the same label, with weight
$$
 \mu_i=\frac1m\sum_{\ell=1}^m \rho_i[Y_\ell=i],\qquad
 \rho_i=w_i/\nu_i,\quad Z=\sum_i\mu_i,\quad v=\mu/Z .
$$
Use ratio zero where both vanish and any probability on the sampled roots if $Z=0$. Auxiliary-only vertices have weight zero. Set
$$
 D=\sum_{\nu_i>0}w_i^2/\nu_i,\qquad x=\sqrt{D/m},\qquad
 A(B,L,d,K)=B(2x+x^2)+(B+4K)x+L(\sqrt d\,x+2x^2).
$$
Here $1\le D\le\max\rho_i$, $D=1$ for $\nu=w$, and $D=n\sum w_i^2\le n\|w\|_\infty$ for uniform draws by direct summation and Cauchy–Schwarz. Take $\Omega_k$ from §5 with weights $\omega=w\otimes w$ and only the auxiliary sample for witnesses. Then
$$
 \boxed{\begin{aligned}
 \mathbb E\sup_{|\phi|\le2}|\widehat D_\phi(v)-D_\phi(w)|
     &\le 2A(5,5,2,2)+4(\Omega_r+\Omega_s)/(q-2),\\
 \mathbb E|\widehat\Psi(v)-\Psi(w)|
     &\le 2A(1,3,3,0)+4\Omega_k .
 \end{aligned}} \tag{26}
$$
The second line uses fixed proposed marks gated by $H_k$. For inherited marks use just $A(1,3,3,0)$. The first bound applies unchanged to every $\Delta_W$ simultaneously. For a random error bounded in expectation by $B_0$, the probability of exceeding $B_0/\delta$ is at most $\delta$ by integration, for $0<\delta<1$. A single iid sample can be split into the two groups, retaining all vertices as potential witnesses. For fixed original weights with only witness subsampling, (23) and (25) give just the $\Omega$ terms. They apply also to deterministic intrinsic replacements with actual missing masses.

**Proof.** Consider $T_\phi(u)=\sum_i u_i f_\phi(((M_j u)_i)_{j=1}^d)$ with fixed matrices bounded entrywise by one, $f$ positively homogeneous of degree one, $L$-Lipschitz in maximum norm, bounded by $B$ on probability inputs, and piecewise smooth in $\phi$ with derivative bounded there by $K$ and continuous across breaks. We show the expected uniform error from $w$ to $v$ is at most $A$.

First $\mathbb E Z=1$, $\operatorname{Var}Z=(D-1)/m$. Normalization costs at most $B\mathbb E|Z^2-1|\le B(2x+x^2)$ by homogeneity, also on $Z=0$. In the change from $w$ to $\mu$, vary the outer weights first. A fixed bounded row test of size $B$ has expected absolute error at most $Bx$ by independence and the second moment of its importance-weighted draw. Evaluate at $-2$ and integrate the absolute error for the derivatives over length four to get $(B+4K)x$. There are only finitely many rows and the piecewise formulas here are absolutely continuous.

For the inner weights bound the error by $L\sum_i\mu_i\max_j|(M_j(\mu-w))_i|$. Condition the first draw on $i$ and use symmetry of the draws, producing outer weight $w_i$. The other $m-1$ centered draws divided by $m$ have expected maximum at most $\sqrt d\,x$ by summing variances. The self term contributes at most $(\rho_i+1)/m$, whose average is $(D+1)/m\le2x^2$. This proves the lemma.

Apply it to $f_\phi(u,e)=\psi(\phi)e-|u+\phi e|$ with matrices $U,E$ and to (24) with $X,X^\top,I$. The displayed parameters follow by the triangle inequality. Conditional on the auxiliary sample, the ambient and the auxiliary-only masks (with each pair of endpoints freely supplied) are fixed. The induced masks on weighted roots lie between them. By monotonicity the error is bounded by the two sampling errors at the extremes plus their population difference. Apply (23) or (25) and average. Positive part and constrained supremum are nonexpansive in uniform norm. $\square$

For explicit weight concentration in $\Omega$, if a set $B$ of bad pairs has uniform mass $a=|B|/n^2$, its $w\otimes w$ mass is at most $\min(1,n^2\|w\|_\infty^2 a,n\sum_iw_i^2\sqrt a)$ by summation and Cauchy–Schwarz. Apply this to $L_r(x)$ of (15). With rowwise bad fractions bounded by $a$, one may instead use $n\|w\|_\infty a$ by summing a row first. All bounds hold simultaneously for deterministic masks and all weights obeying the cap. For random root estimation (26) is for a prescribed weight, also for a finite list by summing the bounds. It makes no uniform claim over weights chosen after seeing the sample.

## 9. Reoptimization and sharp failure families

### 9.1 [PROVED] Fractional marks can be reoptimized with a triangle price bound

Write $V(w)$ for the maximum of (24) over fractional tournament marks on an allowed mask, optionally supplied by $H_k$. In sums over allowed $ij$, take only tournament arcs in that mask. For this result sample roots on the positive support of $w$ with $\nu>0$ there. Omitted labels can be extended by zero marks since a triangle meeting them has at most one remaining marked edge. Write $\widehat V(v)$ for the reoptimized sample value. Use $\Omega_k=0$ for fixed support masks and put $A_H=A(1,3,3,0)$.

There are $|\theta_i|\le1$ and nonnegative cyclic-triangle prices $y_C$ for which, writing $c_i=(1+\theta_i^2)/2$, $d_{ij}=2+\theta_i-\theta_j$ and $a_{ij,l}=y_{\{i,j,l\}}/(w_iw_jw_l)$ on cyclic triples (zero elsewhere),
$$
 V(w)=\sum_i c_iw_i^2+\sum_C y_C+
 \sum_{ij\ {\rm allowed}} w_iw_j[d_{ij}-\sum_l a_{ij,l}w_l]_+ .
$$
Use any such optimal certificate and define
$\Gamma=\sum_{ij\ {\rm allowed}}w_iw_j(\sum_l a_{ij,l}^2w_l^2/\nu_l)^{1/2}$.
Then
$$
 \mathbb E|\widehat V(v)-V(w)|
 \le D/m+\Gamma/\sqrt m+6\sum_C y_C/m+2x+x^2+2(A_H+4\Omega_k). \tag{27}
$$

**Proof.** At an optimum $X_*$, use $\theta_i$ equal to the negative clipped minimizer in (24). Differentiation of the two quadratic/linear Huber pieces (equal slopes at the join) gives a supporting linear objective on arcs with coefficients $w_iw_j d_{ij}$. Moving toward any feasible point has nonpositive directional derivative, so $X_*$ maximizes this linear objective. Its coefficients are a nonnegative combination of the active inequality normals. Indeed a finitely generated cone is closed because each nonnegative representation can be reduced to independent generators by subtracting a dependence until some coefficient vanishes, and there are finitely many such independent cones. If the coefficient vector were outside, its difference from the closest cone point would have nonpositive pairing with every active normal and positive pairing with the vector. A sufficiently small move in that direction would improve the objective while preserving all inequalities. The multipliers on triangle constraints give $y_C$ and those on individual upper bounds are the positive residuals after subtracting triangle prices (lower bounds account for negative residuals). Multiplying by the optimizer and using activity gives the displayed equality. Conversely any such linear test and nonnegative prices give an upper bound by summing the constraints.

For $\mu$ use the same $\theta$ and scale each price by $\prod_{i\in C}\mu_i/w_i$. This bounds the ambient sample optimum, hence the gated one. The diagonal expected increase is at most $D/m$. The expected price sum does not increase since distinct triple products acquire factor $(m)_3/m^3$. For $m\ge2$ condition the off-diagonal products on the first two draws $i,j$. Their prefactor is $(1-1/m)w_iw_j$ by distinctness. Neither contributes to the load on $ij$. The other draws give mean $(1-2/m)\sum_l a_{ij,l}w_l$ with standard deviation at most $(\sum_l a_{ij,l}^2 w_l^2/\nu_l)^{1/2}/\sqrt m$. Positive part is 1-Lipschitz, so the total excess is at most $\Gamma/\sqrt m+(6/m)\sum y_C$, counting each triangle at most three times. For $m=1$ off-diagonal products vanish. Normalization costs at most $2x+x^2$. This bounds the expected signed increase. Its negative part in expectation is at most $A_H+4\Omega_k$ by restricting $X_*$ to the auxiliary-only mask, applying the fixed-matrix lemma conditionally and (25). Adding twice that bound proves (27). $\square$

### 9.2 [PROVED] Which assumptions matter

The first four examples hold at fixed population weights with witness subsampling. Here $\nu$ denotes the auxiliary law. The last uses sampled roots.

* **Missing witnesses, small samples and biased designs.** Take complete joins $A\to Z\to B$ with total weights $1/2,0,1/2$. For $r,s\ge2$ the only nonzero weighted core interactions are $-1/(q-2)$ between $A,B$. Missing $Z$ has iid probability $(1-\nu(Z))^b$. On this event $D_\phi$ rises from $-(1+|\phi|/2)^2/[2(q-2)]$ to zero, equality in the upper bound of (23), since $Uw=0$ on the weighted support and all $b_i\le0$. A singleton $Z$ with uniform auxiliary sampling, equally sized endpoint classes and uniform weights within each class gives failure for $b=o(n)$ even with diffuse endpoint weights. A linear $Z$ still fails for bounded $b$ or a design missing it. Singleton $A,B$ padded by isolates have uniform bad mass $1/n^2$ but the same weighted error.
* **The other sharp constant.** For $r,s\ge2$ take bidirected cliques $A,B$ of size $l\ge2$ with uniform weight on their union and a single directed crossing $A\to z\to B$ through a zero-weight relay. On the weighted vertices $Uw=0$ and $(Ew)_i=(l-1)/(2l)-1/[2(q-2)]\ge0$. Missing the relay adds $1/[2(q-2)]$ to that row value. Thus the absolute sum increases by $|\phi|d$, attaining the lower side of (23).
* **Actual repair cost.** For unrestricted loopless digraphs use two disjoint bidirected cliques of equal size $l\ge2$, joined bidirectionally to one zero-weight relay. Give the cliques uniform total weight one. At $q=4,r=2$, $U=0$, so $\Delta=[h]_+$ by testing zero and using $\psi\le2$ together with $\sum|b_i|\ge|h|$ and $\psi-|\phi|\le1$. With zero diagonal masks $h=2w^\top Aw-w^\top H_2w$ goes from $-1/(2l)$ to $(l-1)/(2l)$ when the relay is missed. This example concerns general graphs, without a girth restriction.
* **Sharp Huber constant.** In a transitive host with consecutive blocks $L,A,B,R$ of weights $(3,1,1,3)/8$, propose all joins $L\to A,A\to B,B\to R$ only. Gate by a two-ball with direct outer joins and $A\to Z\to B$ through a zero-weight vertex (insert it in the host arbitrarily). Losing the middle join costs exactly $4w(A)w(B)$. Throughout the deletion the skew row on $A$ is at most $-2/8$ and on $B$ at least $2/8$, so both relevant coefficients in (24) are two.
* **Endpoint concentration alone.** A source of weight $1/2$ points to all $n-1$ leaves sharing the rest. No indirect witness is needed. $D_0=-1/4$, while uniform root draws with $m\to\infty$, $m=o(\sqrt n)$ miss the source and have no repetitions with probability tending to one by a union bound. The sampled value is zero. For the same weights and zero tournament marks, $\Psi=\sum w_i^2/2\to1/8$ while the sample gives $1/(2m)$. Sampling proportionally to $w$ removes this particular mismatch, as (26) predicts.

## 10. Scope and reproducibility

**[PROGRAM]** Characterize exact regularity without the expansion hypothesis (20). The one-way example shows that the local path tests alone cannot suffice. A second target is an optimal radius-dependent constant in (17) for interior sets arising from directed paths.

Run from the project root with Python 3.10 or newer.

~~~bash
python3 -B -W error research/dag_ch/astra_datg_v12_trackA/verify_trackA.py
~~~

The script checks finite instances independently of the proofs. It compares walk enumeration with matrix calculations, tests spectral bounds by rational positive semidefiniteness, enumerates sampled witnesses and checks constructions by recomputing distances. Its finite checks cannot establish the universal quantifiers or convergence claims. No Lean verification or conjecture closure is claimed.

| Part | What is checked independently |
|---|---|
| §§1–3 | Enumerated walk means versus pair sums, exact quotient projections and loads, finite and geometric spectra by rational inertia and nullities, directed routes and bipartite cut substitutions. Equation (7) is checked exactly at two finite times against resolvent moments. The additional asymptotic diagnostic requires relative error below $10^{-4}$ at $\epsilon=10^{-7}$ on the tested alternating rewards. |
| §4 | Reversed walk forms, implicit Riccati differentiation, skew bounds, binary probes, and score cancellation on path lists closed under reversal. |
| §§5–6 | All 4,096 loopless labeled four-vertex digraphs, a larger layered example, incidence and clique recovery, exact iid and subset sampling, fractional-cover vertices, second moments, optimized energies and the routed bound (18b). |
| §7 | Shortest-path traces and rebuilt chains, exhaustive small cuts versus integral augmentations, a protected regular factor, and cyclic multi-relay graphs checked by directed distance search. |
| §§8–9 | Primal signed budgets against knot tests, both equality sides of (23), rational and quadratic-irrational window probes, all ordered draws in a weighted example and an exactly optimized fractional triangle. |

All test arithmetic uses integers and rational numbers. Square-root lower rounding in upper-bound tests strengthens the check, with error below $10^{-12}$ per square root. The Poisson test encloses $e^{-1}$ between consecutive alternating partial sums. No floating-point eigenvalue threshold is used.
