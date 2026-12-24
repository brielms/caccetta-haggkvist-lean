# DATG v12 · What survives when a directed walk is observed only at its ends?

**A research architecture for finite directed graphs**

The central operation in DATG is to compose directed steps and then forget the intermediate vertices. The central question is **what can be recovered after that operation, and at what cost?**

Take two vertices $i,j$. An arc, a unique two-step detour, and ten thousand competing detours can all put the same one in a ball matrix. A determinant can lose the entire contribution of a family of detours by cancellation. A walk chosen at random can almost never see a detour which changes a positive fraction of the ball matrix. Each observation is useful. Each forgets something different.

My recommendation is to make the **family of walks with specified endpoints**, together with the allowed operations on its witnesses, the common starting point of DATG. Theorems about changing the observation should become first-class results. Here are five such constructions.

| Section | Object | Main result in this report |
|---|---|---|
| I | Covariance of a directed walk conditioned on its endpoints | Its small-parameter eigenvalue orders recover the radii at which independent path relations appear. Its long-time expansion separates drift, circulation and an alternating cycle space. |
| II | Inverse Markov channels and the gap complex | The coupling gives reciprocal singular values. A complementary compression of an explicit inverse represents the gap cohomology. On cycles, testing inverse positivity can require every potential level. |
| III | Hall and linear nullities at each order of a transfer matrix | Nested sets of endpoints compute the Hall profile. Large uniform blowups have the same normalized generic nullity with shared or independent coefficients. |
| IV | Dense limits decorated by bounded directed distances | A realization theorem characterizes all such limits, including exactly Eulerian approximants. A vanishing fraction of vertices can carry macroscopic reachability. |
| V | A simultaneous signed transport for the parabolic envelope | One finite transport replaces the continuum of tests. Its exact repair cost is the envelope deficit. Harmonic order certificates give a quantitative matching bound. |

**Status.** [PROVED] denotes a mathematical argument here, or a result explicitly attributed to a source. [CONJECTURE] denotes an unproved precise assertion. [PROGRAM] marks work to do. These are paper results. The [companion script](verify_datg_v12_prototypes.py) gives independent finite checks. No new Lean verification or CH closure is claimed. Novelty means proposed additions to this DATG program. I identify relevant precedents below and make no priority claim about the wider literature.

## 0. What the five generations have taught us

I used the [catalog](../../../LeanCH/DATG/CATALOG.md) and [ledger](../LEADS_LEDGER.md) as the historical indices, then checked definitions in the source. The workspace also contains [GeneralReductionsAndTransfer.lean](../../../LeanCH/DATG/GeneralReductionsAndTransfer.lean), including the marking and fragment statements described as in progress in the ledger. Its presence alone says nothing about its build status.

**Generation 1 discovered the value of keeping the two orientations of a calculation.** The row and column measures of a directed transfer need not coincide. The symmetric part controls accretivity, the skew part transports imbalance, and a trace records returns. These operations answer different questions. For example, on an oriented graph $\operatorname{tr} A^3$ counts rooted directed triangles, whereas $\langle A,A^2\rangle_F$ counts transitive triangles. The second is a collision between two *open* walks. Acyclic graphs can have many of those collisions while every positive trace vanishes. The numerical-range argument in [HodgeAndFredholm](../../../LeanCH/DATG/HodgeAndFredholm.lean) and the Eulerian application in [OAIAndMinimalCE](../../../LeanCH/DATG/OAIAndMinimalCE.lean) illustrate two distinct resources, analytic control and compatible combinatorial choices. D09–D16 warn against transferring signs between different classes of kernels.

**Generation 2 found a local condition for a global identity.** In [GapComplex](../../../LeanCH/DATG/GapComplex.lean) and [AllQTower](../../../LeanCH/DATG/AllQTower.lean), two ways of multiplying a variable block coincide after projection because the relevant diagonals of a four-step configuration are retained. Cohomology measures the remaining freedom. Separately, one inverse matrix has to satisfy *all* marginal and sign constraints of the coupling at once. The positive result is that one can encode this much compatibility exactly. The failure of projected cuts or a single averaged congruence to detect it is informative (W12–W18).

**Generation 3 separated growth of support from growth of multiplicity.** Composition gives a union of reachable sets. Addition of counts overcounts overlaps. The all-radius language, multiple roots and opposite orientations in [MultiRootBounds](../../../LeanCH/DATG/MultiRootBounds.lean) and [AllQPowerBall](../../../LeanCH/DATG/AllQPowerBall.lean) make those distinctions explicit. The [fragment theorem](../astra_c5_atoms_allq_pb_oai/report.md) quantifies a precise failure of local descent. For a minimum fragment, $e$ exits from the root and $t$ exterior vertices guarantee $ke-[(k-1)e-t]_+$ outside endpoints. Perfect internal growth can coexist with the full loss. One must track which exits, returns and internal gains occur at the same root.

**Generation 4 found a nonlinear observable that survives reversal.** In the pencil $E+cU$, $U^\top=-U$ disappears from every scalar quadratic evaluation. It survives in the *distribution* of signed row contributions. Clipping before summing sees this distribution. The interval-order argument constructs a harmonic function on intersections of intervals to make many row constraints compatible. This explains why a single ordering by a row score can fail (D46–D48) even on small inputs.

**Generation 5 separated capacity, independence and coherence of coefficients.** [BHall](../../../LeanCH/DATG/BHallAndDetuning.lean) counts available endpoint cells. A Sylvester derivative asks whether the same coefficients work wherever an arc recurs. A tournament host requires every marked two-path to agree with one common orientation. In the [seven-vertex example](../astra_c5_eulerian_qfree4_closure/report.md) independent local rectangles give semidegree sum 11, while coherent marks attain at most 7. The same report exhibits arbitrarily deep detuning at fixed surplus. Neither a local choice rule nor a fixed Taylor order captures all of that structure.

### The missing piece

DATG lacks a systematic **comparison theory for observations of the same walks**. Even the order in which information is discarded matters. Taking positive support before a dense limit can give a different answer from taking it afterwards. Taking the support of a derivative before identifying repeated coefficients can turn a kernel into a perfect matching. Compressing two transfer operators before multiplying can create curvature.

There are already directed theories of expansion, homology and graph limits. The opportunity here is to say precisely what they see in common. A Cheeger-type question should compare a *specified operator* with a *specified family of tests*, including the cost of restricting potentials to cuts. A Hodge question should ask which paths are identified, at which radius, and with what weights. A flag should specify whether outside witnesses count. A polynomial method should record which occurrences of a variable must agree. An entropy method should identify the information lost in the interior conditional on both ends. These distinctions lead to the results below.

### [PROVED] The common calculation

Let $\mathcal W$ be a finite set of walks, possibly in a layered graph, with endpoint map $e$, weights $m_w>0$ and vector features $f_w$. Define

$$
 Z_b(u)=\sum_{e(w)=b}m_w e^{\langle u,f_w\rangle},\qquad
 z_b=Z_b(0),\qquad J_{b,:}=\nabla Z_b(0)^\top .
$$

Omit empty fibers. With $G=\sum_w m_w f_w f_w^\top$ the exact identity is

$$
 \boxed{\quad G=J^\top\operatorname{diag}(z)^{-1}J+
       \underbrace{\sum_b z_b\,\nabla^2\log Z_b(0)}_{\mathcal C}.\quad} \tag{0.1}
$$

Indeed the two summands are the second moment of the conditional mean and the mean conditional covariance, without normalizing the total mass. Refining the observation increases the first form in positive semidefinite order. The increment is the weighted covariance of the refined means inside each coarse cell, by applying the same identity to those means. Two successive refinements therefore give additive increments. This is standard conditional variance, related to the [missing information identity](https://rss.onlinelibrary.wiley.com/doi/10.1111/j.2517-6161.1982.tb01203.x). The graph theory enters through the features, the fibers and their composition.

For concatenation at a specified time, $Z^{12}_{ij}=\sum_k Z^1_{ik}Z^2_{kj}$ when weights multiply and features add. In the Boolean version, multiplication and addition become AND and OR. Keeping the middle vertex is the refinement just discussed. Differentiating before forgetting gives a product rule. Sections I–III use all three operations. Section IV asks which Boolean observations persist under sampling. Section V takes signed row sums after the Boolean observation. This is a common construction, with no assertion that the outputs determine one another.

**[PROVED] An entropy interpretation.** Normalize $m_w e^{s\langle u,f_w\rangle}$ to a probability $\mathbb P_s$ and write $e_\#\mathbb P_s$ for its endpoint law. With $Z=\sum_w m_w$, the chain rule for relative entropy gives
$$
 D_{\rm KL}(\mathbb P_s\Vert\mathbb P_0)-
 D_{\rm KL}(e_\#\mathbb P_s\Vert e_\#\mathbb P_0)
 =\frac{s^2}{2Z}u^\top\mathcal C u+O(s^3).
$$
Indeed factor the probability ratio into the endpoint ratio and the conditional ratio. Within a fiber put $l_b(s)=\log Z_b(su)$. The conditional divergence is $s l_b'(s)-l_b(s)+l_b(0)$, whose quadratic coefficient is $l_b''(0)/2$. Average with endpoint probabilities $z_b/Z+O(s)$. This locates exactly the local information loss behind a data-processing argument. Its nonnegativity alone supplies no growth inequality.

## I. The covariance of parallel walks

Fix a finite irreducible row-stochastic $P$, stationary row $\pi$, support $A$ with $m$ arcs and $n$ vertices. Periodicity is allowed. Start at $\pi$, independently stop after $N$ steps with $\Pr(N=k)=(1-t)t^k$, $0<t<1$, and observe only $(X_0,X_N)$. Include the empty walk. Let $c(w)\in\mathbb R^A$ count traversals of each arc. Define the form

$$
 \mathcal C_t(f)=\mathbb E\operatorname{Var}
       \big(\langle f,c(w)\rangle\mid X_0,X_N\big).
$$

Write $\epsilon=1-t$, $R_t=(I-tP)^{-1}$ and $K_t=\epsilon R_t$. In (0.1) the generating matrix is $\epsilon(I-t(P_{ij}e^{u_{ij}})_{ij})^{-1}$ with the start weights $\pi_i$ applied to rows. The series and its first two derivatives converge near zero by geometric domination. In the [positive-axis Fredholm notation](../neon_fredholm/neon_fredholm_round10_report.md), if $M=aP$ with $a>0$, $t=aR$ and $M_R=M(I-RM)^{-1}$, then $K_t=(1-t)(I+R M_R)$. The plus-sign accretivity theorem for $I+z\widetilde M$ has different hypotheses and a different sign.

### I.1 [PROVED] The radii of path relations are spectral orders

Let $F_k$ span all $c(w)-c(v)$ for walks with identical ordered endpoints and lengths at most $k$, $F_0=0$. Lengths can differ. Let $\partial$ send an arc to head minus tail. Then

$$
 F_k\subseteq\ker\partial,\qquad
 F_{1+\min(\mathrm{rad}^+,\mathrm{rad}^-)}=\ker\partial,\qquad
 \ker\mathcal C_t=\operatorname{im}\partial^\top .
$$

Here the two radii minimize the maximum distance from or to a root. Exactly $\dim F_k-\dim F_{k-1}$ eigenvalues of the covariance matrix in the ordinary arc basis have order $\Theta(t^k)$ as $t\downarrow0$. All other modes after the final nonzero band are identically zero.

**Proof.** Parallel differences have zero boundary. Choose shortest routes from an out-center $o$. If an arc reward annihilates the indicated $F_k$, compare the chosen route to $j$ with the route to $i$ followed by $ij$. Their sums agree, so $f_{ij}=h_j-h_i$ for the chosen route sums $h$. Routes to an in-center work by prepending. Every walk has positive probability, so vanishing conditional variance is precisely constancy on each fiber. This proves all the space identities.

For the orders, choose a shortest reference $v_{ij}$ for each pair, of length $d_{ij}$, with $d_{ii}=0$. Write $p_w$ for the product of transition probabilities. In the quadratic form, the contribution of $(i,j)$ is

$$
 \frac{\pi_i(1-t)}{2\sum_{u:i\to j}p_u t^{|u|}}
 \sum_{w,v:i\to j}p_wp_v t^{|w|+|v|}
       \langle f,c(w)-c(v)\rangle^2. \tag{1.1}
$$

On $F_{k-1}^{\perp}$ terms with both lengths below $k$ vanish. The denominator has order $t^{d_{ij}}$, so every remaining exponent is at least $k$. Equivalently, upper bound variance by squared error about the reference. The sum over lengths $\ell\ge k$ is bounded by $4\|f\|^2\sum_{\ell\ge k}\ell^2 t^\ell=O(t^k)\|f\|^2$. Conversely, retain all comparisons of walks of length at most $k$ with their references. Each has coefficient at least a positive constant times $t^k$ for small $t$. These finitely many differences span $F_k$, so their Gram form is coercive on $F_k$. The two min–max bounds give the multiplicities. $\square$

This filtration has a topological precedent. Identifying parallel paths of lengths at most $k$ is the groupoid presentation in [Di, Ivanov, Mukoseev and Zhang](https://arxiv.org/abs/2305.15683). Passing to real abelian cycle classes gives $\ker\partial/F_k$. For an implementation, attach a 2-cell along each walk followed by the formal inverse of its parallel mate. The real cellular boundary columns in degree two are precisely the generating differences of $F_k$. The extra datum here is a weighted operator whose eigenvalue scales recover the relation ranks. This is a different complex from the DATG gap complex. On $C_n$ the only band is at $n$. For the purely combinatorial filtration $F_k$, which also makes sense without irreducibility, a transitive triangle already creates a relation at 2. A directed triangle alone first creates one at 3. A diamond also gives a band at 2, so the exponent by itself does not identify a motif. This is one response to [D38](../carbon_wave9_new_primitives/report.md).

### I.2 [PROVED] The long-time expansion and its invisible subspace

For an arc reward $f$ let $\mu=\sum\pi_iP_{ij}f_{ij}$, $g_i=\sum_jP_{ij} f_{ij}-\mu$. Solve $(I-P)h=g$ with $\pi h=0$ and put

$$
 r_{ij}=f_{ij}-\mu+h_j-h_i,\quad B=P\odot r,\quad
 L=\mathbf1\pi,\quad S=(I-P+L)^{-1}-L .
$$

Then $B\mathbf1=0$. Write $\|r\|_{\pi P}^2=\sum\pi_iP_{ij}r_{ij}^2$ and $\|T\|_{\mathrm{HS}(\pi)}^2=\sum_{ij}\pi_i T_{ij}^2/\pi_j$. For fixed $P,f$, as $\epsilon\downarrow0$,

$$
 \boxed{\mathcal C_t(f)=\frac{t\mu^2}{\epsilon^2}
 +\frac{t}{\epsilon}\|r\|_{\pi P}^2
 -\mu^2\|S\|_{\mathrm{HS}(\pi)}^2
 -\sum_j\frac{(\pi BS)_j^2}{\pi_j}+O(\epsilon).} \tag{1.2}
$$

If $\mu=0$ and $\pi B=0$, the finer law is

$$
 \mathcal C_t(f)=\frac{t}{\epsilon}\|r\|_{\pi P}^2
          -\epsilon^2\|SBS\|_{\mathrm{HS}(\pi)}^2+O(\epsilon^3). \tag{1.3}
$$

**Proof.** Irreducibility makes $I-P$ invertible on the centered subspace. The potential changes the sum by an observed endpoint difference. Work with $\mu+r$. For deterministic length the $r$ increments are martingale differences of stationary second moment $\|r\|_{\pi P}^2$. Conditioning first on the independent length gives the first two terms in (1.2) as the exact total variance.

Put $S_t=R_t-L/\epsilon=S+O(\epsilon)$ by restriction to the centered subspace. The matrix of centered first moments at each terminal state given each start, *before* division by $K_t$, is
$$
 U_t=\epsilon t R_t(\mu P+B)R_t-\mu t R_t
     =-\mu t S_t+tLBS_t+\epsilon tS_t(\mu P+B)S_t .
$$
The first equality marks one step in the resolvent series. The second uses $BL=0$, $PL=LP=L$. Subtract $\sum_{ij}\pi_i(U_t)_{ij}^2/(K_t)_{ij}$ from the total variance. Now $K_t=L+\epsilon S_t$ and $\pi S=0$ kills the limiting cross term. If also $\mu=0$ and $\pi B=0$, only $\epsilon tS_tBS_t$ remains. This proves both formulas. $\square$

**[PROVED] What disappears at order one.** For mean-zero rewards in this row-centered gauge the order-one loss vanishes exactly when $\pi B=0$, since $\pi B$ sums to zero and $S$ is invertible there. The matrix $\operatorname{diag}(\pi)B$ then has zero row and column sums. On the bipartite graph of tails and heads with one edge per arc, this is its alternating cycle space. Its dimension is $m-2n+c$ for $c$ connected components, by the incidence rank formula. The $\epsilon^2$ coefficient of the subtracted loss is strictly positive for $B\ne0$, since $(I-P)SBS(I-P)=B$. Thus the long-time observation distinguishes circulation on the original graph from cancellation on its bipartite support. No diagonalizability, reversibility or one-walk entropy lower bound was used.


**[PROVED] A limitation under reversal.** If $P^\leftarrow_{ji}=\pi_iP_{ij}/\pi_j$, each reversed stationary path has exactly the original probability by telescoping. Interchange the endpoints and reverse the arc coordinates. The covariance forms are then identical. In particular their unordered spectra cannot distinguish a chain from its stationary reversal. To retain orientation one must keep the two endpoint labels and, for example, compare the two orders of composition against the same external input and output measures. Section II keeps those spaces separate.

## II. Reciprocal channels and the gap complex

Let $A$ now denote the zero-one adjacency matrix of a finite oriented graph, with rows pointing to successors. Write $J=\mathbf1\mathbf1^\top$, $B_q=I+qA$, $q>0$. Assume

$$
 (B_q-J)\Pi=\Pi(B_q-J)=\delta I,\qquad
 \Pi\ge0,\quad x=\Pi\mathbf1>0,\quad p=\Pi^\top\mathbf1>0,\quad
 \mathbf1^\top x=1,\quad \delta\ne0,\quad 1+\delta>0.
$$

These are explicit hypotheses. The right equalizer is called $x$ here. Compare `minimal_weighted_allQ_CE_exists_nonneg_coupling` and `coupling_cone_congruence_allQ` in [AllQTower](../../../LeanCH/DATG/AllQTower.lean). The former requires minimality and equalizer data. No such counterexample is posited here. The algebra also works on examples with $\delta<0$.

### II.1 [PROVED] Reciprocal singular values and a paired cut inequality

Let $D_x=\operatorname{diag}x$ and set

$$
 P=B_q D_x/(1+\delta),\quad Q=D_x^{-1}\Pi,\quad
 \rho=\delta/(1+\delta),\quad L_u=\mathbf1u^\top .
$$

These are stochastic channels with $p^\top P=x^\top$, $x^\top Q=p^\top$. Multiplication gives
$$
 PQ=\rho I+(1-\rho)L_p,\qquad QP=\rho I+(1-\rho)L_x. \tag{2.1}
$$
Indeed $B_qx=(1+\delta)\mathbf1$ and $B_q^\top p=(1+\delta)\mathbf1$ by taking sums. Use $J\Pi=\mathbf1 p^\top$ and $\Pi J=x\mathbf1^\top$ for the products. For negative $\rho$ this formula is an affine identity, with no probabilistic mixture interpretation assumed.

As operators on functions, $P:X=L^2(x)\to Y=L^2(p)$ and $Q:Y\to X$ are contractions by Jensen. On centered functions $Q=\rho P^{-1}$. Hence the two reversible channels $C=P^*P$ and $D=QQ^*$ on $X$ satisfy
$$
 CD=DC=\rho^2 I+(1-\rho^2)L_x,\qquad
 (\lambda_C,\lambda_D)=(\lambda,\rho^2/\lambda),\quad
 \rho^2\le\lambda\le1
$$
on a common centered eigenbasis. For a nontrivial cut $S$ let
$\phi_C=\sum_{i\in S,j\notin S}x_i C_{ij}/(x(S)x(S^c))$ and similarly for $D$. Then
$$
 \phi_C+\phi_D\ge1-\rho^2,\qquad
 (1-\phi_C)(1-\phi_D)\ge\rho^2 . \tag{2.2}
$$
Use the centered indicator. Its two Rayleigh quotients are $1-\phi_C,1-\phi_D$. The sum bound follows from $(1-\lambda)(1-\rho^2/\lambda)\ge0$ and the product bound from Cauchy–Schwarz. Product equality means that the centered indicator occupies a single eigenspace of $C$.

### II.2 [PROVED] An exact limit on what cuts can certify

For *any* invertible stochastic $P$ carrying a positive law $p$ to $x>0$, put $Q_r=rP^{-1}+(1-r)L_p$. At $r=\rho$ this recovers the channel above. For arbitrary $r$,
$$
 Q_r\ge0\quad\Longleftrightarrow\quad
 \max_i\{x^\top f+r(f_i-x^\top f)\}\le\max_i(Pf)_i
                   \quad\text{for all real }f . \tag{2.3}
$$
Indeed the left maximum is $\max_i(Q_r P f)_i$. Each row sums to one. A negative entry in column $j$ is detected by $Pf=-e_j$ when $n>1$.

**Every level can matter.** On the directed $n$-cycle, $n\ge3$, take $P=(I+qA)/(q+1)$ with $q>1$ and uniform laws. There exists $0<r<1$ for which *every potential with at most $n-1$ distinct values* passes (2.3), while an $n$-level potential fails. Indeed
$$
 P^{-1}=\frac{q+1}{1-(-q)^n}\sum_{j=0}^{n-1}(-q)^j A^j .
$$
Its circulant coefficients are all distinct with negative minimum $b$. At $r_*=(1-nb)^{-1}$, $Q_{r_*}$ has exactly one zero in each row. Equality for a nonconstant $f$ requires $Pf$ to attain its maximum at all but one index. Thus $f=c\mathbf1-uP^{-1}e_j$ with $u>0$, which uses all $n$ levels. Normalize $\min f=0,\max f=1$. The set with a repeated value is compact and has a strict uniform margin, retained just above $r_*$. Yet $Q_r$ then has a negative entry. This is a result about the variable inverse profile.

**The native parameter also separates tests.** Again on the directed cycle, for integer $q\ge2$, $n=q+2$, the uniform equalizers give $\delta=-1/n$, $\rho=-1/(q+1)$. Test the candidate inverse without presuming positivity. Subtract $\min f$ in (2.3). The test becomes
$$
 \sum_i f_i\le \max_i(f_i+q f_{i+1}).
$$
Every three-level potential passes. Two zeros suffice by bounding the sum by $q\max f$. With one zero and all other entries equal, two consecutive positives suffice. Otherwise write the positive levels as $a<b$, with $k$ occurrences of $b$. For $k=1$ the large entry either has a positive successor or a positive predecessor, giving at least $b+qa$. For $k\ge2$ some $b$ has a positive predecessor, giving $a+qb\ge(q+1-k)a+kb$. Yet
$$
 f=(0,q^2+q,q^2-1,\underbrace{q^2,\ldots,q^2}_{q-1})
$$
fails by $q-1$, by checking consecutive pairs. Even $\sigma_{\min}(P)\ge(q-1)/(q+1)$ holds by the reverse triangle inequality. This separates positivity from both low-level tests and a singular-value floor. It says nothing against two-level clipping for its own, different observable.

### II.3 [PROVED] Curvature and the complementary inverse for $H^1$

Let $G=J-I-A-A^\top$ be the ordered gap mask and $\pi_R$ restrict entries to a mask, extending by zero. In the scalar specialization of the library take arc input $Z$, two gap matrices $H,K$, and reverse-arc output. For a matrix $P$ supported on arcs and the diagonal define
$$
 d_0Z=(\pi_G PZ,-\pi_G ZP),\qquad
 d_1(H,K)=\pi_{A^\top}(HP+PK).
$$
Parentheses in $\pi_G PZ$ mean $\pi_G(PZ)$. The diagonal of $P$ is invisible in these restricted maps.

For $P=A$ the entry of $\Omega=d_1d_0$ at output $(r,s)$ and input $(i,j)$ is
$$
 \Omega_{rs,ij}=A_{ri}A_{js}(G_{rj}-G_{is}).
$$
Expand on one matrix unit. Nonzero entries come from $r\to i\to j\to s\to r$ with exactly one chord. Conversely each such square gives four entries, one per rotation. Thus $\|\Omega\|_F^2=4N$ where $N$ counts these directed squares up to rotation. The chord forms a transitive triangle on one side and a directed triangle on the other. The cochain condition for this specialization is precisely $N=0$. The same vanishing criterion holds for $P$ nonzero on every arc, by replacing the two outer $A$ factors by $P$.

Even when $\Omega\ne0$, the largest restricted input on which the arrows form a complex is $\ker\Omega$. Its middle dimension after taking cohomology is
$$
 2|G|-\operatorname{rank}d_0-\operatorname{rank}d_1+\operatorname{rank}\Omega ,
$$
since $\operatorname{im}d_0\cap\ker d_1$ has dimension $\operatorname{rank}d_0-\operatorname{rank}\Omega$. This is one extension to cyclic inputs. The full four-partite theorem permits different masks and block dimensions. If the two masks are denoted by $G_L,G_R$, the same entry expansion gives the scalar factor $G_L(r,j)-G_R(i,s)$ on a contributing square. The library's diagonal inclusion axiom makes both bits one. Equality of the bits is sufficient even if both are zero.

Now assume $\Omega=0$ and use the invertible $P$ of II.1. Give all matrix spaces their weighted Hilbert–Schmidt metrics. On the **full** spaces set
$$
 \mathcal S:\operatorname{End}(Y)\oplus\operatorname{End}(X)
       \longrightarrow\operatorname{Hom}(Y,X)\oplus\operatorname{Hom}(X,Y),
 \qquad
 \mathcal S(H,K)=(P^*H-KP^*,\,HP+PK).
$$
Let $M$ retain masks $(G,G)$ and $N$ retain $(A,A^\top)$. Masks are orthogonal coordinate projections in these metrics. With $\mathcal L_C Z=CZ+ZC$,
$$
 \mathcal S^*\mathcal S=\operatorname{diag}
       (\mathcal L_{PP^*},\mathcal L_{P^*P}),\qquad
 \boxed{\quad H^1\ \simeq\ \ker(\pi_N\mathcal S|_M)
        \ \simeq\ \ker(\pi_{M^\perp}\mathcal S^{-1}|_{N^\perp}).\quad} \tag{2.4}
$$
The off-diagonal blocks cancel on multiplication. The two Lyapunov operators are positive definite because $P$ is invertible. The first kernel is $\ker d_0^*\cap\ker d_1$, the unique orthogonal representatives of cohomology. The second is its image under $\mathcal S$, by taking the preimage of $N^\perp$ inside $M$.

Here the coupling reenters the inverse explicitly. For $C=P^*P$ take $W=QQ^*-(1-\rho^2)L_x=\rho^2 C^{-1}$, and for $C=PP^*$ use $Q^*Q$ and $L_p$. Then
$$
 \mathcal L_C^{-1}(Z)=\rho^{-2}\mathcal L_W^{-1}(WZW).
$$
Multiply the Lyapunov equation on both sides by $W$ to verify it. Together with $\mathcal S^{-1}=(\mathcal S^*\mathcal S)^{-1}\mathcal S^*$, this expresses the complementary test through the coupling's full singular data. The norm bound $\|\mathcal S^{-1}\|\le1/(\sqrt2|\rho|)$ concerns the full map. A projected map can still have a large kernel. The script's asymmetric five-vertex example has both nullities equal to four.

## III. A depth profile for Hall and Sylvester theory

Here is a literal meeting of I's information calculation with Gen 5. Form two successive layers with weights $I+X$ and $I+tY$, $X,Y$ positive on the arcs, zero elsewhere, $t>0$. The diagonal means stay. Omit the double stay. The observed cells are $H_2=\operatorname{supp}(A+A^2)$ on an oriented graph. Differentiate $(I+X+uP)(I+tY+uQ)$ at $u=0$ in independent additive arc directions. The second direction varies the entire second layer. This gives
$$
 F(t)(P,Q)=P(I+tY)+(I+X)Q. \tag{3.1}
$$

**[PROVED] Observability identity.** In (0.1) use as each walk's feature the coordinate vector of every moving step divided by that step's weight, summed over the two layers with separate coordinates. Then $J=F(t)$ exactly. Single-step walks make $G$ positive definite. Thus
$$
 G^{-1/2}\mathcal C G^{-1/2}
 =I-(\operatorname{diag}(z)^{-1/2}F G^{-1/2})^\top
       (\operatorname{diag}(z)^{-1/2}F G^{-1/2}).
$$
The multiplicity of eigenvalue **one** on the left is the Sylvester nullity. The kernel of covariance in I concerned eigenvalue **zero**. One extreme means the interior statistic is determined by the endpoints. The other means its conditional mean always vanishes. The distinction matters whenever rank is used to argue about information.

### III.1 [PROVED] Exact profiles

Let $F(t)$ be any $l$-by-$p$ matrix over $\mathbb K[[t]]$. Write $w_{ij}=\operatorname{ord}_t F_{ij}$, with $\infty$ for zero. Its $h$-jet $J_h$ is multiplication modulo $t^h$, in degrees $0,\ldots,h-1$. Define

* $d_h=ph-\operatorname{match}(\operatorname{supp}J_h)$, where $\operatorname{match}$ denotes maximum bipartite matching size,
* $\nu_h=ph-\operatorname{rank}_{\mathbb K} J_h$,
* $\lambda_j$ as the minimum total $w$ of a size-$j$ matching in $F$,
* $\delta_j$ as the minimum order of a size-$j$ minor of $F$.

Use zero for both empty costs and infinity for impossible sizes. Then
$$
 \boxed{d_h=\min_j((p-j)h+\lambda_j)\ \le\
       \nu_h=\min_j((p-j)h+\delta_j)=\sum_{i=1}^p\min(h,e_i).} \tag{3.2}
$$
Here $e_i$ are the Smith exponents, in increasing order, padded with $\infty$ for missing columns of rank. The difference $\nu_h-d_h$ is nonnegative at each depth. The two minima separate a support obstruction from extra coefficient cancellation. Weighted matching versus minor degree has a long history in [combinatorial relaxation](https://epubs.siam.org/doi/abs/10.1137/0917064).

**Proof.** One edge of weight $w<h$ supplies $h-w$ disjoint translates from input slot $s$ to output slot $s+w$. A base matching therefore lifts to at least $\sum(h-w)_+$ matches. Conversely any vertex cover of the jet support, taking $\alpha_j$ copies of input $j$ and $\beta_i$ copies of output $i$, satisfies $\alpha_j+\beta_i\ge(h-w_{ij})_+$. Taking the *first* $\alpha_j$ input slots and *last* $\beta_i$ output slots still covers every edge, including higher coefficients. For equality use the integral weighted bipartite matching dual to minimize $\sum\alpha+\sum\beta$ with these inequalities. Integral optimal prices exist by total unimodularity of the bipartite incidence matrix (sign one side to get a directed incidence matrix). Prices can be capped at $h$. This proves the first minimum. Every nonzero determinant term is a matching. Smith operations remain invertible modulo $t^h$, each pivot $t^e$ loses $\min(h,e)$ dimensions and $\delta_j$ is the sum of the first $j$ exponents by invariance of determinantal ideals. This proves the rest. $\square$

For (3.1) let $m=|A|$, $H=H_2$. For $W\subseteq H$ let $F_P(W)$ consist of arcs $ij$ whose native cell $ij$ and all $ik$ for $j\to k$ lie in $W$. Define $F_Q(W)$ by the native cell and all $kj$ for $k\to i$. These are exactly [the two library stars](../../../LeanCH/DATG/BHallAndDetuning.lean). Put $f(W)=|F_P(W)|+|F_Q(W)|-|W|$ and $D=\max_W f(W)$. Then
$$
 d_h=\max_{W_0\subseteq\cdots\subseteq W_h=H}
 \sum_{s<h}\left[f(W_s)+
 |(W_s\cap F_P(W_{s+1}))\setminus F_P(W_s)|\right]. \tag{3.3}
$$

Indeed compress a minimum vertex cover as above. The covered outputs $W_s$ increase. The inputs which may be omitted at slot $s$ are precisely $F_Q(W_s)$ and $W_s\cap F_P(W_{s+1})$. Conversely these omissions always work. Subtract cover size from $2mh$ and apply König's theorem. A bonus arc can occur only once, so
$$
 hD\le d_h\le hD+m.
$$
In particular **BHall is equivalent to bounded structural jet nullity**. Bounded linear jet nullity is equivalent to full column rank over $\mathbb K((t))$. For this pencil both profiles are affine for $h\ge m$ when $m>0$, since any finite matching cost or nonzero minor order is at most $m$ (only the $P$ columns have a $t$ term). This bound depends on the graph.

**[PROVED] Which orders measure statistical visibility?** The raw exponents of $F$ use unweighted coordinates. There is an exact conversion for positive real $X,Y$. Put $t=s^2$, let $\eta_b=0$ on arc cells and $1$ on the other cells of $H_2$, and set
$$
 T_s=\operatorname{diag}(I_m,sI_m),\qquad
 \widetilde F(s)=\operatorname{diag}(s^{-\eta_b})F(s^2)T_s .
$$
This is polynomial. A nonarc row has only order-$s^2$ entries in the first block and the second block acquires a factor $s$. If $\widetilde e_i$ are its Smith exponents at zero, the nonzero eigenvalues of the **observed fraction**
$G^{-1/2}F^\top\operatorname{diag}(z)^{-1}FG^{-1/2}$, in descending order, have orders $\Theta(t^{\widetilde e_i})$.

Indeed $z_b/s^{2\eta_b}$ has positive finite limit. So does the rescaled Gram matrix $T_s^\top G T_s$ in the sense of positive definiteness. The single-step paths alone give the fixed diagonal blocks $1/X_e,1/Y_e$, and the two-step terms have bounded limits by their weights $s^2 X_e Y_f$. Change input coordinates by $T_s$ in the generalized Rayleigh quotient. The normalized singular values are now comparable to those of $\widetilde F$ by bounded invertible left and right factors. The product of the largest $j$ singular values has order $s^{\sum_{i\le j}\widetilde e_i}$, since the matrix of the $j$th exterior power consists of the minors. Take successive ratios and square. Thus the very same determinantal calculation measures the loss in recovering a perturbation from endpoints, provided one includes the cost of rare observations.

### III.2 [PROVED] Sharing coefficients becomes negligible after normalized blowup

Replace every vertex by $r$ independent twins and every arc by the complete join, denoted $D[r]$. Work over rational function fields over a fixed base field. On the lifted arc pattern take one independent indeterminate per arc in $X$. Use a second independent set in $Y$ for the independent model and set $Y=X$ for the shared model. The variations $P,Q$ always remain independent.

For each fixed $h$, writing $v_r$ for independent generic jet nullity and $u_r$ for shared generic jet nullity,
$$
 d_h(D[r])=r^2 d_h(D),\qquad
 \boxed{\lim_{r\to\infty}\frac{u_r}{r^2}
 =\lim_{r\to\infty}\frac{v_r}{r^2}
 =\inf_{b\ge1}\frac{v_b}{b^2}\ \ge d_h(D).} \tag{3.4}
$$
The equality of limits with the infimum also holds for full nullity over $\mathbb K(t)$ with the generic variables adjoined, or at a fixed scalar $t$, with the corresponding full support bound.

**Proof.** Lift each matched incidence to $r^2$ matches by carrying the ordered twin indices to the output cell. A deficient input set lifts to all its twin pairs and has at most $r^2$ times as many neighbors. These two bounds prove the structural formula. Specialization gives $v_r\le u_r$. Fix $b$ and write $r=kb+a$, $0\le a<b$. In the shared model specialize every arc block to block diagonal form with $k$ independently generic $b$-blocks and a remainder. Matrix multiplication splits the variables by **ordered** pairs of blocks. On each of the $k(k-1)$ off-diagonal pairs the left and right coefficients come from disjoint variable sets, hence the nullity is $v_b$. Bound the remaining summands by their domain dimensions. Generic nullity is at most this specialized nullity, so
$$
 u_r\le k(k-1)v_b+2mh(kb^2+2ra).
$$
Divide by $r^2$, take limsup for fixed $b$, then the infimum. The liminf bound is immediate from $u_r\ge v_r$. For full maps omit $h$ in the dimension estimate. $\square$

This limit concerns two-sided multiplication on twin indices. It does not identify the answer with ordinary noncommutative rank or with Hall rank. The two tensor factors are constrained.

### III.3 [PROVED] Two scale checks and one rate question

**Linear loss really occurs.** At $t=1$ on the blowup of a directed cycle of length at least three the arc equations force $Q=-P$, and the two-step equations are $P_iY_{i+1}=X_i P_{i+1}$ in cyclic block notation. All coefficient blocks are generically invertible. Iterating once around yields an intertwining equation between the two cyclic products. Independent products have generically disjoint spectra (specialize to different scalar products over an extension), giving zero kernel. Shared products differ by a cyclic permutation and hence are similar. A generic product has a cyclic vector, as witnessed by specializing all but one block to identity and the remaining block to a cyclic matrix. A commuting matrix is then determined by the image of that vector, and polynomials of degrees below $r$ give $r$ independent choices. Therefore $u_r-v_r=r$ for the full map.

**Delay can be entirely combinatorial.** For the family $D_{L,r}$ of [the prior detuning report, §§4–5](../astra_c5_eulerian_qfree4_closure/report.md), its proved inputs at $r=1$ are $\nu_h=\min(h,L+1)$ and $\lambda_{2m}=L+1$. At $h=1$, native $P$ pivots leave the off-arc part of $XQ$, split by target columns. Within each target every allowed entry has an independent variable, so matching and rank agree by the distinct-monomial determinant argument. Hence $d_1=1$, $\lambda_{2m-1}=0$. Equation (3.2) gives $d_h=\min(h,L+1)$. For twins, specializing each coefficient block to the old variable times $I_r$ bounds generic nullity above by $r^2\nu_h(D_{L,1})$. The structural formula gives $d_h=\nu_h=r^2\min(h,L+1)$ at **every** order for this family.

**[CONJECTURE]** Over characteristic zero, for every fixed finite oriented base and the full map at $t=1$, there is a constant $C_D$ such that $u_r-v_r\le C_D r$ for every $r$. The cycle computation shows why a bounded error would be false. The block proof yields only $o(r^2)$ in general, with no uniform control of the block size needed to approach the infimum. The script's finite specializations do not establish the conjecture.


### III.4 [PROVED] A genuine separation, with its first depth

Use the [W38 example, Proposition 3A-O2](../cycle2_slot3_allrank_untied_sylvester/report.md). Write $ij$ for $i\to j$ and order the eight arcs
$$
 10,\ 02,\ 30,\ 04,\ 31,\ 23,\ 42,\ 43 .
$$
It is non-Eulerian. For independent generic entries the exact profiles are
$$
 d_1=3,\qquad d_h=4\quad(h\ge2),\qquad \nu_h=h+2\quad(h\ge1).
$$

At order zero $P=-(I+X)Q$ must be arc-supported. The off-arc equations leave just $Q_{10}=a$, $Q_{42}=b$, $Q_{23}=X_{04}c$, $Q_{43}=-X_{02}c$, all other entries zero. Indeed the columns indexed by $02,30,04,31$ have respective off-arc row sets $\{12,32\},\{20,40\},\{14,34\},\{21,41\}$, and $23,43$ share $03$. This gives $d_1=\nu_1=3$. To extend to a second slot, the residual $PY$ on $12,32$ must lie along $(X_{10},X_{30})$, forcing $a=0$ since it equals $-aY_{02}(1,X_{31})$. On $21,41$ it must lie along $(X_{23},X_{43})$, forcing $c=0$ since it equals $cY_{31}(-X_{04},X_{02}-X_{42}X_{04})$. The $b$ direction persists by $Q=E_{42}(I+tY)$, $P=-(I+X)E_{42}$, both arc-supported. Projection to the initial coefficient has kernel the previous jet kernel shifted one slot, proving the formula for $\nu_h$.

For $d_2$ take $P_{02},P_{42},Q_{42}$ at both slots and also $P_{30},P_{10},Q_{10},P_{23},Q_{23},P_{43},Q_{43}$ at the last. These 13 inputs have only $02,42$ at the first slot and $02,42,03,30,10,23,43$ at the last as neighbors. The same test works in the final two slots of any longer jet. Conversely in the displayed arc order send the $P$ columns to $12,02,30,04,31,21,43,40$ and the $Q$ columns to $10,32,20,14,41,23,42,03$. This is a full matching of cost four. Equation (3.2) finishes the proof. The first discrepancy is at depth three. In fact the full-map defect in this example survives normalization by twin count squared. Replace $E_{42}$ in the persistent solution by an arbitrary $r$-by-$r$ block on that cell. The same supports work, giving $r^2$ independent directions. The block-diagonal specialization in III.3 gives the reverse bound. Thus even the common limit of the two full generic nullities can strictly exceed the Hall lower bound.

## IV. What dense sampling can see of directed distance

Return to Boolean support. Write $H_k(i,j)=1$ when a walk of **positive** length at most $k$ exists, as in [`cumBall`](../../../LeanCH/DATG/AllQTower.lean). Write QFree$(q)$ for absence of a positive closed walk of length at most $q$, equivalently absence of a directed cycle through that length. For $q\ge2$, on a QFree$(q)$ graph we have $H_r+H_{q-r}^\top\le J-I$ for $1\le r<q$. This comes from joining the two witnesses. It is the starting point for both the [complementary games](../../../LeanCH/DATG/AllQComplementaryGames.lean) and tournament marking.

### IV.1 [PROVED] Complementary hosts at all lengths

For distinct vertices put $d_{ij}=\min(q,\operatorname{dist}(i,j))$ using $q$ for no route. A host chooses integers $a_{ij}\in[1,q]$ with $a_{ij}+a_{ji}=q+1$ and $a_{ij}\le d_{ij}$. Its masks $U_r=[a_{ij}\le r]$ off the diagonal contain $H_r$ off the diagonal and satisfy $U_r+U_{q-r}^\top=J-I$. The number of hosts is
$$
 \prod_{i<j}(d_{ij}+d_{ji}-q)_+,\qquad
 d_{ij}+d_{ji}-q=1+\sum_{r=1}^{q-1}(1-H_r(i,j)-H_{q-r}(j,i)).
$$
Choose $a_{ij}$ in $[q+1-d_{ji},d_{ij}]$ independently per pair. The identity counts threshold crossings. A short cycle splits at any two of its vertices and conversely opposite short paths concatenate, so existence is equivalent to QFree$(q)$ on loopless inputs.

At $q=2m$, the center $U_m$ is a tournament. **Every** tournament containing $H_m$ on a QFree$(2m)$ graph occurs. For $i\to j$ in that tournament take $a_{ij}=\min(m,d_{ij})$ and use complementarity. This works because $d_{ji}\ge m+1$ and $d_{ij}+d_{ji}\ge2m+1$. At $q=4$ a marked path $i\to k\to j$ must have $i\to j$ in the host, precisely the rule of at most one mark per directed triangle. At odd $q=2m+1$ both thresholds may be $m+1$, so ties belong to the theory. The count is for full threshold assignments, not merely for centers.

The factorization holds **after** distances have been computed. Two separate arc sets $A=\{01,23\}$, $B=\{12,30\}$ at $q=4$ have compatible host constraints if one only enforces their individual distances. Their union has no host. New paths mixing colors are the missing conditions.

### IV.2 [PROVED] A realization theorem, including exactly Eulerian graphs

Fix $1\le R\le q$. Observe an ordered sample of distinct uniform vertices of a finite graph. On every ordered pair record the distance if at most $R$, and $\infty$ otherwise, **computed in the whole graph**. This convention differs from IV.1 at the upper cutoff. A limit means convergence of every fixed finite sample law as the graph order tends to infinity.

An infinite array $(d_{ij})_{i\ne j}$ is exchangeable if its law is invariant under finite permutations, and dissociated if restrictions to disjoint finite index sets are independent. These are the standard sampling conditions in [Diaconis and Janson's graph-limit framework](https://arxiv.org/abs/0712.2749). The following characterization needs no representation theorem.

**Theorem.** The distance laws of deterministic QFree$(q)$ graph sequences are exactly the dissociated exchangeable arrays in $\{1,\ldots,R,\infty\}$ satisfying almost surely

1. $d_{ik}\le d_{ij}+d_{jk}$ on distinct triples whenever the sum is at most $R$,
2. every directed cycle of distinct labels, including a digon, has total label weight greater than $q$.

Such a law admits **exactly Eulerian** QFree$(q)$ approximants if and only if, writing $A_{ij}=[d_{ij}=1]$ and $Z_{ij}=A_{ij}-A_{ji}$,
$$
                      \mathbb E[Z_{12} Z_{13}]=0 . \tag{4.1}
$$

**Necessity.** Sampling gives exchangeability. Two independent samples intersect with probability $O(1/n)$ at fixed sizes, giving dissociation in the limit. Concatenation proves both distance conditions. For a uniform ordered triple in an $n$-vertex graph,
$$
 \mathbb E[Z_{12}Z_{13}]
 =\frac{\sum_i(d_i^+-d_i^-)^2-\sum_{i\ne j} Z_{ij}^2}{n(n-1)(n-2)} .
$$
The right side tends to zero under exact balance. Here $Z$ in the numerator is the actual finite skew adjacency.

**Sufficiency, step 1. Sample a template.** Restrict the law to $m$ labels. For each fixed pattern on $s$ labels the empirical injective frequency has the desired mean and variance $O_s(1/m)$, since disjoint embeddings are independent. By a diagonal choice there are deterministic growing templates on which all fixed frequencies converge. In the balanced case (4.1) gives
$$
 \mathbb E\sum_i\left(\sum_{j\ne i} Z_{ij}\right)^2\le m(m-1).
$$
The expected number of rows of absolute imbalance above $m^{3/4}$ is at most $\sqrt m$. With probability tending to one there are at most $m^{3/4}$ of them, so impose this too in the diagonal choice. Delete them. Pattern frequencies change by $o(1)$ and surviving imbalances are at most $2m^{3/4}$. The two label conditions are hereditary.

**Step 2. Realize the labels using few witnesses.** Replace each remaining label by $k=m^3$ independent twins. For label distance one install the complete directed join. For each ordered pair of finite distance $d\ge2$ introduce a private chain of $d-1$ new vertices. Join every source twin to the first, follow the chain and join its last vertex to every target twin. Use no other edges. There are $O_R(m^2)$ new vertices versus $N\sim m^4$ vertices in total.

Every old-to-old walk contracts to a walk of the same weight in the template. A short repetition of a label would contain a forbidden weighted cycle. For walks of length at most $R$, iterating the truncated triangle inequality now proves that no label was shortened. The specified paths attain all finite labels. Every cycle visits an old vertex, so there is no cycle of length at most $q$. In a fixed sample the probabilities of hitting a relay or repeating a block tend to zero. This proves the general assertion.

**Step 3. Balance without changing short distances.** In the balanced case each twin has absolute imbalance at most $2km^{3/4}+m$ and each relay at most $k$. Let $\Delta=o(N)$ be the maximum absolute imbalance and $S=o(N^2)$ the total positive imbalance. If $S=0$ stop. Otherwise form $q$ new disjoint layers of width
$$
 w=\max(\Delta,\lceil\sqrt S\rceil)=o(N).
$$
Send missing outgoing units from negative-imbalance vertices to the first layer. Send the last layer's outgoing units to positive-imbalance vertices. For each end, place each vertex's units consecutively in a list and assign slots cyclically modulo $w$ starting at zero. No edge repeats. If $S=\ell w+b$, both load vectors are $\ell+1$ on the first $b$ slots and $\ell$ elsewhere. Between consecutive layers use the $\ell$ cyclic shifts $1,\ldots,\ell$ and add the first $b$ diagonal edges. If $\ell=w$, $b=0$. Thus every intermediate degree is correct and all vertices balance.

Any visit to the new layers between prior vertices costs $q+1$ steps. No forbidden cycle or shortened observable distance was introduced. The new vertices have asymptotically zero sampling probability. This proves sufficiency. $\square$

**[PROVED] An extreme consequence.** At $R=2,q=4$ start with any dissociated exchangeable tournament law, label its arcs 2 and reverse pairs $\infty$. It satisfies both conditions and (4.1). There are Eulerian QFree$(4)$ graphs with arc density tending to zero whose $H_2$ tends to this tournament law. Their empty-graph counterparts have the same ordinary dense adjacency limit and zero two-ball. Each fixed positive-length walk density tends to zero in both sequences, since a specified first arc is already rare. Even all ordinary induced adjacency densities together cannot recover this distinction.

The private two-step witness has a predecessor in [the earlier hole-filling construction, §1.2](../astra_c5_eulerian_qfree4_closure/report.md). The changes here are the arbitrary truncated metric, the exchangeable sampling theorem and the separate exact balancing step. The theorem concerns sampling. Exceptional vertices may have tiny degree, so a minimum-degree assertion cannot be read off from this limit.

### IV.3 [PROVED] A one-sided comparison when witnesses disappear

In an infinite realization of a distance law let $\widehat H_k$ be reachability using only the label-one arcs on its countably many indices. For $k\le R$ one has $\widehat H_k\le H_k=[d\le k]$ by concatenation. The difference is an observable of witnesses that disappeared in sampling. Both arrays are measurable and equivariant. The intrinsic array using $\widehat H_k$ is also dissociated. To see this, for two disjoint finite sets of roots reserve disjoint infinite sets of auxiliary indices outside both root sets. Reachability for each root pair is almost surely unchanged by using just its reserved indices for internal vertices. Indeed the probability of finding a simple witnessing path using the first $b$ available auxiliary labels depends only on $b$ by exchangeability, and its increasing limit is the unrestricted probability. The two reserved systems are independent by dissociation and finite approximation.

Hence the intrinsic law is itself realizable by IV.2 with the same adjacency and the same balance moment. It minimizes ball support for that adjacency law in the natural coupling. The endpoint contribution of this discrepancy to a nonlinear game can be bounded exactly, as we now show.


## V. One signed transport for every parabolic test

Let $E^\top=E$, $U^\top=-U$, $w\ge0$ and write
$$
 a_i=w_i(Uw)_i,\quad b_i=w_i(Ew)_i,\quad g_i=(a_i,b_i),\quad
 h=\sum_i b_i,\qquad \psi(\theta)=1+\theta^2/4 .
$$
Thus $\sum a_i=0$. Set $D_\theta=\psi(\theta)h-\sum_i|a_i+\theta b_i|$ and $\Delta=\max(0,\max_{|\theta|\le2}D_\theta)$. The [parabolic envelope](../../../LeanCH/DATG/ParabolicAndPKER.lean) is $\Delta=0$ with $E=A+A^\top-(H_2+H_2^\top)/2$ and $U=A-A^\top$. For $h\le0$ the inequalities are automatic. Assume $h>0$ in V.1.

### V.1 [PROVED] A finite simultaneous certificate and an exact cost

Sort the distinct knots
$$
 -2=z_0<\cdots<z_s=2,\qquad
 \{-2,2\}\cup\{a_i/b_i:b_i\ne0,\ |a_i/b_i|\le2\}.
$$
Assign each knot mass $p_j$ equal to the sum of the lengths of its adjacent intervals divided by 8, with just one interval at an endpoint. Put $y_j=h p_j(z_j,1)$.

**Theorem.** The envelope holds exactly when a single real matrix $c$ satisfies
$$
 y_j=\sum_i c_{ij}g_i\quad\text{for every }j,\qquad
 \sum_j|c_{ij}|\le1\quad\text{for every }i. \tag{5.1}
$$
More precisely, allowing an extra term $(e_j,0)$ in each column equation, the minimum of $\sum_j|e_j|$ is $\Delta$. In particular, $\Delta=\max\{0,\max_j D_{-z_j}\}$.

**Proof.** On intervals between these test points $D_\theta$ is convex. Let $T$ be uniform on $[-2,2]$ and round it at random to one of its adjacent knots $Z$, preserving $\mathbb E[Z\mid T]=T$. Linear interpolation gives the stated masses and
$$
 \mathbb E|Z-z_j|=\mathbb E|T-z_j|=1+z_j^2/4 .
$$
For each knot the absolute value is affine on each rounding interval. The functions $h\mathbb E|Z+\theta|$ and $\sum_i|a_i+\theta b_i|$ are both piecewise linear and every break in $[-2,2]$ belongs to $\{-z_j\}$. Outside that interval the first equals $h|\theta|$ and the second is at least that by summing before taking absolute values. By homogeneity, the envelope is equivalent to
$$
 \sum_j|\ell(y_j)|\le \sum_i|\ell(g_i)|\qquad
                   \text{for every linear functional }\ell\text{ on }\mathbb R^2. \tag{5.2}
$$
Vertical-only functionals use $h\le\sum|b_i|$. The converse from (5.1) to (5.2) is the triangle inequality.

For sufficiency, the arrays produced by the row budgets form a compact convex polytope. Separation of $(y_j)$ from it would give vectors $v_j$ with
$$
 \sum_j v_j\cdot y_j>\sum_i\max_j |v_j\cdot g_i|.
$$
The right-hand summand is the support function $N$ of the centrally symmetric polygon $\operatorname{conv}\{\pm v_j\}$. In the plane it is a sum of absolute linear functionals. Indeed take one edge vector from each opposite pair of edges in cyclic order. The sum of segments with endpoints plus and minus half those vectors has the same ordered boundary edges and center, so is the polygon. Segments and the point case are immediate. Thus (5.2) gives $\sum_j v_j\cdot y_j\le\sum_jN(y_j)\le\sum_i N(g_i)$, a contradiction.

Adding the horizontal generator $(d,0)$ adds exactly $d$ to the right side of the scalar tests with functional $(1,\theta)$ and does not change $h$ or the knots. Its unit row budget allows precisely $\sum|e_j|\le d$. Minimize over $d\ge0$. $\square$

**Interpretation.** The same certificate gives a continuum of equations $\sum_i k_i(t)g_i=h(t,1)$ with $\mathbb E|k_i(T)|\le1$, by putting $k_i(t)=\sum_j c_{ij}\Pr(Z=z_j\mid T=t)/p_j$. Conversely integrate absolute tests and use $\mathbb E|T+\theta|=\psi(\theta)$ for $|\theta|\le2$. If all $b_i>0$, summing the second coordinates forces every row sum to be one, hence all coefficients are nonnegative. Under joint probabilities $b_i c_{ij}/h$, the conditional mean of $a_i/b_i$ given knot $j$ is $z_j$. The continuum version gives the same martingale relation with $T$. This is the planar convex-order phenomenon familiar from [comparison of binary experiments](https://arxiv.org/abs/1401.3146). Mixed signs require the more general budget in (5.1). The proof uses planarity, so it supplies no automatic analogue with three independent row coordinates.

### V.2 [PROVED] The all-radius normalization and a signed-only graph

Write $\operatorname{sym}B=(B+B^\top)/2$. For $q>2$, $r+s=q$, $r,s\ge1$, set
$$
 E_{r,s}=\frac{q\operatorname{sym} A-\operatorname{sym}H_r-\operatorname{sym}H_s}{q-2},
 \qquad U=A-A^\top .
$$
The library's [complementary game](../../../LeanCH/DATG/AllQComplementaryGames.lean) is
$$
 M_{\rm comp}=(q-2)E_{r,s}+\frac q2 U .
$$
This follows by averaging $qA-H_r-H_s^\top$ with the reversed split. For the central splits of 3 and 4 one gets the same $E$ as above, giving $M(3/2)$ and $2M(1)$. The unsymmetrized differences $kA-H_k$ and $kA-H_k^\top$ retain the OAI and PB orientations. For $\theta_q=2(q-2)/q$, the inequality $D_{\theta_q}\le0$ is exactly
$$
 \sum_i w_i[(M_{\rm comp}w)_i]_+
   \le (q-1)^2\sum_i w_i[-(M_{\rm comp}w)_i]_+ .
$$
Indeed $a_i+\theta_q b_i=(2/q)w_i(M_{\rm comp}w)_i$ sums to $\theta_q h$, and $(\psi+\theta_q)/(\psi-\theta_q)=(q-1)^2$ at this angle. No universal all-angle claim follows. At $\theta=0$ a balanced $Uw=0$ would require $q w^\top A w\le w^\top(H_r+H_s)w$, contradicted for higher radii by the [D40 examples](../LEADS_LEDGER.md).

**A signed certificate is sometimes essential.** On $0,\ldots,5$ take cyclic shifts $+1,+2$ modulo six and add $1\to4$, $2\to5$, $0\to6\to3$. Use unit weights and $r=s=4$. Every pair in the six-cycle has a positive route of length at most three. Every old vertex reaches 0 in at most three steps allowing zero, and 3 reaches each in at most three. The route $6\to3\to4\to0\to6$ handles the last return. Thus $H_4=J$. This example allows short cycles.

The rows are $(1,1)$ three times, $(-1,1)$ three times and $(0,-1)$ once. Thus $h=5$, the knots are $-2,-1,0,1,2$ with masses $(1,2,2,2,1)/8$. The scalar budget is $6\max(1,|\theta|)+|\theta|$, sufficient at the knots. Here is a certificate, with coefficients aggregated by row type. Divide the first two columns of numbers by three for each individual row of that type.

| Knot | $(1,1)$ group | $(-1,1)$ group | $(0,-1)$ |
|---:|---:|---:|---:|
| $2$ | $15/16$ | $-5/16$ | $0$ |
| $1$ | $5/4$ | $0$ | $0$ |
| $0$ | $1/8$ | $1/8$ | $-1$ |
| $-1$ | $0$ | $5/4$ | $0$ |
| $-2$ | $-5/16$ | $15/16$ | $0$ |

The individual row budgets used are $7/8,7/8,1$ by type. Nonnegative coefficients would imply $\sum_j N(y_j)\le\sum_i N(g_i)$ for any nonnegative sublinear $N$. For $N(x,y)=\max(|x|,y)$ this would give $25/4\le6$. The signed distinction occurs for genuine Boolean ball data.

### V.3 [PROVED] How much a hidden witness changes the envelope

If the adjacency stays fixed and the two ball masks increase, write $b'_i=b_i-d_i$, $d_i\ge0$, $d=\sum_i d_i$. For $|\theta|\le2$ the reverse triangle inequality gives
$$
 (1-|\theta|/2)^2d\ \le\ D_\theta-D'_\theta\
                    \le\ (1+|\theta|/2)^2d . \tag{5.3}
$$
The change in the quadratic term is $\psi d$ and the absolute sums differ by at most $|\theta|d$. Thus extra witnesses can only ease these tests. In contrast, group vertices into blocks and keep weighted pair averages of **each** matrix. For blocks of positive mass the new $g_B=\sum_{i\in B}g_i$. This grouping raises $D_\theta$ by exactly
$$
 2\sum_B\min\left(\sum_{i\in B}[a_i+\theta b_i]_+,
                         \sum_{i\in B}[-a_i-\theta b_i]_+\right).
$$
This follows by cancellation inside each sum. Averages of the ball masks need not be balls of the averaged adjacency. These two operations have opposite effects.

**[PROVED] Sampling version.** At uniform weights $1/n$, the deficits converge uniformly in $\theta$ along any convergent decorated sequence with $R\ge\max(r,s)$. Indeed $h$ is a pair average. The absolute sum is the average over roots of the absolute row mean of $U+\theta E_{r,s}$. Approximate absolute value uniformly on the common bounded range by a polynomial. Each row moment is a density of a finite star with directed pair labels, up to $O(1/n)$ from repeated vertices. Pattern convergence gives pointwise convergence and a common Lipschitz bound in $\theta$ gives uniform convergence. Consequently $\Delta$ converges too. For the coupled intrinsic and supplied laws in IV.3 apply (5.3) on finite restrictions with the masks supplied as labels and pass to the limit. Each empirical star density converges in probability to its law's density by the disjoint-embedding variance bound in IV.2. The inequalities therefore pass to deterministic limits. **At fixed adjacency law the intrinsic ball law maximizes the limiting deficit**, also within the Eulerian class when (4.1) holds. The variational conclusion leaves the sign of the extremal deficit open.

### V.4 [PROVED] A quantitative consequence of Markov-harmonic order certificates

For a strict order $x>y$, put $E_{xy}=1/2$ on comparable pairs and zero otherwise, $U=A_P-A_P^\top+C$, where $A_P$ is the strict-order matrix and $C$ is skew. Fix $\theta\in(-2,2)$ and $\mu=(2-\theta)/4$. Suppose $0\le p\le1$ obeys
$$
 \sum_i w_i(p_i-\mu)=0,\quad p_x(1-p_y)=0\ (x>y),\quad
 (w\odot p)^\top Cw\le0,\quad
 \sum_{\{i,j\}:i\parallel j} w_iw_j(p_i-\mu)(p_j-\mu)\ge0 .
$$
Here $\parallel$ means distinct incomparable vertices. Form a bipartite graph $x_L y_R$ for $x>y$. Give left vertices costs $\mu^2w_x^2$ and right vertices costs $(1-\mu)^2w_y^2$. Let $\tau_\mu$ be its minimum vertex cover cost. Then
$$
 \boxed{-D_\theta\ge 2\sum_i w_i^2(p_i-\mu)^2\ge 2\tau_\mu.} \tag{5.4}
$$
Test the absolute sum with $1-2p_i$. The skew perturbation contributes a nonnegative amount. After subtracting $\psi h$ and dividing by four, each comparison contributes
$$
 w_xw_y\,[\mu p_y-(1-\mu)p_x-\mu^2]
       =-w_xw_y(p_x-\mu)(p_y-\mu),
$$
using $p_xp_y=p_x$. Squaring the zero total shows that the sum on the right equals the incomparable sum plus half the diagonal square sum. Finally choose $x_L$ if $p_x=0$ and $y_R$ if $p_y=1$. These vertices cover every edge, and their cost is included in the square sum. This proves (5.4).

The hypotheses specify more than the abstract assertion of PE. For example, for interval orders the [harmonic construction, §§2.2–2.3](../astra_c4_ch3_ch4_pker_pe_allq/report.md) uses $T_iJ=J\cap I_i$ for intersecting intervals and $J$ otherwise. It solves $H(J)=\sum w_i H(T_iJ)/\sum w_i$ with threshold boundary data, then takes $p_i=H(I_i)$. Its row criterion gives the last inequality for every centering value and the skew sign for $C$ in the library's [isotone cone](../../../LeanCH/DATG/IrregularPKERAndStrongPE.lean). The [interval and crown module](../../../LeanCH/DATG/ThreeRegAllKPBAndIntervalPE.lean) formalizes the strong order results. Here the efficient witness supplies a numerical margin through its comparison graph. Here the matching uses vertex copies. Section III instead matches perturbations to endpoint cells.

For unit weights and an even total order of size $n$, $C=0,\theta=0$, put $p=0$ on the top half and $1$ on the bottom half. The absolute sum is $n^2/2$ and $h=n(n-1)/2$, so the margin is $n/2$. Consecutive comparisons give a matching of size $n-1$, and all left vertices except the minimum cover the edges. Thus $2\tau_\mu=(n-1)/2$. The universal factor two in the cover estimate cannot be increased.


## VI. What to build next

The most useful common diagram is small enough to state in words. Record a walk with its endpoints, internal vertices and arc occurrences. Summing positive weights gives a transfer. Taking positive support gives a ball. Marking one occurrence before summing gives the derivative. Remembering two ways to factor that occurrence and then imposing masks gives the gap arrows. The positivity of an inverse is an extra compatibility condition on a transfer. A game is a signed test applied after the ball calculation. The arrows that forget data have measurable losses.

| Passage | What can be compared exactly | What cannot be inferred |
|---|---|---|
| Paths to endpoints | (0.1), (1.1) and the Sylvester observability identity | Trace or entropy alone does not give the support capacity. |
| Transfer to inverse and masked arrows | (2.1)–(2.4), including the curvature correction | A singular bound or all binary potentials need not give inverse positivity. |
| Incidence to shared coefficients | (3.2)–(3.4), with an explicit persistent example | A perfect matching need not survive coefficient identification, even asymptotically. |
| Graph to finite samples | Theorem IV.2 and the intrinsic distance law | An ordinary adjacency limit can lose essentially all the two-ball information. |
| Ball masks to signed choices | (5.1)–(5.4) and the exact cost of grouping rows | A simultaneous signed certificate need not be a probability coupling. |

This is the sense in which the five generations fit together. In particular, $H^1$ of the gap complex is a space of *masked* matrix relations. The quotient $\ker\partial/F_k$ measures additive relations on *individual arcs*. The exact bridge passes through operators and their projections. An identification of the two cohomologies would require additional mathematics.

### Phase 1 [PROGRAM] Build the finite calculus and its test cases

Start with (0.1), signed and unsigned masks, incidence, and composition of finite weighted relations. Give the same two-layer example to the analytic and algebraic developments. Derive its two forms by summing over the middle vertex and by differentiating the transfer. Then implement the finite spaces $F_k$, the curvature count, the complementary inverse and the signed transport certificate. Infinite series can follow the finite identities.

The first research target is a **quantitative comparison between relations and expansion**. Fix arc metric $\pi_iP_{ij}$. On the quotient by potentials use the minimum squared norm of a representative. At radius $k$ use paths of length at most $k$ with masses $\pi_i 2^{-|w|}p_w$, and restrict to the orthogonal complement of the entire nullspace for that radius. Seek estimates on the least positive covariance eigenvalue by constructing families of parallel paths with controlled congestion. **[PROVED]** A direct starting bound is available. If a spanning list of differences $b$ has retained coefficients $\gamma_b$ in (1.1)'s finite version, and each unit functional on the remaining positive subspace can be written $\sum_b \alpha_b b$ with $\sum_b\alpha_b^2/\gamma_b\le L$, Cauchy–Schwarz gives the lower bound $1/L$. Indeed for every unit reward there is a unit functional taking value one on it, so $1\le L\sum_b\gamma_b\langle b,f\rangle^2$. The work is to construct these representations from directed geometry at a useful cost. Purely reversible expansion estimates cannot distinguish the two endpoint roles in this problem.

**Milestone.** Predict a quantitative spectral bound from an explicit routing, and exhibit a family showing the dependence on witness weights is necessary. Use cycles, diamonds, periodic chains, a singly chorded square and a graph together with its reverse as controls. Keep constants and the radius visible.

### Phase 2 [PROGRAM] Build a theory of compatible coefficient choices

Use (3.3) as a nested cut problem and (3.2) as its linear comparison. Compute the two profiles on a base graph before considering its twins. Study diagrams of the arc blocks under direct sum and substitution. The first open task is the rate conjecture in III.3. A second is to describe the normalized *independent* defect using invariant subspaces of the left and right actions. The persistent $42$ block in III.4 is a test any candidate formula must pass. The detuning family tests whether it accounts for arbitrarily long delays with no additional cancellation.

Study (2.4) in parallel. On a fixed weighted support, compare the smallest nonzero singular value of $\pi_N\mathcal S|_M$ to angles between $\mathcal S(M)$ and $N^\perp$. **[PROVED]** With zero kernel a lower bound is the least singular value of $\mathcal S$ times the least distance of a unit vector of $\mathcal S(M)$ to $N^\perp$, directly from the definition. The hard information is that angle. The reciprocal singular values alone give no estimate on the position of the masks.

**Milestone.** Prove a structural law for a family with shared arcs and independent internal choices, stating separately the roles of support, generic coefficients, positivity and field. Fixed-size rank calculations can check the law. They cannot substitute for a bound uniform in the blowup.

### Phase 3 [PROGRAM] Add sampling and stability before optimizing games

Use IV.2 as the admissible space of distance-decorated samples. Develop two kinds of flags, one recording bounded distances in the ambient graph and one counting the actual witnesses among sampled vertices. **[PROVED]** Their discrepancy at radius two has a direct calibration. If a fixed ordered nonarc has $c$ intermediate witnesses, $b$ additional uniform independent draws with replacement miss all of them with probability $(1-c/n)^b$. The rare-witness example in IV.2 shows why taking $n$ and $b$ to infinity in different orders can matter. For larger radii, use the hypergraph of interior vertex sets of short simple paths to measure the chance that an entire witness is sampled.

The next target is a stability theorem with **explicit uniformity in the roots**. Measure how much of each ball is carried by pairs with few witnesses, then use (5.3) and the row-grouping identity to bound the resulting transport error. The qualitative limit theorem already controls uniform-weight average deficits. It leaves open what extra hypotheses control extrema over vertices and weights concentrated on small sets. Exact regularity or a prescribed minimum semidegree for every approximant would require a stronger realization theorem. The relays of IV.2 are precisely where a naive proof would break.

**Milestone.** Give an error bound for replacing a finite signed transport problem by a sample, specifying dependence on witness abundance, the sampling law and the family of weights. A useful theorem should also give examples where dropping one of these hypotheses loses the bound.

### Why cycles remain a natural application

A short directed cycle makes opposite balls conflict, creates a return in the Green series, and constrains which mark sets a common host can accommodate. A transitive triangle has different effects. It creates a low-radius relation, merges witnesses in a ball and lets native and extended perturbations use the same endpoint. These distinctions are visible before any extremal bound is proposed. If a future cycle theorem follows from DATG, the reusable part should be the comparison that makes one of those effects quantitative.

## Provenance and reproducibility

I checked the indexed CH corpus for neighboring work on endpoint laws, conditional entropy, path algebra, resolvents, graph limits and related obstructions. The older material includes marked-chain arguments, carrier and reachability obstructions, and resolvent calculations. I treated obstructions at their stated scope. For example, a ceiling in one fixed flag calculation leaves open what can be achieved with larger flags. The same caution applies to the ledger's D and W entries.

Run from the project root with Python 3.10 or newer.

```bash
python3 -B -W error research/dag_ch/astra_datg_v12_vision/verify_datg_v12_prototypes.py
```

The script uses integer and rational arithmetic throughout. In the local run it exited **0** with **zero warnings**.

| Check | What the script actually tests |
|---|---|
| I | A periodic five-state kernel has relation ranks $0,3,4,4,4$. Independent resolvent derivatives and principal-minor sums at $t=10^{-5}$ and $t/2$ check cumulative orders $2,4,6,9$. Two long-time losses are compared with their predicted leading terms at $\epsilon=10^{-6}$. These ratio tests use explicit rational tolerances. |
| II | A doubled vertex of $C_4$ at $q=3$ gives unequal marginals and $\delta=-5/166$. The channel products and both complementary nullities are checked exactly. The four-level separation is evaluated for $q=2,\ldots,8$. |
| III | Walk enumeration checks (0.1) against the two-layer derivative. Exact rank and matching on the eight-arc example give $(d_h,\nu_h)=(3,3),(4,4),(4,5),(4,6),(4,7)$. The cycle calculation is tested at twin sizes 1 through 3. Numerical specializations are checks, with generic conclusions supplied by the proofs. |
| II and IV | All $3^6=729$ labeled oriented graphs on four vertices are checked for the curvature count, threshold counts and tournament completion. There are 24 singly chorded squares and 543 QFree$(4)$ inputs. |
| IV | Four finite realizations of orders $35,79,131,60$ check exact balance, no short return and preservation of all prior short distances. Distributional convergence is proved separately in IV.2. |
| V | The seven-vertex graph, every signed column and row budget, the obstruction to positive transport, and the total-order margin through even size 40 are checked. |

The highest-priority pair of results for further development is I.1 and IV.2. The former recovers the appearance of path relations from an analytic operator. The latter specifies precisely how a sampling operation can erase their witnesses. Together they give DATG a question that stands independently of any degree threshold. **Which features of directed paths survive a chosen observation, and how stable is their recovery?**

