# Directed expansion, forbidden returns and mixing with memory

**Directed Algebraic and Topological Graph Theory · Pillar 18 · Every integer $q\ge2$**

## Abstract

For simple strongly connected digraphs of constant outdegree $d$ with no return through time $q$, the **minimum non-Perron spectral radius of the uniform walk, with order free, is $1/d$**. It is attained at arbitrarily large orders even with constant indegree. We lengthen the short periodic orbits of a word shift and split incoming edges to balance the graph without changing its nonzero spectrum. This distinguishes the eigenvalue minimum from the scale $1/\sqrt d$ forced by unitary decompositions into bounded blocks or a uniform resolvent estimate.

We give a sharp truncated moment obstruction, large-order singular and numerical barriers, and explicit normal examples with square-root cancellation. For weighted Caccetta–Häggkvist we optimize a family of short-walk mixing certificates, characterize their feasibility on saturated graphs, and derive a criterion using dispersion in the metric of a score walk. Conversely a fixed positive singular-value threshold for the ordinary outgoing walk on arbitrary strong graphs would already settle the full weighted problem.

Passing to paths leaves the determinant unchanged but can insert an arbitrarily long delay before mixing. Prime digraphs exhibit a fixed eigenvalue gap, zero singular gap, conductance of order the reciprocal delay and an additive gap of order its inverse square. Tight interval substitutions have diffusive total variation profiles when $q$ grows. At fixed $q$, holding can separate bounded total variation mixing from distinct cutoffs in relative entropy and stationary $L^2$.

## 1. Conventions

Use finite nonempty simple digraphs, tail rows $A_{xy}=[x\to y]$, open neighborhoods $O(x),I(x)$, $d_x=|O(x)|$, order $n$ and directed distance $\delta(x,y)$. The hypothesis $\mathrm{QFree}(q)$ excludes positive closed walks of lengths at most $q$, as in [Core.lean](../../../LeanCH/DATG/Core.lean#L132). A shortest positive closed subwalk is a cycle. In particular the graph is oriented and every walk through length $q$ has distinct vertices. A module is seen uniformly in each direction by every outside vertex. Prime means no proper module of size at least two.

Put $M=I+qA$. We seek
$$
                  \min_x (Mw)_x\le\sum_x w_x\qquad(w\ge0).            \tag{1.1}
$$
Uniform weights imply $n\ge1+q\min_x d_x$, the contrapositive degree target of [LiteralAllQCH](../../../LeanCH/DATG/Core.lean#L318). Equation (1.1) uses the binary graph convention of [Pillar 2](../astra_datg2_nonnormal_operator_resolvent_lovasz_allq/report.md). The Lean predicate [WeightedAllQCH](../../../LeanCH/DATG/Core.lean#L401) has a separate soft-kernel formulation. A probability column $p$ with $M^\top p\le\mathbf1$ certifies (1.1) by averaging. A certificate on a sink strongly connected component extends by zero. A singleton sink works immediately.

Walks are on strong components of order $n>1$ unless specified. The stochastic $P$ is positive precisely on arcs with stationary law $\pi$. The uniform outgoing walk uses $P_{xy}=A_{xy}/d_x$. Write
$$
 P^*=D_\pi^{-1}P^\top D_\pi,\quad D_\pi=\operatorname{diag}(\pi),\quad
 \Pi=\mathbf1\pi^\top,\quad H=\mathbf1^\perp\subset L^2(\pi),\quad T=P|_H,\quad s_t=\|T^t\|.
$$
A stationary law exists by Cesàro averaging and is positive by strength. Harmonic functions are constant by the maximum principle. Jensen and stationarity give contraction, excluding nontrivial Jordan blocks at modulus one. Constants reduce $P$. We delete only the simple eigenvalue 1, retaining all other peripheral modes. Put
$$
 \rho=r(T),\quad \sigma=s_1=\sqrt{\lambda_{\max}(T^*T)},\quad
 a_0=\lambda_{\max}(\operatorname{Re}T),\quad
 w_0=\max_{\|f\|=1,\, f\in H}|\langle f,Tf\rangle|,
 \qquad \operatorname{Re}T=(T+T^*)/2 .
$$
Then $a_0\le w_0$, $\rho\le w_0\le\sigma\le1$. The real-part gap uses $1-\max\operatorname{Re}\lambda$ on $H$, the modulus gap $1-\rho$. Define
$\Lambda_\varepsilon(T)=\{z:\sigma_{\min}(zI-T)\le\varepsilon\}$ and $R_\varepsilon=\max_{\Lambda_\varepsilon}|z|$. Testing eigenvectors and using the triangle inequality gives
$\rho+\varepsilon\le R_\varepsilon\le\sigma+\varepsilon$.
For $P_\alpha=\alpha I+(1-\alpha)P$, $0\le\alpha<1$, **$\alpha$ denotes holding**, complementary to [Pillar 7](../astra_datg7_directed_ricci_curvature_and_magnitude_allq/report.md).

## 2. Which directed Alon–Boppana bound?

With unbounded degree and order there is no positive floor depending only on $q$ for $\rho,\sigma$ or $w_0$ (§2.6). At fixed degree the answers differ. We use the directed Ramanujan scale $1/\sqrt d$ for normalized adjacency, following [Parzanchevski](https://arxiv.org/abs/1804.08028), with the periodic convention in §1.

### 2.1. An exact moment problem at fixed order

**Theorem 2.1.** For $s\ge1$ let $C_q(s)=(s^{|i-j|})_{0\le i,j\le q}$. There is a unique $s_*\ge1$ with $\lambda_{\max}(C_q(s_*))=n$. Then
$$
 \operatorname{tr}P^j=0,\qquad \operatorname{tr}T^j=-1\quad(1\le j\le q),
 \qquad \rho\ge1/s_*\ge(n-1)^{-1/q}.                                \tag{2.1}
$$
The lower bound $1/s_*$ is optimal for **positive spectral measures of mass $n-1$** with these $q$ moments. At equality the measure is uniquely determined on $q$ boundary points. For an actual matrix its masses must also be integers.

*Proof.* A short diagonal term requires a short return. There is a cycle, so $n\ge q+1$. The top eigenvalue starts at $q+1$, increases strictly to infinity by its positive maximizing vector and is continuous. For a candidate radius $R\in(0,1]$, divide the points by $R$. Each point $z$ of the closed unit disk has moments $z^j$ on the circle, using the point itself for $|z|=1$ and density $(1-|z|^2)/|e^{i\theta}-z|^2$ relative to Haar measure otherwise, by two geometric series. The Gram matrix of $1,\zeta,\ldots,\zeta^q$ for the resulting measure is
$$
                             nI-C_q(1/R)\succeq0 .                  \tag{2.2}
$$
The principal block at $0,q$ gives the cruder bound. Conversely realize this positive matrix by vectors $v_0,\ldots,v_q$. The map $v_i\mapsto v_{i+1}$ for $i<q$ is a well-defined isometry of spans by equality of Gram matrices. Extend it to a unitary on their total span by matching orthogonal complements. Its spectral measure at $v_0$, dilated by $R$, has the required moments. At the endpoint the matrix has rank $q$ by simplicity of the top eigenvalue of a strictly positive matrix. Its null vector gives a degree-$q$ polynomial vanishing on the circle support. Rank forces exactly $q$ distinct roots there. An interior point would supply a strictly positive density, impossible. Vandermonde inversion fixes the masses. The directed $(q+1)$-cycle realizes equality. $\square$

### 2.2. Hilbert–Schmidt barriers

Write $E_t=\|T^t\|_{\rm HS}^2$, including $E_0=n-1$. Then
$$
 1+E_t=\sum_{xy}\frac{\pi_x}{\pi_y}(P^t_{xy})^2,\qquad
 1\le\sqrt{E_i E_{j-i}},\qquad
 1\le E_1 s_{j-2}\quad(2\le j\le q,\ 0\le i\le j).                 \tag{2.3}
$$
Conjugate by $D_\pi^{1/2}$ and remove constants for the first formula. Apply Hilbert–Schmidt Cauchy–Schwarz to the cross trace and use $\|T^{j-1}\|_{\rm HS}\le s_{j-2}\|T\|_{\rm HS}$ for the others. Thus $E_1\ge1$, $\sigma^2\ge E_1/(n-1)$. Even without normality $E_1\rho^{q-2}\ge1$, by triangularizing unitarily and summing $|\lambda|^q$. Moreover
$$
 \|\operatorname{Re}T\|_{\rm HS}^2=(E_1-1)/2,\qquad
 \|\operatorname{Re}T\|^2\ge (E_1-1)/(2(n-1)).
$$
This uses $\operatorname{tr}T^2=-1$. The norm includes the negative endpoint. For the positive endpoint sum $(x+1)(a_0-x)\ge0$ over eigenvalues $x$ of $\operatorname{Re}T$ and use trace $-1$ to get $(n-2)a_0\ge (E_1-1)/2-1$.

For uniform constant outdegree $d$, **even with irregular indegrees**,
$$
 E_1=n/d-1,\qquad s_t^2\ge \frac{(n/d^t-1)_+}{n-1},\qquad
 \sigma\ge\sqrt{\frac{n-d}{d(n-1)}} .                               \tag{2.4}
$$
Every positive entry of $P^t$ is at least $d^{-t}$. Use stationarity in (2.3), with equality at $t=1$. At general outdegrees $1+E_1=\sum_{xy}(P^*)_{yx}/d_x$ for the uniform walk. The last inequality of (2.4) is an equality precisely when $P^*P=\Pi+\sigma^2(I-\Pi)$, by equality of all centered singular values.

### 2.3. The exact eigenvalue minimum

**Theorem 2.2.** For every $q\ge2$ and $d\ge1$ the minimum of $\rho$ over strong simple $q$-free uniform $d$-out walks of unrestricted order is $1/d$. The same minimum holds with indegree also $d$ and occurs at unbounded orders. For $d>1$ the examples can be primitive. Equality holds exactly when all nonzero non-Perron adjacency eigenvalues are roots of unity.

*Proof of the floor.* Divide the integer characteristic polynomial by $X-d$ and remove its zero roots. The remaining monic integer polynomial is nonconstant since the remaining eigenvalues sum to $-d$. Its constant term has modulus at least one. Thus some remaining adjacency eigenvalue has modulus at least one. At equality all nonzero remaining eigenvalues have modulus one. The monic polynomials on their simultaneous $k$th powers have integer coefficients by symmetric polynomials and bounded coefficients by the modulus bound. Only finitely many occur, so each nonzero root has two equal positive powers. The converse is immediate. For $d=1$ use directed cycles longer than $q$.

*Construction for $d\ge2$.* Start with words of length $h\ge2q-1$ on a $d$-symbol alphabet, dropping the first symbol and appending any symbol. Let $B$ be this auxiliary adjacency, possibly with loops. After $h$ steps the walk has forgotten its start, so $\det(I-uB)=1-du$. Each primitive periodic word up to rotation of period $1\le l\le q$ gives an orbit of $l$ states. These orbits are disjoint. If two periodic strings of periods $i,j$ agree on $i+j$ consecutive letters, the first string is $j$-periodic by comparing $i$ consecutive positions with their $j$-translates, and they agree everywhere. Equal periods need only one full period. Every closed walk of length at most $q$ follows one of the designated orbits by reading its appended symbols periodically.

On each designated orbit $C$ of length $l$, give its states $k_C>q/l$ copies. The designated transitions follow a single cycle of length $lk_C$, incrementing the copy index modulo $k_C$ on crossing one chosen seam. All other transitions go to copy zero of their target, with unmarked vertices treated as single copies. Keep every old outgoing choice at every copy. The result is simple and $d$-out regular. It is strong since every path downstairs lifts from any starting copy and one can reach every copy over a marked state by continuing around its enlarged orbit. Projection excludes short returns except along designated transitions, whose periods now exceed $q$.

Let $A'$ be the result. Functions constant on each fiber carry $B$. Modulo that space, all undesignated terms disappear because their values are independent of the starting copy. Each enlarged cycle contributes its cyclic permutation modulo the original cyclic permutation. Hence
$$
        \det(I-uA')=(1-du)\prod_C\frac{1-u^{l k_C}}{1-u^l}.        \tag{2.5}
$$
This proves equality. All other normalized eigenvalues are strictly inside the unit disk, so the powers converge to a positive matrix.

*Balancing.* Take positive integer left weights $b$ with $b^\top A'=d b^\top$, by rational elimination and scaling. If some indegree differs from $d$, one vertex $v$ has more than $d$ incoming arcs. Among the first $d$ incoming tail weights, two of the $d+1$ partial sums coincide modulo $d$. The intervening nonempty group and its nonempty complement both have weight divisible by $d$. Split $v$ in two, partition its incoming arcs accordingly, and duplicate its outgoing list. Looplessness makes these instructions compatible. Give each copy the weight of its group divided by $d$. These weights add to $b_v$ and the left equations persist. The order increases while the total positive integer weight is unchanged, so this procedure terminates with all indegrees $d$.

Each split preserves simplicity and short-return exclusion by projection. To reach a specified copy, lift a path to an assigned predecessor and then enter along its arc. On functions the image after one step is constant on the two copies, and on that subspace the old matrix acts. Only a zero eigenvalue is added. Since $h$ can grow arbitrarily this proves all assertions. $\square$

**Corollary (order of an eigenvalue minimizer).** Let $n_{\min}(q,d)$ denote the smallest order attaining $1/d$ in the uniform out-regular class, without imposing constant indegree. For $d\ge2$,
$$
 d^q+1\le n_{\min}(q,d)\le
 1+(3q-1)\sum_{l=1}^q d^l .
$$
Thus the growth in $d$ is exactly $\Theta_q(d^q)$.

*Proof.* Use (2.1) for the lower bound. In the construction take $h=2q-1$ and $k_C=1+\lfloor q/l\rfloor$. Keep all marked copies separate. Merge unmarked words according to their longest suffix which is a proper prefix of some marked word. Every such suffix has length at least one by the constant words. After appending a symbol, both detection of a full marked word and the next longest suffix depend only on that suffix and the symbol. Indeed dropping the new symbol from any candidate leaves a suffix which was a prefix before the step, hence is a suffix of the stored one. An unmarked state always enters a marked word in copy zero. Therefore this is a deterministic quotient. It has $d$ distinct outgoing neighbors since all states retain their last symbol.

Two merged states driven by the same $h$ symbols coincide upstairs by time $h$. On first entering a marked state they enter the very same copy, and if no such entrance occurs the old word has been erased. Thus the image of the $h$th adjacency power is constant on quotient fibers. The remaining block modulo these functions is nilpotent, so the quotient has exactly (2.5). It is strong by projection and $q$-free by its nonnegative short traces. There are at most $\sum_{l\le q}d^l$ distinct marked words, at most $q+1$ copies each and at most $1+(h-1)\sum_{l\le q}d^l$ proper prefixes. Add the two bounds. $\square$

The nonnormality forced at the minimum is quantitative. At equality, the sum of the squared moduli on $H$ is at most $(n-1)/d^2$. In a stationary orthonormal Schur basis the squared norm of the strictly upper triangular part is therefore at least $(d-1)(n-d-1)/d^2$ by (2.4). At fixed $d>1$ no bounded block size can persist at unbounded orders by (2.6).

At fixed $d>1$ the tight interval radius tends to one with $q$ (§6), while (2.5) keeps radius $1/d$. The orders in this comparison differ.

### 2.4. Large order at fixed degree

**Theorem 2.3 (lower bounds).** Fix $d\ge2$. As $n\to\infty$ along uniform $d$-out walks, for every $\varepsilon>0$,
$$
 \liminf R_\varepsilon\ge d^{-1/2},\qquad
 \liminf\rho\ge d^{-1/2}\quad\text{if the centered operators are
 unitarily block diagonal with uniformly bounded block sizes}.       \tag{2.6}
$$
Without an indegree assumption $\liminf a_0\ge d^{-1/2}$. If indegrees are also $d$ then
$$
 \liminf\sigma\ge 2\sqrt{d-1}/d,\qquad
 \liminf w_0\ge\liminf a_0\ge \sqrt{2d-1}/d.                       \tag{2.7}
$$

*Proof.* Outside the closed pseudospectrum the resolvent norm is less than $1/\varepsilon$. On a circle of radius $R>R_\varepsilon$, integrating $z^t(zI-T)^{-1}$ gives $T^t$ after division by $2\pi i$, by expansion at infinity and contour deformation. Thus $s_t\le R_\varepsilon^{t+1}/\varepsilon$ by continuity from above. Apply (2.4), first taking $n\to\infty$ and then $t\to\infty$. On a Schur block of size $\le b$ write $T=D+N$ with $D$ diagonal and $N$ strictly upper triangular of norm at most two. Any word with at least $b$ factors $N$ vanishes. Along any subsequence with $\rho\le R<d^{-1/2}$ and $R>0$,
$$
 s_t\le\sum_{j=0}^{\min(t,b-1)}\binom tj 2^j R^{t-j}.
$$
This contradicts the same order of limits.

There is also a one-sided numerical bound with **no indegree assumption**,
$\liminf a_0\ge1/\sqrt d$. Indeed $\|\exp(tT)\|\le e^{ta_0}$ for $t>0$ by differentiating the squared norm of $\exp(tT)f$. In the full space $\exp(tP)$ dominates $t^kP^k/k!$ entrywise. By (2.4) this gives the finite inequality
$$
 e^{2t}+(n-1)e^{2ta_0}\ \ge\ \|\exp(tP)\|_{\rm HS}^2
 \ \ge\ \frac{t^{2k}}{(k!)^2}\frac{n}{d^k}.
$$
Take $n\to\infty$ first at fixed $k$ and $t=k\sqrt d$. Then $\log(k!)=k\log k-k+O(\log(k+1))$ by integral comparison. Letting $k$ increase proves the claim.

For the singular bound take the symmetric bipartite adjacency with blocks $A,A^\top$ and zero diagonal blocks. It is $d$-regular, and its second largest eigenvalue divided by $d$ equals $\sigma$, even if disconnected. For the additive bound use $A+A^\top$, a simple $2d$-regular adjacency by orientation. In either case let the undirected degree be $k$. The second largest eigenvalue is at least
$2\sqrt{k-1}\cos(\pi/(L+2))$ whenever two vertices have distance at least $2L+2$ (infinity allowed). Indeed unfold the ball at each root as the tree of non-backtracking walks through depth $L$. For each level $j$ distribute Euclidean norm $\sin((j+1)\pi/(L+2))$ uniformly on that level, with positive entries. The quotient between consecutive normalized level indicators is $\sqrt{k}$ at the root and $\sqrt{k-1}$ thereafter. The sine recurrence gives the stated lower bound on the Rayleigh quotient. Push entries down by taking at each vertex the square root of the sum of squares over its copies. Over each graph edge the tree edges form a matching, so Cauchy–Schwarz can only increase the quotient. The two pushes have disjoint nonadjacent supports, giving the second-eigenvalue assertion by the variational principle. Fixed-radius balls have bounded size, so every fixed $L$ works eventually. Let $L$ grow. $\square$

### 2.5. Sharpness comparison using one external theorem

This comparison alone invokes [Bordenave and Collins, *Eigenvalues of random lifts and polynomials of random permutation matrices*](https://annals.math.princeton.edu/2019/190-3/p03). The input is strong convergence in probability of independent uniform permutations on the centered space. For each fixed noncommutative polynomial in them and their adjoints, its norm tends to the norm of the same polynomial in the left translations by free generators on $\ell^2$ of the free group. The following deduction specifies precisely what this adds to the self-contained lower bounds.

**Corollary 2.4.** At fixed $q,d\ge2$ there exist simple strong $q$-free balanced sequences attaining both limits in (2.7) simultaneously and satisfying
$$
 \lim_{\varepsilon\downarrow0}\limsup_{n\to\infty} R_\varepsilon=d^{-1/2},
 \qquad \limsup_{n\to\infty}\rho\le d^{-1/2}.                      \tag{2.8}
$$
The first limit also gives sharpness among uniform out-regular walks without requiring balanced indegrees. It says nothing about attaining the bounded-block eigenvalue bound within that subclass.

*Proof.* Take $d$ independent permutations and union their labeled arcs. The probability of no undirected labeled cycles of length $\le q$, including loops and pairs of parallel edges in either orientation, stays bounded away from zero. Here are details. Count each possible simple cycle as a set of distinct constraints $\tau_i(x)=y$, retaining only compatible constraints (distinct inputs and outputs per color). There are finitely many types up to renaming vertices. A type with $v$ vertices and $e_i$ edges of color $i$ has $(n)_v/|\mathrm{Aut}|$ placements, each of probability $\prod_i(n)_{e_i}^{-1}$, using falling factorials. For these cycles $\sum e_i=v$, giving a finite limiting total mean $\lambda$. In any fixed factorial moment of the total count, disjoint placements contribute the corresponding power of $\lambda$ in the limit. Intersecting distinct cycles have union with strictly more edges than vertices in at least one component, hence total contribution $O(1/n)$ by the same formula. The even and odd inclusion-exclusion bounds now squeeze the probability of zero short cycles to $e^{-\lambda}$. Transitivity fails with probability at most $\sum_{j\le n/2,\,j\ge1}\binom nj^{1-d}=o(1)$ by invariant subsets (separate $j=1$ and bound the rest by the $j=2$ term). Finite permutation inverses are positive powers, so transitivity gives strength. We may therefore impose any fixed finite list of norm approximations as well, and pass to a diagonal sequence.

Let $S$ be the sum of free generators divided by $d$. The symmetric block adjacency with off-diagonal blocks $dS,dS^*$ is a forest of $d$-regular trees, since a non-backtracking closed walk would yield a nonempty reduced word. Likewise $2d\,\operatorname{Re}(e^{i\theta}S)$ is the adjacency of the $2d$-regular tree with phases removable by diagonal conjugation along unique paths. The norm on a $k$-regular tree is $2\sqrt{k-1}$. The lower bound follows from the level test above, and the upper by summing $2|ab|\le |a|^2/\sqrt{k-1}+\sqrt{k-1}|b|^2$ on parent-child edges (the root also fits). Thus the singular and rotated real-part norms have the claimed limits. A finite phase mesh suffices up to its mesh error by contraction. Taking finer meshes and using $w_0=\max_\theta\lambda_{\max}(\operatorname{Re}(e^{i\theta}T))$ proves simultaneous sharpness.

Finally $\|S^t\|\le(t+1)d^{-t/2}$. For clarity, convolve a finitely supported vector $f$ by coefficients $c$ on reduced words of length $t$. Group the output by the number $j$ of cancellations. Write the factors as $ab,b^{-1}e$ with $|b|=j$ and $ae$ reduced. The output word determines $a,e$ for fixed $j$, since $|a|=t-j$. Cauchy–Schwarz in $b$ bounds the squared partial output by
$\sum_b|c(ab)|^2\sum_b|f(b^{-1}e)|^2$, retaining reduced input decompositions. Sum over $a,e$ and use uniqueness of each input split to bound the squared norm by $\|c\|_2^2\|f\|_2^2$. Sum the $t+1$ norms and take $c=d^{-t}$ on the $d^t$ positive words. By strong convergence the bound holds in the limit for every fixed power. For any $R>d^{-1/2}$ choose $t$ so that eventually $s_t<R^t$ with fixed slack. Factoring $z^t I-T^t$ gives a uniform resolvent bound $\sum_{j<t}|z|^{t-1-j}/(|z|^t-s_t)$ on $|z|\ge R$. This proves (2.8) with (2.6). $\square$

### 2.6. A normal family at the square-root scale

**Theorem 2.5 (quadratic Cayley walks).** Fix a prime $p>q$, put $r=q-1$, and let $m>2r$, $d=p^m$, $K=\mathbb F_d$. On the additive group $K^{q+1}$ use the $d$ increments
$$
 s(x)=(x,\ x^2+1,\ x^{1+p},\ldots,x^{1+p^r}),\qquad x\in K.
$$
These simple, primitive, $q$-free digraphs have order $n=d^{q+1}$ and
$$
 \sqrt{\frac{n/d-1}{n-1}}\ \le\ \rho=\sigma\ \le\
 \frac{p^{q-1}}{\sqrt d}<1 .
$$
The upper bound is attained whenever $4(q-1)\mid m$. Thus for each fixed $q$ and a fixed choice of $p>q$ this construction realizes the optimal *order* for normal uniform walks at these sizes. The constant can grow with $q$. The lower bound rules out the $1/d$ eigenvalue scale here. Column regularity and $1+qd\le n$ give weighted CH by uniform averaging.

*Proof.* The first coordinate distinguishes the increments. A zero sum with $1\le t\le q$ summands would give the $q\times t$ matrix $X_{ij}=x_j^{p^i}$, $0\le i<q$, satisfying
$$
 X\mathbf1=0,\qquad XX^\top=-t I_q .
$$
Indeed for $i\le k$ the Gram entry is $(\sum_j x_j^{1+p^{k-i}})^{p^i}$. The rank is at most $t-1$, whereas $-t$ is invertible. This also excludes loops.

Write $\operatorname{Tr}(x)=\sum_{i=0}^{m-1}x^{p^i}$, and $e(u)=\exp(2\pi i u/p)$ on $\mathbb F_p$. The trace is a nonzero linear functional by its polynomial degree, so the pairing $\operatorname{Tr}(xy)$ is nondegenerate by field division. The characters obtained by pairing with all coefficient vectors are orthogonal by translation, hence a basis. Consequently $P$ is normal and its eigenvalues are
$$
 \frac{e(\operatorname{Tr}a_0)}d\sum_{x\in K}
 e\big(Q(x)+\operatorname{Tr}(bx)\big),\qquad
 Q(x)=\operatorname{Tr}\sum_{j=0}^r a_j x^{1+p^j}.
$$
When all $a_j=0$, a nonconstant character gives zero. Otherwise the polar form $Q(x+h)-Q(x)-Q(h)$ equals $\operatorname{Tr}(x L(h))$ by invariance of trace under Frobenius, where
$$
 L(h)=2a_0h+\sum_{j=1}^r\left(a_j h^{p^j}+(a_j h)^{p^{m-j}}\right).
$$
Raising to $p^r$ and using $h^{p^m}=h$ gives an ordinary nonzero polynomial of degree at most $p^{2r}$, since the Frobenius indices $r,r\pm j$ are distinct and $p$ is odd. Thus $|\ker L|\le p^{2r}$. In the squared absolute sum, set the two variables to $x+h,x$ and sum first over $x$. Orthogonality leaves
$$
 d\sum_{h\in\ker L} e(\operatorname{Tr}(bh))
 \in\{0,d|\ker L|\},
$$
because $2Q(h)=\operatorname{Tr}(h L(h))$. This proves the upper bound. For $a_r=1$ and all other coefficients including $b$ zero, the radical equation after powering is $h^{p^{2r}}=-h$. All $p^{2r}$ roots are distinct and satisfy $h^{p^{4r}}=h$, proving the asserted equality when $4r\mid m$. Strict contraction on the centered space gives convergence to the uniform projection, hence primitivity. Finally $\sum_{k\ne0}|\lambda_k|^2=n/d-1$ by the squared Frobenius norm, proving the lower bound. $\square$

For any starting point the $t$-step law $\mu_t$ has support size at most $d^t$, so $\|\mu_t-U\|_{\rm TV}\ge 1-d^t/n$ for uniform $U$. Conversely character orthogonality gives
$$
 4\|\mu_{q+2}-U\|_{\rm TV}^2\le\chi^2(\mu_{q+2}\|U)
 \le(n-1)\sigma^{2(q+2)}\le p^{2(q-1)(q+2)}/d .
$$
Thus at fixed $p,q$ as $m\to\infty$ the distance tends to one through time $q$ and to zero by $q+2$.

## 3. Stationary mixing and the weighted score

### 3.1. Set mixing and conductance

For sets $S,U$ put $p_t(S,U)=\sum_{x\in S}\pi_x P^t(x,U)$ and $b(S)=\pi(S)(1-\pi(S))$.

**Proposition 3.1.** For every stationary chain
$$
 |p_t(S,U)-\pi(S)\pi(U)|\le s_t\sqrt{b(S)b(U)},\qquad
 s_t\le \min(\sigma^t,\sqrt{E_t}).
$$
The constant $s_t$ is optimal over centered functions of unit variance. For sets the bound can also be exact (§7). For $\pi(S)>0$, the $t$-step image $U$ of $S$ satisfies
$$
 \pi(U)\ge \frac{\pi(S)}{\pi(S)+s_t^2(1-\pi(S))}.
$$
Indeed the discrepancy is the inner product of the centered indicators with $T^t$ between them. Apply Cauchy–Schwarz, with optimal vectors given by a singular pair. For the image, $p_t(S,U)=\pi(S)$ and rearranging proves the bound. The power norm retains the effects of nonnormality. For instance the circle estimate of §2.4 also bounds it by $R_\varepsilon^{t+1}/\varepsilon$.

Define $\Phi=\min_{0<\pi(S)\le1/2} p_1(S,S^c)/\pi(S)$. Then
$$
 \frac{1-s_t}{2t}\le\Phi,\qquad
 \frac{\Phi^2}{2}\le 1-a_0\le 2\Phi,\qquad
 \|P_\alpha|_H\|^2\le1-2\alpha(1-\alpha)(1-a_0).                  \tag{3.1}
$$
The first bound for $t\ge1$ follows by comparing the $t$-step exit with a union of $t$ stationary one-step exits. For the middle bounds use symmetric flow $c_{xy}=(\pi_xP_{xy}+\pi_yP_{yx})/2$, with the same cut flows by stationarity. The energy $\mathcal E(f)=\frac12\sum c_{xy}|f_x-f_y|^2$ has minimum quotient by variance $1-a_0$. Testing an indicator gives the upper bound. For nonnegative $g$ supported on mass at most half, integration of level cuts gives
$$
 \Phi\|g\|_2^2\le\tfrac12\sum c_{xy}|g_x^2-g_y^2|
 \le\sqrt{2\mathcal E(g)}\|g\|_2.
$$
Apply to the positive and negative parts of a real centered $f$ minus a median. Their energies sum to at most $\mathcal E(f)$ and their squared norms to at least $\|f\|_2^2$. A real minimizing vector exists by symmetry. The lazy bound follows by expanding a squared norm and using contraction.

### 3.2. An optimized short-walk certificate

For positive probability $p$ write $p^{\neg y}$ for $p$ conditioned off $y$. Use any stochastic $Q$ whose row $y$ is supported on
$$
       F_y=\{x:1\le\delta(y,x)\le q-1\}.
$$
No common stopping rule or stationary law is required. Write $\operatorname{TV}(\mu,\nu)=\tfrac12\sum|\mu-\nu|$, $\chi^2(\mu\|\nu)=\sum\mu^2/\nu-1$ and $D(\mu\|\nu)=\sum\mu\log(\mu/\nu)$, with zero coordinates of both laws omitted and positive mass over zero costing infinity.

**Theorem 3.2 (sharp thresholds for this certificate).** Each of the following conditions proves (1.1) simultaneously for all weights when imposed at every $y$ with the same $p$.
$$
 \operatorname{TV}(Q_y,p^{\neg y})\le1/q,\qquad
 \chi^2(Q_y\|p^{\neg y})\le1/(q-1),\qquad
 D(Q_y\|p^{\neg y})\le\log(q/(q-1)).                                \tag{3.2}
$$
The row may use any one of the three. With $f_y=p(F_y)/(1-p_y)$ the exact minima over admissible rows are respectively $1-f_y,f_y^{-1}-1,-\log f_y$, attained together. Thus the best possible test for this $p$ is precisely
$$
                         p(F_y)\ge (1-1/q)(1-p_y)\quad\forall y .    \tag{3.3}
$$
Existence of such a positive $p$ can be tested by maximizing its smallest entry under the linear conditions (3.3) and normalization.

*Proof.* For a probability restricted to a set of reference mass $f$, the omitted mass lower bounds TV. Cauchy–Schwarz on the set gives the chi-square bound. For entropy condition the reference on the set, leaving a nonnegative divergence plus $-\log f$ by Jensen. The conditioned reference realizes all three minima. By girth $I(y)\cap F_y=\varnothing$, so (3.3) gives $q p(I(y))\le1-p_y$, exactly the required dual inequality. $\square$

On $I(qd+1,d)$ with uniform $p$, $F_y$ consists of offsets $1,\ldots,(q-1)d$, and the omitted off-root set is exactly $I(y)$. All thresholds are equalities for the optimized row. Thus each conversion from support to divergence and then score is sharp. Longer directed cycles of order $n>q+1$ illustrate the loss. Summing (3.3) would require $q-1\ge(1-1/q)(n-1)$, impossible, though uniform averaging proves CH. This is a certificate threshold, with no assertion that every graph satisfying CH must pass it.

**Theorem 3.2a (exactness after saturation).** Call a digraph saturated if adding any missing nonloop arc destroys $\mathrm{QFree}(q)$. On a saturated graph with no sink, (1.1) is equivalent to existence of a probability $p$, now allowed to have zero entries, passing any of the three optimized tests (3.2). Equivalently it suffices to find a nonnegative solution of (3.3) of total one. Consequently a proof of this feasibility statement on all saturated sinkless graphs suffices for unrestricted weighted CH at the same $q$.

*Proof.* For $x\ne y$, if $x\to y$ is absent, a short cycle created by inserting it must use it once and completes it with a walk $y\leadsto x$ of length at most $q-1$. The converse follows from girth. Thus
$$
                 F_y=V\setminus(\{y\}\cup I(y)).
$$
Condition (3.3) is exactly $M^\top p\le\mathbf1$. No such $p$ can be concentrated at one vertex, since any successor of that vertex would have dual cost at least $q$. Hence each $p^{\neg y}$ is defined and $p(F_y)>0$. Condition on $F_y$ as before, retaining the conventions on zero mass. To prove necessity of a dual law, consider the compact convex hull of the rows of $M$. If disjoint from $\{z:z\le\mathbf1\}$, choose nearest points $c,z$ in the hull and this closed set. Here $z_i=\min(c_i,1)$, so $w=c-z\ge0$ is nonzero. Minimizing along each segment in the hull gives $r\cdot w\ge c\cdot w=\sum w_i+\|w\|_2^2$ for every row $r$, contradicting (1.1). Finally any graph can be saturated by finitely many arc additions, and a certificate on the enlargement works on the original by nonnegativity. $\square$

**Why zero masses matter.** In a tight interval replace each vertex by two ordered vertices $a_i\to b_i$ with complete joins on base arcs. The graph is strong and $q$-free by projection. It is saturated by the interval distance property between cells and the existing arc inside each cell. Write $m_i=p_{a_i}+p_{b_i}$. The column $b_i$ requires
$$
             m_i+(q-1)p_{a_i}+q\sum_{j\in I_{\rm base}(i)}m_j\le1.
$$
Summing over cells forces every $p_{a_i}=0$ since $1+qd$ is the base order. Uniform probability on the $b_i$ works, and using that same probability as score weights also gives equality. In particular imposing strict positivity in the optimized test would lose genuine tight examples.

**Corollary 3.3 (one ordinary walk).** With $p=\pi$ choose $Q=P^t$ for any $1\le t\le q-1$. The chi-square test becomes
$$
 (1-\pi_y)(1+\chi^2(P^t_y\|\pi))\le q/(q-1)\quad\forall y .           \tag{3.4}
$$
In particular it suffices that
$$
 \sigma^{2(q-1)}\le
 \min_y\frac{\pi_y[1+(q-1)\pi_y]}{(q-1)(1-\pi_y)^2}.                \tag{3.5}
$$
Indeed the chi-square relative to $\pi$ is at most $s_t^2(1-\pi_y)/\pi_y$ by applying the adjoint to the initial centered density. Choose $t=q-1$. One may use $s_{q-1}^2$ directly in (3.5), or the squared norm of any convex combination of $T,\ldots,T^{q-1}$ by (3.4) with the corresponding mixture. A different sufficient test follows by applying the image estimate to $S=O(y)$ at time $q-2$. With $a=\pi(O(y))$, $b=\pi_y+\pi(I(y))$, the image avoids this entire mass $b$. Hence
$$
 \frac{ab}{(1-a)(1-b)}\le s_{q-2}^2 .
$$
If the right side is at most $\frac{a}{1-a}\frac{1+(q-1)\pi_y}{(q-1)(1-\pi_y)}$ at every $y$, then $b\le\pi_y+(1-\pi_y)/q$, proving the same dual bound. This includes $s_0=1$. Dependence on local mass in these tests is significant (§7.4).

### 3.3. A dispersion criterion with a second stationary law

Here a proposed $w$ determines the metric, but the walk used to measure mixing can be the ordinary uniform outgoing walk. The zero vector is immediate. Delete zero weights and restrict to any sink component there. The surviving scores are unchanged and the total mass can only decrease. If the minimum score there is zero the assertion holds. Otherwise scale by this minimum so that $s=Mw\ge\mathbf1$, and put $W=\sum w_i$. A singleton component is immediate. On larger components let
$$
 K=D_s^{-1} M D_w,\quad \nu^\top K=\nu^\top,\quad
 u_i=w_i/s_i,\quad S_2=\sum_i u_i^2,\quad C=K|_{\mathbf1^\perp\subset L^2(\nu)} .
$$
For any stochastic $Q$ write $\bar Q=\nu^\top Q$ and define
$$
 \mathcal V_\nu(Q)=\sum_{xy}\frac{\nu_x}{\nu_y}(Q_{xy}-\bar Q_y)^2
 =\sum_x\nu_x\chi^2(Q_x\|\nu)-\chi^2(\bar Q\|\nu).
$$

**Theorem 3.4.** Each stochastic $Q$ supported on positive walk lengths through $q-1$ satisfies
$$
 1\le [qW-1-(q-1)S_2]\,\mathcal V_\nu(Q).                            \tag{3.6}
$$
Thus $(q-1)(1-S_2)\mathcal V_\nu(Q)\le1$ proves $W\ge1$. For *any* arc-supported stochastic $P$, another sufficient condition, when $S_2<1$, is
$$
 \sum_{t=1}^{q}\sum_x \nu_x\chi^2(P^t_x\|\nu)
 \le \frac1{1-S_2}+\frac1{n-1}.                                     \tag{3.7}
$$
Here $n$ denotes the component order. The case $S_2\ge1$ already gives $W\ge1$ by $u_i\le w_i$.

*Proof.* As in [Pillar 2, Lemma 4](../astra_datg2_nonnormal_operator_resolvent_lovasz_allq/report.md), binary adjacency gives
$K_{ij}^2=q(w_j/s_i)K_{ij}-(q-1)\delta_{ij}u_i^2$.
Sum against $\nu_i/\nu_j$, use $s_i\ge1$ and stationarity, and subtract the constant block. This gives $\|C\|_{\rm HS}^2\le qW-1-(q-1)S_2$. In the orthogonal constant/centered decomposition, $Q$ is upper block triangular, with centered compression $B$ of squared Hilbert–Schmidt norm $\mathcal V_\nu(Q)$, since centering its output subtracts $\bar Q$. Every term in $\operatorname{tr}(KQ)$ requires a return of length $1,\ldots,q$, including when $K$ holds. Hence $1=-\operatorname{tr}(CB)$, proving (3.6). Under $W<1$, each of the first $q-1$ times would have $\mathcal V_\nu(P^t)>1/((q-1)(1-S_2))$. At the final time the compression has trace $-1$ by girth and thus squared norm at least $1/(n-1)$. Sum and discard the nonnegative subtracted divergences to contradict (3.7). $\square$

**Diagonal refinement and sharpness.** If length zero is also allowed in $Q$, the identical proof replaces the left side of (3.6) by
$(1-\sum_i u_i Q_{ii})^2$, since only the two diagonal factors can return. Thus
$$
 (q-1)(1-S_2)\mathcal V_\nu(Q)\le
          (1-\textstyle\sum_i u_i Q_{ii})^2,\qquad \mathcal V_\nu(Q)>0
 \quad\Longrightarrow\quad W\ge1.                                    \tag{3.8}
$$
This version attains equality throughout the tight intervals. With $w_i=1/n$ take
$Q=(J-M^\top/q)/(n-d-1/q)$, where $J$ is all ones. Its support is exactly the root and $F_y$ in each row. It is doubly stochastic, $K=M/n$, and its centered compression is a nonzero negative multiple of $C^*$, giving equality in the cross trace. This identifies the same sharp direction as the two-sided projection in [Pillar 2, §8](../astra_datg2_nonnormal_operator_resolvent_lovasz_allq/report.md). The unoptimized sum (3.7) can be very lossy. For instance on the same intervals its first summand alone is $n/d-1$ for the ordinary walk.

This gives a test for the specified weight. For a graph-wide sufficient test it suffices to check positive $w=M_H^{-1}\mathbf1$ on each strongly connected induced subgraph $H$ where this vector is positive. To see this, choose an induced violation of least order and maximize the minimum score $t$ on the probability simplex at an extreme optimum of the linear program in $(w,t)$. Such an optimum exists by compactness of the optimal face. No coordinate can vanish by minimality, and a proper sink component would itself violate after renormalizing. All scores bind, since fewer equalities together with normalization would admit a nonzero two-sided feasible direction. Now scale by $t>1$. The inverse exists since $\det M_H\equiv1\bmod q$. The resulting mass is below one, so no sufficient test can pass there.

A single check is also possible on the reverse graph if $w=M^{-\top}\mathbf1>0$. Proving $W\ge1$ there produces the original dual $p=w/W$. For a graph regular in both directions the simpler estimate (2.3) suffices whenever
$$
 (q-1)\rho^{q-2}<1,\qquad\text{or}\qquad E_{q-1}<1/(q-1).
$$
Indeed each alternative forces $E_1>q-1$ and hence $n>qd$, so uniform averaging works. At the endpoint $q=2$ the orientation count $2nd\le n(n-1)$ covers regular graphs, and $w^\top Mw\le(\sum w)^2$ by orientation covers arbitrary weights. No fixed-degree argument here transfers a uniform law to unequal scores without a certificate.

## 4. Directed line operators, determinants and shortcuts

### 4.1. What survives the change of state space

Write $\mathcal P_r$ for directed walks $(x_0,\ldots,x_r)$ of $r$ edges, with $\mathcal P_0=V$. Given an arc matrix $Z$ (in particular $A$ or $P$), set
$$
 (B_r f)(x_0,\ldots,x_r)=
 \sum_{x_r\to z}Z_{x_rz} f(x_1,\ldots,x_r,z),\qquad B_0=Z .
$$
For $1\le r\le q-1$ every allowed extended window is simple. Forbidding all repeated vertices in that window removes no transition. In particular the edge version is exactly the directed Hashimoto operator. Longer unconstrained memories use walks. An imposed ban on forward shortcuts is a different restriction.

**Theorem 4.1 (transfer).** For all unconstrained memories, including the non-repeating range just specified,
$$
 \det(I-u B_r)=\det(I-uZ),\quad \operatorname{tr}B_r^k=\operatorname{tr}Z^k
 \ (k\ge1),\quad B_r^r=EC,\quad CE=Z^r.                            \tag{4.1}
$$
Here $E$ pulls a vertex function back by the last vertex and $Cf(x)$ sums $f$ over walks starting at $x$, with the product of the $r$ edge weights. In particular
$$
 (I-uB_r)^{-1}=\sum_{j=0}^{r-1}u^jB_r^j+u^r E(I-uZ)^{-1}C .          \tag{4.2}
$$

*Proof.* A closed walk of $k$ shifts with a specified start is precisely a $k$-periodic word read with its specified origin, also when $k<r$. The product uses each prescribed edge in the period once. Alternatively factor $B_r=UV$, where $U$ pulls back by dropping the first vertex and $V$ sums over one appended edge. Then $VU=B_{r-1}$. Eliminating the two diagonal blocks of $\left(\begin{smallmatrix}I&uU\\V&I\end{smallmatrix}\right)$ in opposite orders gives equality of determinants. After $r$ shifts the initial state contributes only its endpoint, proving the last two identities. Since $B_r E=EZ$, the geometric series gives (4.2). The determinant is $1+O(u^{q+1})$ formally, by $\log\det(I-uZ)=-\sum_{k\ge1}\operatorname{tr}(Z^k)u^k/k$ from triangularization. $\square$

For a matrix $S$ selecting transitions with a forward shortcut, for example $S_{xy}=(B_r)_{xy}[x_0\to y_r]$ on overlapping states, one obtains the explicit correction
$$
 \det(I-u(B_r-zS))=\det(I-uZ)
 \det\!\left(I+uz\left[\sum_{j<r}u^jB_r^j+u^r E(I-uZ)^{-1}C\right]S\right).
$$
It is just factorization over rational functions, so apparent poles cancel in the product. The coefficient linear in $z$ in the second determinant is $\sum_{k\ge1}u^k\operatorname{tr}(B_r^{k-1}S)$. Every trace in the logarithm of the modified determinant still vanishes through $q$ by projection. The correction can matter later. For instance on $I(2q+1,2)$ mark two successive unit steps at memory one. The all-unit circuit of length $2q+1$ is lost at $z=1$, strictly decreasing that adjacency trace. In contrast a correction selecting reversals or window repetitions is the zero matrix in the specified range. This distinguishes the forward bypasses of [Pillar 6](../astra_datg6_first_return_cohomology_and_positive_cocycles_allq/report.md) from forbidden returns.

### 4.2. Exact spectra under substitution

On $I(n,d)$, $n=qd+1$, the eigenvalues of the adjacency lift are $\sum_{a=1}^d e^{2\pi i ka/n}$, $0\le k<n$, plus $nd^r-n$ zeros by (4.1) and character orthogonality. Divide by $d$ for the walk. For unequal cells in $G[H_1,\ldots,H_l]$, each base arc denotes a complete join. Erasing internal steps of a mixed closed walk gives a positive closed walk downstairs, so $q$-freeness is preserved when it holds for base and cells.

The following formula covers even nonregular cells, extending the adjacency calculation of [Pillar 8, §3](../astra_datg8_directed_zeta_functions_and_dynamical_entropy_allq/report.md) to outgoing normalization. Write $A_i$ for the internal adjacency, $G$ also for base adjacency, $U$ for the matrix of cell indicator columns, and $D=\bigoplus_i D_i$ equal to identity or the diagonal of reciprocal **total** outdegrees for the walk (assumed positive). Set
$$
 Z=D(\bigoplus_i A_i+UGU^\top),\quad F_i=I-uD_iA_i,\quad
 c_i=\mathbf1^\top F_i^{-1}D_i\mathbf1 .
$$
Then the full spectrum, with the dimension of the chosen state space supplying the zero multiplicity, is specified by
$$
 \det(I-u B_r(Z))=\prod_i\det F_i\cdot
            \det(I-u G\operatorname{diag}(c_i)).                    \tag{4.3}
$$
Factor out the block diagonal $F_i$ and move the rectangular factors across the determinant as above. Evaluate the resulting polynomial **after cancellation**. For internally out-regular cells of sizes $m_i$ and degrees $e_i$, write $D_i=h_i I$. The explicit vertex list consists of the eigenvalues of
$\operatorname{diag}(h_i)(\operatorname{diag}(e_i)+G\operatorname{diag}(m_i))$
and all spectra of $h_iA_i$ with one copy of $h_i e_i$ deleted per cell. Indeed the quotient on cell constants has the displayed matrix and the remaining quotient modulo constants sees only the internal matrices. This uses no diagonalizability assumption. Section 6 computes the regular towers further.

### 4.3. What a line certificate can certify

For a strong graph the nonzero generalized eigenspaces are exactly the pulls by $E$, since the image of $B_r^r$ is in $\operatorname{im}E$ and $E$ is injective. In particular a right Perron function just reads the last vertex. For Perron root $\lambda>0$ and left eigenvector $l^\top$ the lift is $\lambda^{-r}l^\top C$, since $CB_r=ZC$ and $CE=Z^r$. Its push by $E$ is $l^\top$. Thus nonzero spectral data and these pushed Perron tests give no improvement. For the stochastic version, under the stationary path law the pullback is an isometry. For $r\ge1$ a function of the first vertex is shifted to the same function of the second, so the line singular norm on centered functions is **one**.

There is an exact distinction for the game. With $Z=A$, a path probability $h$ satisfies
$$
 h^\top(I+qB_r)E\le\mathbf1^\top
 \quad\Longleftrightarrow\quad (E^\top h)^\top M\le\mathbf1^\top.
$$
Every vertex law lifts on a strong graph, so these tests are equivalent. Ordinary weighted CH on the line graph itself always holds here. If there is a cycle, take the uniform distribution on the path states following one simple cycle of length $g>q$. Their last vertices are distinct. A given path state receives from at most one selected state, since its penultimate vertex fixes the predecessor's endpoint. The dual score is at most $(1+q)/g$. In the acyclic case a nonempty line graph has a sink. The unprojected line inequality bounds each path column separately, whereas the vertex test sums columns over each terminal fiber. For example on a $d$-regular interval with $d>1$ take the cycle of length $q+1$ with steps $d,\ldots,d,1$. Its terminal law puts $1/(q+1)$ on each cycle vertex. On this tight regular graph any successful vertex dual must be uniform, since the mean score is one and $M$ is invertible. The cycle law therefore fails the projected test even though it works on paths.

## 5. Mixing before and after the first possible return

For each distance take the worst starting vertex. The mixing time at tolerance $\epsilon$ is the first integer time from which the distance stays at most $\epsilon$, possibly infinity. We require diverging mixing times for cutoff and asymptotic ratio one between times at any two fixed interior levels (for unbounded distances use fixed positive levels). A window bounds their differences for fixed levels. For directed transport use $W(\mu,\nu)=\min_\gamma\sum\gamma_{xy}\delta(x,y)$ over couplings, always specifying the order of laws.

**Theorem 5.1 (support, entropy and directed transport).** Let $\mu=P^t(x,\cdot)$ and $1\le t\le q$. It vanishes on
$B=\{y:\delta(y,x)\le q-t\}$.
Put $b=\pi(B)$, or take the larger mass of the whole missing support. Then
$$
 \operatorname{TV}(\mu,\pi)\ge b,\quad
 \chi^2(\mu\|\pi)\ge b/(1-b),\quad D(\mu\|\pi)\ge-\log(1-b),\quad
 D(\pi\|\mu)=\infty .                                               \tag{5.1}
$$
For the first three, conditioning $\pi$ off the missing set gives simultaneous equality in the support bounds. In particular a uniform stationary walk of outdegree at most $d$ has entropy at most $\log\min(d^t,n-|B|)$ and TV at least $1-\min(d^t,n-|B|)/n$. Also
$$
 (q+1-t)\pi_x\le W(\mu,\pi),\qquad
 \operatorname{TV}(\mu,\pi)\le W(\mu,\pi)\le \operatorname{diam}(D)\operatorname{TV}(\mu,\pi).
$$
Indeed concatenation would close a forbidden walk. Apply the conditioning proof of (3.2), count possible paths and use entropy maximization by uniformity (Jensen). The mass arriving at $x$ must travel at least $q+1-t$ steps. In any coupling at least TV mass moves, and matching common mass first proves the upper bound. On a directed cycle of length $q+1$ the full-support-complement bounds are equalities at every indicated time. Another consequence is $\pi_x\le1/(q+1)$ by counting occurrences of $x$ among $q+1$ distinct consecutive stationary states.

For the lazy law $\mu_\alpha=P_\alpha^t(x,\cdot)$ at these times, $\mu_\alpha(x)=\alpha^t$, and the rest of $B$ has mass zero. In particular
$$
 \begin{aligned}
 \operatorname{TV}(\mu_\alpha,\pi)&\ge \max\{b-\pi_x,|\alpha^t-b|,|\alpha^t-\pi_x|\},\\
 1+\chi^2(\mu_\alpha\|\pi)&\ge\alpha^{2t}/\pi_x+(1-\alpha^t)^2/(1-b),\\
 D(\mu_\alpha\|\pi)&\ge\alpha^t\log(\alpha^t/\pi_x)
 +(1-\alpha^t)\log((1-\alpha^t)/(1-b)).
 \end{aligned}
$$
Here use the original ball for $b$. Delete holds and aggregate the three sets $\{x\},B\setminus\{x\},B^c$ by Cauchy–Schwarz and Jensen. At least $(\pi_x-\alpha^t)_+$ entering $x$ still travels distance $\ge q+1-t$.

**Upper bounds and their limitations.** With $\pi_*=\min_x\pi_x$ and $d_P(t)$ worst TV, for every $t\ge0$,
$$
 \tfrac12\rho^t\le d_P(t)\le
 \tfrac12\max_x\sqrt{\chi^2(P^t_x\|\pi)}
 \le \tfrac12\sqrt{\pi_*^{-1}-1}\,s_t,\qquad
 D(\mu\|\pi)\le\log(1+\chi^2(\mu\|\pi)).                            \tag{5.2}
$$
The first inequality tests an eigenfunction of supremum norm one at a maximizing point. The others use Cauchy–Schwarz, adjoint contraction as in (3.4), and Jensen under $\mu$. The averaged chi-square is exactly $E_t$. For any $l$ with $s_l<1$, replace $s_t$ by $s_l^{\lfloor t/l\rfloor}$. In particular $t_{\rm mix}(\epsilon)$ in TV is at most $lk$ as soon as $s_l^k\sqrt{1/\pi_*-1}\le2\epsilon$. These bounds apply to the lazy chain with its own spectrum and (3.1). Alternatively
$P_\alpha^t=\sum_j\binom tj(1-\alpha)^j\alpha^{t-j}P^j$,
so the corresponding binomial averages bound TV, chi-square, KL and transport from above by convexity. For any set $S$ of mass at most half, starting with $\pi$ conditioned on $S$ costs at most $t\,p_1(S,S^c)/\pi(S)$ in exit probability by a stationary union bound. Thus $d_P(t)\ge1/2-t\Phi$. Periodic examples show that finiteness of nonlazy mixing cannot be assumed.

Finally let $\tau=\max_{x\to y}W(P_x,P_y)$. Along a shortest path the triangle inequality gives $W(P_x,P_y)\le\tau\delta(x,y)$ for all pairs (glue consecutive optimal couplings by conditioning). Applying these couplings after an optimal initial coupling gives $W(\mu P,\nu P)\le\tau W(\mu,\nu)$. Hence if $\tau<1$, worst directed distance to stationarity is at most $\operatorname{diam}(D)\tau^t$, or $\operatorname{diam}(D)(\alpha+(1-\alpha)\tau)^t$ with holds. This is the finite-step transport connection with [Pillar 7](../astra_datg7_directed_ricci_curvature_and_magnitude_allq/report.md). The hypothesis is optional. Sections 6 and 7 give profiles where a one-step bound loses substantial information.

## 6. Tight intervals and their iterated substitutions

Write $n=qd+1$, $d\ge1$, and $D_m=I(n,d)^{\circ m}$ on $N=n^m$ words of length $m$ over $\mathbb Z/n$. An arc increases the first differing digit by one of $1,\ldots,d$ and has unrestricted suffix. The first digit changed anywhere on a closed walk would have to advance by a positive multiple of $n$, impossible in at most $q$ steps. The graph is strong since first-digit steps can reach any desired first digit, including a full circuit, and reset the suffix. It is in- and out-regular of degree $b_m=d\sum_{j=1}^m n^{m-j}=(N-1)/q$. Thus uniform rows certify weighted CH by averaging, with equality for uniform weights. All starting points are translates. Write $P_m$ for the outgoing walk, $P_{m,\alpha}=\alpha I+(1-\alpha)P_m$ for fixed $0\le\alpha<1$, $U$ for uniform law on the relevant space, and $V_{m,\alpha}(t)$ for TV from stationarity.

### 6.1. Exact finite profiles

**Proposition 6.1.** Put $\zeta=e^{2\pi i/n}$ and $\lambda_k=d^{-1}\sum_{a=1}^d\zeta^{ka}$. For $m=1$ and $\alpha=0$,
$$
 \rho=\sigma=\max_{k\ne0}|\lambda_k|
 =\frac{\sin(\pi d/n)}{d\sin(\pi/n)} .
$$
For $d\ge2$ only $k=\pm1$ maximize. At fixed $q$ the limit as $d\to\infty$ is $\sin(\pi/q)/(\pi/q)$. At fixed $d\ge2$, $1-\rho\sim\pi^2(d^2-1)/(6n^2)$ as $q\to\infty$.

Indeed the walk is diagonal in the orthogonal character basis. By the geometric sum the modulus is $|\sin(dx)|/(d\sin x)$ for $x=\pi\min(k,n-k)/n$, as in [Pillar 2, §7](../astra_datg2_nonnormal_operator_resolvent_lovasz_allq/report.md). On $(0,\pi/d)$ it decreases strictly since $x\cot x$ decreases there and up to $\pi$. At $x=\pi/n$ it exceeds $2/\pi$ by concavity of sine on $[0,\pi/2]$. For $\pi/d\le x\le\pi/2$ it is at most $1/(d\sin(\pi/d))\le1/2$. The limits follow by Taylor expansion. For $d=1$ all moduli equal one.

On words, let $j$ be the last nonzero frequency and $k\ne0$ its value. Each such pair gives $n^{j-1}$ characters with eigenvalue
$$
 \theta_{j,k}=\alpha+(1-\alpha)
 \frac{n^{m-j}-1+(n-1)n^{m-j}\lambda_k}{N-1}.                    \tag{6.1}
$$
In fact a move at an earlier digit averages that character to zero, a later move preserves it, and a move at $j$ multiplies it in expectation by $\lambda_k$. Thus the stationary operators are normal and $\rho=\sigma=\max_{j,k}|\theta_{j,k}|$. With $\mu_t=P_{m,\alpha}^t(0,\cdot)$, orthogonality gives
$$
 \begin{aligned}
 N\mu_t(x)-1
 &=\sum_{j=1}^m n^{j-1}\mathbf1_{x_1=\cdots=x_{j-1}=0}
       \sum_{k=1}^{n-1}\theta_{j,k}^t\zeta^{-kx_j},\\
 V_{m,\alpha}(t)&=\frac1{2N}\sum_x |N\mu_t(x)-1|,\qquad
 \chi^2(\mu_t\|U)=\sum_{j=1}^m n^{j-1}\sum_{k=1}^{n-1}|\theta_{j,k}|^{2t}.
 \end{aligned}                                                     \tag{6.2}
$$
For a single digit, $\mu_t(a)$ is the coefficient of $z^a$ in $(\alpha+(1-\alpha)(z+\cdots+z^d)/d)^t$ modulo $z^n-1$. In particular for $1\le t\le q$ without holds the support is the full integer interval $[t,td]$.

The first digit alone follows the single-digit chain with holding probability
$$
 \beta=\alpha+(1-\alpha)\frac{n^{m-1}-1}{N-1}.
$$
Conditionally on any first-digit move, the suffix becomes uniform and stays so, even given the sequence of first-digit moves. Only the fiber of zero can have a nonuniform suffix. Replacing its conditional law by uniform costs at most $\beta^t$ in TV by coupling on the event of no first-digit move. The change in overlap with stationarity is at most the stationary mass of the fiber. Thus
$$
 0\le V_{m,\alpha}(t)-V_{1,\beta}(t)\le\min(\beta^t,1/n).            \tag{6.3}
$$

### 6.2. A diffusive profile at growing forbidden length

**Theorem 6.2.** Let $q\to\infty$ with arbitrary $d=d(q)$ and $m=m(q)$. Exclude the deterministic case $(d,m,\alpha)=(1,1,0)$, where TV is always $1-1/n$. For the integer first-digit displacement $Y$ the variance and time scale are
$$
 v=(1-\beta)\frac{d^2-1}{12}+\beta(1-\beta)\frac{(d+1)^2}{4},
 \qquad T=n^2/v.
$$
For each $s>0$,
$$
 V_{m,\alpha}(\lfloor sT\rfloor)\longrightarrow
 F(s)=\tfrac12\int_0^1|h_s(x)-1|\,dx,\qquad
 h_s(x)=\sum_{k\in\mathbb Z} e^{-2\pi^2 k^2s}e^{2\pi ikx}.          \tag{6.4}
$$
Consequently $t_{\rm mix}(\varepsilon)/T\to F^{-1}(\varepsilon)$ for $0<\varepsilon<1$. The window between any two fixed distinct TV levels has order $T$, ruling out cutoff. For $d\ge2$, $T$ has order $q^2$ with constants depending only on $\alpha$. When $d=1$, $\alpha=0$ and $m\ge2$, the rare suffix moves give $T\sim n^3$.

*Proof.* Write $\phi_k=\mathbb E e^{2\pi ikY/n}$ and center its phase by the mean of $Y$. For fixed $k$, Taylor expansion gives
$$
 e^{-2\pi ik\mathbb EY/n}\phi_k
 =1-2\pi^2 k^2v/n^2+O_k(dv/n^3),
$$
since the centered third absolute moment is at most $dv$. As $d/n\to0$, the centered $t=\lfloor sT\rfloor$ power tends to $e^{-2\pi^2 k^2 s}$. For signed frequency representatives $|k|\le n/2$ with $|k|\le n/(2d)$, an independent copy $Y'$ and $1-\cos u\ge 2u^2/\pi^2$ for $|u|\le\pi$ give
$$
 1-|\phi_k|^2=\mathbb E[1-\cos(2\pi k(Y-Y')/n)]\ge16k^2v/n^2 .
$$
These powers have a summable Gaussian majorant for large $q$. This already covers $d=1$.

For $d\ge2$ there may be arbitrarily many high modes. Remove from the law the subprobability with fewer than two first-digit moves. Its mass $e_t=\beta^t+t(1-\beta)\beta^{t-1}$ is exponentially small in $t$ since $\beta\le \alpha+(1-\alpha)/n$ and $t\gtrsim q^2$. Removing it changes the $O(q)$ low coefficients by at most $e_t$ each. Above $n/(2d)$ the geometric sum gives $|\lambda_k|\le1/(d\sin(\pi/(2d)))\le r=1/\sqrt2$. Since $\sum_k|\lambda_k|^2=n/d$, the sum of absolute high coefficients of the remaining measure is at most
$$
 \frac{n}{dr^2}(\beta+(1-\beta)r)^t=o(1)
$$
by binomial expansion starting at two moves. Fourier inversion now approximates the remaining density relative to $U$ uniformly by $h_s((x-t\mathbb EY)/n)$. The removed mass is negligible in $L^1$. Translated mesh sums converge to the same integral, proving (6.4) by (6.3).

The periodized centered Gaussian of variance $s$ has these Fourier coefficients by the Gaussian integral. Hence $h_s$ is positive, has integral one and concentrates at zero as $s\downarrow0$. This gives $F(0+)=1$. Absolute convergence gives continuity on positive times and $F(\infty)=0$. Convolution with the strictly positive $h_u$ strictly contracts the $L^1$ norm of the nonzero sign-changing function $h_s-1$ for $u>0$. Monotonicity of finite TV then gives the inverse-profile assertion. The stated scales follow directly from $v$, using $(n^{m-1}-1)/(N-1)\sim1/n$ uniformly for $m\ge2$. $\square$

**Corollary 6.3 (directed transport).** Let $W$ use directed graph distance, with mass sent from $\mu_t$ to $U$ as in [Pillar 7, §2](../astra_datg7_directed_ricci_curvature_and_magnitude_allq/report.md). On the same time scale,
$$
 \frac{W(\mu_{\lfloor sT\rfloor},U)}q\ \longrightarrow\
 \max_{0\le x\le1}G_s(x)-\int_0^1G_s(x)\,dx,\qquad
 G_s(x)=\int_0^x(1-h_s(u))\,du .                                   \tag{6.5}
$$

*Proof.* Let $\nu$ be the first-digit law, $G_i=\sum_{a=0}^i(1/n-\nu(a))$. For clockwise cost $c(a,b)=((b-a)\bmod n)/n$, optimal transport to uniform costs exactly
$$
 \max_i G_i-\frac1n\sum_i G_i .
$$
Indeed every coupling pays the mean difference divided by $n$, equal to $-\sum_iG_i/n$, plus the probability of wrapping ($b<a$). This probability is at least $\delta=\max_iG_i$ by comparing initial segments. Use quantiles of $\nu$ and uniform at $u$ and $(u+\delta)\bmod1$ respectively for uniform $u\in[0,1)$. For $u<1-\delta$ the second quantile is at least the first almost surely, attaining the bound.

Distinct first digits cost exactly $\lceil ((b-a)\bmod n)/d\rceil$ graph steps, by taking maximal advances and choosing the last suffix. Dividing by $q$ changes the clockwise cost by at most $1/q+1/(n-1)$. The diameter is at most $q$ by applying the same argument at the first differing digit. For equal first digits one can couple suffixes identically except possibly at zero, costing at most $1/n$ extra after normalization. Projecting and lifting couplings therefore proves the comparison in both directions. The $L^1$ approximation in the preceding proof approximates all cumulative sums uniformly. Translating a periodic density translates its primitive of $1-h_s$ and adds a constant, leaving maximum minus mean invariant. This proves (6.5). The limiting profile strictly decreases by positive convolution of the mean-zero primitive. It tends to zero at infinity and to $1/2$ at zero, by concentration and symmetry of $h_s$ (the mean of $G_s$ is zero, $G_s(x)\to x-1/2$ for $0<x<1$, and independent uniform targets cost at most $1/2$ on the clockwise circle). $\square$

### 6.3. Growing degree and growing depth at fixed $q$

**Theorem 6.4.** At fixed $q$, for $d\to\infty$ uniformly in $m$, the limiting TV at each fixed integer $t\ge0$ is
$$
 \frac12\left[\alpha^t+\int_{\mathbb R/\mathbb Z}
 \left|\sum_{\ell=1}^t\binom t\ell\alpha^{t-\ell}(1-\alpha)^\ell
 f^{*\ell}(x)-1\right|dx\right],\qquad
 f=q\mathbf1_{(0,1/q]} .                                          \tag{6.6}
$$
Here $0^0=1$. At fixed $q,d$ and $m\to\infty$, the limiting TV is that on infinite words starting at zero, with product uniform target. At each nonholding step choose digit $j\ge1$ with probability $(n-1)n^{-j}$, advance it uniformly by $1,\ldots,d$, and reset its entire suffix independently to uniform. If this distance is $V_\infty(t)$, then
$$
 |V_\infty(t)-V_{m,\alpha}(t)|\le (1+t(1-\alpha))/N .              \tag{6.7}
$$

*Proof.* By (6.3) and $|\beta-\alpha|\le1/n$ it suffices in the first limit to use one digit with hold $\alpha$. Spread its discrete masses uniformly on mesh cells. The one-move density converges in $L^1$ to $f$. Convolution with a probability is an $L^1$ contraction. The discrete jump measure convolved with any fixed $L^1$ density converges in $L^1$ to convolution by $f$, by continuity of translations and Riemann sums (or by approximating the density by a continuous one). Iteration proves the claim for each positive number of moves. The no-move mass occupies one cell, whose overlap with uniform is at most $1/n$, giving (6.6).

In the infinite chain, a move beyond the first $m$ digits leaves the prefix unchanged. Conditional on hitting the prefix, the move has exactly the finite transition law. A union bound gives prefix coupling error at most $t(1-\alpha)/N$. Off the zero prefix the remaining suffix is uniform, so passing to the prefix loses at most $1/N$ in overlap with the target. This gives (6.7). $\square$

### 6.4. Different cutoff behavior in three distances

**Theorem 6.5.** Fix $q$ and let $N=n^m\to\infty$ by any combination of degrees and depths. For every fixed $0\le\alpha<1$, TV mixing times at fixed positive tolerances stay bounded. Thus there is no TV cutoff in the convention requiring diverging mixing times. For $\alpha=0$ this boundedness holds also in stationary $L^2$ and forward KL divergence. For $0<\alpha<1$ there is cutoff in both of those latter quantities, with bounded windows. More precisely, writing $a=-\log\alpha$,
$$
 \begin{array}{ll}
 t=(\log N)/(2a)+O(1):&
 \chi^2(\mu_t\|U)=N\alpha^{2t}+o(1),\\[2mm]
 t=(\log\log N)/a+O(1):&
 D_{\rm KL}(\mu_t\|U)=\alpha^t\log N+o(1).
 \end{array}                                                       \tag{6.8}
$$
These formulas are for integer times and retain the lattice effect.

*Proof.* The nonconstant eigenvalues $\eta$ of $P_m$ obey $|\eta|\le R_q<1$ uniformly apart from the single deterministic base $d=m=1$. Indeed for $j>1$ in (6.1) the nonlazy modulus is at most $(n^{m-1}-1)/(N-1)<1/n$. For $j=1,d\ge2$ use Proposition 6.1, its strict limiting bound at fixed $q$, and the hold of at most $1/n$. For $j=1,d=1,m\ge2$, that hold is in $[1/(n+1),1/n]$, giving a strict bound by compactness since $n=q+1$ is fixed. Furthermore
$$
 \sum_{\eta}|\eta|^2=N/b_m-1\le q+1
$$
by the uniform one-step law and normality. After $\ell\ge1$ actual moves, $\chi^2\le(q+1)R_q^{2(\ell-1)}$ and KL is at most $\chi^2$ by $\log x\le x-1$. TV is at most half the square root. Averaging the latter bound over a binomial number of moves and charging the no-move event $\alpha^t$ gives uniform TV mixing.

At the first scale of (6.8), at most $(q+1)t^4$ eigenvalues satisfy $|\eta|>t^{-2}$. Their lazy contribution to (6.2) is $O_q(t^4)(\alpha+(1-\alpha)R_q)^{2t}=o(1)$. Each remaining term equals $\alpha^{2t}(1+O_\alpha(1/t))$. This proves the first formula.

For the second, split the distribution according to the event of no moves, of probability $p=\alpha^t$. The mean conditional divergence differs from the divergence of the mixture by the mutual information with this binary event, between zero and $-p\log p-(1-p)\log(1-p)$ by the entropy chain rule. The no-move contribution is $p\log N$. By convexity of KL, the other contribution is at most
$$
 (q+1)\sum_{\ell=1}^t \binom t\ell\alpha^{t-\ell}(1-\alpha)^\ell
 R_q^{2(\ell-1)}=o(1).
$$
Both errors vanish as $t\to\infty$. Monotonicity and the exponential dependence on each bounded time shift in (6.8) put all fixed positive threshold crossings within $O(1)$ of their respective centers. $\square$

### 6.5. When order and forbidden length grow together

The no-move event can be visible even on the scale of (6.4) if the order grows fast enough. The next result includes arbitrary simultaneous growth of degree and depth. Use the hypotheses and $T$ of Theorem 6.2 and put $h_\infty=1$.

**Theorem 6.6.** If $t/T\to s\in(0,\infty]$, as $q\to\infty$,
$$
\begin{aligned}
 \chi^2(\mu_t\|U)&=N\alpha^{2t}+\int_0^1(h_s-1)^2\,dx+o(1),\\
 D(\mu_t\|U)&=\alpha^t\log N+\int_0^1 h_s\log h_s\,dx+o(1).
\end{aligned}                                                       \tag{6.9}
$$
The errors are absolute even if the first terms diverge. For $0<\alpha<1$, use the respective centers $t_0=\log N/(-2\log\alpha)$ and $t_0=\log\log N/(-\log\alpha)$. In either distance there is cutoff exactly when $t_0/T\to\infty$, in which case the window is bounded. With $\alpha=0$ neither distance has cutoff in this regime.

*Proof.* Put $b=\alpha^t$ and write $\mu_t=b\delta_0+(1-b)\nu_t$ by conditioning on at least one actual move. We claim that the density $N\nu_t$ differs in $L^2(U)$ by $o(1)$ from $h_s$ evaluated on the translated first-digit mesh of Theorem 6.2. For the low first-digit modes, the coefficients after subtracting the atom and before division by $1-b$ are $\theta_{1,k}^t-b$. The Gaussian bound and Taylor argument of (6.4) apply, or the nonconstant coefficients tend to zero if $s=\infty$. There are $O(q)$ such modes, so the subtracted terms have vanishing squared sum. Indeed $T\ge q^2$ by $v\le d^2$. The Gaussian tail is summable uniformly, so truncation to finitely many modes then removal of the truncation is legitimate, including translations of the mesh.

For the remaining first-digit modes and all higher digits, the nonlazy eigenvalues $\eta$ have modulus at most some fixed $R<1$ for all sufficiently large $q$. For the former use the geometric-sum bound in §6.2 with an additional hold at most $1/n$, and for the latter use $1/n$. Thus the sum of squares, including multiplicity, of
$(\alpha+(1-\alpha)\eta)^t-\alpha^t$ on these modes is at most
$$
 (q+1)t^2(1-\alpha)^2(\alpha+(1-\alpha)R)^{2(t-1)}=o(1)
$$
by factoring the difference and using $\sum|\eta|^2\le q+1$ off constants. This proves the claim by Parseval. Consequently both the squared distance and entropy of $\nu_t$ converge to the displayed integrals. For entropy one can truncate the density at $L>e$ and use uniform continuity on $[0,L]$, since the integral tail of $x\log x$ is bounded by $(\log L)/L$ times a bounded second moment.

After one move the density is bounded by $N/b_m\le q+1$, a bound preserved by later averaging and hence valid for $N\nu_t$. The cross term in the squared distance contributed by the centered atom is therefore $2b(1-b)(N\nu_t(0)-1)=o(1)$. Its own contribution is $(N-1)b^2$. The binary entropy argument from §6.4 proves the KL formula.

Both heat integrals are positive and strictly decreasing to zero, by strict Jensen under positive convolution and nonconstancy. They diverge at zero by concentration on intervals of arbitrarily small reference mass (apply the two-set Jensen bounds). If $t_0/T\to\infty$, (6.9) at $t=t_0+O(1)$ gives the bounded-window conclusion. Otherwise take a subsequence with $t_0/T$ converging to a finite limit and choose two distinct fixed positive scaled times above that limit. The corresponding heat values are distinct and the atomic terms vanish there and in small surrounding intervals. Monotonicity therefore gives different limiting mixing times divided by $T$ for these two levels. The same proof applies without holds. $\square$

For directed Wasserstein distance the worst-start profile is nonincreasing by convexity in the first law and the Markov property. Hence (6.5) also gives inverse-profile mixing times for $W/q$ at each level in $(0,1/2)$, without cutoff. At fixed $q$ the diameter bound $q$ and Theorem 6.5 give bounded transport mixing times at all fixed positive levels.

## 7. Prime nonnormal graphs with a prescribed delay

Here the memory length $r$ can be arbitrarily large. States are **walks** of $r$ edges, with the ordinary overlap rule. For $r<q$ this is precisely the non-repeating construction of §4. Beyond that range no extra self-avoidance is imposed.

### 7.1. Two independent parameters

Fix any $q\ge2$. Take the interval $I(n,d)$ with $n=qd+1$, $d\ge2$, or any fixed $q$-free abelian Cayley digraph of order $n$ with $d\ge2$ distinct generators whose uniform walk $P$ satisfies $0<\rho<1$ and is irreducible. For the interval, step one generates and the first two steps preclude a nonconstant character of modulus-one average. Write $U$ for the uniform law. We compare two bases for integers $m\ge1$.

* $F_m$ advances $m$ coordinates independently and simultaneously by $P$. Its transition is $P^{\otimes m}$, order $N=n^m$, degree $D=d^m$.
* $G_m$ replaces each point by $d^{m-1}$ independent vertices with complete joins along base arcs. Its transition is $P\otimes J_b/b$ for $b=d^{m-1}$ and all-ones $J_b$, order $N=nb$, degree $D=d^m$.

In either case the base transition $Q$ is normal, doubly stochastic and has centered spectral radius $\rho$. This follows by taking tensor products of orthonormal eigenbases. Thus $Q^s$ converges to the uniform projection, proving primitivity. Projection onto the first original coordinate preserves every step, so both bases are $q$-free. Take their $r$-edge line graphs, $r\ge1$, with uniform transitions $K$. Their order is $ND^r$, their common in- and outdegree is $D$, and they remain $q$-free by projection to the last vertex. They are primitive since one can go from the end of any prescribed walk to the beginning of another in every sufficiently large number of steps, then append the latter. All satisfy weighted CH by uniform averaging, since $ND^r\ge 1+qD$ (already $n\ge q+1$).

**Primality lemma.** The line graph of every strong simple loopless digraph with an arc is prime in the module sense of [Pillar 6](../astra_datg6_first_return_cohomology_and_positive_cocycles_allq/report.md). Indeed the line graph is strong by concatenation. A nonempty proper module has an entering arc and a leaving arc by strength. The outside predecessor must send to *every* member of the module and the outside successor must receive from *every* member. Thus the original edges representing the members have a common tail and a common head. Simplicity leaves just one. Apply this proof to the last line operation for each $r$.

**Theorem 7.1 (exact delay).** Let $\|\cdot\|_0$ be the operator norm on the mean-zero space. Then
$$
 \rho_2(K)=\rho,\qquad \|K^t\|_0=\rho^{(t-r)_+},\qquad
 \sigma_2(K)=1 .
$$
In particular these prime graphs are nonnormal. For any initial walk ending at $x$, the TV distance, chi-square divergence and relative entropy to stationarity at $0\le t\le r$ are respectively
$$
 1-\frac{1}{ND^{r-t}},\qquad ND^{r-t}-1,\qquad \log(ND^{r-t}).
$$
At $t=r+s$ all three are exactly the corresponding divergences of $Q^s(x,\cdot)$ from the uniform base law.

*Proof.* There are $D^t$ equiprobable continuations through time $r$, distinguishable by their appended suffix. At time $r+s$ the first vertex has law $Q^s(x,\cdot)$, and conditional on it the entire suffix has its stationary conditional law. This gives the divergences and the operator identity
$$
 K^{r+s}=E_{\rm end}\, Q^s E_{\rm start}^{*},
$$
where $E$ pulls a function back along the indicated coordinate. Both pullbacks are isometries preserving constants and means, so the centered norm equals $\|Q^s\|_0=\rho^s$. Contraction and equality at $r$ force equality before $r$. The radius follows by taking roots, or from §4. In fact the indicator of any nontrivial set of first vertices pulls forward under $K$ to the indicator of the same set of second vertices as functions on the walk space. This saturates the centered set mixing inequality and rules out replacing $\sigma_2$ there by $\rho_2$. $\square$

### 7.2. Conductance, numerical range and pseudospectrum

Use stationary flow conductance $\Phi$ minimized over sets of mass in $(0,1/2]$. Let $w_0$ be the numerical radius on the centered space and $a_0$ the largest eigenvalue there of $(K+K^*)/2$. Uniformly in $m$ for both families,
$$
 \frac{1-\rho}{2(r+1)}\le\Phi=O(1/r),\qquad
 \cos\frac{\pi}{r+1}\le a_0\le w_0\le1-\frac{1-\rho}{(r+1)^2}.
$$
In particular the additive gap and the conductance have different powers of the delay even though the eigenvalue gap is fixed.

*Proof.* In a stationary trajectory, the chance of starting inside $S$ and ending outside after $r+1$ steps is at least $(1-\rho)\pi(S)(1-\pi(S))$ by Theorem 7.1 and centering. It is at most $r+1$ times the one-step exit flow by a union bound. For the matching order use the first coordinate's generator labels in the $r$ steps of a stationary state. They are independent and uniform. For $r\ge8$, put $\ell=\lceil\log_d(2r)\rceil$, $h=r-\ell+1$, and mark the word consisting of $\ell-1$ copies of one generator followed by a distinct generator. A prescribed occurrence has probability $p=d^{-\ell}$. Overlaps of two distinct occurrences are impossible and disjoint occurrences are independent. For $S$ the event of at least one occurrence,
$$
 hp/2\le hp-\binom h2 p^2\le \pi(S)\le hp\le 1/2 .
$$
An exit requires an occurrence at position one. Hence $\Phi\le 2/h\le4/r$ since $\ell\le r/2+1$. Smaller $r$ use $\Phi\le1$.

For a centered unit function $f$ and unit phase $\zeta$ chosen to align the one-step correlation, telescope $\zeta^j f(X_j)$ along a stationary trajectory. Cauchy–Schwarz gives
$$
 2(1-\rho)\le \mathbb E|\zeta^{r+1} f(X_{r+1})-f(X_0)|^2
 \le 2(r+1)^2(1-|\langle f,Kf\rangle|).
$$
For the opposite bound, evaluate a fixed centered variance-one real function of the first coordinate's generator at each of the $r$ positions, obtaining orthonormal $f_j$. Then $Kf_j=f_{j+1}$ for $j<r$ and $Kf_r=0$. The Rayleigh quotient on the coefficients $\sin(j\pi/(r+1))$ is $\cos(\pi/(r+1))$ by the sine addition law. $\square$

**Pseudospectral obstruction.** On this shift space the vector $v=\sum_{j=1}^r z^{r-j} f_j$ satisfies
$$
 \frac{\|(K-zI)v\|}{\|v\|}
       =\frac{|z|^r}{\sqrt{\sum_{j=0}^{r-1}|z|^{2j}}}.
$$
Thus every fixed closed disk of radius below one belongs to the centered $\varepsilon$-pseudospectrum for exponentially small $\varepsilon$ in $r$ (use the displayed residual as an upper bound on the least singular value). At any fixed $\rho<|z|<1$ the centered resolvent norm is at least $|z|^{-r}$. Even the whole unit circle has residual at most $2\sin(\pi/(2r+2))$ by rotating the normalized sine coefficients by $z^{-j}$ and using contraction. This strengthens the nilpotent attachment phenomenon of [Pillar 2](../astra_datg2_nonnormal_operator_resolvent_lovasz_allq/report.md) to primitive prime supports.

### 7.3. Cutoff with and without holding

For fixed $q$ and fixed starting Cayley graph, write $d_K(t)$ for worst-start TV distance. For the lifts of $F_m$, simultaneously in $m,r$ and at any fixed $0<\varepsilon<1$,
$$
 t_{\rm mix}(\varepsilon)
   =r+\frac{\log m}{-2\log\rho}+O_{P,\varepsilon}(1).
$$
This is TV cutoff with bounded window whenever the center diverges. In particular it holds as $m\to\infty$ with $r=1$ and conductance bounded below. At the same $r=1$ the lifts of $G_m$ have bounded mixing times as $m\to\infty$, with exactly the same degree, eigenvalue gap and singular gap and again conductance bounded below. Letting $r\to\infty$ instead makes conductance vanish in either family. Thus a fixed eigenvalue gap can coexist with a vanishing conductance, and a fixed positive conductance can coexist with either bounded or diverging mixing time.

*Proof.* At time $r+s$ for $F_m$, translation invariance gives a product of $m$ translates of $\mu_s=P^s(0,\cdot)$. Orthogonality of characters gives $\chi^2(\mu_s,U)=\sum_{\chi\ne1}|\lambda_\chi|^{2s}$, where $\lambda_\chi$ is the generator average of $\chi$. Second moments of likelihoods multiply. Consequently
$$
 1-\frac{8}{m\rho^{2s}}\le d_K(r+s)
 \le\tfrac12\sqrt{(1+(n-1)\rho^{2s})^m-1}.
$$
For the lower bound choose a maximizing character and rotate its real part separately in each coordinate to have mean $\rho^s$ from the prescribed start. The sum has mean $m\rho^s$ versus zero at stationarity, and variance at most $m$ under either law. Test above half the first mean and use Chebyshev twice. These bounds give the claimed bounded errors for large $m$. For bounded $m$ use the explicit pre-delay profile for the lower bound. For $G_m$ one step refreshes the independent coordinate exactly, so at $r+s$ for $s\ge1$ the TV distance is precisely that for $P^s$. $\square$

For fixed $m$ and $0<\alpha<1$ put $p_*=1-\alpha$. The lazy transition $K_\alpha=\alpha I+p_* K$ on either sequence has the Gaussian profile
$$
 \lim_{r\to\infty}d_{K_\alpha}\!\left(\left\lfloor
       \frac{r+u\sqrt{\alpha r}}{p_*}\right\rfloor\right)
 =\frac1{\sqrt{2\pi}}\int_{-\infty}^{-u} e^{-v^2/2}\,dv
 \qquad (u\in\mathbb R).
$$
Thus the TV window grows on the scale $\sqrt{\alpha r}/p_*$. To see this, let $B\sim\mathrm{Bin}(t,p_*)$ count moves. For any integer $1\le b'\le r$, convexity and the union of all supports at move counts $0,\ldots,r-b'$ give
$$
 \Pr(B\le r-b')-\frac{D^{1-b'}}{N(D-1)}
 \le d_{K_\alpha}(t)
 \le \Pr(B<r+b')+d_Q(b').
$$
The subtracted term bounds the union's stationary mass by a geometric sum. Take $b'=\lfloor r^{1/4}\rfloor$. Both thresholds standardize to $-u$, and primitivity sends the last term to zero. For completeness, the binomial normal limit here follows by dividing successive masses. At $k=tp_*+v\sqrt{tp_*\alpha}$ the ratio to the next mass, in the order $\Pr(B=k+1)/\Pr(B=k)$, is $(t-k)p_*/((k+1)\alpha)$. Its logarithm is $-v/\sqrt{tp_*\alpha}+O(1/t)$ uniformly for bounded $v$. Summing from the nearest integer to the mean gives mass ratios $e^{-v^2/2+o(1)}$ on each bounded standardized interval. Riemann sums normalize these ratios, with tails bounded by Chebyshev outside $[-L,L]$ by $L^{-2}$. Letting $L$ increase proves the stated limit.

### 7.4. Why a positive expansion threshold would solve weighted CH

**Theorem 7.2 (transfer of a strict violation).** Fix $q\ge2$ and put $a=\max(q,2q-4)$. If weighted CH fails anywhere at $q$, it fails on a sequence of strong, prime, nonnormal $q$-free simple digraphs whose **uniform outgoing** walks satisfy
$$
 \sigma_2\longrightarrow0,\qquad
 \Phi\longrightarrow\tfrac12,\qquad
 \max_x\chi^2(P^{a+3}(x,\cdot),\pi)\longrightarrow0.
$$
The same statements hold for worst-start TV and relative entropy in place of chi-square in the last limit. In particular the time can also be taken to be $3q+2$. At each fixed $q$, a theorem guaranteeing weighted CH under *any* positive upper bound on $\sigma_2$, or any positive upper bound on that finite-time error, or any conductance floor strictly below $1/2$, is equivalent to unrestricted weighted CH. Even imposing all three conditions together gives this equivalence. This concerns arbitrary score weights and the uniform walk. It leaves room for criteria coupling the walk to the proposed violating weights, and for other structural hypotheses.

*Proof.* Let the old graph $H$ have a probability $w$ with all scores strictly above one. It is sinkless. Keep every old arc. We construct new vertices carrying zero score weight. For a base $B$ use the field family of §2.6 with forbidden time $a$, fixed odd prime $p>a$, degree $d$ tending to infinity and order $N=d^{a+1}$. Write $R$ for its uniform transition. We use only strength, $q$-freeness, double regularity, distinct predecessor sets and
$$
 \sigma_2(R)\le p^{a-1}/\sqrt d,\qquad
 \max_v\chi^2(R^{a+2}(v,\cdot),U)
 \le (N-1)\sigma_2(R)^{2(a+2)}=O_q(1/d)
$$
with $p$ fixed in terms of $q$. The second inequality follows by applying the adjoint contraction to the initial centered density. Distinct predecessor sets follow because the generator set has no nonzero translation period. Its first two coordinates are $(x,1+x^2)$, so a translation with first component $c$ would need $2cx+c^2$ constant in $x$, forcing $c=0$. Then every other component is fixed by its first coordinate.

Assign each old vertex $u$ a distinct base vertex $z_u$ so that the forward balls of radius $q-2$ about the $z_u$ are pairwise disjoint and leave some base vertex uncovered. A chosen center excludes at most $(1+d+\cdots+d^{q-2})^2=o(N)$ future centers by forward then backward reachability. Thus greedy selection works for fixed $H$ and sufficiently large $d$.

Replace each base vertex $v$ by $b\ge3$ labels $(v,j)$ and each base arc by all arcs between its cells **except** pairs of equal labels. Add arcs from $u$ to all labels of $z_u$. For $v$ at distance $i\le q-2$ from $z_u$, fix an old walk of length $i+1$ from $u$ ending at $y$. Send every label of $v$ to the old set $H_v=\{y\}\cup O_H(y)$. At uncovered vertices put $H_v=V(H)$ and again send every label there to $H_v$.

The new scores on covered cells are $q(w_y+w(O_H(y)))>1$, and on uncovered cells they are $q$. Old scores are unchanged. A closed walk of length at most $q$ entirely on the new side would project to one in $B$. On a mixed closed walk of that length, each excursion from $u$ to $z_u$, then along $j$ base arcs to $v$ and back to the old graph, has $j\le q-2$. Hence $v$ is assigned to $u$ and $i\le j$. Its old endpoint is reached from $u$ by the chosen old walk, with at most one additional old arc. This replaces the excursion by a **positive** old walk of length at most $j+2$. Compressing all excursions is impossible by $q$-freeness of $H$.

The new side is strong because any base walk of length at least two allows arbitrary endpoint labels when $b\ge3$, and strength supplies such walks. The uncovered cells and the $z_u$ give strength of the entire graph. For primality, a module containing two labels of one cell must contain the same two labels of each predecessor cell, since each distinguishes the pair. Propagating backwards reaches all cells. Remaining labels distinguish their own cell from a successor cell, and each old vertex distinguishes its assigned cell from another. Thus the module is the whole graph. Members in two distinct cells force at least $b-1$ labels of one distinguishing predecessor cell into the module. Two old vertices are distinguished by their different destination cells. A pair consisting of one old and one new vertex is distinguished by at least $b-1$ outgoing neighbors of the new vertex in one cell off the old destination cell, since $d\ge2$. All these distinguishing vertices are forced into the module. These cases rule out all nontrivial proper modules.

Now fix $B$ and let $b$ grow. Group each new cell into a single state, leaving the old vertices separate. With $h_v=|H_v|$, the resulting stochastic matrix $L_b$ has outgoing weights
$$
 \begin{array}{c|cc}
 &\text{old targets}&\text{cell targets}\\ \hline
 u\text{ old}&1/(b+d_H^+(u))\text{ per old arc}&b/(b+d_H^+(u))\text{ at }z_u\\
 v\text{ cell}&1/(d(b-1)+h_v)\text{ per member of }H_v&
 (b-1)/(d(b-1)+h_v)\text{ per base arc}.
 \end{array}
$$
Its stationary probability $\nu_b$ tends to $(0,U)$ because the limiting matrix has just one closed class, the base. Indeed every subsequential limit is stationary for it. Every old mass is $\Theta_B(1/b)$ by stationarity, using the uniform $O_B(1/b)$ entry bound into old vertices and the contribution of an uncovered cell. By simultaneous label permutation the full stationary law divides each cell mass equally.

In the orthonormal cell basis the transition is $T_b=D_{\nu_b}^{1/2} L_b D_{\nu_b}^{-1/2}$. Its old block is $O_B(1/b)$, its two cross blocks are $O_B(1/\sqrt b)$ and its cell block tends to $R$. The orthogonal complement consists of functions vanishing on old vertices and summing to zero within each cell. It too is invariant. On it the output at $(v,j)$ is
$$
 -\frac{\sum_{v\to z} f(z,j)}{d(b-1)+h_v},
$$
of operator norm $O_B(1/b)$ by double regularity and comparability of cell masses. Thus $\sigma_2(P)\to\sigma_2(R)$ by continuity in the fixed cell basis. For two distinct old vertices the corresponding off-diagonal entry of $T_bT_b^*$ is $O_B(1/b^2)$ since their destination cells are different. That of $T_b^*T_b$ is $\Omega_B(1/b)$ from an uncovered cell. All entries are nonnegative, proving nonnormality for large $b$.

At each fixed $t\ge1$, rows of $L_b^t$ have old coordinates $O_B(1/b)$, contributing $O_B(1/b)$ to chi-square. The cell coordinates converge to the rows of $R^t$ for new starts and $R^{t-1}(z_u,\cdot)$ for old starts. The additional centered density in the orthogonal complement has initial norm $O_B(\sqrt b)$ and after $t$ adjoint steps norm $O_B(b^{1/2-t})$. Consequently the limiting worst chi-square at $t=a+3$ is at most the base bound above. Choose $b$ sufficiently large for each successive $B$. TV is bounded by half the square root of chi-square, and $\log x\le x-1$ bounds relative entropy by chi-square. Finally centered set mixing gives
$$
 (1-\sigma_2)(1-\pi(S))\le
 \frac{\Pr_\pi(X_0\in S,X_1\notin S)}{\pi(S)}
 \le (1+\sigma_2)(1-\pi(S)).
$$
The largest atom tends to zero by the same choice of $b$, so a set of mass approaching $1/2$ from below is obtained by accumulating atoms. This proves the conductance limit. $\square$

The implication uses a hypothetical violation only. Finite tests of this construction check its graph, operator and score identities on legal inputs. They produce no violation.

**Unconditional examples and the exact threshold dichotomy.** Take the old graph to be the directed $(q+1)$-cycle in this construction. No violation is needed for any of the spectral, primeness or mixing conclusions. For a direct unconditional CH certificate on this example take the uniform probability on the **old cycle**. Every old column has score one. Every new column receives from at most one old vertex, so its score is at most $q/(q+1)$. Thus the expansion limits also occur on graphs with weighted CH proved and sharp. Indeed the uniform weight on the old cycle has minimum score exactly one after extension by zero.

Define $\theta_q$ as the supremum of $c\in[0,1]$ for which $\sigma_2\le c$ guarantees (1.1) on all strong nonsingleton $q$-free digraphs with the ordinary walk. Then $\theta_q$ is **either zero or one**. The value zero is always an admissible bound by (2.1), vacuously. If there is a weighted violation anywhere, Theorem 7.2 rules out every positive bound, even within the prime nonnormal class. Otherwise $c=1$ works. The same dichotomy holds for $\rho$ and $w_0$ by $\rho\le w_0\le\sigma$. Determining the branch without additional hypotheses is exactly the unrestricted weighted problem.

## 8. Exact finite verification

Run [the standalone verifier](verify_astra_datg18.py) from the repository root with the following command.

```bash
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 /usr/bin/time -v /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg18_directed_expanders_mixing_cutoff_allq/verify_astra_datg18.py
```

The required run exited **0**, with **zero warnings**, in **7.08 seconds** wall time. GNU time reported **21,816 KiB** peak resident memory. No Python cache appeared in the deliverable directory. The verifier uses only the standard library. It rejects optimized execution with disabled assertions. Arithmetic for the mathematical checks uses integers and rational numbers. The resource check uses the Linux peak RSS counter.

| Part | Independent finite checks in that run |
|---|---|
| Stationary operators | 20 walks, 85 centered moments, 11,100 set pairs, 1,042 support rows, 96 tree return comparisons and 40 score normalizations with 170 powers |
| Sharp CH tests | 12 tight short-walk laws and 12 diagonal projection equalities. On 15 saturated substitutions, 12,713 missing arcs blocked, 197 forced zero entries and 394 conditioned laws |
| Eigenvalue minimum | 6 marked shifts with 41 periodic orbits, 5 prefix quotients saving 371 states, 4 balanced outputs after 7,858 individual splits |
| Quadratic Cayley family | 9 fields, 36 Gram calculations, 36 character tests including 12 complete sums, 6 certified attaining modes and 7 regular spectral CH passes |
| Line operators | 32 full determinant polynomials, 28 resolvent and correction tests, 5 strict shortcut losses, 12 Perron lifts and 9 legal line laws failing after projection |
| Substitution | 16 adjacency or stochastic substitutions with 148 determinant evaluations including nonconstant internal degrees |
| Intervals and towers | 480 interval and 176 tower profiles, 19,440 entries by Fourier inversion, 78 entropy identities and atom decompositions, 16 maximum-mode tests isolating 102 real cosine values |
| Distances | 120 exact TV threshold crossings, 68 integral entropy bounds, 6 cut enumerations for the additive comparison, 174 directed transport problems with matching primal and dual values |
| Memory | 21 graphs, 448 profile rows, 336 lazy tests, 6 additional determinant identities, 2 full cut enumerations and 3 longer marker-word cuts |
| Prime extensions | 4 directly constructed small graphs, 93 rows and 4 larger quotient norm certificates with $10^8$ labels per cell |

**How to interpret the checks.** The script recovers determinant coefficients from powers and Newton identities. For large split graphs it first factors equal rows by rectangular matrix interchange, keeping repeated target multiplicities. The comparison polynomial is independently assembled from the orbit lengths. In (4.3), clearing the cell factors gives degree at most the full order because the quotient determinant is multilinear in its columns. Evaluation at one more point than this degree proves the polynomial equality for each tested input. On weighted path spaces a common integer scaling preserves the polynomial comparison.

The finite-field checks certify the chosen polynomial quotients by the Frobenius identity and a one-dimensional Frobenius fixed space. Indeed the modulus divides $X^{p^m}-X$, which gives squarefreeness, and each irreducible factor contributes a fixed space of dimension one. For small fields the script sums every phase of a tested character by residue counts and checks its squared norm using the cyclotomic relation. Large fields use the exact rank of the polarized form. The finite cases sample characters. The uniform estimate for all characters is proved in §2.6.

The interval checks recover the distributions both by walk counts and by bounded compositions or integral character sums. Rational sign brackets for the relevant cosine polynomials account for all their roots by degree. Interval arithmetic then orders the squared moduli. The verifier treats entropy identities as linear forms in logarithms or clears denominators and exponentiates inequalities with integer exponents. Directed graph transport is certified by equality between a nonnegative arc flow of the correct divergence and a potential increasing by at most one per arc. Every coupling induces such a flow by routing along shortest paths. Conversely path decomposition of a flow gives a coupling of no greater cost after canceling cycles and matching common mass.

The finite tests of §7.4 use an old directed cycle and larger interval bases with separated chosen cells. They exercise the extension, the two optimal score strategies, primeness by closing every pair under outside distinguishers, and exact stationarity. Very large label counts are handled on the invariant subspaces proved in §7.4. No hypothetical CH counterexample is used as data.

These checks cover finite identities and inequalities. They cannot establish an infinite-family limit, a universal implication or strong convergence of random permutations. The proofs above and the explicitly cited input in §2.5 carry those claims. No Lean verification or literature-wide priority claim is made.

## 9. What remains open

1. **Unrestricted CH.** We have not proved (1.1) for arbitrary $q$-free graphs, or the unrestricted proposition `LiteralAllQCH q`. The exact missing step in Theorem 3.2a is feasibility of (3.3) on every saturated sinkless graph, allowing zero masses. Theorem 7.2 shows why replacing this with a positive constant threshold on the ordinary stationary singular value leaves the full weighted problem.
2. **Finite spectral extremizers.** The exact $1/d$ minimum allows the order to vary. The moment problem of §2.1 relaxes integer multiplicity and nonnegative realizability. We do not classify simultaneous minimizers at prescribed $(n,d,q)$, find the exact smallest admissible order in §2.3, or identify a graph attaining every relaxed boundary.
3. **Stationary asymmetry.** The sharp large-order constants (2.7) concern equal in- and outdegree. The one-sided bound still applies at constant outdegree, and the Hilbert–Schmidt identities extend to general stationary chains. We do not establish optimal constants for each prescribed pattern of unequal indegrees or transition weights, nor the full extremal pseudospectral radius at fixed positive $\varepsilon$.
4. **Cutoff beyond the constructions.** The interval, substitution and shift profiles do not give a general cutoff classification. In particular the complete nonzero spectrum and the one-step singular gap together leave a free memory length in §7. A general criterion must account for the behavior of powers or other information that detects this delay.

