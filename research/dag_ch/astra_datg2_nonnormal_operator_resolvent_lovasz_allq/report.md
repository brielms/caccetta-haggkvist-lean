# Directed girth through positive intertwiners, stationary spectra and conic bounds

## Abstract

Fix an integer $q\ge2$. A directed graph with no return through time $q$ has a short list of vanishing traces. Two additional structures make those traces useful. The first is the set of **entrywise nonnegative matrices commuting with both adjacency and its adjoint**. If doubly stochastic matrices in that commutant can move a point mass between any two vertices, every forward ball grows by at least the outdegree at each of the first $q$ steps. This proves the sharp weighted Caccetta–Häggkvist inequality on this class. The proof also works with local couplings and gives a precise loss for imperfect transport. We exhibit primitive, non-normal examples without a transitive automorphism group.

The second structure is a **stationary normalization of the score matrix**. Its holding probabilities account for the additive one in the degree bound. We derive a spectral exclusion region for a weighted violation, an optimized family of trigonometric polynomials with a gap of order $1/q$, and a resolvent inequality that charges all longer returns with their multiplicities. A separate Hoffman bound uses an algebra of stationary walks. A conic sandwich extends the classical independence, Schrijver and Lovász programs and gives an exact evaluation on every positive semidefinite mask.

On the tight interval circulants we determine the reciprocal spectral curve, the smallest singular value at the game parameter, and both the bulk and the rescaled limiting spectra. The examples also separate three issues. The Perron bound suggested by CH is false even for asymptotically vanishing relative self-commutator. Nilpotent attachment changes the resolvent without changing the nonzero spectrum. For $q>2$ the single-moment disk test misses every positive tight equalizer with a genuine jump.

**Scope.** These are mathematical proofs with exact finite checks. Unrestricted weighted CH and the unrestricted proposition `LiteralAllQCH q` remain open here, as does the case of arbitrary normal adjacency matrices. No literature-wide priority or Lean certification is claimed.

## 1. Which operator carries the degree?

All graphs are finite and nonempty, with tail rows $A_{ij}=1_{i\to j}$. Write $O(i),I(i)$ for the open out- and in-neighborhoods, $d_i=|O(i)|$, $d=\min_i d_i$, $n=|V|$. The condition $\mathrm{QFree}(q)$ excludes cycles of lengths $1,\ldots,q$, equivalently closed walks of those lengths, since any positive closed walk contains a cycle. This implies orientation. For nonnegative matrices the same condition on the support is equivalent to $\operatorname{tr} A^j=0$ for $1\le j\le q$. Set
$$
 M=I+qA,\qquad v=v_q(D)=\max_{w\in\Delta_n}\min_i(Mw)_i
     =\min_{p\in\Delta_n}\max_j(M^\top p)_j .                         \tag{1}
$$
Here $\Delta_n$ is the probability simplex and the last equality is finite minimax. Weighted CH is $v\le1$. Uniform weights then give $n\ge1+qd$, the contrapositive in [Core.lean](../../../LeanCH/DATG/Core.lean#L318). Feasibility of $Mw\ge\mathbf1$ alone has no force without a mass bound. A violation is equivalent by scaling to feasibility with $\mathbf1^\top w<1$, $w\ge0$.

We use $D_x=\operatorname{diag}(x)$, $J=\mathbf1\mathbf1^\top$, $\operatorname{Re}T=(T+T^*)/2$ for a Hilbert space operator, $\operatorname{Sym}$ for its real matrix version, and $\|\cdot\|$ for the Euclidean operator norm unless another inner product is specified. $\|\cdot\|_F$ is Frobenius norm. Eigenvalues are counted with algebraic multiplicities.

### 1.1 Universal bounds and their scale

For arbitrary nonnegative entries the weighted shift $aS$ on a cyclic group of order $q+1$ has spectral radius and every row sum equal to $a$. Thus missing traces alone put no finite upper bound on $\rho$ in terms of $n,q$. This realizes the scaled root-of-unity control in the corpus, `CH.Side.ScScaledRootsPowerSumFamilySol`. Always $\min_i(A\mathbf1)_i\le\rho(A)$ by iterating the row inequality. In particular an entirely nilpotent matrix with nonnegative entries cannot have a positive row floor.

**Proposition 1.** If $0\le A_{ij}\le1$ and the support is $q$-free, put $b_k=\binom{n-1}{k}$, with zero for $k>n-1$. For $1\le k\le q$,
$$
 \|A^k\|_1,\ \|A^k\|_\infty,\ \|A^k\|\le b_k,\quad
 \rho(A)\le b_q^{1/q},\qquad
 W(A^k)\subseteq\{|z|\le b_k\}.
$$
Moreover $W(A)\subseteq\{|z|\le(n-1)/2\}$, and for $|z|^q>b_q$,
$$
 \|(zI-A)^{-1}\|\le
 \frac{\sum_{j=0}^{q-1} b_j |z|^{q-1-j}}{|z|^q-b_q}.                 \tag{2}
$$

*Proof.* Fix the starting vertex of a $k$-walk. All vertices are distinct. The **remaining** $k$ vertices induce a DAG, and their Hamilton path uniquely orders them in every topological sort. Each possible set contributes at most one walk, of weight at most one. Reverse the graph for the column estimate and use $\|T\|^2\le\|T\|_1\|T\|_\infty$. For unit $x$, $|x^*Ax|\le\sum_{i<j}|x_i||x_j|\le(n-1)/2$. Finally factor $z^qI-A^q$ and use its Neumann series. $\square$

The polynomial $F_A(t)=\det(I-tA)$ satisfies
$$
 F_A(t)=\exp\left(-\sum_{k>q}\operatorname{tr}(A^k)t^k/k\right),
 \quad
 -tF_A'(t)/F_A(t)=\operatorname{tr}(I-tA)^{-1}-n.                   \tag{3}
$$
The first formula holds formally at zero and analytically for $|t|\rho(A)<1$, by factoring over the eigenvalues. The second holds wherever defined. Determinants detect the first return but discard singular vectors. In particular $W(A^k)$ in (2) means quadratic forms of the power. Taking the $k$th powers of points of $W(A)$ is a different operation.

### 1.2 A strong obstruction to a Perron proof

**Proposition 2.** For every $q>2$ there are primitive binary $q$-free graphs with $v=1$, $\rho(A)>n/q$, and $\|[A,A^*]\|/\|A\|^2\to0$ as the minimum degree grows.

*Proof.* Put $B=C_{qr+1}^{1,\ldots,r}$, the cyclic shift graph with steps $1,\ldots,r$. Replace each vertex by a transitive tournament on $m\ge9$ ordered vertices, with complete joins on the arcs of $B$. Thus
$$
 A=B\otimes J_m+I\otimes U_m,\qquad (U_m)_{ij}=1_{i<j}.
$$
Closed walks project, after erasing internal steps, to positive closed walks in the base. The base admits no return through $q$ by step sum and has a $(q+1)$-cycle. One can insert an internal step to get a $(q+2)$-cycle. Strong connectivity is immediate. The last vertex of each cell has outdegree $rm$, the minimum. Uniform mass on these last vertices works for both players in (1), giving $v=1$.

A positive eigenvector constant across copies of the ordered cell satisfies $\rho x_i=r\sum_j x_j+\sum_{j>i}x_j$. Subtract successive equations and use the last one to obtain
$$
                   (1+1/\rho)^m=1+1/r.
$$
For $s=r+1/q$ the binomial expansion gives
$$
 (1+1/(ms))^m>1+1/s+(m-1)/(2ms^2)\ge 1+1/r,
$$
since $(m-1)/(2m)\ge4/9\ge1/q+1/(q^2r)$. Hence $\rho>ms=n/q$. The first summand in $A$ is normal of norm $rm$, the second has norm at most $m$. Expanding the commutator and using $\|A\|\ge rm$ gives the upper bound $4/r+2/r^2$ on the relative defect. $\square$

The internal triangular operator changes the Perron vector. This disproves a Perron *surrogate*. It gives no counterexample to a CH theorem under a small-commutator hypothesis. At $q=2$ the numerical radius bound in Proposition 1 already has the correct constant.

## 2. Positive intertwiners and growth at every root

Write $\Gamma S=S\cup\bigcup_{x\in S}O(x)$, $\partial S=\Gamma S\setminus S$ and $B_j(x)=\Gamma^j\{x\}$. For $z$ off the spectrum write $R(z)=(zI-A)^{-1}$.

**Theorem 3 (root transport).** Suppose that for each ordered pair $x,y$ there is a doubly stochastic matrix $L$ satisfying
$$
 L_{yx}=1,\qquad LR(z)=R(z)L,\qquad LR(z)^*=R(z)^*L                 \tag{4}
$$
for one fixed resolvent point. Then $D$ is regular in both directions with common degree $d$, and on a $q$-free input
$$
 |B_j(x)\setminus B_{j-1}(x)|\ge d\quad(1\le j\le q),\qquad
 v_q(D)=\frac{1+qd}{n}\le1.                                       \tag{5}
$$
In fact on such a graph every $S$ containing $x$ and avoiding $I(x)$ has $|\partial S|\ge d$. The hypotheses can be checked with $A,A^*$ replacing the resolvents, by inversion. If $A$ is normal, commutation with $A$ alone suffices in (4), since $A^*$ is a polynomial in $A$ by interpolation. The point-mass requirement remains essential to this argument.

This extends the rooted boundary method of [Hamidoune, *Extensions of the Moser–Scherck–Kemperman–Wehn theorem*](https://arxiv.org/abs/0902.1680) from permutation symmetries to positive intertwiners. We give the details, including the step where fractional symmetry suffices.

### 2.1 A transport lemma and the cost of failure

Call $S$ as in the theorem an $x$-Moser set. For positive vertex costs $w$ let $\kappa_x$ be the minimum $w(\partial S)$ on these sets and $K_x$ the intersection of the minimizers. It is itself a minimizer. Indeed $S\mapsto w(\Gamma S)-w(S)$ is submodular, by preservation of unions and inclusion for intersections. The family for a fixed root is closed under both operations.

For an arc $x\to y$ with $y\in K_x$, either $x\in\partial K_y$ or $K_y\subsetneq K_x$. To see this, $x\notin K_y$. If $K_y$ avoids $I(x)$, then $K_x\cup K_y$ is $x$-Moser and $K_x\cap K_y$ is $y$-Moser. Submodularity forces both minima, whence $K_y\subseteq K_x$ by minimality at $y$. Otherwise $x\in\partial K_y$.

Let $E_\downarrow$ be the set of these arcs with strict containment. At $y$, the boundary contains $O(y)\setminus K_y$ and all the incoming tails just charged to it for arcs outside $E_\downarrow$. These sets are disjoint by orientation. Multiplication by $w_y$ and summation cancel the two directions of the charge and give
$$
 0\le\sum_y w_y\big(w(O(y))-\kappa_y\big)
       \le\sum_{xy\in E_\downarrow}w_xw_y.                         \tag{6}
$$
In particular if all $K_x$ have equal size then $\kappa_x=w(O(x))$ for every root. The balls $B_{j-1}(x)$ are $x$-Moser for $j\le q$. Thus $W=\sum w_x\ge w_x+q\kappa_x$ for every $x$, and in general
$$
 \sum_x w_x(Mw)_x\le W^2+q\sum_{xy\in E_\downarrow}w_xw_y.
$$
The costs in (6) define the kernels anew. Equal kernel sizes for counting measure will be enough to prove (5) and then weighted CH by regularity. We do not transfer an arbitrary cost vector through a doubly stochastic matrix.

Now take counting measure. A sufficient transfer from $x$ to $y$ is a doubly stochastic $L$ with $L_{yx}=1$ such that for each $i\to j$ the two row laws $L_{i,*},L_{j,*}$ have a coupling supported on arcs $u\to v$. These are finite linear constraints. Set $f=L\mathbf1_{K_x}$, $g=L\mathbf1_{\Gamma K_x}$. We have $f\le g$, $f_i\le g_j$ on arcs by coupling, $f_y=1$ and $f_i=0$ on $I(y)$. For $0<t\le1$ the sets $S_t=\{f\ge t\}$ are $y$-Moser with $\Gamma S_t\subseteq\{g\ge t\}$. Integration gives
$$
 \kappa_y\le\int_0^1|\partial S_t|\,dt
       \le\sum_i(g_i-f_i)=\kappa_x.                               \tag{7}
$$
With equality of the minima, almost every level minimizes and $|K_y|\le\int_0^1|S_t|\,dt=|K_x|$. Strong connectivity of the relation of available transfers suffices to make both quantities constant. Similarly transporting a singleton shows $d_y\le d_x$, and reversing both coordinates of every coupling gives the same for indegrees. This proves (5) under the coupling condition, using (6) and averaging the scores against the uniform law.

There is a quantitative version of (7). If the root entry is merely $\ge1-\epsilon$, levels $\epsilon<t\le1-\epsilon$ still work. Put $m_x=n\kappa_x+|K_x|$, the minimum of $n|\partial S|+|S|$ by integrality and $1\le |S|\le n$. Apply the integral to this cost to obtain $(1-2\epsilon)m_y\le m_x$, since all discarded costs are nonnegative. Thus transfers along a strongly connected relation with $2\epsilon(n\max d_i+1)<1$ force $m_y\le m_x$ on its arcs and hence constant $\kappa,|K|$. Here $m_y\le n d_y+1$ by the singleton. For degrees the singleton and reverse singleton arguments give $(1-\epsilon)(1+d_y^\pm)\le1+d_x^\pm$. When $\max d_i>0$ the stated precision makes these inequalities integral comparisons too. The edgeless case is immediate.

### 2.2 Why a commutant supplies couplings

Use two copies rooted at $y$ and $x$. Initially separate each root from the rest. Repeatedly refine the common labels by the old label and the numbers of in- and out-neighbors of every old label. A positive entry $L_{ij}$ always joins vertices with matching labels. This holds initially by the point mass and double stochasticity. Inductively, matched cells have equal size and corresponding indicator columns $u,v$ satisfy $Lv=u$, $L^\top u=v$. Hence $LAv=Au$ and $L^\top Au=Av$ by **both** commutations. In particular $\|Av\|_2=\|Au\|_2$. Equality in rowwise Jensen for $L$ implies $(Av)_j=(Au)_i$ wherever $L_{ij}>0$. Repeat with $A^\top$.

At stabilization, corresponding cells have identical sizes and intersection counts in both directions. Replace $L$ by the matrix that sends a row to the uniform law on its matching cell. Each nonempty directed cell block in the source is biregular, so its uniform edge law has the two required uniform marginals. This proves (4) implies the coupling criterion and completes Theorem 3. Conversely common such rooted equitable partitions give commuting block averages by the same counts. In the coupling criterion itself it suffices to have uniform-marginal edge laws in matching nonempty blocks, even without biregularity.

**Algebraic corollary.** The theorem holds when $A$ belongs to a homogeneous coherent algebra. Explicitly, take a partition of $V^2$ into relations including the diagonal as one relation, closed under transpose, whose indicator matrices span a matrix algebra. For root $x$ use the cells $R_i(x)$. Their sizes are the diagonal coefficients of $R_iR_i^\top$ in the indicator basis. The number of $A$-arcs from $u\in R_i(x)$ to $R_j(x)$ is $(R_j A^\top)_{xu}$, constant by the algebra property. Use $R_j A$ in reverse. No commutativity of the algebra is required. This includes finite Cayley digraphs by translations, where the degree conclusion is classical, as in [Nathanson's account of Hamidoune's theorem](https://arxiv.org/abs/math/0603469). For commuting coherent algebras the operators are normal. For general Cayley graphs one may also take the finite group Fourier transform. Right convolution by the step sum decomposes into the matrices $\sum_{s\in S}\pi(s)$ with multiplicity $\dim\pi$ in the regular representation, with the contragredient indexing convention if needed. Determinants multiply with those multiplicities, and the resolvent norm is the largest block norm. Only in one-dimensional or normal blocks does distance to the spectrum automatically give that norm.

### 2.3 A primitive family beyond transitivity

Let $X$ be the disjoint union of the $4\times4$ rook graph and the graph on $\mathbb Z_4^2$ with differences $\pm(1,0),\pm(0,1),\pm(1,1)$ (Shrikhande). Both components have parameters $(16,6,2,2)$. For the latter, every nonzero difference occurs twice among ordered distinct elements of the six-step set, by subtraction. Its six neighbors induce a hexagon, while a rook neighborhood induces two triangles. In particular the components differ on membership in a four-clique. The partition into root, neighbors, remaining vertices of its component and other component has identical intersection counts at every root.

Let $S$ advance one on $\mathbb Z_{2q+1}$, and let $Y=J_1$ or the Cayley matrix of the symmetric group on three letters with all steps except a transposition $a$ and a three-cycle $b$. Write $h$ for its order. Put
$$
             A=S\otimes J_{32}\otimes Y+S^2\otimes X\otimes J_h.   \tag{8}
$$
Use layers relative to the root, the four cells above and singleton group coordinates relative to the root. These give the common partitions of §2.2. Step sums exclude short returns. There are closed walks of lengths $q+1,q+2$ by using respectively $q,q-1$ two-steps and filling the rest with one-steps. A one-step resets the $X$ coordinate and a two-step resets the group coordinate. Such walks are cycles by girth. Arbitrarily long strings of one-steps can reach any prescribed layer and coordinates, since $Y$ has loops and its steps generate. The graph is primitive.

For $h=6$, $Y$ is non-normal. For the omitted pair the two common-neighbor products have nonidentity terms twice at $ab^{-1}=ba$ and twice at $ab$ respectively, and complementation preserves the commutator. In (8) the cross terms cancel in the commutator by regularity, leaving the first term's nonzero self-commutator. For $h=1$ the construction is normal.

Neither graph is vertex-transitive. In one layer two rows have at least $32$ common targets when $h=1$, at least $64$ when $h=6$ since two sets of four of six overlap in at least two. Across layers there are at most $6\deg Y$ common targets. Thus layers are intrinsic. The two outgoing layer degrees $32\deg Y$ and $6h$ distinguish the two-step relation. Its $(2q+1)$st power within a layer is $(X\otimes J_h)^{2q+1}$. A real symmetric matrix is a polynomial in its odd power by interpolation, so any induced layer map preserves $X\otimes J_h$. The equal-row classes recover the vertices of $X$, whose rows are distinct. Its two components cannot be exchanged. This proves the claimed separation in both the normal and non-normal cases.

## 3. Holding probabilities, non-normality and the weighted game

Throughout §§3–5 assume $\mathrm{QFree}(q)$. The [odd-return argument of W3, §1](../astra_w3_1_odd_even_return_and_connectivity_ch/report.md) uses the stationary walk on open neighborhoods. The [time shift and even-return identity of U6, §§1–3 and 10](../astra_u6_sovereign_datg_field_and_full_ch_synthesis/report.md) account for the diagonal by a lift and for early returns by their first lengths. We keep the diagonal as a holding probability. This makes every short trace explicit and leaves a Hilbert–Schmidt budget on the same space.

### 3.1 Stationary identities

Take a strongly connected graph and $w>0$, and scale $w$ so $s=Mw\ge\mathbf1$. Write
$$
 W=\sum_i w_i,\qquad u_i=w_i/s_i,\quad S_j=\sum_i u_i^j,\qquad
 K=D_s^{-1}M D_w.
$$
The stochastic $K$ has a positive stationary probability $\pi$. In $L^2(\pi)$ the constants reduce $K$ and Jensen gives $\|K\|\le1$. Write $\Pi=\mathbf1\pi^\top$, $T=K|_{\mathbf1^\perp}$ in this metric. Equivalently, use the ordinary orthogonal compression of $L=D_{\sqrt\pi}K D_{\sqrt\pi}^{-1}$ off $\sqrt\pi$. At $s=\mathbf1$ on a nonsingleton component the embedded jump chain is exactly $P_{ij}=q A_{ij}w_j/(1-w_i)$ of W3. Its stationary law is proportional to $\pi_i(1-w_i)$ by subtraction of the holds, whenever jumps are possible.

**Lemma 4.** With Hilbert–Schmidt norms in the stationary metric,
$$
 \operatorname{tr}T^j=S_j-1\quad(1\le j\le q),\qquad
 \|T\|_{\rm HS}^2=qW-1-(q-1)S_2-E,\quad
 E=q\sum_{ij}\frac{\pi_i}{\pi_j}w_jK_{ij}(1-1/s_i)\ge0.             \tag{9}
$$
Indeed the only closed walks through time $q$ are all holds, by deleting every hold of a mixed walk. Binary adjacency gives
$K_{ij}^2=q(w_j/s_i)K_{ij}-(q-1)\delta_{ij}u_i^2$.
Sum against $\pi_i/\pi_j$ and subtract the one-dimensional constant block. In particular $E=0$ at $s=\mathbf1$. For fractional arcs in $[0,1]$ the trace formula is unchanged. To retain the norm identity, add $q^2\sum_{ij}(\pi_i/\pi_j)(w_j/s_i)^2 A_{ij}(1-A_{ij})$ to $E$. The subsequent graph tests use binary adjacency.

Let $\eta=\|T\|_{\rm HS}^2-\sum_{\lambda\in\sigma(T)}|\lambda|^2$. It is the squared norm of the strictly upper triangular part in unitary Schur form. For this contraction
$$
             \eta\ \ge\ \tfrac1{16}\|TT^*-T^*T\|_{\rm HS}^2.         \tag{10}
$$
Indeed write $T=D+N$ in Schur form and expand $[T,T^*]=[N,T^*]+[D,N^*]$. Both $\|D\|$ and $\|T\|$ are at most one. The adjoint in (10) is stationary. Small defect is not needed. A large defect contributes to the lower bound below.

### 3.2 A spectral and resolvent inequality with an exact remainder

Let $f(z)=\sum_{k\ge2}a_k z^k$ be real-coefficient and analytic on a disk of radius greater than one. Require
$$
 f(1)=1,\qquad f(t)\le t^2\ (0\le t\le1),\qquad a_k\le0\ (k>q).
$$
Examples include any convex combination of $z^2,\ldots,z^q$. Define
$$
 B_f=\sum_i(u_i^2-f(u_i)),\quad
 C_f=\sum_{k>q}(-a_k)(\operatorname{tr}K^k-S_k),\quad
 H_f(z)=|z|^2+(q-1)\operatorname{Re} f(z).
$$
Both $B_f,C_f$ are nonnegative, the latter by the contribution of all holds. Absolute convergence follows from finite dimension and stochasticity.

**Theorem 5 (weighted spectral localization).** There is an exact identity
$$
 \boxed{q(W-1)=E+\eta+(q-1)(B_f+C_f)+\sum_{\lambda\in\sigma(T)} H_f(\lambda).} \tag{11}
$$
Consequently $W\ge1$ if the spectrum lies in $H_f\ge0$. More generally the total negative part of $H_f$ can be paid by the positive part and the three nonnegative terms in (11). A strict violation must escape **every** admissible localization, with a quantitative excess.

*Proof.* The trace of $f(T)$ is $S_2-B_f-C_f-1$ by (9) and Perron deletion. Substitute the Schur identity in (9) and collect terms. No eigenbasis assumption enters. $\square$

For $f=z^q$, a violation at $q>2$ therefore has a nonconstant eigenvalue $\lambda=r e^{i\theta}$ with
$$
             r>(q-1)^{-1/(q-2)},\qquad
             \cos(q\theta)<-\frac{1}{(q-1)r^{q-2}}.              \tag{12}
$$
At $q=2$, $H_f=2(\operatorname{Re}z)^2$ and (11) already proves weighted CH via §3.3. For $q>2$ the disk $|z|\le(q-1)^{-1/(q-2)}$ forces strict $W>1$ if some $0<u_i<1$. Thus the disk cannot include every sharp example. For a $d$-out-regular graph the test is on the nonconstant eigenvalues of $(I+qA)/(1+qd)$, a shifted disk for adjacency, even if $A$ is defective.

A rational family with a genuine tail is
$$
 f(z)=z^q\left(1+b\frac{1-z}{1-az}\right),
 \qquad 0\le a<1,\quad 0\le b\le(q-2)(1-a).                       \tag{13}
$$
The coefficient at $q$ is $1+b$ and the remaining coefficients are $-b(1-a)a^j$ at $q+1+j$. For $t\in[0,1]$, $1-t^{q-2}\ge(q-2)t^{q-2}(1-t)$ gives the required diagonal bound. Its entire return contribution is
$$
 C_f=b(1-a)\left[\operatorname{tr} K^{q+1}(I-aK)^{-1}
                      -\sum_i\frac{u_i^{q+1}}{1-au_i}\right].     \tag{14}
$$
This is an exact geometric weighting of mixed returns of both parities. There is no interchange of the length of the first return through an edge with its number of realizations.

For an operator test write $f=z^2g$. By Hilbert–Schmidt Cauchy–Schwarz,
$$
 1-S_2+B_f+C_f=-\operatorname{tr}f(T)
 \le\|g(T)\|\,[qW-1-(q-1)S_2-E].
$$
In particular $(q-1)\|g(T)\|\le1$ suffices for $W\ge1$. In (13) this is a test of $T^{q-2}[I+b(I-T)(I-aT)^{-1}]$. Alternatively any disk bound $r(T)\le R<1$ used here can be certified by $\|T^\ell\|\le R^\ell$ for some $\ell\ge1$, by $W(T)\subseteq\{|z|\le R\}$, or by
$$
           \inf_{|\zeta|=1}\sigma_{\min}(\zeta I-T)\ge1-R.
$$
For the last assertion test a unit eigenvector in the radial direction of its eigenvalue, using contractivity. Here $r(T)$ denotes spectral radius and $W(T)$ numerical range. The singular-value conditions can be stronger than necessary on non-normal blocks.

### 3.3 Quantifiers and direct applications

The following ways of using the bounds give different graph classes. In this section a successful spectral test means one of the sufficient conditions for mass at least one, including §4 below.

* **For a prescribed weight**, normalize by its minimum score, the zero-score case being immediate. Zero coordinates can be deleted since surviving scores do not change. A sink strongly connected component of the remaining support keeps all its scores. A successful test there suffices.
* **For every weight**, it suffices to test the single vector $w=M_H^{-1}\mathbf1$ whenever positive on each strongly connected induced subgraph $H$. Indeed choose an induced violation of least order and an extreme optimum of the probability LP (1) with variable minimum $t>1$. All coordinates are positive by minimality, and restriction to a proper sink component would give another violation. If fewer than $|H|$ scores bind, their equalities and normalization admit a nonzero two-sided feasible direction, contradicting extremality. Scaling by $t$ therefore gives this equalizer of mass $1/t<1$. The integer determinant is $1\bmod q$, so inversion is valid. This is the equal-score reduction of W3. This sufficient test may involve exponentially many subgraphs.
* **A single reverse test** suffices if $p=M^{-\top}\mathbf1\ge0$. Apply the preceding prescribed-weight argument on the reverse graph to $p$ with score one. If $\sum p_i\ge1$, normalization gives a dual strategy proving $v\le1$. The direction of this test matters.
* **For literal CH**, no irreducibility or support search is necessary. Put $u_i=1/(1+qd_i)$ and $K=D_u M$. Then $\operatorname{tr}K^j=S_j$ for $j\le q$ and $\|K\|_F^2=q\sum u_i-(q-1)S_2$ by rows. Delete one eigenvalue $1$ from the multiset and use the full Euclidean Schur departure of $K$ as $\eta$. The same proof of (11) holds with $E=0$, $W=\sum u_i$. Thus spectral localization proves the stronger harmonic bound $\sum_i(1+qd_i)^{-1}\ge1$, implying $n\ge1+qd$. The stationary contraction estimates need their own metric and are not asserted for this Euclidean $K$.
* **For in-regular graphs** with common indegree $d'$, apply this last test to the reverse graph. It yields $n\ge1+qd'$, so uniform averaging proves weighted CH on the original. In particular for a graph regular in both directions one checks only its own normalized spectrum.

These statements concern the designated operator at the indicated weights. An eigenvalue test on the unweighted full graph alone has not been shown to propagate to all induced weighted equalizers.

### 3.4 A family with arbitrary row omissions

Use as the **reverse** graph the shift on injective $q$-tuples from an alphabet of size $q+d+h$. In each state keep any $d$ of the $d+h$ symbols absent from it, drop the first symbol and append the chosen one. A repeated symbol must be more than $q$ positions apart, proving the girth assertion. For $K=(I+qA_{\rm rev})/(1+qd)$ couple two copies for $q$ steps with common holding decisions and maximal coupling of the two uniform append laws. The chance of any hold is at most $q/(1+qd)\le1/d$. At each append the two sets differ on at most $q+h$ choices on either side. With no failure the histories coincide. Hence on complex functions, for $\operatorname{osc}f=\max_{x,y}|f(x)-f(y)|$,
$$
       \operatorname{osc}(K^q f)\le\frac{1+q(q+h)}d\operatorname{osc}f.
$$
This is a norm bound on the quotient by constants. In particular $d\ge(1+q(q+h))(q-1)^3$ suffices for (12) to be excluded for $q>2$, since $3(q-2)\ge q$. The reverse test proves weighted CH with arbitrary omissions. For $h=0,d>1$, two words with the same suffix of length $q-1$ and distinct initial letters have common successors and no common predecessors. Thus the graph is non-normal. Periodic words of $q+1$ and $q+2$ distinct symbols give both return lengths. This sparse example illustrates a multistep estimate, with no claim that a spectral proof is needed to count its vertices.

## 4. Optimizing the disk test over a family of positive kernels

A single moment gives a required gap of order $(\log q)/q$. The following finite symmetric eigenproblem reduces it to order $1/q$. It optimizes a specified family of certificates, without any assertion of optimality over all analytic functions in (11). The uniform-coefficient disk inequality underlying this argument appears in [the monograph, §13, sharpened Fejér lemma](../../../paper/datg/sections/sec13_14_winding.tex#L185). We allow arbitrary autocorrelations, scale the disk and solve the resulting limiting optimization.

**Theorem 6.** For $0<R\le1$ form the $(q+1)$-square real symmetric matrix
$$
 (B_R)_{ij}=\begin{cases}R^{2-|i-j|}&|i-j|\ge2,\\0&|i-j|<2,\end{cases}
 \qquad 0\le i,j\le q.
$$
If $\lambda_{\max}(B_R)\ge3(q-1)$, the disk $|z|\le R$ is a sufficient localization in (11). One may adjoin the sector $|\arg z|\le\pi/(2q)$ without any radius restriction. For $q>2$ the explicit choice
$$
                R=\left(\frac{q}{3(q+1)}\right)^{3/(q-2)}            \tag{15}
$$
suffices. For $q>2$ the largest radius $R_q$ certified by the matrix satisfies
$$
 q(1-R_q)\longrightarrow \alpha_*=\beta_*\tanh(\beta_*/2),
 \qquad \sinh\beta_*=3\beta_*,\quad\beta_*>0.                     \tag{16}
$$

*Proof.* Take $b_j\ge0$, $\sum_{j=0}^q b_j^2=1$, $p(z)=\sum b_jz^j$, $c_k=\sum_{j=0}^{q-k}b_j b_{j+k}$ and $U(z)=\sum_{k=2}^q c_k z^k$. For $|z|\le1$,
$$
              2\operatorname{Re}U(z)\ge |z|^2(|p(z)|^2-3).          \tag{17}
$$
Indeed for $|w|=r<1$,
$$
 \left[r^2(1-\operatorname{Re}w)+(1-r^2)\operatorname{Re}\frac{w^2}{1-w}\right]
 |1-w|^2=2(\operatorname{Re}w-r^2)^2.
$$
Average at $w=z e^{i\theta}$ against $|p(e^{i\theta})|^2\,d\theta/(2\pi)$. The Fourier coefficients are the $c_k$. This gives $(1-r^2)\operatorname{Re}U(z)\ge-r^2(1-c_1\operatorname{Re}z)$. Also
$|p(z)|^2\le1+2c_1\operatorname{Re}z+2\operatorname{Re}U(z)$
by the Poisson integral and Jensen, since the right side is the harmonic extension of $|p|^2$ on the circle. Multiply the last bound by $r^2$, use the first, and pass to the boundary by continuity. This proves (17). Boundary positivity by itself would only control a constant error, whereas (17) has the required quadratic zero at the origin.

Put $F(z)=2R^2 U(z/R)/3$. Then $F(1)=b^\top B_R b/3$, maximized by a nonnegative unit eigenvector since replacing entries by absolute values cannot decrease the quotient. For that vector take $f=F/F(1)$. The coefficients are nonnegative and sum to one. With $\gamma=(q-1)/F(1)\le1$, (17) gives
$$
           H_f(z)\ge |z|^2\left(1-\gamma+\tfrac{\gamma}{3}|p(z/R)|^2\right)
                  \quad (|z|\le R).                               \tag{18}
$$
In the stated sector all the real monomials $\operatorname{Re}z^k$ are nonnegative for $2\le k\le q$. Both conclusions follow from (11). For constant $b_j=1/\sqrt{q+1}$, the coefficients $q+1-k$ for $k=2,\ldots,q$ have sum $q(q-1)/2$ and weighted mean of $k-2$ equal to $(q-2)/3$. Convexity gives
$F(1)\ge q(q-1)R^{-(q-2)/3}/(3(q+1))$, proving (15).

For $q>2$ the eigenvalue is continuous, decreases as $R$ increases, diverges at zero and is at most $q-1$ at one by row sums. Strict decrease follows from positivity of the top eigenvector on the connected graph of pairs at separation at least two. For fixed $\alpha>0$ take $R=e^{-\alpha/q}$. Then $\lambda_{\max}(B_R)/q$ tends to the largest eigenvalue of
$$
                   (K_\alpha h)(x)=\int_0^1 e^{\alpha|x-y|}h(y)\,dy .
$$
Indeed the equal-cell step kernel with values $(q+1)(B_R)_{ij}/q$ has precisely the normalized matrix on normalized cell indicators and is zero on their orthogonal complement. It converges in $L^2$ of the square by bounded convergence, hence in operator norm. For the unique $\beta>0$ solving $\beta\tanh(\beta/2)=\alpha$, the positive function $h(x)=\cosh(\beta(x-1/2))$ has eigenvalue
$$
             \Lambda=\frac{2\alpha}{\beta^2-\alpha^2}=\frac{\sinh\beta}{\beta}.
$$
To check, $g=K_\alpha h$ satisfies $g''=\alpha^2g+2\alpha h$, $g'(0)=-\alpha g(0)$ and $g'(1)=\alpha g(1)$. The function $\Lambda h$ satisfies the same problem and the homogeneous difference vanishes by the two boundary conditions. Positivity certifies the top eigenvalue, for example by integrating $2|u(x)u(y)|\le u(x)^2 h(y)/h(x)+u(y)^2 h(x)/h(y)$ for real $u$. Both $\beta\tanh(\beta/2)$ and $\sinh\beta/\beta$ increase strictly for $\beta>0$. Bracketing the finite thresholds on either side of $\Lambda=3$ gives $-q\log R_q\to\alpha_*$, proving (16). $\square$

The loss for exceptional modes is explicit. In (11) sum the lower bound (18) over the inside modes, retain (10), and pay $\sum_{|\lambda|>R}(-H_f(\lambda))_+$ from those contributions and $E+(q-1)(B_f+C_f)$. This permits outliers without any claim of a universal spectral gap. The [formal spectral obstructions of Wave 11, §2, Theorem 8](../wave11_slot2_spin_twisted_2q/report.md) are a further reason to separate necessary moment conditions from realizability by binary walks.

## 5. Stationary Hoffman bounds and compression

There is a second weighted criterion that uses the original graph directly, without restricting weights or checking induced equalizers. Work on any sink strongly connected component with at least two vertices. A singleton sink immediately proves $v\le1$. Use the ordinary successor walk $P_{ij}=A_{ij}/d_i$ on the component, its stationary probability $\mu$, and $\mathcal H_0=\mathbf1^\perp$ in $L^2(\mu)$. Write
$$
       h=\sum_i\mu_i/d_i,\qquad \alpha_i=\mu_i/(h d_i).
$$

**Theorem 7 (stationary ratio and interlacing).** Let $C$ be any real matrix with $C\mathbf1=\mathbf1$, $\mu^\top C=\mu^\top$ and support on pairs joined by walks of lengths $1,\ldots,q$. Entries may have either sign. Put
$$
       Z=\operatorname{Re}(C|_{\mathcal H_0}),\qquad
       \beta=-\lambda_{\min}(Z).
$$
Then $\beta\ge1/(m-1)$ for component order $m$. For any nonempty set $U$ on which the principal block $C[U,U]$ vanishes,
$$
 \mu(U)\le\frac{\beta}{1+\beta},\qquad
 v_q(D)\le\max_i\frac{\mu_i(q+1/d_i)}h
       \le\frac{(q+1/d_{\min})\beta}{h(1+\beta)}.                  \tag{19}
$$
In particular $\beta\le h/(q+1/d_{\min}-h)$ proves weighted CH, where degrees in (19) are in the sink component. For constant outdegree $d$ in the component the threshold is $1/(qd)$, with no indegree assumption.

*Proof.* The diagonal vanishes by girth, so $\operatorname{tr}Z=-1$. Test the Hermitian part on $\mathbf1_U=\mu(U)\mathbf1+f$ with $f$ centered. The principal-block condition gives
$0=\mu(U)^2+\langle f,Z f\rangle\ge\mu(U)^2-\beta\mu(U)(1-\mu(U))$.
Apply this to each singleton. The row law $\alpha$ extended by zero has $(M^\top\alpha)_i=\mu_i(q+1/d_i)/h$ in the component by stationarity and zero outside, proving (19).

More precisely, if $\xi_1\ge\cdots\ge\xi_m$ are the eigenvalues of $\operatorname{Re}C$ in this metric, and $s=|U|$, then $\xi_s\ge0\ge\xi_{m-s+1}$. This is Hermitian interlacing with the zero compression to the $s$ weighted coordinate vectors, or directly the minimum–maximum principle on that subspace. For several disjoint such sets, use columns $\mathbf1_{U_i}/\sqrt{\mu(U_i)}$ to compress. The real symmetric matrix with entries
$$
 \frac{\sum_{x\in U_i,y\in U_j}(\mu_x C_{xy}+\mu_y C_{yx})}
      {2\sqrt{\mu(U_i)\mu(U_j)}}
$$
has zero diagonal and its $j$th eigenvalue lies in $[\xi_{m-s+j},\xi_j]$ for $s$ columns, by the same principle. No interlacing of complex eigenvalues of a principal digraph is used. $\square$

One may minimize $\beta$ by an SDP over the displayed affine constraints using $Z+\beta I\succeq0$. Equivalently, $\beta$ bounds the largest value of the stationary Dirichlet form $\operatorname{Re}\langle f,(I-C)f\rangle$ on the centered unit sphere by $1+\beta$. For nonnegative $C$ this form is $\tfrac12\sum\mu_i C_{ij}|f_i-f_j|^2$. The admissible class includes real polynomials $p(P)$ with $p(0)=0,p(1)=1,\deg p\le q$, and affine combinations of products of up to $q$ arc-supported Markov kernels preserving $\mu$, each product having positive length. For example $\|(P|_{\mathcal H_0})^q\|\le h/(q+1/d_{\min}-h)$ suffices by taking $C=P^q$.

Equality in the trace floor $\beta=1/(m-1)$ forces $Z=-I/(m-1)$ and $\mu$ uniform by the singleton bounds. Conversely on $C_{qd+1}^{1,\ldots,d}$ every shift by $1,\ldots,qd$ factors into at most $q$ allowed shifts. Their mean $C=(J-I)/(qd)$ attains the floor and proves (19) sharply. In this example the average can also be written $C=A S_q(U^d)/(qd)$ by (28) below. A one-step singular gap is unnecessary.

### A Schur complement retaining the non-normal walk geometry

In (9) put $U_i=T^i$ for $0\le i<q$, $G_{ij}=\langle U_i,U_j\rangle_{\rm HS}$ and $c_i=1-S_{i+1}$. All matrices are real in a real orthonormal basis. The Gram matrix of the $U_i$ followed by $-T^*$ is
$$
 \begin{pmatrix}G&c\\c^\top&qW-1-(q-1)S_2-E\end{pmatrix}\succeq0.
$$
Indeed the cross entries are $-\operatorname{tr}T^{i+1}$. Projection onto the span, even with dependencies, gives
$$
                 qW\ge1+(q-1)S_2+E+c^\top G^\dagger c .           \tag{20}
$$
Here $G^\dagger$ is the inverse on the range, zero on the kernel. This yields another sufficient test when the right side reaches $q$. Unlike the trace list, $G$ records mixed products of the walk and its adjoint. Enlarging the test space by matrices with computable cross traces can only improve the projection bound.

For example, for the **open** $d$-out-regular walk $P$ on an irreducible component, $\|P\|_{\rm HS(\mu)}^2=m/d$ since $P_{ij}^2=P_{ij}/d$. For any $\mu$-stationary Markov $Q$ supported on lengths $0,\ldots,q-1$, $\operatorname{tr}PQ=0$. Removing constants and applying exactly the same projection gives
$$
       (m/d-1)\|Q-\mathbf1\mu^\top\|_{\rm HS(\mu)}^2\ge1 .
$$
A squared norm at most $d/((q-1)d+1)$ proves the literal bound. On the tight circulant take $Q$ uniform on shifts $0,\ldots,(q-1)d$, including the identity. Its squared centered norm is exactly $n/((q-1)d+1)-1$. This shows why retaining the whole space of allowed paths can attain equality.

## 6. A directed Lovász sandwich

We first separate the two inputs, then fix them using the graph and the cutoff. This keeps the classical specializations meaningful even though a symmetric graph with an edge would violate directed girth. The mask is a budget on pair correlations. The score matrix supplies the orientation.

For $B\ge0$ square and $\Omega=\Omega^\top\ge0$ entrywise with positive diagonal put
$$
 F_B(X)=\sum_i\min_j(XB^\top)_{ij},\qquad
 g_\Omega(X)=\sum_{ij}\Omega_{ij}|X_{ij}|,\qquad
 \Theta_{\mathcal K}(B,\Omega)=\max_{X\in\mathcal K,\ g_\Omega(X)\le1} F_B(X).
                                                                    \tag{21}
$$
Use the real cones $\mathrm{CP}=\{\sum_\ell v_\ell v_\ell^\top:v_\ell\ge0\}$, $\mathrm{DNN}=\{X\succeq0:X\ge0\}$ and $\mathrm{PSD}=\{X\succeq0\}$. Maxima exist by the diagonal bound and two-by-two minors. For CP, the trace-one base is the convex hull of a compact set of unit rank-one matrices, hence compact. The DNN and PSD programs are SDPs by introducing lower bounds for the row minima and upper bounds for absolute values. CP is a mathematical intermediate cone, with no efficient SDP representation assumed.

**Definition.** Let $\Omega$ be the twin mask at $q$ of [W2, §1](../astra_w2_1_master_dnn_signed_contrasts_allq/report.md). First take the Boolean union at $(i,j)$ of
$$
 \operatorname{dist}(i,j)\le\lceil q/2\rceil,\quad
 \operatorname{dist}(j,i)\le\lfloor q/2\rfloor,\quad
 O(i)\cap O(j)\ne\varnothing,\quad I(i)\cap I(j)\ne\varnothing .
$$
Then symmetrize by averaging with its transpose. Write
$\vartheta_q^{\rm dir}=\Theta_{\rm PSD}(M,\Omega)$ and
$\vartheta_q^{\rm dir\,\prime}=\Theta_{\rm DNN}(M,\Omega)$.
These names designate the invariants proposed here. The half entries are retained. A shared-successor or bare budget can be substituted explicitly. The bare $\Omega_{q+1}$ LP of W2 omits the semidefinite constraint and uses a different cutoff.

**Theorem 8 (sandwich and classical section).** Let $I\le\Omega\le J$ entrywise with diagonal one and let $H$ be the undirected graph of off-diagonal entries equal to one. Write $v(B)$ for (1) with $B$ in place of $M$. Then
$$
 \begin{aligned}
 v(B)&\le\Theta_{\rm CP}\le\Theta_{\rm DNN}\le\Theta_{\rm PSD}
           \le v(B)\vartheta(H)\le v(B)\chi(\overline H),\\
 \Theta_{\rm CP}&\le v(B)\alpha(H),\qquad
 \Theta_{\rm DNN}\le v(B)\vartheta'(H),\\
 \Theta_{\rm PSD}&\le \min_{Q\ge0,\ Q\mathbf1=\mathbf1}
       \lambda_{\max}\operatorname{Sym}(QB)
       \le\min_Q\|QB\|\le\|B\| .
 \end{aligned} \tag{22}
$$
The first spectral upper bound is an equality for $\Omega=I$. All three values equal $v(B)$ at $\Omega=J$. At $B=J,\ \Omega=I+A_H$, the three values in order are exactly $\alpha(H),\vartheta'(H),\vartheta(H)$ in the conventions of [Lovász](https://people.orie.cornell.edu/miketodd/orie6327/lovshannon.pdf) and [Schrijver](https://ir.cwi.nl/pub/9904/9904D.pdf).

*Proof.* For a nonnegative $w$, $F_B(ww^\top)=(\sum w_i)\min(Bw)$. Take an optimal unit-mass $w$. The lower bound follows since $g_\Omega(ww^\top)\le1$. For an optimal row law $p$ let $b=B^\top p$, so $0\le b\le v(B)\mathbf1$. Then $F_B(X)\le\mathbf1^\top Xb$. For entrywise nonnegative $X$ this is at most $v(B)\langle J,X\rangle$.

Recall the trace-one theta program maximizing $\langle J,X\rangle$ on PSD matrices with zeros on edges of $H$, and its DNN version. For any PSD $X$, removing each edge entry $a=X_{ij}$ and adding $|a|$ to both endpoint diagonals is a PSD update by $|a|(e_i-\operatorname{sgn}(a)e_j)(e_i-\operatorname{sgn}(a)e_j)^\top$. It preserves DNN when applicable, never decreases the objective and costs total trace at most $g_\Omega(X)$ including the original diagonal. Thus $\mathbf1^\top X\mathbf1\le\vartheta(H)g_\Omega(X)$, with the DNN improvement. For signed $X$, apply the PSD bound also to $D_b XD_b$ and use Cauchy–Schwarz for $\mathbf1^\top X b$. For CP, each nonnegative factor satisfies
$(\sum w_i)^2\le\alpha(H) w^\top(I+A_H)w$.
Indeed with fixed sum one can merge masses on adjacent vertices onto one of their endpoints without increasing the quadratic cost, since it is affine along that segment. Finish by Cauchy–Schwarz on an independent support and sum over factors.

For $B=J$ the objective is $\langle J,X\rangle$, and the edge-zero optimizers or a normalized independent-set square give the opposite bounds on the indicated mask. For the coloring inequality, represent a feasible theta matrix by Gram vectors. Vectors in each clique of $H$ are orthogonal. Sum by cliques in a partition and use Cauchy–Schwarz on the clique sums. Finally $F_B(X)=\min_Q\langle\operatorname{Sym}(QB),X\rangle$ over stochastic $Q$. With $\Omega=I$, compact minimax on $X\succeq0,\operatorname{tr}X\le1$ gives the top eigenvalue (nonnegative by entrywise positivity of the symmetrization). Larger masks only decrease the supremum. $\square$

### 6.1 Dual completion, interlacing and a Hoffman formula

For stochastic $Q$ write $S=\operatorname{Sym}(QB)$. The signed value is the least $t\ge0$ for which there exist such $Q$ and symmetric $C$ with
$$
                    |C|\le t\Omega,\qquad C-S\succeq0 .             \tag{23}
$$
For DNN the condition is $t\Omega-S=P+N$, $P\succeq0,\ N\ge0$ entrywise, both symmetric. For CP it is copositivity of $t\Omega-S$ (nonnegative quadratic form on nonnegative vectors). To verify necessity, separate the compact convex set of $S$ from the box $|C|\le t\Omega$ minus the PSD cone, a closed convex set. A finite upper separating functional must be PSD and the box support function is $t g_\Omega(X)$. This contradicts the definition if $t$ is an upper bound. For DNN use the set of all $t\Omega-P-N$ with the indicated penalties. The sum of these cones is closed since the nonnegative diagonals bound the PSD summand by its minors. For CP the same separation uses the dual of the closed CP cone. Sufficiency follows by pairing. Scaling shows that $\vartheta_q^{\rm dir\,\prime}$ is exactly the reciprocal of the maximum level in MASTER-DNN with this mask. This identifies the inherited part of the construction.

Here is a usable completion. Suppose $H$ is $r$-regular with $r>0$ and least eigenvalue $\tau\le-1$ (compress to an edge). Put $e=\mathbf1/\sqrt n$, $P_0=I-ee^\top$, $k=e^\top S e$, $c=\|P_0 S e\|$ and $a=\max(0,\lambda_{\max}(P_0 S P_0|_{e^\perp}))$. For any $s\ge0$,
$$
 \Theta_{\rm PSD}\le
 \max\left\{s,\ \lambda_{\max}
                 \begin{pmatrix}k-sr&c\\c&a-s\tau\end{pmatrix}\right\}.       \tag{24}
$$
Indeed $C=tI+sA_H$ is in the box for $t\ge s$. Split any unit vector along $e$ and its orthogonal complement to bound the form of $S-sA_H$ by the displayed two-dimensional form on the component norms. The compression interlaces $S$, and $a$ may be replaced by the larger $\|P_0QB P_0\|$. Equivalently, for $t>k-sr$ one needs $t\ge a-s\tau+c^2/(t-k+sr)$ in addition to $t\ge s$. The term with $c$ records the failure of the constant direction to reduce the symmetrized product.

When $c=0$, nonnegativity of $S$ and its constant row sum give $a\le k$. Take $s=(k-a)/(r-\tau)$ to obtain $(ra-k\tau)/(r-\tau)$. For $B=J$ this is Hoffman's $-n\tau/(r-\tau)$. At $B=J$ and $\Omega=I+A_H$ a square supported on a part attains it on every complete multipartite graph with equal part sizes.

### 6.2 When the cones agree

**Theorem 9.** For every entrywise nonnegative $\Omega\succeq0$ with positive diagonal, all three values coincide with
$$
        \max_{w\ge0,\ w\ne0}\frac{(\mathbf1^\top w)\min(Bw)}{w^\top\Omega w}.  \tag{25}
$$
In particular an indefinite mask is necessary for a gap among these cones.

*Proof.* For feasible PSD $X$ put $t^2=\mathbf1^\top X\mathbf1$. If $t=0$ then $X\mathbf1=0$ and $F_B(X)\le0$. Otherwise set $w=|X\mathbf1|/t$ and let $D$ be the diagonal of the corresponding signs, using $+1$ at zero. By PSD Cauchy–Schwarz, $ww^\top\preceq DXD$. Thus $w^\top\Omega w\le\langle\Omega,DXD\rangle\le g_\Omega(X)$. Also
$$
 F_B(X)\le\min_j(BX\mathbf1)_j\le t\min(Bw)\le(\mathbf1^\top w)\min(Bw).
$$
The last inequality follows from $\mathbf1^\top w\ge t$. This gives a dominating rank-one feasible matrix. $\square$

For disjoint cells $C_i$ and $\Omega=\bigoplus_i a_i J_{C_i}$, $a_i>0$, put $\beta_i(p)=\max_{j\in C_i}(B^\top p)_j$. The common value is exactly
$$
 \frac12\min_{p\in\Delta_n}
 \left[\sum_i\frac{\beta_i(p)}{a_i}+
 \sqrt{\left(\sum_i\frac1{a_i}\right)\left(\sum_i\frac{\beta_i(p)^2}{a_i}\right)}\right]. \tag{26}
$$
Indeed at fixed cell masses $x_i$, minimax inside the cells gives $\max_w\min(Bw)=\min_p\sum_i x_i\beta_i(p)$. In (25) normalize $\sum a_i x_i^2\le1$ and replace $xx^\top$ by $Y$ DNN with $\sum a_iY_{ii}\le1$. The objective becomes $\min_p\mathbf1^\top Y\beta(p)$ and the replacement is exact since $x_i=\sqrt{Y_{ii}}$ dominates all entries by products. Compact convex minimax applies as the expression is linear in $Y$ and convex in $p$. At fixed $p$ the maximum is the largest eigenvalue of the symmetrized product of $(a_i^{-1/2})$ and $(\beta_i a_i^{-1/2})$, attained with nonnegative coordinates. This gives (26). Thus the sufficient block test in [W2, §2.1](../astra_w2_1_master_dnn_signed_contrasts_allq/report.md) is also necessary for the exact block budget. Added cross budgets can lower the value.

### 6.3 Orientation and a strict gap

A star with $r$ leaves has twin budget $J$ in either orientation. Outward its value is $1/r$ by the two uniform leaf strategies. Inward it is one by the two strategies at the center. Hence the directed invariant distinguishes reversal even on DAGs with identical adjacency spectra.

Take a disjoint union of three directed $(q+1)$-cycles and an outward star with $r\ge3$ leaves $L$. The mask is all ones within components and zero across. The game value is $1/(r+3)$ by using masses $1,1,1,r$ normalized, uniform within cycles and on leaves, for both players. The three conic values are $3/(2r)$, strictly larger. For the lower bound use masses $1,1,1,3$ in (25). For the upper take $Q$ with all rows uniform on $L$, and in (23) take
$$
 C=S+\frac1{6r}\sum_{i=1}^3(3\mathbf1_{C_i}-\mathbf1_L)
                                   (3\mathbf1_{C_i}-\mathbf1_L)^\top .
$$
Within each cycle and among leaves the entries are $3/(2r)$, between center and leaves $1/(2r)$, elsewhere zero. Thus the signed upper bound is tight. The sandwich can lose information about the game even when no gap separates the cones.

## 7. Exact spectral geometry of the tight interval circulant

Put $n=qd+1$, $d\ge1$, and let $U$ be the forward cyclic shift. In §§7.1–7.2 and the following formulas $A=U+\cdots+U^d$ and $Z=U^d$. Write $S_q(X)=1+X+\cdots+X^{q-1}$. Uniform strategies give $v=1$. The following description uses both generators of the cyclic group.

**Theorem 10 (finite curve and determinant).** With $\omega=e^{2\pi i/n}$, Fourier index $k$ modulo $n$, the constant mode is $\lambda_0=d$ and
$$
 \lambda_k=e^{\pi i k(d+1)/n}\frac{\sin(\pi kd/n)}{\sin(\pi k/n)}
           =-\frac1{S_q(\omega^{kd})}\quad(k\ne0).
                                                                    \tag{27}
$$
In particular $|\lambda_k|>1/q$ for $k\ne0$, and
$$
 \begin{aligned}
 A S_q(Z)&=J-I,& A^{-1}&=J/d-S_q(Z),\\
 F_A(t)&=(1-dt)\prod_{\zeta^n=1,\ \zeta\ne1}(S_q(\zeta)+t),\\
 \det M&=(-1)^{n-1}n^2
   \prod_{\zeta^n=1,\ \zeta\ne1}
           \left(\sum_{j=0}^{q-2}(q-1-j)\zeta^j\right).
 \end{aligned}                                                       \tag{28}
$$
The last product is an integer. Also
$$
 \operatorname{tr}A^k=0\quad(1\le k\le q),\qquad
 \operatorname{tr}A^{q+1}=n\binom{d+q-1}{q}.                        \tag{29}
$$

*Proof.* The geometric sum gives the first formula in (27). The integers $1,\ldots,qd$ are tiled once by $a+jd$ for $1\le a\le d$, $0\le j<q$. This proves the first line of (28) and the reciprocal formula. The map $\omega^k\mapsto\omega^{kd}$ permutes the roots, and $|S_q(\zeta)|<q$ unless $\zeta=1$. Since $\gcd(n,q)=1$, the product of $S_q(\zeta)=(\zeta^q-1)/(\zeta-1)$ over nontrivial roots is one. Factor the determinant and put $t=-q$, using $S_q(X)-q=(X-1)\sum_{j=0}^{q-2}(q-1-j)X^j$ and $\prod_{\zeta\ne1}(1-\zeta)=n$. The residual product is the determinant of multiplication by the indicated integer polynomial modulo $1+X+\cdots+X^{n-1}$. Finally a return requires the step sum to be a positive multiple of $n$. Through $q$ steps this is impossible. At $q+1$ steps the only multiple is $n$ and the deficits from step $d$ sum to $d-1$. Counting weak compositions gives (29). $\square$

Thus the coefficient of $t^{q+1}$ in $F_A$ is $-n\binom{d+q-1}{q}/(q+1)$. For every polynomial $p$, $W(p(A))$ is exactly the convex hull of the complex points $p(\lambda_k)$, by taking squared moduli of Fourier coordinates. The singular values of $zI-A$ are the distances $|z-\lambda_k|$. Consequently the closed $\epsilon$-pseudospectrum, defined by $\sigma_{\min}(zI-A)\le\epsilon$, is the union of the closed disks of radius $\epsilon$ at these points.

### 7.1 The precise instability at the score parameter

**Theorem 11.** For $d\ge2$ the minimum singular value of $M$ is attained precisely at the two modes $kd\equiv\pm1\bmod n$ (equivalently $k\equiv\mp q$). With $x=\pi/n$,
$$
 \sigma_{\min}(M)=
 \left|1-\frac{q\sin x}{\sin(qx)}e^{-i(q-1)x}\right|,\quad
 \|R(-1/q)\|=\frac q{\sigma_{\min}(M)},\quad
 \sigma_{\min}(M)\sim\frac{\pi(q-1)}n\quad(d\to\infty),             \tag{30}
$$
uniformly in $q\ge2$. For $d=1$, the value is $q-1$ if $n$ is even and $\sqrt{1+q^2-2q\cos(\pi/n)}$ otherwise.

*Proof.* For $d=1$ minimize $|1+q\zeta|$ directly. For $d\ge2$ parameterize nontrivial $\zeta$ up to conjugacy as $e^{2i\theta}$ with $x\le\theta\le\pi/2$. On $0<\theta<\pi/q$, let $p=q\sin\theta/\sin(q\theta)$ and $\phi=(q-1)\theta$. Then $p$ increases strictly from one since $t\cot t$ decreases on $(0,\pi)$, and $\phi$ increases in $(0,\pi)$. Thus $m(\theta)^2=|1-q/S_q(\zeta)|^2=1+p^2-2p\cos\phi$ increases strictly.

It remains to exclude all other arcs. There $m(\theta)\ge q\sin(\pi/q)-1$ by $|\sin(q\theta)|\le1$. Set $r=\pi/(2q)$, $P=q\sin r$, $c=\cos r$, $u=2/q$. We have $x<r$ and
$$
 m(x)^2<m(r)^2=1+(1-u)P^2\le(2cP-1)^2 .
$$
For the last step $P\ge\sqrt2$ by concavity of sine on $[0,\pi/4]$, and $c^2\ge1-u/2$ by concavity of cosine on $[0,\pi/2]$. Writing $h=c^2-1+u/2\ge0$ gives
$$
 (4c^2-1+u)^2-8c^2=(1-u)^2+(16-8u)h+16h^2\ge0 .
$$
Hence $(4c^2-1+u)P\ge4c$, as required. Since $2cP=q\sin(\pi/q)$ and the constant score eigenvalue is $n$, the claimed modes are the unique minimizers up to conjugacy. Finally $p(x)=1+O((qx)^2)$ while $(q-1)x\asymp qx=O(1/d)$, which gives the uniform equivalence by expanding the complex exponential. $\square$

In particular the resolvent grows like $qn/(\pi(q-1))$ at this negative argument even though the operators are normal. This is genuine proximity to spectrum. The arithmetic nonvanishing $\det M\equiv1\bmod q$ gives no uniform conditioning.

### 7.2 Two limits on different scales

Fix $q$ and let $d\to\infty$. Without rescaling, the empirical eigenvalue measure tends weakly to the law of $-1/S_q(\zeta)$ for Haar-uniform $\zeta$ on the unit circle. Indeed (27) supplies an equally spaced mesh with a single replaced point. Against bounded continuous tests the composition is Riemann integrable after arbitrary definition at the finitely many poles. More precisely, uniformly in $t>0$, the discrepancy of the tail $|\lambda|>t$ from this law is $O(q/n)$. The equation $|S_q|^2=t^{-2}$ has at most $2(q-1)$ roots on the circle, so this follows by counting intervals. The limiting tail satisfies
$$
 \Pr\{|1/S_q(\zeta)|>t\}\sim\frac{2\cot(\pi/(2q))}{\pi q\,t}.
$$
At each nontrivial $q$th root $\xi$ the magnitude of the angular derivative of $S_q$ is $q/|\xi-1|$. Add the lengths of the resulting arcs and use $\sum_{j=1}^{q-1}\sin(\pi j/q)=\cot(\pi/(2q))$.

At Perron scale take centered indices $-n/2<k\le n/2$, pad the sequence $\lambda_k/d$ by zero elsewhere and put
$$
 \nu_k=q\int_0^{1/q}e^{2\pi ikx}\,dx
       =e^{\pi ik/q}\frac{\sin(\pi k/q)}{\pi k/q},\qquad \nu_0=1 .
$$
Then $\sup_{k\in\mathbb Z}|\lambda_k/d-\nu_k|=O(1/d)$ with an absolute constant. Indeed, for retained $k\ne0$ put $\theta=\pi k/n$. The discrete mean is the continuous mean on $[0,d/n]$ multiplied by $e^{i\theta}\theta/\sin\theta=1+O(|\theta|)$, and that mean has magnitude at most $1/(d|\theta|)$. Changing the endpoint to $1/q$ costs at most $2/n$ by integrating the two uniform densities. Omitted indices have $|\nu_k|\le2q/(\pi n)$. For the actual finite spectrum the extra padded zero is within $O(1/d)$ of a retained high-frequency mode by (27). Thus the spectra converge in Hausdorff distance to $\{\nu_k:k\in\mathbb Z\}\cup\{0\}$, as do their closed $\epsilon$-neighborhoods to the corresponding neighborhood. Resolvent norms converge uniformly on compact sets away from that limit spectrum.

For fixed $q$ the bound $O_q((1+|k|)^{-1})$ follows from $|\sin\theta|\ge2|\theta|/\pi$. It gives $\ell^2$ convergence and the locally uniform entire-function limit
$$
 \det(I-tA/d)\ \longrightarrow
                 \prod_{k\in\mathbb Z}(1-t\nu_k)e^{t\nu_k}.          \tag{31}
$$
Indeed insert the exponential factors in the finite product using $\operatorname{tr}A=0$. On any compact $t$-disk the tails differ from one by a summable quadratic bound on the factors, and finitely many factors converge directly. The regularization matters because absolute summability of the first powers fails. By (29) and dominated convergence, $\sum_k\nu_k^j=0$ for $2\le j\le q$ and $\sum_k\nu_k^{q+1}=q/q!$. This locates the cancellations in the limiting spectrum as well as in the finite determinant.

### 7.3 What survives nilpotent attachment?

Let $A_0$ be the tight circulant and $N_\ell$ the forward shift on a path of $\ell$ vertices. Take
$$
 \mathcal A=\begin{pmatrix}N_\ell&B\\0&A_0\end{pmatrix},\qquad
 R_{\mathcal A}(z)=
 \begin{pmatrix}R_N(z)&R_N(z)B R_{A_0}(z)\\0&R_{A_0}(z)\end{pmatrix}.
$$
Both $B=0$ and $B=J_{\ell,n}$ preserve girth, the entire determinant (3) and the spectrum including $\ell$ zeros. Their minimum outdegrees are zero and $d$ respectively. In the fully joined case uniform strategies supported on the core give $v=1$. In the disjoint case a strategy of total core mass $a$ scores at most $a$ there and at most $1-a$ at the path sink, so $v\le1/2$. Thus even complete eigenvalue data cannot recover the game.

The resolvent has norm at least $|z|^{-\ell}$ by the top-right entry of the path block, so the closed pseudospectrum contains $|z|\le\epsilon^{1/\ell}$ as well as the disks of the core. The off-diagonal term retains the direction of the coupling, and for $B=J_{\ell,n}$ is $R_N(z)\mathbf1_\ell\mathbf1_n^\top/(z-d)$. In contrast the positive stationary law on the terminal core forgets the transient path. This is the correct reduction for an **upper** certificate on $v$, since a dual strategy on a sink component extends by zero. It does not recover all vertex degrees. Neither eigenvalues nor resolvent norms are asserted to be a sufficient statistic for CH on arbitrary graphs.

### 7.4 Unequal tight fibers and a change of normality

Here is a class in which the difference between adjacency and the stationary score operator can be calculated completely. A finite-dimensional quasinormal operator (one commuting with $A^*A$) is already normal. Indeed it preserves every singular subspace of $A^*A$, acting there as zero or a positive scalar times an isometry onto the same finite-dimensional space. A change of metric or a different normalization gives a more substantial distinction.

**Theorem 12 (unequal fibers).** Let $G$ be $q$-free with a positive probability $x$ satisfying $M_Gx=M_G^\top x=\mathbf1$. Replace each vertex $i$ by a $q$-free digraph $H_i$ regular in both directions of degree $e_i$, on $m_i=1+qe_i$ vertices, with all joins on the arcs of $G$. Write $A',M'$ for the new matrices, $M_i=I+qA_{H_i}$ and $D=\operatorname{diag}(\sqrt{m_i})$. Then the new graph is $q$-free, $v=1$, and in orthogonal direct sums
$$
 \begin{aligned}
 M'&\simeq D M_G D\ \oplus\ \bigoplus_i M_i|_{\mathbf1_i^\perp},\\
 L'&\simeq D_{\sqrt x}M_GD_{\sqrt x}\ \oplus
                \bigoplus_i (x_i/m_i)\,M_i|_{\mathbf1_i^\perp},
 \end{aligned} \tag{32}
$$
where $L'$ is the stationary conjugate of the score walk at the common optimal law $w_{iv}=x_i/m_i$. In particular if the base is regular and tight with uniform $x$ and the adjacency matrices of the base and every fiber are normal, $L'$ is normal even though $A'$ need not be.

*Proof.* Project a cycle crossing fibers to a positive closed walk as in Proposition 2. Inside each cell the score of the proposed law is $(1+qe_i)x_i/m_i=x_i$ before adding external scores. The same computation holds on transposing. Thus $M'w={M'}^\top w=\mathbf1$, and $w^\top M'D_w=w^\top$. Use the orthonormal indicators $\mathbf1_i/\sqrt{m_i}$ and their cellwise orthogonal complements. Both internal row and column sums of $M_i$ equal $m_i$, and all off-diagonal blocks are constant. This gives the first splitting, and multiplication on both sides by $D_{\sqrt w}$ gives the second. $\square$

Taking determinants in (32) gives an exact cancellation,
$$
                  \det M'=\det M_G\prod_i\det M_i .
$$
Indeed the $\prod_i m_i$ from $D M_G D$ cancels the constant factors removed in the fibers. The adjacency quotient in the first splitting is $D A_G D+\operatorname{diag}(e_i)$. Consequently its determinant factor and the centered fiber factors give the full Fredholm determinant, and its resolvent norm combines with the fiber norms by taking their maximum. At the game parameter the least singular value of the quotient lies between $(\min m_i)\sigma_{\min}(M_G)$ and $(\max m_i)\sigma_{\min}(M_G)$ by applying the extreme singular value inequalities to $D M_G D$ and to $D^{-1}(D M_G D)D^{-1}$. The smallest among this and the nonempty centered fiber minima is exactly $\sigma_{\min}(M')$.

For example take interval circulants throughout, with at least one base step, and one fiber of size $m+q$ while all others have size $m=1+qe$. At a predecessor of the exceptional cell the outdegree exceeds the indegree by $q$. Thus a diagonal entry of $[A',{A'}^*]$ is nonzero. Yet $L'$ is normal and all its modes are given by (27) and (32). These are positive weighted equalities on genuinely non-normal graphs. The scalar game substitution principle is consistent with [U6, §§4–5](../astra_u6_sovereign_datg_field_and_full_ch_synthesis/report.md). The orthogonal decompositions give the additional metric and resolvent information.

## 8. A two-sided singular-value obstruction

A minimal weighted failure would have to evade the sufficient conditions in §3 in **both** orientations. The two walks also give a common singular-value test that uses neither stationary law in isolation.

**Theorem 13.** On an induced violation of least order there are $x,y>0$ with
$$
 Mx=M^\top y=\mathbf1,\qquad \mathbf1^\top x=\mathbf1^\top y=W<1 .
$$
In fact the following operator statements hold for any positive pair solving these two equalities, with no mass hypothesis. Put $K_+=M D_x$, $K_-=M^\top D_y$,
$$
 C=D_{\sqrt y}M D_{\sqrt x},\qquad a=\sqrt x/\sqrt W,\quad b=\sqrt y/\sqrt W .
$$
Then $C$ is a contraction with $Ca=b,\ C^\top b=a$. Its squared singular values are the eigenvalues of the alternating walk $K_+K_-$. For $C_0=C-ba^\top$,
$$
 \|C_0\|_F^2=qW-1-(q-1)x^\top y .                                  \tag{33}
$$
For any real $R$ supported on pairs joined by walks of lengths $0,\ldots,q-1$ define
$$
 B=D_{\sqrt x}R D_{\sqrt y}^{-1},\qquad B_0=(I-aa^\top)B(I-bb^\top).
$$
Then
$$
 \left(\frac{x^\top R\mathbf1}{W}-\sum_i x_iR_{ii}\right)^2
       \le [qW-1-(q-1)x^\top y]\,\|B_0\|_F^2.                       \tag{34}
$$
In particular a witness $R$ with $B_0\ne0$ for which the left side is at least $(q-1)(1-x^\top y)\|B_0\|_F^2$ rules out $W<1$. One may test the whole allowed linear space by a Gram matrix as in (20).

*Proof.* Use §3.3 for the positive optimal column strategy $t x$, $t=1/W$. Pairing it with an optimal row strategy forces every column constraint tight, giving $M^\top y=\mathbf1$ after the same scaling. Every numerator of $y$ in Cramer's rule is $1\bmod q$ since $M\equiv I\bmod q$. Thus none vanishes, as in the congruence argument of [W4, §4.1](../astra_w4_1_tight_twin_free_and_sharp_face_dnn/report.md). For an arbitrary positive pair the totals agree by computing $y^\top Mx$ in two ways. Both kernels are stochastic, $y^\top K_+=x^\top$, $x^\top K_-=y^\top$, and Jensen gives contraction from $L^2(x)$ to $L^2(y)$ for $K_+$. In Euclidean coordinates this is $C$, and its adjoint represents $K_-$. The squared norm in (33) follows from $M_{ij}^2=qM_{ij}-(q-1)\delta_{ij}$ and removal of the rank-one isometry. Finally
$$
 \operatorname{tr}(CB)=\operatorname{tr}(M D_x R)=\sum_i x_iR_{ii}
                 =a^\top B b+\operatorname{tr}(C_0 B_0).
$$
The arc terms vanish by the support condition and girth. Substitute $a^\top B b=x^\top R\mathbf1/W$ and use Frobenius Cauchy–Schwarz. $\square$

The test is sharp on every tight interval circulant. Here $x=y=\mathbf1/n$. The sharp test adjusts the identity coefficient of the open-walk projection in §5 to reflect the smaller weight of a hold. Take
$$
                  R=J-M^\top/q .
$$
It has the required support, since the excluded offsets $n-d,\ldots,n-1$ are precisely the reversed steps, and $B_0=-(n/q)C_0^\top$. Thus (34) is an equality with a nonzero denominator.

### What would still have to be proved

A minimal weighted violation is strongly connected, has the positive pair above and must escape every spectral localization in both orientations. It must have strictly nested optimal Moser sets for the costs $x$ by (6), since $\sum_i x_i(Mx)_i=W>W^2$. It cannot have the transport property (4). A proposed proof by (34) would have to find sufficiently correlated short-walk matrices on these remaining supports, or combine the projection with another lower bound. Girth gives the vanishing cross terms but supplies no such lower bound here. Similarly, a universal certificate $\vartheta_q^{\rm dir\,\prime}\le1$ is not proved. Turning the necessary conditions into exclusions for every graph, even under plain normality with no positive intertwiners assumed, remains a separate problem.

## 9. Reproduction and status of the evidence

Run [the standalone verifier](verify_astra_datg2.py) from the repository root.

```bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg2_nonnormal_operator_resolvent_lovasz_allq/verify_astra_datg2.py
```

The required run exited **0** with no warnings. A second run under GNU time produced identical output, took **4.03 seconds** and peaked at **15,664 KiB** resident memory on this Linux host. No Python cache files appeared in the deliverable directory. The script checks its peak against 600,000,000 bytes and uses only standard-library integer and rational arithmetic for the mathematics.

| Argument | Independent finite checks |
|---|---|
| Positive transfers | 22 layered instances via small factor matrices, all root partitions of the two 16-vertex graphs, and 43,688 rooted Moser sets on cycle blowups |
| Stationary budgets | 18 exact stationary solves, all short traces, commutators, Gram projections and the full rational resolvent tail on flat and irregular inputs |
| Disk filters | 378 rational complex evaluations and 25 rational radii certified by clearing denominators in the Rayleigh quotient |
| Walk and conic bounds | 33 sharp walk certificates, 18 star reversals, 18 strict game gaps with matching Gram duals and 18 Hoffman equalities |
| Spectral geometry | 44 circulant determinant and singular-minimum tests, 80 strict Perron obstructions, 8 isospectral attachment pairs |
| Two metrics | 16 unequal-fiber determinants and changes of normality, 8 distinct left/right pairs and 8 sharp two-sided projections |

The singular-minimum check does not assume the monotonicity argument in Theorem 11. It isolates $2\cos(2\pi k/n)$ by the signed leading minors of the path pencil of order $n-1$. Its characteristic polynomials obey $p_0=1$, $p_1=t$, $p_j=t p_{j-1}-p_{j-2}$, hence $p_{n-1}(2\cos\theta)=\sin(n\theta)/\sin\theta$. The Sturm sign variations give the number of roots strictly above a dyadic test point, with zero entries skipped. The endpoint $-2$ is treated separately. For $t=2\cos\theta$ the verifier evaluates
$$
 1+q^2d+\sum_{j=1}^d\big(q+q^2(d-j)\big)\,2\cos(j\theta)
$$
as a polynomial in $t$. This is $|1+q\lambda|^2$ by expansion. Each cosine polynomial $2\cos(j\theta)$ has derivative in $t$ of magnitude at most $j^2$ by $|\sin(j\theta)|\le j|\sin\theta|$ and continuity. Rational enclosures separate the winning conjugate pair from every other mode in the tested cases.

The finite calculations check identities and certificates, including sharpness and counterexamples to stronger claims. The arguments for unbounded $q$, asymptotic statements and conic duality are the proofs in the text. No numerical SDP output or floating-point eigenvalue computation is used as evidence.
