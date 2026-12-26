# Directed score determinants, Ronkin slopes and the weighted girth game

**Pure DATG 81 · All integers $q\ge2$**

## Abstract

For the directed score determinant the first two missing cycle lengths already decide real stability. On a tight interval the common-variable zero-free half-angle is either zero or $\pi/n$, yet independent positive radii already give a zero as soon as the step bound is at least two. For every multiaffine polynomial we compute every amoeba chamber by a flipped polydisc test. Its spine needs only the nonzero coefficients. The Ronkin function inside the amoeba has a convergent constant-term formula with a certified tail. Two child polynomials suffice to compose the score calculation through singular substitutions.

Two sufficient conditions for the weighted girth bound use a binary quadratic pencil of outdegrees and a two-parameter Ronkin function of shortest returns. Each works at equality on strong prime graphs on which the other fails for every choice of its data. We specify which older tests fail alongside them and why some unrestricted comparisons are impossible. Finally a single edge reversal can preserve the labelled two-orientation determinant while changing the game value. We give a sharp rank, order and colour threshold for repairing this loss by real zero germs.

The unrestricted weighted and ordinary Caccetta–Häggkvist problems remain open here. New constructions are distinguished from the existing project tests below. No claim of bibliographic priority is intended.

| Part | Result |
|---|---|
| S | Stability, Rayleigh tests, symbols, cones and sharp angular transitions |
| A | Exact chambers, phase images, spines, Ronkin values and Mahler measures |
| O | Substitution with boundary data, including singular children |
| G | The game as cone avoidance, a positivity certificate and a signature test |
| C, F | Two restricted tests, rigidity and simultaneous prime separations |
| B | Blindness, probe complexity and arbitrarily large ambiguity |
| V | Verification record and scope |

## 1. Conventions

All graphs are finite, nonempty, simple and loopless. Put $A_{ij}=1$ for $i\to j$ and zero otherwise. Use $I(j),O(j)$ for predecessors and successors. Write $n=|V|$, $g_0=q+1$. The condition $\mathrm{QFree}(q)$ excludes directed simple cycles of length at most $q$, equivalently positive closed walks of those lengths, by cutting at repeats. In particular the graph is oriented. With $\mathbf1$ the ones vector, $J=\mathbf1\mathbf1^\top$, $M=I+qA$ and $\Delta$ the probability simplex, set
$$
 v=v_q(D)=\max_{w\in\Delta}\min_i(Mw)_i
         =\min_{p\in\Delta}\max_j(M^\top p)_j.                       \tag{1}
$$
Averaging gives the weak inequality. At any height above the maximum the compact column hull and the closed translated nonnegative orthant are disjoint. A nearest pair exists by bounding the orthant near the compact set. Differentiate squared distance on each segment into either set. The vector from the hull to the orthant strictly separates them and is nonnegative since the orthant is unbounded upwards. Divide by its positive coordinate sum, then take a convergent subsequence as the height decreases. This proves (1). The weighted assertion $v\le1$ says every nonnegative input has some score at most its total. Uniform input then gives $1+q\delta^+\le n$.

Every principal score matrix has determinant $1\bmod q$. The entries of its adjugate applied to ones are also $1\bmod q$, by reduction to the identity. Thus the corresponding inverse vector has no zero coordinate. These statements hold for the transpose too. If a feasible dual $p$ at height one and an input $Mw\ge\mathbf1$ coexist, every row used by $p$ and every column used by $w$ binds, by pairing. Strong means every vertex reaches every other. Members of a module have identical incoming and outgoing incidences with each outsider. Prime excludes proper modules of size at least two. Normality means $AA^\top=A^\top A$.

### Interfaces and provenance

The [Borcea–Brändén symbol calculus](https://arxiv.org/abs/0809.3087), [determinantal Rayleigh differences](https://arxiv.org/abs/2205.05267) and the [Passare–Rullgård spine](https://www.math.u-bordeaux.fr/~ayger/DEA2012/PaR.pdf) supply terminology and context. We prove the forms we use. Standard elementary algebra, linear algebra and integration are understood.

* [19](../astra_datg19_polyhedral_tropical_ehrhart_lorentzian_allq/report.md) uses mixed-volume support of outgoing stars. We test its rooted forest condition in F.
* [45](../astra_datg45_directed_statistical_mechanics_cluster_leeyang_lll_allq/report.md) uses the cycle conflict graph for convergence. We classify its independent cycle variables by two different zero tests.
* [51](../astra_datg51_directed_analytic_combinatorics_multivariate_gf_allq/report.md) studies marked walks and positive poles. We retain all phases, all complementary orders and singular child data. B.3 credits its two-circle antecedent.
* [61](../astra_datg61_directed_cluster_scattering_positive_geom_allq/report.md) keeps cluster and chamber data. Our walls are defined by complex zero sets and averaged logarithms of scalar polynomials.
* [65](../astra_datg65_directed_motivic_tropical_brill_noether_berkovich_allq/report.md) gives harmonic trees and divisor certificates. Its unrestricted parameters already represent every rational dual. F quantifies the resources at which the separation ends.

## S. Which directed polynomials retain stability?

### S.1. Conventions and elementary tests

Use $Z=\operatorname{diag}(z)$ and $z^U=\prod_{i\in U}z_i$. Stability means nonvanishing when every variable is in the open upper half-plane. A real polynomial is **same-phase stable** here if $p(su)$ has only real zeros for every $u>0$. This differs from the **coefficient** condition that all nonzero coefficients have the same phase. Write
$$
 \Delta_{ij}p=p_i p_j-p p_{ij},\qquad
 p^h(z,t)=t^d p(z/t),\qquad
 \Lambda_+(h,E)=\{X:\text{all roots of }h(X+sE)\text{ are }\le0\}.
 \tag{S1}
$$
Subscripts on polynomials denote partial derivatives, $d$ is total degree and $E=(e,0)$ with every $e_i>0$. We speak of this closed cone only if $h(E)>0$ and all line tests $h(X+sE)$ are real-rooted (hyperbolicity). For homogeneous polynomials already in the active variables, omit $t$. Rayleigh on the whole real space and Rayleigh just on the positive orthant mean $\Delta_{ij}\ge0$ there for all distinct $i,j$. We use these inequalities also for signed polynomials, without any implicit coefficient condition.

**Lemma S.1 (line tests).** For a real multiaffine polynomial $p$ with nonzero top part having nonnegative coefficients, the following are equivalent.

* Stability.
* Rayleigh on the whole real space.
* Hyperbolicity of $p^h$ in one, equivalently every, positive diagonal direction.

In the hyperbolic case the exact cone is given by
$$
 (D_E^j p^h)(X)\ge0\quad(0\le j<d).
 \tag{S2}
$$

**Proof.** Stability passes to limits of polynomials of bounded degree, allowing the identically zero polynomial. Indeed, a zero in the open domain of a nonzero limit can be cut by a complex line on which the limit is nonzero as a polynomial. Nearby polynomials must have a zero on that line nearby, by continuity of polynomial roots. For this last fact homogenize to a fixed degree, factor over $\mathbb C$ and normalize the linear factors to unit norm. Subsequences converge up to a scalar, with the product of limiting factors nonzero, so each limiting projective root is approached. This proves in particular the rule for real specializations. In two variables $a+bu+cv+duv$ with real coefficients, the imaginary part of the root $v=-(a+bu)/(c+du)$ is $-(bc-ad)\operatorname{Im}(u)/|c+du|^2$. Hence stability implies real Rayleigh, including the case $c=d=0$.

Conversely induct on the number of variables, starting with one. Write $p=f+z_n g$. Every $f+r g$ for $r\in\mathbb R$ is stable or zero by induction, as is $g$ by taking the leading quadratic coefficient in the inequalities for pairs outside $n$. This induction for Rayleigh implies stability uses no top-coefficient hypothesis. If $g=0$ or $f$ is a real multiple of $g$, the conclusion follows immediately. Otherwise $f/g$ never takes a real value in the product of upper half-planes, so its imaginary part has constant strict sign. At a real point with $g\ne0$ its partial derivatives are $\Delta_{in}p/g^2\ge0$, and some derivative is positive at some such point since the ratio is nonconstant. Moving slightly upwards in every variable fixes the sign as positive, excluding a zero.

Stability is exactly real-rootedness on all lines $x+s e$ with $e>0$, since a forbidden zero has that form for $s=\mathrm i$, and nonreal zeros pair by conjugation. Homogenizing permits both signs of $t$ by reversing the line, and $t=0$ by a limit. Conversely suppose the line tests hold in one direction $e$. For any $x$, write $a(s)=p(x+s e)$ and $b(s)=p_i(x+s e)$. Every $a+r b$ is real-rooted with the same positive leading coefficient as $a$. If $b\ne0$, then $b/a$ avoids the nonzero reals on the upper half-plane, and also zero, since a zero of $b$ there would be approached by zeros of $b+\epsilon a$ for small positive $\epsilon$ by the root continuity just proved. Thus its imaginary part has constant sign. At infinity its first term is $C/s^k$ for $k\ge1$, $C$ real nonzero. At arguments $\theta$ away from zeros of $\sin(k\theta)$ the leading imaginary sign for large modulus is that of $-C\sin(k\theta)$. A constant sign forces $k=1$, and then $C>0$ by the top-coefficient hypothesis. Hence $b/a$ has negative imaginary part. For $\lambda>0$, $a+\lambda s b$ has no upper zero since $-1/(\lambda s)$ has positive imaginary part. This also holds when $b=0$. Thus we can increase any one coordinate of $e$ and repeat. Positive rescaling then gives every direction. Finally a real-rooted polynomial with positive leading coefficient has all roots nonpositive exactly when all its coefficients are nonnegative, proving (S2). $\square$

### S.2. Score, signed cycles and the algebraic symbol

Put $F_c=\det(Z+cA)$ for real $c\ne0$. The score uses $c=q$, and $c=-1$ gives the signed pencil. This latter matrix is generally nonsymmetric. Write $R_c(x)=\det(I+c\operatorname{diag}(x)A)$ for the reciprocal cycle polynomial. Then
$$
 F_c=\sum_{U\subseteq V} c^{|U|}\det A[U]\ z^{V\setminus U},\qquad
 R_c=\sum_{U\subseteq V} c^{|U|}\det A[U]\ x^U .
 \tag{S3}
$$
Choose the off-diagonal part on $U$ in the determinant rows. Equivalently the coefficient is the signed sum of disjoint directed cycle covers of $U$, each cover of $k$ cycles contributing $(-1)^{|U|-k}c^{|U|}$. The two Newton polytopes are the convex hulls of the indicated exponents for $\det A[U]\ne0$, with empty determinant one. Every listed point is a vertex, as a binary vector is exposed in the cube by its own pattern of signs. This gives an exact finite description including cancellations. Coefficient phase is common precisely when all the listed scalars are positive. For $c<0$ this requires acyclicity by a shortest cycle. For $c>0$ the test is nonnegativity of all principal minors of $A$.

**Theorem S.2 (a gap of two suffices).** On the free class each of stability, real Rayleigh, and same-phase stability for either polynomial in (S3) holds exactly on acyclic graphs. The same classification holds for positive diagonal hyperbolicity of $F_c^h$ and $R_c^h$. In the acyclic case the cones are respectively $\{z\ge0\}\times\mathbb R$ and the whole space. The linear map on multiaffine polynomials
$$
 T_c(z^S)=\det(Z_S+cA[S]),\qquad
 T_c\Big(\prod_i(z_i+w_i)\Big)=\det(Z+\operatorname{diag}(w)+cA)
 \tag{S4}
$$
preserves stability exactly for these graphs, whether tested on real or complex stable inputs.

**Proof.** For a shortest cycle of length $h$, every chord would shorten it. The degree-$h$ part of $R_c$ is a nonempty sum with the same sign on all its terms. The degrees $1,2$ are absent by freeness. A polynomial with constant one and only real roots factors as $\prod(1+\lambda_j s)$ with real $\lambda_j$. Vanishing first and second coefficients force $\sum\lambda_j^2=0$, impossible for nonconstant $R_c(su)$ with $u>0$. Reciprocal substitution gives the same obstruction for $F_c(su)$. This excludes hyperbolicity even when the leading reciprocal degree might drop on a particular ray, since a hyperbolic direction requires a nonzero top evaluation. Stability implies the ray tests, and real Rayleigh implies stability by the induction in Lemma S.1. For a DAG the polynomials reduce to $z^V,1$. Expansion in the $w_i$ proves the symbol identity. The map is the identity on a DAG, and otherwise already fails on $z^V$. $\square$

For use with other maps, the Borcea–Brändén **algebraic symbol** in (S4) has a direct sufficiency proof. For any linear map $T$ a stable symbol $T(\prod(z_i+w_i))$ multiplied by a stable input $f(u)$ is stable. For each pair $w_i,u_i$ identify their variables, take one derivative in the common variable and put it equal to zero. This selects exactly the terms using one of the two variables, so the output is $T(f)$. The operations preserve stability up to zero. For the derivative, the top coefficient in the differentiated variable is stable by sending that variable to $\mathrm i\infty$ and dividing by its leading power. Thus the degree stays fixed for other arguments in the upper half-plane. The logarithmic derivative there is a sum of reciprocals of differences from roots, with strictly negative imaginary part in positive degree. This proves the assertion without requiring a classification of arbitrary low-rank maps. For maps with $T(z^V)$ of degree larger than the images of all proper monomials, complex stability preservation also forces symbol stability. Indeed freeze the $w_i$ in the upper half-plane and apply the map, with zero output excluded by the top degree.

**Proposition S.3 (the positive Rayleigh test).** The following is an exact positive-orthant Rayleigh test on any graph, including for both signs of $c$. For $B=Z+cA$ let $a,b$ be the opposite off-diagonal cofactors at $i,j$. A zero cofactor passes that pair. Otherwise divide both by their polynomial gcd. The pair passes exactly if the two remaining coefficient lists are weakly of one and the same sign. The same answers apply to $R_c$.

**Proof.** At an invertible matrix differentiation of the determinant and of $B^{-1}B=I$ gives $\Delta_{ij}F_c=\det(B)^2(B^{-1})_{ij}(B^{-1})_{ji}=ab$. This extends polynomially. Both cofactors are multiaffine. Removing a common square does not change a nonnegativity test on an open orthant by continuity. A multiaffine polynomial has constant weak sign there exactly when its coefficients do, since any term can dominate by sending its own variables to $L$ and all others to $1/L$ as $L\to\infty$. If a remaining factor $f$ changes sign, join oppositely signed points by successive coordinate changes, perturbing their endpoints to avoid zero at all corners (a nonzero polynomial has zero set of empty interior by induction in its variables). Some step crosses a simple positive root of $f=\alpha x+\beta$ with $\alpha\ne0$. Such crossings persist on an open set of the other variables. Nonnegativity of the product forces the other polynomial to vanish at $-\beta/\alpha$ throughout that set. Clearing the denominator gives an identity, forcing a common nonconstant factor. Explicitly, after dividing $\alpha,\beta$ by their gcd, the coprime linear form divides the other polynomial by comparing coefficients in $x$ and using coprimality. This contradicts the cancellation. Finally reversing each variable by $p\mapsto x^V p(1/x)$ gives the same Rayleigh products at reciprocals multiplied by $\prod_{k\ne i,j}x_k^2$, by direct differentiation. $\square$

For example $z^V-a$, $a>0$, on a single cycle passes positive Rayleigh since $\Delta_{ij}=a z^{V\setminus\{i,j\}}$, while $z^V+a$ fails. Neither passes the all-real test for cycle length at least three.

### S.3. Three ways of retaining positivity

**Hermitian pencils.** For $H=H^*$, $p=\det(Z+H)$ has real coefficients and is stable by taking the imaginary part of the quadratic form on a proposed kernel vector. This includes $H=\alpha(A+A^\top)+\mathrm i\beta(A-A^\top)$ for real $\alpha,\beta$ and the bipartite Hermitian dilation with off-diagonal blocks $A,A^\top$. Exactly
$$
 \Lambda_+(p^h,E)=\{(z,t): Z+tH\succeq0\},\qquad
 \operatorname{Newt}(p)=\operatorname{conv}\{\mathbf1_{V\setminus U}:\det H[U]\ne0\}.
 \tag{S5}
$$
Congruence by $\operatorname{diag}(e)^{-1/2}$ turns the line roots into negatives of eigenvalues. Here and below the Hermitian spectral rule follows by maximizing the real quadratic form on the unit sphere, obtaining an eigenvector by variation and recursing on its orthogonal complement. Expansion gives the support. Lemma S.1 supplies both Rayleigh tests and the ray property. Common coefficient phase means $H\succeq0$, since nonnegative principal minors give nonnegative coefficients of $\det(sI+H)$ and thus nonnegative eigenvalues, and the converse follows by restriction. With zero diagonal any nonzero edge precludes this condition. The principal-minor map as in (S4) with $H$ in place of $cA$ preserves stability by its symbol.

**Directed matching.** On separate tail and head copies insert edge $i_L j_R$ of weight $a_{ij}>0$ for each arc. On this bipartite graph $B$ use the polynomial
$$
 \mu_B(z,t)=\sum_{M\ \mathrm{matching}}(-t^2)^{|M|}
 \Big(\prod_{ij\in M}a_{ij}\Big) z^{V(B)\setminus V(M)} .
 \tag{S6}
$$
One can instead require no shared endpoint of either type by using the ordinary underlying graph, with the same proof. The Newton polytope is the hull of the displayed matching exponents, with $t$ omitted at $t=1$. Terms at an exponent have identical sign. For real $t$ this is stable in $z$. Indeed $\mu_B/\mu_{B-i}=z_i-\sum_{j\sim i}t^2 a_{ij}/(\mu_{B-i}/\mu_{B-i-j})$ by conditioning on $i$. The ratios have strictly positive imaginary part by induction. Thus all real Rayleigh and ray tests hold, and the exact cone is (S2) with the explicit polynomial (S6). The coefficient phases at $t=1$ agree only for the empty edge set. The operator $\prod_{ij}(1-a_{ij}\partial_i\partial_j)$ on multiaffine inputs has symbol $\mu_B(z+w,1)$ since repeated derivatives vanish. It preserves stability by the symbol argument. The common-variable monomer polynomial at $t=1$ has symmetric real roots by parity and has a nonzero root if there is an edge by its second coefficient.

**Directed trees and forests.** Give each arc a positive weight, with weighted matrix $W$ and $L=\operatorname{diag}(W\mathbf1)-W$. For the root variables,
$$
 \mathcal F(z)=\det(Z+L)
 =\sum_{F}\Big(\prod_{ij\in F}W_{ij}\Big) z^{\operatorname{roots}(F)} .
 \tag{S7}
$$
A forest chooses one outgoing edge at each nonroot and has no directed cycle. In the determinant choose rows $z_i e_i^\top$ or $W_{ij}(e_i-e_j)^\top$. A cycle makes the rows dependent by summation. Otherwise ordering toward roots gives a triangular determinant with unit diagonal after weights are removed. The Newton polytope is the hull of indicators of sets meeting each terminal strong component. Necessity follows by following edges there. Sufficiency follows by directing choices along decreasing distances to the proposed set. The one-root part is linear, stable if nonzero, and its cone is the corresponding nonnegative half-space.

The forest polynomial is always right-half-plane nonvanishing. A kernel vector at a coordinate of maximum modulus would require $|z_i+\sum_j W_{ij}|\le\sum_j W_{ij}$ there. For $z>0$ row scaling and a geometric series give $(Z+L)^{-1}\ge0$ entrywise, proving positive Rayleigh as in Proposition S.3. Stability, same-phase stability, all-real Rayleigh and hyperbolicity hold exactly for a DAG. Indeed, on any cyclic strong diagonal block choose $e_i=\sum_j W_{ij}>0$. Factoring those rows makes the line test at $s e$ a scalar times $\det((s+1)I-B)$ with $B$ the row-scaled internal arc matrix. The gap proof of Theorem S.2 works with positive edge weights and survives translation. The whole determinant contains this block factor by topologically ordering components. In the DAG case the cone is $z_i+t\sum_j W_{ij}\ge0$ for every $i$ by triangularity.

For a different marking fix a nonempty root set and enumerate forests with exactly those roots in independent **arc** variables, including fixed-root arborescences. Assume at least one forest exists. Delete all arcs appearing in no such forest. The polynomial is stable, positive Rayleigh, all-real Rayleigh or hyperbolic in a positive direction exactly when the remaining graph is acyclic. It is always same-phase stable by homogeneity. To prove necessity under even positive Rayleigh, group variables by tail. Each monomial uses one variable per nonroot group. For $i$ outside a group $J$, $\sum_{j\in J}x_j\Delta_{ij}=0$ by this degree rule. Hence every cross-group difference vanishes on the orthant. The mixed partials of the logarithm between different groups vanish, so integrating its gradient one group at a time from the all-ones point factors the polynomial into the product of its one-group specializations times a constant. Each retained choice appears with positive coefficient. A retained cycle could then be chosen simultaneously, impossible. Conversely if no cycle remains, all choices work and the polynomial is a product of the group sums, with cone given by nonnegative group sums. Lemma S.1 covers hyperbolicity. The Newton polytope in all cases is the hull of the feasible arc indicators, and in the product case is the product of the group simplices.

### S.4. Return cycles as independent objects

There is a second cycle marking which makes the distinction between ray and half-plane tests exact. Form the conflict graph $K$ of the simple directed cycles, with adjacency meaning a common vertex. Give each cycle its own variable and use the unsigned disjoint-return polynomial
$$
 B_K(y)=\sum_{J\text{ independent in }K} y^J .
 \tag{S8}
$$
Its Newton polytope is the hull of independent-set indicators, all vertices. Substitution $y_C=(-1)^{|C|-1}c^{|C|}x^{V(C)}$ recovers $R_c$, which can lose stability under the substitution.

**Theorem S.4.** Stability, positive Rayleigh, all-real Rayleigh and positive diagonal hyperbolicity for (S8) each hold exactly when the components of $K$ are cliques. Then the cone is given by $t+\sum_{C\in U}y_C\ge0$ for every component $U$. Same-phase stability holds exactly when $K$ has no induced claw, a star with three leaves.

**Proof.** Clique components give a product of affine linear sums. Otherwise a shortest path between nonadjacent vertices in a component gives an induced path on three vertices. Set all other variables to zero. The restricted polynomial is $(1+a)(1+c)+b$ and $\Delta_{ac}=-b$, excluding even positive Rayleigh by continuity. Apply Lemma S.1. On a claw the unit ray is $(1+s)^3+s$, whose derivative is everywhere positive on the real line, so there is a nonreal pair, persisting at small positive weights outside the claw.

Conversely let $P(s)=B_K(su)$, $u>0$, and $P_L$ denote the same expression restricted to an induced subgraph $L$. For claw-free $K$,
$$
 sP'(s)\overline{P(s)}-\bar s P(s)\overline{P'(s)}
 =(s-\bar s)\sum_H u^H |s|^{|H|-1}
   |P_{K-N[H]}(s)|^2 ,
 \tag{S9}
$$
where $H$ ranges over induced paths with odd vertex count, including singletons, and $N[H]$ is the closed neighborhood. Expand in ordered independent sets $I,J$ with multiplier $|I|-|J|$. Distribute the multiplier over the connected components of the symmetric difference. Each is bipartite of maximum degree two by claw exclusion. Cycles and even paths contribute zero. For a selected odd path the two colorings sum to the displayed factor since one class has one extra vertex. All remaining choices are independent pairs off the closed neighborhood, because common vertices cannot touch either class and any adjacent difference vertex would belong to this component. This proves (S9). At a nonreal zero the singleton summands are strictly positive by induction on the number of vertices starting from the empty graph, a contradiction. $\square$

### S.5. Exact transitions on intervals and towers

Write $I(n,d)$ for steps $1,\ldots,d$ modulo $n=qd+1$, $d\ge1$. Its girth is $q+1$ by the total step bound and steps $d,\ldots,d,1$. Put $D_m=C_g^{\circ m}$, $m\ge1$, $g\ge q+1$, with the loopless directed cycle and complete joins to the next block. Its girth is $g$ by induction, since a cycle leaving a block must move through all outer layers. Let $r_h=(g^h-1)/(g-1)$ and $\omega_k=\exp(2\pi\mathrm i/k)$. The entire lists of adjacency eigenvalues, with repetitions understood, are
$$
 \begin{array}{c|l}
 I(n,d) & d,\quad \lambda_k=\sum_{a=1}^d\omega_n^{ka}\quad (1\le k<n)\\
 D_m & r_m,\quad r_{h-1}+g^{h-1}\omega_g^k\quad
  (1\le h\le m,\ 1\le k<g),\quad\text{each indexed entry repeated }g^{m-h}.
 \end{array}
 \tag{S10}
$$
Indeed the Fourier vectors are orthogonal by geometric summation. On a tower use each internal zero-sum vector in a single block, on which all joining matrices vanish, and use the Fourier basis on block constants. This gives the recurrence for (S10), including the degree $r_m= r_{m-1}+g^{m-1}$. In particular both matrices are unitarily diagonalizable. Neither has a zero eigenvalue. For intervals use $\gcd(d,n)=1$, and for towers use $r_{h-1}<g^{h-1}$.

For real $b,c$ with $c\ne0$, the diagonal polynomial $\det((s+b)I+cA)$ is never real-rooted by Theorem S.2 and translation. Define $\arg$ with absolute value at most $\pi$. The **open** sector of half-angle $\theta$ about the positive real axis means $s\ne0$, $|\arg s|<\theta$. The largest zero-free half-angle is
$$
 \theta_{b,c}=\min_{\lambda:\ b+c\lambda\ne0}|\arg(-b-c\lambda)|,
 \qquad
 B_c=\max_\lambda(-c\operatorname{Re}\lambda).
 \tag{S11}
$$
These finite expressions use (S10). Strict Hurwitz stability (every root strictly left) holds exactly for $b>B_c$. Open right-half-plane nonvanishing holds for $b\ge B_c$ and fails below. The latter equivalence even holds for the **multivariate** polynomial $\det(Z+bI+cA)$. For sufficiency the Hermitian part of $bI+cA$ is positive semidefinite by the same orthonormal eigenbasis. Positive real diagonal parts make it positive definite. Necessity uses equal variables. In particular $B_{-1}$ is the outdegree by (S10) or a maximum-modulus row. At the score shift $b=1,c=q$, the nonprincipal eigenvalues have mean real part $-d/(n-1)=-1/q$ on intervals. All those real parts agree exactly for $q=2$. Indeed if constant the Hermitian part is scalar on the perpendicular to constants, hence has constant off-diagonal entries, forcing an underlying complete graph by connectivity. Conversely completeness gives $(A+A^\top)/2=(\mathbf1\mathbf1^\top-I)/2$. On towers the smallest real part on level $h$ is $r_{h-1}-g^{h-1}\kappa_g$, with $\kappa_g=1$ for even $g$ and $\cos(\pi/g)$ otherwise. It decreases weakly with $h$, since consecutive differences are $g^{h-1}(1-(g-1)\kappa_g)\le0$. Thus $B_q=q(g^{m-1}\kappa_g-r_{m-1})\ge q/2$ with equality only for $g=3$. The shift $1$ therefore never gives strict Hurwitz stability on these families. The right boundary is attained precisely for $q=2$ on intervals and $q=2,g=3$ on towers.

For the unshifted score the half-angles have especially simple answers. A multivariate sector requires **every** variable in the same open sector, with independent moduli and angles.

| Family | Equal variables | Multivariate |
|---|---:|---:|
| $I(qd+1,d)$ | $0$ if $\gcd(q-1,d+1)>1$, otherwise $\pi/n$ | $0$ if $d\ge2$, otherwise the cycle rule |
| $D_m$ | $0$ for even $g$, $\pi/g$ for odd $g$ | $0$ if $m\ge2$, otherwise the cycle rule |
| $C_g$ | $0$ for even $g$, $\pi/g$ for odd $g$ | $0$ for even $g$, $\pi/g$ for odd $g$ |

**Proof.** For an interval let $b_k$ be the residue of $kd$ in $1,\ldots,n-1$. The geometric sum gives
$$
 \lambda_k=\exp\!\left(\frac{\pi\mathrm i(k+b_k)}n\right)
       \frac{\sin(\pi b_k/n)}{\sin(\pi k/n)} .
 \tag{S12}
$$
Thus the distance in angle from the negative axis is $\pi|k+b_k-n|/n$. Zero occurs exactly for $\gcd(n,d+1)=\gcd(q-1,d+1)>1$. Otherwise take $(d+1)k\equiv1\pmod n$. Since $2\le k+b_k\le2n-2$, this gives $k+b_k=n+1$. For towers, shifting any nonreal point to the right increases its angular distance from the negative axis. Level one attains $\pi/g$ for odd $g$ and has a negative real point for even $g$. The multivariate cycle rule follows directly from $F_q=z^V+(-1)^{g-1}q^g$ and addition of arguments.

Any negative principal determinant gives a zero at strictly positive arguments of $F_q$. Send all variables off that principal set to $L$ and those inside to $1/L$. The negative term uniquely dominates, while all variables large give positive sign. Interpolate in the positive orthant. For $d\ge2$ take an even $h\in\{q+1,q+2\}$ and an $h$-cycle from the steps above, splitting a step $d$ into $1,d-1$ if necessary. There is no cover by two cycles since $h<2(q+1)$, so every cover has negative sign. In a tower with at least two levels, take outer representatives around the circle. For odd $g$ replace one by an internal arc to obtain an even cycle, again of length less than $2g$. These constructions prove the table. For $F_{-1}$ both half-angles are zero on both families by the positive degree eigenvalue. $\square$

For completeness, the unshifted score on both families passes positive Rayleigh only on single **even** cycles. In odd girth use an induced shortest cycle, whose Rayleigh difference is strictly negative, and send exterior variables to infinity, dividing by their product before taking the limit. For even girth $g_0$ and a graph beyond a single cycle, use the preceding construction with length $g_0+1$ instead, splitting the interval step or duplicating a tower representative. On this odd set $U$ the score polynomial has the form
$$
 z^U-q^{g_0}\sum_{v\in U} m_v z_v+q^{g_0+1}m,\qquad m>0 ,
 \tag{S13}
$$
where the $m_v$ count covers after deleting $v$. In the tower only the duplicated block can lose a vertex. In the interval every cycle on $g_0$ of these vertices winds once since $g_0d<2n$, so a deletion requires consecutive gaps summing to at most $d$. The total of $d$ minus each gap is $2d-1$, ruling out two disjoint such pairs. On a circle of length $g_0+1\ge5$ at most two pairs can meet pairwise. Thus in either case at least two indices $i,j$ have $m_i=m_j=0$. The Rayleigh difference for them is the negative of the last two terms of (S13) taken together, times $z^{U\setminus\{i,j\}}$. It is strictly negative for small positive variables, and this again persists on the full graph. The single-cycle tests were computed in Proposition S.3.

For these families (S3) gives the polytope without any spectral approximation. More explicitly, on intervals each minor uses the matrix $[1\le (j-i)\bmod n\le d]_{i,j\in U}$, and on towers the entry for different words is the indicator of a forward step modulo $g$ at their first differing digit. These signed minor tests characterize **every** vertex even when several covers interfere. Homogenization simply appends the missing degree. For any of the other models with polynomial data above, exact common-variable sector tests can also be made by forming the indicated polynomial at $z=s\mathbf1$ and taking the minimum absolute argument of its nonzero roots, with empty minimum $\pi$. In particular the root-forest specialization uses $(b,c)=(\deg^+,-1)$ on these regular unweighted inputs, so its zero at the origin precludes strict Hurwitz stability.

**Signed positive Rayleigh classification.** For $F_{-1}$ on these same families, positive Rayleigh holds precisely for single cycles of either parity. Here are witnesses for all other cases. As above, any strict failure on an induced subgraph persists by sending the other variables to infinity.

Every $I(qd+1,d)$ with $d\ge2$ contains an induced $I(2q+1,2)$. To choose its vertices give their consecutive positive gaps summing to $qd+1$. For $d=2a$ take one gap $1$ and $2q$ gaps $a$. For $d=2a+1$ take the word $a,a+1,a,a+1,\ldots,a,a+1,a$ with $q$ entries $a+1$ and lower its third entry to $1$. Its neighbors are both $a+1$ since $q\ge2$. In both constructions each adjacent pair sums to at most $d$ and each consecutive triple sums to more than $d$. For the odd construction any triple meeting the changed gap contains a large neighbor and a third gap at least $a$, while every unchanged triple contains a large gap as well. This proves the induced assertion.

On the smaller interval take two circularly nonconsecutive indices $i,j$ and set the remaining variables to zero. Deleting either or both of the indices leaves exactly one covering cycle, since the step sum is less than twice the circumference, and the increasing order around the circle works. On the full set the one-turn and two-turn cycles are the only covers. Indeed two disjoint cycles require at least $2(q+1)$ vertices, and for two turns every step must be two, giving a single cycle by odd order. Thus the specialized signed determinant is $-2-z_i-z_j-z_i z_j$, with $\Delta_{ij}=-1$. A slight positive perturbation suffices.

For a tower of depth at least two retain an internal $g$-cycle $C$ in one outer slot and one representative in each remaining slot, forming a set $U$ of size $g-1$. The resulting determinant has the form
$$
                  (z^C-1)z^U-R(z_C),\qquad R(z_C)>0\quad(z_C>0).
                  \tag{S14}
$$
Indeed every cycle using any representative uses them all and visits $C$, so cannot coexist with a disjoint cycle. These cycles contribute exactly $-R$ by (S3). At least one exists. For distinct $i,j\in U$ the Rayleigh difference is $(z^C-1)R(z_C)z^{U\setminus\{i,j\}}$, negative when $z^C<1$. This establishes the classification.

### S.6. The freeness threshold and the other markings on both families

The first nonconstant degree of $R_c$ is exactly the directed girth, with infinity for a DAG. This statement even allows digons. A cover contains a cycle, and at the first possible degree it consists of one cycle with common sign. Thus absence of degrees $1,\ldots,q$ is equivalent to freeness, and for every positive radial vector the same threshold survives specialization. Equivalently, the restriction of $T_c$ to all multiaffine inputs of degree at most $r$ is the identity up through $r<\operatorname{girth}$. At girth it already fails real stability preservation on the free class by the shortest-cycle monomial. This is an exact degree threshold for detecting failure with the operator. Differentiating the girth part of $R_c$ at ones also recovers the vertex counts in C.2, after removing the common factor $(-1)^{q}c^{q+1}$ when the girth is $q+1$.

Here are explicit specializations for the **independent** cycle variables of (S8). Let $\nu$ be the maximum number of vertex-disjoint cycles.
$$
 \begin{array}{c|c|c|c}
 D & \nu & \text{stable and positive Rayleigh} & \text{same-phase stable}\\ \hline
 I(qd+1,d) & \lfloor(qd+1)/(q+1)\rfloor & d\le2 & d\le3\\
 C_g^{\circ m} & g^{m-1} & m=1 & m=1
 \end{array}                                                        \tag{S15}
$$
**Proof.** Girth gives both upper bounds. For the interval set $r=\lfloor n/(q+1)\rfloor$ so $1\le r\le d$, with $r<d$ unless $d=1$. Place $q+1$ consecutive copies of the list $1,\ldots,r$ around the circle, inserting at most one blank after each list until all $n$ positions are filled. This is possible since the remainder is less than $q+1$. Each label traces a cycle with jumps of length $r$ or $r+1$, with no blanks if $d=1$. Bottom cycles attain the tower bound. Each graph has a Hamilton cycle. Use step one on an interval and concatenate Hamilton paths of the children in cyclic order on a tower, closing through the last join. Thus $K$ has a universal vertex. It is a clique exactly for $\nu=1$ and contains a claw exactly for $\nu\ge3$, since three disjoint cycles can be taken as the leaves at the universal vertex. Apply S.4 and simplify the floors. $\square$

For the fixed single-root **arc** marking in (S7) on the same families, stability and positive Rayleigh hold exactly on single cycles. A single cycle loses the root exit and leaves a directed path. In all other cases deletion of any vertex leaves a strong digraph. For an interval step two skips the deleted vertex. For a tower the outer blocks remain nonempty and the complete joins give paths, including a trip around for two vertices of the same block. Every edge $i\to j$ with $i$ different from the root therefore survives trimming. Take a simple path from $j$ to the root avoiding $i$, prepend the edge, then complete to a tree by decreasing distances to this path. After deleting the root, the remaining strong graph contains a cycle. The characterization in S.3 now applies.

For arbitrary shifts and for other polynomial markings one can also calculate the exact **multivariate** angular threshold by finite signs. For a proposed cosine $b\in[-1,1]$ ask for a zero with coordinates $r_j(u_j+\mathrm i v_j)$, $r_j>0$, $u_j^2+v_j^2=1$, $u_j>b$. The zero condition uses both real equations. The sign algorithm of G.3 leaves a Boolean combination of univariate signs in $b$. The largest zero-free half-angle is the arccosine of the supremum of the successful cosines (take $-1$ for the empty set). This follows directly from the strict angular inequalities and monotonicity. For real algebraic coefficients the endpoints are algebraic cosines, since signs change only at polynomial roots. Real roots can be ordered by bisection using the signed variation rule of G.3 on intervals instead of the full line, treating rational zeros separately and first bounding all roots by $1+\max_{i<m}|a_i/a_m|$ for $\sum_{i=0}^m a_i t^i$ by geometric summation. This procedure and the simpler ray formula (S11) distinguish a zero on a boundary from one in an open sector.

## A. Exact logarithmic and phase geometry

Let $f(z)=\sum_{\alpha\in E}a_\alpha z^\alpha\ne0$, $E\subseteq\{0,1\}^n$, with complex coefficients allowed. This covers (S3), the individual cycle marking (S8), the matching and forest polynomials with fixed auxiliary parameters, and all nonzero principal pencils above. The ambient torus excludes all coordinate hyperplanes. The amoeba consists of $\log |z|$ at zeros, the coamoeba of $z/|z|$ there, componentwise. We use the actual image for the coamoeba, specifying closure separately. At log radii $x$ the Ronkin function is the mean of $\log|f(e^{x+\mathrm i\theta})|$ with normalized independent circle measures. The logarithmic Mahler measure is $N_f(0)$ and the multiplicative one is $\exp N_f(0)$.

### A.1. Circle averages and effective evaluation

For complex $a,b$ the elementary mean is
$$
 \int\log|a+b e^{\mathrm i\theta}|\,d\mu(\theta)
                       =\log\max(|a|,|b|).                         \tag{A1}
$$
Here and below $\log0=-\infty$. Factor the larger term. For a strict ratio less than one, integrate the absolutely convergent series of $\log(1+z)$ and take real parts. At equality pass to the limit from below. After rotation, $|1-r e^{\mathrm i\theta}|\ge|\sin\theta|$ by minimizing over real $r$, and the logarithm of this lower bound is integrable by linear comparison at its zeros. This also proves, for $0<s<1$ and any nonzero chosen coefficient,
$$
 \int |f(e^{x+\mathrm i\theta})|^{-s}\,d\mu^n
 \ \le\ (1-s)^{-n}(|a_\alpha|e^{\alpha\cdot x})^{-s}.              \tag{A2}
$$
Indeed the one-circle bound is the negative power of the larger magnitude times the mean of $|\sin\theta|^{-s}$, at most $(1-s)^{-1}$ by the chord on $[0,\pi/2]$. Keep the coefficient of the desired bit and iterate, using the nonnegative integral even on exceptional slices. This proves absolute integrability of the logarithm, nullity of its singular set and legitimacy of the orders of integration used here.

Here is an explicit real-number calculation at **all** radii, even on the amoeba. Set $F(z)=f(e^x z)$, $F^*(z)=\sum\bar a_\alpha e^{\alpha\cdot x}z^{-\alpha}$, $C\ge\sum |a_\alpha| e^{\alpha\cdot x}$, $m=\max |a_\alpha| e^{\alpha\cdot x}$. With $\operatorname{CT}$ the Laurent constant term,
$$
 N_f(x)=\log C-\frac12\sum_{k=1}^\infty
       \frac{\operatorname{CT}(1-FF^*/C^2)^k}{k},\quad
 0\le N^{[K]}-N_f\le
       \frac{(1-s)^{-n}}s(C/m)^s K^{-s/2}.                         \tag{A3}
$$
The finite truncation ends at $K\ge1$. On the unit torus put $u=|F|^2/C^2\le1$. Expand $-\log u$ by monotone convergence and integrate characters. Since $(1-u)^k\le e^{-ku}\le(ku)^{-s/2}$, (A2) and comparison with the integral of $t^{-1-s/2}$ prove the tail. This is an exact convergent series, with rational constant terms at rational real data and rational $C$. It need not be an elementary closed form. For rational log approximations if desired, $\log C=2\sum_{j\ge0}r^{2j+1}/(2j+1)$ with $r=(C-1)/(C+1)$, by integrating the geometric series, with absolute tail after $j=J$ bounded by $2|r|^{2J+3}/((2J+3)(1-r^2))$.

### A.2. All orders, without a search for connected components

For a bit vector $\alpha$ form the flipped polynomial and signed log radii
$$
 f_\alpha(w)=\sum_{\beta\in E}a_\beta w^{\beta\mathbin{\mathrm{xor}}\alpha},
 \qquad y_i=(1-2\alpha_i)x_i .
                                                                        \tag{A4}
$$
The bits of xor are absolute differences. This is $f(z)/z^\alpha$ for $z_i=w_i^{1-2\alpha_i}$. Define $\Omega_\alpha$ by the following single test,
$$
 f_\alpha(w)\ne0\ \text{whenever }|w_i|\le e^{y_i}\ (1\le i\le n).
                                                                        \tag{A5}
$$

**Theorem A.1.** The complement components are exactly $\Omega_\alpha$ for $\alpha\in E$, each nonempty, open, convex and of order $\alpha$. The amoeba is the complement of their union. The affine value on each component and the spine (corner locus of the maximum of the affine continuations) are
$$
 N_f|_{\Omega_\alpha}=\log|a_\alpha|+\alpha\cdot x,\qquad
 \mathcal S_f=\{x:\max_{\beta\in E}(\log|a_\beta|+\beta\cdot x)
                        \text{ has at least two maximizers}\}.       \tag{A6}
$$
In particular $\mathcal S_f\subseteq\mathcal A(f)$, and the number of complement components equals the number of nonzero coefficients, even with cancellations before collecting like terms.

**Proof.** On a zero-free torus, traverse one coordinate circle with the others fixed. Its affine image misses zero and winds once if the moving term dominates, zero times if the constant dominates. These integers are constant in the other phases by connectedness, and locally constant in the radii by compactness. Use these bits as $\alpha$. After flipping all windings vanish. Fill one circle by its closed disc, keeping the others on their boundaries. The affine slice has no zero in this disc. As the filled coordinate moves, windings on each remaining circle stay zero because the product just obtained is zero-free and connected. Repeat. This proves (A5), including $a_\alpha\ne0$ by evaluating at zero. Conversely (A5) forces zero windings after flipping, hence the given order before flipping. Small enough flipped radii work for each nonzero constant. Compactness also proves openness.

For convexity take the formal reciprocal $\sum_{\nu\ge0}b_\nu w^\nu=1/f_\alpha$. At each successful polyradius it converges absolutely even at a slightly larger one. To see this, enlarge by compactness, extract the Taylor coefficients by the iterated circle integral on the enlarged boundary, and bound $|b_\nu|$ by the supremum of $|1/f_\alpha|$ there times the inverse radius monomial. The coefficient formula follows in one variable by factoring the denominator, expanding the factors outside the disc geometrically and integrating, then repeating in each coordinate (equivalently by successive Cauchy integrals). Conversely absolute convergence on the closed polydisc gives the reciprocal identity there by multiplying the series. Convergence at two radius vectors implies convergence at every coordinatewise geometric interpolation. Normalize the two nonnegative sequences $|b_\nu|r^\nu$ to total one and apply weighted arithmetic–geometric mean term by term. This proves convexity in the signed log radii and hence in $x$. The disjoint open sets just found are therefore the components.

Iterate (A1) in the zero-free polydisc to get (A6). At any radii (A1) also gives $N_f(x)\ge\log|a_\beta|+\beta\cdot x$ for every $\beta$, by retaining its bits successively. On the open component no distinct affine function with a different slope can touch the displayed one from below at an interior point. Thus there is no tie there. The corner formula follows since distinct active slopes make a directional derivative depend on the direction of approach. $\square$

A further useful exact form eliminates each closed-disc quantifier in turn. For $f_\alpha=A(w')+w_n B(w')$ one needs $|A|^2-e^{2y_n}|B|^2>0$ on the smaller polydisc. Retaining real and imaginary parts makes this a real polynomial sign test. Section G supplies an elimination algorithm even for boundary equality. The test is stronger than just picking the largest monomial.

### A.3. Coamoebas and the shell

For prescribed unit phases $\xi$, separate the last variable $f=A+z_n B$. Substitute $z'=r'\xi'$ in $A,B$. The **exact** coamoeba consists of phases for which some $r'>0$ satisfies
$$
 (A=B=0)\quad\text{or}\quad
 \big(\Im(A\overline{\xi_n B})=0\ \text{ and }\ \Re(A\overline{\xi_n B})<0\big).                            \tag{A7}
$$
Indeed in the second case the missing positive radius is $-\Re(A\overline{\xi_n B})/|B|^2$. This is a real sign calculation in one fewer radius with no limit or phase sampling. The procedure in G turns it into a finite Boolean combination of polynomial signs in the phase coordinates. Equivalently for amoeba membership substitute $z_i=e^{x_i}\xi_i$ for $i<n$ and ask if $|A|^2=e^{2x_n}|B|^2$ for some unit phases, including the simultaneous-zero case. The phase shell, defined as the union of coamoebas of edge truncations, is
$$
 \bigcup_{[\alpha,\beta]\text{ edge of }\operatorname{Newt}(f)}
 \{\theta:(\beta-\alpha)\cdot\theta
       \equiv \pi+\arg a_\alpha-\arg a_\beta\pmod{2\pi}\}.           \tag{A8}
$$
Every edge has just its two binary endpoints. Existence of a linear functional equal on them and strictly smaller on all other exponents is the finite edge test. Binomial cancellation fixes the displayed phase and allows one modulus to adjust.

More generally the closed coamoeba is the union of actual coamoebas of all face truncations, including the full face. To prove this, take a convergent sequence of phases at zeros and extract a subsequence on which each monomial magnitude divided by the maximum converges. Fix a surviving term $\alpha$. In the logarithms of the moduli the scalar products with all surviving differences $\beta-\alpha$ converge. The orthogonal projection onto their span therefore converges, by solving in a basis. The complementary component has scalar products tending to $-\infty$ on all discarded differences. One late such component exposes precisely the surviving face. Divide the zero identity by the fixed monomial, then pass to the limit, using the limiting projection for log radii. Conversely scale along an exposing vector and divide by the common leading factor. The resulting polynomials approach the face polynomial. At a torus zero cut by a complex line on which the limit is not identically zero. The polynomial-root continuity argument of S.1 gives nearby zeros, still in the torus. Undoing positive scaling keeps their phases. This proves the closure assertion without identifying a shell with the full image.

### A.4. Directed specializations

For every score polynomial use $a_{\mathbf1-\chi_U}=q^{|U|}\det A[U]$ in (A3)–(A8), dropping zeros. Thus the chamber count is $\sum_{U\subseteq V}[\det A[U]\ne0]$ and the spine weights are $|U|\log q+\log|\det A[U]|$. For the signed cycle determinant take $a_{\chi_U}=(-1)^{|U|}\det A[U]$. More generally
$$
 F_c(z)=z^V R_c(1/z),\qquad
 N_{F_c}(x)=\mathbf1^\top x+N_{R_c}(-x).
                                                                        \tag{A9}
$$
Both images reflect through zero, orders complement, and both Mahler measures agree for the same $c$. For the unsigned cycle gas (S8) every height is zero. Chambers are indexed by disjoint cycle collections, and the spine is exactly the tie set for maximum total log weight among these collections. For all three models a product on strong components adds Ronkin functions, takes Cartesian products of complement chambers and gives the union of lifted images for either kind of zero. This follows by triangularizing in component order or observing that a cycle lies in a single component, then taking logarithms of products.

For the principal chamber of $F_c$ (order $\mathbf1$) one has a particularly short test,
$$
 \rho(|c|\operatorname{diag}(e^{-x})A)<1.                             \tag{A10}
$$
Here is a proof that does not require irreducibility. Write $B=|c|\operatorname{diag}(e^{-x})A$. If $\rho(B)<1$ then $\sum B^k$ converges by triangularization (group products by their at most $n-1$ strict changes of index). A kernel vector for a forbidden point in the flipped polydisc would give $0\ne |u|\le B|u|$, impossible by iteration. If $\rho(B)\ge1$, take any complex eigenvalue $\lambda$ of maximal modulus. Set $w_i=-(|c|/c)e^{-x_i}/\lambda$ in $R_c$ to get a zero inside the discs. On the equal-radius line the wall is therefore $\log(|c|\rho(A))$ when the radius is positive. For the regular examples this is $\log(|c|d)$ or $\log(|c|r_m)$, by the ones vector and a maximum-coordinate bound. This one wall generally leaves other chambers undetermined. Formula (A5) finds all of them.

On a single cycle $C_h$ the score is $z^V-(-q)^h$. Its amoeba and spine are $\sum x_i=h\log q$, its coamoeba and shell are $\sum\theta_i\equiv h\pi\bmod 2\pi$, and $N=\max(\sum x_i,h\log q)$, so its multiplicative measure is $q^h$. For a DAG the score has no torus zeros, $N=\sum x_i$ and measure one. On a unit diagonal specialization of any regular family in (S10), the one-variable measure of $\det((s+b)I+cA)$ is $\prod_{\lambda}\max(1,|b+c\lambda|)$ by factoring and (A1). The independent-variable measure uses (A3) instead.

There is a second closed family of evaluations. Suppose the simple cycles are pairwise intersecting, and give them independent variables, so $B_K=1+\sum_{j=1}^k y_j$. With the constant term included as a segment of length one, amoeba membership means that twice the longest length is at most the sum of all lengths. The attainable lengths of a sum of segments range continuously from the excess of the longest over the others, truncated at zero, to their total. Indeed adding a segment of length $a$ to the interval $[l,u]$ changes the bounds to $\max(0,l-a,a-u)$ and $u+a$ by the triangle law and continuity. Rotate a closing polygon to fix the constant. For coamoeba membership the unit directions, including $1$, must admit a vanishing combination with **all** coefficients strictly positive, by normalizing the first coefficient to one. For a directed bouquet of cycles sharing just one vertex and otherwise disjoint, the same computations apply to $R_c$ with terms $(-1)^{h_j-1}c^{h_j}x^{C_j}$. Each cycle has a private coordinate, so its length and phase can be set independently when the corresponding coordinate type is free. At fixed radii the angles of all terms are independent uniform circles by conditioning on the shared phase. Thus the Ronkin value is that of this linear polynomial at the log term magnitudes, computable also from (A3) with $k$ variables.

### A.5. A matrix test for every chamber

For $f=\det(Z+B)$ and order $\chi_T$, put $U=V\setminus T$. If $B_{UU}$ is singular there is no such chamber. Otherwise order the coordinates $U,T$, put $K=B_{UU}^{-1}$ and form
$$
 P_U=
 \begin{pmatrix}
 K&-K B_{UT}\\
 B_{TU}K&B_{TT}-B_{TU}K B_{UT}
 \end{pmatrix},\qquad
 R=\operatorname{diag}(e^{x_U},e^{-x_T}).
                                                                        \tag{A11}
$$
Use the empty-block conventions when $U$ or $T$ is empty. In particular $P_\varnothing=B$. Then
$$
 x\in\Omega_{\chi_T}
 \quad\Longleftrightarrow\quad
 \max_{|\xi_j|=1}\rho(R\operatorname{diag}(\xi)P_U)<1.               \tag{A12}
$$
For Hermitian $B$ put $E=\operatorname{diag}(I_U,-I_T)$. The condition reduces to the two strict matrix inequalities
$$
                       -R^{-1}\prec E P_U\prec R^{-1}.               \tag{A13}
$$
The inequalities are affine in the reciprocal flipped radii. This gives the chamber shapes by definite pencils even for an indefinite Hermitian coupling.

**Proof.** Divide rows in $T$ by $z_j$ and flip those variables as in (A4). The resulting determinant is that of
$$
 \begin{pmatrix}B_{UU}&B_{UT}\\0&I_T\end{pmatrix}
   +\operatorname{diag}(w)\begin{pmatrix}I_U&0\\B_{TU}&B_{TT}\end{pmatrix}.
$$
Right multiplication by the inverse of the constant matrix gives $I+\operatorname{diag}(w)P_U$. A boundary phase matrix with eigenvalue $\lambda$ of modulus at least one gives a zero in the closed polydisc by taking $w=-R\xi/\lambda$. Conversely, if all phase spectra have radius below one, the whole family of tori with radii scaled by $s\in[0,1]$ is zero-free. Its windings are zero by continuity from the constant term. The filling argument in A.2 proves (A5). The maximum exists by root continuity and compactness. For Hermitian $B$, $EP_U$ is Hermitian. Conjugating the phase matrix by $R^{1/2}$ in the form $R^{-1/2}(\cdot)R^{1/2}$ gives a diagonal unitary times the Hermitian matrix $R^{1/2}EP_U R^{1/2}$. The operator norm of the latter bounds every eigenvalue modulus by applying the eigenvector equation, and choosing the diagonal phases of $E$ attains the norm by the spectral rule. Congruence gives (A13). $\square$

As a simple distinction from a sum-of-absolute-values test, for two disjoint directed $h$-cycles the signed cycle polynomial is $(1-x^{C_1})(1-x^{C_2})$. If both product radii are $2/3$, the constant order succeeds by factoring, with Ronkin value zero. The other term magnitudes total $2(2/3)+4/9=16/9>1$. Thus domination by the sum of all competitors is unnecessary.

### A.6. Equality in the affine lower bound

In fact the whole Ronkin function is convex and each affine lower bound has an exactly specified contact set,
$$
 \{x:N_f(x)=\log|a_\alpha|+\alpha\cdot x\}
                     =\overline{\Omega_\alpha}\quad(\alpha\in E).    \tag{A14}
$$

**Proof.** On compact log boxes (A3) converges uniformly with a fixed $C$ and a positive lower bound for $m$. This proves continuity. In an integer direction $v$, average additionally over the phase shift $\theta\mapsto\theta+v\phi$. This does not change the mean. For each fixed original phase the inner average along $x+t v$ is the circle mean at radius $e^t$ of a Laurent polynomial in one variable. Except on a null set this polynomial is nonzero, by (A2) at $t=0$. Factor it. Each nonzero root $\lambda$ contributes $\max(t,\log|\lambda|)$ by (A1), together with the affine contribution of the scalar and monomial factors. Averaging preserves convexity. Rescaling gives rational directions, then continuity gives all directions.

Flip $\alpha$ to the constant term and use the corresponding radii. If there is no zero in the **open** polydisc, shrinking all radii slightly proves membership in the closure in (A14). Conversely at a zero inside, find another interior zero having a nonzero first partial derivative, allowing the same point. Indeed expand about the given zero and choose a nonzero term of least degree. Vary just its variables except one by small nonzero increments. The polynomial stays zero because every surviving term would have smaller degree by multiaffinity. The partial in the remaining variable is exactly the coefficient times the product of those increments. Write the polynomial as $A+z_jB$ in that variable. At the other coordinates $|A|<r_j|B|$, where $r_j$ is the prescribed radius. This strict inequality persists after perturbing all other arguments to have nonzero coordinates. Take their moduli as smaller radii in the other variables. On a positive-measure set of phases there (A1) strictly improves on retaining $A$ alone, whose mean logarithm is finite and at least the constant lower bound. Enlarging the other radii cannot decrease the mean by (A1) applied one coordinate at a time. Thus the lower bound is strict at the original radii. Continuity and (A6) finish the proof. $\square$

## O. Heterogeneous substitution

In $G[H_1,\ldots,H_m]$ keep the nonempty children and insert all arcs from child $i$ to child $j$ on $i\to j$. This operation is associative since the first node separating two leaves decides their incidence. A cycle leaving a child projects after contracting consecutive runs to a positive closed walk. Every base cycle lifts on representatives, so freeness is equivalent to freeness of all constituents. Fixing input masses $u_i$ on the children makes each external score constant on each child, whence independently maximizing the internal minima gives
$$
 v_q(G[H_i])=\max_{u\in\Delta_m}\min_i
       \left(u_i v_q(H_i)+q\sum_{i\to j}u_j\right).                  \tag{O1}
$$
This includes zero masses. In particular both uniform laws give value one on $I(qd+1,d)$. The same holds for $C_{q+1}^{\circ m}$ by (S10).

### O.1. Two polynomials at a boundary

For a square child matrix $B_i=Z_i+C_i$ put
$$
 D_i=\det B_i,\qquad Q_i=[s]\det(B_i+s\mathbf1\mathbf1^\top)
      =\mathbf1^\top\operatorname{adj}(B_i)\mathbf1 .
$$
The perturbation is affine because two perturbed columns are proportional. Write $C$ for the base coupling with zero diagonal. For the score or signed matrix use $C=cA_G$, $C_i=cA_{H_i}$. For Hermitian couplings use the same linear combination of $A,A^\top$ at all levels. A forest pencil also works, adding the total external outgoing weight to every affected child diagonal and using negative joins. The parent matrix has diagonal blocks $B_i$ and off-diagonal blocks $C_{ij}\mathbf1\mathbf1^\top$. Its pair is
$$
 \begin{split}
 \mathcal D_C(D,Q)&=\det(\operatorname{diag}D+\operatorname{diag}Q\,C)
   =\sum_{T\subseteq[m]}\det C[T]\prod_{i\in T}Q_i\prod_{i\notin T}D_i,\\
 D_{\rm par}&=\mathcal D_C(D,Q),\qquad
 Q_{\rm par}=[s]\mathcal D_{C+sJ}(D,Q).                              \tag{O2}
 \end{split}
$$
Indeed for invertible children factor out their determinants. With $U$ the matrix of child indicators use $\det(I+UV)=\det(I+VU)$, obtained by eliminating opposite blocks of $\left(\begin{smallmatrix}I&U\\-V&I\end{smallmatrix}\right)$. Here $U^\top\operatorname{diag}(B_i^{-1})U$ has entries $Q_i/D_i$ on the diagonal and zero elsewhere. Clear denominators and extend polynomially since arbitrary diagonals give a dense invertible set. Adding $sJ$ on the base adds $sJ$ globally, giving the second identity. The pair rule is associative by the matrix interpretation, including simultaneous vanishing of child polynomials. No quotient is needed. Retaining just $D_i$ can lose information already on two vertices. The empty child and one with a single arc have $D_i=z_1 z_2$ and respectively $Q_i=z_1+z_2$ and $z_1+z_2-c$. Inserting either into a directed cycle with other slots singletons distinguishes them by (O2).

For an outer $g$-cycle the first rule is $\prod_iD_i-(-c)^g\prod_i Q_i$. Starting at leaves $(z,1)$ gives an explicit tower recursion. For an interval each coefficient in (O2) is $c^{|T|}$ times the signed number of permutations of $T$ whose displacements all lie in $[1,d]$ modulo $qd+1$, by expansion. For example a single cycle child has $D=z^V-(-c)^g$ and
$$
 Q=\sum_{i=0}^{g-1}\sum_{j=0}^{g-1}
         (-c)^j\!\!\!\prod_{k\notin\{i,i+1,\ldots,i+j\}} z_k          \tag{O3}
$$
with cyclic indices. Mark the one row using the $sJ$ entry. The cycle of its permutation containing this entry closes a directed interval path with $j$ ordinary arcs. No other nontrivial cycle fits. The sign of this cycle is $(-1)^j$, proving (O3).

### O.2. Stability operators and cones

Define the multiaffine substitution operator $\mathcal L$ by replacing a base monomial $\prod_{i\in U} z_i$ with $\prod_{i\in U}D_i\prod_{i\notin U}Q_i$. Its algebraic symbol is
$$
 \prod_i(D_i+w_i Q_i)=\prod_i\det(B_i+w_i J_i).                      \tag{O4}
$$
It sends the base determinant to the parent determinant and the base rank-one coefficient to its parent counterpart by (O2). Top monomial degree is $\sum |H_i|$ and all proper images have lower degree. By the contraction proof of S.2, complex stability preservation is equivalent to stability of every factor in (O4). In the Hermitian case this follows from positive imaginary part on every vector. For free score or signed children the exact condition is that **every child be edgeless**. A cyclic child fails on its $D_i$ by real specialization. In a DAG having an arc $a\to b$, send all other diagonal variables to infinity and divide by their product. The factor limits to $z_a z_b+w_i(z_a+z_b-c)$, whose Rayleigh difference in $a,b$ is $w_i(w_i+c)$, negative at $w_i=-c/2$. This excludes stability. Conversely an edgeless child's matrix is Hermitian before the variable updates. These failures also exclude real-input preservation. For a cyclic child use the top monomial, and in the two-vertex argument apply $\mathcal L$ to $(z_i-c/2)\prod_{j\ne i}z_j$. The unrelated child factors are nonzero polynomials, and a product in disjoint variables cannot repair an upper-half-plane zero.

This operator differs from the principal-minor operator $T$ of (S4). For $T$ on a substitution, use (O2) at child diagonals $z+w$ to get its exact symbol. The free-class answer for $T$ is acyclicity of base and children. The score cone exists in that case and is just the intersection of all leaf half-spaces. In particular a substitution may give a stable individual determinant even when its $\mathcal L$ fails to preserve the whole stable class.

Here is the complete Hermitian cone rule including the boundary. Homogenize all constant matrix entries by the **same** real $t$, so the base coupling is $tC$. In each child use an orthonormal basis of $\mathbf1^\perp$ and a last vector $\mathbf1/|H_i|$, with block form by congruence
$$
 B_i\longmapsto
 \begin{pmatrix}E_i&b_i\\ b_i^*&a_i\end{pmatrix}.
$$
In the last coordinate a vector's coordinate sum is precisely that coordinate. Membership in the parent cone is equivalent to
$$
 E_i\succeq0,\quad b_i\in\operatorname{range} E_i\quad(\forall i),
 \qquad
 \operatorname{diag}(a_i-b_i^* E_i^\dagger b_i)+tC\succeq0.          \tag{O5}
$$
The dagger inverts on the positive eigenspaces and vanishes on the kernel. Restricting to the first coordinates proves the first condition. If a kernel vector pairs nontrivially with $b_i$, its arbitrary complex multiple makes the form negative with last coordinate fixed. Otherwise completing the square with $E_i^\dagger b_i$ gives precisely (O5), in both directions. Empty first spaces are allowed. For $E_i>0$ the scalar on the diagonal equals $D_i/Q_i$ by taking the determinant ratio with the rank-one coefficient in the same congruence. This proves associativity of the cone calculation by elimination, with (O5) still valid when either scalar polynomial vanishes.

### O.3. Phase, order and average rules

For each child and given log radii retain the **joint** image of $(D_i,Q_i)$ on the product of circles, and its distribution $\mu_{i,x_i}$ under independent uniform angles. For prescribed phases instead retain its joint image on the open positive radial orthant with those phases. Then the exact composition laws are as follows.

1. A point belongs to the amoeba, respectively coamoeba, precisely if the product of the corresponding images meets $\mathcal D_C=0$. For the logarithmic test the images are compact, while the radial images must use strictly positive radii.
2. The parent law is the pushforward of the product of child laws by the pair map (O2). In particular
$$
 N_{\rm par}(x)=\int\log|\mathcal D_C(D,Q)|
                            \prod_i d\mu_{i,x_i}(D_i,Q_i).           \tag{O6}
$$
3. Off the parent amoeba choose arbitrary fixed points in all images other than $i$. Write $\mathcal D_C=a_i D_i+b_i Q_i$ by (O2), with those points frozen. The restriction of the parent order to $H_i$ is the order of this **child pencil** at $x_i$, computable by (A5). For a single leaf its bit is one exactly when the modulus of its linear term on its circle strictly exceeds that of its constant term.
4. To compose the phase shell, for every child exponent $\nu_i$ take the coefficient pair $(d_{i,\nu_i},u_{i,\nu_i})=([z^{\nu_i}]D_i,[z^{\nu_i}]Q_i)$. The coefficient pair at $\nu=(\nu_i)_i$ is obtained by (O2) on these numerical pairs. Discard first-coordinate zeros before testing exposed edges and applying (A8). This also gives the full spine by (A6), with exact handling of ties and cancellation.

**Proof.** The first two statements follow by independent selection of child variables and (O2), with integrability supplied by (A2). For the third the specialized pencil cannot vanish anywhere on its torus, as every phase combination is a parent evaluation. Winding is exactly the parent winding on that coordinate circle and is constant in all the remaining phases. The last rule follows because each summand in (O2) takes exactly one factor from each disjoint set of variables. All four rules compose by associativity of the pair law. They make no assumption that two scalar means or two unpaired images determine a joint law. $\square$

For the individual marking in (S8) one may use the following different finite substitution. Keep the internal simple cycles. Enumerate positive cyclic words in the base following edges, with repeats allowed, length at most the total number of leaves. At each occurrence choose a nonempty directed simple path in that child, including the one-vertex path, with all choices in the same child vertex-disjoint. Identify tuples under cyclic rotation, keeping the paths attached. These are precisely the crossing simple cycles. Indeed cutting a cycle at every crossing recovers its maximal runs, and the complete joins reconnect every such choice. Form the intersection graph of the resulting vertex sets, retaining distinct cycles as distinct labels. Compute (S8) by the recursion $B_K=B_{K-v}+y_v B_{K-N[v]}$ from the empty graph's value one, splitting on use of $v$. Now (A3)–(A8) apply verbatim. This gluing is independent of bracketing since the cuts at any prescribed level are recovered from the final cycles.

## G. Real algebraic alternatives for the score game

Throughout this part marks on rows and columns are retained. Part B explains why dropping them from a determinant can destroy the value. Write $B=M-J$. A strict violation of the bound is equivalent to $Bw>0$ for a nonnegative vector. One can require $w>0$ by a small perturbation and can then normalize its sum. All inequalities between vectors are coordinatewise.

### G.1. Cones, convex chambers and avoidance of phases

**Theorem G.1.** The following statements are equivalent to $v\le1$.

1. The cone $B\mathbb R_+^n$ misses the interior of $\Lambda_+(\prod_i z_i,\mathbf1)$. Equivalently there is $p\in\Delta$ such that the entire cone lies in $\{z:p^\top z\le0\}$. In diagonal matrix language the positive orthant is the spectrahedron $\operatorname{diag}z\succeq0$. Another containment using the dual feasible slice is
$$
 \exists p\in\Delta\quad
 \operatorname{diag}(M^\top p)\preceq I,\qquad
 \{x\ge0:\mathbf1^\top x\le1\}\subseteq\{x:p^\top Mx\le1\}.           \tag{G1}
$$
Here either condition on $p$ implies the other.
2. Form the polynomial $P(z)=\prod_j(1+\sum_i M_{ij}z_i)$, with repeated use of the **same** $z_i$. Its order-zero chamber $\mathcal C$ has
$$
 \sup_{x\in\mathcal C}\sum_i e^{x_i}\ \ge1,\qquad
 \mathcal C=\bigcap_j\left\{x:\sum_i M_{ij} e^{x_i}<1\right\}.
                                                                        \tag{G2}
$$
In fact the supremum equals $1/v$. Also $v\le1$ is equivalent to this covering assertion. Every $x$ with $\sum_i e^{x_i}=1$ belongs to the closure of the order-zero chamber of at least one $1+\sum_j M_{ij} z_j$ with row $i$.
3. The coamoeba of the linear graph $y=Bz$ in $(\mathbb C^*)^{2n}$ avoids the box $|\arg z_i|,|\arg y_i|<\pi/2$. Equivalently it avoids the single all-positive phase. In one polynomial on a real slice, the zero set of $\sum_i(y_i-(Bz)_i)^2$ misses the open positive orthant.

**Proof.** The orthant cone follows by listing roots, and separation and (G1) are (1), or evaluation on the vertices of the input simplex with zero adjoined. For (G2) each linear factor has order zero precisely when its constant exceeds the sum of the other magnitudes by (A5), since all phases and smaller radii are allowed in a polydisc. Orders of products add by adding changes of argument, and every order here has nonnegative coordinates. This gives the indicated intersection, convex by convexity of the exponential. For a positive vector $u=e^x$ of total $s$, membership requires $s\max_j(M^\top(u/s))_j<1$. Minimize over probabilities, approximating boundary ones by positive laws. This proves the supremum formula, with $v>0$ by uniform input. The individual closures replace $<$ by $\le$ by shrinking all radii. Their covering assertion is exactly the exclusion of positive strict violations. Finally a point of the phase box gives positive real parts satisfying the same real linear relation. Conversely a positive violation gives a point with all angles zero. On the real slice a sum of squares is zero only when every residual vanishes. $\square$

### G.2. Sharp sizes of three different certificates

Rescale a putative strict violation to $x\ge0,\ Bx\ge\mathbf1$. The exact degree-one Positivstellensatz in these generators is
$$
 -1=\sum_i p_i((Bx)_i-1)+\sum_j s_j x_j,\qquad
 p\ge0,\quad s\ge0.                                                  \tag{G3}
$$
Comparing constants and linear terms gives precisely $\mathbf1^\top p=1$, $s=-B^\top p\ge0$. Thus (1) proves completeness, with nonnegative constants themselves squares. The identity contradicts feasibility term by term. Degree means maximum degree of the summands before collection. Degree zero cannot use nonconstant generators and a sum of nonnegative constants cannot give $-1$. In this affine generator model, if a row of $B$ vanishes, one generator is already $-1$ and degree zero suffices. For these digraphs $B_{ij}$ off the diagonal is $-1$ or $q-1$, so this exception occurs precisely at $n=1$.

For the equality-only lift $(Bx)_i-1-y_i^2=0,\ x_j-z_j^2=0$, subtract the squares in (G3) inside the generators and add back $\sum p_i y_i^2+\sum s_j z_j^2$ as a sum of squares. This gives degree two. No degree-one proof with these generators exists since each has degree two. At degree two the multipliers of these equations are constants. In a general such proof write them as $p_i,s_j$. The remaining polynomial that must be a sum of squares is
$$
 (\mathbf1^\top p-1)-(B^\top p+s)^\top x+\sum_i p_i y_i^2+\sum_j s_j z_j^2 .
                                                                        \tag{G4}
$$
Nonnegativity on all real variables forces $B^\top p+s=0$, $p,s\ge0$ and total $p$ at least one. Normalize to total one. Consequently the minimum number of squares equals the minimum of $|\operatorname{supp}p|+|\operatorname{supp}(-B^\top p)|$ over feasible dual probabilities. Indeed the quadratic part has that rank and a sum of $r$ affine squares has quadratic rank at most $r$, while the normalized diagonal form attains it. Squares of higher degrees cannot cancel their own highest homogeneous squares. On a tight interval the positive uniform input forces all dual constraints to bind, and invertibility gives the uniform law alone. The minimum number of affine squares is $n$. On (F1)–(F2) the unique law has positive slack exactly off the core, again giving $n$.

The full orthant in **unlifted** residual coordinates needs degree at least $n$ as a hyperbolicity cone of one polynomial. At a boundary point some line root must be zero, since strictly negative roots persist by continuity. Thus the polynomial vanishes on a relatively open portion of each coordinate hyperplane. Restriction to that hyperplane gives a polynomial identically zero, so every coordinate divides it. The product attains the bound. Likewise a definite symmetric affine pencil representing the orthant must have size at least $n$ by applying the same boundary argument to its determinant. A positive semidefinite pencil with an interior kernel reduces to this case. At an interior point, compression to a kernel vector has an affine minimum zero and hence vanishes identically. On a neighborhood positivity then puts this vector in every kernel by diagonalization, and linearity extends the kernel identity everywhere. Remove this common kernel. These bounds concern representing the full cone. They impose no such lower bound on a test restricted to a particular score image.

### G.3. Real zeros and exact signed remainders

For $w\in\Delta$ put $l_i=(Mw)_i$ and
$$
 f_w(t)=\prod_i(t-l_i),\qquad
 H_g(f)_{ab}=\operatorname{Tr}_{\mathbb R[t]/(f)}
                      (t^{a+b}g(t)),\quad 0\le a,b<\deg f .          \tag{G5}
$$
The trace is of multiplication. The homogeneous pencil $\prod_i(t-(Mw)_i)$ is hyperbolic in the $t$-direction with closed cone $t\ge\max_i(Mw)_i$ by its factors. Its opposite cone has $t\le\min_i(Mw)_i$. On translating the base point to $(1,0)$ the polynomial is real-zero, meaning every line through that point has only real finite zeros, again by the factors. Thus $v$ is the highest level in the opposite cone above the simplex. At any level $h$ the following is an exact decision formula,
$$
 v\le h\quad\Longleftrightarrow\quad
 \operatorname{sig}H_{t-h}(f_w)<\operatorname{rank} H_1(f_w)
                     \quad\text{for every }w\in\Delta.              \tag{G6}
$$
Here signature means number of positive eigenvalues minus number of negative ones. Repeated roots and zeros at the threshold require no generic perturbation.

**Proof and elimination procedure.** For a monic real polynomial $f$ the quadratic form on a residue $p$ is $\sum_{\zeta}m_\zeta g(\zeta)p(\zeta)^2$ over distinct complex roots with multiplicities. Indeed multiplication by $t$ in the monomial basis has characteristic polynomial $f$ by expansion of its companion determinant, and triangularizing over $\mathbb C$ gives the trace. Arbitrary values at distinct roots respecting conjugacy can be interpolated by the products $\prod_{\eta\ne\zeta}(t-\eta)/(\zeta-\eta)$, giving a real polynomial. Every conjugate pair with nonzero weight contributes one sign of each kind since the real part of a nonzero complex multiple of $(a+\mathrm ib)^2$ is an indefinite binary quadratic. Zero weights contribute nothing. Thus
$$
 \operatorname{sig}H_g(f)=\sum_{\substack{f(r)=0\\r\ \mathrm{real,\ distinct}}}
                 \operatorname{sign}g(r),\qquad
 \operatorname{rank}H_1(f)=\#\{\text{distinct complex roots}\}.       \tag{G7}
$$
This proves (G6) since the roots there are all real. Matrix signs are exact by completing squares on a nonzero diagonal pivot. If only an off-diagonal entry is nonzero, using the sum of its basis vectors gives a diagonal pivot. The sign counts are invariant under invertible changes since the largest dimension of a positive subspace of a diagonal form equals its positive count, by intersection with the complementary nonpositive coordinates. The same holds for negative subspaces.

Here are explicit Sturm–Habicht data and a way to evaluate the query even when principal minors vanish. Write $P=f/\gcd(f,f')$ monic, $m=\deg P>0$ and $Q=P'g\bmod P$. For $1\le k\le m$ form the coefficient array in $\mathbb R[t]_{<m+k-1}$ with the following columns in ascending monomial coordinates,
$$
 Q,tQ,\ldots,t^{k-1}Q,\quad P,tP,\ldots,t^{k-2}P .                   \tag{G8}
$$
The second list is empty for $k=1$. Retain degrees $m-k,\ldots,m+k-2$ in increasing order, giving a square matrix. Its determinant times $(-1)^{k(k-1)/2}$ is the leading $k$-row principal minor of $H_g(P)$. These are signed principal subresultants with the second polynomial padded to degree $m-1$, fixing the sign convention directly. To verify this, reduce the first $k$ columns modulo $P$ using the last $k-1$. The high triangular block has diagonal one. The remaining $k$ rows are the top $k$ coefficients of the remainders. Reverse their order. The functional taking the coefficient of $t^{m-1}$ of $t^a R\bmod P$ for $0\le a<k$ is unit lower triangular on these descending coefficients, by monicity and the shift. Applied to $R=t^b Q\bmod P$ it gives $\sum_{P(r)=0}r^{a+b}g(r)$ by the leading coefficient of the Lagrange interpolation formula. This is the required matrix.

Alternatively, if $Q=0$ the query is zero. Otherwise divide both $P,Q$ by their common gcd and start a list with the resulting pair. Append negatives of successive Euclidean remainders, stopping before zero. The number of sign variations at $-\infty$ minus that at $+\infty$ equals (G7). At an interior member's zero its neighbors are nonzero and opposite by the recurrence and coprimality, so the variation is unchanged. Simultaneous nonadjacent zeros have disjoint incident pairs of comparisons. The last member is constant. At a surviving real zero $r$ of the first member the rational function second over first has principal part $g(r)/(t-r)$, so the first pair loses one variation for positive weight and gains one for negative weight. Canceled real roots have weight zero. These arguments prove the signed-remainder rule including degree drops.

For completeness all quantifiers used in (A5), (A7), (G6) and (C1) can be removed by a finite sign algorithm. Eliminate one real coordinate at a time from a Boolean combination of signs of polynomials $p_i$. Branch on zero coefficients and leading signs, handling identically zero polynomials and constants separately. Let $P$ now be the product of the nonconstant polynomials in this coordinate. Test the signs at both infinities and at all distinct real roots of $P$ and of $P'$ when nonconstant. This covers each sign pattern since between consecutive distinct real roots of $P$ there is a root of $P'$ by the elementary extremum principle. If there are no nonconstant polynomials the signs are already fixed. At the roots of a test polynomial use (G7) for $g=\prod_i p_i^{e_i}$ with $e_i=0,1,2$. The counts for signs $-1,0,1$ are recovered by linearity from the indicator polynomials $(s^2-s)/2,1-s^2,(s^2+s)/2$ in each sign $s$, multiplying across indices. Retain positive counts satisfying the Boolean expression. Polynomial division, traces and pivots require only arithmetic and sign branches in the remaining coefficients, and nonzero denominators are cleared using their signs. Degrees strictly decrease in each division. This gives a finite Boolean sign test in the remaining variables. Negation handles universal quantifiers. For log coordinates the algebraic inputs are the positive radii, and for angles the unit real and imaginary coordinates. No decidability assumption about comparison of arbitrary transcendental constants is implicit.

## C. Two restricted certificates

In both tests choose a nonempty induced set $S$ of rows, and test **every** original column, including those outside $S$. No arbitrary row weights occur in either hypothesis. Put $b_{ij}=M_{ij}-1$. Structural marks are computed inside $D[S]$.

### Theorem C.1. A binary determinant cone on outdegrees (H)

Let $d_i=|O(i)\cap S|$, $u_i=(1,d_i)^\top$, $U=\operatorname{span}\{u_i:i\in S\}$. Work on $U$, so in the constant-degree case the determinant below is one-dimensional. Choose a positive definite real symmetric form $Y$. Put
$$
 B_j=\sum_{i\in S} b_{ij}\frac{u_i u_i^\top}{u_i^\top Y u_i}.
 \qquad
 \operatorname{conv}\{B_j:j\in V\}\cap \operatorname{int}\Lambda_+(\det,I_U)=\varnothing .                 \tag{C1}
$$
The disjointness in (C1) suffices for $v\le1$. One can test it solely on convex combinations of at most **three** columns. Equivalently there exists a nonzero positive semidefinite $X$ on $U$ with $\operatorname{tr}(XB_j)\le0$ for all $j$.

**Proof.** The cone is the positive semidefinite cone by the spectral rule. If $Mw>\mathbf1$, the matrix $\sum_jw_j B_j$ is positive definite since each frame coefficient is positive and the frame spans. Conversely if the hull misses that open cone, separate the hull from the closed translates $\epsilon I+\{T\succeq0\}$ by the closest-pair argument of (1), normalizing the separating matrices to unit Euclidean norm. Testing unbounded rays $vv^\top$ forces them to be positive semidefinite. Take a convergent subsequence at $\epsilon\downarrow0$. The limit $X$ has positive total frame evaluation since the vectors span $U$. Its trace inequalities and the converse by pairing prove the equivalence. Thus there is a feasible law supported in $S$ with masses proportional to
$$
 h_i=\frac{u_i^\top X u_i}{u_i^\top Y u_i}.                            \tag{C2}
$$
In dimension one extend the forms to the original plane by zero for $X$ and by a positive form on the perpendicular for $Y$.

If the hull has affine dimension at most two, any combination reduces to at most three terms. Indeed a nonzero affine dependence permits shifting coefficients until one vanishes, preserving nonnegativity and the point. In full dimension three move a positive definite point of the compact hull in direction $I$ until the last point still in the hull. It remains positive definite and is on the boundary. Reduce to an affinely independent representation by the same dependence argument. A representation of this kind with four positive coefficients would give an interior point of a tetrahedron, impossible. This proves the assertion. In dimension two each triangle test asks whether trace and determinant can be simultaneously positive with nonnegative barycentric coordinates. The determinant is quadratic. Pairs do not suffice for arbitrary binary forms. For example the trace-two matrices $I+\left(\begin{smallmatrix}a&b\\b&-a\end{smallmatrix}\right)$ with $(a,b)=(4,0),(-4,4),(-4,-4)$ enclose the origin in parameter space with barycentric weights $(1/2,1/4,1/4)$. The three supporting lines are $a=-4$ and $a\pm 2b=4$, so every edge has distance at least $4/\sqrt5>1$ from it. This sharpness concerns the ambient cone test. $\square$

The determinant of $\sum_i z_i u_i u_i^\top/(u_i^\top Yu_i)$ on $U$ is stable by the strictly positive imaginary part on nonzero vectors. Equation (C1) tests its positive definite region on $(\sum_j b_{ij} w_j)_i$. The metric is shared by all rows. An arbitrary diagonal scaling would remove this restriction.

### Theorem C.2. Two radii on a marked shortest-return polynomial (R)

Put $c_i=(A[S]^{g_0})_{ii}$. By freeness these count simple directed $g_0$-cycles through $i$ once each, since a repeated vertex cuts off a shorter closed walk. In independent variables $y_i,z_i$ and real log radii $a\in\mathbb R,\ b\ge0$ take
$$
 \Phi_S(y,z)=\prod_{i\in S}(1+y_i+z_i),\quad
 L(a,b;t)=N_{\Phi_S}\big(0,(a+b c_i+t_i)_{i\in S}\big).
                                                                        \tag{C3}
$$
Equivalently use $z_i\mapsto u v^{c_i} z_i$ with $|u|=e^a, |v|=e^b$ in the polynomial. Averaging the two extra angles preserves (C3) by translation of the independent $z$ phases. Require
$$
 \left.\frac d{ds}\right|_{s=0} L(a,b;s b_{\cdot j})\le0
                       \qquad(j\in V).                              \tag{C4}
$$
This suffices for $v\le1$. Each slope is the sum of the signed column entries times the following fractions of one full winding,
$$
 r_i=W(e^{a+b c_i}),\qquad
 W(t)=
 \begin{cases}
  (2/\pi)\arcsin(t/2),&0<t<2,\\
  1,&t\ge2 .
 \end{cases}                                                        \tag{C5}
$$
The normalized row weights are positive and nondecreasing in the return count. For any prescribed $0<\eta<1$, the mark $k$ can have value exactly $\eta$ and all greater integer marks can be saturated. Take $e^b\ge 1/\sin(\pi\eta/2)$ and $e^a=2\sin(\pi\eta/2)e^{-bk}$.

**Proof.** First integrate the $z_i$ phase. The contribution is the mean over $\theta$ of $\max(\log|1+e^{\mathrm i\theta}|,a+bc_i+t_i)$ by (A1). Its derivative in $t_i$ is the fraction of angles with $|1+e^{\mathrm i\theta}|<e^{a+bc_i+t_i}$, by bounded difference quotients and the finite equality set. For these angles the $z_i$ circle winds once around zero, otherwise zero times. The identity $|1+e^{\mathrm i\theta}|=2|\cos(\theta/2)|$ gives (C5), including the endpoint. The upper branch is precisely the closure of the chamber where $z_i$ dominates both other terms together. Now (C4) says $\sum r_i b_{ij}\le0$. Divide by the positive total and use (1). The parameter claim follows by substitution. $\square$

### Rigidity, including positive equality

For a successful H test use **all** separating $X$ for the fixed $S,Y$. Let $T$ consist of rows with positive (C2) for at least one such $X$, and let $J_0$ consist of columns with zero trace pairing for every such $X$. For R use $T=S$ and $J_0$ the columns of zero derivative. In either case the following system is necessary and sufficient for equality and gives every maximizing input in that case,
$$
 w\in\Delta,\qquad \operatorname{supp}w\subseteq J_0,\qquad
 (Mw)_T=\mathbf1_T,\qquad (Mw)_{V\setminus T}\ge\mathbf1 .           \tag{C6}
$$
Necessity follows by pairing with every certified dual, and conversely the system attains the upper bound. If $J_0\subseteq T$ the sole candidate is $w_T=M[T]^{-1}\mathbf1_T$, zero outside. In H, $\ker X$ has dimension at most one. Loss of represented rows for a single separator can occur at only one outdegree. At equality $\sum w_j B_j$ is positive semidefinite and annihilates each separator's range, since its sum of nonnegative frame evaluations pairs to zero termwise.

A **strictly positive maximizing input of value one** is possible under either test exactly when every column binds for the certified law, that law equals $p=M^{-\top}\mathbf1>0$, and $M^{-1}\mathbf1>0$ has total one. Necessity follows by pairing, invertibility and the nonzero-coordinate fact in §1. The positive law forces all rows to bind. Sufficiency follows by multiplication. Both optima are then unique, $S=V$, and the ratios in (C2) or (C5) are prescribed up to scale. Three distinct outdegrees with the same required mass in H force constant mass everywhere, by a quadratic identity. In R two different counts with the same mass force saturation of both unless $b=0$. Both tests attain positive equality on every regular tight graph with both degrees $(n-1)/q$, taking $X=Y$ or $b=0$.

## F. Prime extensions and the scope of the comparisons

Here are uniform obstructions to several earlier sufficient tests. The distinction between a particular test and a complete encoding of the game matters for all three comparisons.

### The family

Fix $d\ge2$, $N=qd+1$, and $d_i\ge0$ for $i\in\mathbb Z/N$, with at least one $d_i>0$. Use the core and distinguished vertices
$$
 n_i=qd_i+1,\qquad H_i=I(n_i,d_i),\qquad
 B=I(N,d)[H_i],\qquad s_i=0\in H_i .                              \tag{F1}
$$
Here $I(1,0)$ is a singleton. For every $i$ with $d_i>0$ add a path of $L\ge1$ extra vertices with precisely the following incident arcs, giving $D(d;d_0,\ldots,d_{N-1};L)$,
$$
 s_i\longrightarrow z_{i,1}\longrightarrow\cdots\longrightarrow z_{i,L},
 \qquad z_{i,h}\longrightarrow H_{i+1}\cup\cdots\cup H_{i+d+2}
 \quad(1\le h\le L).                                               \tag{F2}
$$
The target slots are distinct and avoid $i$ because $d+2\le 2d<N$.

**Theorem F.** These graphs have girth $q+1$, are strong, prime for directed substitution, irregular in both degrees and nonnormal. Their unique maximizing and minimizing laws coincide and their value is one. The common law and its least denominator are
$$
 p_x=\frac1{Nn_i}\quad(x\in H_i),\qquad p_{z_{i,h}}=0,\qquad
 b_*=N\operatorname{lcm}_{i}n_i.                                   \tag{F3}
$$
No full-support dual works. If the $n_i$ differ, no uniform law on **any** nonempty subset works.

**Proof.** A cycle contained in a slot has length greater than $q$ by counting forward distance. A cycle leaving a slot accumulates a positive multiple of $N$ in the outer coordinate. Ordinary arcs advance by at most $d$ and each passage through extra vertices advances by at most $d+2\le2d$ in at least two steps. Thus its length exceeds $q$. Taking $q$ jumps of $d$ and one of $1$ in the outer graph realizes $q+1$. The core is strong and each extra vertex is reachable from and can return to it. An extra has indegree one and outdegree at least $d+2$, while each core vertex has indegree at least $d$. In an expanded slot $s_i$ has outdegree one larger than a slot mate. The diagonal entries of $AA^\top$ and $A^\top A$ at $z_{i,h}$ differ.

A module is a set on which every outsider has constant outgoing and constant incoming incidences. First, $I(qa+1,a)$ is prime for $a\ge1$. Two members of a module at forward distance at most $a$ force the entire intervening interval because each intermediate vertex distinguishes them. A pair nonadjacent in both directions forces the immediate successor of the first member since the second misses it. Thus a nonsingleton module contains a consecutive pair $j,j+1$. This forces $j+a+1$, distinguished by the pair, and the interval starting at $j+1$ now gives the next consecutive pair. Iteration fills the graph.

The intersection of a module with $B$ is a module of $B$. If it meets two slots, its occupied indices form a module of the outer graph, hence it meets every slot. No vertex of a met slot can then be omitted, since it sends to the following and misses the preceding slot. Every extra vertex distinguishes core vertices by its outgoing arcs. Thus the full graph is forced. If the intersection contains at least two vertices in just one slot, it contains that whole slot by internal primeness, so $z_{i,1}$ must join it. Yet a core predecessor from the preceding slot distinguishes the slot from $z_{i,1}$. With just one core member and any extra, one of the member's at least two core predecessors distinguishes them. In an extras-only module take a member of least path index. Its predecessor lies outside and sends to no other extra, forcing a singleton. This proves primeness.

On $B$ each row score and column load at $p$ is $1/N+qd/N=1$. At $z_{i,h}$ these quantities are respectively $q(d+2)/N>1$ and $\mathbf1_{h=1}q/(Nn_i)<1$. Pairing each optimal law with $p$ on the other side forces zero mass on all extras and equality at every core constraint. The square core matrix reduces to the identity modulo $q$, hence has nonzero determinant. This gives uniqueness on both sides. The denominator and the assertions about support follow. $\square$

### Which tests fail

| Earlier data or test | Conclusion on (F1)–(F2) |
|---|---|
| [Pillar 19, Theorem 19](../astra_datg19_polyhedral_tropical_ehrhart_lorentzian_allq/report.md), rooted full exponents of the Lorentzian volume | No admissible nonempty root set |
| [Pillar 51, Theorems 6, 7, 8](../astra_datg51_directed_analytic_combinatorics_multivariate_gf_allq/report.md), first returns, mixed even stops, tight interval with deleted joins | All fail, allowing arbitrary local laws in Theorem 6 and arbitrary finite mixtures in Theorem 7 |
| Pillar 51, original walk determinant | No real-rooted positive radial specialization |
| [Pillar 65, Theorems 5.1 and 5.2](../astra_datg65_directed_motivic_tropical_brill_noether_berkovich_allq/report.md), harmonic tree or orbit ranks | All trees marking every row fail, as do trees with fewer than $\lvert B\rvert$ leaves and orbit dimensions indivisible by $b_*$ |

**Proof for the volume test.** In its support rule a monomial with exponents $\alpha_x$ requires $\sum_{x\in S}\alpha_x\le|\bigcup_{x\in S}(\{x\}\cup O(x))|-1$ for every nonempty $S$, where $O(x)$ is the out-neighborhood. Indeed, each exponent counts chosen independent vectors in the corresponding star spaces. The vectors for $S$ all lie in the sum-zero space on this union, of dimension its cardinality minus one. Equivalently one can use the rooted forest formulation directly. If $x\to y$ and the tails share a successor, the two closed neighborhoods intersect in at least two vertices, precluding the simultaneous full exponents $d_x^+,d_y^+$. Equivalently the two stars already contain an undirected triangle. Each root of the test must reach $q$ selected tails, itself included, within the root set by paths of selected tails with simultaneous full exponents. Since $q\ge2$, every root must therefore have a first edge to another root whose tails have disjoint out-neighborhoods. A finite nonempty root set would give a cycle of such edges.

No such edge enters an extra vertex, since it and its predecessor both see $H_{i+1}$. Internal edges share the next slot. Cross edges of length less than $d$ share $H_{i+d}$, and those of length $d$ landing in an expanded slot share the target's internal successor. Thus the proposed cycle advances by $d$ everywhere while avoiding expanded slots. This contradicts $\gcd(N,d)=1$.

**A quotient calculation.** Suppose the core has colors in $\mathbb Z/m$ with $m=qr+1$, $r\ge1$, and each core arc advances by a residue from $0$ to $r$. If the coloring is nonconstant, choose one representative per slot so that the chosen colors are not all equal. This is possible since otherwise varying one representative at a time forces a single color on the whole core. Let $t_i$ be the clockwise gap from representative $i$ to representative $i+1$. Every run of at most $d$ gaps has sum at most $r$. Indeed, append one gap at a time. The new sum is at most $2r<m$, and its residue is at most $r$ by the corresponding outer edge. Hence
$$
 \sum_i t_i=km,\quad k\ge1,\qquad
 dm\le dkm\le Nr,\qquad r\ge d .                                    \tag{F4}
$$
The last inequality follows by expanding $d(qr+1)\le(qd+1)r$.

**Proof for the first-return test.** We give the equality argument to include local laws with zeros. This test uses at least two cells, local dual probabilities $p_a$ of ceiling one and between distinct cells
$$
 c_{ab}=\max_{y\in V_b}\sum_{x\in V_a}p_a(x)A_{xy},\qquad c_{aa}=0 .
$$
The support is strong of girth greater than $q$. Its edge costs $k_{ab}>0$ must have product at least $(q/(\ell-1))^\ell$ around every simple cycle of length $\ell$, with $K_{ab}=c_{ab}k_{ab}$ on the support, zero elsewhere, and $\rho(K)\le1$.

Let $u_a$ be the masses of the maximizing law (F3) in those cells. Averaging scores within each cell gives $u+qCu\ge\mathbf1$, where $C=(c_{ab})$. No cell has mass one since a successor has no arc back in the support. Set $h=\mathbf1-u>0$ and $H_{ab}=qc_{ab}u_b/(1-u_b)$. Then $Hh\ge h$. On a simple cycle $\gamma$ of length $\ell$,
$$
 \prod_{a\in\gamma}(1-u_a)
 \ \ge\ \prod_{a\in\gamma}\sum_{b\in\gamma\setminus\{a\}}u_b
 \ \ge\ (\ell-1)^\ell\prod_{a\in\gamma}u_a .                          \tag{F5}
$$
The second inequality multiplies the arithmetic–geometric mean inequalities. Hence the product of $H_{ab}/K_{ab}$ on any closed walk is at most one by splitting it into simple cycles. Let $R_a$ maximize the product over simple paths starting at $a$, including the empty path. Erasing closed portions shows $H_{ab}R_b\le R_a K_{ab}$. Thus $K(h/R)\ge h/R$ coordinatewise, strictly somewhere if any edge inequality is strict. In a strong support on $s$ cells, summing the first $s$ iterates of a nonzero nonnegative slack gives $K^s(h/R)>h/R$ everywhere. Iteration yields exponential growth, impossible for $\rho(K)\le1$. Indeed in an upper triangular complex basis a product contributing to the $j$th power can change indices at most $s-1$ times and every diagonal factor has modulus at most one, giving polynomial growth.

It follows that $Hh=h$ and all edge comparisons bind. Every cell has positive mass by its incoming edge. Each cycle has ratio product one, so (F5) binds, forcing all mass onto it and the masses equal there since $\ell\ge3$. Thus every cycle spans. Any chord of a spanning cycle would give a shorter cycle. On this single cycle $c_{a,a+1}=(s-1)/q\le1$, so $s=q+1$. Concatenating the $p_a$ with masses $1/s$ gives a global dual of ceiling one, by the internal bound and the sole predecessor cell. By uniqueness it equals (F3). Consequently **every** core tail has positive local weight. Each arc of the core stays in its cell or advances by one, and the core meets every cell. This contradicts (F4) with $r=1$.

**Proof for mixed even stops.** Put $b_j=(A^\top)^j\mathbf1$. Absence of sources gives $b_{j+1}\ge b_j\ge\mathbf1$. The proposed dual at even $k\ge2$ is proportional to
$$
 a_k=\sum_{h=0}^{k/2-1}q^{2h}(qb_{2h+1}-b_{2h})>0,\qquad
 M^\top a_k=q^k b_k-\mathbf1 .
$$
The displayed identity telescopes. The test asks whether a nonzero finite nonnegative mixture of these vectors, normalized by its sum, has ceiling one. This is excluded by (F3).

**Proof for interval deletion.** Suppose the graph could be placed in nonempty cells on $I(m,r)$, $m=qr+1$, $r\ge1$, allowing arbitrary cross deletions and child values at most one. Mixing feasible child duals with mass $1/m$ each gives a dual of ceiling $(1+qr)/m=1$. Uniqueness implies that every cell has mass $1/m$ in (F3). Thus the core colors meet every cell and satisfy (F4). If a singleton slot occurs, its mass $1/N$ gives $m\le N$, hence $r=d$. Equality throughout (F4) forces every $d$-gap sum to be $d$. Subtracting consecutive sums and using $\gcd(N,d)=1$ gives $t_i=1$ everywhere. An extra vertex must then reach representatives in $d+2$ distinct colors while only $d+1$ are permitted.

If all slots are expanded, the $d+2$ targets of every detour, one chosen representative per slot, lie in a cyclic color interval of length $r$ starting at the color of $z_{i,1}$. In that interval their successive positions are nondecreasing, since a decrease would cost at least $m-r>r$ clockwise. Thus every $d+1$ consecutive gaps sum to at most $r$. This would give $(d+1)m\le Nr$, contrary to $m=qr+1$, $N=qd+1$.

**Proof for real roots and the limit of the ACSV comparison.** For any positive diagonal $X$, $\det(I-tXA)$ has constant term one, vanishing linear and quadratic terms and a strictly negative coefficient at the girth, by the cycle expansion. In a real factorization $\prod_j(1-\lambda_j t)$ the first two vanishing coefficients would imply $\sum_j\lambda_j^2=0$, impossible. Pillar 51's $9/8$ transition instead concerns a contact mark in a sum over route configurations. It imposes no general CH hypothesis on an individual digraph.

Allowing arbitrary row-stochastic $T$ in Pillar 51, equation (12), precludes a strict separation. Given **any** feasible dual $p$, take $T=\mathbf1p^\top$. Multilinearity, with all higher rank-one minors zero, gives
$$
 \det(I-\operatorname{diag}(x)TM)=1-\sum_j(M^\top p)_j x_j .           \tag{F6}
$$
The reciprocal coefficients divided by the corresponding multinomials are at most one, and the denominator even has real-rooted positive radial restrictions. This construction already rules out failure of the unrestricted criterion on a certified graph.

**Proof for skeletons and harmonic data.** In the fully marked skeleton (Pillar 65, equations (3.2)–(3.6)), input orders $a$ carry score orders $Ma$. Evaluating on the positive coordinate rays recovers each column of $M$, and the maximum of the least order on the unit simplex is exactly $v_q$. Consequently no successful test can strictly separate from that full description. Forgetting the score orders leaves the same product of input tripods and budget map $a\mapsto\sum a_j$ for every graph of fixed order.

For the harmonic test a row label at a leaf prescribes the corresponding point mass, extended affinely on edges and by reciprocal-length weighted averaging at interior vertices. Each coordinate lies between its boundary extrema, since an interior extremum propagates to every neighbor. This also proves uniqueness and hence existence for the square linear system, preservation of the sum one, and strict positivity off the leaves for every occurring label. The test requires the column sublevel sets of ceiling one to be nonempty, connected and pairwise intersecting. They meet simultaneously. Root the tree and choose the deepest among their nearest points to the root. Each nearest point lies on the root path to every point of its subtree by uniqueness of paths, so the pairwise intersections put the deepest point in every subtree. The common point gives a feasible law, never a leaf on these graphs since a point mass sends load $q$ to a successor. By (F3) the tree must carry **exactly** the labels of $B$, allowing repetitions.

There is also a size obstruction for equal-arm stars of $l$ leaves with repetitions. At any interior point the law has the form $(1-t)c/l+t e_a$, with $c$ the label counts, $a$ the label of the current arm, $0\le t<1$. For $x\ne a$ one has $c_x=l p_x/(1-t)$. Each expanded slot has at least two members, so $l/(1-t)$ is an integer multiple of every expanded $Nn_i$, hence of $b_*$. Since $c_a\ge1$,
$$
 l\ge 1+b_*(1-\max_x p_x).                                         \tag{F7}
$$
Conversely, an unrestricted star on the support of any feasible dual with lengths $1/p_x$ realizes it at the center. Every column sublevel set then consists of initial arm segments meeting there. One can duplicate a singleton label and split its mass. Hence unrestricted harmonic tests cannot be separated either.

Finally take the orbit directness test of Pillar 65, (5.3)–(5.5). Its row spaces $V_x$ span a space of dimension $g>0$. Write $\rho(S)=\dim\sum_{x\in S}V_x$ and $I_y$ for the incoming set at $y$. Directness of the diagonal space and the $q$ translates of the incoming span gives $\rho(\{y\})+q\rho(I_y)\le g$. In any ordering, assign to each row the dimension increment when its space is added, divided by $g$. The increments sum to one. Their sum on $S$ is at most $\rho(S)/g$, since omitting preceding spaces outside $S$ can only increase each increment by decreasing the intersection with the previous span. Hence the law is feasible, forcing $b_*\mid g$.

This bound is exact for the orbit rank formulation. For any feasible integral masses of total $g$, give each row disjoint coordinate axes in its prescribed number. For column $y$ let the incoming axes have size $k$. The ceiling leaves room for $q-1$ more disjoint groups of $k$ avoiding those axes and the diagonal axes. Cycle the $q$ groups coordinatewise and fix everything else. This realizes directness, including for $k=0$. Equivalently use one identically oriented cycle of length $q+1$ per axis, wedged at one vertex, with the permutations acting on the petals. Their cycles are independent because every petal has private edges, and every circulation is constant along each petal by conservation at its private vertices. Thus arbitrary dimensions permit every rational feasible law. A nonempty rational dual polytope always has a rational point. For instance maximize the successive coordinates lexicographically. At the resulting point the active constraints span, since otherwise a small perturbation in one of two opposite null directions would improve the first changing coordinate. Solving independent active equalities gives rational coordinates. $\square$

**Verification range.** For every $2\le q\le7$ the comparison checks use $d=2,3$ with one expansion of step two and with two consecutive expansions of steps one and two, at $L=1$. They also use $d=2$ with steps $(2,1,\ldots,1)$ at $L=1$, $(9,0,\ldots,0)$ at $L=2$, and $(1,1,0,\ldots,0)$ at $L=3$. These 42 checks close every pair under distinguishing vertices to test primeness. This closure is contained in every module containing the pair, and at termination it is itself a module because no outsider distinguishes any member from the anchor. They also test distances, degree and normality obstructions, both saddle inequalities, the denominator, the numerical bounds in (F4) and (F7), disjoint-star acyclicity and incoming walk growth through length $2q+2$. The arguments above treat arbitrarily long paths, mixtures and all cell partitions.

### Theorem F.1. Opposite strict separations at the same value

In (F1)–(F2) set $d=2$, $N=2q+1$, $g=q+1$. Each row represents infinitely many graphs for each fixed $q$, since $L\ge1$ is arbitrary. All the restricted-test failures proved above apply simultaneously.

| Expanded slot steps, all others zero | H | R | $b_*$ | $v$ |
|---|---|---|---:|---:|
| $d_0=a\ge9$ | yes | impossible | $(2q+1)(qa+1)$ | 1 |
| $d_0=d_1=1$ | impossible | yes | $(2q+1)(q+1)$ | 1 |

**Return counts.** In the outer graph a $g$-cycle winds once since $2g<2N$. Its word has one step of length one and $q$ of length two. Through each index there are $g$ such cycles by positioning the short step. In coordinates where step two is a unit, their vertex sets are all cyclic intervals of $g$ positions. Thus any two distinct indices occur together in between one and $g-1=q$ such cycles. Indeed for clockwise separation $j$ the number is $(g-j)_++(g-N+j)_+$ with $x_+=\max(x,0)$. For indices $0,1$ the separation is $q+1$, giving one. In the core a $g$-cycle leaving a slot cannot take internal steps, by the outer girth. Each outer cycle lifts independently on its slots, with a specified starting vertex fixed. Internal $g$-cycles through a given vertex of $I(qa+1,a)$ for $a\ge1$ number
$$
                       \binom{a+q-1}{q}.                            \tag{F8}
$$
Their steps sum to $qa+1$ because $ga<2(qa+1)$. Deficits from $a$ sum to $a-1$, so all weak compositions into $g$ parts work by successive partial sums. Inserting $q$ separators among $a-1$ identical units counts them.

**First row.** Take $S=B$. The variable $x=d_i^+(B)-2$ takes values $0,qa$ at singleton vertices and $a$ in the expanded slot. Let
$$
 m=\frac q{(q-1)a},\quad l=m(q-2)a,\quad
 U(x)=1+(m+1+l^2)(x-a)^2,\qquad V(x)=U(x)+m x(qa-x).                \tag{F9}
$$
Both are positive definite binary quadratics on homogenizing, since in $t=x-a$ the denominator is $1+qa+lt+(1+l^2)t^2$ with negative discriminant. The affine shift of the degree is an invertible change of binary coordinates. The ratio $U/V$ is one at both singleton marks and $1/(qa+1)$ in the expanded slot, so (C2) gives (F3) exactly.

Every R law is positive on its chosen set. Uniqueness forces $S=B$. Each expanded vertex has return count $g+\binom{a+q-1}{q}$, whereas a singleton has at most $g+q^2a$. The binomial exceeds $q^2a$ for all $a\ge9$. At $q=2$ this is $a(a+1)/2>4a$. Increasing $q$ by one multiplies the binomial by $(a+q)/(q+1)$, greater than $(q+1)^2/q^2$ since $q^2(a-3)>3q+1$. The larger return count would have to carry strictly smaller mass, contrary to (C5).

**Second row.** On $S=B$ each expanded vertex has return count $k=g+q+1$, by the single common outer cycle, the extra $q$ choices for the other large slot there, and one internal cycle. Each singleton has count at least $g+2q>k$, since it shares at least one outer cycle with each large slot and choices multiply even when the cycles coincide. Apply (C5) with $\eta=1/g$ and threshold $k$. This gives (F3).

For H the chosen set must include $B$ and can include arbitrary extras of zero weight. The outdegrees of the singleton vertices inside this set are unchanged since only $s_0,s_1$ have exits to extras. The singleton slots $-1,-2,2$ have outdegrees $2+2q,2+q,2$ respectively. These three distinct marks require equal nonzero weights. The difference between the numerator of (C2) and the required multiple of its denominator is a quadratic with three distinct zeros. It vanishes identically. That would give the same mass also in the expanded slots, contradicting (F3). This treats every admissible support and every metric, including singular separating forms. $\square$

Deleting a single core arc gives strict game slack. Monotonicity gives the upper bound one. A surviving input attaining one must attain one in the original game, so must be (F3). The deleted arc strictly lowers its formerly binding row. This is impossible. This last assertion concerns the value alone, since recomputing a statistic after deletion can change a certificate.

## B. What a real zero set forgets, and a sharp curvature threshold

Write $Z=\operatorname{diag}(z)$ and retain the entire labelled polynomial
$$
             K_D(z,\alpha,\beta)=\det(Z+\alpha A+\beta A^\top).
             \tag{B1}
$$
This includes the score and signed polynomials and the Hermitian specializations $\beta=\overline\alpha$. Equalities below are polynomial identities before taking any slice. In particular all common specializations have identical real zero sets and, for the nonzero polynomials, identical amoebas, coamoebas, orders, Ronkin functions, spines and Mahler measures. Even a record of all these invariants need not give the game value.

For computations of the value it suffices to exhibit nonnegative vectors $x,p$ of the same total $T>0$ satisfying
$$
             (I+qA)x\ge\mathbf1,\qquad (I+qA)^\top p\le\mathbf1.
             \tag{B2}
$$
Indeed $x/T$ gives a lower bound $1/T$, while averaging the rows against $p/T$ gives the matching upper bound for every opponent.

### Theorem B.1. A single reversed edge at any prescribed pair

For every $n\ge 4q+4$ and every two distinct labels $u,v$ there are strong, non-isomorphic, non-opposite $q$-free graphs on those labels and $n-2$ others. They differ just in the direction of $uv$ and have identical (B1), even with independent symmetric edge weights subject only to matching the weights from $u,v$ to each common path endpoint. Their values satisfy $v_q(D^+)>v_q(D^-)$.

**Construction and invariance.** Put $h=2q$, $l=h-1$, $k=n-2h-2\ge2$. Start with two paths $a_1\to\cdots\to a_l$ and $b_1\to\cdots\to b_l$. Add
$$
  u,v\to a_1,\quad a_l\to u,v,\quad
  u\to b_1,\quad b_l\to u,\quad
  \begin{cases}
       v\to u & (D^+),\\
       u\to v & (D^-).
  \end{cases}                                                    \tag{B3}
$$
Here a list at one end means all indicated arcs. Replace $b_2$ by four independent layers of sizes $(1,k,1,1)$ with every arc from each earlier layer to each later one. Give all vertices in these layers the old external incidences of $b_2$. This adds $k+2$ vertices to the original $2h$. Every vertex reaches and is reached from $u$. Any cycle in the first part uses the $a$-path and has length at least $h$. Cycles through the second part must traverse the whole $b$-path with at least one vertex of the replacement. Its layers alone have no cycle. Thus both graphs are $q$-free.

The two parts meet only at $u$. In a permutation term of (B1) avoiding both entries indexed by $uv,vu$, nothing has changed. Otherwise the permutation cycle using this edge lies entirely in the first part, since it cannot revisit $u$. Interchange the labels $u,v$ **in that cycle alone**. Both are on it, so this preserves the vertex set and leaves all other cycles in place. It matches entries since $u,v$ have identical incidences with the $a$-path and the edge between them reverses. A two-cycle is allowed in this argument. This sign-preserving involutive correspondence proves (B1), including the stated edge weights. It also matches the labelled vertex supports of the directed cycles.

The penultimate layer in the replacement has indegree $k+2$. There is no vertex of outdegree $k+2$ in either graph. Indeed the outdegrees in the four layers are $k+3,3,2,1$, the vertex $b_1$ has outdegree $k+3$, and all other outdegrees are at most three. Hence the graphs are not opposite.

**Values.** Work first before replacing $b_2$. The replacement preserves any certificate (B2). Move the entire mass of $b_2$ in each vector to the unique last vertex of the layers. Its row and column retain their old scores. Other new rows get $q$ times this internal mass in place of the old diagonal contribution and other new columns get zero internally. External rows and columns are unchanged.

Put
$$
 F(t)=\frac{1-t}{q},\qquad f_i=F^i(0)=\frac{1-(-1/q)^i}{q+1},
 \qquad d=f_l,\qquad Q=q^{l+1},\qquad y=\frac{2Qd-1}{2Q-1}.
 \tag{B4}
$$
The formula for $f_i$ follows by subtracting the fixed point $1/(q+1)$ at each step. Since $l$ is odd, $d=(1+q/Q)/(q+1)$ and $y=(1+q/(2Q-1))/(q+1)$, so $1/(q+1)<y<d<1$. Set $c_1=(1-y)/(2q)$, $c_i=F^{i-1}(c_1)$ for $1\le i\le l$. These quantities are positive since $F$ maps $[0,1/q]$ into $(0,1/q]$. We have $F(c_l)=d-q^{-l}c_1=y$ by (B4). The certificates are

| Graph and vector | $u$ | $v$ | $a_i$ | $b_i$ |
|---|---:|---:|---:|---:|
| $D^-$, $x$ | $d$ | $0$ | $f_i$ | $f_{i-1}$ |
| $D^-$, $p$ | $0$ | $d$ | $f_{l-i}$ | $f_{l+1-i}$ |
| $D^+$, $x$ | $y$ | $0$ | $c_i$ | $c_i$ |
| $D^+$, $p$ | $y$ | $0$ | $c_{l+1-i}$ | $c_{l+1-i}$ |

On $D^-$ every row has score one by the recurrence except $u,a_l$, with scores $1+d,(q+1)d$. Every column has load one except $v,b_1$, with load $d$ each. On $D^+$ every row except $v$ has score one and every column except $v$ has load one. The exceptional row has score $(1-y)/2+qy\ge1$ since $(2q-1)y\ge1$ for $q\ge2$. The exceptional column has load $q c_1<1$. Summing either vector in each pair gives
$$
 \frac1{v_q(D^-)}=T_-=2\sum_{i=1}^l f_i,\qquad
 \frac1{v_q(D^+)}=T_+=y+2\sum_{i=1}^l c_i,\qquad
 T_--T_+=d-y+dy>0.                                               \tag{B5}
$$
Indeed $f_i-c_i=(-1/q)^{i-1}(1+y)/(2q)$ and $\sum_{i=1}^l(-1/q)^{i-1}=qd$. This proves strict separation and rules out isomorphism. $\square$

### Theorem B.2. Optimal order, rank and number of vertex colours for recovery

Here is a precise observation model. Besides (B1), retain jets at $x=0$ of real zero sets of bordered pencils, with preassigned positive probe vectors $a$. A jet through order $r$ consists of the Taylor coefficients of the unique zero graph through total degree $r$. With $X=\operatorname{diag}(x)$ the pencil and graph are
$$
 \det\begin{pmatrix}I+qXA&Xa\\ \mathbf1^\top&s\end{pmatrix}=0,
 \qquad s=H_a(x)=\mathbf1^\top(I+qXA)^{-1}Xa.                        \tag{B6}
$$
Near zero the upper left block is invertible, and subtracting a linear combination of its rows from the last row gives the formula. For $s\ne0$ elimination instead from the bottom gives the rank-one modification $I+qXA-s^{-1}Xa\mathbf1^\top$. Thus the measurement is a real-zero germ of an affine pencil, with a single rank-one channel.

* One such channel and order two suffice for every order $n$. Neither zero channels nor order one, even with arbitrarily many probes, suffice in general.
* For every $n\ge4q+4$, second-order jets suffice uniformly on strong $q$-free graphs of that order **if and only if** the lists $(a_i)_a$ distinguish all labels $i$. With a fixed alphabet of $b\ge2$ positive reals per probe the exact number of probes is $\lceil\log_b n\rceil$.
* With unbounded integers allowed, one scalar second directional derivative suffices. This counts observations and places no bound on the bit length.

**Proof.** Multiplying by $I+qXA$ verifies the inverse expansion $I-qXA$ modulo terms of degree two and higher. Therefore
$$
 H_a(x)=\sum_i a_i x_i-q\sum_{i<j}(a_j A_{ij}+a_i A_{ji})x_i x_j
          +\text{terms of degree at least three}.                   \tag{B7}
$$
The linear part is independent of the graph. The mixed coefficient vector divided by $-q$ is zero for a nonedge and is the list of the head for an edge, since digons are absent. Distinguishing lists recover the whole matrix, hence the value. For example one can recover the value by taking the largest height $t$ at the vertices of the compact polytope $w\ge0$, $\sum w_i=1$, $0\le t\le (I+qA)w$ componentwise. A linear maximum there occurs at a vertex since a nonvertex optimum can be moved in its optimal face to a smaller face until the dimension is zero.

If labels $u,v$ have identical lists, Theorem B.1 placed on those two labels has the same (B1) and all the same quadratic jets by (B7), yet different values. This proves necessity, including the rank and order lower bounds. Counting words gives $b^r\ge n$ for $r$ probes, and assigning distinct words attains the bound. For the scalar version number labels from $1$ to $n$, take $a_i=i$, $B=n+1$ and $z_i=B^{2^i}$. The integer $-H_a''(0)[z,z]/(2q)$ has base-$B$ digits at indices $2^i+2^j$ equal to the head label or zero. Distinct pairs have distinct indices by binary expansion, and every digit is less than $B$. This proves the claims. $\square$

The necessary conditions here concern the specified jets. Higher jets of a tied probe can give further information. On the pair in Theorem B.1 with the location of the undecided edge known, one comparison of its mixed curvature for unequal weights suffices, and zero bits cannot suffice by (B5).

### Theorem B.3. Unbounded ambiguity on prime graphs

The ambiguity also occurs without any nontrivial modules. For each $m\ge1$ and $q\ge2$ there are $2^m$ pairwise non-isomorphic and pairwise non-opposite strong prime $q$-free graphs on one labelled set with identical (B1), now even with arbitrary symmetric edge weights. Their reciprocal values are exactly the consecutive integers
$$
                      m+1,\ m+2,\ \ldots,\ m+2^m .                  \tag{B8}
$$
Thus on this finite family exactly $m$ extra bits are required, and $m$ signs of comparisons of mixed curvatures attain the bound. In particular the ratio of extreme values is unbounded.

**Proof.** Write $g=q+1$. Use a common vertex $r$ and $m+1$ otherwise disjoint pieces indexed by $j=0,\ldots,m$. In a piece with parameter $k=k_j=1+2^j$ take two directed cycles $c_i$ modulo $g$ and $L_t$ modulo $gk$, in increasing order. Add precisely
$$
 c_0\to L_1,\qquad L_t\to c_{t\bmod g},c_{(t+1)\bmod g}\ \ (\text{all }t),
 \qquad L_0,L_g\to r,\qquad r\to c_0,c_1 .                          \tag{B9}
$$
Call this orientation forward. Keep piece $m$ forward and independently reverse all edges of each of the other pieces, including their edges to $r$. This uses the two active circles idea of [Pillar 51, Theorem 9](../astra_datg51_directed_analytic_combinatorics_multivariate_gf_allq/report.md). The single bridge, shared vertex outside every active support, and independent reversals make it possible to retain primality and realize the entire interval (B8).

Each forward piece is strong, as both circles communicate and $r$ has access in both directions. In a forward piece give $r$ index zero and use indices modulo $g$. Each edge advances zero or one. Zero advances alone are acyclic, going from leaves $L_t$ to $r$ or centers and from $r$ to a center. Thus each cycle has length at least $g$. Reversing a piece preserves both properties. A simple cycle cannot use two pieces since it would revisit $r$. The same holds for cycles of length at least two in a permutation expansion with both orientations allowed. Reversing these permutation cycles separately in the reversed pieces proves (B1), this time by transposition on each such piece. It preserves every symmetric edge weight.

Recall that outsiders of a module have constant incidence in either direction across it. Its intersection with any induced subgraph is a module there. A directed cycle of length at least three is prime since a proper subset of size at least two has an outside predecessor hitting just one of its vertices. Consider a forward piece with $r$ removed. Two centers in a module force all centers, which force all leaves because each leaf points to exactly two of the $g$ centers. Two leaves force all leaves, then all centers since each center receives from exactly $2k$ of the $gk$ leaves. A center paired with a single leaf is distinguished by outside leaf predecessors, of which the center has at least $2k-1>1$ and the leaf only one. This proves primality after deletion of $r$.

On adding $r$, the entire deleted piece cannot be a module because $r$ sees just two centers outward. A pair of $r$ and a center has different counts of leaf predecessors. For a pair of $r$ and a leaf, the two predecessors $L_0,L_g$ of $r$ distinguish by count unless the leaf is itself one of them. In that case the other one is not its cyclic predecessor. Thus each piece including $r$ is prime, also upon reversal. In the union a module containing $r$ and another vertex must contain that whole piece. Omitting any other piece would leave an outside neighbor of $r$ distinguishing it from vertices of the included piece. A module excluding $r$ meets each piece at most once, and two such vertices are distinguished by a predecessor on the first one's own circle. This proves primality. In every graph the fixed forward piece has a center with unequal in- and outdegrees, so the graph is nonnormal by the diagonal of $AA^\top-A^\top A$. The varied degrees on the two circles give irregularity on both sides.

On a forward piece give both vectors of (B2) mass $1/g$ on each center, zero elsewhere. The centers have row and column scores one, the leaves have row score $2q/g$ and column load at most $q/g$. On a reversed piece give both vectors mass $1/g$ on each leaf. The leaves have row and column scores one, the centers have row score $2kq/g$ and column load at most $q/g$. In both cases $r$ receives zero mass, gets row score $2q/g$ from that piece and has column load zero. Hence the certificates add, giving
$$
              v_q^{-1}=m+1+\sum_{j\ \mathrm{reversed}}2^j .          \tag{B10}
$$
This identity holds even if the fixed piece is reversed. Binary expansion proves (B8) and shows that the opposite of any member has a reciprocal value outside (B8). Isomorphic graphs have the same game value by relabelling the strategies. Distinguishing $2^m$ different values needs at least $m$ bits in a fixed-length code or in the worst case of a binary decision tree. On each variable piece the curvature in (B7) on the pair $c_0,L_1$, with distinct weights there, detects its direction by comparison to the midpoint of the two possible coefficients. This attains the bound. $\square$

## V. Verification record and scope

The companion [standalone verifier](verify_astra_datg81.py) uses integer and rational arithmetic with the Python standard library. It makes no network calls, reads no graph files and uses no stored output as evidence. Run from the repository root with the requested environment.

~~~sh
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg81_directed_real_alg_geom_hyperbolic_amoebas_allq/verify_astra_datg81.py
~~~

The measured run used GNU time outside this command. It exited **0** with **0 warnings**, **0 bytes on standard error**, **7.36 seconds** elapsed and **27,544 KiB** peak resident memory. Before and after the checks the deliverable directory contained no bytecode cache. A separate recursive scan found zero cache directories and zero bytecode files. Time and memory describe this run.

| Part | Exact finite checks |
|---|---|
| S | 99 intervals, $2\le q\le12$, $1\le d\le9$, and 44 towers, $3\le g\le13$, $1\le m\le4$. Includes 143 packing and root tests, 88 and 11 signed Rayleigh witnesses |
| S | All 840 labelled claw-free graphs of orders 1 through 5 for (S9), plus 10 weighted forest and matching models, $2\le q\le6$ |
| A | 70 Laurent moments through order 14, 288 rational phase slices, 8 bouquets and 79 principal pivot cases |
| O | 56 nested evaluations, including 28 with singular children, and 2,688 full coefficient pairs |
| G | 70 polynomial sign queries and 126 game signature tests, including multiple roots, nonreal pairs and equality at the threshold |
| C, F | 24 cases for (F9) and the opposite winding construction, $2\le q\le9$, plus the 42 comparison checks detailed in F |
| B | 33 single-edge pairs at $2\le q\le12$, $k=2,3,q+3$, and 72 orientations of prime bouquets at $2\le q\le7$, $m=1,2$, including their opposites |

### How the checks are independent

* For small intervals ($n\le32$) the verifier compares cyclic walk propagation with the inclusion–exclusion formula for the number of $j$ steps summing to $h$, namely $\sum_b(-1)^b\binom jb\binom{h-bd-1}{j-1}$ with terms only for $h-bd\ge j$. Subtract one per step, distribute the remainder by separators and exclude each event that a particular residual is at least $d$ by subtracting $d$ from that residual. Only multiples of $n$ close. On towers of order at most 27 the factored characteristic polynomial from (S10) and a direct determinant agree at $n+1$ distinct integers, enough since their difference has degree at most $n$. For larger orders the checks use counts, angular residues and the induced witnesses. Identity (S9) is checked as a polynomial in the two arguments at integer vertex weights, enumerating the independent sets and odd paths separately.
* In A the Laurent constant terms are obtained by sparse convolution and independently by summing squares of multinomial coefficients with the same powers. Indeed $\operatorname{CT}(F F^*)^j$ sums squared coefficient magnitudes of $F^j$, by equality of exponents. Circular phases are represented by rational pairs on the unit circle. The pivot calculation uses cofactors for the inverse and compares transformed determinants with direct ones. In O the coefficient at a diagonal monomial with support $S$ is the complementary minor, by row expansion. The same extraction commutes with the rank-one coefficient. The verifier tests all supports of its specified small substitutions at both signs, including zeros. The nested cases use $2\le q\le8$ and the complete coefficient tests $2\le q\le4$, with the same constructions at every cutoff.
* In G residue multiplication traces, symmetric elimination, the signed minors (G8), and variations of remainders are compared with known root signs. The game checks evaluate both polynomial certificates independently. In C the two marks are obtained from actual induced degrees and integer walk propagation. For the R instance take $e^b=g$ and $e^{a+bk}=2\sin(\pi/(2g))$. The chord bound for sine gives $g\sin(\pi/(2g))\ge1$. There is no floating evaluation of an angle. The verifier uses the polynomials $P_0=2$, $P_1=Y$, $P_{j+1}=YP_j-P_{j-1}$. Addition of cosines gives $P_j(2\cos t)=2\cos(jt)$. Thus the largest of the $g$ distinct roots of $P_g$ is $Y_*=2\cos(\pi/(2g))$ and the squared threshold radius is $4-Y_*^2$. The Hermite test checks $g^2(4-Y^2)-4>0$ at **all** roots. The fraction of a winding at the first mark is exactly $1/g$ by (C5). The code compares every required column and the three distinct degrees on the excluded support. In H it assembles the actual binary matrices and trace pairings with rational coefficients, including both $a=9$ and $a=10$.
* For B the verifier enumerates simple cycles by starting at their least label, checks both normalized inequalities via (B2), and compares weighted two-orientation determinants at integer data. It checks tied and separating probes with alphabets of sizes $2,3,n$ and the single integer encoding at order 12. All bouquet orientations have their labelled directed cycle inventories and scores checked. Pair closure and mixed determinant samples run through order 45, with pair closure also on the forward orientation through order 60. The polynomial identities for all parameter values are proved by the permutation correspondences in B.

Integer determinants in the checks use fraction-free elimination. To recall why the exact divisions work, after a nonsingular leading block $L$ the determinant of an extension by a row and column is $\det L$ times the corresponding Schur complement entry, by subtracting the row combination through $L^{-1}$. For two extra rows and columns it is $\det L$ times the two-by-two Schur determinant. Consequently the cross product of four singly extended minors divided by $\det L$ is the doubly extended minor. This is exactly the elimination update, starting at the empty minor one. Row swaps change the final sign and allow a nonzero pivot whenever that column permits one. A zero residual column forces determinant zero.

### Limits of the conclusions

The finitary sign recipes can be expensive. Formula (A3) gives a convergent exact real value with error control at arbitrary radii. The program checks its rational coefficient identities and does not use numerical quadrature to certify transcendental values. The two geometric tests have free choices of an induced support and a bounded number of scalar parameters. Neither is proved complete. Their opposite separations concern the tests as stated. Full marked score data, unrestricted stochastic mixing in Pillar 51 and unrestricted auxiliary representations in Pillar 65 already encode the game. The minimal recovery assertions refer to the specified bordered jets and binary observations. The universal proofs are mathematical arguments, with finite regression checks and no claim of Lean verification.
