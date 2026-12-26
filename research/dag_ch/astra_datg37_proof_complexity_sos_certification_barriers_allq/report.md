# Proof degree and the cost of certifying short directed cycles

**Directed Algebraic and Topological Graph Theory · Pillar 37**  
**Integer cutoffs \(q\ge2\)**

## Abstract

An unknown adjacency matrix and a given adjacency matrix lead to different certification problems. For the first problem we give a symmetric Sherali–Adams law whose positive moments are \(p^{|E|}\) on directed acyclic sets and zero elsewhere. Its limiting feasible density at width \(k\ge3\) is at least \(1/(k-a_k)\), where \(a_k\) grows as \(k^{2/3}\). This survives the lifted linear cycle inequalities. A family of partially ordered sets proves the matching second-order exponent for this law. We also give an exact finite procedure for the limiting thresholds, a degree-two evaluation, and a quadrature formula for the asymptotic strength of the random-order sum-of-squares witness. On the upper-bound side, disjoint windows give polynomial certificates of degree at most \(2q+2\) in specified encodings.

For the second problem we construct two families of strong prime digraphs of orders \(qh+2\) and \(qh+3\). The least denominator of a probability certificate is exactly \((q+1)^h\) in both. The first has a unique certificate. The second has strict game slack, yet every certificate uses at least \(qh+1\) vertices and the same denominator lower bound holds. Exact tightness requires quadratically many adjacency queries even under a strong prime promise. With known order, bidirectional LOCAL communication and connected input, the worst-case round complexity of producing the certificate on feasible instances is \(\Theta(q)\). The upper bound follows by averaging solutions supported in small balls.

The unrestricted Caccetta–Häggkvist inequality remains open in this analysis.

## 1. What is being certified?

Write \(I(N,d)\) for the cyclic interval digraph on \(\mathbb Z/N\) with steps \(1,\ldots,d\), where \(1\le d<N\). When \(qd<N\), step sums exclude short returns. Let \(D\) be a nonempty finite simple loopless digraph on \(n\) labels, \(A_{ij}=[i\to j]\), \(O(i)=\{j:i\to j\}\), \(D_i=\sum_j A_{ij}\), \(M=I+qA\), and \(\Delta\) the probability simplex. A graph is \(q\)-free if it has no positive closed walk of length at most \(q\). A shortest such walk would be a simple directed cycle. On all such \(q\)-free graphs the two universal assertions at this cutoff are
\[
 \mathrm{LiteralAllQCH}(q)\quad n\ge 1+q\min_i D_i,\qquad
 \mathrm{WeightedAllQCH}(q)\quad
 v_q(D)=\max_{w\in\Delta}\min_i(Mw)_i
       =\min_{p\in\Delta}\max_j(M^\top p)_j\le1 .
\]
The equality is finite minimax. Write \(\mathcal P(D)=\{p\in\Delta:M^\top p\le\mathbf1\}\). A feasible graph has \(\mathcal P(D)\ne\varnothing\). Tight and strict mean \(v_q=1\) and \(v_q<1\), respectively. A strict graph has a certificate with *all* column inequalities strict. Every principal score matrix is invertible since its determinant is \(1\bmod q\).

We use the weighted game formulation throughout. In [the Lean definitions](../../../LeanCH/DATG/Core.lean#L401), the name `WeightedAllQCH` refers to the universally equivalent zero-diagonal soft trace statement. We use the universal transfer of [Pillar 11, Theorem 3](../astra_datg11_directed_flag_algebras_limits_and_digraphons_allq/report.md) and the substitution rule of [Pillar 15, §1](../astra_datg15_operadic_substitution_and_grand_allq_unification/report.md). Transfer can change the order. It gives no equality of truncated proof degrees. Throughout, a lower bound about constructing \(p\) concerns an output with a specified normalization. An argument establishing existence can use less information than an algorithm printing that output.

### Polynomial systems and conventions

Use one Boolean variable per ordered distinct pair, impose \(A_{ij}^2=A_{ij}\) and substitute zero on the diagonal. Each of the following encodes freeness on Boolean points.

* The trace equations are \(\operatorname{tr} A^\ell=\sum_{i_0,\ldots,i_{\ell-1}}\prod_{a=0}^{\ell-1} A_{i_a i_{a+1}}=0\), with \(i_\ell=i_0\) and \(2\le\ell\le q\).
* The split equations are \(A_C=\prod_{e\in C} A_e=0\) for each simple cycle of length at most \(q\).
* The linear inequalities are \(\sum_{e\in C}A_e\le |C|-1\) for the same cycles.

Nonnegativity proves the first equivalence and Booleanity the last. We use the split equations by default and say when we include the linear inequalities too. The integer failure system adds \(D_i-d\ge0\) with \(d\ge1,\ n\le qd\). The weighted one adds
\[
 w_i\ge0,\qquad W=\sum_i w_i=1,\qquad
 g_i=(Mw)_i-1-\varepsilon\ge0 .                                      \tag{1}
\]
Here \(\varepsilon>0\) is fixed. Strict failure is the union over positive rational margins. One can instead introduce \(\varepsilon,u\) with \(\varepsilon u^2=1\). Degree claims below use fixed margins. A finite alternative is given in §5.

Use total degree, with the degree of a product charged before reductions. In [Sherali–Adams](https://doi.org/10.1137/0403036) at width \(k\) use a normalized functional \(L\) on squarefree monomials up to degree \(k\). Require nonnegative cylinder weights
\[
 L[C(E,F)],\qquad C(E,F)=\prod_{e\in E}A_e\prod_{f\in F}(1-A_f),
 \quad E\cap F=\varnothing,\quad |E|+|F|\le k .
\]
Multiply inequalities by cylinders and equations by monomials through the degree budget. Boolean reduction is implicit. These rules give consistent local distributions by summing out a literal. In the linear formulation the linear cycle tests are lifted even for cycles longer than the width.

In [sum of squares](https://arxiv.org/abs/1404.5236) (SoS) at even degree \(s\), require \(L[f^2]\ge0,\ L[g f^2]\ge0\) for each inequality \(g\), and \(L[h f]=0\) for each equation \(h\), through degree \(s\), with \(L[1]=1\). We use the quadratic module, with no extra products of distinct inequalities. A refutation expresses \(-1\) by these terms with arbitrary equation multipliers. The preordering version of the Positivstellensatz also allows products of inequalities. A pseudoexpectation rules out a refutation in the specified system by linearity. We make no inference about a stronger preordering from a quadratic-module lower bound.

When measuring a threshold, vary the floor freely and apply the failure filter \(n\le qd\) afterwards. For literal systems the threshold at order \(n\) is the largest feasible real \(d\in[0,n]\) divided by \(n\). The integer optimum is the floor before division, by monotonicity. Denote the limits by \(\alpha_{\mathrm{SA},k}(q)\) and \(\alpha_{\mathrm{SoS},s}(q)\), specifying the cycle encoding when it matters. At an endpoint the finite-order correction matters. In particular equality of a limiting threshold to \(1/q\) need not settle the literal inequality.

## 2. Exact thresholds as finite algebraic problems

**Theorem 1 (thresholds and the degree-two endpoint).** For the split system, with or without linear cycle tests, both limits exist and are effectively computable real algebraic numbers at each fixed order of the hierarchy. The SA limit is the maximum of the finite test (2) below, with error at most \((2k-1)/n\) for sufficiently large \(n\) at real degree floors. For either system,
\[
                \alpha_{\mathrm{SA},2}(q)=\alpha_{\mathrm{SoS},2}(q)=1/2.
\]
For the split system alone the largest feasible integer floor at these two levels is exactly \(\lfloor(n-1)/2\rfloor\). The same SoS conclusion holds with the trace equations. At \(q=2\) degree two already refutes every literal failure. At every \(q>2\) both hierarchies pass unsatisfiable instances with \(d/n>1/q\) at these levels, even with the linear tests.

**Proof.** Symmetrize by averaging over \(S_n\). For SA take one variable per isomorphism type of a set of at most \(k\) arcs, omitting isolated labels, and set the empty moment to one. Impose all cylinder and forbidden-cycle tests up to relabeling. To lift a linear cycle use up to \(2(k-1)+q\) labels. Replace the degree tests by the following finite list, where \(i\) may be a new root, \(z\) is fresh, and \(C\) ranges over cylinders of width at most \(k-1\).
\[
                    L[C A_{iz}]\ \ge\ b L[C].                     \tag{2}
\]
Maximize \(b\in[0,1]\). If \(r\le2k-1\) labels occur in the rooted cylinder, the degree sum has \(n-r\) identical fresh terms and at most \(r-1\) terms between zero and \(L[C]\). Thus a finite solution of floor \(d\) gives (2) at \(b=\max(0,d/n-(2k-1)/n)\). Conversely the same moments at every large \(n\) work at \(d=(n-2k+1)b\). All tests are explicit on bounded label sets. The variables lie in \([0,1]\), so the maximum exists. This is a parameterized LP. For example one can enumerate square bases including the bounds, partition \([0,1]\) at the real roots of the nonzero determinant and substituted constraint polynomials, and test cells and endpoints. A nonempty bounded polytope has a vertex and some invertible active basis there. This proves exactness including degeneracies.

Here is a finite prescription for SoS. The moment variables are again arc types. Multilinearize in the Boolean quotient, indexing the moment matrix and each localizing matrix by the relevant sets of arcs. A localizing matrix has entries \(L[g A_S A_T]\). Mark the root of a degree test or all vertices of a cycle test. Each matrix is invariant under permutations fixing the marks. Its entries are polynomials in \(n,b=d/n\) and the moments, by separating fresh and old labels. Equations are handled entrywise. Trace sums, if used, are expanded by equality types of their indices.

For clarity, the following reduction avoids testing matrices of growing size. For each matrix take the basis of indicator matrices of simultaneous orbits of ordered index pairs \((S,T)\) with marks fixed. This spans the algebra of invariant matrices, contains the identity and has constant dimension once all types fit. To multiply two indicators, fix the outer pair and enumerate the overlap types of a middle index with it. A type requiring \(j\) new labels outside \(r\) fixed ones contributes \((n-r)_{\underline j}\) divided by its symmetry count on the new labels. Equivalently enumerate ordered new labels and divide by \(j!\) after counting every labeling. This is a finite polynomial multiplication table. Taking \(n\ge 6s+2q+4\) suffices for all the enumerations.

For a real symmetric invariant matrix \(B\), form left multiplication \(T_B\) in that table. The same polynomials annihilate \(B\) and \(T_B\), by applying the latter to the identity. Thus their distinct eigenvalues coincide and are real. Consequently \(B\succeq0\) exactly when all coefficients of \(\det(zI+T_B)\) are nonnegative. Indeed a negative eigenvalue would give a positive root. This yields a finite rational polynomial feasibility formula \(\Phi(n,b)\). At integer \(n\) the feasible interval is closed since Boolean moment diagonals are in \([0,1]\) by idempotence and Cauchy–Schwarz, and other entries are bounded by the same inequality.

By [effective real quantifier elimination](https://arxiv.org/abs/1409.1534), for each fixed \(b\) the real \(n\)-section is a finite union of points and intervals. Thus feasibility is eventually constant on the integers for that \(b\). Distinct liminf and limsup would contradict this at an intermediate \(b\). The exact answer is the supremum in \([0,1]\) of
\[
             \{b:\ \forall R\ \exists N>R\ \Phi(N,b)\}.
\]
Quantifier elimination computes this algebraic endpoint. This is an algorithmic formula, with no efficiency assertion.

For opposite arcs \(x,y\), put \(B(x)=x^2-x\). Then
\[
             (1-x-y)^2=1-x-y+B(x)+B(y)+2xy .                     \tag{3}
\]
Sum over pairs, using either the split equations or the single trace of length two. For SA use \(L[(1-x)(1-y)]\ge0\) and \(L[xy]=0\). Adding the degree inequalities gives \(nd\le\binom n2\). For the split system at degree two a randomly relabeled regular cyclic tournament on odd order, or its one-vertex deletion on even order, attains the integer bound. No longer split equations enter this truncation.

With the linear tests take independent fair orientations of unordered pairs. The explicit moment \(L[A_E]\) is \(2^{-|E|}\) unless \(E\) contains opposites, in which case it is zero. The degree-two moment matrix has entries \(L[A_{S\cup T}]\) and is a Gram matrix of actual functions. SoS sees mean degree \((n-1)/2\). Conditioning on one literal leaves expected degree at least \((n-2)/2\), and at most one edge of a cycle of length \(\ell\ge3\) is biased, giving expected sum at most \(1+(\ell-1)/2\le\ell-1\). This proves the limiting assertions.

To see actual inconsistency for \(q>2\), take large even \(n\) and \(d=(n-2)/2\). Thin a putative graph to outdegree \(d\), take a vertex with indegree at least \(d\), and in its out-set take a vertex with at most \((d-1)/2\) internal successors. Its remaining successors avoid the root and the root's in-set by freeness. Hence \(n\ge1+2d+(d+1)/2\), impossible for these parameters. At \(q=2\) the sum bound already gives \(2d\le n-1\). \(\square\)

For literal Boolean systems the pseudoexpectation threshold also detects refutability. Indeed if \(-1\) is outside the closure of the truncated proof cone, separation gives a normalized functional. If \(-1\) is in its closure, it is in the cone itself. In the Boolean quotient the constant 1 is interior to the sums of squares through the given even degree, since the products of distinct signs \(1-2A_e\) up to half-degree have squares one, and their pair products span the quotient through the degree budget. The image of a suitably scaled positive definite Gram matrix is therefore interior. If cone elements \(u_j\) tend to \(-1\), then \(-1/2-u_j\) tends to the interior point \(1/2\), so \(-1/2\) belongs to the cone. Boolean reductions lift without degree increase. SA uses a polyhedral cone directly.

## 3. A local law that survives the cycle inequalities

Let
\[
 a=a_k=\max\left\{\frac1{32},\left\lfloor\frac{k^{2/3}}{128}\right\rfloor\right\},
 \qquad K=k-a,\qquad p=1/K .
\]

**Theorem 2 (acyclic moments).** For every \(k\ge3\) the \(S_n\)-invariant array
\[
 L[A_E]=
 \begin{cases}p^{|E|}&E\text{ acyclic},\\0&\text{otherwise}\end{cases}      \tag{4}
\]
passes width-\(k\) SA, including the split equations and the linear cycle inequalities, for every \(q\) and \(d\le(n-k)p\). Every cyclic positive monomial has zero moment, irrespective of length. Thus for \(q>2\) width \(q\) admits densities strictly above \(1/q\). For all sufficiently large \(q\) this persists at \(k=q+\lfloor q^{2/3}/256\rfloor\), on actually inconsistent instances. Among laws of the form (4), the least possible inverse parameter \(1/p\) subject to width-\(k\) cylinder positivity on arbitrarily many labels is \(k-\Theta(k^{2/3})\).

The last assertion is about the specified array. It does not give an upper bound for arbitrary SA solutions.

### Positivity and conditioning

If the required arcs \(E\) are cyclic the whole cylinder vanishes. Otherwise let \(e=|E|\) and discard from \(F\) each arc individually impossible over \(E\). Let \(m\) be the number remaining and \(h_j\) count the \(j\)-subsets whose addition to \(E\) preserves acyclicity. The cylinder weight is \(p^e Z\), where
\[
 Z=\sum_{j\ge0}(-p)^j h_j,\qquad h_0=1,\quad h_1=m.
\]
These subsets form a downward closed family, so \((j+1)h_{j+1}\le(m-j)h_j\). Throughout \(m\le k+1\) and \(mp<3/2\). Pairing successive terms from degree four onwards gives, for \(m\ge2\),
\[
 Z\ \ge\ 1-mp+h_2p^2(1-(m-2)p/3).                              \tag{5}
\]
For \(m\le1\) use \(Z=1-mp\).

We first prove nonnegativity through width \(k+1\) for \(a=1/32\). Only \(m=k,k+1\) require attention. When \(m=k\), there is at most one positive arc. Incompatible pairs of additional arcs form a subset of two matchings. They are opposite pairs or the two-edge paths closing the one positive arc. Hence \(h_2\ge\binom k2-2\lfloor k/2\rfloor\ge k/3\), and the parenthesis in (5) is at least \(2/3\). This pays the deficit \(ap\). When \(m=k+1\), \(E\) is empty and
\[
 h_2\ge(k^2-1)/2,\qquad
 1-(k-1)p/3\ge 2/3+31/(96k).
\]
The product is at least \((1+1/32)k\), since after dividing by \(k\) the lower bound is increasing and at \(k=3\) is \(223/216>33/32\). This pays \((1+a)p\).

For the other parameter range \(a\ge1\), put \(b=a+3\le k^{2/3}/32\), so \(k\ge 128^{3/2}\). In fact \(Z\ge2p\) through width \(k+1\). The bound is immediate if \(m\le K-2\). Otherwise \(m>k-b,\ e\le b\). We show
\[
                              h_2\ge2bk .                         \tag{6}
\]
Then (5), whose last factor is at least \(1/2\), gives \(Z\ge1-(k+1)p+bk p^2\ge2p\).

Let \(R\) be the heads and \(S\) the tails of \(E\). Let \(g\) count the remaining negative arcs from \(R\) to \(S\). If \(g<m/2\), at least \(r\ge m/4\) arcs have tails outside \(R\), or at least that many have heads outside \(S\). In either subfamily only opposites can conflict. Indeed a joint cycle would have to use both arcs, with paths in \(E\) between them, and both paths must be empty. Thus \(h_2\ge r(r-2)/2\ge k^2/80\ge2bk\), using \(r\ge31k/128\).

Otherwise make the \(g\) arcs a bipartite graph with two separate copies of the label sets. For its degrees \(d_x\) we have
\[
 \sum_{xy}d_xd_y\ \ge\ g^3/e^2 .
\]
Indeed averaging \(\log(d_xd_y)\) over edges gives at least \(2\log(g/e)\) by convexity of \(u\log u\) on each side. Apply AM–GM. At edge \(x\to y\) the summand counts ordered pairs \(x\to z,\ u\to y\). Such a pair is compatible, since a cycle using both requires a path from \(y\) to \(x\) in \(E\), which would preclude \(x\to y\) itself. The ordered pair determines the counting edge. Removing the \(g\) diagonal pairs gives
\[
 2h_2\ge g^3/e^2-g\ge (2k/5)^3/b^2-(k+1)\ge4bk .
\]
Here \(g\ge2k/5\), \(e>0\), and the last inequality follows already from \(b\le k^{2/3}/32\). This proves (6).

### Linear lifts

Fix a cylinder of width at most \(k-1\) with positive probability. For a cycle with an arc fixed absent the lifted inequality is immediate. If at most two arcs are unspecified, their full conditional law exists by the width-\((k+1)\) positivity just proved, and cannot put mass on cycle completion. For three or more unspecified arcs it suffices that each conditional probability be at most \(2/3\).

For any unspecified arc \(x\) compatible with \(E\) the conditional probability is \(p Z'/Z\), where \(Z'\) is computed with \(x\) adjoined to \(E\). Marginalization gives \(Z'\le1\). Thus \(Z\ge2p\) suffices in the large range. In the small range \(m\le k-2\) gives \(Z\ge(2-a)p\). In the remaining situation \(m=k-1\), \(E\) is empty. At most the reverse of \(x\) becomes impossible, so \(Z'\le1-p\). If \(F\) contains an opposite pair, both arcs of that pair remain individually possible since \(x\) is unspecified, and \(Z'\le1-2p\). In the two cases (no such pair, or such a pair) use respectively
\[
 \frac{m(m-1)}3+\frac32\ \ge\ (1/2+a)K,\qquad
 \frac{m(m-2)}3+3\ \ge\ (1/2+a)K .
\]
Both follow by substituting \(m=k-1,\ k\ge3,\ a=1/32\). The corresponding bounds \(h_2=\binom m2\) and \(h_2\ge m(m-2)/2\) in (5) give \(Z\ge3p Z'/2\). Zero-probability conditioners have only zero extensions. This proves all linear lifts, without discarding long inequalities. The split equations, and therefore the trace equations through the degree budget, follow directly from (4).

### Rows, strict density and inconsistency

In the undirected graph of all comparisons of a conditioner, the component containing \(i\) has size at most \(k\), counting an isolated root. For every \(j\) outside it the arc \(i\to j\) is a bridge in the augmented comparison graph. In every inclusion–exclusion summand its addition multiplies the moment by \(p\). All other extensions are nonnegative. This proves the claimed row bound. In particular taking \(k=q>2\) and large \(n\) gives \(d>n/q\) even after rounding.

A pseudo-solution at the conjectured threshold alone cannot establish that a particular instance is false. For the growing-width assertion use [Shen's additive girth bound](https://doi.org/10.1007/s003730200048) in the weaker form \(g\le\lceil n/d\rceil+73\) for positive minimum outdegree at least \(d\). For the stated \(k(q)\) one has \(K<q-73\) eventually. Fix such a \(q\) and then take \(n\) large enough to choose
\[
                 n/(q-73)<d\le(n-k)/K .
\]
These are unsatisfiable Boolean systems. A separate elementary family uses \(n=q-1,\ d=1,\ k=\lfloor n/2\rfloor\ge3\). Following successors must close a forbidden walk, while (4) passes. None of these lower bounds assumes CH.

### Why the correction exponent is sharp for (4)

Take \(t\ge2\) groups with \(t\) labels \(A_{ia}\), \(t\) labels \(B_{ib}\) and two additional labels \(u_i,v_i\) per group. Require all
\[
 B_{ib}\to u_i,\qquad u_i\to v_j\ (i\ne j),\qquad v_j\to A_{ja}
\]
and forbid all \(A_{ia}\to B_{ib}\) within each group. There are \(3t^2-t\) positives and \(t^3\) negatives. A subset of the negatives is compatible precisely when it lies in a single group, allowing the empty subset. Two groups close a cycle through the displayed paths, whereas within one group there is no path back. Thus
\[
              Z=1-t+t(1-p)^{t^2}\ge0,\qquad
 p\le1-(1-1/t)^{1/t^2}\le\frac{1}{(t-1)t^2}.
\]
The last bound follows from \(1-e^{-x}\le x\) and \(\log(1+u)\le u\). Taking \(t=\lfloor k^{1/3}\rfloor-1\) for large \(k\) fits the width and forces \(1/p\ge k-O(k^{2/3})\). The lower construction completes the matching estimate. \(\square\)

## 4. Positive semidefiniteness and a sharp order-law threshold

**A negative square for the SA array.** Cylinder nonnegativity alone does not imply positivity on squares. Fix two labels \(i,j\), put \(N=n-2\), and let
\[
             Y_{ij}=N^{-1}\sum_{u\notin\{i,j\}} A_{iu}A_{uj}.
\]
In (4) the first moment is \(p^2\) and the second is \(p^4+(p^2-p^4)/N\). Two distinct parallel paths have acyclic union. In contrast \(L[Y_{ij}Y_{ji}]=0\), because oppositely directed paths close a walk even with the same middle label. Hence at \(k\ge4\)
\[
 L[(Y_{ij}+Y_{ji}-2p^2)^2]=2(p^2-p^4)/N-2p^4<0
                \qquad(n>1+p^{-2}).
\]
Thus even the degree-four marginal of this SA witness can fail positivity on squares. This separates the arrays, without ordering the two optimized thresholds. We next construct a different witness which respects every cycle inequality pointwise.

**Theorem 3 (random comparisons).** Give each label an independent uniform priority \(U_i\in[0,1]\), with arcs from larger to smaller priorities. Let \(\lambda_t\) be the smallest zero in \((0,1)\) of the degree-\((t+1)\) orthogonal polynomial for Lebesgue measure on \([0,1]\). The expectation of this random transitive tournament passes degree \(2t+2\) SoS whenever
\[
       d\le(n+1)\lambda_t-1,\qquad
       \lambda_t\ge\frac{1}{2(t+1)^2}.                             \tag{7}
\]
Its best asymptotic density is exactly \(\lambda_t\). In particular \(\lambda_0=1/2\) and \(\lambda_1=(1-1/\sqrt3)/2\). These give explicit degree-two and degree-four lower bounds. For the full hierarchy \(\alpha_{\mathrm{SoS},2t+2}(q)\ge\lambda_t\).

**Proof.** For any arc set \(E\), let \(m(E)\) be the proportion of permutations of its incident labels respecting the arrows, and \(m(\varnothing)=1\). The two matrices are explicitly
\[
 H_{S,T}=m(S\cup T),\qquad
 K^i_{S,T}=\sum_{j\ne i}m(S\cup T\cup\{ij\})-d\,m(S\cup T),
\]
indexed by sets of at most \(t+1\) and \(t\) arcs respectively. The first is a Gram matrix. All cycle constraints hold on every ordering. Only the degree localizers need proof.

For a polynomial \(f\) of degree at most \(t\) let \(P(x)=\mathbb E[f^2\mid U_i=x]\). This is nonnegative of degree at most \(2t\). In each expanded monomial all comparison components away from \(i\) give constant factors. The component of \(i\) has at most \(2t\) other labels. Splitting their orders below and above \(x\) gives terms proportional to \(x^a(1-x)^b\) with \(a+b\le2t\). Conditional on a complete ordering with \(D_i=j\), the mean priority of \(i\) is \((j+1)/(n+1)\) by the equal mean spacings of uniform order statistics. Hence
\[
 \mathbb E[(D_i-d)f^2]=\int_0^1((n+1)x-1-d)P(x)\,dx .               \tag{8}
\]

Write \(\pi\) for the orthogonal polynomial of degree \(t+1\). It has \(t+1\) simple interior roots, since otherwise multiplying by the factors at its interior sign changes gives an integrand of constant sign and nonzero integral against a polynomial of degree at most \(t\). Division by \(\pi\) followed by interpolation on the roots integrates every polynomial through degree \(2t+1\) exactly. Each quadrature weight is positive by testing the square of the corresponding Lagrange polynomial. Applying this rule to (8) proves the threshold. If \(h\) is the Lagrange polynomial at the least node, the ratio \(\int xh^2/\int h^2\) equals that node. Taking \(f=h(D_i/(n-1))\), the same ratio for the normalized discrete degree converges to it by uniformity of the rank. This proves sharpness for this law.

For the numerical bound let \(P_j(x)=(d/dx)^j[x^j(x-1)^j]/j!\). Integration by parts gives orthogonality to lower degrees and \(\int P_j^2=1/(2j+1)\), using leading coefficient \(\binom{2j}j\) and \(\int x^j(1-x)^j=j!^2/(2j+1)!\). Also \(|P_j|\le1\). Indeed the derivative formula gives \((x(1-x)P_j')'+j(j+1)P_j=0\) by coefficient comparison, and the endpoint values have modulus one. For \(j>0\) the derivative of \(P_j^2+x(1-x)(P_j')^2/[j(j+1)]\) is \((2x-1)(P_j')^2/[j(j+1)]\), so the maximum is at an endpoint. Expansion in this orthogonal basis and Cauchy–Schwarz give \(\|h\|_\infty^2\le(t+1)^2\int h^2\). A probability density bounded by \(B\) has mean at least \(1/(2B)\), by integrating the survival bound \((1-Bx)_+\). Apply this to \(h^2/\int h^2\). \(\square\)

**Exact finite degree-four test for this law.** For \(n\ge2\), write \(\mu=(n-1)/2,\ \sigma^2=(n^2-1)/12\). These are the mean and variance of the uniform rank \(D_i\). For \(t=1\) the order law passes precisely for \(d\le\mu-\sigma\). Indeed any linear test is \(f=a+b\), with \(a\) constant and \(b\) a linear combination of centered comparisons. Reversing the whole order negates \(b\) and \(D_i-\mu\). Hence
\[
 \mathbb E[(D_i-d)f^2]=(\mu-d)(a^2+\mathbb E b^2)
                              +2a\,\mathbb E[(D_i-\mu)b].
\]
Cauchy–Schwarz gives sufficiency, and \(a=1,\ b=-(D_i-\mu)/\sigma\) gives necessity. This explains the zero pivot of the degree localizer at order seven and floor one in the verifier. The law is supported on graphs with a sink. The gap is entirely due to testing the degree constraints with low-degree multipliers.

**Two different degree obstructions.** Taking \(n=q-1,d=1,\ q\ge4(t+1)^2\) gives false instances passing degree \(2t+2\) even if every cycle test is kept. Thus the order-law argument alone yields \(\Omega(\sqrt q)\). With only the split or trace equations, degree \(s<q\) cannot see a simple cycle of length \(s+1\). The directed cycle on \(s+1\) vertices with \(d=1\) is a model of every visible axiom, although the full system is inconsistent. This gives the elementary linear degree obstruction, at strict density when \(s+1<q\). The extra linear cycle inequalities destroy that particular model.

All literal lower witnesses transfer to (1) at any \(0<\varepsilon\le(1+qd)/n-1\) by substituting \(w_i=1/n\). A row becomes \(q(D_i-d)/n\) plus a nonnegative constant. This substitution does not raise degree. It transfers SoS lower bounds and the corresponding cylinder tests on the arc variables, without defining a Boolean SA hierarchy on continuous weights.

## 5. Compiling upper bounds

**Theorem 4 (degree and structural information).** The following are sufficient certificates for (1).

1. On a given graph, degree one suffices exactly when there is a probability with \(M^\top p\le\mathbf1\), if refutations are required for **every** positive margin. On all subgraphs of a fixed certified mask, with arc variables free inside that mask, degree three suffices.
2. Suppose an auxiliary Boolean digraph \(X\) has prescribed positive in- and outdegrees \(c_i\) equal at each vertex. For every \(X\)-walk \(i_0,\ldots,i_{q-1}\), suppose the \(q\) corresponding out-sets of \(A\), counted with positions, are pairwise disjoint and avoid \(i_0\). In the explicit encoding below, degree \(2q+1\) suffices. Alternatively one can omit the balance condition and prescribe only positive outdegrees, in each branch with a specified maximum weight.
3. If each row is a clockwise interval starting just after its own label in a given cyclic order, degree \(2q+2\) suffices in the endpoint encoding with a specified maximum weight. The maximum can be fixed by rotation. Without a symmetry convention this gives \(n\) explicit branches. There is also an unbranched certificate of the same degree when the endpoint map is a permutation.

Here degrees concern the indicated input presentations. In particular a branch argument is not a bound on the degree of eliminating the branch inequalities from the original system.

**Fixed graph and masks.** Write \(s_j=1-(M^\top p)_j\). Then
\[
                 \sum_i p_i g_i+\sum_j s_j w_j-(W-1)=-\varepsilon . \tag{9}
\]
The converse follows from minimax since a value above one makes some margin feasible. If the mask is \(B\), use its certificate and set all variables outside it to zero. In (9) replace the slack by
\[
  1-p_j-q\sum_i p_i B_{ij}
     +q\sum_{i:B_{ij}=1}p_i\big((1-A_{ij})^2-(A_{ij}^2-A_{ij})\big).
\]
All inequality multipliers are sums of squares and the degree is at most three. This covers arbitrary deletions in tight intervals, their iterated complete substitutions with certified children, and the masks of §6. In particular very large coefficients in a rational certificate can coexist with small degree. For a mask with \(q\Delta^-\le n-1\) one may simply take the uniform law.

**Moving windows.** For a sequence of \(q\) labels set \(L=\prod_{s=0}^{q-2} X_{i_s i_{s+1}}\). Use Boolean equations, the stated linear degree equations, and the following precise window equations for every sequence and column \(j\).
\[
 L A_{i_s i_0}=0\quad(0\le s<q),\qquad L A_{i_s j}A_{i_t j}=0\quad(0\le s<t<q).
\]
They can also be deduced from any supplied lower-degree prohibitions by multiplication if the corresponding monomial contains the forbidden factors. With \(b_j=1-[j=i_0]-\sum_s A_{i_sj}\),
\[
                  w_j L b_j \ \equiv\ w_j(L b_j)^2 .               \tag{10}
\]
Indeed \(L^2-L\) telescopes using Boolean equations, and \(b_j^2-b_j\) is the sum of the Boolean errors of the column entries, twice their pair products and \(2[j=i_0]\sum_s A_{i_sj}\). The exact error on the square side is \(w_j((L^2-L)b_j^2+L(b_j^2-b_j))\). This costs at most \(2q+1\), even with repeats.

Average (10) over all sequences with numerical coefficients \(\pi_{i_0}\prod_{s=0}^{q-2}c_{i_s}^{-1}\), where \(\pi_i=c_i/\sum c\). With the factor \(L\) this is the path law for \(X_{ij}/c_i\). Summing off suffixes uses the row equations. Summing off prefixes uses \(\sum_i\pi_i X_{ij}/c_i=\pi_j\). Thus every position has marginal \(\pi\). These polynomial reductions simply replace one linear sum at a time, with multipliers consisting of the remaining factors. The left side summed over columns becomes \(W-\pi^\top Mw\). Add \(\sum\pi_i g_i-(W-1)\) to obtain \(-\varepsilon\). For instance a cyclic sequence of \(q+1\) independent equal-sized layers with arbitrary arcs to the next layer admits the complete joins as \(X\). The marked step \(d\) on \(I(qd+1,d)\) also works. This implements a stationary version of the directed packing criterion of [Pillar 3, §5](../astra_datg3_quiver_path_algebra_nullstellensatz_modq_allq/report.md).

Without balance, start every path at a specified maximum \(r\). The pathwise identity is
\[
 \sum_s g_{i_s}+\sum_s(w_r-w_{i_s})+q\sum_j b_jw_j-q(W-1)
                         =-q\varepsilon .                         \tag{11}
\]
Multiply by \(L^2\), use (10) and Boolean reduction, then average by the outdegree factors. Summing suffixes gives total path mass one. The row inequalities have degree two, so this branch costs at most \(2q+1\) as well.

**Circular intervals.** A short direct encoding uses a one-hot endpoint \(Z_{iu}\) in each row, with Boolean, row sum and same-row orthogonality equations. Let \((i,u]\) be the clockwise interval of length \([u-i]_n\), empty for \(u=i\). Set \(A_{ij}=\sum_{u:j\in(i,u]}Z_{iu}\). Use the split cycle equations. For each endpoint path \(i_0,\ldots,i_q\) starting at the maximum \(r\), put \(P=\prod_{s<q} Z_{i_si_{s+1}}\) and use its first \(q\) labels as tails. Its windows pack away from \(r\) if the sum of lengths is less than \(n\). Otherwise take the first crossing of \(n\). Skip zero steps and replace the crossing step by an arc to \(r\). The earlier positive endpoints are distinct in forward order. The result is a cycle of length between two and \(q\). Thus \(P\equiv0\) on every bad path. In detail, for each required cycle arc \(e\) one has \(P A_e\equiv P\) by the endpoint equations. Telescope \(P\prod_{e\in C}A_e\equiv P\), at degree at most \(2q\), and apply the split equation.

For a good path apply (11), with \(b_j\) now the numerical indicator of unused positions other than \(r\), using the actual windows instead of the formal rows in the identity. Multiplication by \(P^2\) allows the actual rows to be replaced by the formal ones by orthogonality, at degree at most \(2q+2\). Sum over good paths. The sum of their squares reduces to one by \(P^2\equiv P\), the bad-path calculation and row summation. This proves the branch claim. With column sums one for \(Z\), sum the good-path unused-position inequalities with weights \(P^2/n\) over all starts. Reduce \(P^2\) to \(P\), replace the windows by formal rows and restore the bad terms using \(P\equiv0\) times a polynomial of degree at most two. The stationary calculation gives the unbranched claim. \(\square\)

**The cost of omitting the order.** On a promised DAG given with a topological ordering, zero out the forbidden entries. The final vertex is a known sink and \(1-w_{\rm last}\) is the sum of the other weights modulo normalization. This gives a degree-one refutation of (1). Encode the same class instead by all split and linear cycle tests and take \(q=n+1,\ d=1,\ \varepsilon=(1+q)/n-1\). The two failure systems are inconsistent for elementary reasons. Yet Theorems 2 and 3 and uniform substitution give linear SA width and at least square-root SoS degree as \(n\) grows. The SA statement for (1) uses arc cylinders or, equivalently here, restriction to the uniform slice. This is a separation between explicit presentations of a structured class. Both \(q\) and \(n\) grow in it.

### A preordering certificate without an auxiliary order

For every cutoff put \(r=q/2-(q/2-1)/n\). The orientation constraint alone gives
\[
 r W^2-w^\top Mw =
 (q/2-1)\sum_i(w_i-W/n)^2+
 q\sum_{i<j} w_iw_j(1-A_{ij}-A_{ji}).
\]
Use (3) in the last term. This is a degree-four preordering identity modulo the Boolean and split digon equations. Adding the products of \(w_i\) with \((Mw)_i-r-\varepsilon\) gives \(-\varepsilon\) modulo normalization. It certifies the target one at the lower endpoint \(q=2\), and only the displayed weaker bound for \(q>2,\ n>1\). The products of different inequalities are why this argument is stated in the preordering.

### An exact Nullstellensatz degree

For \(2\le n\le q\), use the split equations and replace the degree floor by the row equations \(D_i=d\). Over the rationals the Nullstellensatz refutation degree is at most \(n\), and **exactly \(n\)** for \(d=1\). The same exact width holds for SA at \(d=1\) with the original inequalities, using the split presentation alone.

Indeed let \(F_j\) be the sum of the arc products of all length-\(j\) walks on the complete loopless label set, so \(F_0=n\). Then
\[
 F_n-nd^n=\sum_{j=0}^{n-1} d^{n-1-j}
    \sum_{P:\,|P|=j} A_P(D_{\mathrm{end}(P)}-d).
\]
Every length-\(n\) walk contains a simple cycle of length at most \(n\), so \(F_n\) is a sum of multiples of the split equations at degree \(n\). Divide by \(nd^n\) for \(d>0\). The row multipliers also work for SA, reducing repeated arcs by Booleanity. For the lower bound the directed \(n\)-cycle satisfies all equations and inequalities visible below degree \(n\) at \(d=1\). The equality encoding is justified for existence at integral \(d\) by thinning rows, which preserves freeness. This thinning alone gives no degree-preserving translation between proof systems.

### Finite completeness and bit cost

For a nonempty \(\mathcal P(D)\), a vertex of support \(s\) has \(s-1\) independent active column constraints together with normalization on its support. Otherwise a small two-sided displacement preserves feasibility. Conversely such a feasible solution is a vertex. Enumerating supports and independent choices gives a finite exact test for the minimum support since each nonempty support face contains a vertex. Cramer's rule and row norms give a common denominator at most
\[
                       H_s=\sqrt{s}\,(q\sqrt{s})^{s-1}.             \tag{12}
\]
In particular \(O(n\log(nq))\) bits suffice for a common denominator. Feasibility and the game value are ordinary rational LP problems. For a given denominator \(B\) the exact grid test uses integer counts \(z\ge0,\ \sum z_i=B,\ M^\top z\le B\mathbf1\). The grid test searches the entire rational polytope at the chosen denominator.

At a primal game vertex with \(s\) positive weights there are \(s\) independent tight rows together with normalization in \(s+1\) unknowns including the value. The same determinant argument bounds the value denominator by \(H=(q(n+1))^{n+1}\). Thus one may use \(\varepsilon=1/H\) at a fixed order. If every \(q\)-free graph of that order is feasible, a single SoS refutation exists at degree at most \(2n(n-1)+q+2\). Indeed use the full Boolean assignment indicators \(P_B\) on the \(n(n-1)\) arc variables. Multiply (9) by \(P_B^2\) for each good assignment, replacing the assigned entries by variables using Boolean reduction. For a forbidden assignment \(P_B^2\equiv P_B^2 A_C\equiv0\) for a contained cycle. Sum and use \(\sum_B P_B^2\equiv1\). This exponential-size construction gives a finite upper bound, without a uniform small-degree assertion. All displayed negative constants can be scaled to \(-1\).

## 6. Prime graphs with an exact exponential grid size

A module is a set whose members have identical incidences in both directions with every outsider. A prime digraph has no nonsingleton proper module. Put \(m=q+1\). Begin with a marked singleton \(b\) and repeat the following operation \(h\) times. Place the current graph in slot 0 of the directed cycle on \(0,1,\ldots,q\), use a singleton in every other slot and complete each forward join. Write \(T_h\) for the result. Number levels from the outside in, with singleton \(u_{ji}\) in slot \(i\) at level \(j\), for \(1\le j\le h,\ 1\le i\le q\). Let \(T_h'\) start instead with two independent labels \(b,b'\). In either graph adjoin a single vertex \(z\) whose only incident arcs are
\[
                   b\to z,\qquad z\to u_{11},u_{12}.
\]
Call the results \(G_h\) and \(G_h'\), respectively. The construction combines the nested cycles used in [Pillar 23, §2](../astra_datg23_one_protected_maximum_and_bilateral_coupling_allq/report.md) with the extra-vertex construction of [Pillar 24, Proposition 4.2](../astra_datg24_directed_discrete_morse_and_nonarchimedean_allq/report.md). The second initial condition is important for the strict case.

**Theorem 5 (exact support and denominator).** For every \(q\ge2,\ h\ge2\), both graphs are strong, prime and \(q\)-free. Let \(B_{\min}\) denote the least positive integer with \(B_{\min}p\) integral for some \(p\in\mathcal P\).

| Graph | Order | Game | Minimum support | \(B_{\min}\) | Certificates on that least grid |
|---|---:|---|---:|---:|---|
| \(G_h\) | \(qh+2\) | tight | \(qh+1\) | \(m^h\) | one, the only feasible law |
| \(G_h'\) | \(qh+3\) | strict | \(qh+1\) | \(m^h\) | two, interchanging the bottom masses |

On either graph every feasible law satisfies
\[
                0<p_{u_{ji}}\le\frac{1}{q m^{j-1}} .              \tag{13}
\]
Thus even with separately reduced coordinates, the total bit length of the **denominators alone** is at least
\[
            qh\log_2 q+\frac{qh(h-1)}2\log_2 m .
\]
This has the correct leading quadratic term in \(h\). The laws on the least grid use \(m^j\) on level \(j\). No analogous lower bound is claimed for a compressed formula describing the law.

### Structural verification

The core is strong by its complete cyclic joins, including the case of two bottom vertices. The extra arcs preserve strength. Core freeness follows by substitution. A return through \(z\) needs the entrance, one exit and at least \(q-1\) further outer steps to reach slot 0. For the module check, a core module meeting two slots of a cycle node must meet all slots there. Otherwise a touched slot followed by an untouched slot supplies a distinguishing outside successor. Once all slots are touched, any omitted label is distinguished as an outsider by its incidences with the preceding and following slots. Recursing, every nonsingleton core module is a whole nested block, possibly the bottom pair, and contains \(b\). The entrance to \(z\) breaks every such module, including the entire core.

If a module contains \(z\) and some core vertex \(v\), a core predecessor of \(v\) other than \(b\) must also belong to it, since that predecessor misses \(z\). Such a predecessor exists by the outer joins and \(h\ge2\). Its core intersection is therefore a nonsingleton core module. If proper it lies inside slot 0 and contains \(b\), but \(u_{12}\) distinguishes \(z\) from \(b\). This proves primality.

### Tightness and strictness

On \(T_h\) put
\[
               \mu_{u_{ji}}=m^{-j},\qquad \mu_b=m^{-h}.
\]
Both score vectors are one by the equal division of each node's mass among its slots. On adjoining \(z\) extend by zero. The new primal row scores \(2q/m>1\), and the new dual column scores \(q m^{-h}<1\). Pairing any feasible certificate with this primal forces \(p_z=0\) and all core columns tight. Invertibility on the core forces \(p=\mu\). This also gives exactly \(n-1\) active score constraints.

On \(G_h'\) divide the bottom mass arbitrarily between \(b,b'\), keeping zero at \(z\). The singleton columns are unchanged and the bottom columns can only decrease. For the equal split both bottom columns and the extra column are slack. If any primal achieved at least one, it would vanish there and every core row would bind since the split dual is positive there. Restricting to one bottom label gives the equations on \(T_h\) with bottom coordinate zero, contradicting the unique solution \(\mu\). Compactness gives strictness. As a result, no positive lower bound on the number of active score constraints holds for all certificates on the strict family.

### Two recurrences valid on the entire feasible polytope

Fix any certificate and write \(s=p_z,\ t_0=1-s,\ r_0=1\). At level \(j\) let \(f_0=t_j\) be the mass of its continuing child and \(f_i=p_{u_{ji}}\) for \(1\le i\le q\). Thus \(\sum_{i=0}^q f_i=t_{j-1}\). Define
\[
 r_j=r_{j-1}-q f_q,\qquad z_j=s[j=1],\qquad
 \sigma_i=r_{j-1}-f_i-qf_{i-1}-qz_j[i\le2]\quad(1\le i\le q).
\]
The number \(r_j\) is the residual column capacity inside the child after all exterior joins. The \(\sigma_i\) are exactly the nonnegative singleton slacks. In particular at the bottom \(r_h\ge p_b\) and, when present, \(r_h\ge p_{b'}\). Summing the slacks gives
\[
 t_j-r_j=m(t_{j-1}-r_{j-1})+2qz_j+\sum_i\sigma_i.                \tag{14}
\]
At the first level the first two terms combine to \((q-1)s\). Hence \(t_j\ge r_j\) thereafter.

For clarity about positivity at the first level, absorb \(s\) into slot 1 for this one comparison. The modified masses sum to \(r_0=1\). The ordinary column bounds still hold since the extra loads at slots 1 and 2 were \(qs,qs\), and the change costs only \(s,qs\). At all subsequent levels the total is at least \(r_{j-1}\) by (14). Every slot mass is at most \(r_{j-1}/q\) by looking at the next slot, using a column of the continuing child for the last one. Starting with positive total, a zero slot would force all other \(q\) slots to attain the cap. Two of these positive slots are consecutive. A saturated predecessor leaves no room for a positive diagonal in its successor, a contradiction. This gives positive continuing mass by induction. It also gives positive singleton masses, except possibly the original first slot when \(s>0\). In that case the **unmodified** bounds \(t_1\le1/q-s\) from column 1 and \(f_i\le1/q\) for \(i\ge2\) imply that \(f_1=0\) would force all these bounds tight. In particular \(f_q=1/q\) would leave no room for the positive child. Thus all the asserted coordinates are positive, and \(r_h>0\).

For a sharper contraction set \(a_0=0,\ a_i=(1-a_{i-1})/q\). Then \(0<a_i<1\) for \(i\ge1,\ m\sum_{i=1}^q a_i=q+a_q\), and \(q(a_1+a_2)>1\). Weighting the singleton slacks by \(a_i\) gives the identity
\[
 (1-a_q)(f_q-r_{j-1}/m)=
 t_{j-1}-r_{j-1}+q(a_1+a_2)z_j+\sum_{i=1}^q a_i\sigma_i .         \tag{15}
\]
The right side is nonnegative even at the first level. Therefore \(r_j\le r_{j-1}/m\). Combining with the slot caps proves (13). For any denominator \(B\), the positive number \(B r_h\) is an integer, so
\[
                         1\le B r_h\le B/m^h .
\]
Equality at \(B=m^h\) forces equality at every contraction. Equation (15) forces \(s=0\) and every singleton slack zero. Now (14) gives \(t_j=r_j=m^{-j}\), and the slot equations give equal division. Exactly one bottom label receives the single remaining grid unit. Conversely both allowed choices work. In fact these are also the only minimum-support laws on the strict graph. Such a law must have \(s=0\) and only one positive bottom label. Then \(t_h\le r_h\), forcing equality in (14) all the way back, so all singleton slacks vanish. The resulting equations on the unsplit core force \(\mu\). These two laws each have \(qh+1\) active score columns, even though a certificate with none active exists. The support and bit assertions follow. \(\square\)

### Consequences for arithmetic and slack

For fixed cutoff the least denominator here is \(q^{\Omega_q(n)}\), with the exact exponent supplied by the table. A uniform positive constant in the exponent of \(q^n\) as \(q\) varies is not asserted. The common denominator needs \(\Theta_q(n)\) bits on these families. Bound (12) leaves a logarithmic factor in the worst-case upper bound for general graphs. For comparison the interval \(I(qd+1,d)\), with arcs of cyclic increments \(1,\ldots,d\), has both uniform laws tight and hence unique by invertibility. Its denominator and support are both \(qd+1\) and all columns bind. It is strong and prime. For \(d=1\) this is a cycle. Otherwise a shortest cyclic gap between members of a nonsingleton module must be one, since for a gap \(s>1\) with \(s\le n/2\) the point just after the first member distinguishes them. For consecutive members \(u,u+1\), the target \(u+d+1\) is forced in, then \(u+2\) distinguishes \(u+1,u+d+1\) and is forced in. Iterate.

On the **core** \(T_h\) the order of the all-ones class in the transpose cokernel is \(m^h\) by [Pillar 3, §3](../astra_datg3_quiver_path_algebra_nullstellensatz_modq_allq/report.md). On the enlarged graphs the feasible probabilities need not solve the full equalizer equations. The positive integer \(B r_h\) replaces a Smith-form argument. Also \(m^h\) is a unit at every prime dividing \(q\). Large ordinary denominators and the finite-precision obstructions of [Pillar 24, §§6–8](../astra_datg24_directed_discrete_morse_and_nonarchimedean_allq/report.md) concern different invariants.

A fixed positive gap changes the problem. If \(v_q\le1-\delta\), sample \(B\) rows independently from an optimal law and use their empirical frequencies. Each column is an average of variables in \([0,q]\). For a centered variable in an interval of length \(q\), the log moment generating function has second derivative at most \(q^2/4\), the variance bound under exponential tilting obtained by centering at the interval midpoint. Integrating twice and applying the exponential Markov inequality bounds the overload probability by \(\exp(-2B\delta^2/q^2)\). A union bound shows that \(B>q^2\log(n)/(2\delta^2)\) suffices. In particular the strict family above necessarily has vanishing slack and satisfies \(1-v_q\le q\sqrt{\log n/(2(m^h-1))}\).

## 7. What can be done in a ball?

Use the [Linial LOCAL model](https://doi.org/10.1137/0221015) on the underlying undirected graph. The input is weakly connected, with distinct identifiers, known \(n,q\), local ports and arc directions. Communication is synchronous, in both directions, and messages and computation are unrestricted. A vertex must output its own exact coordinate. A common decision requires all vertices to give the correct answer. For randomized algorithms the probability of simultaneous success must be at least \(2/3\) on each labeled input. We allow public coins. A boundary convention giving initial neighbor identifiers can change the radii below by one.

**Theorem 6 (local construction and recognition).** On every feasible input there is a deterministic \(6(q-1)\)-round construction of \(p\), up to an additive round for boundary data. Common decision of tightness is possible in \(3q+O(1)\) rounds, even on inputs of unknown feasibility. Both tasks take \(\Omega(q)\) rounds in the worst case, even among strong prime \(q\)-free graphs, for decision even with the alternative \(v_q<1/2\). Thus a connected promise class admits \(O(q)\)-round normalized certificates exactly when all its members are feasible. The construction uses the promise only for an exact finite LP when the entire graph is visible.

**Proof.** The closed out-sets \(\{i\}\cup O(i)\) of centers at undirected distance at least three are disjoint. A probability uniform on \(s\) such centers gives every column load at most \(q/s\). Put \(R=3(q-1)\). At root \(x\), if there is a vertex at distance \(R\), take a geodesic to it and use the \(q\) positions at distances \(0,3,\ldots,R\). Otherwise the entire graph is visible and \(x\) solves the LP, with deterministic tie breaking. In either case the resulting valid law \(p^x\) is supported within radius \(R\). Send contributions back through those balls. Each vertex outputs \(n^{-1}\sum_x p^x_i\), valid by convexity. For the decision problem use \(q+1\) centers at radius \(3q\) to certify strictness, or solve the full LP. This argument uses no cycle hypothesis.

For the lower bound compare \(G_3\) of §6 with the directed cycle on the same \(n=3q+2\) vertices. Here the subscript denotes **depth**. The cycle has value \(m/n<1/2\) by regularity and is prime. In \(G_3\) the consecutive outer singleton slots \(3,\ldots,q-1\) have just the predecessor and successor on the outer path. Whenever \(2r+1\le q-3\), a central rooted radius-\(r\) view there is identical to a cycle view, including boundary degrees. Ports can be matched and identifiers assigned to give that view at any prescribed vertex of a fixed labeled long cycle by relabeling \(G_3\). If initial neighbor identifiers are given, shorten the radius by one. The required tight-graph output at this root is exactly \(1/m\), by uniqueness.

For decision the identical view would have to support opposite answers with probability at least \(2/3\) each. For construction let \(N_*\) count outputs equal to \(1/m\) on the long cycle. The marginal comparison gives \(\mathbb E N_*\ge2n/3\). On success at most \(m\) vertices can have that mass, and always \(N_*\le n\). Thus \(\mathbb E N_*\le(2m+n)/3\), impossible since \(n>2m\). The lower bound is asymptotic in \(q\), on examples of diameter \(\Theta(q)\). \(\square\)

**Scope of locality.** At any fixed \(q\), a lower bound diverging with \(n\) for these tasks contradicts the upper bound. If \(n\) is unknown, even directed cycles of different large orders obstruct exact deterministic normalization. For example take a labeled cycle of length \(2N\), partition its identifiers uniformly at random by permuting a fixed pool of \(2N\) labels, and compare a cycle of length \(N\) sampled without replacement from the same pool. For radius \(2r+1<N\) the views at a uniformly chosen root have the same law, whereas the expected outputs must be \(1/(2N)\) and \(1/N\). This uses an identifier universe allowing that common pool and no advice revealing order. Connectivity also matters. A vertex that sees only its component cannot in general solve the global LP by inspecting that component.

**Recognition of freeness.** In the deterministic convention “all accept on good inputs, some reject on bad inputs,” \(q\) rounds suffice by gathering short walks. For a matching lower bound take two directed cycles meeting at just their common root. Compare lengths \(q,3q+2\) with \(2q+1,2q+1\). Orders agree. For \(2r+2<q\) every bad view occurs in the good graph after relabeling. It is a segment or sees the common root with portions of its four arms, without a meeting around the short cycle. Thus no vertex can reject. In the common-decision convention recognition instead takes \(\Theta(n)\) in the worst case at fixed \(q\). Add a reverse arc on the far side of a long directed cycle. A distant vertex cannot see the digon, and flooding suffices.

**CONGEST.** The LOCAL lower bounds hold with \(O(\log n)\)-bit messages and polynomially bounded identifiers. A general deterministic upper bound is \(O(n+|E|)\). Elect the least identifier by flooding, build a breadth-first tree, gather vertex and arc records and broadcast them, then solve locally with a common ordering. For the gathering bound, compute subtree record counts and assign each subtree consecutive positions in a global list. Send the record at position \(i\) from depth \(d\) toward the root at time \(n+i-d\). Consecutive edges on its route use consecutive rounds and there is no collision on an edge. Broadcast in list order. This also avoids transmitting long rational coordinates over a single edge. The bounds do not determine general CONGEST complexity.

## 8. How much of the adjacency matrix must be read?

A query returns one ordered adjacency bit. Algorithms may adapt queries, and all probabilities below permit two-sided error at most \(1/3\). The lower bounds are worst case over labelings. A useful general observation is that if one fixed input has \(L\) distinct single-bit changes reversing a required answer, then its expected number of probes is at least \(L/3\). Couple the coins on the two inputs. Until the changed bit is queried the transcripts agree, so the query probability is at least the difference in acceptance probabilities.

**Theorem 7 (sensitivity and approximation).**

* Recognition of \(q\)-freeness on arbitrary loopless inputs costs \(\Theta(n^2)\) queries.
* Exact tightness versus strictness among strong prime \(q\)-free graphs costs \(\Omega(n^2)\) on an unbounded sequence of orders for every cutoff, with an absolute implicit constant. Reading the matrix is optimal on these orders.
* Printing any exact feasible probability on strong prime tight graphs takes \(\Omega_q(n\log n)\) bit queries on an unbounded sequence of orders at fixed \(q\).
* At fixed \(q\) a positive gap depending only on \(q\) still requires \(\Omega(n)\) probes on strong graphs. A randomized algorithm for \(v_q=1\) versus \(v_q\le1-\varepsilon\), \(0<\varepsilon\le1\), uses \(O(\min\{n^2,nq^2\log(2n)/\varepsilon^2\})\) queries. At \(n=q+1\) even gap \(1/4\) can require \(\Omega(n^2)\).

**Proof.** For freeness use a transitive tournament and insert any one reverse arc. The input domain allows digons. If an orientation promise were imposed, this experiment would be a different problem.

### A quadratic family of essential arcs

In an outer \(m\)-cycle put \(T_h\) in slots 0 and 1, \(h\ge1\), leaving all other slots single. Denote the slots by \(H_i\), the two marks by \(b_i\), and their common child size by \(l=1+hq\). Use the complete joins. Adjoin \(z_0,z_1\) with sole entrances \(b_i\to z_i\) and exits to all of \(H_{i+1}\cup H_{i+2}\), indices modulo \(m\). Delete either no arc or a single arbitrary \(u\to v\) from \(H_0\) to \(H_1\).

All graphs are strong since the children are strong and every join remains nonempty. Give \(z_i\) index \(i\). On a cycle each advance of two has its own preceding zero advance. Positive total advance is a multiple of \(m\), so the length is at least \(m\). A zero-advance cycle lies inside a child. This proves freeness.

For primality, intersect a putative module with the core. If it meets two slots it meets every slot, by the untouched-successor argument of §6, since every tail retains a successor in the next slot. No omitted vertex in slot 0 can then remain outside, as it receives from the last slot but not slot 1. None in slot 1 can remain outside, since it sends to slot 2 but not slot 0. This forces the whole core and both extra vertices. If the intersection has two members in just one slot, it contains the mark there by the nested module description. This forces \(z_i\), then slot \(i+2\) distinguishes \(z_i\) from the mark. If one core vertex occurs with \(z_i\), it has a core predecessor other than \(b_i\). Indeed inside a large slot there is an internal and an external predecessor, and for a singleton the preceding slot is either large or itself a singleton distinct from either mark. This forces another core member. The two extra vertices alone have distinct entrances. Thus all the graphs are prime.

On the intact core write \(B\) for the score matrix and \(s\) for the two-sided equalizer obtained by dividing unit mass equally between outer slots, then recursively inside them. Extend by zeros. Extra rows have score \(2q/m>1\), extra columns \(q s_{b_i}<1\). This proves tightness and forces any primal scoring at least one to vanish on the extras and bind on every core row. Its only possibility is \(s\). On deletion such a primal would also work before deletion, but \(s\) loses \(q s_v>0\) at \(u\). Hence every deletion is strict.

There is even an explicit strict dual. Let \(y=B^{-\top}e_v\), so \(\sum y_i=s_v\). Take \(t=\min_i s_i/(2(1+|y_i|))\). On the core use \(s+ty\), extending by zero. Its raw mass exceeds one, each coordinate is at least \(t\), and the only possible overload \(t\) at \(v\) is removed by the deletion. Extra loads are at most \(3q s_{b_i}/2<1\). Normalize. There are \(l^2\) sensitive arcs and \(n=2l+m\le3l\), proving the second claim.

### Printing the law

Single-arc deletion preserves every previously feasible probability, so the preceding sensitivity argument by itself says nothing about this output task. Instead relabel \(G_h\) uniformly. Its unique law has \(q\) entries at each of the first \(h-1\) masses, \(q+1\) at the last and a single zero. The number of equally likely distinct outputs is
\[
                         L=\frac{n!}{(q!)^{h-1}(q+1)!}.
\]
A deterministic binary decision tree of depth \(T\) succeeds with probability at most \(2^T/L\), since a leaf prints a single vector. Average over random coins. Success probability at least \(2/3\) requires \(T\ge\log_2(2L/3)=\Omega_q(n\log n)\). The full matrix gives an \(O(n^2)\) upper bound.

### A fixed positive gap

Instead use \(T_{h+1}\), with single large child \(T_h\). Delete the exit from any child vertex \(u\) to slot 1. Strength persists. Put
\[
 \eta=\frac{q-1}{qm+1},\qquad \delta=\eta/m,\qquad
 c=\frac{1-\delta}{m}\mathbf1-q\eta\, B^{-\top}e_0,
\]
where now \(B\) is the outer cycle score matrix. Its transpose inverse has infinity norm at most \(1/(q-1)\) by factoring out \(q\) times the cyclic permutation and summing a Neumann series. Thus \(c\ge0\), since \((1-\delta)/m-q\eta/(q-1)=2/[m^2(qm+1)]\), and \(\sum c_i=1-\eta\). Spread \(c_i\) according to the internal equalizers and add mass \(\eta\) at \(u\). The first part gives loads at most \(1-\delta-q\eta[j\in H_0]\). The damaged row has only internal entries, at most \(q\), so the final maximum is at most \(1-\delta\). This gives \(1+hq\) sensitive arcs against a fixed gap.

### Approximation by adaptive full lines

Normalize \(B=M/q\) to entries in \([0,1]\). Start row and column weights at one. At step \(t\) normalize to \(p_t,w_t\), draw \(i_t,j_t\) independently from these laws conditional on the past, and read the row and column. Multiply row weights by \(1-\gamma B_{i j_t}\) and column weights by \(1+\gamma B_{i_t j}\), with \(\gamma=\varepsilon/(24q)\). Let \(\bar p,\bar w\) be the empirical distributions of the sampled indices over \(T\) steps. Comparison of the total weight to any one final weight gives
\[
 \sum_t p_t^\top B e_{j_t}-T\min_i(B\bar w)_i\le \log(n)/\gamma+\gamma T,
 \qquad
 T\max_j(B^\top\bar p)_j-\sum_t e_{i_t}^\top B w_t\le \log(n)/\gamma+\gamma T.
\]
Indeed use \(\log(1+x)\le x\) and \(\log(1+x)\ge x-x^2\) for \(|x|\le1/2\) in the two products. The two sampled sums cancel in expectation. With \(T=\lceil\log(2n)/\gamma^2\rceil\) the expected width of the resulting bracket for \(v_q\) is at most \(4q\gamma=\varepsilon/6\). Its endpoints are known from the queried lines. Markov's inequality gives width less than \(\varepsilon/2\) with probability at least \(2/3\), enough to decide. Use the full matrix when cheaper.

### When the cutoff grows with order

Take a uniformly relabeled directed \(n\)-cycle with \(n=q+1\), versus deleting a uniformly random arc to form a directed path \(0\to\cdots\to q\) in path coordinates. The cycle is tight. On the path give each of \(0,\ldots,q-2\) mass \(1/(2q)\), the penultimate vertex zero and the sink \(m/(2q)\). Every load is at most \(m/(2q)\le3/4\). Coupling forces the expected number of distinct positive answers on the cycle to be at least \(n/3\).

Fix the algorithm's coins and remove repeated probes. For \(k=\lfloor n/6\rfloor\) and a budget \(T\), the chance of at least \(k\) hits is at most
\[
 \binom Tk\frac{(n-k-1)!}{(n-1)!}\le
               \left(\frac{\mathrm e T}{k(n-k)}\right)^k .
\]
Indeed the first \(k\) hit times determine those arcs by adaptivity. If extendible they form disjoint paths, and contracting them counts the cycles. This bound also holds after averaging coins. For sufficiently small absolute \(c>0\), \(T\le cn^2\) gives an expected hit count at most \(k+n\,o(1)<n/3\). This proves the last claim. \(\square\)

## 9. A classification by the information retained

Let \(\alpha_q\) be the supremum of \(\delta^+(D)/|D|\) over finite \(q\)-free graphs, equivalently the optimal continuum degree floor of Pillar 11. Its value is at least \(1/q\) by the tight intervals. Use the split equations in the next theorem. Additional linear cycle tests are allowed except where explicitly excluded.

**Theorem 8 (hierarchy bounds and separations).** Put \(r=\min(q,1+s/2)\) at even SoS degree \(s\ge2\). Then
\[
 \alpha_q\le\alpha_{\mathrm{SoS},s}(q)\le (r!)^{-1/(r-1)} .         \tag{16}
\]
With split equations alone the lower bound also reaches \(\max(\alpha_q,1/s)\), so the order is \(\Theta(1/\min(q,s))\) with absolute constants. For \(N\ge2,\ k\ge N(N-1),\ s\ge2k\),
\[
 \alpha_q\le\alpha_{\mathrm{SoS},s}(q)\le\alpha_{\mathrm{SA},k}(q)
 \le \frac{N}{N-1}\alpha_q+\sqrt{\frac{\log(2N)}{2(N-1)}}.          \tag{17}
\]
In particular both hierarchies converge to the same unknown extremal number. The separate obstructions in the table below hold with their stated quantifiers.

| Restricted task | Witness or test | Exact consequence |
|---|---|---|
| Output a normalized dual from a bounded view | \(G_3\) and a long cycle | Radius \(\Omega(q)\) as the cutoff grows, radius \(O(q)\) on every feasible connected class |
| Bound the grid or force sparse global laws | \(G_h,G_h'\) | Least grid \(m^h\), at least \(qh+1\) positive rows even with strict slack |
| Infer fractional rooted packing from bounded demands | A rim of length \(L\) | All \(b<L\) pass, yet \(\nu=q-1/L\) |
| Recognize equality by traces or principal spectra | \(G_2\) and its transpose, subscript denoting depth | All labeled principal spectra agree, values differ |
| Certify a sharp floor with a fixed sample or proof degree for all cutoffs | Interval samples, (4), (8) | Supercritical feasible tests in the ranges proved above and below |
| Attain the continuum maximum at bounded rank | Rank separation of Pillar 11 | At rank \(R\) the shortfall is at least \(1/\sum_{j=1}^R q^j\) |

**Proof of the hierarchy bounds.** Every actual finite density supplies a lower bound in the limit by taking arbitrarily large equal independent blow-ups. With split equations alone and \(s<q\), \(I(sd+1,d)\) satisfies all visible axioms, and \(d\to\infty\) gives the additional term.

For (16) take the monomials of all directed Hamilton paths on a fixed \(r\)-set. Two distinct orders prescribe incompatible precedence relations. Their union contains a directed cycle on at most \(r\) vertices. Consequently their products have moment zero by the split equations, since their degrees are at most \(2r-2\). Their individual squares reduce to themselves. The square of one minus the sum of these monomials shows that the sum of their moments is at most one. On the other hand sum the moments over all walks of length \(r-1\) on the full label set. Starting with \(n\), each extension multiplies the sum by at least \(d\), by localizing at the square of the preceding path monomial, of degree at most \(2r-4\) before the degree factor. Walks with a repeated vertex vanish. Hence
\[
                      n d^{r-1}\le\binom nr .
\]
This implies (16). For the order estimate use \(\log(r!)\ge\int_1^r\log x\,dx\). This argument uses orthogonality of path monomials. Pairwise incompatible local events alone would not justify adding all their probabilities in an arbitrary SA truncation.

For (17), a cylinder of width \(k\) is its own square modulo Booleanity. The same squaring for inequality multipliers and the split equations give the SoS-to-SA implication. Apply (2) to a maximizing law and take the full induced distribution on \(N\) labels. Every cyclic prescription of prohibited length has probability zero. Expose the outgoing star of one root an arc at a time. Each conditional success probability is at least \(b=\alpha_{\mathrm{SA},k}(q)\), since the next head is fresh. Coupling with successive independent uniforms shows that its degree stochastically dominates a \(\mathrm{Bin}(N-1,b)\) variable. The exponential estimate of §6, applied to lower tails with unit range, and a union bound give a realization whose minimum degree is at least
\[
             (N-1)b-\sqrt{(N-1)\log(2N)/2}.
\]
Compare with \(N\alpha_q\). This proves (17). The argument also identifies the quantifier in a fixed-degree obstruction. The limit in degree cannot have a positive gap from \(\alpha_q\).

**Rooted and global grids.** In a sinkless graph with root \(v\), take as centers all vertices reached in \(0,\ldots,q-1\) steps. Price heads by nonnegative integers, making the total price on each center's out-set at least \(b\). The minimum total is \(\tau_b(v)\). The unit-demand fractional minimum \(\nu_v\) equals the maximum mass on centers with each head load at most one. Use [Pillar 9, Theorem 9.4](../astra_datg9_directed_sheaves_and_gammoids_allq/report.md) with a prefix of \(q-2\) arcs, all exits to a directed \(L\)-cycle, a common exit from that cycle, and a return path of length \(q\) to the root. For \(L\ge q+1\) its exact values are
\[
                  \tau_b=qb-\lfloor b/L\rfloor,\qquad \nu=q-1/L .
\]
Thus testing every demand up to any preassigned bound can miss rooted failure. This is consistent with the low-demand results of [Pillar 22, §§2–4](../astra_datg22_multicover_trace_hypergraphs_and_minimal_rigidity_allq/report.md). Conversely, on \(I(qd+1,d)\) the \(q\) centers at offsets \(0,d,\ldots,(q-1)d\) have disjoint out-sets missing the root. Integral rooted packings exist everywhere while the global denominator \(qd+1\) diverges. In particular denominators of global laws give no direct lower bound on the multipliers of a rooted covering proof.

**Spectral equality.** Use \(G_2\) at any cutoff. Reversal preserves strength, primality and freeness, and transposes every labeled principal submatrix. To give a strict dual on the reverse we need a vector \(a\ge0\) of mass greater than one with \(M_{G_2}a\le\mathbf1\). Set \(\theta=1/(2q^2m)\) and take
\[
 a_z=1/m+q\theta,\quad a_{u_{22}}=1/m,\quad
 a_{u_{1i}}=1/m-\theta\quad(2\le i\le q),
\]
with all other entries zero. Its mass is \(1+\theta\). The extra row scores one. The first outer singleton has score at most \(q/m\), the intermediate outer scores are at most one and the last scores \(1-\theta\). Inside the child the first outer singleton has zero mass as a target. The mark \(b\) sees \(z\) and misses the second inner singleton, so its score is \(q/m+q^2\theta<1\). Every other inner row scores at most \(q/m\). Normalize to get \(v_q(G_2^\top)\le1/(1+\theta)<1\). For a simpler comparison, the two orientations of a star with \(q\) leaves are square-zero and have values 1 toward the center and \(1/q\) away from it, by using the center or the uniform law on leaves on both sides. The prime example avoids the zero spectrum and reducibility of the star. These pairs obstruct recovery of sharpness. Both members still satisfy a common upper bound of one.

**Flags and rank.** Use the horizon-\(k\) tests of [Pillar 31, §7](../astra_datg31_directed_stability_supersaturation_flag_limits_allq/report.md), with both fresh-degree equations and positive semidefinite matrices of pairs of flags sharing roots and using disjoint private sets on at most \(k\) labels. For \(2\le k<q\) sample independently with replacement from \(I(2k+1,2)\), making coincidences gaps. A forbidden pattern on these labels would lift to a closed walk of length at most \(k\), impossible. Both fresh degrees are \(2/(2k+1)>1/q\). Conditional on root images, two private samples are independent. The joint flag matrix is a positive mixture of outer squares including the indicator of the root type. This is a finite rational witness. A \(k\)-vertex horizon, \(k\) arc literals and polynomial degree \(k\) refer to distinct tests.

For the rank row, let \(\beta_R\) be the maximum of \(\min_i(A_Dp)_i\) over \(q\)-free graphs of order at most \(R\) and probabilities \(p\). [Pillar 11, Theorems 6 and 8](../astra_datg11_directed_flag_algebras_limits_and_digraphons_allq/report.md) identify this with the optimal floor at operator rank at most \(R\), give the stated quantitative shortfall and supply a binary regular maximizer \(U_0\) with atomless profiles. In particular \(\beta_{q+1}=1/(q+1)\), already beaten by the step kernel of \(I(2q+1,2)\). For an explicit finite separation at arbitrary \(R\), enumerate the finitely many base LPs defining \(\beta_R\). Choose a rational optimal vertex of one of these LPs with value \(b=\beta_R\) and discard zero masses. Replace each slot of the positive optimizer by an equal-cell step copy of \(I(q+1,1)\) within that slot. The floor is at least \(b+\min_i p_i/(q+1)>b\) by substitution. This separates each bounded rank by a finite rational example, with the stronger uniform gap as cited above. \(\square\)

### Relation to the remaining CH problem

The table classifies restrictions on data and outputs. The following implications prevent several broader readings.

* By [Pillar 18, Theorem 7.2](../astra_datg18_directed_expanders_mixing_cutoff_allq/report.md), a strict violation would persist on strong prime examples with second stationary singular value tending to zero, conductance tending to \(1/2\), and vanishing worst-start chi-square error after \(\max(q,2q-4)+3\) uniform-walk steps. A positive fixed mixing allowance as a sufficient condition would already solve the unrestricted problem. This is a conditional equivalence, distinct from the unconditional cospectral pair.
* [Pillar 15, Theorem 5](../astra_datg15_operadic_substitution_and_grand_allq_unification/report.md) reduces a hypothetical global failure, minimizing order then arcs, to a prime, two-sided irregular obstruction with every pair generating the full graph by short walks. The examples of §6 retain proper blocks closed under short walks. Indeed an excursion leaving a continuing block must make a full lap at that node or an ancestor, counting the extra exit of advance two together with its preceding entrance. The examples therefore establish high cost for certification in the prime class, without establishing the same cost in the minimal-failure class.
* [Pillar 19, Theorem 16](../astra_datg19_polyhedral_tropical_ehrhart_lorentzian_allq/report.md) requires simultaneous signed complementary-minor tests on both sides of an induced-minimal failure. For a fixed deleted label a single probability must work across all the remaining columns. Separate scalar sign tests lose this joint requirement. On positive equalizers \(x=M^{-1}\mathbf1,\ y=M^{-\top}\mathbf1\), the reciprocal diagonal \(E_{ii}=\rho\min_j x_j/x_i\) with calibrated scale has the exact unit test of [Pillar 23, §5](../astra_datg23_one_protected_maximum_and_bilateral_coupling_allq/report.md), equivalent to \(\sum x_i\ge1\). Its §2 defeats the prescribed \(1/n\) protection at a maximum. These statements depend on their positivity hypotheses. The enlarged tight graphs in §6 have a zero in their optimal law.

In particular, neither short proofs on a fixed mask nor long denominators identify the proof degree of choosing a mask. A LOCAL construction with unlimited local computation does not give a bounded-degree polynomial proof of feasibility. No lower bound here rules out all discharging, all spectral inequalities, or all algebraic implementations of a named combinatorial argument. Such claims need formal proof systems and translations preserving the resource being bounded.

## 10. Reproduction and scope

The [standalone verifier](verify_astra_datg37.py) uses Python integers and rational fractions for all mathematical decisions. Run it from the repository root.

~~~bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg37_proof_complexity_sos_certification_barriers_allq/verify_astra_datg37.py
~~~

The direct run exited 0 with peak RSS 55,944 KiB. A separate GNU time run recorded 3.56 seconds, 55,604 KiB peak RSS, exit 0 and zero bytes on standard error. The directory contained no Python cache. Timing and RSS describe these runs only.

| Check | What the computation verifies |
|---|---|
| SA | 217,203 cylinders and 307,644 cycle lifts, bridge factors, the numerical inequalities in both parameter ranges, and the grouped incompatibility construction. The large inconsistent example checks parameters for Shen's theorem arithmetically, without enumerating its graph space. |
| SoS | Fair orientation matrices, the negative square of §4, orbit Gram matrices, quadrature localizers, and order-law matrices from exact permutation probabilities. At \(n=7,d=1\) the degree-four moment matrix and degree localizer have sizes 232 and 22 and ranks 197 and 21. Reverse comparisons are eliminated by \(A_{ji}=1-A_{ij}\) on this law. |
| Proof identities | Coefficient comparisons in the ordinary polynomial ring, including the Boolean errors in (3) and (10), the maximum branch (11), mask and preordering identities, branching path marginals, circular crossings, and the walk expansion for Nullstellensatz. |
| Probability certificates | Exact Gaussian elimination on both sides of the unsplit core, strong connectivity, freeness and pair closures for primality on 26 enlarged graphs, coefficientwise checks of (14) and (15), a strict rational perturbation for split bottoms and direct small-grid enumeration through the optimum. |
| Locality and queries | Rooted directed tree views with boundary degrees, geodesic averaging including the full-graph alternative, common-root cycles, fixed-gap duals and 134 separate arc deletions preserving strength and primality. |
| Separating examples | Transpose packings, square-zero stars, rim prices and packings, cycle powers, finite step substitutions, flag Gram matrices, and incompatible Hamilton paths. |

For the positive semidefinite tests the code clears a common denominator and updates the upper triangle by fraction-free Schur complements. A zero diagonal requires a zero residual row. A nonzero pivot must be positive, and each division by the preceding pivot must be exact. The number of positive pivots gives rank. The grid enumeration discards a partial vector only when a nonnegative load would exceed its capacity. The module check starts with each pair and adjoins every outside vertex distinguishing two members, which every containing module must include.

The computations are finite audits of the proofs. They do not perform general real quantifier elimination, approximate a continuum extremizer, or verify a Lean development. In particular the algebraic procedure in §2 leaves open simpler formulas for higher-order optimal densities. The sharp correction exponent in §3 and quadrature threshold in §4 are restricted to their respective witnesses. No unbounded-in-\(n\) proof-degree lower bound at a fixed cutoff follows here. Determining the worst possible certificate bit length up to constant factors on all feasible graphs, and closing the general CONGEST and fixed-gap query bounds, also remain open in this treatment.
