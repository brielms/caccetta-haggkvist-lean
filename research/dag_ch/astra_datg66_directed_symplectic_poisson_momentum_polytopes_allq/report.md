# The symplectic geometry of directed return exclusion

## DATG 66 · Alternating forms, Hamiltonian volumes and the weighted Caccetta–Häggkvist game

### Abstract

An alternating form pairs vertex coordinates, while nonnegative action coordinates count arc traversals. We compute the radical and all principal Pfaffians under substitution. On a tight interval the integral alternating form has only unit nonzero elementary divisors, yet a tower of such intervals can acquire large divisors. We derive the diagonal orbital measure, quiver reduction volumes and cycle occupation moments, including formulas at singular parameters. Three finite capacity problems on cycle space have one common value, with an exact substitution rule. Rotation indices bound the weighted game from both sides.

We give two sufficient tests for the weighted inequality. One uses a signed primitive Casimir, the other uses squared symplectic volumes and two moments of a projective Hamiltonian. We determine their equality cases and give strong prime separations from three earlier tests. Finally, reversing the arrows at one vertex of a strong prime graph can preserve the integral alternating space and orbital measure while changing equality to strict slack. This yields a sharp recovery threshold for marked vertex lines.

## 1. The game and the information retained

Throughout, \(q\) is any integer at least two, \(g=q+1\), and \(D=(V,E)\) is finite, nonempty, simple and without positive closed walks of length at most \(q\). This is \(\mathrm{QFree}(q)\). A shortest closed subwalk is a simple cycle, so it suffices to exclude such cycles. There are no loops or opposite pairs. Use tail rows, \(n=|V|\), \(O(i)=\{j:i\to j\}\), \(I(i)=\{j:j\to i\}\), and write
\[
 S=A-A^t,\qquad A=(|S|+S)/2,\qquad M=I+qA,\qquad
 \Delta=\{x\ge0:\mathbf1^tx=1\}.                                      \tag{1}
\]
Absolute values of matrices are entrywise. The value is
\[
 v=v_q(D)=\max_{w\in\Delta}\min_i(Mw)_i
           =\min_{p\in\Delta}\max_j(M^tp)_j.                         \tag{2}
\]
Indeed, if \(t\) exceeds the first optimum, separate the compact convex set \(M\Delta\) from \(t\mathbf1+\mathbb R_{\ge0}^V\). The separator on the latter side must be nonnegative. Normalize its sum to one and let \(t\) decrease to the optimum. The reverse inequality follows by pairing. We call \(p\) the row law. At \(w=\mathbf1/n\), the bound \(v\le1\) gives \(n\ge q\delta^++1\), the literal conclusion.

Write \(B[H_i]\) for substitution, retaining internal arcs and making every base arrow a complete join. A closed walk crossing children compresses to a positive closed base walk by deleting stationary steps. A base cycle lifts on representatives. This proves closure and the minimum rule for girth, including infinity. The interval \(I(qd+1,d)\), \(d\ge1\), has steps \(1,\ldots,d\) modulo \(qd+1\). Its freeness follows by summing steps, and both uniform laws give value one. A module is a set seen identically by each outside vertex in both directions. A graph is prime if it has no proper module of size at least two.

**Relation to earlier work.** We use the substitution of [Pillar 15, §1](../astra_datg15_operadic_substitution_and_grand_allq_unification/report.md) and the sign convention of [Pillar 61, §2](../astra_datg61_directed_cluster_scattering_positive_geom_allq/report.md). Our comparisons in §8 concern the rooted forest test of [Pillar 19, Theorem 19](../astra_datg19_polyhedral_tropical_ehrhart_lorentzian_allq/report.md), the scaling lower bound of [Pillar 28, (16)](../astra_datg28_directed_optimal_transport_sinkhorn_schrodinger_allq/report.md) and the diagonal and forward-ball criteria of [Pillar 46, Theorems 4–5](../astra_datg46_kippenhahn_numerical_ranges_crouzeix_allq/report.md). No sufficient test could separate from the exact formulation (2). The distinction between an unmarked orbit and the labelled arc action is essential throughout.

## 2. Poisson spaces and substitution

### 2.1. Realizations and leaves

**Proposition 1.** In canonical coordinates \((x,p)\) on \(T^*\mathbb R^V\), put \(y=p+Sx/2\). In coordinates \((x,y)\) the bracket and symplectic form have matrices
\[
 P=\begin{pmatrix}0&I\\-I&S\end{pmatrix},\qquad
 \Omega=-P^{-1}=\begin{pmatrix}-S&I\\-I&0\end{pmatrix}.
 \qquad
 \{z_i,z_j\}=S_{ij}z_i z_j,\quad z_i=\exp y_i.                       \tag{3}
\]
The cotangent realization has rank \(2n\) and only constant Casimirs. The positive \(z\)-space has rank \(r=\operatorname{rank} S\), with leaves
\(\log z_0+\operatorname{im} S\) in logarithmic coordinates. Its complete Casimir coordinates are \(z^u\) for any lattice basis of
\(K_{\mathbb Z}=\ker S\cap\mathbb Z^V\). The lattice has rank \(n-r\).

**Proof.** With \(\{x_i,p_j\}=\delta_{ij}\), direct differentiation gives (3). Jacobi for the constant bracket follows by cancelling mixed partials, and exponentiation transports it. A Hamiltonian field in logarithmic coordinates is \(S\nabla H\), using \(\dot f=\{f,H\}\). Linear Hamiltonians realize every vector of its image. That image is \((\ker S)^\perp\), giving the leaves and all smooth Casimirs by projection. Rational elimination and clearing denominators span the real kernel by integral vectors. The integral kernel is saturated since the target lattice is torsion free. The leaf form on vectors \(Sa,Sb\) is \(a^t S b\), independent of lifts and nondegenerate on the quotient. For \(H=\sum z_i\), the equations are \(\dot z_i=z_i(Sz)_i\). Their sum vanishes by antisymmetry, and positivity persists for finite time by bounded logarithmic velocities on each fixed-mass simplex. On a coordinate face use its positive support and the corresponding principal matrix. \(\square\)

Let \(\partial e_{ij}=e_j-e_i\), let \(c\) be the number of weak components and \(F=\ker\partial\). The arc analogue uses angles modulo \(2\pi\) and real actions with form \(\sum_e dI_e\wedge d\theta_e\). The vertex group translates angles by \(\partial^t\phi\). We use \(\iota_{\xi^\#}\omega=-d\langle\mu,\xi\rangle\) for group generators, so \(\mu=\partial I\). This is the negative of the field convention for a bracket Hamiltonian in (3). At zero, quotienting the angles gives
\[
 F\times\big(F^*/2\pi F_{\mathbb Z}^*\big),\qquad
 b=\dim F=|E|-n+c,\qquad \operatorname{rank}\omega=2b .             \tag{4}
\]
Here \(F_{\mathbb Z}^*\) is the dual lattice to integral flows. A spanning forest gives one fundamental signed cycle per remaining edge, an integral basis by eliminating those edges and peeling forest leaves. This proves the dimension and dual angle assertion. In these coordinates the form is canonical. Before fixing divergence, on the gauge quotient the \(n-c\) independent divergences are precisely the Casimirs, as a basis adapted to \(F\) splits off the free angle pairs. On the nonnegative circulation cone retain only arcs on directed cycles. Indeed, follow positive edges to a repeated vertex, subtract the minimum on that cycle and repeat. At most \(|E|\) subtractions are needed. Conversely the sum of all directed cycles is positive on the retained arcs. Formula (4) on that subgraph gives the dimension on its positive stratum. The same argument works for each attainable support.

### 2.2. A radical recursion including singular children

**Theorem 2.** Write \(S_i=S_{H_i}\), \(K_i=\ker S_i\), \(k_i=\dim K_i\), and \(m_i(x)=\mathbf1^tx\) on child \(i\). Set \(U=\{i:m_i|_{K_i}\ne0\}\). For \(X=B[H_i]\),
\[
 \begin{aligned}
 \operatorname{rank} S_X&=\sum_i\operatorname{rank}S_i+
                                      \operatorname{rank}S_B[U],\\
 \dim\ker S_X&=\sum_i(k_i-[i\in U])+\dim\ker S_B[U].
 \end{aligned}                 \tag{5}
\]
The mass functional on the new radical is nonzero exactly when the sum functional on \(\ker S_B[U]\) is nonzero.

**Proof.** The equations for a radical vector are \(S_i x_i=-\mathbf1(S_B m)_i\), \(m_i=m_i(x_i)\). On \(U\), pairing with the radical forces \((S_Bm)_i=0\). Choose \(a_i\in K_i\) of mass one. Off \(U\), \(\mathbf1\) is in the image, so choose \(S_i b_i=\mathbf1\). Then \(m_i(b_i)=b_i^t S_i b_i=0\), and all solutions in this block have mass zero. Extend \(m_U\in\ker S_B[U]\) by zero. All solutions, without redundancy, are
\[
 x_i=
 \begin{cases}
   m_i a_i+u_i,\quad u_i\in K_i\cap\ker m_i,&i\in U,\\
   -(S_Bm)_i b_i+u_i,\quad u_i\in K_i,&i\notin U.
 \end{cases}                                                        \tag{6}
\]
Their total mass is \(\sum_{i\in U}m_i\). Counting proves (5). For the integral lattice impose integrality of these coordinates, since fractional choices of \(a_i,b_i\) need not split the lattice. \(\square\)

### 2.3. Pfaffians and integral Darboux coordinates

Order by child, then by vertex. Define the Pfaffian by the top coefficient of \(\omega^j/j!\) for an alternating form on \(2j\) axes, with empty value one. For a subset \(T_i\) write \(P_i(T_i)=\operatorname{Pf} S_i[T_i]\) when even, and when odd put
\[
 L_i(T_i)=\sum_{a=1}^{|T_i|}(-1)^{a-1}
                   \operatorname{Pf} S_i[T_i\setminus\{t_a\}].                 \tag{6a}
\]
**Theorem 3.** For every even \(T=\coprod T_i\), with \(J=\{i:|T_i|\text{ odd}\}\),
\[
 \operatorname{Pf} S_X[T]
  =\operatorname{Pf} S_B[J]\prod_{i\notin J}P_i(T_i)
                                  \prod_{i\in J} L_i(T_i).           \tag{7}
\]
If \(G_j\) is the nonnegative gcd of all absolute order-\(2j\) principal Pfaffians, \(G_0=1\), then the largest \(j\) with \(G_j\ne0\) is \(r/2\). The integral Darboux blocks have upper entries \(G_j/G_{j-1}\) up to that index.

**Proof.** The cross form is \(\sum_{i<j}S_{B,ij}\ell_i\wedge\ell_j\) with \(\ell_i\) the sum of coordinate covectors of \(T_i\). In its exterior exponential a child contributes at most one \(\ell_i\). Exactly the odd children must do so. Internal two-forms commute past all factors, giving (7), including the signs of insertion.

For the integral statement choose the smallest positive entry attainable by unimodular changes of basis and put it in positions \(1,2\). Division with remainder using either pivot vector shows that it divides every entry incident to the pair. Clear those entries by integral additions. If it fails to divide a remaining entry, adding that row's basis vector to the first pivot makes the offending entry incident while preserving the pivot, a contradiction. Iterate on the remainder. This gives blocks with successive divisibility and a zero block. The coefficients of the divided exterior powers change by invertible integral matrices, hence their gcd is invariant. In the block basis it is the product of the first \(j\) pivots. This proves all assertions and also \(\det S[T]=\operatorname{Pf}(S[T])^2\) in even dimension. \(\square\)

**Theorem 4 (tight intervals and towers).** On \(I(n,d)\), \(n=qd+1\), put \(k=\gcd(n,d+1)=\gcd(q-1,d+1)\). The radical consists of the \(k\)-periodic vectors, the rank is \(n-k\), and all nonzero integral Darboux entries are one. A maximal principal Pfaffian has absolute value one if its omitted vertices represent every residue modulo \(k\) once, and zero otherwise.

**Proof.** For a cyclic shift eigenvalue \(z\), the skew symbol is
\[
 s(z)=\sum_{a=1}^d(z^a-z^{-a})
      =z^{-d}(1+z+\cdots+z^{d-1})(z^{d+1}-1).                       \tag{8}
\]
On the \(n\)-th roots it vanishes precisely at the \(k\)-th roots since \(\gcd(n,d)=1\). This gives the radical by Fourier expansion. Over any prime field, the first parenthesis can share with \(z^n-1\) only the root 1. There it equals \(d\). If the prime divides \(d\), then \(z^n-1\) is separable at 1 and the second factor already contains that root. Thus in all characteristics the gcd of the full symbol after clearing \(z^d\) with \(z^n-1\) is \(z^k-1\), by the Euclidean algorithm for differences of powers. Multiplication modulo a monic polynomial has kernel dimension equal to that gcd degree, by cancelling the gcd in the divisibility condition. No prime can divide a nonzero Darboux entry by Theorem 3. Finally the complementary coordinates of the top nonzero divided power are proportional, with the complementary orientation signs, to the minors of a radical basis. Indeed in a basis adapted to the kernel the top form is a volume on the quotient, and contraction into ambient volume by the wedge of a radical basis gives that same line. Residue indicators have minors zero or signed one with gcd one. The established gcd of the Pfaffians fixes the absolute factor. \(\square\)

Every interval node passes a nonzero mass functional up the tree. For an interval tower with singleton leaves the nullity is \(1+\sum_{\rm nodes}(k-1)\), by induction. If the base and every child have nullity one and are tight intervals, deleting a vertex of child \(i\) gives absolute Pfaffian \(\prod_{j\ne i}|H_j|\). Indeed the signed maximal minors in each odd child are a constant unit vector up to overall sign by the preceding proof. Formula (7) now applies. Thus repeating a child size can create integral divisors. Equations (5)–(7), applied also to subsets, give rank strata, lattice divisors and coordinate Darboux charts on arbitrary prime substitution trees. A nonzero maximal principal minor supplies a symplectic complement to the radical. Pivot elimination on that minor gives its real Darboux coordinates.

## 3. The orbit of the skew form

Identify the dual of the unitary Lie algebra with Hermitian matrices by pairing \(L\) with \(iX\) as \(\operatorname{tr}(LX)\). The corresponding skew-Hermitian representative of \(iS\) under multiplication by \(-i\) is \(S\). Write \(\lambda_1\ge\cdots\ge\lambda_n\) for the eigenvalues of \(iS\) with multiplicities, and \(N=\#\{i<j:\lambda_i>\lambda_j\}\).

### 3.1. Boundary and spectrum

**Theorem 5.** On the conjugacy orbit of \(iS\) the symplectic form and diagonal torus momentum are
\[
 \omega_L([iX,L],[iY,L])=-i\operatorname{tr} L[X,Y],
 \qquad \mu_D(L)=\operatorname{diag}L.                               \tag{9}
\]
The orbit has real dimension \(2N\). The momentum image is exactly
\[
 \sum_i x_i=0,\qquad
 \sum_{i\in U} x_i\le\sum_{j=1}^{|U|}\lambda_j
                \quad(\varnothing\ne U\subsetneq V).                \tag{10}
\]
It is the convex hull of all permutations of \(\lambda\). A supporting equality for \(U\) holds precisely when that coordinate subspace contains all eigenspaces strictly above the cutoff \(\lambda_{|U|}\) and lies in their sum with the cutoff space. For the full unitary group the image in the positive chamber is the single ordered spectrum.

**Proof.** Cyclicity of trace makes (9) independent of representatives, and vanishing against all \(Y\) implies \([X,L]=0\). Differentiation gives the generator convention of §2. To check closedness, pull back by \(U\mapsto U(iS)U^*\). The pullback is invariant under left translations and on Lie algebra elements \(a,b\) equals \(i\operatorname{tr}((iS)[a,b])\). Its exterior derivative on left invariant triples is zero by Jacobi. Local charts are given by exponentiating off-block skew-Hermitian directions, as follows from the inverse function theorem applied to the product with the block stabilizer. In a diagonal basis there is one complex direction \(L_{ji}\) per unequal pair \(i<j\), with form \(2\,d\Re L_{ji}\wedge d\Im L_{ji}/(\lambda_i-\lambda_j)\) at that point. This also proves the dimension.

Trace against a coordinate projection of rank \(a\) weights the eigenvalues by numbers in \([0,1]\) summing to \(a\). Filling the largest first proves necessity and the equality statement. Conversely sort \(x\) decreasingly. Unless \(\lambda\) is constant, choose \(j<n\) with \(\lambda_j\ge x_1\ge\lambda_{j+1}\). Rotate those two eigenvectors to give expectation \(x_1\) on a first unit vector. The compression on its orthogonal complement has spectrum obtained by replacing the two entries by \(\lambda_j+\lambda_{j+1}-x_1\). For partial sums of length \(a<j\), the remaining \(x\)'s are bounded above by \(x_1\le\lambda_j\). For \(a\ge j\), use the old inequality of length \(a+1\) and subtract \(x_1\). Induct on dimension, the constant case being forced by the bounds. Finally every linear functional, sorted by decreasing coefficient, is a constant times the total plus a nonnegative sum of prefix sums. Its maximum is attained on the matching permutation, proving the hull assertion by separation. \(\square\)

Here is a spectral evaluation on every tree, including nongeneric spectra. Put \(\mathrm i=\sqrt{-1}\). For child \(j\) use \(f_j(t)=\det(tI-\mathrm i S_j)\), \(c_j(t)=\mathbf1^t(tI-\mathrm i S_j)^{-1}\mathbf1\) and \(C=\operatorname{diag}(c_j)\). Then
\[
 f_X=\prod_j f_j\,\det(I-C\,\mathrm i S_B),\qquad
 c_X=\mathbf1^t(I-C\,\mathrm i S_B)^{-1} C\mathbf1 .                 \tag{11}
\]
For the first formula factor out the diagonal resolvents and use \(\det(I-UV)=\det(I-VU)\), obtained by eliminating either corner of the block matrix with identity diagonal and off-blocks \(U,V\). For the second, solve the resolvent equation on the all-ones input and take child totals. These are rational identities, so apparent poles cancel in the polynomial. On an interval the multiset is \(\{\mathrm i s(z):z^n=1\}\) and \(c=n/t\) by (8). Equivalently (7) gives
\(f_X(t)=\sum_j(-1)^j t^{n-2j}\sum_{|T|=2j}\operatorname{Pf}(S_X[T])^2\)
by determinant expansion.

### 3.2. Localization with multiplicities

We use normalized Liouville volume \(\omega^a/((2\pi)^a a!)\) in real dimension \(2a\). Its momentum pushforward is the Duistermaat–Heckman (DH) measure. The method follows the classical [Duistermaat–Heckman calculation](https://geodesic.mathdoc.fr/item/IM_1982__69_142953/) and [Atiyah–Bott equivariant integration](https://www.math.stonybrook.edu/~mmovshev/MAT570Spring2008/BOOKS/atiyahbott_moment.pdf). We give the isolated-point argument to specify all constants and signs.

**Lemma 6 (Berline–Vergne formula in the required case).** Suppose a torus acts on a compact symplectic manifold without boundary. Let \(Y=\xi^\#\), \(H=\langle\mu,\xi\rangle\), and suppose all zeros of the vector field are isolated with nonzero signed rotation speeds \(w_{pj}\) in symplectically oriented complex planes. Then
\[
 \int e^H\,\frac{\omega^a}{(2\pi)^a a!}
       =\sum_p\frac{e^{H(p)}}{\prod_{j=1}^a(-w_{pj})}.               \tag{12}
\]
**Proof.** Average a metric over the torus and put \(\alpha=Y^\flat\), \(d_Y=d+\iota_Y\). Then \(d_Y(\omega+H)=0\) and \(d_Y^2\alpha=\mathcal L_Y\alpha=0\). The top integral of \(\exp(\omega+H-t d_Y\alpha)\) is constant in \(t\), since the derivative is the top part of \(-d_Y(\alpha\exp(\cdots))\) and Stokes applies. Off small zero neighborhoods the factor \(\exp(-t|Y|^2)\) dominates the polynomial in \(t\). In invariant exponential coordinates at a zero use orthonormal oriented rotation planes, choosing the metric compatible with the form there. Such inner products can be chosen at the finitely many fixed points by taking invariant symplectic planes, extending locally and averaging. In one plane \(Y=w(-y,x)\) to first order, \(d\alpha=2w\,dx\wedge dy\) at the origin. Rescale all coordinates by \(t^{-1/2}\). The ordinary two-form term tends to zero, while each plane contributes
\((2\pi)^{-1}\int_{\mathbb R^2}-2w e^{-w^2|u|^2}\,du=-1/w\).
Dominated convergence follows from \(|Y|\ge c|u|\) locally before rescaling, with bounded rescaled form coefficients. The remaining scalar tends to \(e^{H(p)}\). This proves (12). \(\square\)

**Corollary 7.** For distinct \(\xi_i\), summing over distinct assignments \(\nu\) of the spectrum to coordinates gives
\[
 \mathcal L_D(\xi)=
 \sum_{\nu}\frac{\exp(\xi\cdot\nu)}
                     {\prod_{\nu_i>\nu_j}(\xi_i-\xi_j)},\qquad
 \operatorname{Vol}(\mathcal O_D)=
 \frac{1}{N!}\sum_\nu\frac{(\xi\cdot\nu)^N}
                          {\prod_{\nu_i>\nu_j}(\xi_i-\xi_j)}.       \tag{13}
\]
Indeed commuting with a simple diagonal forces diagonal \(L\). The tangent entry \(L_{ji}\) for \(\nu_i>\nu_j\) rotates at \(\xi_j-\xi_i\) by (9). Apply (12), then extract the constant term after replacing \(\xi\) by \(t\xi\). The volume expression is a homogeneous polynomial on each fixed multiplicity pattern. All directional moments follow by taking higher coefficients. Compact support makes them determining, for example by uniform polynomial approximation on a containing box. Coincident test coordinates are evaluated by continuity of the integral. Equations (8), (11) and (13) evaluate the orbit volumes on intervals and every substitution without any simple-spectrum assumption.

## 4. Arc and cycle momenta

### 4.1. A projective formula and quiver reduction

For a nonempty list of integral weights \(b_1,\ldots,b_l\) use the complex coordinates with \(I_j=|z_j|^2/2\) and standard area form. Reduce by the common phase at \(\sum I_j=T>0\), obtaining projective space. On the dense chart \(I_j>0\) fix the last angle as zero. The form is the sum of \(dI_j\wedge d(\theta_j-\theta_l)\) for \(j<l\). Thus the momentum is \(\sum b_j I_j\), with image \(T\operatorname{conv}\{b_j\}\). Its supporting face for \(\xi\) consists of mixtures of the maximizing weights. The normalized volume projects from ordinary coordinate volume on the simplex, since the omitted coordinate hyperplanes have lower dimension. Put \(h_j=\xi\cdot b_j\), and let \(h^{\rm comp}_k(h)=\sum_{|\alpha|=k}\prod h_j^{\alpha_j}\). Then
\[
 \int e^{\xi\cdot\mu}\,dV
 =\sum_j\frac{e^{Th_j}}{\prod_{a\ne j}(h_j-h_a)}
 =\sum_{k\ge0}\frac{T^{l-1+k}h^{\rm comp}_k(h)}{(l-1+k)!}.           \tag{14}
\]
Indeed the fixed axes for distinct speeds have relative tangent speeds \(h_a-h_j\), giving the first equality by (12). Independent diagonal speeds may be used before restricting to the weight torus. For the second equality integrate monomials on the simplex. Successive one-variable integrations give \(T^{l-1+|\alpha|}\prod\alpha_j!/(l-1+|\alpha|)!\), by integration by parts for the beta integral. The series therefore covers repeated weights exactly.

Take \(b_e=\partial e\) on arcs if \(E\ne\varnothing\). At divergence \(a\), the residual toric momentum polytope is
\[
 P(a,T)=\{u\ge0:\partial u=a,\ \mathbf1^tu=T\},\qquad
 P(0,T)=T\operatorname{conv}\{\mathbf1_C^{E}/|C|: C\text{ simple directed cycle}\}.
                                                                         \tag{15}
\]
Here a hull of no points is empty. The first assertion follows from polar coordinates, quotienting by the vertex phases and common phase. The second follows from the flow decomposition in §2. Every listed cycle gives a vertex since the circulation restricted to its support is forced up to scale. At a general support \(J\), form \(L_J\) with columns \((1,\partial e)\) for \(e\in J\). If all these coordinates can be simultaneously positive and the other coordinates are fixed at zero, the open quotient stratum has half-dimension \(|J|-\operatorname{rank}L_J\). Its normalized volume is the relative volume in the kernel lattice of \(L_J\). Indeed the annihilating characters of the acting subtorus are \(\ker_{\mathbb Z}L_J\), a saturated lattice. An integral basis extends to angle coordinates by integer elimination, and the dual actions give Lebesgue measure in this normalization. Ineffective phases have been divided out. This argument also applies on a singular fiber using the union of attainable supports, since averaging realizes that support and the remaining faces have smaller dimension. The intrinsic volume of a lower dimensional fiber should be distinguished from a density of the ambient pushforward.

**Theorem 8 (finite volume polynomials).** Let \(J\) be that maximal support, \(a'= (T,a)\), \(b=|J|-\operatorname{rank} L_J\), and \(K\) a matrix of integral kernel basis columns. Enumerate independent column sets \(B\subseteq J\), solve \(L_B u_B=a'\) when consistent, and retain nonnegative solutions extended by zero. Remove repeats. Use the resulting vertices to triangulate by coning the first vertex to triangulations of all facets missing it, recursively. For each resulting simplex \(\sigma=(u_0,\ldots,u_b)\) write \(K R_\sigma=[u_i-u_0]_{i=1}^b\). For any linear cost \(c\) and integer \(k\ge0\),
\[
 \int_{P(a,T)} (c^tu)^k\,dV_{\rm red}
 =\frac{k!}{(b+k)!}\sum_\sigma |\det R_\sigma|\,
          h^{\rm comp}_k(c^tu_0,\ldots,c^tu_b).                      \tag{16}
\]
The integral denotes the normalized reduced symplectic integral. Empty fibers give zero and an empty determinant is one.

**Proof.** A dependence on a positive support permits perturbations both ways. An independent support gives uniqueness on its face, proving the vertex rule. All faces are obtained by setting coordinates to zero, since a relative interior point admits small perturbations in the affine slice of its support. Rays from the chosen vertex meet the opposite boundary, giving the coning decomposition up to shared faces. Change variables to simplex coordinates and apply the monomial integral of (14). On a region of fixed feasible supports and face structure, vertices are linear in \(a'\) and determinant signs stay fixed on connected regions of nondegenerate simplices. This gives piecewise homogeneous polynomials of degree \(b+k\). For an interval insert columns \((1,e_{x+j}-e_x)\), \(1\le j\le d\). For a substitution concatenate the internal columns and, on each \(i\to j\), every column \((1,e_y-e_x)\) for \(x\in H_i,y\in H_j\). This specifies (14)–(16) solely from the factors. For example on \(C_g\) the zero fiber is a point of volume one with cost \(T\sum c_e/g\). On \(I(qd+1,d)\) every arc is cyclic and \(b=n(d-1)\), since the incidence has rank \(n-1\) and a positive circulation makes the mass row independent. \(\square\)

### 4.2. Directed cycle volumes with vertex marks

Let \(\mathcal C\) be all simple directed cycles up to rotation or a prescribed nonempty set of lengths of such cycles, retaining every cycle of those lengths. Assume there are \(l>0\) cycles. Use one projective coordinate per cycle with vertex weight \(b_C=\mathbf1_C\). Write \(\mu^{\rm cyc}=\sum_C I_C b_C\). A common multiple of all lengths allows the alternative rational weights \(b_C/|C|\) after rescaling the torus. With all cycles retained, the normalized weights are the tail projections of the vertices of (15) at \(T=1\). Formula (14) gives the full DH transform and the marked volume polynomial
\[
 \int (u\cdot\mu^{\rm cyc})^k\,dV=
 \frac{k!T^{l-1+k}}{(l-1+k)!}
       [z^k]\prod_{C\in\mathcal C}(1-z\sum_{x\in C}u_x)^{-1}.       \tag{17}
\]
Replacing the \(k\) equal factors by distinct costs is ordinary coefficient extraction in \(u\). These are genuine symplectic volumes with weights. For instance adjoining \(k\) independent open action discs of action less than \(u\cdot\mu^{\rm cyc}\), for \(u\ge0\), gives precisely (17) by product integration.

**Proposition 9 (evaluation from factors).** For all lengths at once work in the commutative ring \(x_v^2=0\) over \(\mathbb Q\), and put \(Z=\operatorname{diag}(x_v)\). Then
\[
 \begin{aligned}
 W_D&=-\log\det(I-ZA)=\sum_C\prod_{v\in C}x_v,\\
 W_{B[H_j]}&=\sum_j W_{H_j}
   -\log\det\big(I-\operatorname{diag}(\rho_j)A_B\big),\quad
 \rho_j=\mathbf1^t(I-Z_j A_j)^{-1}Z_j\mathbf1 .
 \end{aligned}                    \tag{18}
\]
The weight list in (17) takes each monomial's support with multiplicity its coefficient. In particular for the length \(g\) list, its ordinary squarefree generating polynomial on a substitution is the sum of the children's length \(g\) polynomials plus the base length \(g\) polynomial evaluated at \(x_j=\sum_{v\in H_j}x_v\).

**Proof.** Expand the logarithm as \(\sum_{\ell\ge1}\operatorname{tr}((ZA)^\ell)/\ell\), obtained by inserting a scalar parameter and differentiating the determinant by cofactors. Repeated vertices annihilate the word, and the divisor cancels the number of origins. Nilpotence terminates the series. The block determinant elimination in (11) gives the second identity. At length \(g\) every crossing step must advance a child and the base walk must be simple, proving the last assertion directly. \(\square\)

On \(I(n,d)\) one can instead sum over all starting points \(x\) and words \(a_1,\ldots,a_\ell\in[1,d]\) with \(\sum a_i\equiv0\bmod n\), giving each monomial \(\prod_{j=0}^{\ell-1}x_{x+\sum_{i\le j} a_i}\) weight \(1/\ell\) in the same ring. At \(\ell=g\) the sum of the steps is exactly \(n\), since \(gd<2n\). The deficits \(d-a_i\) are arbitrary weak compositions of \(d-1\) into \(g\) parts. Thus
\[
 l_g=\frac n g {d+g-2\choose g-1},\qquad
 \int (u\cdot\mu^{\rm cyc})\,dV
   =\frac{T^{l_g}}{(l_g-1)!}\frac g n\sum_x u_x
       \quad(\mathcal C=\mathcal C_g).                             \tag{19}
\]
Rotation gives constant visitation and proves the second identity. Equations (17)–(19) also retain the higher joint moments lost by just counting closed walks.

## 5. Three finite capacities of the cycle action domain

The following comparisons concern specified finite models. Ordinary Gromov width uses balls of full dimension. Our width tests symplectic two-discs, our slow Hamiltonians are toric with coordinate tests, and our displacement cost charges a shared vertex control once. These restrictions are part of the definitions. None of the equalities below asserts an identification with the unrestricted smooth capacities.

Use every simple directed cycle and one complex coordinate per cycle. In this section angles are in turns and \(J_C=\pi|z_C|^2\), so area is action. For \(a_v\ge0\) put
\[
 X_D(a)=\{z:\sum_{C\ni v}J_C\le a_v\},\qquad
 F_D(a)=\max_{x\ge0}\{\textstyle\sum_C x_C:
                        \sum_{C\ni v}x_C\le a_v\}.                  \tag{20}
\]
Default budgets are one. Zero budgets delete all affected modes. If there are no modes, all three quantities are zero.

* The **linear disc width** is the largest area of a centered round planar disc carried into \(X_D(\mathbf1)\) by a real linear symplectic injection.
* The **finite Hofer–Zehnder capacity** is the supremum of \(\max H\) for continuous nonnegative piecewise affine functions of the actions on (20), zero at the origin, with finitely many polyhedral pieces, whose nonzero frequencies on each full-dimensional piece have magnitude less than one turn per time unit, also when other actions are frozen. At a wall use all limiting slopes. A slope vector rotates the active coordinates at those rates. A nonstationary orbit of a fixed such vector cannot close by time one, since a nonzero active rate would have to complete an integer turn.
* For **projected displacement energy** use one real translation parameter \(t_v\) per vertex. In each cycle plane straighten the open unit-area disc to the unit square by the same area coordinates. Translate its vertical coordinate by \(\sum_{v\in C}t_v\). Every projected open square must leave itself disjointly. The energy is the minimum of \(\sum_v|t_v|\). These are Hamiltonian translations in the square chart, extended to the ambient \((u,v)\)-plane. A translation of speed \(t\) is generated up to sign by \(tu\), of oscillation \(|t|\) on the square. Explicitly for radius \(R=1/\sqrt\pi\), set \(f(x)=2\sqrt{R^2-x^2}\), \(u=\int_{-R}^x f(s)\,ds\), \(v=1/2+y/f(x)\). The Jacobian is one. Only the finite translation parameters are optimized.

**Theorem 10 (a finite non-squeezing inequality and equality of capacities).** All three values equal
\[
 F_D(\mathbf1)=\min\{\textstyle\sum_v y_v:
                  y\ge0,\ \sum_{v\in C}y_v\ge1\ \forall C\}.           \tag{21}
\]
In particular, any such cover \(y\) forbids a symplectic linear disc of area greater than \(\sum y_v\), even if its projections reverse orientation in some planes.

**Proof.** Write \(L_C\) for each two by two projection of a symplectic injection. Then \(\sum_C\det L_C=1\). On the boundary of a disc of area \(b\), the mean of \(J_C\) is \(x_C=b\|L_C\|_F^2/2\), by integrating the two squared coordinates. Thus \(x\) is feasible and \(\sum_C x_C\ge b\sum_C|\det L_C|\ge b\). Conversely if \(F>0\), the complex isometry \(z\mapsto(\sqrt{x_C/F}\,z)_C\) for an optimal \(x\) embeds a disc of area \(F\).

Integrate a slow function along the segment from zero to \(J\). Its increase is at most \(\sum J_C\), including segments on walls by continuity. Functions \((1-\varepsilon)\sum J_C\) approach the bound. The displacement constraints are \(|\sum_{v\in C}t_v|\ge1\). Taking absolute values of the parameters never increases cost and preserves feasibility, giving the minimum in (21).

For completeness let \(B\) be the vertex by cycle incidence. For \(t>F\), the point \((\mathbf1,t)\) is outside the cone of \((Bx+s,\mathbf1^tx-r)\) for \(x,s,r\ge0\). This cone is closed since bounded first components bound \(x,s\) and bounded last component then bounds \(r\). Separate by a functional \((y,-h)\) nonnegative on the cone and negative on that point. Then \(y,h\ge0\), \(h>0\), \(B^ty\ge h\mathbf1\) and \(\sum y_v/h<t\). Let \(t\downarrow F\) and take a convergent subsequence of the normalized covers. Pairing gives the other inequality. \(\square\)

**Theorem 11 (exact substitution).** All three capacities are monotone for induced subgraphs. For \(X=B[H_i]\) with \(n_i=|H_i|\), write \(x^i\) for arbitrary feasible internal packings with unit budgets and \(a_i=n_i-\sum_{C\subset H_i}|C|x^i_C\). Then
\[
 \begin{aligned}
 F_X(\mathbf1)&=\max_{(x^i)}
      \left(\sum_i\sum_C x_C^i+F_B(a)\right),\\
 \max\{\sum_i F_{H_i}(\mathbf1),F_B(n_i:i\in B)\}
 &\le F_X(\mathbf1)
 \le\sum_i F_{H_i}(\mathbf1)+F_B(n_i:i\in B)\\
 &\le\sum_i F_{H_i}(\mathbf1)+(\max_i n_i)F_B(\mathbf1).
 \end{aligned}            \tag{22}
\]
On \(I(n,d)\) the common capacity is \(n/g\). This also holds for substitutions of total order \(n\) whose children all attain \(n_i/g\).

**Proof.** Extend any induced packing by zero. For a crossing cycle keep one simple cycle from its compressed walk. It uses no more than the available visits in each child, proving the upper bound in the first line. Conversely let the residual capacities in child \(i\) be \(r_v\), summing to \(a_i\). For every positive base cycle weight split its lifts by independent choices of one representative in each visited child with probabilities \(r_v/a_i\). These are all cycles by completeness of joins. The usage at \(v\) is at most \(r_v\). This proves the formula. The estimates follow by monotonicity and homogeneity of (20), including use of the zero internal packing. Independent equal-sized children over a cyclic base attain the last upper bound, so the multiplicity cannot in general be omitted.

Every cycle costs at least \(g\) visits, bounding \(F\) by \(n/g\). On an interval rotate the cycle of steps \(d,\ldots,d,1\) with \(q\) copies of \(d\), giving each of the \(n\) rotations weight \(1/g\), adding repetitions. The children alone attain the substitution claim. \(\square\)

## 6. Rotation indices and the game

For each traversal \(x\to z\), rotate a reference symplectic plane once and plane \(y\) by \([x=y]+q[x\to y]\) turns. These are diagonal quadratic Hamiltonian flows. Concatenate at the identity. The Maslov normalization here is twice the winding of the complex determinant on unitary loops. For a planar rotation ending off the identity the Conley–Zehnder normalization is \(2\lfloor\theta\rfloor+1\) at positive total turns \(\theta\), equivalently one for the initial crossing and two for each subsequent full crossing. Appending a common positive fraction of a turn less than one therefore adds one to each planar loop index. On a simple cycle the Maslov indices are
\[
 \mu_0(C)=2|C|\ge2g,\qquad
 \mu_y(C)=2\big([y\in C]+q|C\cap I(y)|\big).                         \tag{23}
\]
The return cutoff enters through the reference index. The other indices record the action on all heads, including those outside the loop.

**Theorem 12.** Suppose the cycle set is nonempty. Let \(\widehat\mu\) use \(M_{yx}\) in place of \(M_{xy}\). For any nonempty subcollection \(\mathcal C\),
\[
 \max_{\lambda\in\Delta_{\mathcal C}}\min_y
     \sum_C\lambda_C\frac{\widehat\mu_y(C)}{\mu_0(C)}
 \ \le v\le\
 U=\min_{\lambda\in\Delta_{\mathcal C}}\max_y
     \sum_C\lambda_C\frac{\mu_y(C)}{\mu_0(C)} .                       \tag{24}
\]
Equality at either end means exactly that an optimal column or row law respectively belongs to the convex hull of the normalized visit vectors. For all cycles the upper bound has an equivalent potential formula
\[
 U=\max_{w\in\Delta,\ f\in\mathbb R^V}
            \min_{x\to z}\big((Mw)_x+f_x-f_z\big).                  \tag{25}
\]

**Proof.** The ratios are the loads for uniform visits, so restrict each optimum in (2). Compactness gives the equality statements. With all cycles the hull consists exactly of tail marginals of unit nonnegative circulations by (15). Minimax applied to the finite cycle by head matrix writes \(U\) as the maximum over \(w\) of the least cycle mean \(b\) of \((Mw)_x\). Subtract \(b\) from each tail cost. There are no negative cycles. Shortest distances \(f\) from a new zero-cost source exist by deleting repeated portions and satisfy \(f_z\le f_x+(Mw)_x-b\). Summation on a minimizing cycle proves the converse. \(\square\)

Both bounds attain one on tight intervals already on the shortest loops, by rotation. On one shortest cycle of length \(h\), a chord would shorten the cycle. Thus (24) bounds \(v\) above by \(\max\{q+1,q\max_{y\notin C}|C\cap I(y)|\}/h\), taking the empty maximum as zero. When each exterior head receives from at most one member and every exterior row sends to at least two, both bounds equal \((q+1)/h\). This identifies a case in which the reference winding alone, under incidence conditions, determines the value.

## 7. Two weighted certificates

Both tests take a nonempty induced support \(X\). Once \(X\) is fixed there is no choice of a probability vector to optimize. We first record the equality principle used in [Pillar 64, (25)](../astra_datg64_directed_algebraic_ktheory_cyclic_homology_chern_allq/report.md).

**Lemma 13.** Suppose \(p\) is a probability positive exactly on \(X\), with \(M^tp\le\mathbf1\) and strict inequality outside \(X\). Then \(v\le1\). Equality holds precisely when
\[
 M_X^t p_X=\mathbf1,\qquad w_X=M_X^{-1}\mathbf1>0,\qquad
               q\sum_{y\in O(z)\cap X}w_y\ge1\quad(z\notin X).       \tag{26}
\]
The extension of \(w_X\) by zero is the unique optimal column law at equality. If the last inequalities are strict, \(p\) is also unique.

**Proof.** Pair any optimal column law at equality with \(p\). It vanishes off \(X\) and every row on \(X\) binds. The determinant of \(M_X\) and each numerator in Cramer's formula for \(M_X^{-1}\mathbf1\) are \(1\bmod q\), by reduction to the identity with at most one column replaced by ones. Hence the solution exists and has no zero entry. Positivity now forces every column on \(X\) to bind. Conversely the first two equations imply unit mass by pairing, and the exterior conditions finish feasibility. The uniqueness claims follow by the same binding equations on the indicated supports. \(\square\)

### 7.1. A transverse Hamiltonian bound from a Pfaffian line

Assume \(S_X\) has nullity one. In an ordering of \(X\) put \(c_i=(-1)^{i-1}\operatorname{Pf} S_X[X\setminus\{i\}]\), starting at one. Require one strict sign, choose it positive and divide by the gcd. This gives a primitive Casimir exponent by the complementary volume argument of Theorem 4. Set
\[
 p=c/(\mathbf1^t c),\quad h=(I+q|S_X|/2)p,\quad
 L=\operatorname{diag}(p)S_X\operatorname{diag}(p),\quad
 R=\max_i\|u_i\|_2^2,\quad L^tu_i=e_i-p,\quad u_i\perp\mathbf1.      \tag{27}
\]
The inverses here are leaf inverses since \(L\) has kernel \(\mathbb R\mathbf1\). On a singleton take \(R=0\). The vector \(Lh\) is the velocity at \(p\) of the linear Hamiltonian \(h^tz\) for (3). In particular its norm measures a transverse motion without choosing Darboux coordinates.

**Theorem 14 (Pfaffian and velocity test).** It suffices that
\[
        p^th+\sqrt{R\,\|Lh\|_2^2}\le1,\qquad
        q\sum_{i\in I(z)\cap X}p_i<1\quad(z\notin X).                \tag{28}
\]
Equality \(v=1\) then holds exactly when \(p^th=1,\ Lh=0\) and every exterior row sends to \(X\) with \(p\)-mass at least \(1/q\). The unique column law is \(p\) extended by zero. The row law is unique if the exterior row comparisons are strict.

**Proof.** By \(S_Xp=0\), both \(M_X^t p\) and \(M_X p\) equal \(h\). The oscillation at any coordinate has the exact representation
\(h_i-p^th=u_i^t Lh\). Cauchy–Schwarz and (28) give Lemma 13. Its first equality forces \(h=\mathbf1\), which is equivalent to the two scalar conditions because the nullspace of \(L\) consists of constants. The converse and uniqueness follow from the same lemma. All comparisons can be made rationally by first checking the sign of the margin and then squaring. \(\square\)

The factor \(R\) is sharp for arbitrary linear Hamiltonians at this point. If \(R>0\), take a maximizing \(i\) and solve \(Lh=u_i\) on the leaf. The \(i\)-th inequality is then exact. This sharpness concerns the differential estimate, independently of whether that \(h\) is the score Hamiltonian.

### 7.2. A projective localization test on the radical

Let \(k=\dim\ker S_X>0\), \(r=|X|-k\), and \(P_0\) be orthogonal projection onto the kernel. On the unitary orbit of rank-\(k\) projections, (9) assigns to \(P_0\) the momentum \(\operatorname{diag}P_0\). At this point its normalized coordinates have a second computation,
\[
 p_i=\frac{(P_0)_{ii}}{k}
 =\frac{\sum_{|T|=r,\ i\notin T}\operatorname{Pf}(S_X[T])^2}
        {k\sum_{|T|=r}\operatorname{Pf}(S_X[T])^2}.                  \tag{29}
\]
To prove the identity take an orthonormal frame \(Q\) of the kernel. The complementary Pfaffians are proportional up to the exterior signs to the \(k\)-row minors of \(Q\). Squared minors sum to \(\det(Q^tQ)=1\) by expanding the determinant. The sum of squares over row sets missing \(i\) is \(\det(I-Q_{i,*}^tQ_{i,*})=1-\|Q_{i,*}\|^2\). Subtraction proves (29). In particular this uses squared quotient volumes and is well defined without a choice of sign or basis. It need not be a kernel vector.

Require \(p_i>0\) on \(X\) and extend by zero. For each nonempty part \(Y=X,V\setminus X\), of size \(s\), form the projective Hamiltonian on \(\mathbb{CP}^{s-1}\) at mass one
\[
 H_Y=\sum_{j\in Y}\ell_j I_j,\qquad
 \ell_j=p_j+q\sum_{i\in I(j)}p_i,\qquad
 a_Y=\mathbb E H_Y,\quad b_Y=\operatorname{Var}H_Y .                \tag{30}
\]
Expectations use probability-normalized Liouville volume. The rational speeds can be cleared by common scaling. Thus the inputs are a Grassmannian momentum and two DH moments, obtainable from the constant, linear and quadratic coefficients of (14).

**Theorem 15 (two localized moments).** It suffices that on the two parts
\[
                 a_Y+\sqrt{(s^2-1)b_Y}\le1,                        \tag{31}
\]
strictly on the exterior. Equality \(v=1\) holds exactly when \(a_X=1,\ b_X=0\) and the last two conditions of (26) hold. The column law is unique at equality, and both laws are unique if the exterior rows are strict. The coefficient \(s^2-1\) is best possible for arbitrary projective speeds at \(s>1\).

**Proof.** By (14),
\[
 a_Y=\frac1s\sum\ell_j,\qquad b_Y=\frac{\sum(\ell_j-a_Y)^2}{s(s+1)}.        \tag{31a}
\]
Project the coordinate vector \(e_j\) onto the sum-zero space. It has projected squared norm \(1-1/s\). The Cauchy–Schwarz bound for \(\ell_j-a_Y\) is exactly the square root in (31). It is attained when one speed is larger than all the other mutually equal speeds. A singleton is constant. Lemma 13 applies, and its internal equality is exactly the stated pair of moment identities. \(\square\)

These two sufficient tests use different data on the same alternating space. On a positive radical line (29) gives normalized squares of the primitive coordinates in (27). A change in one coordinate can therefore affect the two laws differently. Conversely (29) remains available in arbitrarily high corank. Neither theorem quantifies over a freely chosen feasible row law.

## 8. Strong prime separations

### 8.1. A family with variable cells and several distinguished vertices per cell

Use integers \(b\ge1,\ d_i\ge2\), put \(h=qb+1,\ n_i=qd_i+1\), and take the induced core
\[
 X= I(h,b)[X_i],\qquad X_i=I(n_i,d_i).                               \tag{31b}
\]
For each \(i\) choose an arbitrary \(T_i\subsetneq X_i\) with \(2\le |T_i|<n_i\). Add a separate vertex \(z_{it}\) for each \(t\in T_i\), with precisely
\[
 I(z_{it})=\{(i,t)\},\qquad
 O(z_{it})=\{(i,t+a):1\le a\le d_i+1\}
                         \ \cup\ \bigcup_{a=1}^b X_{i+a}.            \tag{32}
\]
Labels are cyclic within their own cells. There are no other new arrows. This extends the cell construction of [Pillar 64, §7](../astra_datg64_directed_algebraic_ktheory_cyclic_homology_chern_allq/report.md) in a different direction. The cells may have unequal sizes, the added vertices have no incoming cross joins, and multiple translated incidences split a cell.

**Theorem 16.** For all these parameters the graph is strong, prime, nonnormal and irregular in both directions. It lies in \(\mathrm{QFree}(q)\). Its unique optimal laws at value one are both
\[
                   p_{i,t}=\frac1{h n_i}\quad((i,t)\in X_i),
           \qquad p_z=0\quad(z\notin X).                            \tag{33}
\]
Every graph in (32) fails the rooted forest hypothesis of Pillar 19, the diagonal accretivity and both forward-ball exclusions of Pillar 46, and the \(L_-\ge1\) scaling test of Pillar 28.

**Proof of structure and value.** A walk crossing cells needs advance at least \(h\) with at most \(b\) per step. A cycle in one cell can replace each two-step segment via an added vertex by forward advance at most \(d_i+1\le2d_i\). Its positive advance in at most \(q\) steps is then at most \(qd_i<n_i\). Strength follows from the spanning strong core and both incidences of every new vertex. Each new vertex has indegree one and outdegree greater than one, so the diagonals of \(A^tA\) and \(AA^t\) differ. Core indegrees exceed one and within a cell a marked tail gains one outgoing arc relative to an unmarked one.

We include the module argument. In \(I(qd+1,d)\) take \(u\) in a proper nonempty module with \(u+1\) outside. Every member sends to \(u+1\), hence lies in the lifted interval \([u+1-d,u]\). If \(w\) is the first member, \(w-d\) is outside and hits only \(w\) among them, since \(qd+1>2d\). Thus intervals are prime. A module's core intersection is a module of the core. Its set of occupied cells is a base module by testing missed cells. If it occupies all cells, any omitted core vertex sends to the next cell and receives from the previous one, a contradiction. If it occupies just one, it is a singleton or that whole cell by interval primeness. In the full core case all added vertices must join it because each sees the core nonuniformly. In the one-cell case no added vertex can belong to it, as all core vertices of the preceding cell hit an included core vertex while at most one hits the added vertex. A whole core cell alone is split by an added vertex at a marked tail. Finally two added vertices alone have different incoming core singletons. This proves primeness.

Each cell has mass \(1/h\) under (33). On the core both kinds of scores are \(1/h+qb/h=1\). At \(z_{it}\) the column load is \(q/(h n_i)<1\) and the row score is \(1+(q-1)/(h n_i)>1\). Lemma 13 gives both uniqueness claims.

**Proof of the exclusions.**

* Every arrow \(u\to v\) has endpoints with a common successor. Inside a cell take a vertex of the next core cell. Across cells the head is a core vertex and one may take its internal successor. The stars at \(u,v\) thus contain an undirected triangle. Every reachable selection of \(q\ge2\) distinct tails in Pillar 19, Theorem 19 must include such an arrow, ruling out its forest.
* Every open out-neighborhood contains a whole next core cell, hence an induced cycle of length \(g\) (the steps \(d,\ldots,d,1\) give a shortest cycle). In a positive diagonal metric of weights \(a_i\), positive semidefiniteness of the symmetric part of \(M\) would force \(a_j\ge(q/2)^2a_i\) on each arc, by a two by two minor. On a strong graph this is impossible if \(q>2\). For \(q=2\) all weights coincide and the unit Gram vectors of adjacent vertices must coincide. Connectivity then forces a tournament, contradicted by the independent added vertices. Even strict accretivity on any forward ball is impossible by the cycle product with strict inequalities. Consequently a real vector has nonpositive quadratic value for the diagonally conjugated score matrix. Since each coordinate vector gives value one, continuity on the real unit sphere gives value zero. Thus \(-1/q\) belongs to the corresponding numerical range of the adjacency on the ball.
* For the rank exclusion of Pillar 46, (20)(i), put \(k=\lfloor q/2\rfloor\). In the next core cell of step size \(d\ge2\), choose the pairs \(j(d+2),j(d+2)+1\) for \(0\le j<k\). Since \(k(d+2)\le qd+1\), successive pairs, including the wrap, have intervening forward distance at least \(d+1\) from last to first. There are no cross arrows among distinct pairs. On each pair the score block has diagonal one and sole off-diagonal entry \(q\) above the diagonal. A vector \((1,-t)\) has zero quadratic value when \(1-qt+t^2=0\), which has a positive real solution. Normalizing and extending by zero gives an orthonormal \(k\)-frame with zero compression on any allowed forward ball. Thus zero belongs to the required higher-rank range.
* If the scaling criterion holds, take a doubly stochastic scaling \(\operatorname{diag}(u) M\operatorname{diag}(b')\) with strictly positive factors. Put \(r_i=u_i\min_{j:M_{ij}>0}b'_j\). Then \(M^tr\le\mathbf1\) by the column sums and \(L_-=\sum r_i\). Thus \(L_-\ge1\) would give a strictly positive optimal row law after normalization, contrary to (33). This excludes every choice of scaling.

\(\square\)

### 8.2. Which test succeeds

**Corollary 17.** Each certificate succeeds on infinitely many of the strong primes in Theorem 16 at each cutoff. Neither certificate implies the other, even when supports may be reselected.

**Proof.** First choose \(b\) and the \(d_i\) with \(\gcd(b+1,q-1)=\gcd(d_i+1,q-1)=1\) for every \(i\), using at least two different child sizes. Positive multiples of \(2(q-1)\) give infinitely many choices. All radical dimensions in Theorem 4 are one, including that of the base. Equations (5)–(6) give a unique radical line spanned by (33) on \(X\). Its primitive generator has one sign and \(h=\mathbf1\) in (27), so (28) holds. Theorem 15 cannot apply on any support. By uniqueness the support of its proposed law would have to be \(X\), where (29) normalizes squares of a nonconstant positive vector and differs from (33).

Next let all \(d_i=d\ge2\), allowing any \(b\). The core is vertex transitive by internal translations and base rotations. Its skew kernel contains the constants, and the projection has constant diagonal by symmetry. Thus (29) gives (33). The internal Hamiltonian is constant one, the external Hamiltonian constant \(q/(h n_i)<1\). This proves (31). For a separate reverse nonimplication on strong primes take an even directed cycle of length \(m>g\). It is prime by the same successor argument as in Theorem 16. Its projection has constant diagonal and (31) gives the strict value \((q+1)/m\) by the two uniform laws. In any bipartite induced subgraph meeting both parts, a strictly positive kernel vector splits into two independent kernel vectors by the off-diagonal block form. A support inside one part has zero skew matrix, hence would have to be a singleton for Theorem 14. Its successor has exterior load \(q\). Thus Theorem 14 fails for every support on this cycle. \(\square\)

### 8.3. Separation also at strict slack

**Theorem 18.** There are infinite strong prime families irregular in both directions and nonnormal for every \(q\), on which both tests prove strict slack and all three preceding exclusions persist.

**Proof.** Take \(b\ge1\) and common \(d\ge4\) with \(\gcd(b+1,q-1)=\gcd(d+1,q-1)=1\), for instance positive multiples of \(2(q-1)\) with \(d\ge4\), \(s=qd+1,\ N=hs\). Take all labels except zero as \(T_i\). Change (32) by giving every \(z_{it}\) the three core predecessors at \(t,t-1,t-2\) in its own cell. At just one distinguished \(z_*\) delete its exit to \(t+d+1\) and add the predecessor \(t-3\). Internal advances through an added vertex are positive and at most \(d+3\le2d\). The module proof still works because a preceding cell has \(s>4\) vertices, the predecessor sets are distinct and each is proper. Each outside indegree is three or four, less than its outdegree. Core indegrees exceed four. Before adding the extra predecessor, three core vertices per cell send to two added vertices and the others to three. Both numbers still occur. Thus both degree sequences are irregular. Every pair of endpoints of an arrow still has a common successor and every out-neighborhood contains a full next core cell. The two geometric exclusions in Theorem 16 follow without change.

The core gives the uniform radical line and both tests apply. The exterior loads are \(3q/N\) with one entry \(4q/N<1\), precisely the nonconstant sharp case of (31). The unique possible equality input would be uniform on the core, but the distinguished row scores \(1-1/N\), so equality is impossible.

For the scaling exclusion, the vector \(r\) in Theorem 16 satisfies also \(r_i\le1/(1+qd_i^+)\) by the scaled row sum. If \(\sum r_i\ge1\), pair its column inequalities with the uniform core input. Apart from \(z_*\), added rows score \(1+(q-1)/N\), so
\[
 (q-1)\sum_{z\ne z_*}r_z\le r_{z_*},\quad
 \sum_z r_z\le\frac{q}{(q-1)N},\qquad
 \sum_{i\in X}r_i\le\frac N{N+2q}.                                  \tag{34}
\]
Here \(1+qd_{z_*}^+=N\), and the sums indexed by \(z\) range only over added vertices. The last two bounds sum to less than one since \((2q-3)N>2q\). This proves \(L_-<1\) even though equality rigidity alone could no longer rule out a positive row law. \(\square\)

### 8.4. Nonzero transverse motion

Consider two odd directed cycles, each of length at least \(g\), meeting only at a vertex \(o\), with no extra arrows. Their union is free since every simple cycle is one of the two. Write \(n\) for the size of the union. Both criteria certify strict slack whenever \(n\ge64q^2\), with nonzero velocity in (28) and nonzero variance in (31).

Indeed on each odd cycle the equations \((Sf)_j=f_{j+1}-f_{j-1}\) for \(j\ne o\) give differences along a tree. Stepping by two traverses the entire odd cycle, and omitting the edge indexed by \(o\) cuts it into a path. The two paths joined at \(o\) still form a tree. Thus the kernel consists of constants, and both tests use \(p=\mathbf1/n\). For \(S^tf=e_i-p\), each path difference in absolute value is bounded by \(\sum_j |[j=i]-p_j|\le2\) after summing along that path. A mean-zero solution therefore has norm at most \(2\sqrt n\). Since \(L=S/n^2\), this gives \(\sqrt R\le 2n^2\sqrt n\). Here \(h=(g\mathbf1+q e_o)/n\) and \(\|Lh\|=2q/n^3\) from the four incident arrows. The bound in (28) is at most \(g/n+q/n^2+4q/\sqrt n<1\). Formula (31) gives exactly \((g+q)/n<1\) by the single exceptional speed. The first bound deliberately uses only an estimate of the inverse leaf metric.

## 9. Blindness and the cost of orienting a Lagrangian frame

Specify the observation model. We retain the Euclidean alternating space up to isometry, its integral lattice, and the diagonal orbital image and measure of §3. We may even retain the unordered vertex lines, with positive rays marked on some of them. Matching of marked lines is allowed. In cotangent language these are lines of the configuration Lagrangian, with dual lines in the complementary momentum Lagrangian and the alternating form on the configuration space. An orthogonal change \(Q\) lifts to the symplectic map \(Q\oplus Q\) in canonical coordinates. There is no separately supplied all-ones vector or orientation of an ordered positive frame.

**Theorem 19 (one unmarked ray).** For every \(q\) and every \(r=q+2k\), \(k\ge2\), there are two strong prime graphs of order \(g+r+1\), neither isomorphic nor opposite, indistinguishable in this model even with all but one ray marked. Their respective values are one and strictly less than one. Both Casimir lattices are zero. All integral Darboux divisors are one except the last, equal to
\[
             P_r=\begin{cases}1+3l&r=2l,\\ l+1&r=2l+1.\end{cases}    \tag{35}
\]
In particular their absolute Pfaffians are \(P_r\), and representatives with equal signed Pfaffian exist. Their skew spectra, momentum polytopes (10) and full measures (13) agree.

**Construction.** Start with the unit cycle \(0,1,\ldots,g-1\), core labels read modulo \(g\). Add a chain and exits to form \(D_+\),
\[
 1\longrightarrow x_1\longrightarrow\cdots\longrightarrow x_r
  \longrightarrow s,\qquad
 x_i\longrightarrow 2,3\quad(1\le i\le r),\qquad s\longrightarrow0,1 .
                                                                         \tag{36}
\]
Reverse exactly the incidences at \(s\) to obtain \(D_-\).

**Freeness and strength.** Every new vertex is reachable from the core and can reach it in both graphs. A closed walk must meet the core since the external subgraph is acyclic. Replace excursions starting at 1 along the chain and returning to 2 or 3 by advances 1 or 2. Excursions through \(s\) in \(D_+\) take more than \(q\) steps. In \(D_-\) a visit from 0 or 1 through \(s,x_r\) returns to 2 or 3 in three steps with a positive lifted advance at most three. These advances are valid modulo \(g\), even if a label wraps to zero. Ordinary core arrows advance one. A closed walk of length at most \(q\) cannot accumulate a positive multiple of \(g\).

**Primeness.** The intersection of a module with the core is a module of the prime cycle. Two core members thus force the whole core, and then all outsiders by nonuniform core incidence. If just one core member \(c\) is present, it has an external core predecessor and successor. It cannot be grouped with \(s\), which lacks one of these kinds of core incidence, or with \(x_i\) for \(i>1\), which lacks core inputs. To group with \(x_1\) requires \(c=2\) by the predecessor, but \(x_2\) distinguishes \(x_1\) and 2. In a module avoiding the core, \(s\) cannot join any \(x_i\) because their sets of outgoing core neighbors differ. Two or more chain members are distinguished by the predecessor of the earliest one, which lies outside the set and hits no later one. Finally \(D_+\) has maximum outdegree three whereas 2 in \(D_-\) has indegree \(r+1\), excluding opposition.

**The two values.** In \(D_+\) use the uniform core law on both sides. Every exterior row hits two core vertices and the only nonzero exterior column load is \(q/g\) at \(x_1\). In \(D_-\) put \(\varepsilon=1/(2qg)\) and take
\[
 p_0=0,\quad p_j=(1-\varepsilon)/g-[j=1]\varepsilon/g
        \quad(1\le j<g),\quad
 p_s=1/g+\varepsilon,\quad p_{x_i}=0 .                               \tag{37}
\]
The mass is one. All core loads are at most \(1-\varepsilon\), since no positive exterior row sends to the core. The load at \(s\) is \(1-(q-1)\varepsilon/g\). The two nonzero chain loads are \(q p_1,q p_s<1\) at \(x_1,x_r\). Thus \(v(D_-)<1\), excluding isomorphism.

**Alternating space and signed conventions.** With \(Q\) the reflection negating just the \(s\)-coordinate, \(S_-=Q S_+ Q^t\). This identifies the lattices and matches every marked ray except the one at \(s\), preserving its line. The two Hermitian orbits in §3 are literally the same set with the same form, so both the polytope and measure coincide. A Pfaffian measured in a fixed ordered basis changes by \(\det Q=-1\). Interchanging two core labels in the minus representative gives identical signed numerical Pfaffians, and the matching of rays uses that permutation. A prescribed ordered oriented basis would supply additional information. In fact the centered arc model with one projective weight of each sign \(\pm\partial e\) per edge also has identical momentum and DH data by (14), since the unordered weights coincide. The positive directed arc action of (15) is more informative.

**Proof of (35).** Write \(a=e_0^*,\ t=e_1^*,\ f=e_2^*+e_3^*,\ h=a+t\), and let \(\Omega\) be the cycle form. Reuse the letters \(x_i,s\) for covectors. The plus form is
\[
 \Omega+t\wedge x_1+\sum_i x_i\wedge f+
 \sum_{i<r}x_i\wedge x_{i+1}+x_r\wedge s+s\wedge h .                \tag{38}
\]
Eliminate consecutive pairs by the unimodular identity
\(u\wedge v+u\wedge A+v\wedge B=(u-B)\wedge(v+A)-A\wedge B\).
After \(j\) pairs the core term is \(\Omega+j t\wedge f\) and the leading coupling is \((t-j f)\wedge x_{2j+1}\), with \(x_{r+1}=s\). Indeed the next two covectors have \(A=(j+1)f-t,\ B=f+x_{2j+3}\), giving exactly that update.

If \(r=2l\), then \(g\) is odd. The residual form is
\(\Omega+l t\wedge f+s\wedge(a+l f)\).
In the order \(s,0,\ldots,g-1\), the Pfaffian of \(\Omega+s\wedge b\) is \(\sum b_i\). Cyclic reordering on an odd number of vertices preserves sign, and deleting the first leaves an even path with unique consecutive perfect matching of sign one. The extra \(l t\wedge f\) can pair only with \(s\wedge a\) among terms involving \(s\). Its \(t\wedge e_2^*\) contributes \(l\) and its \(t\wedge e_3^*\) either repeats 0 or leaves 2 isolated. This gives \(1+3l\). Deleting \(s,1\) leaves a unit-Pfaffian path.

If \(r=2l+1\), then \(g\) is even. Eliminate \(x_r,s\) with \(A=(l+1)f-t,\ B=h\). The residual form is
\[
       \Omega-a\wedge t+((2l+1)t+(l+1)a)\wedge f .                   \tag{39}
\]
In order \(1,2,\ldots,g-1,0\) the first part is an even path of Pfaffian one. The rank-two update can occur only once. Pairing \(t\) with 2 contributes \(2l+1\), pairing \(a\) with 3 contributes \(-(l+1)\) because the chord is reversed and skips an even number of vertices. The two other pairings leave an isolated endpoint or an odd path. The sum is \(l+1\). Deleting 1 and 0 leaves a unit-Pfaffian path. Together with the eliminated unit pairs, these deletions give in either parity a codimension-two unimodular restriction. Theorem 3 fixes all the remaining divisors. In particular both full forms are nonsingular, proving the lattice assertion. \(\square\)

**Corollary 20 (sharp recovery).** In this model all vertex rays suffice, and no smaller number suffices in the worst case at the orders of Theorem 19, even among strong primes. In fact choose the unit positive directions \(v_i\). The entries of \(A\) are \(\max(0,S(v_i,v_j))\), by orientation, and (2) now recovers the exact value. Equivalently one may give the simplicial positive cone in the configuration Lagrangian since its unit extreme rays are the \(v_i\). Necessity follows from (36)–(37). This is a minimality claim about ray counts in a specified model. For example, if the vertex lines are already known, adding their positive unit sum orients all of them at once. There is no coding-independent notion of a shortest real-valued datum.

## 10. Exact finite verification

The proofs above quantify over the indicated parameters. The [standalone verifier](verify_astra_datg66.py) checks finite specializations independently of the proofs. It uses Python integers and rational arithmetic, reads no files, and requires no third-party packages. Run from the repository root with assertions enabled.

~~~bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg66_directed_symplectic_poisson_momentum_polytopes_allq/verify_astra_datg66.py
~~~

The specified command exited 0. A second run measured with GNU time exited 0 with no warnings, **3.07 seconds wall time** and **14,256 KiB maximum RSS** on this host. The directory contained no bytecode cache. Timing and memory are measurements rather than uniform bounds on other machines.

| Calculation | Finite coverage |
|---|---|
| Integral skew forms | 40 intervals with \(2\le q\le9,\ 1\le d\le5\), 992 complementary minors, 548 principal Pfaffians on substitutions and 15 block resolvent evaluations |
| Orbit and projective localization | 14 evaluations on seven formal spectra including repeated entries, 92 projective coefficients including the cancellation of every negative power tested |
| Cycle marks and reductions | 375 shortest cycles on intervals, three full square-zero substitution identities, seven one-dimensional reduced fibers and their moments through degree five |
| Capacities | Five comparisons of the original packing program with the program on internal cycles and residual child budgets |
| Certificates | Ten graphs from the prime families, of order at most 175, six even cycles with all nonempty supports examined, five comparisons of squared-minor laws with kernel projections, three two-cycle examples of nonzero velocity |
| Recovery | 26 pairs with \(2\le q\le14\) and \(r=q+4,q+8\), checking primeness, reachability, the signed reflection, determinant, a unimodular restriction and both game witnesses |

**Independent calculations.** The alternating elimination uses two-axis pivots with exact division, while determinants use one-axis fraction-free elimination. Resolvents are checked for the real skew matrices, equivalent to (11) by scaling the argument and the pencil. For (18) the program forms the determinant coefficients by ordinary principal minors, compares them to the product over simple cycles, then recomputes them from simple paths in the children. One-dimensional flow fibers use two return routes of lengths \(g,g+1\) sharing the return path. Their circulation coordinates obey \(g u+(g+1)v=T\), so at \(T=g(g+1)\) the endpoint difference is primitive in the integer flow lattice. The verifier checks the nullspace and integrates along the segment by binomial expansion. Packing comparisons enumerate supported bases, with early termination only at a feasible dual upper bound. To test primeness, close each pair by adjoining every vertex that distinguishes members in either direction. Any containing module must contain those additions. At stabilization all remaining outsiders see the set uniformly, so this procedure computes the least containing module.

For clarity, the two extra comparison identities used for the orbit calculation have short derivations. With trace zero, multiplicities \(m_a\) of distinct eigenvalues \(a\), and \(n>1\) for the second identity, they are
\[
 \begin{aligned}
 V&=\frac{\prod_{\lambda_i>\lambda_j}(\lambda_i-\lambda_j)
                \prod_a\prod_{u=0}^{m_a-1}u!}{\prod_{u=0}^{n-1}u!},\\
 \frac{1}{V}\int (\xi\cdot\mu_D)^2\,dV
 &=\frac{\sum_i\lambda_i^2}{n^2-1}
             \left(\sum_i\xi_i^2-\frac{(\sum_i\xi_i)^2}{n}\right).

 \end{aligned}                                                                    \tag{40}
\]
For simple eigenvalues multiply (13) by \(\prod_{i<j}(\xi_i-\xi_j)\) to obtain \(\det(e^{\xi_i\lambda_j})\). In the exponential expansion the least total degree uses the powers \(0,\ldots,n-1\) once each, giving the two Vandermonde determinants divided by \(\prod_{u=0}^{n-1}u!\). This proves the first identity for simple spectra. To pass to repeated values, split each tied group into \(a+\varepsilon b_j\) with strictly decreasing \(b_j\), and group the sum (13) according to the assignment of the groups. Within each assignment the cross-group denominator is constant over the internal permutations. Their numerators and remaining denominators give a product of the simple transforms for the small spectra \(\varepsilon b_j\), times the common exponential at the tied values. Each such small transform has leading term \(\varepsilon^{\binom{m_a}{2}}\prod_{i<j}(b_i-b_j)/\prod_{u=0}^{m_a-1}u!\) by the same determinant expansion. Comparing the leading coefficient with the simple volume formula gives the stated multiplicity factors. Equivalently extract the constant term in the common test scale after this expansion, which involves only finitely many exponential coefficients.

For the second identity, permutation symmetry and zero total reduce the covariance matrix to a scalar on the sum-zero space. To find a diagonal entry, average the square of a rank-one expectation \(u^*Lu\) first over the orbit and then over unit \(u\) with unitary invariant law. The first average is independent of \(u\) by invariance of (9). In the reverse order diagonalize \(L\). The squared moduli of \(u\) have the uniform simplex law, since normalized area on the sphere is obtained by differentiating Euclidean ball volume in polar coordinates, where the squared moduli have constant density on a simplex of variable total. Formula (14) gives diagonal second moment \(\sum\lambda_i^2/(n(n+1))\). The common off-diagonal moment is its negative divided by \(n-1\), proving (40).

### Scope of the conclusion

Every return exclusion, certificate and separation above uses a variable integer cutoff. The capacities are the finite models of §5. The blindness theorem concerns the skew orbit, even with the extra line data of §9. Indeed the labelled projective arc image already recovers every arc, since the functional \(e_j-e_i\) on the list of possible incidence columns reaches two only at that very column. The distinction prevents transferring orbital blindness to the full directed quiver.

The certificates prove weighted CH on their stated domains and hence the literal inequality there. Neither the existence of a suitable radical support on every free graph nor a universal upper bound of one in (24) has been established. **Unrestricted all-\(q\) Caccetta–Häggkvist remains open in this work.**
