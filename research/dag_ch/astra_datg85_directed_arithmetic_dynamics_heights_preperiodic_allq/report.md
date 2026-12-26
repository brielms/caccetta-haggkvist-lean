# Directed arithmetic dynamics and the weighted girth game

**Pure DATG · Pillar 85 · All integers \(q\ge2\)**

## Abstract

An integral change of torus coordinates can preserve all iterates over every field while moving the positive cone of the weighted girth game. We construct strong prime graphs with this property. Their canonical heights agree pointwise on the rational torus, their finite-field functional graphs are conjugate and even a tower of rooted integral Laplacians agrees. Their values are \(1\) and \(g/(g+f_g)\), where \(g=q+1\) and \(f_g=(1-(-1/q)^g)/g\). We determine sharp costs of recovery by marked output trajectories.

Two sufficient conditions use different dynamical information. The first uses local escape rates of adjacency monomials and a quadratic bound at exterior heads. The second uses the residue of a periodic-orbit generating function and the displacement of its pole under a tilt. Each test succeeds at equality on infinitely many strong prime irregular graphs on which the other fails for every support and substitution tree. The distinction survives arbitrarily long agreement of specified \(q\)-adic summaries with a strict companion.

We give substitution laws, exact level indices for two arboreal representations, a height and reduction formulation of the threshold and the limits of those formulations. **Unrestricted CH remains open here.** The proofs have an [exact finite audit](verify_astra_datg85.py). We make no claim of literature-wide priority or Lean verification.

| Object | Information retained | Sections |
|---|---|---|
| Expanding torus map \(\Phi\) | All coordinates with a common diagonal shift | 2–5, 10 |
| Directed return phases | Strict changes of vertex | 2, 4 |
| Polarized score probes on \(\mathbf P^1\) | A chosen input, row and reference order | 6 |
| Adjacency escape and marked return zeta | A support without fitted row weights | 7–9 |

## 1. Conventions and game

Fix \(g=q+1\). Write \(A_{ij}=[i\to j]\) on a finite nonempty simple loopless digraph \(D\) of order \(n\). A shortest positive closed subwalk is a simple cycle. Thus \(\mathrm{QFree}(q)\) forbids positive returns of lengths \(1,\ldots,q\), including digons. Use \(I_j,O_j\) for predecessors and successors, \(\mathbf1\) for ones and \(\Delta\) for nonnegative columns of sum one. Put
\[
 M=I+qA,\quad
 v=v_q(D)=\max_{w\in\Delta}\min_i(Mw)_i
          =\min_{p\in\Delta}\max_j(M^tp)_j.                         \tag{1.1}
\]
Compactness gives extrema. Pairing gives one inequality. For the other, if the row hull misses the closed coordinate down-set with ceiling \(a\), take closest points by compactness and coordinatewise projection. Their nonzero difference from down-set to hull is nonnegative. Differentiating squared distance along segments shows its pairing with every row strictly exceeds its maximum pairing with the down-set. Normalize it to obtain an input scoring above \(a\) everywhere. Take \(a\) equal to the first maximum.

A dual law with ceiling one proves \(v\le1\), equivalently \(\min Mw\le\sum w_i\) on the nonnegative cone. Under this bound uniform input gives \(1+q\delta^+\le n\). At equality pairing forces every row of positive dual mass and every column of positive primal mass to bind. Each principal score matrix is identity modulo \(q\), hence invertible, and the entries of its adjugate times ones on either side are \(1\bmod q\). Consequently if a positive input attains one at value one then
\[
              w=M^{-1}\mathbf1>0,\qquad p=M^{-t}\mathbf1>0            \tag{1.2}
\]
are the unique laws. The dual first equalizes all columns, hence has no zero entries, and the primal then equalizes all rows. Conversely positive vectors (1.2) of sum one suffice. We call this **positive tightness**.

In \(G[H_i]\) keep each nonempty child and insert all joins from \(H_i\) to \(H_j\) for \(i\to j\) in \(G\). A mixed return projects after erasing internal steps and a base cycle lifts on representatives. Freeness is equivalent to freeness of all constituents. For fixed child input masses the external scores are constant there and internal minima can be optimized independently, also at zero mass. Thus
\[
 v_q(G[H_i])=v\big(\operatorname{diag}(v_q(H_i))+qA_G\big).            \tag{1.3}
\]
An interval \(I(N,d)\) has steps \(1,\ldots,d\) on \(\mathbb Z/N\). If \(N=qd+1\), no \(q\) steps wrap, and \(q\) steps of size \(d\) and one unit do. Both uniform laws bind. Write \(C_g=I(g,1)\).

For terminology see [Call–Silverman](https://www.numdam.org/item/CM_1993__89_2_163_0/), [Silverman on rational maps](https://arxiv.org/abs/1111.5664) and [Jones on preimage trees](https://arxiv.org/abs/1402.6018). We derive our formulas below. Local antecedents are [24, §§6–8](../astra_datg24_directed_discrete_morse_and_nonarchimedean_allq/report.md) for residues, [54, §§1–3, 5–9](../astra_datg54_directed_arithmetic_geometry_artin_l_jacobians_allq/report.md) for covers and the original two-row switch, [65, §§3, 5–6](../astra_datg65_directed_motivic_tropical_brill_noether_berkovich_allq/report.md) for score orders and auxiliary trees, and [75, §§7–9](../astra_datg75_directed_tropical_mirror_symmetry_lg_models_allq/report.md) for shortest periods. Our pole test uses all periods and our switch is an integral conjugacy. We do not assume every feasible dual is a circulation.

## 2. Iteration and the period obstruction

For integral \(E\) put \(F_E(x)_i=\prod_j x_j^{E_{ij}}\) on the split torus. Composition multiplies matrices in the same order. We use
\[
 b=qn+2,\quad B=bI+qA,\quad \Phi_D=F_B,\quad
 S_D=F_M,\qquad P_D(w)=Mw/(\mathbf1^tMw).                            \tag{2.1}
\]
The shift gives every eigenvalue of \(B\) real part at least \(b-q(n-1)=q+2\), by a largest eigenvector coordinate. The torus maps extend rationally to \(\mathbf P^n\) by homogenization. \(P_D\) is the probability chart of the projective automorphism \([M]\) over \(\mathbb Q\) with powers obtained by replacing \(M\) by \(M^k\). The character formulas work over every field.

For a second input model prune sinks repeatedly, retaining precisely vertices with an infinite continuation, by finiteness. On the surviving graph take the polynomials \(R_i(x)=\sum_{i\to j}x_j^q\) and normalize by a largest coordinate in logarithms. With \(\mathcal N u=u-\max(u)\mathbf1\), put
\[
 T_Du=\mathcal N\big((q\max_{i\to j} u_j)_i\big),\qquad
 T_D^ku=\mathcal N\big((q^k\max_{(A^k)_{ij}>0} u_j)_i\big).           \tag{2.2}
\]
Here \(A\) is restricted and the empty system has no points. Positive leading coefficients prevent cancellation on positive monomials at infinity, giving the first rule by taking largest exponents. Maxima commute with translation, proving the second by induction. The rescaled iterates \(q^{-k}T_D^ku\) are eventually periodic since Boolean supports of powers evolve deterministically in a finite set. By contrast score characters act linearly on orders.

**Theorem 2.1.** A marked dependency itinerary changing vertex at each step and returning has length at least \(g\). The first such length at \(i\) is the first \(k>0\) with \((A^k)_{ii}>0\), or infinity. There is also a finite-phase endomorphism with this obstruction on actual periodic points. Take one disjoint torus for each simple directed cycle with a chosen start, rotate the start one step and apply \(\Phi_D\). Call this \(\Psi_D\). On a cycle of length \(l\) over a point of tail \(a\) and period \(r\), the tail and period are
\[
                       a,\quad \operatorname{lcm}(l,r).              \tag{2.3}
\]
The shortest period is exactly girth when cycles exist.

**Proof.** A strict dependency is an off-diagonal positive exponent. Successive choices in the product expansion are walks. In (2.2) exactly the reachable endpoints compete and any one can win by being strictly largest. Diagonal choices in \(B,M\) are waits. In the lift both the starting mark and the point must agree after two times, giving (2.3). The identity over a shortest cycle realizes the bound, in particular on tight intervals and cyclic towers. \(\square\)

Unmarked points have no such lower bound. The identity and the constant tropical class are fixed. On \(C_g\) the rescaled tropical action shifts coordinates and permits shorter repeating patterns when \(g\) is composite. On a strong graph the sole periodic probability for \(P_D\) is its Perron ray, by §3.

## 3. Degree, Green functions and return resultants

Here are the spectral facts we use. For an irreducible nonnegative \(A\) with a positive cycle, \(\rho=\max|\lambda|>0\) since a power has positive trace. For \(t>\rho\) the series \((tI-A)^{-1}=\sum_{j\ge0}A^j/t^{j+1}\) converges by the binomial expansion on Jordan blocks. Its value on ones has unbounded norm as \(t\downarrow\rho\). Indeed the sum of entries of \(A^j\) dominates \(\rho^j\) by a largest eigenvector coordinate. Normalize to sum one and take a subsequential limit to get a nonnegative right \(\rho\)-vector. Zeros propagate to successors so it is positive. Transposition supplies a left vector. Conjugation by the right diagonal and division by \(\rho\) gives a stochastic matrix. Its fixed vectors are constant by propagation of maxima, and its bounded powers exclude nontrivial Jordan blocks at modulus one. If some power is positive (primitivity), equality in the triangle inequality at a largest coordinate of a peripheral eigenvector for that power forces all coordinates equal. The normalized powers then converge to the Perron projector. Adding a positive diagonal gives primitivity by padding paths. In general ordering strong components triangularly reduces radii to the diagonal blocks, with zero for a loopless singleton.

**Theorem 3.1.** Let \(\lambda=b+q\rho(A)\) and \(a+1\) be the order of the pole of \((zI-B)^{-1}\) at \(\lambda\). Then
\[
 \lambda_1(\Phi)=\lambda,\qquad h_{\rm alg}=\log\lambda,\qquad
 L=\lim_{k\to\infty}\frac{B^k}{k^a\lambda^k}
 =\frac{\lim_{z\to\lambda}(z-\lambda)^{a+1}(zI-B)^{-1}}{a!\lambda^a}.
                                                                    \tag{3.1}
\]
For \(S_D\) replace \(b\) by one. For \([M]\) all degrees are one and entropy zero. In the strong case \(a=0,\ L=r\ell^t\) with \(Br=\lambda r,\ \ell^tB=\lambda\ell^t,\ \mathbf1^tr=\ell^tr=1\).

**Proof.** For nonnegative exponents the projective degree in the affine chart is the largest row sum. The first homogeneous coordinate is that power of \(X_0\), and some row uses no \(X_0\), leaving no common factor. Apply this to every iterate. Only \(\lambda\) can have maximal modulus by strict triangle inequality for the shift. On a block \(\lambda I+N\) the largest surviving binomial term after scaling is \(N^a/(a!\lambda^a)\) for size \(a+1\), and zero on shorter blocks. The resolvent has terms \(N^j/(z-\lambda)^{j+1}\). Smaller moduli disappear. This proves the nonzero nonnegative limit, the degree limit by taking \(k\)-th roots, and entropy by taking \(k^{-1}\log\). The strong assertion follows from primitivity, including the scalar case directly. Thus every probability orbit for \(P_D\) on a strong graph tends to the normalized right vector for \(M\). \(\square\)

At a place \(v\) of \(\mathbb Q\) use \(|p|_p=p^{-1}\) and ordinary real absolute value. Put \(u_v=(\log|x_i|_v)_i\), \(s_+=\max(s,0)\). For the sum of coordinate heights define
\[
 g_{D,v}(x)=\sum_i ((Lu_v)_i)_+,\qquad
 \widehat h_D(x)=\sum_v g_{D,v}(x)
 =\lim_{k\to\infty}\frac{\sum_{i,v}\log^+|(\Phi^kx)_i|_v}
                              {k^a\lambda^k}.                        \tag{3.2}
\]
Only finitely many places occur along the orbit. Formula (3.1) proves (3.2) and \(LB=\lambda L\) gives scaling locally and globally. In the strong case \(g_{D,v}=(\ell^tu_v)_+\). On a regular interval or regular cyclic tower \(L=J/n\) with \(J=\mathbf1\mathbf1^t\). The global height is the logarithmic height of \(\prod_i x_i\), vanishing even on \((t,t^{-1},1,\ldots)\). This rational-map limit can fail Northcott finiteness. A polarized height with bounded-difference uniqueness appears in §6.

**Theorem 3.2.** Put \(P(z)=\det(zI-B)\), \(\delta=\det B>1\), and list the eigenvalues \(\beta_i\) with multiplicity. On the geometric torus in characteristic zero,
\[
 \begin{split}
 N_k&=\#\operatorname{Fix}\Phi^k=\det(B^k-I)
       =|\operatorname{Res}(P,z^k-1)|,\\
 \zeta_\Phi(t)&=\exp\sum_{k\ge1} N_kt^k/k
   =\prod_{S\subseteq[n]}(1-t\prod_{i\in S}\beta_i)^{(-1)^{n-|S|+1}},\\
 m(P)&=\int_0^1\log|P(e^{2\pi i t})|\,dt
       =\log\delta=\lim_{k\to\infty}k^{-1}\log N_k .
 \end{split} \tag{3.3}
\]
Also \(m(\det(zI-B^k))=k\log\delta\).

**Proof.** Integral row and column operations of determinant \(\pm1\) give invertible torus changes. For diagonal reduction over \(\mathbb Z\), use division with remainder to shrink a nonzero pivot until it divides its row and column. Clear these. If it misses a remaining entry add that row to the pivot row and repeat division to shrink it. Induct on the remaining square to get positive Smith factors \(d_i\mid d_{i+1}\) for a nonsingular matrix. The gcd of order-\(j\) minors is unchanged by each operation by multilinearity, hence equals the first \(j\) factors' product. Applied to \(B^k-I\), the kernel has size \(\prod d_i\) by counting roots of unity. Real eigenvalues exceed one and conjugate pairs contribute positively. The monic resultant is the product at the roots with multiplicity. Expanding \(\prod_i(\beta_i^k-1)\) and using the formal logarithm gives the zeta. For \(|\beta|>1\) the absolutely uniformly convergent series for \(\log(1-e^{2\pi it}/\beta)\) has real part of integral zero. Each factor contributes \(\log|\beta|\) and \(\beta_i^{-k}\to0\) gives the limit. \(\square\)

**Unshifted score measures.** If \(\gamma_i\) are the eigenvalues of \(M\), then
\[
 m(\det(zI-M^l))=l\sum_i\log^+|\gamma_i|,\qquad
 |\operatorname{Res}(\det(zI-M),z^l-1)|=|\det(M^l-I)|.               \tag{3.4}
\]
For roots inside the unit circle factor out the variable on the circle and use the same convergent series. A unit root contributes the integral of \(\log|1-e^{2\pi it}|\) by rotation. This improper integral exists since \(\sin(\pi t)\) is between \(2t\) and \(\pi t\) on \([0,1/2]\) by concavity and the tangent bound. It is zero since doubling the argument preserves the integral and factoring \(1-z^2\) gives twice the integral by rotation. This proves the first identity, and the second follows by taking the product over roots. A zero resultant means positive-dimensional fixed locus on the geometric torus, since Smith reduction then leaves a free coordinate.

## 4. Preperiodic portraits and heterogeneous substitution

**Theorem 4.1.** In characteristic zero a torus point is preperiodic for \(\Phi_D\) exactly when all its coordinates are torsion. Over any field of characteristic zero of degree at most \(d_0\) over \(\mathbb Q\) there are at most \((2d_0^2)^n\) such points on the torus, uniformly in the graph and \(q\). Over \(\mathbb Q\) there are exactly \(2^n\). For \(a\ge0,k\ge1\) set
\[
 E_{a,k}=B^a(B^k-I),\quad
 U_{a,k}=
 \begin{cases}
 \delta^a N_k &(\overline{\mathbb Q}),\\
 \prod_i\gcd(d_i(E_{a,k}),p-1)&(\mathbb F_p).
 \end{cases}                                                        \tag{4.1}
\]
These count tail at most \(a\) and period dividing \(k\). Subtract \(U_{a-1,k}\) (use zero for \(a=-1\)) and subtract recursively the exact-tail counts at proper divisors of \(k\) to get the exact portrait. Divide the exact periodic counts by the period to count cycles. In characteristic \(p\) over the algebraic closure remove all \(p\)-parts of the characteristic-zero count.

**Proof.** The equation is \(F_{E_{a,k}}(x)=1\). Smith reduction proves the geometric formulas since \(X^{p^m u}-1=(X^u-1)^{p^m}\) with \(p\nmid u\) in characteristic \(p\). It also proves torsion necessity, and a finite group of bounded roots of unity is forward invariant. A finite multiplicative subgroup of a field is cyclic. Indeed take elements realizing maximal prime-power orders by powering, multiply them for an element of order the exponent, and bound group size by the degree of the exponent equation. This gives the gcd formula. The recursion partitions by actual tail and period.

For completeness a primitive \(m\)-th root has degree \(\varphi(m)\). The product over primitive roots is monic integral by inductively dividing \(X^m-1\) by the corresponding proper-divisor products. Monic rational factors are integral by the primitive polynomial argument (a product of primitive integer polynomials stays primitive by reduction at each prime). If a root of an irreducible factor \(f\) has its \(l\)-th power in a different factor \(h\) for a prime \(l\nmid m\), then \(f\mid h(X^l)\). Modulo \(l\) this forces a common factor of \(\bar f,\bar h\), impossible since \(X^m-1\) is separable there. Products of such primes reach all primitive powers. Counting units by prime powers gives \(\varphi(m)^2/m=\prod_{l^e\parallel m} l^{e-2}(l-1)^2\ge1/2\). The roots in the field therefore form a finite cyclic group with order at most \(2d_0^2\). Rational roots are exactly \(\pm1\). \(\square\)

**Theorem 4.2 (substitution with child indicators).** Let \(U\) be the matrix of child indicators, \(C=qA_G\), \(D_i=bI+qA_{H_i}\) using the **total** order for \(b\), \(D_0=\bigoplus D_i,\ R=(zI-D_0)^{-1},\ H=U^t R U\). Then
\[
\begin{aligned}
 B&=D_0+UCU^t,\\
 P(z)&=\prod_i\det(zI-D_i)\det(I-CH),\\
 (zI-B)^{-1}&=R+RU(I-CH)^{-1}CU^tR .
\end{aligned} \tag{4.2}
\]
Thus the largest real root gives the dynamical degree, (3.1) gives the complete height matrix, and (3.3) gives the zeta. For every portrait use the following integral recurrence with \(V_i\) a child column block, and arbitrary initial columns, including the identity.
\[
 V_i(k)=D_i^k V_i(0)+
 \sum_{j=0}^{k-1}D_i^{k-1-j}\mathbf1_i
                \sum_l C_{il}\mathbf1_l^t V_l(j).                   \tag{4.3}
\]
With identity input, subtract the matrices at \(a+k,a\) and use (4.1). With local log input divide by \(k^a\lambda^k\) using the pole exponent of (3.1), then take positive parts for (3.2). For the score map take \(b=1\) in the block, degree and height formulas. The geometric counting claims require the expanding shift. On a singleton the score map is the identity with infinitely many geometric fixed points. These laws require the child responses at their all-ones vectors. Unmarked child spectra alone are not assumed sufficient.

**Proof.** The block formula follows from complete joins. Factor out \(zI-D_0\), using \(\det(I-XY)=\det(I-YX)\) obtained by eliminating either identity block from the matrix with diagonal identities and off-diagonals \(X,Y\). Direct multiplication proves the inverse over the rational function field. Cancel before evaluation. Iterating the inhomogeneous child recursion proves (4.3). The first separating node determines every off-diagonal entry, so the formulas agree under regrouping. \(\square\)

For \(\Psi\), if \(c_l\) counts unrooted simple directed \(l\)-cycles, multiply \(U_{a,k}\) by \(\sum_{l\mid k}l c_l\) before inversion. The zeta uses the resulting \(a=0\) counts. Compute \(c_l\) under substitution by applying the determinant elimination above to \(I-t\operatorname{diag}(y)A\), with the row factors attached also to the left indicator matrix. Sum the squarefree degree-\(l\) coefficients in \(-[t^l]\log\det(I-t\operatorname{diag}(y)A)\). Indeed triangularization or formal differentiation gives \(-\log\det(I-tX)=\sum_{l\ge1}t^l\operatorname{tr}(X^l)/l\). Squarefree terms visit every used vertex once and division erases the choice of start. On a nonempty phase space the degree growth and local heights on each component are unchanged.

**A mixed-return calculation.** Take a base \(C_g\) with a \(C_g\) child, a two-vertex child with one arrow and all other children singleton. Writing \(c_l\) as above,
\[
              \sum_l c_l z^l=z^g+g z^g(2+z)\sum_{a=0}^{g-1}z^a .     \tag{4.4}
\]
The first summand is internal. A mixed simple cycle makes exactly one turn since there is a singleton. It is determined by its directed path in each child. In the cycle child there are \(g\) starting labels at every length from zero to \(g-1\). In the one-arrow child there are two trivial paths and one path of length one. This proves the formula and displays the additional periods introduced by internal steps.

## 5. Arboreal representations, discriminants and calibration graphs

Fix the root, base field and comparison group. At depth \(k\) keep a separate copy of each level even if points repeat. Compare with **all** automorphisms of the regular rooted tree of this depth. We give both the rational root \(\mathbf1\) over \(\mathbb Q\) and the generic root \((t_1,\ldots,t_n)\) over \(\mathbb Q(t_1,\ldots,t_n)\) with independent indeterminates.

**Theorem 5.1.** Write \(m_k=d_n(B^k)=\delta^k/\gcd(\text{entries of }\operatorname{adj}(B^k))\), with positive gcd, and \(W_k=(\delta!)^{(\delta^k-1)/(\delta-1)}\). The branching is \(\delta\) at every vertex. The two indices at level \(k\ge1\) are respectively
\[
        \frac{W_k}{\varphi(m_k)},\qquad
        \frac{W_k}{\delta^k\varphi(m_k)}.                             \tag{5.1}
\]
Both infinite-tree indices are infinite. The level-\(k\) trace discriminant of the finite free torus algebra, up to a Laurent unit over \(\mathbb Z\), is
\[
                    \mathfrak d_k=(\delta^k)^{\delta^k}.             \tag{5.2}
\]
In particular the exponent at \(p\) is \(k\delta^k\operatorname{ord}_p\delta\). These are cover discriminants. Specialization at a nonunit or passage to the integers of a splitting field is a different operation.

**Proof.** Smith reduction shows that every geometric fiber is a torsor for the product of the groups of \(d_i\)-th roots of unity, using \(B\) for one step and \(B^k\) at depth \(k\). All ancestors are obtained by forward iteration. Independent child permutations at each internal vertex give \(W_k\). Over the identity the splitting field is exactly \(\mathbb Q(\mu_{m_k})\), since the last Smith coordinate already realizes a primitive root. Its degree was proved in §4 and all conjugates are in the field. For the generic point, invertible target monomials give another transcendence basis \(y_i\) with the same rational function field. Over the cyclotomic constants adjoin independent roots \(z_i^{d_i}=y_i\). Monomials \(\prod z_i^{e_i}\), \(0\le e_i<d_i\), are independent over the \(y\)-field by clearing denominators and comparing exponents modulo each \(d_i\), and span by reduction and finite-dimensionality of the resulting domain. The constants retain their degree by the same polynomial comparison. All rotations and all cyclotomic conjugations fixing the \(z_i\) occur, and ratios of roots recover the constants. This gives (5.1). Since \(m_k\le\delta^k\), image orders grow at most as \(\delta^{2k}\), whereas the tree orders grow faster, so no finite global index is possible.

Over the Laurent base use the same monomial basis, now free over the ring. Multiplication by a monomial permutes the residue classes with unit coefficients. Its trace vanishes unless the residue is zero, when it is the rank times a unit. Thus the trace pairing is a permutation matrix times units and the rank \(\delta^k\), proving (5.2). In characteristic \(p\) the geometric branching drops by the full \(p\)-part of \(\delta\) by §4. In (4.2) take \(\delta=(-1)^nP(0)\) and use (4.3) for the adjugate gcd. This proves the discriminant and index substitution laws without any regularity of children. \(\square\)

**Corollary 5.2 (explicit profiles).** The following multisets give \(\beta\), hence \(\delta=\prod\beta\), the zeta, and the first input to (5.1). Write \(s_d(X)=X+\cdots+X^d\), \(d_j=(g^j-1)/(g-1)\) in the tower row only.

| Graph | Eigenvalues of \(B\) | \(\lambda_1\) |
|---|---|---|
| \(I(N,d),\ N=qd+1\) | \(b+qs_d(\xi)\), once per \(\xi^N=1\) | \(b+qd\) |
| \(C_g^{\circ m},\ n=g^m\) | \(b+qd_m\) once, and \(b+q(d_j+g^j\xi)\) with multiplicity \(g^{m-1-j}\) for \(0\le j<m,\ \xi^g=1,\ \xi\ne1\) | \(b+qd_m\) |

For the interval \(m_k\) is the least positive common denominator of the coefficients of
\[
             (b+qs_d(X))^{-k}\pmod {X^N-1}.                          \tag{5.3}
\]
For the tower set \(E_j=J_{g^j}/g^j,\ R_g\) the forward shift on \(g\) letters, and \(L_j=(b+qd_j)I_g+qg^jR_g\). Then \(m_k\) is the least common denominator of entries of
\[
 (b+qd_m)^{-k}E_m+
 \sum_{j=0}^{m-1} I_{g^{m-1-j}}\otimes
 \big[L_j^{-k}(I_g-E_1)\big]\otimes E_j .                            \tag{5.4}
\]
These finite rational formulas for every depth include primes dividing the order. No unramified diagonalization rule is needed.

**Proof.** For the interval substitute the cyclic shift for \(X\). Its Fourier vectors \((1,\xi,\ldots,\xi^{N-1})\) are a basis by the Vandermonde determinant and the first row lists the coefficients. For a word of length \(m\), the tower adjacency is the sum over the first differing letter of \(I_{g^{m-1-j}}\otimes R_g\otimes J_{g^j}\). Split functions into constants and those constant on the last \(j\) letters with zero sum in the preceding letter for each prefix. The associated projections in (5.4) before the inverse factors telescope to identity. Earlier-letter joins kill the zero sum, later-letter joins contribute \(d_j\), and the chosen letter contributes \(g^j R_g\). Thus (5.4) is \(B^{-k}\), with the stated eigenvalues. The least denominator of \(B^{-k}\) is its largest forward Smith factor by integral equivalence. This proves the profiles. The score spectrum follows by replacing \(b\) by one, though the expanding-map fixed point assertions need the shift. \(\square\)

## 6. Polarized score heights, reduction and the CH threshold

The unmarked rational height (3.2) is always nonnegative. To compare an individual score with a budget requires an input mark. For a prime \(p\), \(u\in\mathbb N^n\), set \(x_j=p^{u_j},\ H=\sum u_j,\ s_i=(Mu)_i\). For any integer reference \(c\) define a degree-two morphism
\[
 F_{i,u,c}([X:Y])=[a X^2:Y^2],\qquad a=p^{-c} S_D(x)_i=p^{s_i-c}.
                                                                    \tag{6.1}
\]
These are fibers of a single algebraic family over the input torus with a reference character. The same construction on \(S_D^l\) replaces \(s_i\) by \((M^l u)_i\). We use the displayed coordinates for reduction.

**Theorem 6.1 (local and global formulas).** For \(F=F_{i,u,c}\), \(N=2^k\), the homogeneous iterate is \((a^{N-1}X^N,Y^N)\), with resultant \(a^{N(N-1)}\). Its local homogeneous Green function and global canonical height are
\[
 G_v(X,Y)=\max\{\log|aX|_v,\log|Y|_v\},\qquad
 \widehat h_F([X:Y])=\sum_v G_v(X,Y)=h([aX:Y]).                     \tag{6.2}
\]
The affine filled disk has radius and logarithmic-capacity exponential \(R_v=|a|_v^{-1}\), and escape rate \(\log^+(|z|_v/R_v)\). At any positive iterate the exact set of bad primes is \(\varnothing\) if \(s_i=c\) and \(\{p\}\) otherwise.

**Proof.** Multiply the exponent recursion \(e\mapsto 2e+1\) starting at zero. The binary resultant follows by the diagonal Sylvester matrix. Take \(N^{-1}\log\) of the max norm for the local limit, allowing \(\log0=-\infty\). Rational rescaling contributes zero globally since the prime factorization of a nonzero rational gives \(\sum_v\log|t|_v=0\). The limit scales by two under \(F\) and differs from ordinary height by at most \(\sum_v|\log |a|_v|\). Any two such scaling functions with bounded difference agree by iteration and division by \(2^k\). This is the Call–Silverman height here. Over the rationals bounded ordinary height bounds numerator and denominator in lowest terms by exponentiating the bound, giving Northcott finiteness for each fixed fiber. Multiplication by \(a\) conjugates the affine dynamics to squaring, so the rational preperiodic points are \(0,\infty,\pm1/a\), by the rational roots of unity calculation.

The affine iterate formula gives the disk and escape rate directly. To verify capacity as transfinite diameter, rescale to the unit disk over \(\mathbb C\) or the algebraic closure of the local field. For \(m\) points take \(\prod_{i<j}|z_i-z_j|^{2/(m(m-1))}\). Over \(\mathbb C\) the Vandermonde determinant is at most \(m^{m/2}\) by orthogonalizing its rows, with equality on the \(m\)-th roots by orthogonality. Thus the supremum tends to one. Non-Archimedean distances are at most one and one can choose \(m\) distinct roots of unity of common order prime to the residue characteristic with all distances one. Indeed a nonidentity such root cannot be \(1+\epsilon\), \(|\epsilon|<1\), since the linear term strictly dominates higher terms. Scaling gives \(R_v\). For reduction scale the two homogeneous coefficients to have minimum valuation zero. Both survive precisely when their orders coincide, otherwise the reduction has a common zero. This proves the bad-prime statement, including for the iterates. \(\square\)

**Theorem 6.2 (exact threshold).** With \(u\ne0\), set \(F_i=F_{i,u,0}\) and define the relative height
\[
 \mathcal D(u)=H-\min_i\frac{\widehat h_{F_i}(1)}{\log p}
      = H-\min_i s_i,\qquad
 v=\sup_{u\ne0}\frac{\min_i\log R_{p,i}}{H\log p}.                   \tag{6.3}
\]
Here \(R_{p,i}\) refers to \(F_i\). The following conditions are equivalent.

1. \(v\le1\).
2. \(\mathcal D(u)\ge0\) for all \(u\), equivalently at least one shifted disk at reference \(H\) has \(p\)-adic capacity at most one.
3. For each positive rational \(\epsilon\) and real \(C\), only finitely many integral input marks have \(\mathcal D(u)+\epsilon H\le C\).
4. For every \(u\) there are a row \(i\) and a reference \(0\le c\le H\) such that \(p\) is absent from the bad set of \(F_{i,u,c}\).

Without the \(\epsilon H\) term finiteness for every \(C\) is equivalent to \(v<1\). Under any of 1–4 positive tightness means precisely that some **strictly positive** integral mark has \(\mathcal D=0\). At this mark every reference-\(H\) fiber has good reduction everywhere and capacity one at every place. All such marks are multiples of one primitive vector.

**Proof.** Formula (6.2) gives \(\widehat h_{F_i}(1)=s_i\log p\) and \(\log R_{p,i}=s_i\log p\). Normalized rational inputs are dense by rounding. A rational maximizing law also exists. Indeed maximize \(t\) under \(Mw\ge t\mathbf1,\ w\in\Delta,\ 0\le t\le q\). On the optimal face maximize successive coordinates to obtain an extreme point. The active equalities have full rank since otherwise a small two-sided perturbation preserves feasibility. Solving them gives rational coordinates. This proves (6.3) and the attained rational form. Conditions 2 and 4 both say some \(s_i\le H\), the latter by scanning the unique good reference of each row. Under 2 the perturbed bound implies \(H\le C/\epsilon\). Under a violation, choose a rational \(\epsilon\) smaller than the fractional excess and take all positive multiples of the witness. They form, in particular, an infinite doubling trajectory of marks with perturbed height below zero. The strict statement follows from \(\mathcal D\ge(1-v)H\) and multiples of an attaining mark. At positive equality (1.2) gives all assertions, including uniqueness up to scale by clearing denominators. \(\square\)

This is a Northcott property of a **relative** height on varying marks. Ordinary fiberwise finiteness holds irrespective of CH. For the linear projective score \([M^l]\) itself, first remove the content \(c_l=\gcd_{ij}(M^l)_{ij}\). The bad primes in these coordinates are the prime divisors of \(\det(M)^l/c_l^n\). In particular \(c_1=1\). A primitive matrix is good exactly when it is invertible modulo the prime, since a singular reduction has a projective kernel. Section 10 shows that even the full list for all \(l\) can miss equality. Likewise a single shifted bad set in (6.1) forgets the sign of \(s_i-c\). The varying references in condition 4 supply the missing order.

For substitution, \(s_{i,j}=(M_{H_i}u_i)_j+q\sum_{i\to l}H_l\) with \(H_l=\mathbf1^tu_l\). Thus the external term multiplies the child's coefficient by that prime power, adds its logarithm inside the first term of (6.2) and scales the radii inversely in local absolute value. For higher score iterates use (4.3) with \(b=1\). This is also the substitution rule for the resultants in Theorem 6.1.

## 7. Two weighted CH criteria

Choose a nonempty induced support \(X\) and a substitution presentation down to singleton leaves. All internal nodes have at least two children, with strong base digraphs. A node law is a probability on its children. Multiply the successive probabilities along each path to obtain the law \(p\) on \(X\), extended by zero. At a leaf the conditional law is a point mass. Neither test takes adjustable transition weights.

**Support lemma.** Suppose \(p\) is positive exactly on \(X\), \(M^tp\le\mathbf1\) and the exterior inequalities are strict. Then \(v\le1\). Equality holds exactly when
\[
 M_X^tp_X=\mathbf1,\qquad w_X=M_X^{-1}\mathbf1>0,\qquad
 q\,w_X(O_z\cap X)\ge1\quad(z\notin X).                               \tag{7.1}
\]
The primal is then unique, extended by zero. If the exterior row tests are strict, the dual is unique too.

**Proof.** At equality pairing forces the primal onto \(X\), and every row in \(X\) binds. Invertibility and the adjugate congruence give the positive inverse vector there. Thus every internal column binds. Conversely the first two equations give \(\mathbf1^tw_X=p_X^tM_Xw_X=1\), and the remaining comparisons give primal feasibility. Strict exterior scores force all optimal dual mass onto \(X\). \(\square\)

For a node with base \(A_0\), law \(\nu\), and a head in child \(j\), the load within the node equals
\[
        q\sum_{i\to j}\nu_i+\nu_j\,(\text{conditional child load}).    \tag{7.2}
\]
By induction node ceilings suffice, and since all masses are positive, all leaf loads bind exactly when every node column binds. This identity also applies to row scores with arrows reversed.

### 7.1. Criterion H from local escape and collisions

At every node require primitive adjacency \(A_0\) with radius \(\rho>1\). Use the **unshifted** adjacency monomials \(F_{A_0}\). At infinity let \(x(j)\) have coordinate \(j\) equal to 2 and all others one. Read the limiting growth
\[
 h_j=\lim_{l\to\infty}\frac{\sum_i\log^+|(F_{A_0}^l x(j))_i|_\infty}
                              {\rho^l\log 2},\qquad
 \nu_j=h_j/\sum_i h_i .
\]
This is a local Green function even if \(A_0\) is singular, since only the torus recurrence is used. Apply the two tests
\[
 \boxed{\ (1+q\rho)\max_j\nu_j\le1\quad\text{at each node},\qquad
 q^2|S_z|\sum_{i\in S_z}p_i^2<1\quad(z\notin X),\quad S_z=I_z\cap X.\ } \tag{7.3}
\]
The last sum is the probability of collision inside \(S_z\) of two independent samples from the Green law. It penalizes mixing different escape coefficients at one head.

**Theorem 7.1.** H implies \(v\le1\). Equality holds precisely when every node of order \(m\) has constant indegree \((m-1)/q\), the inverse input in (7.1) is positive, and its exterior row tests hold. Positive tightness occurs exactly when these equality conditions hold with \(X=V\).

**Proof.** The primitive limit from §3 gives \(h_j=\mathbf1^tr\,\ell_j\) with \(\ell^tr=1\). Thus \(A_0^t\nu=\rho\nu\) and the node loads are exactly \((1+q\rho)\nu_j\). They all bind exactly for uniform \(\nu\) with \(m=1+q\rho\), equivalent to the indegree condition by the positive left eigenvector. Cauchy–Schwarz gives \(q^2p(S_z)^2\le q^2 |S_z|\sum_{S_z}p_i^2\). Apply (7.2) and the support lemma. \(\square\)

### 7.2. Criterion Z from the pole of a tilted return zeta

Use on each strong base of order \(m\) the directed walk shift, whose periodic points are closed vertex words with a marked start. Its weighted zeta and first-pole law are
\[
 \mathcal Z(t,y)=\exp\sum_{l\ge1}\operatorname{tr}((\operatorname{diag}(y)A_0)^l)t^l/l
       =\det(I-t\operatorname{diag}(y)A_0)^{-1},\quad
 \pi_i=\lim_{t\uparrow1/\rho}(1-\rho t)\,
                   \left.\partial_{y_i}\log\mathcal Z(t,y)\right|_{y=\mathbf1}.         \tag{7.4}
\]
Use \(\nu=\pi\). Put \(k_j=|I_j|\) within the base, \(K_j=1+qk_j\), \(V_j=m(1+q^2k_j)-K_j^2\). Require
\[
           \boxed{\ K_j+\sqrt{(m\sum_i\pi_i^2-1)V_j}\le m
                             \quad\text{at every node and head}.\ }  \tag{7.5}
\]
For an exterior head \(z\), at the **root** put \(a_i=p(S_z\mid H_i)\) for the conditional predecessor probability in child \(i\), \(C=(m+1)^g\). Require
\[
       \boxed{\ \rho(\operatorname{diag}(C^{q a_i-1})A_0)<\rho(A_0).\ } \tag{7.6}
\]
Equivalently the first positive pole of the tilted zeta moves strictly outward. For a single leaf require all \(S_z\) empty. Unlike a single shortest-period moment, (7.6) compares exponential growth rates over arbitrarily many returns.

**Theorem 7.2.** Z implies \(v\le1\). Equality holds precisely when every node has uniform pole law and constant indegree \((m-1)/q\), and the inverse input and exterior tests of (7.1) hold. Positive tightness is exactly this case with \(X=V\).

**Proof.** The trace identity of §4 proves (7.4). Marking one visit cancels the divisor \(l\), giving the \(i\)-th diagonal of \((I-tA_0)^{-1}-I\). Simplicity of the positive eigenvalue in §3 gives \(\pi_i=r_i\ell_i>0\) with \(\ell^tr=1\), even for an imprimitive node. This also proves the first-pole assertions since \(\det(I-tA_0)\) has no smaller positive zero.

For score column \(c_j\), separate its mean \(K_j/m\) and write the residual pairing as \((\pi-\mathbf1/m)^t(c_j-K_j\mathbf1/m)\). Cauchy–Schwarz gives (7.5) as an upper bound on \(m\pi^tc_j\) by its left side. If all loads are one and \(\pi\) is nonuniform, every centered column must be proportional to \(\pi-\mathbf1/m\). The score matrix would have rank at most two. It is invertible and \(m\ge g\ge3\) by strength and freeness. Thus \(\pi\) is uniform, and the stated indegrees are necessary and sufficient for binding in this case.

To control an exterior head use \(P_{ij}=(A_0)_{ij}r_j/(\rho r_i)\). This is stochastic with stationary law \(\pi\) by direct multiplication. Put \(d_i=C^{q a_i-1}\) and let \(v'>0\) be a right Perron vector of \(\operatorname{diag}(d)P\) with eigenvalue \(\theta\). Taking logarithms of the eigen-equations and averaging gives
\[
 \log\theta\ \ge\ \sum_i\pi_i\log d_i+
 \sum_{ij}\pi_i P_{ij}\log v'_j-\sum_i\pi_i\log v'_i
 = (q p(S_z)-1)\log C.                                               \tag{7.7}
\]
Here concavity of log follows by its negative second derivative. The middle terms cancel by stationarity. By diagonal similarity \(\theta\) is the ratio in (7.6), so the exterior load is strictly below one. Equations (7.2) and (7.1) finish the proof. \(\square\)

Two useful exact ways to bound the pole are as follows. A single return of length \(l\) and product of tilted entries \(W\) gives radius at least \(W^{1/l}\) for the tilted **matrix**, by applying its \(l\)-th power to a positive Perron vector. Conversely if every simple cycle has mean of the exponents \(q a_i-1\) at most \(-\eta<0\), erase simple cycles from any walk. At most \(m-1\) edges remain, so its product is bounded by \(C^{m(q+\eta)} C^{-\eta l}\) for length \(l\). Sum over walks and take \(l\)-th roots of the largest row sums to get a spectral radius at most \(C^{-\eta}\rho\). The root limit follows by sandwiching row sums with a positive Perron vector. These two bounds involve no transcendental evaluations.

On \(I(qd+1,d)\) with \(d\ge2\) the laws are uniform and both criteria bind. Primitivity follows since length-\(l\) sums fill the interval \([l,ld]\), eventually covering every residue. On \(C_g\) the pole law is uniform and Z binds even though H lacks a primitive limit. On towers all the node equalities propagate by (7.2). The next separation avoids any reliance on absent periods or failure of primitivity.

## 8. Incomparable criteria on strong prime graphs

For arbitrary \(K\ge1\) choose
\[
 T=q^{2K},\quad d=(g+1)T,\quad s=qd+1,\quad c=s/g,\qquad
 r\in\{2,3\},\quad h=qr+1,\quad R=hs.                                \tag{8.1}
\]
Here \(r\) is an interval width, independent of the cutoff. Since \(T\equiv d\equiv1\bmod g\), \(c\) is integral. We have \(c>6\) from \(q^3(q+2)/(q+1)>6\), and \(c<d\). Expand slot 0 of \(I(h,r)\) to \(I(s,d)\), leaving slots \(1,\ldots,h-1\) singletons. Call this core \(X\). Write \(S\) for the \(c\) labels of slot 0 divisible by \(g\). Add mutually nonadjacent exterior vertices as follows. Every one sends to **all** slots \(r,\ldots,2r\) and has exactly the listed predecessors.

| Family | Exterior predecessor sets | H | Z | Least feasible dual denominator |
|---|---|---|---|---:|
| \(D_2\) | \(S\cup\{1\}\) | fails | passes | \(R\) |
| \(D_3\) | \(\{1,2\}\) and \(S\), separately | passes | fails | \(R\) |

**Theorem 8.1.** Both graphs are strong, prime, irregular in each direction, nonnormal and \(q\)-free. Both have value one and unique laws. The failures in the table hold over **all** admissible supports and trees. At fixed \(q\) these are infinite families.

**Proof of structure.** The core is strong and each exterior vertex has entrances and exits there. Count forward advances of slots. An exterior passage of length two advances positively by at most \(2r\), an ordinary outer step by at most \(r\), and inner steps by zero. Any mixed return advances at least \(h\), impossible in \(q\) steps. Internal freeness is known. The exterior vertices have outdegree \(r+1\), while a core vertex preceding slot 0 sends to at least \(s\) vertices. Interior slot-0 indegrees are \(d+r\), larger than the exterior indegrees. In \(D_2\) the exterior indegree is \(c+1>3\), in \(D_3\) one exterior indegree is two against outdegree four. Thus the diagonals of \(A^tA\) and \(AA^t\) differ.

A module is a set seen uniformly by each outsider in both directions. First \(I(qb'+1,b')\) is prime for \(b'\ge1\). In a proper nonempty module choose a member \(u\) followed by an outsider \(u+1\). Every member hits that outsider, placing all in \([u+1-b',u]\) cyclically. The earliest member \(w\) there is the only one hit by the outsider \(w-b'\), since \(2b'<qb'+1\). Thus there is just one. A module intersected with \(X\) gives a core module. Its touched slots form a base module by testing missed slots. If all are touched, an omitted core vertex hits a member in the next slot and misses one in the previous slot. In one slot use primeness there. Accordingly the only possible proper nonsingleton core module is slot 0.

The full core forces every exterior vertex by its partial incidence. A module meeting a single slot cannot also contain an exterior vertex, because each such core member receives from \(r\) complete other slots outside the module and no exterior vertex does. Slot 0 itself is split by \(S\). The two exterior vertices when present have different predecessor sets. This proves primeness.

**Saddle and support.** Give each slot mass \(1/h\), splitting slot 0 uniformly, and give the exterior zero. Denote this law by \(w\). By (7.2) and its outgoing version all core scores and loads are one. Exterior scores are \(q(r+1)/h>1\) and exterior loads at most \(q(r-1+1/g)/h<1\). Thus \(p=w\) is a matching dual. Strict inequalities in both directions and invertibility give uniqueness. The smallest positive entry is \(1/R\), and all entries are integer multiples of it. This proves the denominator assertion and excludes uniform duals even on arbitrary subsets. Any successful support for either criterion must be exactly \(X\), since its dual is positive on precisely its support.

In a substitution presentation of \(X\) each root child is a module. Thus the root either has all singleton children or uses slot 0 as one child. In the former case equality in either theorem forces uniform root mass, impossible by uniqueness. In the latter case the inner interval is itself prime. Both displayed nodes are primitive regular with radii greater than one, so all node tests hold with the displayed masses.

**Exterior calculations.** In \(D_2\) the left side of the quadratic comparison is
\[
           \frac{q^2(c+1)}{h^2}\left(1+\frac{c}{s^2}\right)>1          \tag{8.2}
\]
since \(h/q\le5/2\) and \(c>6\). For Z the only nonzero \(a_i\) are \(a_0=1/g,\ a_1=1\). A simple cycle visits each at most once and has length at least \(g\). The exponent sum is at most \(q(1+1/g)-g=-1/g<0\). The finite cycle bound after (7.7) proves (7.6).

In \(D_3\) the quadratic quantities are \(4q^2/h^2\) and \(q^2/(gh)^2\), both strictly below one. For the head with predecessors \(1,2\), take the cycle from 1 with a step of size one followed by \(q\) steps of size three, closing after a single wrap. The product is \(C^{2q-g}=C^{q-1}\), so the tilted matrix has radius at least \((h+1)^{q-1}>3\), above the unweighted radius three. This defeats (7.6). Finally \(s\) increases without bound with \(K\). \(\square\)

## 9. Comparisons and their exact scope

### 9.1. Uniform, divisor, covering and skeleton tests

The following comparisons use the original graphs of §8. We spell out the necessary implications of the earlier tests to make the exclusions self-contained.

| Test or information | Outcome on both sharp families |
|---|---|
| Uniform dual on any subset | impossible |
| Pillar 54 Theorems 5 and 6 | rank-one and small rooted class-number hypotheses fail |
| Pillar 54 circular matching covers, Theorems 7–8 | no such presentation |
| Pillar 65 harmonic tree with all labels | impossible, even with variable lengths |
| Pillar 65 divisor system in dimension \(b'\) | possible exactly for \(R\mid b'\), in particular impossible in the graph's own cycle dimension |
| Pillar 24 finite summaries at precision \(K\) | also realized by strict companions |
| Unrestricted auxiliary stars or full labeled inverse | no exclusion possible |

In Pillar 54 the rank-one hypothesis supplies for each row some nonnegative integral representative of fixed mass containing that row. Its forbidden divisor sums say that no representative puts \(a\) chips at a head and \(b'\) chips on predecessors with \(a+qb'\) exceeding the budget, at most the mass. Indeed the remaining chips form the effective remainder in that sum. Normalizing and averaging these representatives gives a full-support feasible dual, impossible here.

For every root there are at least \(2^{s-2}>3\) spanning trees directed to it. Anchor at the root in slot 0 if possible, otherwise choose a shortest path from the slot to the root. It never revisits the slot. From vertices at forward distances \(2,\ldots,s-1\) to the anchor choose independently step one or two toward it, and from distance one take one. Route remaining vertices by decreasing distance to the constructed set. These choices count toward the rooted cofactor of \(\operatorname{diag}(A\mathbf1)-A\). Expand the deleted matrix in rows \(e_i^t-e_j^t\) with the root column removed. A cycle gives dependence, and every tree triangularizes with diagonal one by distance. The cofactor equals the order of the presented finite group by Smith reduction. This excludes the bound three.

A matching cover with \(k\) sheets over a circular base with loops repeats each degree pair a multiple of \(k\) times, by local bijection. For \(r=3\) the head of indegree two is unique. For \(r=2\) the exterior pair \((c+1,3)\) in in/out order is unique. Indeed core slot-0 indegree is \(d+2\), and the only ordinary singleton with three exits is slot 1, of indegree \(s+1\). A single sheet would give a simple directed circle since loops and parallel arcs are excluded, also impossible. These exclusions concern the actual CH hypotheses of Pillar 54. Its Iwasawa calculations are invariants, not a general sufficiency test. Section 10 gives an additional exact tower blindness comparison.

In the harmonic tree of Pillar 65, the row probabilities interpolate the boundary indicators linearly on edges and are weighted neighbor averages internally with positive conductances. The maximum principle follows by propagation of a maximum to a leaf. Thus every occurring label has positive mass at each nonleaf and probabilities sum to one. The connected sublevel hypothesis for the column loads with pairwise intersection gives a common point. Indeed root the tree and choose the deepest of the nearest points of those closed subtrees. Each nearest point lies on the root path to every point of its subtree, so pairwise intersections put the chosen point in all. No leaf law is feasible here and no full-support law is feasible. This rules out every all-label certificate. Even a unit star with omitted or repeated labels requires at least \(R\) leaves. Every core label must occur by uniqueness. Each head has at least two safe core labels outside its predecessor set (for a core head take itself and a core successor, and for exterior heads use two exit slots). Connected sublevels therefore contain the center. Its uniform leaf law has denominator dividing the number of leaves.

For the divisor test the relevant spaces \(V_i\) span dimension \(b'\), with \(d(U)=\dim\sum_{i\in U}V_i\). The missing-class condition implies \(d(\{j\})+q d(I_j)\le b'\). Here is the dimension argument in the unit-edge model with collapsed vertex marks. In cycle coordinates a point on an edge at fraction \(t\) contributes \(t u_e\) modulo the period lattice, where \(u_e\) is the functional reading that edge on integral cycles. A dependent list of \(k\) directions spans at most \(k-1\) basis directions from the list. Every real combination reduces to coefficients in \([0,1)\) on this sublist because each full edge joins equal vertex marks. Hence it is represented by at most \(k-1\) points and can be padded at the origin. Subtracting the origin could not destroy effectivity. The test uses bases for the diagonal and \(q\) isometric copies of the incoming span, giving the claimed bound. Order the labels and give each its dimension increment divided by \(b'\). These masses telescope to one and sum on \(U\) to at most \(d(U)/b'\), since earlier outside spaces can only decrease increments by the intersection formula. This is a feasible dual, forcing \(R\mid b'\).

Conversely any grid law of denominator \(b'\) works on a bouquet of \(b'\) oriented \(g\)-cycles sharing the origin. The graph is free and each vertex mark collapses under outgoing firing by following the single exits toward the origin. Allocate petals disjointly to labels in proportion to the integer masses, marking the first edge on each petal. The \(k\) incoming petals at a head admit \(q-1\) additional disjoint copies avoiding the diagonal petals by the load inequality. Rotate those \(q\) groups in parallel and fix the rest. Halfway points on the resulting distinct petals give a nonzero phase on each listed circle, needing at least one point per such circle. After subtraction the degree is too small, proving the required missing class, also for the empty list. This proves the exact dimension statement.

For the original graph the undirected cycle dimension is \(|E|-|V|+1\), by choosing a spanning tree and one independent cycle per remaining edge. There are \(r-1\) exterior vertices. Counting internal, base, expanded join and exterior arcs gives
\[
 |E|=sd+rh+2r(s-1)+c+(r-1)+(r-1)(r+1),\qquad
 |E|-|V|+1=s(d+2r-1)+c+r(r-1)g.                                     \tag{9.1}
\]
Now \(qc/g>q^3(1-1/g^2)\ge64/9>6\) by (8.1). Thus \(0<c+r(r-1)g<s\). Even the natural dimension is excluded. With unrestricted lengths and omitted labels a star realizes any feasible law by assigning reciprocal positive masses as lengths, duplicating a singleton if necessary. The center has the desired harmonic measure and its safe sublevels are connected by linear interpolation. This proves the limit on unrestricted separation, as does the bouquet construction for arbitrary rational laws.

### 9.2. Arbitrary finite precision in Pillar 24

**Theorem 9.2.** In each family replace the inner width \(d\) by \(T\) without changing any labels or joins. The companion remains strong, prime, two-sided irregular, nonnormal and free, and has \(v<1\). Modulo \(q^K\) the data in (9.2) agree entrywise where labeled.
\[
 M^{-1}\mathbf1,\quad M^{-t}\mathbf1,\quad
 \mathbf1^tM^{-1}\mathbf1,\quad\operatorname{diag}M^{-1},\quad\det M. \tag{9.2}
\]
The same holds for the rooted adjacency moments and coefficients of \(\det(I-tA)\) through order \(K\).

**Proof.** The interval primeness proof works whenever \(2T<s\). The other module and mixed-return proofs are unchanged. Exterior degree imbalance persists, as do large outdegrees before slot 0 and small ordinary singleton indegrees compared to the indegree at slot 1. The old dual now has strict slack on all inner columns as well as the exterior. At equality a primal must vanish there and every core row must bind. Restoring the deleted inner arcs changes none of its scores, so original core invertibility would force the old positive core input, impossible.

Partition slot 0 by residues modulo \(g\), leaving all other vertices singletons. The internal row counts to each class for the two widths differ by \(T\), since \(d-T=gT\). The same is true for transposed counts. Both partitions are equitable in both directions by cyclic translation through \(g\) and class-constant exterior incidence. Powers therefore agree on class-constant inputs modulo \(T\) in either direction. A rooted walk leaving the interval and returning contributes through the class quotient. At an inner root in class \(i\) its count at length \(l\) is
\[
       ((Q^l)_{ii}-(Q_0^l)_{ii})/c,                                 \tag{9.3}
\]
where \(Q\) is the row-count quotient and \(Q_0\) the internal part. Indeed after the last entrance all vertices of the entered class are available uniformly and internal transitions preserve class constancy on the receiving side. Thus the class total divides equally. Since \(gc=s\equiv1\bmod q\), division by \(c\) loses no \(q\)-precision. Outside roots use \(Q^l\) directly.

Internal rooted counts for width \(w=d,T\) sum, over positive turns \(t\) with \(ts\le lw\), the terms
\[
           (-1)^a\binom la\binom{ts-aw-1}{l-1},\qquad ts-aw\ge l.     \tag{9.4}
\]
Indeed subtract one from each step, exclude coordinates at least \(w\) by inclusion-exclusion, and count weak compositions by separators. For \(l=1\) there are no terms. Otherwise \(1\le t<l\) and the upper argument is \(t-1\bmod T\), so the falling numerator contains a multiple of \(T\). Hence \((l-1)!\) times each rooted difference is divisible by \(T\). For coefficients \(f_l\) of \(\det(I-tA)\), logarithmic differentiation gives \(lf_l=-\sum_{a=1}^l f_{l-a}\operatorname{tr}A^a\). Subtracting and inducting shows \(l!\) times the coefficient difference is divisible by \(T\), since \((l-1)!\) covers either earlier factorial. For each prime \(p\mid q\), \(\operatorname{ord}_p(K!)=\sum_{i\ge1}\lfloor K/p^i\rfloor<K\) by counting multiples and summing a geometric series. Thus at least \(K\) base-\(q\) digits remain. Evaluate the polynomial at \(-q\) and the finite inverse series \(\sum_{j<K}(-qA)^j\bmod q^K\) to get (9.2). \(\square\)

### 9.3. Why the complete residue test cannot be excluded here

The full labeled inverse already recovers \(A\) from \(M^{-1}\equiv I-qA\bmod q^2\) by binary entries. There is a stronger reason on these families. Every nonempty induced graph satisfies the weighted bound, including on the strict companions.

First take a free graph in circular order whose out-neighborhoods are initial forward intervals. This property persists under deletion of vertices. A sink gives a point dual. Otherwise send every vertex to its last successor, and take a cycle of this function of length \(k\). Unwrap it on the infinite repeated order for \(t\) whole turns. Its half-open segments (exclude tail, include head) cover each vertex \(t\) times. If \(qt\ge k\), by averaging the sums of \(q\) successive advances around the repeated cycle, some \(q\) advances complete a turn. Stop at the first crossing and shorten the last step to the starting label, possible by the initial-interval property. This contradicts freeness. Hence \(1+qt\le k\), and uniform mass on the chosen cycle has loads at most \((1+qt)/k\).

Enlarge the exterior incidence of §8 to all slots \(0,\ldots,r-1\) at each exterior head. This preserves the mixed-return proof. The enlarged graph is a substitution into the circular base with a single new slot immediately after \(r-1\), sending to \(r,\ldots,2r\). The base has initial forward intervals. The new child is independent and the other nontrivial child is a circular interval. Induced subgraphs are substitutions after discarding empty slots. Apply (7.2) and then decrease entries to recover any original induced graph. This proves the assertion. In particular no induced graph can meet the exact initial vector requirements of Pillar 24 Theorem 7, namely \(x=M^{-1}\mathbf1>0\) with \(\sum x_i<1\) and a positive transposed vector. Normalizing \(x\) alone would already violate the bound. The finite-summary separation in Theorem 9.2 concerns information about equality. A claim that the complete arithmetic criterion fails on these families would be false.

## 10. Integral conjugacy, blindness and minimal recovery

Here the unmarked observations are the zetas of \(\Phi\) and \(\Psi\), the entire finite torus portraits and the height (3.2) on rational points, with the same component height on the phase lift. We can even give the observer all coordinate totals of each pullback, namely \(\mathbf1^tB^l\). The input-specific bank (6.1) is a marking and is excluded from the blind data.

### 10.1. A simultaneous switch

Take a core \(C_g\) with labels \(0,\ldots,g-1\). Use core indices modulo \(g\), so 3 may represent 0. Add \(u,x,y,c,d,e\) and \(k\ge1\) pairs \(a_j,b_j\). Add \(0\to u\), and use the exit sets in (10.1) for the extra rows.
\[
\begin{array}{c|l}
 u &1,2,c,d,\text{ all }a_j,b_j\\
 x &2,3\\
 y &1,2\\
 c &1,3,x,y\\
 d &1,2,3,x\\
 e &1,2,3\\ \hline
 a_j,\ b_j\quad(j\notin J)&(1,2,x,e),\quad(1,3,y,e)\\
 a_j,\ b_j\quad(j\in J)&(1,x,y,e),\quad(1,2,3,e)
\end{array}                                                         \tag{10.1}
\]
Here \(J\subseteq\{1,\ldots,k\}\) specifies the switches. Write \(D^+\) for \(J=\varnothing\), \(D^-\) for a nonempty switch. We have retained the core and the first switch mechanism of Pillar 54. The additional rows supply an integral conjugator and make it commute with outdegrees.

**Theorem 10.1.** All these graphs are strong and free. For \(k=1\) both are prime. For every \(k\) the two signs are nonisomorphic and non-opposite. Their exact game values are
\[
     v(D^+)=1,\qquad v(D^-)=\frac{g}{g+f_g}<1,\qquad
     f_i=\frac{1-(-1/q)^i}{g}.                                       \tag{10.2}
\]
They agree on all unmarked observations above, including pointwise equality of the local functions (3.2). The level profiles (5.1)–(5.2), the bad-prime sets of every linear projective iterate and the rooted groups along the cyclic tower below agree as well.

**Graph proof.** Every exterior vertex can be reached from 0 and returns to the core. The exterior part is acyclic. Every excursion from 0 to label \(j\in\{1,2,3\}\) takes at least \(j\) steps. Closing along the core thus needs at least \(g\), including when 3 is 0. Every simple cycle passes through 0 since deleting it leaves a directed acyclic graph. The maximum outdegree is \(2k+4\) while label 1 has indegree \(2k+6\), excluding opposition. The two signs differ in value as proved next.

For \(k=1\), two core members of a module force the whole core by primeness of the circle. This forces \(u\), then \(a,b,c,d\), then \(x,y,e\), by partial incoming incidences from the included set. With just one core member its core predecessor would have to hit the entire module, leaving only the pair \(\{1,u\}\), distinguished by \(a\). Without core members all incidences to the core must agree. In the plus graph the only possible nonsingleton classes are \(\{a,y\},\{b,c\},\{d,e\}\). They are distinguished respectively by \(u,x,u\). In the minus graph the only nonsingleton class is \(\{b,d,e\}\). The outsider \(u\) separates \(e\) from the other two, and \(x\) separates \(b,d\). This proves primeness.

**Saddle proof.** In the plus graph uniform core laws work because each exterior row has two or more distinct core exits, and the only exterior load from the core is \(q/g\) at \(u\). In the minus graph select a switched \(a_j=a\). Use the unnormalized weights in (10.3), with all unlisted entries zero.
\[
\begin{array}{c|ccc}
 &0&i,\ 1\le i<g &a\\ \hline
 w&f_g& f_i &0\\
 p&0&f_{g-i}&f_g
\end{array}                                                         \tag{10.3}
\]
Indeed \(f_0=0,\ f_i+q f_{i+1}=1\). The minimum among \(f_1,\ldots,f_g\) is uniquely \(f_2=(q-1)/q^2\) by alternating decreasing deviations from \(1/g\), and \(2f_2\ge1/q\). Thus two distinct core exits score strictly above one. Each switched \(a_j\) scores \(q f_1=1\). Core rows score one except row 0 with \(1+f_g\). Core loads are one by the recursion, including the mass from \(a\) at 1. Exterior positive loads are \(f_g\) at \(a\) and \(q f_g=1-f_{g-1}<1\) at \(x,y,e\). Both masses sum to \(1+f_g/g\) by summing the recursion. Normalizing gives (10.2).

**Conjugacy proof.** With \(A\) the plus matrix and \(A'\) the switched one, put
\[
 t=\sum_{j\in J}(e_{a_j}-e_{b_j}),\quad z=e_c-e_d,\quad T=I+tz^t .
\]
Here \(e_i\) means a coordinate vector. Then \(z^tt=0,\ At=0,\ z^t A=e_y^t-e_2^t\) by (10.1). Consequently
\[
 T^{-1}=I-tz^t,\qquad A'=TAT^{-1},\quad B'=TBT^{-1},\quad
 (B')^l-B^l=tz^t(B^l-b^l I).                                        \tag{10.4}
\]
The final identity uses \(B^lt=b^lt\). Both \(T\mathbf1=\mathbf1\) and \(\mathbf1^tT=\mathbf1^t\). Thus all column totals of \(B^l\) agree. \(F_T\) is a torus automorphism over every field and conjugates both the shifted and the score systems. This gives equality of the zetas and an isomorphism of every finite torus functional graph, including the entire preperiodic trees. No extension of this inverse monomial coordinate change over zero coordinates is asserted.

In \(\det(I-z_0 A)\) no two simple cycles can occur simultaneously on disjoint vertex sets, since all pass through 0. Permutation expansion thus gives \(1-\sum_l c_l z_0^l\) (a cycle of length \(l\) contributes sign \((-1)^{l-1}(-1)^l\)). Similarity preserves every \(c_l\). Matching cycles by length and aligning a chosen start extends the conjugacy to \(\Psi\). The same similarity for \(M^l\) preserves the gcd of entries and determinant, proving the reduction assertion. The Smith factors of every \(B^l\) agree by integral equivalence, giving the tree and discriminant claims.

The left Perron vector satisfies \(\ell^tt=0\) since \(At=0\) and \(\rho(A)>0\). Therefore the new normalized projector is \(Tr\ell^t\), with \(\mathbf1^tTr=1\). Its right factor \(Tr\) is positive by simplicity and the normalization. Thus \(\ell\) is literally unchanged and (3.2) agrees for the same input at every place. This proves equality of spectra even with multiplicities on rational points.

In fact the projective max-norm version, obtained by replacing the sum of positive parts by their maximum, also agrees. Normalize a right adjacency vector by \(r_1=1\), and put \(L=\rho(A)>1\). The strict inequality follows by pairing \(A\mathbf1\ge\mathbf1\), strict somewhere, with a positive left vector. Along the core \(r_2=L,\ r_3=L^2\). From (10.1) one obtains
\[
\begin{aligned}
 r_x&=1+L,\quad r_y=1+1/L,\quad r_e=1+L+1/L,\\
 r_c&=L+1+3/L+1/L^2,\quad r_d=L+2+2/L,\\
 r_{a_j}+r_{b_j}&=L+4+6/L+3/L^2,\quad
 r_u=4+8/L+11/L^2+4/L^3+(k-1)(r_{a_j}+r_{b_j})/L .
\end{aligned}                                                       \tag{10.5}
\]
Indeed divide the sum of the displayed exits by \(L\) in the order \(x,y,e,c,d,\) pairs, \(u\). Either member of any pair is bounded by \(L+2+4/L+2/L^2\) by the same substitution. For \(L\ge3\) this is below \(L^2\) (true at three with increasing difference). For \(1<L\le3\) it is below \(r_u\) since \(2-L+4/L>0\). Hence no changing coordinate achieves the maximum, and the coordinate sum used for normalizing is unchanged. This proves the max-norm assertion.

**Cyclic towers.** The outdegree diagonal commutes with \(T\), because all coordinates involved in the shear have outdegree four. Thus the outgoing Laplacians are integrally similar. Give only \(0\to u\) voltage one and all other arcs zero in \(\mathbb Z/m\). The lifted adjacency in sheet order is \(I_m\otimes A+(R_m-I_m)\otimes e_0e_u^t\). It is strong since at 0 there is a closed walk shifting the sheet by one and the base is strong. The matrix \(I_m\otimes T\) conjugates these adjacencies and Laplacians since the correction is fixed. Deleting any one root over 0 on both sides still gives integral similarity, as its coordinate splits off unchanged in the conjugator. The rooted Smith factors and all their prime-primary parts therefore agree at every \(m\), in particular at every prime-power level. Use column cokernels for the transition maps. For a root \(o\) the reduced cokernel is \(\mathbb Z^N/(L_{\rm out}\mathbb Z^N+\mathbb Z e_o)\) for the full outgoing Laplacian on \(N\) vertices, since its columns sum to zero and the omitted column is redundant. Summation of sheets along divisibility of levels intertwines the full Laplacians and sends the chosen root vector to the corresponding root vector. It commutes with these identifications because the same \(T\) acts in every sheet. This compares a specified tower with matching root, without claiming that every possible marking is blind. \(\square\)

### 10.2. Exactly how much marking suffices?

**Theorem 10.2.** The following are sharp in their respective observation models.

1. For the prime pair one bit suffices and zero do not. For \(k\) independent switches, even adaptive access to a whole selected output coordinate at all positive iterates requires \(k\) such coordinates in the worst case to decide equality, and \(k\) one-step bits suffice.
2. For all labeled strong free graphs of order \(n\ge g+8\), given also the totals \(\mathbf1^t B^l\), the minimum number of **fixed** output rows whose full torus trajectories determine \(v\) universally is \(n-1\).
3. If one allows an arbitrary marked character of the output and an unbounded-precision order, one integer suffices universally. Zero such observations do not suffice even for the prime pair.

**Proof.** On input \(X_2=2,\ X_j=1\) for \(j\ne2\), the order at 2 of output \(a_j\) is \(q\) before switching and zero after. Conversely on the all-plus path any unqueried pair can be switched without affecting even one answer by (10.4). The common data are unchanged and (10.2) changes the decision.

A row is recovered by the orders on the individual coordinate probes. Given \(n-1\) rows subtract from the column totals for the last. For the lower bound put the prime pair's \(a,b\) on any two unqueried labels. To attain larger orders add any number of copies of \(c\) with the same sole entrance from \(u\) and the same four exits as \(c\), leaving all pair degrees unchanged. Keep the original \(c,d\) in the conjugator. Each new row has two core targets and zero exterior dual mass. Thus the excursion, saddle and conjugacy proofs still hold. In (10.5) only \(r_u\) increases at fixed \(L\), preserving the domination used for the maximum height. Formula (10.4) leaves all queried rows unchanged, proving necessity.

Finally use labels \(0,\ldots,n-1\), input \(X_j=2^{2^j}\), character \(\prod_i Y_i^{2^{ni}}\), and read its order at 2 after one step. Subtract \(b\sum_i 2^{ni+i}\) and divide by \(q\). The result is exactly \(\sum_{ij}A_{ij}2^{ni+j}\). Its binary digits determine the game by (1.1). This last count charges for observations only, with no bit bound. The pair proves the lower bound in that model. \(\square\)

## 11. Exact verification and limits

The standalone [verifier](verify_astra_datg85.py) uses only the Python standard library. It checks its syntax tree for floating or complex literals, conversions to those types and true-division operators. Nonintegral ratios use explicit `Fraction` construction. It checks the destination tree for bytecode caches at entry and exit. Run from the repository root with assertions enabled.

```bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg85_directed_arithmetic_dynamics_heights_preperiodic_allq/verify_astra_datg85.py
```

The measured run on 2026-12-26 exited **0**, with **0 warnings**, **0 bytes on standard error**, **0 bytecode caches**, **11.72 seconds elapsed** and **25,928 KiB peak RSS**. The external GNU time measurement used the same exported environment and wrote its statistics separately. Resource measurements are observations of this run.

| Audit | Exact checks |
|---|---|
| Score and Green calculations | 592 row marks, normalized powers, endpoint maxima, homogeneous iterations, local orders and primitive reduction |
| Zeta and preperiodic points | 1,176 Smith-count comparisons over 9,341 directly enumerated finite torus points, exterior powers and cyclic polynomial resultants |
| Interval and tower profiles | 72 levels with inverse denominators, determinant powers and projector identities, with direct Smith minors on small matrices, tree-index divisibility for small branching and direct trace forms |
| Heterogeneous substitution | 10 block calculations covering both shifts, rational resolvents, exact mixed simple-cycle counts and phase rotations |
| Incomparability | Both widths, \(2\le q\le12,\ 1\le K\le6\), giving 132 parameter sets, with 12 sharp or companion graphs explicitly expanded through order 150 |
| Residues | 132 pairs via the class quotient and internal compositions, with 12 full matrix comparisons by modular elimination |
| Blindness and recovery | All switch sets for \(2\le q\le10,\ 1\le k\le3\), giving 126 graphs, six primes and three iterate depths, cyclic covers of degrees two and three for the prime pair, and 27 padded pairs |

For the expanded graphs the script closes every vertex pair under outside distinguishers. Any module containing that pair contains its closure, so full closure for every pair proves primeness. It also computes directed distances, checks the saddle inequalities, constructs four different spanning trees at each root on the sharp graphs, and tests every induced subset of their enlarged outer bases. For the pole comparison it uses integer exponents in units of \(1/g\) and maximizes path sums through the order of the base, enough to include every simple cycle. The two matrix-identity proofs in §10 avoid extrapolating from finitely many primes or finitely many periods.

The universal quantifiers follow from the proofs. The tests do not establish a universal CH bound, the period obstruction needs a directed mark, and the bad-reduction formulation uses a varying reference. The Galois indices are for the two stated roots and the discriminants refer to the torus algebras. Free choice of auxiliary geometric data and access to full labeled inverse coefficients have the exact limitations proved in §9.

