# Winding, boundary singular values and unitary returns on directed graphs

**Directed Algebraic and Topological Graph Theory · Pillar 10 · All integer cutoffs \(q\ge2\)**

## Abstract

The one-sided band \(p_d(u)=u+\cdots+u^d\) has point-gap winding \(d\) at the Caccetta–Häggkvist score parameter \(-1/q\). We calculate the index in every chamber. On the half-line the index counts decaying modes. On a finite interval we bound each small singular value on both sides by the corresponding singular value of a power of a \(W\)-dimensional contraction. This gives individual exponential rates even at a multiple root. The finite open operator has just one eigenvector. A single seam cut preserves the limiting singular-value distribution for fixed bandwidth, but along \(N=qd+1\) at fixed \(q\) it moves a positive fraction of that distribution across a periodic gap.

For a finite integral voltage graph, two point-gap windings of rescaled Bloch matrices detect exactly whether all directed cycle means lie in \((0,m/q)\). In that case its \(m\)-sheet cyclic lift satisfies weighted CH. The proof constructs a dual law on a cycle of base types and all their translates. Equality in the order bound forces the tight interval circulant. The criterion allows distinct potentials for the lower and upper edge constraints and applies to examples with no single system of small positive turns.

For a stationary directed walk we distinguish the Szegedy product of reflections, continuous-time Dirac and skew-adjoint evolutions, and a finite permutation dilation. Only the last of these automatically reproduces every directed matrix element through time \(q\). We give weighted CH criteria using phase lists at two randomized times, an integrated Hermitized resolvent, and the orthogonality of translated incoming states. A family of strongly connected graphs has identical reflection data for the walk without holds up to separate relabelling of the two registers and different weighted game values.

**Status.** The theorems below are paper proofs. The [verifier](verify_astra_datg10.py) supplies independent exact finite checks. The extra hypotheses of the CH theorems are substantive. Unrestricted weighted and literal all-\(q\) CH remain open here. No Lean certification or literature-wide priority is claimed.

## 1. Conventions and the short-return question

Use tail rows, \(A_{ij}=1_{i\to j}\), on a nonempty finite simple digraph of order \(n\). Write \(O(i),I(i)\) for its open out- and in-neighborhoods and \(\delta=\min_i |O(i)|\). Put
\[
 M=I+qA,\qquad W_0=\sum_i w_i,\qquad
 v_q(A)=\max_{w\ge0,\ W_0=1}\min_i(Mw)_i .
\]
Weighted CH asks for \(v_q(A)\le1\). A probability \(\nu\) with \(M^\top\nu\le\mathbf1\) proves it by averaging, and finite minimax gives the converse. Uniform \(w\) then gives \(n\ge1+q\delta\). A sink suffices. The property \(\mathrm{QFree}(q)\) excludes directed cycles of lengths \(1,\ldots,q\), equivalently positive closed walks in this range, by cutting at a repetition. For any nonnegative matrix \(P\) of the same support it says
\[
               (P^k)_{ii}=0\quad(1\le k\le q).
\]
For a matrix \(K\) with additional holds \(u_i=K_{ii}\), the corresponding answer is \(u_i^k\), by deleting holds. Complex arc phases preserve these identities. Unless stated otherwise the graph is assumed to be \(\mathrm{QFree}(q)\) in the CH implications. All Hilbert spaces are complex, with the inner product linear in its second argument. Multiplicities are included. A unitary has spectrum **on** the unit circle.

| Observable | Effect of the girth hypothesis |
|---|---|
| Directed powers and their finite unitary dilation | Every early diagonal entry is prescribed. |
| Finite chiral asymmetry | Zero on every square input, even with short cycles. |
| Bloch point-gap winding | Requires period and voltage data. Short traces constrain determinant coefficients, without fixing the index. |
| Szegedy returns | Governed by alternating forward and reversed steps. Even a return of amplitude one at every time is possible. |
| Continuous-time returns | Mixed words survive. The extreme Fourier coefficients in an arc phase recover the forbidden powers. |

We use the doubling of [Feinberg and Zee](https://arxiv.org/abs/cond-mat/9703087), the point-gap perspective of [Gong et al.](https://arxiv.org/abs/1802.07964) and the boundary distinction in [Okuma et al.](https://arxiv.org/abs/1910.02878). The two-reflection construction comes from [Szegedy](https://arxiv.org/abs/quant-ph/0401053), with the time-reversed chain as in [Magniez, Nayak, Roland and Santha](https://arxiv.org/abs/quant-ph/0608026). We give the needed finite-dimensional arguments and the scalar half-line proof below. The stationary score normalization and its Hilbert–Schmidt identity are from [Pillar 2, §3](../astra_datg2_nonnormal_operator_resolvent_lovasz_allq/report.md#31-stationary-identities).

## 2. Hermitization and the direction of a zero

For any square matrix \(B\), in a **specified** metric, put \(F=B-zI\) and
\[
 H_B(z)=\begin{pmatrix}0&F\\ F^*&0\end{pmatrix},\qquad
 \Gamma=\operatorname{diag}(I,-I).
\]
This is the complex chiral (AIII) construction when only chiral symmetry is imposed. Special real inputs can have additional symmetries. We have \(\Gamma H\Gamma=-H\), \(H^2=FF^*\oplus F^*F\). Each singular pair \(Fv=\sigma u,\ F^*u=\sigma v\) gives eigenvectors \((u,\pm v)/\sqrt2\). Complete the two null bases separately. Thus
\[
 \det(\lambda I-H)=\det(\lambda^2I-F^*F),\qquad
 (\lambda I-H)^{-1}=(\lambda I+H)
 \begin{pmatrix}(\lambda^2-FF^*)^{-1}&0\\0&(\lambda^2-F^*F)^{-1}\end{pmatrix}.       \tag{1}
\]
Scalar shifts of a matrix mean multiples of the identity. In a point gap,
\(H^{-1}_{21}=F^{-1}\) and \(H^{-1}_{12}=(F^*)^{-1}\). In particular
\[
 \Lambda_\epsilon(B)=\{z:\operatorname{dist}(0,\sigma(H_B(z)))\le\epsilon\},
 \qquad \tfrac12\operatorname{tr}H_B(z)^{-2}=\|(B-zI)^{-1}\|_F^2.                \tag{2}
\]
The \(F\) subscript denotes Hilbert–Schmidt norm in orthonormal coordinates. By min–max, each ordered singular value changes by at most \(\|\Delta B\|+|\Delta z|\). Nilpotence alone gives no smallness. A nilpotent shift of norm one changes \(n-1\) zero singular values of the zero matrix to ones.

All odd traces of \(H\) vanish. In fact \(\operatorname{tr}(\Gamma f(H))=0\) for every function on its finite spectrum, by the singular pairs and equal nullities. The signed spectral flow across zero along a finite path with invertible endpoints is zero by equal inertia. Opposite branches can meet. The phase of the off-diagonal determinant retains information lost by this cancellation. For a differentiable loop \(F(t)\) of invertible off-diagonal blocks,
\[
 \mathcal W=\frac{1}{2\pi i}\int\operatorname{tr}(F^{-1}\dot F)\,dt
 =-\frac1{4\pi i}\int\operatorname{tr}(\Gamma H^{-1}\dot H)\,dt .                \tag{3}
\]
Indeed the two diagonal traces before subtraction are conjugate and the real logarithmic increment integrates to zero. Equivalently take the determinant of the unitary polar factor \(F(F^*F)^{-1/2}\). For a small positively oriented \(z\)-circle around an isolated eigenvalue of \(B\), (3) counts its **algebraic** multiplicity. At the center the nullity of \(H\) is twice the **geometric** multiplicity. On a Laurent symbol \(B(u)\) we use \(u=e^{it}\) counterclockwise and denote (3) for \(B(u)-zI\) by \(\mathcal W_B(z)\). The argument principle counts zeros minus poles. Perturbations smaller in uniform norm than the least singular gap preserve the index by straight-line homotopy.

The short-return content of Hermitization is visible in its off-diagonal resolvent. For \(|z|>\rho(B)\),
\[
 (H_B(z)^{-1})_{21}=-\sum_{k\ge0}B^k z^{-k-1},\qquad
 \log\det(I-tB)=-\sum_{k\ge1}\operatorname{tr}(B^k)t^k/k .                         \tag{4}
\]
The second formula holds near zero by differentiation and uses the branch vanishing there. For \(A\) the first \(q\) nonconstant log coefficients vanish, for \(K\) they match \(\sum_i\log(1-tu_i)\). For a finite cyclic cover this statement need only hold **after** averaging the Bloch traces over the finite characters. An untwisted base loop may lift to a long cycle.

## 3. All point gaps of the forward interval band

Let \(S_N(u)\) have superdiagonal ones and bottom-left entry \(u\), so \(S_N(u)^N=uI\). Use \(J_N=S_N(0)\) and \(p_d(x)=\sum_{s=1}^d x^s\), \(1\le d<N\). The tight graph has \(N=qd+1\) and \(A=p_d(S_N(1))\). Each positive walk through step \(q\) advances between 1 and \(qd\), and \(q\) steps of size \(d\) followed by one of size 1 close. More precisely
\[
 \operatorname{tr}A^{q+1}=N\binom{d+q-1}{q}
\]
by distributing deficit \(d-1\) from the maximum advance. The uniform law is a primal and dual equality by regularity.

**Theorem 3.1 (complete chamber formula).** Write \(D=d+1\). Conjugate \(z\) if necessary to the upper half-plane. For \(z=r e^{i\phi}\), \(r>0,\ 0<\phi<\pi\), set
\[
 R_j=\sin\phi\cot\frac{\phi+j\pi}{D}-\cos\phi,\quad 0\le j\le d.
\]
The gap closes exactly when \(r=R_j\) for some \(j\). Else
\[
 \boxed{\displaystyle
 \mathcal W_{p_d}(z)=\#\{j:R_j>r\}
   =\left\lceil\frac{d\phi-D\arg(1+z)}{\pi}\right\rceil .}                       \tag{5}
\]
On the real axis the complete list is

| Point | Index |
|---|---|
| \(x<-1\) or \(x>d\) | \(0\) |
| \(-1<x<0\) | \(d\) |
| \(0<x<d\) | \(1\) |
| \(-1,d\) | gap closed |
| \(0\) | \(1\) for \(d=1\), gap closed otherwise |

In particular \(\mathcal W_{1+qp_d}(0)=d\) for every \(q,d\) in scope.

*Proof.* Conjugation reverses both the parameter and the image orientation, preserving the index at the reflected point. On \(0<t<2\pi\),
\[
 p_d(e^{it})= e^{iDt/2}\frac{\sin(dt/2)}{\sin(t/2)}.
\]
Off its zeros the angular velocity is \(D/2>0\). A nonzero intersection with the radial line of angle \(\phi\) has \(t=2(\phi+j\pi)/D\). Substitution gives precisely the signed radius \(R_j\). Crossings of the ray starting at \(z\) and continuing outwards have positive sign, even when different parameters have the same image. Counting them computes winding by lifting the argument across the ray. With \(\psi=\arg(1+z)\) we have \(0<\psi<\phi\) and \(\cot(\phi-\psi)=(r+\cos\phi)/\sin\phi\). Therefore \(R_j>r\) is \(j\pi<d\phi-D\psi\). The right side lies strictly between \(-\pi\) and \(d\pi\), proving (5).

The only nonzero real hits are \(d\) at \(u=1\) and \(-1\) at the \(d\) other \(D\)-th roots of unity. The latter all count positively on the negative ray. At zero use \(p_d(u)=u(1-u^d)/(1-u)\). This proves the table. \(\square\)

**Folding the cell.** On the unit circle \(S_N(u)\) is unitary with eigenvalues \(x^N=u\). Hence for any scalar Laurent symbol \(p\)
\[
 \det(p(S_N(u))-zI)=\prod_{x^N=u}(p(x)-z),\qquad
 \mathcal W_{p(S_N)}(z)=\mathcal W_p(z).                                             \tag{6}
\]
The branches together traverse the circle once. The same proof works with matrix-valued symbols by taking the determinant of each block. For the monic polynomial in (5), if \(p_d(\alpha_j)=z\) with multiplicities, the right side is \((-1)^{(N+1)d}\prod_j(u-\alpha_j^N)\). A periodic sample at \(u=1\) by itself is a constant matrix and has no canonical Bloch index. One must specify the seam. Changing cell gauges by monomial diagonal similarity leaves the determinant unchanged. Multiplying all voltages by an integer \(k\) composes the loop with \(u\mapsto u^k\), multiplying the index by \(k\).

## 4. The cut, the half-line and the two bulk limits

Passing from \(S_N(1)\) to \(J_N\) deletes **one link of the generating shift**. In its \(d\)-step band this removes \(\sum_{s=1}^d s=d(d+1)/2\) arcs across one seam. The correction has rank \(d\), since its last \(d\) rows and first \(d\) columns form a triangular block with unit diagonal, and all other entries vanish. Deleting a single arc of the band cannot suffice if \(d>1\), since all outdegrees would still be positive. In fact every feedback arc set has size at least \(d(d+1)/2\). In any proposed topological ordering the last \(d\) vertices have respectively \(0,\ldots,d-1\) available later positions, so they lose at least \(d,\ldots,1\) arcs. The seam attains this lower bound.

The open band \(T_N=p_d(J_N)\) is the DAG with arcs of forward lengths at most \(d\). It is generally not transitively closed. Since \(T_N=J_N g(J_N)\) with \(g(0)=1\), \(\ker T_N^k=\ker J_N^k\). Thus there is one nilpotent Jordan block, with right eigenline at the first vertex and left eigenline at the last. The corresponding score spectrum collapses to 1. For \(0<|u|<1\) the shift eigenvectors \((1,x,\ldots,x^{N-1})^\top\), \(x^N=u\), have geometric envelope \(|u|^{j/N}\) at site \(j\) starting at zero. For fixed \(N\) they coalesce as \(u\to0\). At fixed nonzero seam strength this envelope has decay length proportional to \(N\). The extensive family of localized objects at a fully open seam consists of **pseudomodes**, with a single ordinary eigenline.

### 4.1. A finite bound for each boundary mode

**Theorem 4.1.** Take \(f=p_d-z\) in a point gap, \(m_f=\min_{|u|=1}|f(u)|>0\), \(M_f=\max_{|u|=1}|f(u)|\), and \(W=\mathcal W_{p_d}(z)\). Let \(S\) be the backward shift \((Sx)_j=x_{j+1}\) on \(\ell^2(\mathbb N_0)\), \(E=\ker f(S)\) and \(C=S|_E\). Then \(f(S)\) is onto and \(\dim E=W\). With singular values in **increasing** order, for \(N\ge W\)
\[
 \begin{aligned}
 m_f\,s_j(C^N)&\le s_j(f(J_N))\le M_f\,s_j(C^N) &&(1\le j\le W),\\
 m_f&\le s_j(f(J_N))\le M_f &&(W<j\le N).
 \end{aligned}                                                                    \tag{7}
\]
If \(\alpha_1,\ldots,\alpha_W\) are the interior roots ordered by increasing modulus, then at fixed symbol and point
\[
                    \lim_{N\to\infty}s_j(f(J_N))^{1/N}=|\alpha_j|,\quad 1\le j\le W. \tag{8}
\]
The sign convention for the Fredholm index is \(\dim\ker F-\dim\ker F^*\). It gives \(+W\) here. With the displayed \(\Gamma\), the chiral zero-mode difference for the doubled half-line operator is \(-W\).

*Proof.* The adjoint of \(F=f(S)\) multiplies power series by the polynomial with conjugated coefficients. Integrating squared boundary values first for polynomials and then by density gives
\(m_f^2I\le FF^*\le M_f^2I\). Thus \(F\) is onto and
\[
              m_f\operatorname{dist}(v,E)\le\|Fv\|
                      \le M_f\operatorname{dist}(v,E).
\]
For the lower bound use the polar decomposition on \(E^\perp\), or \(v_\perp=F^*(FF^*)^{-1}Fv\). Each factor \(S-\alpha I\) is invertible for \(|\alpha|>1\), and onto with one-dimensional kernel for \(|\alpha|<1\), the latter by the same lower bound for its adjoint and the recurrence. Kernel dimensions add for products of surjections. At an interior root of multiplicity \(a\), the first \(a\) Taylor coefficients of \((1,t,t^2,\ldots)\) at \(t=\alpha\) form a Jordan chain, by differentiating \(Sv(t)=tv(t)\). These chains give a basis of \(E\), including at zero.

Let \(P_N\) project onto the first \(N\) coordinates. Its range is \(S\)-invariant, so \(f(J_N)\) is the exact restriction. On this range the squared distance form is \(I-P_NP_E P_N\), with \(P_E\) the orthogonal projection onto \(E\). Write \(B=P_N|_E\) as a map to the range of \(P_N\). The eigenvalues of \(I-BB^*\) are those of \(I-B^*B\) plus \(N-W\) ones. The latter form on \(E\) measures the squared tail \(\|S^N v\|^2=\|C^Nv\|^2\). Min–max proves (7). For the \(k\) largest singular values of \(C^N\) their product is \(\|(\bigwedge^k C)^N\|\). Take \(N\)-th roots and use the spectral radius formula, then divide successive products while nonzero. Zero-root blocks vanish eventually. This proves (8). \(\square\)

Thus precisely \(W\) singular values tend to zero, and the corresponding right subspace approaches the truncated geometric chains, in the sense that unit vectors in it have distance \(O(s_W/m_f)\) to \(E\) after extension by zero. Reflection and conjugation give the opposite left boundary. For \(W>0\), every \(\rho_0\) strictly between the largest interior modulus and 1 gives an \(O(\rho_0^N)\) upper bound on the entire small cluster. In particular \(z\in\Lambda_\epsilon(T_N)\) eventually for every fixed \(\epsilon>0\). The periodic normal band stays outside this pseudospectral test for \(\epsilon<m_f\). At the score point all \(d\) roots are inside and their product in modulus is \(1/q\). The product of all finite singular values of \(T_N+I/q\) is \(q^{-N}\), in agreement with triangularity.

For an explicit floor put \(c=1/q\). Then \(m_{p_d+c}\ge c(1-c)\sin(\pi/(4d))\). Indeed for \(|t|\le\pi/(2d)\) all cosines in the sum are nonnegative. Else on \([-\pi,\pi]\) use
\[
 (1-u)(p_d(u)+c)=c+(1-c)u-u^{d+1},\qquad
 1-|c+(1-c)u|\ge2c(1-c)\sin^2(t/2)
\]
and divide by \(|1-u|\). No uniform exponential rate as \(d\) varies is implicit in (8).

### 4.2. When the bulk changes

For matrices whose difference has rank \(r\), the numbers of singular values below any fixed threshold differ by at most \(r\). Intersect a subspace on which the norm is strictly below the threshold times the vector norm with the kernel of the difference, then exchange the two matrices. The same proof works with non-strict thresholds. Thus the normalized discrepancy at a seam is at most \(d/N\), also after the same complex shift. For fixed \(d\), periodic Fourier sampling gives the common weak limit of the singular laws, the law of \(|p_d(e^{it})-z|\) for uniform \(t\). For growing \(d=o(N)\) the discrepancy still vanishes.

**Theorem 4.2 (a macroscopic separation).** Fix \(q\) and let \(N=qd+1\). All singular values of the periodic adjacency are \(>1/q\). At least \(d/3-O(q)\) open singular values are \(\le\sqrt{2/((q+1)(2q+1))}<1/q\). In particular their limiting lower fraction is at least \(1/(3q)\).

*Proof.* On a nonconstant Fourier mode \(\xi^N=1\),
\[
 p_d(\xi)(1+\xi^d+\cdots+\xi^{(q-1)d})=-1
\]
by tiling \(1,\ldots,qd\). The second factor has modulus strictly less than \(q\) since \(\gcd(N,d)=1\). The constant mode is \(d\).

First use \(qd\) open sites. The extra site changes the padded matrix by rank at most one. Write \(J=J_{qd}\), \(R=I_q\otimes S_d(-1)\) and \(B=J^d=J_q\otimes I_d\). Then
\[
              p_d(J)=J(I-J)^{-1}(I-B).
\]
Replace only the first \(J(I-J)^{-1}\) by \(R(I-R)^{-1}\). Both inverses exist, and the change has rank at most \(q\), since only the last row of each block changes in \(J-R\), and \(X(I-X)^{-1}=(I-X)^{-1}-I\). Fourier decomposition in the second coordinate now gives the \(d\) matrices
\[
                  \frac{u}{1-u}(I_q-J_q),\qquad u^d=-1 .
\]
At least \(d/3-2\) of these evenly spaced \(u\)'s satisfy \(|1-u|\ge\sqrt3\). Test each such block on \((q,q-1,\ldots,1)^\top\), which \(I_q-J_q\) sends to all ones. The squared quotient is at most \(2/((q+1)(2q+1))\). The rank comparison proves the claim. \(\square\)

The same argument gives the full fixed-\(q\) open weak limit after a shift \(z\). Average the \(q\) singular values of \(u(I_q-J_q)/(1-u)-zI\) with weight \(1/q\) and integrate in Haar \(u\). Bounded continuous tests give Riemann sums with at most one discontinuity, and the rank discrepancy tends to zero. This explains why treating \(d\) as fixed in the tight limit would give the wrong conclusion.

## 5. Two Bloch windings that imply weighted CH

A scalar index at an arbitrary point cannot serve as a girth test. On a fixed directed cycle of length \(>q\), place voltage \(a\in\mathbb Z\) on one arc and zero on the others. The determinant of the twisted adjacency at zero is \(\pm u^a\). Every integer occurs, even though the underlying graph is unchanged. We now specify which windings suffice, how the finite circumference enters, and what they control.

### 5.1. Detecting the full interval of directed cycle means

Let a base with \(b\) types have edges \(e=(i,j,a_e)\) with integral displacement. Loops and parallel edges of **distinct displacement** are allowed. Coalesce identical triples. Put
\[
 B(u)_{ij}=\sum_{e:i\to j}u^{a_e},\qquad F(t,u)=\det(I-tB(u)),\qquad
 a(C)=\sum_{e\in C}a_e.
\]
The \(m\)-sheet graph has vertices \((i,s)\), \(s\in\mathbb Z/m\), and arrows to \((j,s+a_e)\). Coalesce coincident targets for simple adjacency. With multiplicities its Fourier blocks are \(B(\zeta)\), \(\zeta^m=1\). In particular the average trace of \(B(\zeta)^k\) retains exactly base returns of total displacement divisible by \(m\). Coalescing does not affect existence of a return. These are the cyclic specializations of the [voltage formalism of Pillar 8](../astra_datg8_directed_zeta_functions_and_dynamical_entropy_allq/report.md).

Take any integer \(L>b\). Define two Laurent polynomials and their windings on a sufficiently large circle,
\[
 \begin{aligned}
 F_-(x)&=F(x,x^{-L}),&
 F_+(x)&=F(x^{1-Lm},x^{Lq}),\\
 \nu_\pm&=\operatorname{wind}_{|u|=1} F_\pm(Ru),\qquad R\gg1 .
 \end{aligned}                                                                    \tag{9}
\]
These are point-gap windings at 1 for edge exponents \(1-La_e\) and \(1+L(qa_e-m)\), with radial rescaling. The sign of the determinant convention contributes a constant. The matrices on this contour are in general nonunitary. The windings are unchanged by integral vertex gauge changes \(a_e\mapsto a_e+c_i-c_j\).

**Theorem 5.1.** Both windings are nonnegative. Their simultaneous vanishing is equivalent to
\[
              0<a(C)<m|C|/q\qquad\text{for every simple directed cycle }C.        \tag{10}
\]
In particular the test can be carried out using determinant coefficients, with no search for eigenvectors.

*Proof.* A monomial \(t^k u^h\), \(0\le k\le b\), has exponents \(k-Lh\) and \(k+L(qh-mk)\) respectively. Each substitution is injective on these pairs, first by reducing modulo \(L\), then by recovering \(h\). Only the constant maps to zero exponent. Each winding equals the largest exponent with nonzero coefficient, since at large \(R\) its term dominates the rest. For integer coefficients, \(R=1+\sum_{\ell<\ell_{\max}}|c_\ell|\) suffices. The two zero tests therefore say precisely that every nonconstant term has \(0<h<mk/q\).

If (10) holds, the determinant expansion into vertex-disjoint directed cycles gives this support restriction by addition. For the converse cancellations in the determinant matter. Apply the formal identity
\[
             -\log F(t,u)=\sum_{k\ge1}\frac{t^k}{k}\operatorname{tr} B(u)^k.
\]
The strict cone is closed under addition, so every nonconstant term of the left side still lies in it. All walk coefficients on the right are nonnegative and every cycle contributes. This proves (10), and proves each one-sided equivalence separately. \(\square\)

When (10) holds write \(D=\max_C a(C)/|C|\), with \(D=0\) on a DAG. A useful interpretation is that the upper extremal slope of the nonconstant support of \(F\) is exactly \(D\) when cycles exist. Each determinant term gives the upper bound, and the log argument with the closed upper inequality gives the reverse bound. The same applies to the minimum. A single specialization at one fixed \(t\) may lose such information.

**Corollary 5.1.1 (the ordinary unit-circle index).** Suppose all cycle displacements are positive. Let \(P_*\) be the greatest total displacement of a collection of vertex-disjoint simple directed cycles, allowing the empty collection. Put \(B_c(u)_{ij}=\sum_{e:i\to j}c_e u^{a_e}\). For every point gap and arbitrary complex edge amplitudes,
\[
 0\le\mathcal W_{B_c}(z)\le P_*,\qquad
 \max_{c_e>0,\ \det(I+B_c)\ne0\ {\rm on}\ S^1}
               \mathcal W_{I+B_c}(0)=P_* .
\]
Under (10), \(qP_*<bm\). Thus even the maximal index on the original, unrescaled circle is bounded by the available order. On the one-type tight band \(P_*=d\), and equal score amplitudes already attain it by (5).

*Proof.* Expand the determinant by permutations and by choosing diagonal constants or individual edges. Every surviving exponent is a packing displacement between zero and \(P_*\), so the Laurent determinant is a polynomial of degree at most \(P_*\). At a gap it is not identically zero. Apply the argument principle. Choose a maximizing packing with \(k\) edges. In \(I+B_c\) give those edges amplitude \(R\), all other edges \(R^{-1}\). Its term is \(\pm R^k u^{P_*}\). Every other choice gives at most \(R^{k-1}\) in modulus for \(R\ge1\), since the selected edge set determines the permutation and remaining diagonal constants uniquely. For sufficiently large \(R\) the winding equals \(P_*\) by strict domination. Summing (10) over the packing proves the strict bound, immediate for the empty packing. \(\square\)

For a specific multitype seam, expand \(\det(B(u)-zI)=u^a g(u)\) with \(g(0)\ne0\). The exact answer is \(a\) plus the interior zero count of \(g\), provided there are no boundary zeros. The Cauchy-index procedure of §11 applies to Gaussian rational coefficients as well by linearity. For the folded \(m\)-cell operator with multiplicities, use the seam shift \(S_m(u)\) for each unit of displacement, with negative powers allowed. Its determinant is the product over \(x^m=u\) of the base determinants, so (6) gives the same winding. If sheet collisions are coalesced, first choose one representative per coincident shift class. This changes the symbol and preserves (10) by edge deletion.

### 5.2. The dual law and rigidity

**Theorem 5.2 (voltage lift bound).** Under (10) the simple cyclic lift is \(\mathrm{QFree}(q)\) and satisfies weighted CH. More precisely there are \(h\) distinct base types forming a set \(C_0\) and an integer \(H\) such that
\[
 \begin{gathered}
 1\le h\le b,\qquad 0\le H\le hD,\qquad
 \sum_{i\in C_0}B(1)_{ij}\le H\quad\text{for all }j,\\
 v_q(A_{\rm lift})\le \frac{1+qH}{mh}\le1,\qquad
 \delta_{\rm lift}\le\min_i\sum_j B(1)_{ij}\le bD.                              \tag{11}
 \end{gathered}
\]
A dual law is uniform on \(C_0\times\mathbb Z/m\). If \(bm=1+q\delta_{\rm lift}>1\), the simple lift is the tight interval circulant.

*Proof of the certificate.* Every positive base return is a sum of simple cycles and so has total displacement strictly between zero and \(m\) through length \(q\). It cannot close upstairs.

Choose real numbers \(\ell_i,r_i\) such that for every edge
\[
           \ell_j+a_e>\ell_i,\qquad r_j+a_e\le r_i+D .                           \tag{12}
\]
These two systems are independent. For the first, require \(\ell_j\ge\ell_i-a_e+1/(2b)\). The right-hand increments have negative sum on every simple cycle since \(a(C)\ge1\). Longest path distances from an added source work. For the second, shortest distances with costs \(D-a_e\) work because every cycle has nonnegative cost. In both cases delete repeated cycles to attain finite optima. Perturb only the left ends slightly so they are distinct modulo one and (12) remains true. Add a large common constant to the right ends to make \(\ell_i<r_i\).

Place all copies of the intervals \([\ell_i+k,r_i+k]\), \(k\in\mathbb Z\), on the line. Enlarge the graph to all integral shifts obeying (12), finitely many per pair. Discard a type \(x\) when its interval contains a translate of a different type \(y\). Equivalently retain all inclusion-minimal types. This is well defined since containment strictly decreases length. For each discarded \(x\) there is a surviving \(y\) and an integer \(c\) with
\[
                         \ell_x<\ell_y+c,\qquad r_y+c\le r_x .
\]
Every allowed shift \(a\) from a surviving \(i\) to \(x\) then gives the allowed shift \(a+c\) from \(i\) to \(y\), injectively for that column. Thus any bound on incoming counts to each surviving type from selected surviving rows holds for each discarded column as well. The injection is needed one column at a time.

For the survivors the two periodic orders coincide strictly. An inversion, including equality at the right end, gives a containment. Consequently every allowed target copy lies strictly to the right in the \(r\)-order and at distance at most \(D\). If some surviving row has no surviving target, use that row alone with \(H=0\), by the injection. Otherwise choose the farthest such target in each row, periodically. The resulting functional graph on types has a simple cycle \(C_0\) of length \(h\). Lifting it from the line, the \(h\) successive half-open intervals from a current right endpoint, excluded, to the chosen next endpoint, included, concatenate to an interval of integral length \(H\le hD\). Each surviving target type occurs exactly \(H\) times in it, counting all translates. These intervals contain every allowed outgoing target from the respective rows. This proves the column bound in (11). On this cycle of choices the twisted permutation is unitary for \(|u|=1\) and its determinant is \(\pm u^H\). Thus the integer paying for the incoming counts is itself a point-gap winding.

At each lifted column the selected rows contribute at most \(H\) incoming arcs, since a base shift specifies one incoming sheet. At most one diagonal unit is charged. Since \(qH\le qhD<mh\), integrality gives \(1+qH\le mh\). This proves the dual bound. Summing the base column bounds gives an average degree on the selected types at most \(bH/h\le bD\), proving the remaining inequality.

*Proof of rigidity.* Write \(\delta=\delta_{\rm lift}>0\). By (11), \(\delta/b\le H/h\le D\). The integral slack gives
\[
                  1/b=m-q\delta/b\ \ge\ m-qH/h\ \ge\ 1/h\ \ge\ 1/b .
\]
Hence \(h=b,\ H=\delta\). Also \(D=\delta/b\), since a maximizing simple cycle of length \(s\le b\) gives \(m-qD\ge1/s\ge1/b\). There were no discards. Every step of the selected cycle advances exactly \(D\) in right-end coordinates. Since \(\gcd(b,\delta)=1\) by \(bm-q\delta=1\), the entire set of right endpoints and their translates is a translate of \(b^{-1}\mathbb Z\). Each original row has at most the next \(\delta\) sites as possible targets. Modulo circumference \(m\) they are distinct and the minimum degree forces all of them. This gives the claimed labelling. \(\square\)

The two-potential proof removes the mixed, signed-circuit constraints needed for a **single** phase in [Pillar 9, §4](../astra_datg9_directed_sheaves_and_gammoids_allq/report.md#4-positive-turns-signed-circuits-and-equality). It is related to the interval containment method in the [monograph's winding chapter](../../../paper/datg/sections/sec13_14_winding.tex). Here the data are the two Laurent indices, and (11) retains the integer endpoint count. For example start with a directed \((q+1)\)-cycle, add a vertex \(x\) pointing to every rim vertex, and add a directed path of length \(2q\) from one rim vertex to \(x\) with fresh interior. Give one rim arc and the last path arc displacement 1, all others zero. With \(m=1\) the rim passes (10), and any other simple cycle has length at least \(2q+1\) and displacement 1 or 2. A single assignment of positive turns at most \(1/q\) would put the whole rim in one half-open arc of length \(1/q\) after the phase of \(x\). All rim steps would have to increase within that interval, an impossibility.

For the tight band take one base type with shifts \(1,\ldots,d\) and \(m=qd+1\). Then \(D=d\), and (11) is exact. More generally a circular order with each out-set an initial forward interval also works with \(m=1\) and the usual seam voltages. Any \(q\)-step path advances less than a full turn, since the first step reaching or passing the starting copy would include the start among its targets and close a forbidden walk. Sum this strict bound over cyclic windows on a directed cycle to get (10). For rows with holes the following weaker **sufficient test** survives. In any cyclic order follow the farthest successor. If just one cycle of this map has length \(h\) and seam winding \(H\) with \(qH<h\), its intervals already prove the column bound, without any assumption on the other cycles.

**Limit of the criterion.** Put \(g=q+1\). Replace every vertex of a directed \(g\)-cycle by an internal directed \(g\)-cycle and put all arcs to the next cell. A closed walk either stays in one cell or makes at least \(g\) external steps. The graph is regular of degree \(g+1\) and order \(g^2=1+q(g+1)\), with weighted equality by uniform averaging. It is not an interval circulant. Three distinct rows in one cell have pairwise \(g\) common heads. In the tight interval of degree \(g+1\) intersections of size \(g\) require consecutive starting sites, which cannot hold pairwise for three sites. By rigidity this graph admits no presentation passing (10). Thus even tightness together with girth does not supply the required windings.

## 6. Directed Szegedy walks

Let \(P\) be row stochastic, with a positive stationary probability \(\pi\). This covers the walk without holds on a strongly connected support and the holding chain \(K\) below. More generally restrict to the positive support of a stationary law, which is closed. Write
\[
 P^\dagger=D_\pi^{-1}P^\top D_\pi,\quad
 L=D_{\sqrt\pi}P D_{\sqrt\pi}^{-1},\quad h=\sqrt\pi .
\]
Jensen and stationarity give \(\|L\|\le1\), and \(Lh=L^*h=h\). Here \(D_x=\operatorname{diag}(x)\). On the \(m_E\) positive arcs, including any holds, define isometries
\[
 Xe_i=\sum_j\sqrt{P_{ij}}\,|i,j\rangle,\qquad
 Ye_j=\sum_i\sqrt{P^\dagger_{ji}}\,|i,j\rangle .
\]
Their overlap \(X^*Y=L\) is the stationary discriminant. The singular values are those of \(P\) in \(L^2(\pi)\), and in particular the ordinary ones for a uniform stationary law. An arbitrary row-stochastic \(P\) can have Euclidean norm greater than one. Using the same forward chain in the swapped register instead would give overlap \(\sqrt{P_{ij}P_{ji}}\), identically zero on an oriented open graph on the full double cover. The time reversal here is essential.

### 6.1. Spectral mapping with the endpoint spaces included

**Theorem 6.1.** Set \(U=R_XR_Y\), \(R_X=2XX^*-I,\ R_Y=2YY^*-I\). This unitary has the following orthogonal decomposition, listed once per singular value \(\sigma\) of \(L\).

| Singular value | Part in \(\operatorname{ran}X+\operatorname{ran}Y\) | Eigenvalues |
|---|---|---|
| \(0<\sigma<1\) | plane | \(e^{\pm 2i\arccos\sigma}\) |
| \(0\) | two orthogonal lines | \(-1,-1\) |
| \(1\) | common line | \(+1\) |

There are another \(m_E-2n+r_1\) fixed dimensions on the joint orthogonal complement, where \(r_1\) counts singular ones. Extending to the full \(V\times V\) adds \(n^2-m_E\) more fixed dimensions. For the Chebyshev polynomials \(\mathsf T_k(\cos t)=\cos kt\),
\[
 \begin{aligned}
 X^*U^kX &=\mathsf T_k(2LL^*-I),&
 Y^*U^kY &=\mathsf T_k(2L^*L-I),\\
 \operatorname{tr}U^k &= m_E-2n+2\operatorname{tr}\mathsf T_k(2LL^*-I),\\
 (\lambda-1)^{2n}\det(\lambda I-U)
   &= (\lambda-1)^{m_E}\det((\lambda+1)^2I-4\lambda LL^*).                      \tag{13}
 \end{aligned}
\]
In particular at every \(1\le k\le q\) the tail return from \(i\) is
\(\sum_a |u_a(i)|^2\cos(2k\arccos\sigma_a)\) for an orthonormal left singular basis \(u_a\). These are identities at all times. A bare vertex ket in the arc space needs an encoding such as \(X\).

*Proof.* Take singular vectors \(Lv_a=\sigma_a u_a,\ L^*u_a=\sigma_a v_a\). The pairs \(x_a=Xu_a,\ y_a=Yv_a\) have inner product \(\sigma_a\), and different pairs are orthogonal. In the basis \(x_a,(y_a-\sigma_a x_a)/\sqrt{1-\sigma_a^2}\) for \(\sigma_a<1\), the product equals
\[
 \begin{pmatrix}2\sigma_a^2-1&2\sigma_a\sqrt{1-\sigma_a^2}\\
 -2\sigma_a\sqrt{1-\sigma_a^2}&2\sigma_a^2-1\end{pmatrix}.
\]
At one the vectors coincide. Each reflection negates the common complement. Counting dimensions, taking powers and multiplying the quadratic factors gives (13), including the cancellation at \(\lambda=1\). \(\square\)

For an individual basis arc \(e\), project it onto these mutually orthogonal planes and lines. With real singular bases the return is the squared norm of its fixed projection plus the sum of its squared plane projections times \(\cos(2k\arccos\sigma_a)\), including zero singular values. This follows because the sine part is real skew-symmetric. In particular the tail one-step amplitude is \(2\sum_j\pi_i P_{ij}^2/\pi_j-1\). For the uniform walk on a doubly regular graph of degree \(d\) it is \(2/d-1\). At \(d=1\) on a long cycle the whole arc walk is the identity, while the classical walk never returns before the cycle length.

For comparison, a genuine one-step vertex unitary supported on directed arcs would have zero early returns by the support of matrix powers, even with complex weights. Such a unitary need not exist. On a tight interval of degree at least two, two rows displaced by \(d-1\) have exactly one common column, forbidding orthogonality with full support. Even a walk confined to arcs that scatters each incoming arc to outgoing arcs at its head requires equal in- and outdegrees at every vertex by unitarity of the local rectangular blocks. With equality any unitary coins give this scattering walk, and its arc diagonal through step \(q\) vanishes by directed support.

### 6.2. Two losses of information

**Independent head permutation.** For \(n=qd+1,\ d\ge2\), translate the \(d\) steps of the uniform walk on the tight circulant to the consecutive residues beginning at \(\lfloor n/2\rfloor\). They are nonzero and include a self-opposite step or an opposite pair. The new chain has a two-step return. Both chains are doubly stochastic. Relabelling the head register alone conjugates the two reflection products and leaves the labelled tail compressions identical. Thus even the entire sequence in (13) on tails fails to recognize girth.

**Different game values within the girth class.** Fix \(\ell\ge\max(q+1,6)\). Blow up a directed \(\ell\)-cycle by independent cells, putting all forward joins. Use sizes \(m_i=1\) except \(m_0=m_a=2\), first with \(a=2\), then \(a=3\). Both graphs are strong and \(q\)-free. The uniform walk to the next cell has \(\pi_{i,x}=1/(\ell m_i)\). Its nonzero blocks in \(L\) are \(J_{m_i,m_{i+1}}/\sqrt{m_i m_{i+1}}\), with \(J_{r,s}\) the all-ones rectangle. There are \(\ell\) singular ones and two zeros. The arc reflections split over consecutive cell pairs, with identical multisets of shapes \((1,1),(1,2),(2,1)\) in the two examples. Matched blocks identify both reflections, allowing independent tail and head labels. The vertex correspondence tying the two sides together has been lost.

Average inside cells. Positive equalizer masses solve
\[
                  x_i/m_i+q x_{i+1}=1 .
\]
Each forward update maps \([0,1/q]\) strictly above zero into that interval and contracts by at most \(1/q\). There is a unique periodic solution, and the reverse equations give a positive dual solution. The totals agree by pairing the two equalizers, so \(v_q=1/W_a\) with \(W_a=\sum x_i\). Put \(t=-1/q\). Iterating one period gives
\[
 W_a=\frac{\sum_{k=0}^{\ell-1}t^k
 \left(\ell-k+\tfrac14[(k-a)_++(k-(\ell-a))_+]\right)}
 {q(1-t^\ell/4)} .
\]
Indeed a length-\(k\) window contributes the product of its reciprocal sizes. Starting at 1, subtract \(1/2\) for each doubled cell present and add \(1/4\) when both occur. Counting the latter windows in both orders gives the bracket. Consequently
\[
          W_2-W_3=\frac{\sum_{k=3}^{\ell-3}t^k}{4q(1-t^\ell/4)}<0 .
\]
The finite alternating sum starts negative and decreases in magnitude term by term. These obstructions concern the walk without holds. The holds of \(K\) mark a matching between the registers, so the same relabelling argument does not apply to \(K\).

## 7. Continuous time and a unitary with directed moments

### 7.1. Two Hamiltonians

Since \(i(A-A^*)\) is Hermitian, \(e^{it(A-A^*)}\) is positive definite for real \(t\). It is unitary only if \(t(A-A^*)=0\). The two unitary evolutions are
\[
     V(t)=e^{t(A-A^*)}=e^{-it\,i(A-A^*)},\qquad
     D(t)=e^{itH_A(0)} .
\]
The Hamiltonian spectra are real. For the Dirac walk
\[
 D(t)_{11}=\cos(t\sqrt{AA^*}),\qquad
 D(t)_{22}=\cos(t\sqrt{A^*A}),\qquad
 D(t)_{12}=iA\,\frac{\sin(t\sqrt{A^*A})}{\sqrt{A^*A}} ,
\]
using the value \(t\) at zero, and \(\operatorname{tr}D(t)=2\sum_j\cos(t\sigma_j(A))\). These follow by even and odd powers. At a top vertex the odd derivatives vanish and the \(2k\)-th derivative is \((-1)^k[(AA^*)^k]_{ii}\). The quadratic coefficient is \(-d_i^+/2\), and below it is \(-d_i^-/2\). The coefficient for \(V\) is \(-(d_i^++d_i^-)/2\), since the graph is oriented. These curvature terms already show why an early classical return gap cannot imply zero quantum derivatives.

Here is an exact word formula extracting the directed part. For \(|v|=1\) take \(G(v)=vA-v^{-1}A^*\) and \(V_v(t)=e^{tG(v)}\). For \(k\ge1\) let \(B_{k,r}\) be the sum of all ordered words of length \(k\) having \(r\) letters \(A^*\) and the other letters \(A\). Then
\[
       \partial_t^k V_v(0)=\sum_{r=0}^k(-1)^r v^{k-2r} B_{k,r}.                \tag{14}
\]
For \(k\le q\) the two extreme coefficients have zero diagonal and trace. Conversely the \(+k\) coefficient of the trace tests girth at that length. It can be recovered exactly by Fourier averaging at any \(>2k\) equally spaced phases. At \(v=1\) all odd diagonal derivatives vanish by real skew symmetry, and for \(2j\le q\) the diagonal is the sum in (14) over \(1\le r<2j\) only. This gives every return and trace coefficient through the cutoff without commuting letters. For \(K\) replace the extreme diagonal zeros by \(u_i^k,(-1)^ku_i^k\), respectively, in orthonormal stationary coordinates. The other terms still count mixed paths.

For any finite Hermitian Hamiltonian with spectral projections \(E_\lambda\), the infinite-time mean return probability at a unit state \(e\) is \(\sum_\lambda\|E_\lambda e\|^4\), by integrating the cross exponentials. For a top Dirac state set \(p_s=\|\mathbf1_{\{s^2\}}(AA^*)e_i\|^2\). The mean is \(p_0^2+\tfrac12\sum_{s>0}p_s^2\). On a directed \(n\)-cycle the Dirac amplitude is \(\cos t\) and its mean probability is \(1/2\). The classical deterministic return frequency is \(1/n\). For the skew walk on that cycle the phases are \(e^{2it\sin(2\pi j/n)}\). Each frequency has multiplicity at most two, so the mean lies between \(1/n\) and \(2/n\). Thus these two unitary choices exhibit different localization scales on the very same inputs.

### 7.2. A finite permutation dilation through time \(q\)

**Theorem 7.1.** For any stationary \(P\) as in §6 there is a finite permutation unitary \(U_0\) and an isometry \(J\) such that
\[
       J^*U_0^kJ=L^k\quad(0\le k\le q),\qquad U_0Jh=Jh.                       \tag{15}
\]
In particular the early returns from \(Je_i\) are exactly zero for the walk without holds and \(u_i^k\) on the score chain.

*Proof.* Give the word \(i_0\cdots i_q\) mass \(\pi_{i_0}\prod_{s<q}P_{i_s i_{s+1}}\). Regard it as an arc from its \(q\)-letter prefix to its \(q\)-letter suffix. This is a circulation, by stationarity and row sums. Decompose into positive weighted simple cycles by subtracting each time the smallest mass on a cycle, deleting at least one positive arc. Use a separate state at each position of each cycle, with weight equal to its cycle coefficient. Total weight is one. Read the first letter at that position as its label. Overlap guarantees that the next \(q\) labels reproduce the rest of the word, including across the seam.

On functions of positions use cyclic advance \(U_0 f(s)=f(s+1)\) in each cycle. Weights are constant along a cycle, so this remains a permutation in orthonormal coordinates. Let \(Je_i\) be the indicator of label \(i\) divided by \(\sqrt{\pi_i}\) in the weighted space. The joint label mass at lag \(k\) is \(\pi_i(P^k)_{ij}\), proving (15). The constant function is \(Jh\). \(\square\)

A finite dilation for **all** powers of a genuinely decaying contraction is impossible. A finite unitary has a subsequence of positive powers tending to the identity by compactness of its powers and taking differences of indices. A direction on which powers decay would violate that recurrence. The cutoff in (15) is deliberate.

For the walk without holds the vectors \(Je_i,\ldots,U_0^q Je_i\) are orthonormal, so Bessel on \(Jh\) gives \((q+1)\pi_i\le1\). For \(K\) the Gram matrix is \(G_{ab}=u_i^{|a-b|}\), \(0\le a,b\le q\). At \(u_i<1\), its inverse is tridiagonal with diagonal \(1,1+u_i^2,\ldots,1+u_i^2,1\), neighbors \(-u_i\), all divided by \(1-u_i^2\), as direct multiplication verifies. Projecting \(Jh\) gives
\[
        \pi_i\mathbf1^\top G^{-1}\mathbf1\le1,\qquad
        \pi_i\le\frac{1+u_i}{q+1-(q-1)u_i}.                                  \tag{16}
\]
The bound continues trivially at \(u_i=1\).

## 8. A weighted CH certificate from translated incoming states

Choose **any** stochastic kernel \(P\) supported on a subset of the arcs of the original graph and a stationary probability \(\pi\). It suffices to specify the kernel on the positive support \(S_0\) of \(\pi\), with transitions staying there. Extend \(\pi\) by zero. Use (15) on \(S_0\) and define, for every original column \(j\),
\[
 f_j=\sum_{i\in I(j)\cap S_0}\sqrt{\pi_i}\,e_i,\qquad
 d_j=\sqrt{\pi_j}e_j\ \text{on }S_0,\quad d_j=0\ \text{otherwise},\qquad
 Z_j=Jh-Jd_j-\sum_{a=0}^{q-1}U_0^aJf_j .
\]
All incoming sets are those of the **original graph**. Put
\[
 \mathcal C_j=2\sum_{k=1}^{q-1}(q-k)\langle f_j,L^k f_j\rangle,\qquad
 H_j=\{i\in S_0:i\ne j,\ P^a(i,I(j)\cap S_0)=0\text{ for }0\le a<q\}.
\]

**Theorem 8.1.** On a \(q\)-free graph,
\[
 \boxed{\quad 1-(M^\top\pi)_j=\|Z_j\|^2-\mathcal C_j,\qquad
 \|Z_j\|^2\ge\left\|h-d_j-\sum_{a=0}^{q-1}L^af_j\right\|^2\ge\pi(H_j).\quad}       \tag{17}
\]
Hence \(\mathcal C_j\le\pi(H_j)\) for all \(j\) suffices for weighted CH. One may replace the right side of this test by the larger middle norm. In particular it suffices that no \(P\)-path of length \(1,\ldots,q-1\) connects two members of any one \(I(j)\cap S_0\).

*Proof.* A \(P\)-path of length \(a<q\) from \(j\) to \(I(j)\) would close using one more arc. Thus \(Jd_j\) is orthogonal to every translated incoming vector. Their mutual inner products at lag \(k\) are given by (15), and their inner products with the fixed vector \(Jh\) equal \(\|f_j\|^2=\pi(I(j))\). Expanding the square gives (17). Compress by \(J^*\), then keep the coordinates in \(H_j\), proving the inequalities. Under zero overlap, the \(q\) translates of the whole coordinate space on \(I(j)\cap S_0\) are mutually orthogonal, also orthogonal to \(Jd_j\). The assertion is then Bessel's inequality on the fixed state. \(\square\)

This zero-overlap case has a direct walk interpretation, related to [Pillar 6, §5](../astra_datg6_first_return_cohomology_and_positive_cocycles_allq/report.md#5-how-little-of-the-greedy-argument-is-needed). On \(C_{qd+1}^{1,\ldots,d}\) choose only step \(d\), with the uniform law. The \(q\) translates of the incoming \(d\)-interval partition the complement of the column. Every inequality is exact.

The compensation in (17) can be necessary for this method. Use \(q+1\) cells of size \(m=2q\) on a directed cycle with all joins to the next cell, and an internal directed \(m\)-cycle in each. This graph is \(q\)-free by projection. For every arc \(x\to y\), the two tails have a common head, using the next cell for an internal arc and the internal successor of \(y\) for an external arc. Thus no nonempty stationary choice achieves zero overlap in all columns. Choose the deterministic external step preserving the within-cell coordinate and take uniform \(\pi\). The incoming set is the previous cell and one internal predecessor. Only lag 1 contributes, with one point, so \(\mathcal C_j=2(q-1)/n\). The \(q\) shifts cover \(q\) full cells and that predecessor, missing \(j\) and \(m-2\) other points. Hence \(\pi(H_j)=(m-2)/n=\mathcal C_j\). This is equality of the **sufficient test**. The graph itself has slack in CH.

## 9. Score phases and Hermitized gap criteria

### 9.1. A common normalization and the quantifiers

Normalize a prescribed positive weight by its minimum score, so that
\[
 s=Mw\ge\mathbf1,\quad W_0=\sum_iw_i,\quad
 K=D_s^{-1}MD_w,\quad u_i=w_i/s_i,\quad S_k=\sum_i u_i^k .
\]
On a strong graph choose its positive stationary law \(\pi\). In §§9–10 let \(L=D_{\sqrt\pi}KD_{\sqrt\pi}^{-1}\), \(h=\sqrt\pi\), and \(T=L|_{h^\perp}\). In orthonormal coordinates \(L=1\oplus T\). Thus the stationary Hermitization of \(K\) splits as the two levels \(\pm|1-z|\) and \(H_T(z)\). Hermitizing the raw Euclidean \(K\) can give different singular values. Put
\[
 b_1=\|T\|_F^2,\quad b_j=\|T^j\|_F^2,\qquad
 E=q\sum_{ij}\frac{\pi_i}{\pi_j}w_jK_{ij}(1-1/s_i)\ge0 .
\]
With the standing \(\mathrm{QFree}(q)\) hypothesis, the stationary identities of Pillar 2 give
\[
 \operatorname{tr}T^k=S_k-1\quad(1\le k\le q),\qquad
 q(W_0-1)=E+b_1-(q-1)(1-S_2).                                                   \tag{18}
\]
Indeed closed walks in the short range are all holds. For the norm, sum
\(K_{ij}^2=q(w_j/s_i)K_{ij}-(q-1)\delta_{ij}u_i^2\) against \(\pi_i/\pi_j\), use stationarity and remove one constant mode. This is where binary adjacency enters. Below each successful test proves \(W_0\ge1\).

* For a prescribed nonnegative weight vector a zero minimum settles the question. Delete zero coordinates, then restrict to a sink strong component in the remaining support. Surviving scores there are unchanged. A test there suffices since total mass can only decrease. A singleton with no jumps is immediate.
* For the **literal** inequality apply this prescription to \(\mathbf1/(1+q\delta)\). Its total is \(n/(1+q\delta)\). For a strong \(d\)-outregular graph at this weight, \(K=(I+qA)/(1+qd)\). The nonconstant Hermitized problem is that of the stationary adjacency restriction shifted by \(((1+qd)z-1)/q\) and scaled by \(q/(1+qd)\).
* To certify **every** weight it suffices to pass a test at \(x=M_B^{-1}\mathbf1\) whenever positive on every induced strong subgraph \(B\). Indeed take a smallest induced violation and an extreme maximizing pair \((w,t)\) with \(\sum w_i=1,\ M_Bw\ge t\mathbf1,\ t>1\). Support deletion and the sink restriction force positivity and strength. If fewer than \(|B|\) scores bind, their equations and normalization leave a nonzero two-sided perturbation of the \(|B|+1\) variables, violating extremality. Thus \(x=w/t\) would have mass less than one. The matrix is invertible since its determinant is \(1\bmod q\). This may require many induced tests.
* A single **reverse** certificate suffices when \(y=M^{-\top}\mathbf1\ge0\). Apply the prescribed test to the reversed graph and \(y\). If \(\sum y_i\ge1\), normalizing \(y\) gives a dual law on the original graph. For regularity in both directions the uniform equalizer used in the literal test serves here too.

### 9.2. Time mixtures and phase localization

Use the principal angles of the **paired** subspaces in §6. Delete exactly the constant pair. For every remaining singular value write \(\sigma_j=\cos(\theta_j/2)\), \(0\le\theta_j\le\pi\). Zero phase arising from another singular one must be retained, while fixed dimensions in the common complement are excluded. Denote singular values in this section in **decreasing** order. For any polynomial \(p(t)=\sum_{i=1}^r a_i t^i\) with nonnegative coefficients summing to one, \(p(K)\) is a new stationary stochastic walk. Its nonconstant half-phase cosines are precisely the singular values \(\sigma_j(p(T))\). This is a Szegedy walk built **after** randomizing classical time.

**Theorem 9.1 (two phase lists).** Take two such polynomials \(p,l\) of degrees \(r,s\) with \(r+s\le q\). Define
\[
 H=\sum_i p(u_i)l(u_i),\quad
 B=\sum_j\sigma_j(p(T))\,\sigma_j(l(T)),\quad
 D_{\rm ph}=B+\operatorname{Re}\operatorname{tr}(p(T)l(T)).
\]
Then \(D_{\rm ph}\ge0\), and
\[
 q(W_0-1)=E+b_1-(q-1)B+(q-1)(S_2-H+D_{\rm ph}).                              \tag{19}
\]
In particular \(b_1\ge(q-1)B\) suffices, as does the easier condition
\[
                    \|p(T)\|_F\|l(T)\|_F\le b_1/(q-1).                          \tag{20}
\]
For \(p=l\), the remainder \(D_{\rm ph}=\tfrac12\|p(T)+p(T)^*\|_F^2\) records the orientation of singular vectors.

*Proof.* Through degree \(q\), (18) gives \(\operatorname{tr}(p(T)l(T))=H-1\), and \(H\le S_2\) since \(p(x),l(x)\le x\) on \([0,1]\). The trace inequality \(|\operatorname{tr}(XY)|\le\sum_j\sigma_j(X)\sigma_j(Y)\) follows by inserting the two singular decompositions. Bound products of absolute overlaps by half the sum of their squares. The two squared-overlap matrices are doubly stochastic, and sorting maximizes the pairing by rearrangement. Substitute in (18), then use Cauchy–Schwarz for (20). For equal factors expand the indicated square. \(\square\)

For fixed time ranges, the minimum of either squared norm in (20) is a convex quadratic minimization on a simplex, with Gram entries \(\operatorname{Re}\operatorname{tr}((T^i)^*T^j)\). The two optimizations are independent. The tests have an equivalent Hermitian form since each squared norm is half the trace of the squared zero-shift Hermitization of its factor.

**Single-time consequences.** With \(p=t^r,\ l=t^{q-r}\) the sorted product is at most \(\sum_j\sigma_j(T)^q\). Indeed Hölder for the two lists with exponents \(q/r,q/(q-r)\) and Schatten Hölder give \(\|T^r\|_{q/r}\le\|T\|_q^r\) and its companion. Equivalently the needed power bound follows from the product inequalities for the largest \(k\) singular values by taking exterior powers, applying convexity to their logarithms and then taking limits at zero. To see the convexity step, partial-sum dominance of sorted log lists implies dominance of all sums of positive parts above a threshold by maximizing over prefix length. Integrating these with the exponential's second derivative gives dominance of exponential sums. One may first take invertible approximants. This gives the phase sum and, by requiring each summand to be nonnegative, the more restrictive worst-phase test.
\[
 \sum_j\cos^2(\theta_j/2)\big[1-(q-1)\cos^{q-2}(\theta_j/2)\big]\ge0,\qquad
 \max_j\cos(\theta_j/2)\le R_q^{(1)}=(q-1)^{-1/(q-2)}\quad(q>2).                  \tag{21}
\]
At \(q=2\) take \(p=l=t\) directly. Equation (19) then gives the unconditional weighted result. For \(q>2\) the last condition means a minimum paired phase \(2\arccos R_q^{(1)}\). For a nontrivial positive equalizer of mass one, \(S_2>S_q\). Using \(r+s=q\), even the first test of (21) and the two-list test for these pure times must fail by (19). This is a sharp limitation on applying those sufficient tests to equality cases.

**Comparison with Pillar 2.** Its single-moment eigenvalue disk has the same radius \(R_q^{(1)}\), and contains every spectrum passing the largest-singular-value test by \(\rho(T)\le\|T\|\). For normal \(T\) the two disks agree. Its optimized trigonometric disk has a gap of order \(1/q\) and can be supplemented by an angular sector. The state-by-state singular criterion does not improve that eigenvalue theorem. Equation (19) uses a different aggregate. In particular it never replaces a stationary eigenvalue by an assumed equal singular value. The Schur departure
\(\eta=b_1-\sum|\lambda_j(T)|^2\) of [Pillar 2, (10)–(11)](../astra_datg2_nonnormal_operator_resolvent_lovasz_allq/report.md#31-stationary-identities) is already inside \(b_1\). Adding it again to (19) would double count it.

### 9.3. An integrated point-gap test

A first consequence of (18) is the usual disk implication. If \(q>2\) and \(\rho(T)\le R_q^{(1)}\), then
\[
 (q-1)(1-S_2)\le(q-1)(1-S_q)
 \le(q-1)\sum_j|\lambda_j|^q\le\sum_j|\lambda_j|^2\le b_1,
\]
the last inequality by unitary Schur triangularization. Thus either of
\[
 r_\epsilon(T):=\max_{z\in\Lambda_\epsilon(T)}|z|\le R_q^{(1)}+\epsilon,\qquad
 \min_{|z|=1}s_{\min}(T-zI)\ge1-R_q^{(1)}
\]
suffices. Indeed each eigenvector gives a whole radius-\(\epsilon\) disk in the pseudospectrum, and one can test radially on the unit circle since \(\rho(T)\le1\). The additive \(\epsilon\) in the first implication is attained for normal matrices. The following test uses the entire singular-value profile and permits modes close to the unit circle.

**Theorem 9.2 (integrated Hermitized resolvent).** For \(q\ge3,\ R>\rho(T)\) let
\[
 \mathcal E_R=
 \frac{R^2}{2}\int_0^{2\pi}\operatorname{tr}H_T(Re^{it})^{-2}\frac{dt}{2\pi}
 -(n-1)-b_1/R^2 .
\]
Then
\[
 \mathcal E_R=\sum_{j\ge2}\frac{b_j}{R^{2j}},\qquad
          (q-1)^2 R^{2(q-1)}\mathcal E_R\le b_1
                  \quad\Longrightarrow\quad W_0\ge1 .                          \tag{22}
\]
For \(q\ge4\) another sufficient condition is \((q-1)R^q\mathcal E_R\le(q-3)b_1\).

*Proof.* Equation (2) and Parseval on the Neumann expansion (4) give the series. The expansion converges uniformly on this circle by the spectral radius formula, even if \(R\le\|T\|\). For each \(1\le j<q\)
\[
          1-S_2\le 1-S_q=-\operatorname{tr}T^q\le\sqrt{b_j b_{q-j}}.
\]
Use \(j=1\) and \(b_{q-1}\le R^{2(q-1)}\mathcal E_R\) in (18). For the second version sum over \(2\le j\le q-2\), bounding each product by
\(R^q(b_j/R^{2j}+b_{q-j}/R^{2(q-j)})/2\). \(\square\)

For a rational stationary kernel the circle integral has an exact finite-dimensional alternative. On the full weighted space put \(T_0=K-\mathbf1\pi^\top\). Solve
\[
 X=T_0^2(T_0^\dagger)^2/R^4+T_0 X T_0^\dagger/R^2 .
\]
The iterated series converges and the homogeneous equation has only the zero solution by \(R>\rho(T_0)\). Thus \(\operatorname{tr}X=\mathcal E_R\). This gives a rational linear system at rational \(R\). The usefulness of (22) depends on controlling the tail without losses from very small point gaps. For example \(R>1\) gives the simple bound \(\mathcal E_R\le b_2/[R^2(R^2-1)]\) by contractivity.

## 10. Separation on a family with memory

Fix \(q\ge3,\ \ell=2q\) and an alphabet of size \(d\). On \(\mathbb Z/\ell\times[d]^2\) put
\[
              (c,x,y)\longrightarrow(c+1,y,z)\qquad(z\in[d]).
\]
This graph is strong since after two steps one can prescribe the last two symbols and the length can be increased to any required residue. It is regular in both directions of degree \(d\), with girth \(\ell\) by the layer coordinate and a constant word. Let \(n=\ell d^2,\ P=A/d,\ a=(1+qd)^{-1}\), \(K=aI+(1-a)P\). Use uniform stationary coordinates and the uniform score-one weights. We use this family to separate spectral tests. Its order is already transparent by counting.

**Proposition 10.1.** For \(d\ge64q^3\) both (20) at times \(1,q-1\) and (22) with \(R=1+1/q\) succeed, hence give the weighted conclusion by the reverse test. For each fixed \(q\) and all sufficiently large \(d\), the one-time sum in (21) fails, and the nonconstant spectrum escapes both the optimized disk plus sector of Pillar 2 and its pointwise \(z^q\) localization.

*Proof.* Rows of \(P\) and \(P^2\) are uniform on \(d\) and \(d^2\) targets. In particular
\[
 b_1=na^2+\ell d(1-a)^2-1\ge\ell d/2,\qquad
 \|K^2\|_F\le\sqrt\ell\,(a\sqrt d+1-a)^2,\qquad b_2\le6\ell .
\]
The first bound follows already from \(a\le1/8,\ \ell d\ge4\). For the last use \(a\sqrt d\le1/(q\sqrt d)\le1/2\). Contractivity gives \(b_{q-1}\le b_2\). Since \(R^{2(q-1)}<9\) and \(R^2-1\ge2/q\),
\[
 (q-1)^2R^{2(q-1)}\mathcal E_R\le27q(q-1)^2\ell\le b_1 .
\]
This proves (22) and implies the stated (20). The reverse chain has the same bounds by adjunction.

Independent row and column permutations make \(P\) a direct sum of \(\ell d\) blocks of all entries \(1/d\). Thus there are \(\ell d-1\) nonconstant singular ones before adding holds, and \(\|K-P\|\le2a\). Consequently \((q-1)\sum\sigma_j(T)^q\ge(q-1)(\ell d-1)(1-2a)^q\), whereas \(b_1/(\ell d)\to1\). The ratio of this lower bound to \(b_1\) tends to \(q-1>1\).

Finally a function of layer alone gives the eigenvalue \(a+(1-a)e^{i\pi/q}\), tending to a unit point outside \(|\arg z|\le\pi/(2q)\). The optimized disk of [Pillar 2, Theorem 6](../astra_datg2_nonnormal_operator_resolvent_lovasz_allq/report.md#4-optimizing-the-disk-test-over-a-family-of-positive-kernels) has radius strictly below one for fixed \(q>2\), since its defining matrix at 1 has row sums at most \(q-1<3(q-1)\). Also \(|z|^2+(q-1)\operatorname{Re}z^q\to2-q<0\) on this mode. This proves the stated separations. It does not exclude a different polynomial or the full remainder identity of Pillar 2. \(\square\)

The family illustrates which information is used. A layer wave can persist for a long time while most singular directions are lost after one additional step. The two-time test measures that loss relative to the first-step norm. The counterexample to the scope of (10) in §5 and the obstruction at positive equality in §9 show why neither route supplies unrestricted CH. A remaining question is whether, on every minimal positive score violation, some combination of directional return data and the sizes of the incoming sets forces a dual law. Neither an arbitrary phase gap nor the vanishing of short directed traces proves that step here.

## 11. Exact verification and reproducibility

Run the [standalone script](verify_astra_datg10.py) from the repository root.

```bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg10_directed_quantum_walks_and_nonhermitian_topology_allq/verify_astra_datg10.py
```

The requested run exited 0 with no warnings. A second run under GNU time took 5.90 seconds and peaked at 17,952 KiB resident on this host. No `__pycache__` was created in the deliverable directory. Mathematical checks use standard-library integers and `fractions.Fraction`. The script rejects disabled assertions and checks the peak against 600,000,000 bytes.

| Area | Finite evidence |
|---|---|
| Point gaps | 456 comparisons of the chamber and Sturm calculations, including 74 on the curve, plus reciprocal and multiple-root checks |
| Voltages | 1,332 pairs of Laurent windings versus simple cycle means, 124 lifted dual laws and maximal packing windings, 82 with eliminated types, 17 designated tight templates |
| Boundaries | 18 seam determinant polynomials, cuts and first-return counts, and three two-mode skin splits. At \((q,d)=(2,18),(5,12),(7,9)\) the open counts strictly below \(1/q\) are \(12,6,5\), versus zero on each periodic band. |
| Walks | 20 explicit rational arc matrices, characteristic identities, both Chebyshev compressions and 20 permutation dilations. Ten graph inputs also check flux words, Dirac blocks, stationary score identities and mixed-time inequalities. |
| Resolvent and limits | Five rational Stein solves, three periodic energy tails for walks without holds and 48 exact comparisons for the memory family. Thirteen pairs of game values and thirteen compensated packings. |

### How the independent algebra works

**Cauchy index.** For a real polynomial \(p\) of degree \(d\) and a Gaussian rational \(z\), test \(p(-1)=z\) separately and form
\[
       Q(t)=(1-it)^d\left[p\left(\frac{1+it}{1-it}\right)-z\right]=A(t)+iB(t).
\]
Rotate by \(i\) if necessary so \(B\) has full degree. A common real root is a closed gap. The verifier tests the last nonzero Euclidean remainder by Sturm's rule with its derivative, including repeated roots. Otherwise the negative-remainder chain starting with \(B,A\) gives \(I=V(-\infty)-V(+\infty)\), counting jumps of \(A/B\) from negative infinity to positive infinity with sign \(+1\) and the reverse with sign \(-1\). Indeed changes at intermediate zeros cancel by opposite neighboring signs. At a denominator zero only an odd-order crossing changes the first variation. Since the endpoint ratios coincide, lifting \(\operatorname{arccot}(A/B)\) gives argument change \(\pi I\). The denominator \((1-it)^d\) contributes \(-d\pi\) as \(t\) increases. Thus the answer is \((d+I)/2\). The other calculation uses (5), accumulating half-turns of \(z\overline{(1+z)}\) by rational sign comparisons. No angle is rounded.

**Matrices.** The verifier builds the arc reflections in \(L^2(\mu)\), \(\mu_{ij}=\pi_iP_{ij}\), where the embeddings simply copy a tail or head function and the projections are conditional expectations. Passing to orthonormal coordinates gives exactly §6. The adjoint in vertex coordinates is \(D_\pi^{-1}B^\top D_\pi\) for real \(B\). Rational characteristic polynomials by the trace recurrence are checked against (1) for real shifts of periodic, open and irregular stationary matrices. For six nonreal adjacency shifts and two nonreal stationary score shifts the script represents \(B-(x+iy)I\) by the real block matrix with diagonal \(B-xI\), upper right \(yI\) and lower left \(-yI\). Realifying doubles each Hermitian eigenvalue. The verifier recovers the monic polynomial square root by coefficient comparison, squares it back, and checks its constant term independently against \((-1)^n|\det(B-zI)|^2\). For (13) the two sides are tested at more points than their common degree after clearing endpoint factors. Inertia counts use exact symmetric elimination on \(AA^\top-cI\), with every pivot checked nonzero on the selected inputs. The finite skin checks use \(p_2+1/2\), \(N=20,27,35\) and squared threshold \(1/1024\). The Stein solves are compared with closed cycle sums or with lower and upper partial-series bounds from contractivity. The voltage checks use direct Laurent determinant expansion, a dominating leading monomial, and independent cycle enumeration. The word checks decompose rational flows and compare every two-label marginal through time \(q\).

These computations establish the recorded instances only. The infinite families, the boundary limits, and all implications for arbitrary \(q\) rely on the arguments above.
