# Directed analytic combinatorics and the weighted girth problem

**Directed Algebraic & Topological Graph Theory · Pillar 51 · Every integer \(q\ge2\)**

## Abstract

The positive boundary of a directed walk determinant carries two different probabilities. Its logarithmic normal records visits to vertices. Its normalized right residue records a strategy in the weighted girth game. We recover the game from marked coefficients and give a full expansion in positive smooth directions. Reversing a strong prime graph can preserve the whole labeled determinant, every rooted return series and even every walk count marked symmetrically at both ends, while changing the value from \(1\) to \(1/k\) for any \(k\ge2\).

Three bounds use different information. A comparison of first returns allows distinct costs for different cycles of a quotient. A finite alternating sum of incoming walk counts gives exact values on a class with periodic degrees and has a strict hierarchy on prime graphs. A stationary distribution on a tight interval computes the game after arbitrary substitutions of value at most one. This last construction gives arbitrarily many independent orientation choices at a fixed cutoff.

For enumeration we obtain a cubic transition at contact activity \(9/8\) for a ring of directed routes. We distinguish the poles of a fixed walk series from the fractional powers of an unbounded substitution grammar. Unrestricted Caccetta–Häggkvist remains open.

## 1. Walks, cycles and the positive boundary

Take a finite nonempty simple digraph \(D\) on \(n\) vertices, \(A_{ij}=[i\to j]\). Membership in \(\mathrm{QFree}(q)\) excludes directed cycles of lengths \(1,\ldots,q\), equivalently positive closed walks of those lengths by cutting at a repetition. Put \(g=q+1\), \(M=I+qA\), and let \(\Delta_V\) be the probability simplex. Our conventions are
\[
 v_q(D)=\max_{w\in\Delta_V}\min_i(Mw)_i,\qquad
 \min_i(Mw)_i\le p^\top Mw\le\max_j(M^\top p)_j
 \quad(p,w\in\Delta_V).                                               \tag{1}
\]
A dual law with maximum at most one proves weighted CH. Taking \(w\) uniform gives \(1+q\delta^+\le n\), the contrapositive of [LiteralAllQCH](../../../LeanCH/DATG/Core.lean). To see finite minimax, separate \(M\Delta_V\) from the open orthant strictly above \(v_q\mathbf1\). A separating linear functional is nonnegative by unboundedness of that orthant, and after normalization gives \(p^\top M\le v_q\mathbf1^\top\).

Write \(X=\operatorname{diag}(x)\), \(y=zx\), \(Y=\operatorname{diag}(y)\). Walk variables mark departures unless the terminal vertex is explicitly included. Define
\[
 W=(I-YA)^{-1},\qquad H=\det(I-YA),\qquad Q=H^{-1},\qquad
 F_i=1-W_{ii}^{-1},\qquad G_D(z)=\mathbf1^\top W(z\mathbf1)\mathbf1 .       \tag{2}
\]
We use the directed Bowen–Lanford determinant. With no reverse pairs an immediate backtrack is impossible. Multiplying the rectangular head and tail incidence matrices in opposite orders gives the vertex and directed edge transitions with the same determinant after subtracting from identity, by block elimination. No undirected backtracking correction enters (2). The signed cycle formula and unmarked substitution law occur in [Pillar 8](../astra_datg8_directed_zeta_functions_and_dynamical_entropy_allq/report.md). We give the marked proofs.

### Theorem 1. Renewal, inversion and minimal points

Let \(H_{-i}\) denote deletion of vertex \(i\). For a collection \(\mathcal C\) of pairwise vertex-disjoint directed simple cycles, write \(V(\mathcal C)\) for their union. Then
\[
 H=\sum_{\mathcal C}(-1)^{|\mathcal C|}y^{\mathbf1_{V(\mathcal C)}},
 \qquad W_{ii}=H_{-i}/H,\quad F_i=1-H/H_{-i},\quad
 \log Q=\sum_{k\ge1}\frac{\operatorname{tr}((YA)^k)}{k}.                \tag{3}
\]
Both \(F_i\) and \(1-H\) have order at least \(g\) in \(z\). The coefficients of \(1-H\) are signed. For every multi-index \(a\ge0\),
\[
 [z^m x^a]Q(zx)=[m=|a|]\,[t^a]\prod_i(At)_i^{a_i},
 \qquad y_i\partial_{y_i}\log Q=W_{ii}-1 .                            \tag{4}
\]
The open domain of absolute convergence of \(Q\) in the vertex variables is \(\rho(|Y|A)<1\). Its image in log moduli away from coordinate planes is the component containing the small positive polydisks in the complement of the amoeba of \(H\), the set of log moduli of its zeros.

If \(D\) is strong with an edge, the minimal positive zeros are exactly
\[
 y_i=\frac{r_i}{(Ar)_i}\quad(r>0),\qquad
 YA r=r,\quad l^\top YA=l^\top,\quad l^\top r=1,\qquad
 \alpha_i=\frac{y_i H_i}{\sum_jy_jH_j}=l_i r_i .                      \tag{5}
\]
Here \(H_i=\partial_{y_i}H\). Each is smooth. A point \(y_i e^{\mathrm i\theta_i}\) on its torus is a zero precisely when there are unit complex numbers \(b_i\) with \(e^{\mathrm i\theta_i}b_j=b_i\) on every arc. The positive radial singularity is simple. At this radius each \(F_i\) is analytic and takes the value one. For a general digraph the component determinants multiply, and the positive boundary is reached when the largest component spectral radius of \(YA\) first equals one.

**Proof.** In a determinant permutation a nontrivial cycle of length \(k\) contributes sign \((-1)^{k-1}(-1)^k=-1\). Cramer's rule gives the diagonal. Splitting closed walks at successive first returns gives \(W_{ii}=\sum_{j\ge0}F_i^j\), establishing nonnegativity of \(F_i\) and the gap. Differentiate \(-\log\det(I-sYA)\) in \(s\) and integrate the geometric series from zero to one formally. Differentiating instead in a row variable gives the derivative in (4).

For the coefficient identity let \(u_i=y_i\phi_i(u)\), \(\phi_i(t)=1+(At)_i\). The inverse map is \(y_i=t_i/\phi_i(t)\). Its Jacobian in logarithmic differentials is \(\det(I-\operatorname{diag}(t_i/\phi_i)A)\) by diagonal conjugation. In the coefficient integral for \(Q\), this cancels \(H^{-1}\). The resulting coefficient is \([t^a]\prod_i\phi_i(t)^{a_i}\), and total degree removes every constant choice. For justification, small product circles mapped by \(t_i/(1+s(At)_i)\), \(0\le s\le1\), stay in the punctured polydisk of analyticity of the integrand, and deformation preserves the residue. This is the linear [Lagrange–Good / MacMahon identity](https://arxiv.org/abs/math/0208174).

We recall the positive matrix facts used below. For irreducible \(B\ge0\) with an edge, normalizing \(Bx\) to sum one gives a continuous simplex map. A fixed point exists by the finite-dimensional fixed point theorem and has no zero entry by reachability. Diagonal conjugation and division by its eigenvalue give a stochastic matrix \(P\). The maximum modulus principle in a row gives spectral radius one and only constants fixed, by propagation of a maximum. Powers are bounded, so the eigenvalue one is algebraically simple. Applying the argument on the left gives a positive stationary law. A proper principal submatrix has some power with all row sums below one, by paths to the deleted set. Decreasing any positive entry strictly decreases the radius by the same loss argument. Block triangular form handles reducible matrices. In particular \(\limsup_k(\mathbf1^\top B^k\mathbf1)^{1/k}=\rho(B)\), by the finite Jordan expansion and a nonnegative eigenvector.

For \(\rho(|Y|A)<1\), (3) converges absolutely and exponentiation gives the series of \(Q\). On a positive ray with nonzero spectral radius its reciprocal gives a determinant zero and a pole. Nonnegative coefficients thus exclude convergence there and beyond. We will also use the elementary Pringsheim argument. At a finite radius of a nonnegative series, analyticity at the positive endpoint would give all derivatives there by monotone limits. Summing their Taylor series a little farther and interchanging nonnegative sums would extend convergence. The subcritical set is connected by coordinatewise decrease, and any path leaving it crosses a positive zero in log moduli. This proves the component assertion. Convexity follows by Hölder applied to the nonnegative series.

In the irreducible case proper decreases move inside. A positive zero above the first pole cannot be minimal. Separating the invariant hyperplane \(l^\top u=0\) from the eigenline gives
\[
 \operatorname{adj}(I-YA)=\kappa r l^\top,\qquad
 \kappa=-\left.\frac{d}{ds}H(sy)\right|_{s=1}>0 .                     \tag{6}
\]
Differentiation gives (5). The deleted determinant is nonzero there. Finally a complex eigenvector at eigenvalue one gives \(|u|\le YA|u|\). Pair with \(l\) for equality. Hence \(|u|\) is proportional to \(r\) and equality of phases in each row gives exactly the condition on \(b\). The converse follows by substitution. \(\square\)

**Which critical equations?** In the proposed \(\Phi=\sum_i w_i\log x_i-\log H(zx)\), the logarithmic derivatives in \(x_i\) are \(w_i+W_{ii}-1\), and the one in \(z\) is \(\sum_i(W_{ii}-1)\). They cannot vanish simultaneously for a probability \(w\) in the positive interior. At a pole \(\Phi\) is undefined. For extraction of \(Q^b\) the interior equations instead read \(a_i=b(W_{ii}-1)\), \(m=|a|\). For a smooth pole the constrained equations are \(H=0\), \(\alpha_i\propto y_iH_i\), as in (5). The girth gap alone specifies no universal positive polyradius.

## 2. A coefficient expansion and the information in a pole

Join vertices \(j,k\) in an undirected graph \(L\) when some row of \(A\) contains both. We use the smooth-point principle of [Pemantle and Wilson](https://arxiv.org/abs/math/0003192) in a form where the integral and every correction can be derived directly. Compare [Raichev and Wilson](https://arxiv.org/abs/0803.2914) for general higher-order expansions.

### Theorem 2. Balanced directions and the weighted game

Assume \(D\) strong with an edge. A positive probability \(\alpha\) occurs in (5) exactly when a flow positive on **every** arc has both margins \(\alpha\). For such a direction set
\[
 P_{ij}=A_{ij}r_j/(Ar)_i,\qquad K=\operatorname{diag}(\alpha)-
 P^\top\operatorname{diag}(\alpha)P .                                  \tag{7}
\]
If \(L\) is connected, \(r\) is unique up to scale, the minimal torus contains just the positive zero, and \(K_0\), obtained by removing the last row and column of \(K\), is positive definite. For \(a=m\alpha\) integral, fixed rational \(\alpha>0\) and any polynomial \(B\), put \(p=n-1\). For every \(J\ge1\),
\[
 [x^a]B(x)Q(x)=\frac{y^{-a}}{(2\pi m)^{p/2}\sqrt{\det K_0}}
 \left(\sum_{\nu=0}^{J-1} m^{-\nu} E_\nu(B)+O(m^{-J})\right),
 \qquad E_0(B)=B(y).                                                   \tag{8}
\]
The left side uses independent vertex variables, so the corresponding walk length is \(|a|\) for \(W\). Here are explicit all-order operations. Set \(\theta_n=0\), \(f_i(\theta)=\sum_jP_{ij}e^{\mathrm i\theta_j}\), and use homogeneous Taylor parts at zero,
\[
 \begin{split}
 S&=\sum_i\alpha_i(\log f_i-\mathrm i\theta_i)
    =-\theta^\top K_0\theta/2+\sum_{j\ge3}S_j,\qquad
 U=B\big((y_i e^{\mathrm i\theta_i}/f_i)_i\big)=\sum_{j\ge0} U_j,\\
 E_\nu(B)&=\mathbb E\,[s^{2\nu}]
  \left(\sum_{j\ge0}U_j(Z)s^j\right)
  \exp\left(\sum_{j\ge3}S_j(Z)s^{j-2}\right),
 \qquad Z\sim N(0,K_0^{-1}).
 \end{split}                                                          \tag{9}
\]
Only polynomial moments are needed. In particular (8) applies entrywise to \(W\) with \(B=\operatorname{adj}(I-XA)_{ij}\), and division of the diagonal coefficients by \(a_i\) gives those of \(\log Q\). A first return has exactly one departure from its root, so \(F_i\) has no coefficients on these rays once \(a_i>1\).

There is an exact game identity even if \(L\) is disconnected. On the positive boundary define
\[
 R(y)=\lim_{s\uparrow1}(1-s)W(sy)\mathbf1,\quad
 b(y)=R(y)/\mathbf1^\top R(y),\qquad
 v_q(D)=\sup_{y:\,\rho(YA)=1,\ y>0}\ \min_i b_i(y)(1+q/y_i).           \tag{10}
\]
If \(L\) is connected one may restrict (10) to rational directions as in (8), replacing \(b(y)\) by
\[
 \lim_{m\to\infty,\ m\alpha\ \mathrm{integral}}
 \frac{[z^m x^{m\alpha}]W(zx)\mathbf1}
 {[z^m x^{m\alpha}]\mathbf1^\top W(zx)\mathbf1}.                      \tag{11}
\]
On any digraph the following related radius formula uses no irreducibility. For row-stochastic \(T\) write \(B_T=TM\), \(Q_T(x)=1/\det(I-XB_T)\). Then
\[
 v_q(D)=\min_T\ \max_{w\in\Delta_V}\rho(\operatorname{diag}(w)B_T)
 =\min_T\ \limsup_{m\to\infty}
 \left(\max_{|a|=m}
 \frac{[x^a]Q_T}{\binom m{a_1,\ldots,a_n}}\right)^{1/m}.             \tag{12}
\]
In particular a subexponential upper bound for the normalized coefficients of one such determinant suffices for weighted CH. This changes the transition matrix. Section 9 proves the necessity of some directional information.

**Proof.** A solution supplies the flow \(\alpha_iP_{ij}\). Conversely, among flows on the given arcs with the required margins maximize \(-\sum_{ij}f_{ij}\log f_{ij}\), with zero terms interpreted by continuity. Mixing with a strictly positive flow increases this quantity at a zero entry by order \(-t\log t\), exceeding the bounded linear losses elsewhere. At the interior maximum the gradient annihilates all zero-margin perturbations. It is therefore a sum of a row and a column potential by elementary linear algebra. Exponentiating and normalizing gives (7), with \(l_i=\alpha_i/r_i\) satisfying (5). Strict concavity gives a unique flow. Two right vectors must be proportional on each row's successors, hence globally when \(L\) is connected. The phase criterion of Theorem 1 then forces \(b\) there to be constant. The form \(K\) is a sum of row variances with weights \(\alpha_i\), so its kernel consists exactly of vectors constant on components of \(L\).

For the integral, first use a monomial \(B=x^c\), so (4) applies at \(a-c\). Replacing \(t_j\) by \(r_j e^{\mathrm i\theta_j}\) gives the factor \(y^{-a+c}\), and the last angle may be set to zero by homogeneity. The integral with measure \(d^p\theta/(2\pi)^p\) has local integrand \(y^{-a} e^{mS}U\). Sum over the monomials. Away from zero the absolute value after removing \(y^{-a}\) is exponentially small, since simultaneous equality \(|f_i|=1\) requires the same phase on all successors of each row. This estimate uses the original nonnegative exponents \(a_i-c_i\), so zeros of \(f_i\) cause no problem. Stationarity removes the linear term and the quadratic term follows by differentiation.

For precision, put \(\theta=m^{-1/2}z\). On a small fixed ball in \(\theta\), \(\Re S\le-c\|\theta\|^2\) for some \(c>0\). The part \(\|z\|>m^{1/10}\) there is smaller than every power of \(m^{-1}\). In the remaining ball expand \(U(sz)\exp(\sum_{j\ge3}s^{j-2}S_j(z))\) through degree \(2J-1\) at \(s=m^{-1/2}\). On the complex circle \(|s|=\epsilon/(1+\|z\|)^3\) this function is uniformly bounded by analyticity and the cubic start. The Taylor remainder is bounded by \(C_Jm^{-J}(1+\|z\|)^{6J}\) for large \(m\). Gaussian integration kills odd terms and gives (8)–(9). Completing the square gives moment series \(\exp(t^\top K_0^{-1}t/2)\), making the operations exact.

By (6) the limit \(R=r(l^\top\mathbf1)\), also the Cesàro limit of the vectors \((YA)^k\mathbf1\) by bounded stochastic powers and Jordan expansion. Normalizing \(r\) yields \(b\), with \(Ab\) having coordinates \(b_i/y_i\). Every positive probability occurs, and these are dense in the simplex. This proves (10). For (11) use (6) and (8). Rational directions suffice by taking positive rational \(r\) tending to any positive \(r\). The stationary equations for the corresponding rational \(P\) have a unique rational normalized solution.

Finally a maximizing \(w\) has \(TMw\ge v_q\mathbf1\), so \(TM\operatorname{diag}(w)\) has radius at least \(v_q\) by iteration. The two matrix orders have equal determinants after subtraction from identity. Taking \(T=\mathbf1p^\top\) with an optimal dual law attains the bound. For fixed \(T\) write \(R_*=\max_w\rho(\operatorname{diag}(w)B_T)\). The maximum coefficient ratio in (12) dominates \([s^m]Q_T(sw)\) since the multinomial probabilities sum to one. The latter has limsup root equal to the radius's reciprocal by (3). Conversely \([s^m]Q_T(sw)\le\binom{m+n-1}{n-1}R_*^m\) by expanding the reciprocal eigenvalue factors. At \(w=a/m\), the multinomial atom \(a\) is a mode, since moving a unit from a coordinate above \(a_i\) to one below \(a_j\) increases the probability. Its probability is at least \((m+1)^{-n}\). Nonnegativity now bounds every ratio up to a polynomial factor. This proves (12). \(\square\)

## 3. Tight intervals and finite enumerators

### Theorem 3. Spectral collisions, first-return poles and finite sets

Let \(D=I(N,d)\), \(N=qd+1\), on residues modulo \(N\) with steps \(1,\ldots,d\), \(d\ge1\). A positive sum of at most \(q\) steps is less than \(N\), and \(q\) steps \(d\) followed by one step \(1\) close. Uniform strategies have value one. With \(f(t)=\sum_{j=1}^dt^j\), \(\omega=e^{2\pi\mathrm i/N}\) and \(\lambda_j=f(\omega^j)\), set \(H(z)=H(z\mathbf1)\). Marking total advance by \(u\), the formulas are
\[
 \begin{split}
 H(z,u)&=\prod_{j=0}^{N-1}(1-zf(u\omega^j))
       =\operatorname{Res}_t(t^N-1,1-z f(ut)),\\
 W_{ab}(z,u)&=N^{-1}\sum_j\frac{\omega^{j(a-b)}}{1-zf(u\omega^j)},\quad
 G_D(z,u)=\frac{N}{1-zf(u)},\\
 D_0(z,u)&=H(z,u)-zH_z(z,u)/N,\qquad F_a(z,u)=1-H(z,u)/D_0(z,u).
 \end{split}                                                         \tag{13}
\]
Thus \([z^k u^s]W_{ab}=[s\equiv b-a\bmod N][t^s]f(t)^k\). For \(k>0\) the latter polynomial coefficient is \(\sum_{j=0}^k(-1)^j\binom kj\binom{s-dj-1}{k-1}\), taking a binomial as zero when its upper entry is too small.

The finite pole collision locus for \(H\) in the \(u\)-plane is the union \(f(u\omega^j)=f(u\omega^k)\ne0\) for \(j\ne k\). Vanishing factors \(f(u\omega^j)=0\) send reciprocal roots to infinity. At \(u=1\) the only possible repeated eigenvalue is \(-1\), of multiplicity \(\gcd(N,d+1)-1\) when present. For the full vertex marking the corresponding equation is \(\operatorname{Res}_z(H,H_z)=0\) on a stratum of fixed positive degree. For \(F\) use the same resultant with the reduced denominator \(D_0/\gcd(H,D_0)\), computed after specialization. These are polynomial prescriptions solely in \(q,d\) and the marks, with cancellations removed.

For \(u>0,\ d\ge2\), \(1/f(u)\) is the unique dominant pole of \(Q\) and of each walk entry. The dominant pole of \(F_a\) is the unique smallest-modulus zero of \(D_0\), positive, simple and strictly larger than \(1/f(u)\). For \(d=1\), \(H=1-(zu)^N,\ F_a=(zu)^N\), with all rotations retained for the walk poles. Every univariate coefficient, including subdominant terms, is given by the following finite rule. For a reduced rational function \(R=P/D\) write \(b_\xi\) for the multiplicity of a pole \(\xi\), and \(P_0\) for the polynomial part. Then
\[
 [z^k]R=[z^k]P_0+
 \sum_{\xi}\xi^{-k}\sum_{j=1}^{b_\xi}\binom{k+j-1}{j-1}
 \frac{(-\xi)^{b_\xi-j}}{(b_\xi-j)!}
 \left(\frac{d}{dz}\right)^{b_\xi-j}
 \big[(1-z/\xi)^{b_\xi}R(z)\big]_{z=\xi}.                            \tag{14}
\]
For \(\log Q\) the coefficient at \(k>0\) is \(\sum_j f(u\omega^j)^k/k\), with leading term \(f(u)^k/k\) for \(d\ge2\).

In the uniform multivariate direction for \(d\ge2\), take \(\alpha_i=1/N\), \(y_i=1/d\) in (8)–(9), and
\[
 \det K_0=N^{-N}\prod_{j=1}^{N-1}(1-|\lambda_j|^2/d^2),\qquad
 \kappa=\prod_{j=1}^{N-1}(1-\lambda_j/d).
                                                                         \tag{15}
\]
For instance \(d=2\) gives \([x^{a\mathbf1}]Q=\sum_{j=0}^{a}\binom aj^N\). For \(d=1\), \(Q=1/(1-\prod_i x_i)\), so the balanced coefficient is always one.

**Proof.** The Fourier columns \((\omega^{ja})_a\) diagonalize the marked matrix, giving the first two lines of (13). The common diagonal is \(1-zH_z/(NH)\), giving the rest. Expanding \(t^k(1-t^d)^k/(1-t)^k\) gives the binomials. No \(\lambda_j\) vanishes since \(\gcd(N,d)=1\). On the unit circle \(f(t)/\overline{f(t)}=t^{d+1}\) at nonzeros. Equal values at distinct \(s,t\ne1\) give \(s^{d+1}=t^{d+1}=c\), then \((s-c)/(1-s)=(t-c)/(1-t)\) forces \(c=1\). The value at one cannot recur by equality in the triangle inequality (directly for \(d=1\)). This proves the collision claim. A multiple finite root is exactly a common root with the derivative, giving the resultant tests.

For \(d\ge2\) and \(u>0\), equality in the maximal Fourier modulus forces \(\omega^j=1\). Deleting 0 leaves the directed cycle \(1,\ldots,N-1,1\) and a cycle one shorter by skipping 2. Thus the deleted graph is strong with coprime return lengths. In a stochastic conjugate any unit eigenvalue forces phase propagation along arcs by equality at maximum modulus, and every cycle length annihilates its phase. The deleted matrix therefore has just its simple positive eigenvalue at maximal modulus. The first return is \(z^2 A_{0,-0}(I-zA_{-0,-0})^{-1}A_{-0,0}\) using the step-weighted matrix. Its positive residue in the \(1-z/\xi\) convention cannot cancel. Strict radius decrease gives the ordering. Taylor expansion at each pole and the binomial theorem give (14), an exact all-order expansion. When \(d\ge2\), the graph \(L\) contains the undirected circle. Fourier diagonalization of (7) gives a simple constant null vector and the other eigenvalues \(N^{-1}(1-|\lambda_j|^2/d^2)\). Each principal cofactor equals their product divided by \(N\), by (6) on the constant line. For two steps the flow counts in (4) select the same number of first steps in every row by column balance. \(\square\)

**An explicit first correction.** For \(d=2,\ m=Na\), the common-direction integral for \(B=1\) has phase \(N^{-1}\sum_i\log\cos((\theta_{i+1}-\theta_{i+2})/2)\) near zero. The exponential linear phases cancel. In (9) the successive differences of \(Z\) have covariance \(4N(I-\mathbf1\mathbf1^\top/N)\), since the pinned coordinates map bijectively onto the zero-sum difference space and the quadratic density there is proportional to \(\exp(-\|\cdot\|^2/(8N))\). The quartic coefficient in \(\log\cos(t/2)\) is \(-1/192\) and the cubic vanishes. Thus \(E_1(1)=-3[4(N-1)]^2/192\). The cycle Laplacian with one site removed has determinant \(N\), by the tridiagonal recursion \(D_j=2D_{j-1}-D_{j-2}\) with \(D_0=1,D_1=2\). Consequently
\[
 \sum_{j=0}^a\binom aj^N=
 \frac{2^{Na}}{\sqrt N}\left(\frac{2}{\pi a}\right)^{(N-1)/2}
 \left(1-\frac{(N-1)^2}{4Na}+O(a^{-2})\right).                        \tag{15a}
\]

**A second exact evaluation of the diagonal.** Let \(J_{b,j}\) have as indices the \(j\)-subsets of a \(b\)-set, with an entry one for disjoint sets and zero otherwise. An impossible subset size gives trace zero. For \(d=2\) one has
\[
 \sum_{i=0}^a\binom ai^N
 =\sum_{r=a}^{\lfloor aN/g\rfloor}\sum_{b=0}^r
 \binom rb\operatorname{tr}\big(J_{b,r-a}^N\big).                     \tag{15b}
\]
Indeed two simple cycles cannot be disjoint since \(2g>N\). A simple cycle winds either once, omitting an arbitrary independent set of the undirected unit circle, or twice, necessarily using all \(N\) steps of size two. The second option is a single cycle since \(N\) is odd. Thus \(Q\) lists ordered cycles by (3). In a list of \(r\) cycles select \(b\) one-turn positions. Each site must be omitted at exactly \(r-a\) of these positions, with consecutive sites requiring disjoint choices. This proves the trace expression, including the two distinct Hamiltonian cycles. Lengths give the bounds on \(r\).

**Joint length and advance.** There is also an all-order expansion when the advance mark is extracted. Here are the data for the interior saddle, with \(d\ge2\). For \(R=W_{ab},Q,F_a\) use, respectively,
\[
 \begin{array}{c|c|c|c}
 R & \lambda(t)& U(t)&\text{permitted advance }s\\ \hline
 W_{ab}& f(t)&1&s\equiv b-a\bmod N\\
 Q& f(t)&\prod_{j=1}^{N-1}(1-f(t\omega^j)/f(t))^{-1}&s\equiv0\bmod N\\
 F_a& 1/\xi(t)& H(\xi(t),t)/(\xi(t)D_{0,z}(\xi(t),t))&s\equiv0\bmod N
 \end{array}                                                         \tag{15c}
\]
Here \(\xi(t)\) is the first positive zero of \(D_0(z,t)\). Write \(\mathcal D=t\,d/dt\). At a fixed ratio \(s/k=\mathcal D\log\lambda(t)\) with \(t>0\), put \(V=\mathcal D^2\log\lambda(t)\). For permitted indices,
\[
 [z^ku^s]R=\frac{c_R\lambda(t)^k t^{-s}}{\sqrt{2\pi kV}}
 \left(U(t)+\sum_{\nu=1}^{J-1}e_\nu k^{-\nu}+O(k^{-J})\right),\quad
 c_W=1,\quad c_Q=c_F=N .                                               \tag{15d}
\]
The coefficients are (9) in dimension one for phase \(\log(\lambda(te^{\mathrm i\theta})/\lambda(t))-\mathrm i\theta s/k\), amplitude \(U(te^{\mathrm i\theta})\), and variance \(V^{-1}\) in the Gaussian integral. At forbidden indices the coefficient is zero. For \(\log Q\) simply multiply the \(W_{aa}\) coefficients by \(N/k\) for \(k>0\).

To prove this, the walk entry at permitted advance reduces exactly to one coefficient of \(f^k\). Its logarithmic second derivative is the positive variance of the step with probabilities \(t^j/f(t)\), and span one leaves only the zero angle. For \(Q\) and \(F_a\), extract the simple dominant \(z\)-pole first, giving (15c) by (13). The remainder is uniformly exponentially smaller near zero angle by a slightly larger fixed \(z\)-circle after subtracting the pole. Both functions are invariant under \(u\mapsto\omega u\) by closed-walk advance. For \(Q\), equality of spectral moduli away from these rotations is excluded by the Fourier factors. For the deleted matrix \(B(t)\) defining \(\xi\), equality at a complex tilt would force constant phase propagation on arcs up to a common eigenphase \(\phi\), by the modulus argument of §1. Hence every cycle with advance \(s'\) and length \(k'\) satisfies \(s'\theta\equiv k'\phi\bmod 2\pi\). The two deleted cycles of lengths \(N-1,N-2\) both advance \(N\), forcing \(\phi=0\) modulo \(2\pi\) and \(N\theta=0\) modulo \(2\pi\). Compactness bounds the remaining contribution exponentially by the coefficient integral on larger \(z\)-circles.

For the curvature of the deleted matrix, let \(r(t)>0\) be a locally analytic positive eigenvector at \(\lambda(t)\), available by simplicity and a nonzero cofactor. Normalize the rows to \(P_{ij}=B_{ij}r_j/(\lambda r_i)\) and write \(h_i=\mathcal D\log r_i\), \(\mu=\mathcal D\log\lambda\). Twice differentiating the row sums gives
\[
 V=\sum_{ij}\pi_iP_{ij}(\mathrm{step}_{ij}+h_j-h_i-\mu)^2,             \tag{15e}
\]
where \(\pi\) is stationary. Indeed the terms \(\mathcal D h_j-\mathcal D h_i\) cancel after averaging. Vanishing would make every cycle have mean advance \(\mu\), contradicted by the same two cycles. Thus the saddle is unique whenever the ratio is in the image of the logarithmic derivative. The integral proof of (9) now gives (15d), with \(N\) identical contributions in the invariant cases. At slope endpoints or for finite indices (13)–(14) remain exact. The expansion does not assert uniformity as the saddle escapes to zero or infinity.

### Finite sets, paths, colorings and covers

Here are precise interpretations of the finite enumerators. In the square-free algebra \(x_i^2=0\), \(\mathcal S=\mathbf1^\top W(zx)X\mathbf1\) counts directed simple paths, including a singleton. Indeed the last factor marks the only vertex a departure product would miss. Equivalently take just the square-free terms in the ordinary series. For a count by length and the size of a containing set, sum \(\mathcal S\) on all induced subsets with weight \(u^{|S|}\), setting surviving marks to one after extraction. A path on \(k+1\) vertices receives \(u^{k+1}(1+u)^{n-k-1}\). For the interval its unweighted count is
\[
 N\sum_{s_1,\ldots,s_k=1}^d
 \prod_{0\le i<j\le k}
 [\,N\nmid s_{i+1}+\cdots+s_j\,] .                                   \tag{16}
\]
Distinct partial sums are precisely the required condition. Dropping it gives ordinary walks. If the vertex set of a walk must be independent, only singletons remain. Another useful independence convention is a family of mutually vertex-disjoint simple paths. Its generating polynomial, with a variable \(b\) per path, is \(\exp(b\mathcal S)\) in the square-free algebra. Taking \([x^{\mathbf1}]\) imposes a cover, since the factorial removes the orders of disjoint nonempty components. The analogous simple-cycle series uses \(\log Q\) in place of \(\mathcal S\), since each simple cycle has as many rooted copies as its length.

For \(\mathcal B\) equal to the acyclic sets or the independent sets put \(B(x)=\sum_{S\in\mathcal B}x^{\mathbf1_S}\), including the empty set. The following formulas give the size polynomials on the interval, and a bivariate coloring series on every graph. Write \(u\mathbf1\) for a common variable, \(B_{\rm ac},B_{\rm ind}\) for the two choices, and let \(\chi_D(r,b)\) count admissible colorings from \(r\) labeled colors marking the number used by \(b\).
\[
 \begin{split}
 B_{\rm ac}(u\mathbf1)&=(1+u)^N-\sum_{s=1}^N\frac Ns u^s[t^N]f(t)^s,\\
 B_{\rm ind}(u\mathbf1)&=1+\sum_{s=1}^{\lfloor N/(d+1)\rfloor}
 \frac Ns\binom{N-ds-1}{s-1}u^s,\\
 \sum_{r\ge0}t^r\chi_D(r,b)&=[x^{\mathbf1}]\frac{1}{1-t(1+b(B(x)-1))}
 =\sum_{j=1}^n\frac{(bt)^j}{(1-t)^{j+1}}[x^{\mathbf1}](B(x)-1)^j .
 \end{split}                                                          \tag{17}
\]
As in [Pillar 34](../astra_datg34_directed_incidence_hopf_algebras_and_chromatic_symmetric_allq/report.md), a nonempty cyclically ordered set contains a directed cycle exactly when all forward gaps are at most \(d\). Otherwise cutting at a longer gap makes all arcs increase. Independence means all gaps exceed \(d\). Count gap compositions with one of \(N\) starting sites and divide by \(s\). This proves the first two lines, including the singleton convention. The last line assigns one set to each color and extracts disjoint coverage. For \(b>0\) the pole at one has exact order \(n+1\) by singleton colors. The coefficient is the finite sum with the rational factors replaced by \(b^j\binom rj\). These are all orders in \(r\). For fixed order all other finite polynomials here have eventually zero coefficients. There is no Airy singularity in a finite polynomial or univariate rational function. Logs occur in (3) and fractional exponents require another operation or a limit.

## 4. Substitution and the source of fractional powers

### Theorem 4. Marked composition, towers and an unbounded grammar

For a base graph \(B\) with adjacency \(C\), let \(D=B[H_1,\ldots,H_b]\) preserve all child arcs and put complete joins in the indicated directions. A crossing closed walk projects after erasing internal steps to a positive closed walk, so the class is closed under substitution. Regrouping nested cells gives the same arcs, since the first level at which two addresses differ determines the arc. Let \(U\) be the vertex by cell indicator matrix and \(R\) the block diagonal matrix of the child resolvents. Put \(L=U^\top R XU=\operatorname{diag}(l_i)\). Then
\[
 \begin{split}
 H_D&=\left(\prod_i H_{H_i}\right)\det(I-zLC),\\
 W_D&=R+zRXU C(I-zLC)^{-1}U^\top R,\\
 U^\top W_D XU&=(I-zLC)^{-1}L,\quad
 F_{D,v}=1-\left(R_{vv}+z[RXU C(I-zLC)^{-1}U^\top R]_{vv}\right)^{-1}.
 \end{split}                                                          \tag{18}
\]
Extracting \(z^k\) gives the exact \(k\)-step laws. For independent paths use the square-free reduction of §3 after marking the terminal vertex. For the two set enumerators, substitute \(B_{H_i}(x)-1\) into the base set polynomial of the same kind. A selected nonempty family of cells supports a crossing cycle precisely if it contains a base cycle, and the analogous statement holds for an edge.

For identical children \(H\) at unit marks, and a tight interval \(T=I(N,d)\),
\[
 G_{B[H]}(z)=G_H(z)G_B(zG_H(z)),\qquad
 G_{T^{\circ j}}(z)=\frac{N^j}{1-D_jz},\qquad
 D_j=d\,\frac{N^j-1}{N-1}=\frac{N^j-1}{q}.                            \tag{19}
\]
Every fixed tower has one simple total-walk pole. Normalizing lengths by \(D_j\) and counts by \(N^j\) gives the same function at every positive depth. More generally if both the base and the identical child contain cycles the first positive outer pole is reached strictly before the child pole.

There is a different series for ordered substitution expressions built from a leaf and one \(N\)-ary operation labeled by \(T\). Count expressions, allowing distinct parenthesizations, by internal nodes. Then
\[
 C(t)=1+t C(t)^N,\quad [t^m]C=\frac{\binom{Nm}{m}}{(N-1)m+1},\quad
 \tau=\frac N{N-1},\quad t_*=\frac{(N-1)^{N-1}}{N^N},\qquad
 C(t)=\tau-c\sqrt{1-t/t_*}+O(1-t/t_*),\quad
 c=\sqrt{\frac{2N}{(N-1)^3}}.                                         \tag{20}
\]
With \(0<a<1\) marking a connector between consecutive expressions, the nonempty ordered list has series \(J=C/(1-aC)\). For \(a\tau<1,=1,>1\), respectively, its coefficient equivalents are
\[
 [t^m]J\sim
 \begin{cases}
 c\, t_*^{-m}m^{-3/2}/(2\sqrt\pi(1-a\tau)^2),\\
 \tau^2 t_*^{-m}m^{-1/2}/(c\sqrt\pi),\\
 t_a^{-m}/(a^2 t_a C'(t_a)),\quad C(t_a)=1/a,\quad 1/\tau<a<1 .
 \end{cases}                                                         \tag{21}
\]
In the list model \(a<1\) is required for a finite constant term. A separate lacunary series of perfect towers, marked by leaves, is \(L_N(t)=\sum_{j\ge0}t^{N^j}\). It has the unit circle as a natural boundary and a nonconstant logarithmically periodic term on the positive radius.

**Proof.** The matrix to invert is \(R^{-1}-zXUCU^\top\). Factoring the first term and eliminating the rectangular pair proves the determinant identity. Multiplication proves the inverse identity. Equivalently the summand with \(h\ge1\) crossings is \(z^h RXUC(LC)^{h-1}U^\top R\). Internal runs are chosen independently, so this is also a coefficient convolution. A repeated child gives scalar \(L=G_H I\) at unit marks. Degrees on towers obey \(D_{j+1}=D_j+dN^j\) and the order multiplies by \(N\). This proves (19). For a cyclic child \(zG_H(z)\) increases from zero to infinity at its first positive pole by nonnegativity and rationality. Hence it reaches the positive base radius earlier, with positive finite derivative. More generally at the first positive singularity of \(G_D\) the pole order is the largest number of components with maximal spectral radius on a path of the component graph. Block inversion sums products of component resolvents separated by transition blocks. Each critical block has a simple pole with positive leading matrix, all subcritical blocks along such a path have positive resolvent entries there, and no leading term cancels. An acyclic graph gives a polynomial.

Splitting off the root proves the grammar. For \(V=C-1\) change variables \(t=V/(1+V)^N\) in the coefficient residue, or integrate by parts to obtain \([t^m]V=m^{-1}[u^{m-1}](1+u)^{Nm}\) for \(m>0\). The inverse \(t=(C-1)/C^N\) first has zero derivative at \(\tau\), where the second derivative is strictly negative. Taylor inversion gives (20) and a convergent expansion in the square root, since the double zero factors as a square times a nonvanishing analytic function. The positive branch increases from one to \(\tau\), so Pringsheim gives radius \(t_*\). At finite nonzero \(t\) a multiple root requires exactly \(C=\tau,t=t_*\) by the two polynomial equations, and roots stay bounded on compact sets avoiding zero. Thus continuation is possible across the rest of the circle. Equality in the triangle bound for \(C\) on a circle of convergence forces argument zero by its positive consecutive coefficients.

Composition with \(C/(1-aC)\) now gives the two displayed powers at \(t_*\), or a simple pole earlier. For detail on coefficient transfer, the exact coefficient of \((1-t/t_*)^\beta\) is \(t_*^{-m}(-1)^m\binom\beta m\). At \(\beta=-1/2\) the factor is \(4^{-m}\binom{2m}m\sim1/\sqrt{\pi m}\) by Wallis' product, and at \(1/2\) it is that factor divided by \(1-2m\). A local remainder \(O(|1-t/t_*|^\gamma)\) after truncation contributes \(O(t_*^{-m}m^{-\gamma-1})\) for \(\gamma>-1\). Indeed deform the coefficient circle into a slightly larger slit disk, running along the two banks at \(t=t_*(1+x)\), \(1/m\le x\le\epsilon\), and a circle of radius \(t_*/m\) about the endpoint. The bank integral is bounded by a constant times \(\int_0^\epsilon x^\gamma e^{-mx/2}dx\) after removing \(t_*^{-m}\). The small circle has the same bound, the outer part is exponentially small. Analytic polynomial terms eventually vanish. This proves (21) and justifies arbitrary further orders by expansion.

Finally \(L_N(t)=t+L_N(t^N)\). At every \(N^j\)-th root of unity the tail on a radius diverges, and these roots are dense. Write \(t=e^{-x}\), \(\log_N(1/x)=k+s,\ 0\le s<1\). Reindexing gives
\[
 L_N(e^{-x})=\log_N(1/x)+P(s)+O(x),\qquad
 P(s)=-s+\sum_{j\in\mathbb Z}\big(e^{-N^{j-s}}-[j<0]\big).             \tag{22}
\]
The omitted negative tail is geometric. Shifting the index proves periodicity. For a nonzero integer \(h\), termwise differentiation and \(u=N^{j-s}\) give the Fourier coefficient of \(P'\) as \(\int_0^\infty e^{-u}u^{2\pi\mathrm i h/\log N}du\). It is nonzero. Indeed replace \(e^{-u}\) on \([0,m]\) by \((1-u/m)^m\) and zero outside. Dominated convergence and repeated integration by parts give the limiting modulus at imaginary exponent \(\mathrm i b\) as \(\lim_m \frac m{m+1}\prod_{j=1}^{m+1}(1+b^2/j^2)^{-1/2}>0\), by convergence of the logarithm sum. Thus the oscillation is real and belongs to this specific depth sum. \(\square\)

## 5. A transfer matrix for directed routes

### Theorem 5. Enumeration and cycle determinants on a ring of routes

Fix \(m>q\). On cyclically labeled hubs \(i\in\mathbb Z/m\), draw internally disjoint directed routes from \(i\) to \(i+1\) and to \(i-1\) of lengths \(2\) and \(q\), respectively. Each bit \(s_i=1\) adds a shortcut on both outgoing routes from \(i\) to the second vertex after \(i\), preserving the original arcs. This gives \(m(q+1)\) vertices and strong connectivity. Write \(A_s\) for the adjacency matrix. The graph is \(q\)-free exactly when no two cyclically consecutive bits are one. We count labeled graphs with the hubs and routes specified, so each admissible word gives one object. With the sum restricted to such words,
\[
P_m(u)=\sum_s u^{|s|}=\lambda_+^m+\lambda_-^m,\qquad
\lambda_\pm=\frac{1\pm\sqrt{1+4u}}2,\qquad
[u^k]P_m=\frac{m}{m-k}\binom{m-k}{k}
\quad(0\le k\le\lfloor m/2\rfloor). \tag{23}
\]
Moreover put \(L_{s,t}=\mathbf1_{s+t\le1}u^s(z+s)\) and
\[
T_{(s,a),(t,b)}=\mathbf1_{s+t\le1,\ a+b\le1}\,u^s(-z^q)^b(z+s)^{a+b},
\qquad s,t,a,b\in\{0,1\}. \tag{24}
\]
Then the complete signed cycle enumeration satisfies
\[
\sum_s u^{|s|}\det(I-zA_s)
=\operatorname{tr}(T^m)-\operatorname{tr}((zL)^m)-\operatorname{tr}((z^{q-1}L)^m). \tag{25}
\]
All these formulas are rational in the length variable \(x\) after summing over \(m>q\). Each term \(\operatorname{tr}B^m\) gives \(\operatorname{tr}((xB)^{q+1}(I-xB)^{-1})\).

*Proof.* Every simple cycle meets a hub. Its hub projection is either an immediate reversal along a bond, with minimum length \(q+2-s_i-s_{i+1}\), or a full turn of length at least \(m\). This proves the exclusion rule. The trace of \(\begin{pmatrix}1&u\\1&0\end{pmatrix}^m\) counts the valid labeled words, giving the two roots above. For \(k>0\) distinguish a marked hub and choose the \(k\) positive zero gaps totaling \(m-k\). This gives \(m\binom{m-k-1}{k-1}/k\) words. The coefficient at zero is one.

The interior graph is acyclic. Eliminating it in \(I-zA_s\) contributes determinant one, leaving \(I-K\) on hubs with \(K_{i,i+1}=z(z+s_i)\) and \(K_{i,i-1}=z^{q-1}(z+s_i)\) by summing routes up to the next hub. A permutation contributing to \(\det(I-K)\) consists of a matching of adjacent transpositions and fixed points, or one of the two full turns. In a matching write \(a,b\) for the occupation of the preceding and following bonds at hub \(i\). Each occupied bond contributes \(-z^q\) and both endpoints contribute their respective route factors \(z+s_i\). This is exactly the product of \(T\) entries. The full turns have negative sign and give the two \(L\) terms. Finally the dual distribution uniform on the \(mq\) interior vertices has column loads at most \(\max(2q,1+q)/(mq)=2/m<1\), since a hub has two interior predecessors and each interior vertex at most one. \(\square\)

At \(u>0\) the graph count has simple dominant pole \(x=1/\lambda_+\) and entropy \((q+1)^{-1}\log\lambda_+\) per vertex, with exact relative correction \((\lambda_-/\lambda_+)^m\). The \(\lfloor m/2\rfloor\) zeros of \(P_m\) are
\[
-\frac1{4\cos^2((2j-1)\pi/(2m))},\quad 1\le j\le\lfloor m/2\rfloor . \tag{26}
\]
Indeed substituting \(u=-1/(4\cos^2\theta)\) gives \(\lambda_\pm=e^{\pm i\theta}/(2\cos\theta)\). The sharp common open zero-free disk thus has radius \(1/4\).

### Sharp transition for a second mark

**Contact law.** For the same labeled graphs let \(h(s)=\sum_i s_i s_{i+2}\) count consecutive marks at distance two, with cyclic indices. For every \(v>0\) let \(P_m(u,v)=\sum u^{|s|}v^{h(s)}\) over admissible marks. For every \(0<v\le9/8\) and \(m>q\) all its zeros in \(u\) are simple and negative. For each \(v>9/8\) every sufficiently large \(m\) has a nonreal zero. At the threshold the three eigenvalues coalesce at \(u=-8/27\). Even unimodality can fail after a positive activity rescaling.

*Proof.* Recording the last two bits in order \(00,01,10\) gives
\[
M=\begin{pmatrix}1&u&0\\0&0&1\\1&uv&0\end{pmatrix},
\quad P_m=\operatorname{tr}M^m,
\qquad p(\lambda)=\lambda^3-\lambda^2-uv\lambda+u(v-1). \tag{27}
\]
A closed state sequence counts each labeled word once. Direct expansion gives \(\operatorname{disc}_\lambda p=u(4v^3u^2+(-8v^2+36v-27)u+4(v-1))\). The quadratic in parentheses has discriminant \((9-8v)^3\). At \(v=1\) use the preceding two-eigenvalue formula. Otherwise set \(c=\cos\theta\), \(0\le\theta<\pi/2\). For \(0<v\le9/8\) choose the root \(r\) with \(0<|r|\le1\) of
\[
r+r^{-1}=\frac{1/(v-1)-4c^2}{2c}. \tag{28}
\]
For \(1<v\le9/8\) the right side is at least \(2\). For \(0<v<1\) it is strictly below \(-2\) since \(1/(1-v)>1\ge4c(1-c)\). In either case \(r\) varies continuously and has the sign of \(v-1\). Also \(2c+r>0\). Indeed for negative \(r\) and \(2c<1\) one has \(|r|+|r|^{-1}>2c+(2c)^{-1}\), hence \(|r|<2c\). Put \(R=(2c+r)^{-1}\) and \(t=rR^3/(v-1)>0\). The three roots at \(u=-t\) are
\[
Re^{i\theta},\quad Re^{-i\theta},\quad Rr. \tag{29}
\]
Their sum and product give the required coefficients, and their pair sum uses \((2c+r)(1+2rc)=vr/(v-1)\). The parameter \(t\) is continuous and injective, since the nonreal pair uniquely determines its argument for \(0<\theta<\pi/2\), and the initial point has only real roots. As \(c\downarrow0\), \(r\sim2c(v-1)\) and \(t\to\infty\), so \(t\) is increasing. Now
\[
R^{-m}P_m(-t,v)=2\cos(m\theta)+r^m . \tag{30}
\]
Signs alternate at \(\theta=j\pi/m\), \(0\le j\le\lfloor m/2\rfloor\), using a left limit at \(\pi/2\). Thus all \(\lfloor m/2\rfloor\) roots are simple negative. This also gives strict log-concavity of interior coefficients. Indeed multiplying a positive log-concave sequence \(a\) by a factor \(1+bu\), \(b>0\), changes the difference at index \(k\) to \((a_k^2-a_{k-1}a_{k+1})+b(a_ka_{k-1}-a_{k-2}a_{k+1})+b^2(a_{k-1}^2-a_{k-2}a_k)\), nonnegative by successive ratios and strictly positive by induction with zero extension.

For \(v>9/8\), the branch \(\lambda(0)=1\) continues analytically along the entire negative real axis, staying in \(((v-1)/v,1]\). Indeed
\[
u=\frac{\lambda^2(\lambda-1)}{v\lambda+1-v},\qquad
\frac{du}{d\lambda}
=\frac{\lambda(2v\lambda^2+(3-4v)\lambda+2(v-1))}{(v\lambda+1-v)^2} \tag{31}
\]
gives a positive derivative there because the quadratic has discriminant \(9-8v<0\), and the quotient tends to \(-\infty\) at the left endpoint. Near zero the other two eigenvalues vanish at zero and are uniformly smaller in modulus, so \(-m^{-1}\log P_m(-t,v)\to-\log\lambda(-t)\) coefficientwise. To see this, divide the trace by \(\lambda^m\) on a small complex disk and expand \(\log(1+O(\eta^m))\) there for some \(\eta<1\), then use the coefficient integral. If infinitely many \(P_m\) had only real roots, positivity of the coefficients and \(P_m(0,v)=1\) would give factorizations \(\prod_j(1+b_j u)\) with \(b_j>0\) on this subsequence. The limit would have nonnegative Taylor coefficients and linear coefficient \(1\) since \(\sum_j b_j=m\). A power series with nonnegative coefficients that continues analytically along the entire positive axis has infinite radius. Indeed at a finite positive radius \(R\) all derivatives tend by monotone convergence to the termwise sums at \(R\), and summing their Taylor series at \(R+\epsilon\) for small \(\epsilon>0\) gives convergence there by the binomial theorem. The limit would therefore dominate \(t\) on the positive axis, contradicting its bound \(\log(v/(v-1))\).

At \(v=9/8\) and \(u=-8/27\) one has \(p=(\lambda-1/3)^3\), \(p_u=-1/4\) at the triple root. Writing \(u+8/27=h^3\) and \(\lambda=1/3+h y\) gives \(y^3=1/4+9hy/8\), three analytic branches in \(h\) with distinct nonzero initial values. Exactly at this point \(P_m=3^{1-m}\), so the trace generating function in length still has a simple pole. Finally for \(m\ge5\) the first three coefficients of \(P_m(u/(2m),v)\) are \(1,1/2,(v+(m-5)/2)/(4m)\) by counting pairs at distance two. For \(v>2m\) they form a strict valley. \(\square\)

For positive activities the three-state matrix is irreducible with a loop. The maximal root of the displayed cubic is simple and strictly dominant by the phase argument of §3. Thus the entropy per vertex is \(\log\rho(M)/(q+1)\), with the other two powers giving the exact correction. For the signed determinant transfer the dominant poles in the length variable are reciprocals of eigenvalues of greatest modulus remaining after subtracting multiplicities of identical eigenvalues in the three traces. This rule also covers cancellations, since the trace of a matrix power is the sum of its eigenvalue powers with algebraic multiplicity.

At the threshold the nearest zero has a different scale from the hard-core case. In the preceding parametrization let \(r=e^{-\delta}\), so \(\cosh\delta=2/c-c\) and \(\delta=\sqrt{3}\theta+O(\theta^3)\). The first zero has \(m\theta=y_0+O(m^{-2})\), where \(y_0\) is the unique root of \(2\cos y+e^{-\sqrt3 y}=0\) on \((\pi/2,\pi)\). Indeed the rescaled equation converges there with error \(O(m^{-2})\) and strictly negative limiting derivative. Since \(Re^{\mathrm i\theta}-1/3=(1/\sqrt3+\mathrm i)\theta/3+O(\theta^2)\), the cubic expansion gives
\[
u_1=-8/27-\frac{32 y_0^3}{81\sqrt3\,m^3}+O(m^{-4}). \tag{32}
\]
This is a cubic collision of algebraic branches. The trace at each fixed length is a polynomial.

## 6. Weighted CH from comparison of first returns

Let \(V=\coprod_{i=1}^s V_i\), \(s\ge2\), and \(M=I+qA\). In each cell choose a probability \(p_i\) satisfying \(p_i^\top M_{ii}\le\mathbf1^\top\). Between distinct cells set
\[
c_{ij}=\max_{v\in V_j}\sum_{x\in V_i}p_i(x)A_{xv},\qquad c_{ii}=0. \tag{33}
\]
These coefficients measure the largest mass of a single target's predecessors. Assume the support of \(C=(c_{ij})\) is strong with girth at least \(q+1\). This is a hypothesis on the partition. Freeness alone need not survive contraction.

### Theorem 6. First-return comparison with randomized rows

Assign positive factors \(k_e\) to support arcs, and put \(K_e=k_e c_e\). It suffices for \(v_q(D)\le1\) that
\[
\prod_{e\in\gamma}k_e\ge\left(\frac q{|\gamma|-1}\right)^{|\gamma|}
 \quad\text{for every simple cycle }\gamma,\qquad \rho(K)\le1. \tag{34}
\]
One choice is \(k_e=q/(g_e-1)\), where \(g_e\) is the length of a shortest cycle through \(e\). Equality of the game forces \(s=q+1\), the support to be one directed cycle, every \(c_{i,i+1}=1\), and all maximizing cell masses to be \(1/s\). For strictly positive \(p_i\), equality then holds precisely when there are internal probability vectors \(b_i\) with \(M_{ii}b_i=\mathbf1\) and every vertex of \(V_i\) points to every vertex in the support of \(b_{i+1}\).

*Proof.* For an arbitrary probability \(w\) write \(u_i=w(V_i)\). Averaging the scores in cell \(i\) against \(p_i\) gives at most \(u_i+q(Cu)_i\). If every score is at least one, no \(u_i\) can be one, since an out-neighbor of \(i\) has no arc back to \(i\) in this support. Define
\[
t_i=\frac{qu_i}{1-u_i},\qquad H=C\operatorname{diag}(t),\qquad
 H(\mathbf1-u)\ge\mathbf1-u>0. \tag{35}
\]
Thus \(\rho(H)\ge1\). For a simple cycle \(\gamma\) of length \(l\),
\[
\prod_{i\in\gamma}(1-u_i)\ge
 \prod_{i\in\gamma}\sum_{j\in\gamma\setminus\{i\}}u_j
 \ge(l-1)^l\prod_{i\in\gamma}u_i. \tag{36}
\]
The last inequality is arithmetic–geometric mean at each vertex. This cycle product also appears in [Pillar 45](../astra_datg45_directed_statistical_mechanics_cluster_leeyang_lll_allq/report.md). Here it is applied after averaging local rows, with a separate cost for each support arc. Therefore \(\prod_{e\in\gamma}H_e/K_e\le1\), and splitting repeated vertices gives the same inequality for every closed walk. In particular every coefficient of every first-return series for \(H\) is bounded by its counterpart for \(K\). To retain the equality information let \(r_i\) be the maximum product of \(H_e/K_e\) along simple paths starting at \(i\), including the empty path. Removing closed pieces cannot decrease a product, so \(H_{ij}r_j\le r_i K_{ij}\). We have \(\rho(H)\le\rho(K)\le1\).

In fact no entry of this comparison can be strict. If \(a=(\mathbf1-u)/r\) coordinatewise, then \(Ka\ge a\) with a strict coordinate if any entry is strict. Summing the first \(s\) iterates of \(Ka-a\) makes every coordinate positive by strength. This gives \(K^sa>a\), contradicting \(\rho(K)\le1\). The same argument gives equality in (35), so a strict game violation is impossible. All cycle comparisons are now equalities. On each cycle all \(u_i\) are positive and (36) forces all mass to be on that cycle, equally divided because \(l\ge3\). Every vertex belongs to a cycle, hence every cycle spans. Any extra arc cuts off a shorter cycle. The support is a single \(s\)-cycle and (35) gives \(c_{i,i+1}=(s-1)/q\le1\), proving \(s=q+1\).

If the \(p_i\) have full support, no unrecorded cross arcs exist. For \(w|_{V_i}=b_i/s\), scores at least one imply \(M_{ii}b_i\ge\mathbf1+q(\mathbf1-A_{i,i+1}b_{i+1})\ge\mathbf1\). Averaging with \(p_i\) forces both inequalities to be equalities at every row. Substitution proves sufficiency. \(\square\)

### A branching return polynomial

Write \(h=q+1\). Form a directed figure eight from cycles of lengths \(h,h+1\) meeting only at a root. Replace each vertex by a directed \(h\)-cycle with uniform \(p_i\). Use complete joins on the indicated arcs except out of the root. There let \(q\) selected tails reach all vertices of the first short successor and two selected tails reach all vertices of the first long successor. The selections may overlap. This is strong and free by projection after erasing internal steps. Every individual internal row has an off-diagonal score \(q>1\), so point masses cannot replace the local probabilities. The two root first-return polynomials before and after shortest-cycle weighting are
\[
F_C(z)=\frac{qz^h+2z^{h+1}}h,\qquad
 F_K(z)=\frac{qz^h+2(q/h)^{h+1}z^{h+1}}h. \tag{37}
\]
Each excursion has exactly one route on its chosen cycle. Thus \(F_C(1)>1\) whereas \(F_K(1)<1\), since \((1+1/q)^{h+1}>2\). The root diagonal resolvent is \(1/(1-F)\), and strength makes its radius the reciprocal Perron root. Hence \(\rho(C)>1>\rho(K)\) and the theorem gives strict slack. For a sharp example take a single \(h\)-cycle of these same cells with complete joins. All the normalized internal laws can be uniform. Taking two cells per layer with one selected tail of each reaching both next cells gives instead \(\rho(C)=2/h\) by constant row sum.

### Prime examples with a cubic growth equation

For \(r\ge q+1\) arrange \(r\) copies of the increasing transitive digraph on labels \(1,\ldots,5\) in a cycle. Each forward join is complete except for \(2\to2\) and \(4\to4\). Projection proves freeness. Every tail sees the next label 5, which sees the entire following cell, proving strength. The uniform law on labels 5 gives both strategies of value \((q+1)/r\). A selected row sees one selected head and another row sees two, while every column sees one selected predecessor. In particular the theorem is sharp at \(r=q+1\). Label 1 has outdegree 9 and indegree 5, proving nonnormality by diagonal comparison. Label 5 has the reverse degrees.

A module is a set whose members have identical incoming and outgoing incidences with each outsider. A graph is prime if no proper module has size at least two. A module contained in a cell must be an interval since an intermediate omitted vertex distinguishes its endpoints. A consecutive pair is distinguished by the next cell's target with the even label of the pair. If a module meets two cells, it meets them all. Otherwise a missing cell preceding a met one has a vertex seeing some member there and none in another met cell. Now any omitted vertex misses the preceding cell, so it must miss every member of the module. This forces the next intersection to be a singleton bearing that omitted vertex's even label. There is consequently at most one omission per cell, contradicting the singleton. This proves primeness.

Let \(T\) be the internal matrix, \(E=\operatorname{diag}(0,1,0,1,0)\), \(J\) the all-ones matrix. The total walk series only uses the constant layer mode \(T+J-E\). Back substitution with \(U=I-zT+zE\) gives
\[
L=1+z\mathbf1^\top U^{-1}\mathbf1
   =\prod_{k=1}^5\left(1+\frac z{1+zE_{kk}}\right)
   =(1+z)(1+2z)^2. \tag{38}
\]
Indeed each successive row multiplies one plus \(z\) times the remaining tail sum by the corresponding factor. Summing the rank-one insertions of \(zJ\) gives
\[
G_D(z)=\frac{r(L-1)}{z(2-L)}
       =\frac{r(5+8z+4z^2)}{1-5z-8z^2-4z^3}. \tag{39}
\]
Thus \(\rho(A)\) is the unique positive root of \(t^3-5t^2-8t-4\), lying strictly between \(19/3\) and \(13/2\) by substitution and the strictly decreasing reciprocal equation. For \(r=q+1\) and every \(q>2\) this exceeds \((5r-1)/q=5+4/q\). At \(q=2\) such a separation is impossible for any oriented graph, since on a nonnegative Perron vector \(x\), \(2x^\top Ax\le(\sum x_i)^2-\|x\|^2\le(n-1)\|x\|^2\).

The choice of cycle costs need not be uniform. In the coordinates \(\log k_e\) the cycle constraints are linear and \(\log\rho(K)\) is convex. Indeed each sum of length-\(m\) walk weights is log-convex by Hölder. Divide its logarithm by \(m\) and take the limit, which exists by comparison with a positive Perron vector. This allows a short return and a long return through the same root to have different costs.

## 7. Incoming walk coefficients at an even stopping length

### Theorem 7. A finite hierarchy and exact periodic closure

Suppose every vertex has a predecessor. Write \(b_j=(A^\top)^j\mathbf1\), \(s_j=\mathbf1^\top b_j\). Thus \(b_j\) records terminal counts and \(s_j=[z^j]G_D\). For even \(k\ge2\) put
\[
 p^{(k)}=\sum_{j=0}^{k-1}(-1)^{j+1}q^j b_j,\qquad
 B_k=\sum_{j=0}^{k-1}(-1)^{j+1}q^j s_j.
                                                                         \tag{40}
\]
For any nonzero finitely supported family \(\lambda_k\ge0\) a sufficient test for weighted CH is
\[
 \max_i\sum_k\lambda_k(q^k b_k(i)-1)\ \le\ \sum_k\lambda_k B_k .         \tag{41}
\]
The ratio of the two sides bounds \(v_q\). If the test is tight, equality \(v_q=1\) holds precisely when \(M^{-1}\mathbf1\) is a probability vector. If, for one even \(h\),
\[
 A^h\mathbf1=(A^\top)^h\mathbf1=C\mathbf1,\qquad C>0,
 \quad\text{then}\quad
 v_q(D)=\frac{q^h C-1}{B_h},\qquad
 G_D(z)=\frac{\sum_{j=0}^{h-1}s_jz^j}{1-Cz^h}.                       \tag{42}
\]
In particular (41) at \(h\) is necessary and sufficient on this class. This is an exact rational continuation to \(z=-q\) from a finite sequence of moments. No convergence of the walk series there is assumed.

For every \(q\) there is a strong prime, irregular, nonnormal example with \(h\) the least even integer greater than \(q\) on which (41) is strict at \(h\) and **every** nonnegative combination using only shorter even lengths fails.

**Proof.** Each \(b_{j+1}\ge b_j\ge\mathbf1\) by induction, so adjacent pairs in (40) have strictly positive sum. The finite geometric identity gives
\[
 M^\top p^{(k)}=q^k b_k-\mathbf1,\qquad
 (1-Cz^h)(I-zA^\top)^{-1}\mathbf1=\sum_{j=0}^{h-1}b_jz^j
 \quad\text{under (42)}.                                             \tag{43}
\]
Normalize the positive combination of the first vectors by its sum. This proves the bound by (1). If the bound and the game both equal one, every row must bind since the dual is positive. The determinant of \(M\) is \(1\bmod q\), hence \(M\) is invertible. This proves the equality assertion in both directions. Under (42) there are also no sinks. The same construction with \(A\) replacing \(A^\top\) has the same total and gives a matching column law, proving (42). Equivalently, the even and odd incoming series have a common known denominator after one period, and their difference evaluates \(M^{-\top}\mathbf1\).

For the separation set \(L=4h\). Take cyclic layers of sizes \(L,L,1,\ldots,1\) with all forward joins complete except that the first join omits a perfect matching. There are no internal arcs. This is strong by going through a singleton, and girth is \(h\). The constant row counts per join multiply to \(C=L(L-1)\), as do the column counts. The degree imbalance at a vertex of the first layer proves nonnormality, and the outdegrees vary. A module meeting two layers meets them all by taking predecessors. An outsider would then have no incidence to the module, since it misses some met layer in each direction, contrary to strength. A pair within either large layer is distinguished by the omitted matching. Thus the graph is prime.

Uniformly choose a layer and then a vertex in that layer. Each column sees at most \(1/h\) predecessor mass plus its own diagonal contribution with the weights in (1), so its load is at most \((q+1)/h\), strictly less than one on large layers. More explicitly the bound is \(q/h+1/(h|V_i|)\). Since (42) gives a positive maximizing law, averaging the loads against that law gives \(v_q<1\).

For even \(2\le k\le h-2\) take the **same** vertex \(i\) in the singleton immediately after the two large layers. Its \(k\)-step incoming count is \(C\). A word on \(k\) consecutive layers includes both large layers in \(k-1\) positions of its starting index, exactly one in two positions, and neither otherwise. Consequently
\[
 s_{k-1}=(k-1)C+2L+h-k-1,\qquad
 B_k\le q^{k-1}s_{k-1}< q^k C-1.                                    \tag{44}
\]
For the weak inequality, pair all terms preceding the last from the high end, using \(s_{j+1}\ge s_j\) and the negative sign on the higher term of each pair. For the strict one use \(k-1\le q-1\) and \(C>2L+h+1\). Thus the same coordinate defeats all shorter combinations. The hierarchy assertion concerns precisely (40)–(41). \(\square\)

## 8. A stationary transfer for the weighted interval

### Theorem 8. Arbitrary child values and deletion rigidity

Let \(D=I(N,d)[H_i]\), \(N=qd+1\), with child values \(a_i=v_q(H_i)\le1\). Form a stochastic matrix \(P_+\) making jumps \(d,d+1\) from \(i\) with respective probabilities \(1-a_i/q,a_i/q\), and \(P_-\) with the two negative jumps and the same probabilities at \(i\). Write \(t,p\) for their stationary probabilities as columns. Then
\[
 \begin{split}
 t^\top&=\lim_{z\uparrow1}(1-z)e_j^\top(I-zP_+)^{-1}
 \quad\text{for every }j,\qquad
 t_i=\frac{\det((I-P_+)_{-i,-i})}{\sum_j\det((I-P_+)_{-j,-j})},\\
 v_q(D)&=1-\frac1N\sum_i(1-a_i)t_i
       =1-\frac1N\sum_i(1-a_i)p_i .                                  \tag{45}
 \end{split}
\]
The compressed maximizing and minimizing laws are unique. The value is strictly increasing in each child value, and equals one exactly when every child value is one. Arbitrary deletions of cross arcs retain the upper bound. If every child has a strictly positive optimal minimizing law, equality with the original value after deletion holds exactly when each child has an optimal maximizing law whose support avoids all heads of deleted cross arcs.

**Proof.** For any substitution the game on cell masses has matrix \(\operatorname{diag}(a)+qA_{\rm base}\), as also used in [Pillar 15](../astra_datg15_operadic_substitution_and_grand_allq_unification/report.md). Indeed the least score within a cell is at most its mass times \(a_i\) plus its external score, with simultaneous attainment by conditional optimal laws. Zero masses cause no exception. The minimizing argument uses the transposed matrix and column maxima.

The \(d\)-jump is always positive and generates the entire cyclic group. Thus (6) applied to \(P_+\) gives positive \(t\) and both residue formulas, including the cofactor normalization. The same holds for \(P_-\). Consecutive row scores of the compressed game are equal exactly if
\[
 t_{i+d+1}=(a_i/q)t_i+(1-a_{i+1}/q)t_{i+1}.                          \tag{46}
\]
This is stationarity. Subtract adjacent scores in the reverse order for the transpose. The two constants agree by pairing the laws, and averaging over all rows proves (45). Positivity of either optimal law forces the other to equalize, hence uniqueness. If one entry increases, pair the old maximizing law and the new minimizing law. Their positive mass product times the increment is exactly the value increase.

Any maximizing strategy preserving the value after deletion must also maximize before deletion. Its cell masses must therefore be \(t\), and every conditional strategy must attain its child value since all compressed rows bind. With positive child minimizing laws every internal row then binds. Any deleted arc to a positive mass lowers one such row strictly. Conversely supports avoiding all deleted heads lose nothing. This proves the claim. \(\square\)

For singleton children this gives strict slack after deleting even one arc of a tight interval. For arbitrary children without the positivity assumption, the exact replacement condition is that some conditional maximizing laws \(w^i\) satisfy, at each \(x\in H_i\),
\[
 t_i\big((M_{ii}w^i)_x-a_i\big)
 \ \ge\ q\sum_{j}\ t_j\!\!\sum_{y\in H_j:\ x\to y\ \mathrm{deleted}}w^j_y .
                                                                         \tag{47}
\]
This follows by subtracting the loss from each original score. For instance, in a base \(g\)-cycle take each child to be a \(g\)-cycle and an additional vertex sending to the whole internal cycle. Use both laws uniform on the \(g^2\) cycle vertices. Each cycle row and column has load one, and each additional vertex has column load \(q/g\) and row score \(2q/g\). Delete from each additional vertex one arc to the next cycle. Its score becomes \(2q/g-q/g^2>1\), since \(q^2-q-1>0\). Thus loss of a positive-mass head can be paid for by a slack row.

## 9. Simultaneous blindness and an endpoint mark

### Theorem 9. Unbounded separation on prime graphs

For every \(k\ge2\) there are two strong prime \(q\)-free graphs on \((k+1)g\) vertices with identical \(H(y)\), every labeled \(W_{ii}(y)\) and \(F_i(y)\), and identical
\[
 \mathcal H_0(z,x)=\mathbf1^\top W(zx)X\mathbf1,\qquad
 G_D(z)=\mathcal H_0(z,\mathbf1),
 \qquad v_q(D)=1,\quad v_q(D^{\rm op})=1/k .                         \tag{48}
\]
Thus the separation factor is unbounded. Every strong graph with an edge has minimum outdegree at least one, giving \(v_q\ge g/n\) by (1). The smaller value is within a factor \(1+1/k\) of this lower bound. For every \(N=qd+1\) there are even \(2^N\) distinct values with the same indicated labeled data on one vertex set, allowing substitution. The latter graphs need not be prime.

**Proof.** Take centers \(c_i\) modulo \(g\) and leaves \(l_t\) modulo \(gk\). Cell \(i\) contains \(c_i\) and the leaves with \(t\equiv i\bmod g\). Include exactly
\[
 c_i\to c_{i+1},\,l_{i+1}\quad(0\le i<g),\qquad
 l_t\to l_{t+1},\,c_{t\bmod g},\,c_{(t+1)\bmod g}.                   \tag{49}
\]
The last center points to \(l_g\). The two circles are connected in both directions. Each step advances zero or one cell, and the zero steps alone are acyclic. Hence girth is \(g\). The indegree of a center is \(1+2k\), its outdegree two, and leaf outdegree is three. This proves nonnormality and irregularity.

A module meeting two cells must meet every preceding cell, since a predecessor of a member in an absent preceding cell sees no member in any other met cell. When all cells are met, each outsider misses the preceding cell outward and the following cell inward. Homogeneity would disconnect the module. In one cell two leaves are distinguished by their preceding leaves. A center together with a leaf forces all the other leaves in its cell by their internal incidence, and the preceding center distinguishes the resulting full cell. Thus both orientations are prime.

On \(D\) choose both laws uniform on centers. Center rows and columns score one, leaf rows \(2q/g\), leaf columns at most \(q/g\). On the opposite graph use the leaves. Leaf rows and columns score \(g/(gk)\), center rows \(2kq/(gk)\), center columns \(q/(gk)\). This proves the values. Reversal bijects cycle collections with the same support and all walks with the same monomial of **all** visited vertices, including endpoints. Equations (3) give the other equalities. The argument extends the reversal examples of [Pillar 45](../astra_datg45_directed_statistical_mechanics_cluster_leeyang_lll_allq/report.md) to arbitrarily large ratios.

Here is an explicit singularity calculation. Put \(h=2z+z^2\), and let \([a]_b\) denote the least nonnegative residue. For the orientation (49) at unit vertex marks,
\[
 \begin{split}
 H(z)&=(1-h^g)\sum_{a=0}^{k-1}z^{ga},\qquad
 G_D(z)=\frac{g(1+k+kz)}{1-2z-z^2},\\
 W_{c_i c_i}&=\frac{1-zh^{g-1}}{1-h^g},\qquad
 W_{l_t c_s}=\frac{z(h^{[s-t]_g}+h^{[s-t-1]_g})}{1-h^g},\\
 W_{l_t l_t}&=\frac{1+z\sum_{s=0}^{g-1} z^{[t-s-1]_{gk}}W_{l_t c_s}}{1-z^{gk}} .
 \end{split}                                                          \tag{50}
\]
Functions constant on leaves of the same cell, with arbitrary center values, form an invariant subspace. At cell Fourier mode \(\omega^g=1\) the matrix is \(\left(\begin{smallmatrix}\omega&\omega\\1+\omega&\omega\end{smallmatrix}\right)\) with resolvent denominator \(1-\omega h\). On the quotient only the leaf shift modulo cell-periodic functions remains, giving \((1-z^{gk})/(1-z^g)\). The constant mode applied to ones gives the total, and expanding the center column \((1-z\omega,z(1+\omega))^\top/(1-\omega h)\) yields the next two entries. Splitting at the last center before the final leaf gives the last formula, including the walks that never leave the leaf circle. Thus the common positive pole of \(G_D\) is \(\sqrt2-1\) and (14) gives all coefficients. Equality of the rational functions implies equality even of subdominant contributions in every shared specialization.

For the many-value assertion substitute independent copies of (49) or their opposites at the \(N\) sites of a tight interval, using leaf parameters \(k_i\). Each \(l_i\) in (18) is the child's \(\mathcal H_0\) and is unchanged. Hence \(H\) and \(\mathcal H_0\) agree globally. Setting a variable to zero deletes the corresponding vertex in \(H\), so all rooted laws agree too. By (45) each pattern has a rational value function of the \(k_i\) with child values \(1\) or \(1/k_i\). Two patterns differ as functions, since setting all but one differing coordinate to one leaves strict monotonicity at that coordinate. This specialization is only in the rational formula. Clear denominators and multiply all nonzero difference numerators. A nonzero polynomial cannot vanish on the entire integer grid \(k_i\ge2\), by induction on the number of variables and finiteness of univariate roots. All the denominators are nonzero there by (45). One choice therefore separates all patterns. \(\square\)

**Minimality in a specified hierarchy.** Put \(\mathcal H_b=\mathbf1^\top W(zx)(x_j^{1+b})_j\) for integers \(b\ge0\). Already
\[
 [z x_i x_j^2]\mathcal H_1=A_{ij}\quad(i\ne j).                        \tag{51}
\]
One extra occurrence of the endpoint variable is sufficient, and (48) rules out zero extra occurrences. No additional formal variable is needed. Equivalently multiply the original terminal mark by \(s^j\) and read the orientation of \(x_i x_j\) from the exponent. This minimality refers to these marking conventions. No linear count of arbitrary real encodings is intended. The right residue in (10) is directional information of exactly the kind the determinant alone can lose.


## 10. Exact checks and open problems

### What the finite computation establishes

The [standalone verifier](verify_astra_datg51.py) uses the Python standard library. Counts, polynomial coefficients, determinants, resultants, signs and strategy coordinates are integers or exact fractions. No eigenvalue is rounded. The proofs above quantify over every integer \(q\ge2\). The finite checks below test the identities and witnesses on their stated ranges. They cannot establish a convergence rate, an eventual change of zeros, or an assertion at unbounded order.

| Result | Independent finite comparisons for every \(q=2,\ldots,6\) |
|---|---|
| Renewal and the positive boundary | Closed words grouped by vertex multiplicities on a chorded cycle, diagonal minors, the normal and right cofactor ratios at two positive tilts, and balanced coefficient counts for identity and uniform row selectors |
| Intervals | \(d=1,2,3\), advance weights 1 and 2, lengths through \(2N+2\). Direct and taboo walks, binomial counts, Newton traces, deleted determinants, Sylvester resultants, repeated factors and the two coprime deleted cycles when \(d\ge2\) |
| Smooth coefficients | Integer cofactor products for (15), pinned inverse covariance and the quartic correction (15a), the two diagonal counts (15b) for \(a=1,2,3\), and full length and advance polynomials through \(2N+2\) at \(d=2\) |
| Paths, covers and colors | All vertex subsets and all simple path lengths on two-step intervals. Ordered disjoint path covers and partitions by used colors on the \(g\)-cycle, compared with cutting arcs and the two color polynomials |
| Substitution | A cycle child, an arc child and singleton children. Full determinant interpolation in length, two rational evaluations of the entire marked inverse and all first returns, all subsets for both set enumerators, depth-three towers, and expression counts through 14 nodes for each arity |
| Routes | Every bit word for \(m=q+1,q+2\), direct short-walk searches, the dual loads, the matching and circuit transfer, and the Chebyshev identity for (26) |
| Contact | All words for \(m=q+5\), interpolation in both activities, both discriminants, Sturm counts at \(v=1/2,1,17/16,9/8,3\), a nonzero resultant with the derivative at \(3\), the triple-root trace and a strict coefficient valley |
| Weighted certificates | Reachability, short returns, local laws, the two branching models, the cubic pole bracket, closure of pairs under outside distinguishers, both strategies for (42), failure of shorter tests at one coordinate, and both jump directions for \(d=1,2,3\) with unequal child values |
| Rigidity and blindness | One deletion with strict loss, and a positive-mass deletion with equality. For \(k=2,3,5\) the two orientations, all labeled diagonals and endpoint-symmetric totals through \(2n\) at two assignments, (50), the endpoint code, and all \(2^g\) different values for \(d=1,\ k_i=i+2\) |

For clarity, the signed transfer check uses an integer encoding of a polynomial, with an explicit size bound. At fixed mark count the sum of absolute determinant coefficients is at most \(2^m5^m2^{n-m}\) by row choices including the identity, with \(n=m(q+1)\). The matching trace has at most \(2^{3m}\) choices of bits, matching flags and selected endpoints' route terms. The two circuits together have at most \(2^{2m+1}\) choices. Thus every coefficient of the difference has magnitude less than \(2^{n+3m+4}\). Evaluation at this integer detects equality by reducing successively modulo the same integer. Interpolation at \(\lfloor m/2\rfloor+1\) activities separates all mark counts. The contact computation instead uses the full two-dimensional coefficient table. Sturm variations count distinct negative real roots. At \(v=3\) square-freeness and positive coefficients certify that the missing roots are nonreal.

The timed command from the project root was

```bash
/usr/bin/time -v env OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg51_directed_analytic_combinatorics_multivariate_gf_allq/verify_astra_datg51.py
```

The run completed in **2.22 seconds** wall time with **18,332 KiB** maximum resident set size, **exit status 0** and **zero warnings** under warnings-as-errors. The deliverable directory contained no `__pycache__` directories or `.pyc` files.

### Remaining questions

1. **Directional residues.** Can one force \(\min_i b_i(1+q/y_i)\le1\) at every minimal positive point using the absence of the first \(q\) return degrees together with an inequality for open walks? Equation (48) quantifies how much a proof using only reversal-invariant data would lose when trying to infer the exact value.
2. **Choice of the quotient.** Which strong prime graphs admit a partition and local laws for (33)–(34) in which every cell is proper and at least one is nonsingleton? When the support has many overlapping returns, what is the minimum of \(\rho(K)\) over the admissible cycle costs?
3. **Walk lengths.** Can (41) be strengthened by allowing a stopping rule that depends on the terminal vertex, while retaining a provable positive dual and a bound on the required lengths? The common-coordinate obstruction in (44) rules out a fixed short list within the stated hierarchy.
4. **Degenerate directions.** For a prescribed zero pattern in the limiting flow of (7), determine the uniform transition between the Gaussian expansion and the expansion on the smaller support. A cubic eigenvalue collision such as (32) alone gives no Airy law for walk coefficients.

The results cover particular structural classes and give exact analytic criteria on a general input. **Unrestricted weighted CH and the unrestricted all-\(q\) Caccetta–Häggkvist conjecture remain open.**
