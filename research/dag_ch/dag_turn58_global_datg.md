# Turn 58 · Phase inequalities, reverse flow and the Fredholm coefficients

**PROVED.** Every finite zero-diagonal soft tournament satisfies the Fredholm inequality at every cutoff, with arbitrary masses, reciprocal rates and unequal scores. For arbitrary kernels the same conclusion holds at every \(q\ge4\) if \(a\ge2/5\). A new entrywise phase inequality excludes the abstract spectrum in [Turn 57 §4.1](dag_turn57_global_datg.md), even with unequal indegrees.

**OPEN.** The sharp cubic and the full Fredholm assertion on unrestricted kernels remain open here, as do unrestricted CH(3) and all-cutoff CH. The new spectral exclusion has a precise limitation in §3. The doubly regular balanced MaxCut question is reduced on four-cycle substitutions in §8, with no general verdict.

**PROVED · Conventions.** Each status label covers its argument up to the next label. The [standalone lab](dag_turn58_global_datg_lab.py) uses exact arithmetic for the finite and polynomial certificates. No sampling or numerical optimizer enters a proof.

## 1. PROVED · Normalizations and the two-trace test

Let \(x_i>0,\ \sum x_i=1,\ X=\operatorname{diag}x,\ 0\le C,\ C+C^T\le J\). Write
\[
 a=\min_i(Cx)_i,\quad M=CX,\quad T_j=\operatorname{tr}M^j,
 \quad h=(qa-1)_+,\quad
 q!G_q(h)=\sum_{j=3}^q\binom qj(j-1)!h^{q-j}T_j-h^{q-1}.
\]
We take \(0^0=1\). Only \(qa>1\) requires proof. Set \(B=1/a\ge2,\ S_j=T_j/a^j\). For \(q\ge4\), dropping the nonnegative terms starting at five and dividing by \(2\binom q3 h^{q-3}a^3\) gives the sufficient condition
\[
 S_3+\lambda_q S_4\ge r_q,\qquad
 \lambda_q=\frac{3(q-3)}{4(q-B)},\qquad
 r_q=\frac{3B(q-B)^2}{q(q-1)(q-2)}.                         \tag{1}
\]
For \(q\ge7\), maximizing in \(B\) gives \(r_q\le4q^2/[9(q-1)(q-2)]\le98/135\). For \(q=4,5,6\) the right side of (1) decreases in \(B\ge2\) up to \(q\). For fixed \(B<3\) the coefficient \(\lambda_q\) increases in \(q\).

In the spectral arguments after row equalization use the Hilbert space of functions with measure \(x\). Write \(P\) for orthogonal projection off constants. Kernels act with measure \(x\), so the matrix of the arc operator in Euclidean coordinates is \(X^{1/2}CX^{1/2}\). Put
\[
 G=J-C-C^T,\quad K=(C-C^T)/2,\quad g=1-2a,\quad
 \sigma^2=\int (G\mathbf1-g)^2,\quad Z=\operatorname{tr}G^3,\quad
 L=\operatorname{tr}(GK^*K).
\]
Traces and products of kernels in this notation include the measures. We use \(D_3=2T_3-(3a-1)^2\) when \(a\ge1/3\). [Turn 53 §1](dag_turn53_global_datg.md) gives
\[
 4D_3=12L-Z+3g(1-2g).                                       \tag{2}
\]
Reducing rows to score \(a\) preserves the required floor and can only decrease the traces. We explicitly leave the rows unchanged in the tournament argument of §5.

## 2. PROVED · An entrywise restriction on the complex plane

### 2.1. KILLED · The converse in the proposed dichotomy

A positive real part in the compression of a row-equalized kernel implies a negative direction of \(PGP\). The converse fails. With uniform masses on three sites take \(e=(1,-1,0)^T,\ f=(1,1,-2)^T\) and
\[
 C=\tfrac25J+\tfrac1{100}(3ee^T-ff^T+2ef^T-2fe^T).
\]
This is feasible and doubly regular. One has \(e^TGe<0\), while the characteristic polynomial of \(C/3\) is \((t-2/5)(t^2+1/7500)\). Constant row sums give a block triangular matrix. No invariance of the perpendicular subspace under the original operator is being assumed.

### 2.2. PROVED · A phase inequality with a sharp family of supporting lines

For \(m\ge2\) integral put
\[
 p=\tan(\pi/(2m)),\qquad \alpha=\pi-\pi/m,\qquad
 A_p=1/\pi-p\alpha/(2\pi).
\]
Take any unit complex function \(z\) of mean zero, write \(z_i=r_i e^{\mathrm i\theta_i}\), and put \(b=\int r\). If \(\langle z,Cz\rangle=c+\mathrm i y\), then
\[
 \boxed{\quad |y|+pc\ \le\ p\langle r,Cr\rangle+A_p b^2.\quad} \tag{3}
\]
This works before any assumption on degrees. It uses both entrywise nonnegativity and the shared pair capacity.

Conjugate if needed to have \(y\ge0\). After subtracting \(p\langle r,Cr\rangle\), the two directional payoffs on a pair, divided by \(r_i r_j\), are \(\pm\sin t+p\cos t-p\) for the phase difference \(t\). Their feasible weighted sum is at most
\[
 F(t)=(|\sin t|+p\cos t-p)_+.
\]
Thus the remainder is at most \(\frac12\iint r_i r_j F(\theta_j-\theta_i)\). On \([0,\pi]\) the positive part ends at \(\alpha\). Write \(f_k=\pi^{-1}\int_0^\pi F(t)\cos(kt)\,dt\). Integration gives \(f_0/2=A_p\). Two integrations by parts, using the one-sided slopes \(1,-1\) at \(0,\alpha\), give for \(k\ge2\)
\[
 \pi(1-k^2)f_k=1+\cos(k\alpha)-(p/k)\sin(k\alpha)\ge0.
\]
Indeed only positive sine needs checking. The residue \(t\) of \(k\alpha\) then lies in \((0,\pi-\pi/m]\), so \((1+\cos t)/\sin t\ge p\). The Fourier series is absolutely convergent. Its first harmonic drops out by \(\int z=0\), and all higher contributions are nonpositive multiples of \(|\int r e^{\mathrm i k\theta}|^2\). This proves (3). It also describes the slack, including the unused pairwise payoff.

For the circular successor kernel of width \(a=\alpha/(2\pi)\), take \(z(s)=e^{2\pi\mathrm i s}\). The pairwise maximization is exact and all the nonconstant Fourier integrals vanish. Thus (3) is sharp for every displayed slope. The case \(m=3\) touches the cubic boundary.

### 2.3. PROVED · Eliminating amplitudes even with column imbalance

Now equalize rows. The diagonal entries in a unitary Schur form of \(PCP\) on the complement are the nonprincipal eigenvalues \(c_i+\mathrm i y_i\), in the original units. Each has a centered Schur vector to which (3) applies. Define
\[
 U=\tfrac12\sqrt{g-g^2},\qquad
 V=\tfrac12\left(g-g^2-4\sum_i c_i^2\right).
\]
The constant/complement blocks of \(G\) give
\[
 g^2+2\sigma^2+\|PGP\|_F^2=\|G\|_F^2\le g,\qquad
 4\sum_i c_i^2\le\|PGP\|_F^2.                               \tag{4}
\]
The second inequality uses the diagonal of the Hermitian part in Schur coordinates. Hence \(\sigma^2\le V\). Writing \(r=b\mathbf1+w\) gives
\[
 \langle r,Cr\rangle
 \le a b^2+\sigma b\sqrt{1-b^2}+U(1-b^2).
\]
The only mixed term is from the column deviation, since rows are constant. Consequently
\[
 \boxed{\quad |y_i|+pc_i\le\lambda_{\max}
 \begin{pmatrix} A_p+pa & p\sqrt V/2\\p\sqrt V/2 & pU\end{pmatrix}.\quad}       \tag{5}
\]
For doubly regular kernels one can use the simpler bound \(A_p+pa\), since both marginals give \(\langle r,Cr\rangle\le a\) by \(2r_i r_j\le r_i^2+r_j^2\).

**PROVED · A cubic floor.** Let \(Y(c)\) be the infimum of the right sides of (5) minus \(pc\) over these slopes, also capped by \(\sqrt{a^2-c^2}\). Then
\[
 T_3\ge a^3+\sum c_i^3-3\sum_{c_i>0} c_iY(c_i)^2.               \tag{6}
\]
This follows by expanding each cube and dropping favorable terms. Any lower bound \(F\) on \(T_3\) yields \(q!G_q(h)\ge 2\binom q3 h^{q-3} F-h^{q-1}\) and, at three, \(12L\ge8F-4h^2+Z-3g(1-2g)\). Formula (6) is a necessary spectral bound. Its sharpness as a cubic floor is open.

### 2.4. PROVED · Rigidity and stability of the supporting lines

Fix any displayed slope. Suppose a sequence of doubly regular kernels, with possibly varying scores \(a_n\), has centered unit vectors for which
\[
           A_p+p a_n-(|y_n|+p c_n)\longrightarrow0 .
\]
Then \(a_n\to\alpha/(2\pi)\). After conjugating the vectors if necessary, splitting atoms and arranging sites by phase, the kernels converge in \(L^1\) on the unit square to the circular successor interval of width \(\alpha/(2\pi)\). In particular **no doubly regular sequence approaching a strictly negative Fredholm infimum at any fixed cutoff can saturate one of these lines**. The same conclusion holds if the column deviations tend to zero in \(L^2\) and rows remain equalized.

First consider the doubly regular claim. Conjugate as needed to make \(y_n\ge0\). By (3) the deficit is the sum of three nonnegative terms, namely \(A_p(1-b_n^2)\), \(p(a_n-\langle r_n,C_n r_n\rangle)\), and the slack in (3). Since \(A_p>0\), \(r_n\to1\) in \(L^2\). The remaining argument only needs equal rows, this amplitude convergence and vanishing slack in (3).

Pass to a subsequence along which the scores converge and the phase laws converge weakly to a probability \(\nu\) on the circle. Weighting the laws by \(r_n\) gives the same limit. Centering kills frequency one. The Fourier proof of (3) kills every frequency \(k\ge2\) except possibly \(k\alpha=\pi\bmod 2\pi\), since the coefficient is strictly negative elsewhere. Consequently
\[
              \nu+(\theta\mapsto\theta+\alpha)_*\nu=2\ell ,
\]
where \(\ell\) is uniform probability. This follows by testing all Fourier modes, hence all continuous functions by trigonometric approximation. In particular \(\nu\) has density \(\rho\le2\). For odd \(m\) there are no exceptional frequencies. The following argument also handles even \(m\).

Write \(B_n(i,j)=1_{\{0<(\theta_j-\theta_i)\bmod 2\pi<\alpha\}}\). Outside any fixed small neighborhoods of \(0,\alpha,-\alpha\), the maximizing choice of the two directions and the gap in the pairwise proof is unique. Its advantage over each other pure choice has a uniform positive minimum by compactness. Thus the vanishing pairwise slack forces \(\|C_n-B_n\|_1\to0\). In detail, the weight \(r_i r_j\) can be removed at an \(o(1)\) cost by \(L^2\) convergence. The mass of pairs near the three boundaries tends to zero as the neighborhoods shrink, by weak convergence of product laws and the bounded density of the limit.

Test the row equation against continuous functions of the phase and take limits. Then \(d(\theta)=\nu((\theta,\theta+\alpha))\) equals the limiting score for \(\nu\)-almost every \(\theta\). The absolutely continuous function \(d\) has derivative zero almost everywhere on that level set, by differentiability at its density points. Hence \(\rho(\theta+\alpha)=\rho(\theta)\) almost everywhere where \(\rho(\theta)>0\). The shift identity gives \(\rho(\theta+\alpha)+\rho(\theta)=2\) almost everywhere. Thus \(\rho=1\) wherever positive up to null sets, and total mass forces \(\rho=1\) almost everywhere. This proves the score claim.

The sorted phase quantiles therefore converge almost everywhere to \(2\pi s\) on \(0<s<1\), using any fixed origin. The interval indicators converge in \(L^1\) by dominated convergence. Every subsequential limit is the same. A telescoping of cycle products gives trace convergence at each fixed length \(j\ge3\), with error at most \(j\) times the \(L^1\) distance. The sign in the limit follows from the all-winding formula of Turn 57 §2.

For the column extension fix \(\epsilon>0\) and delete from the quadratic form the columns with score above \(a_n+\epsilon\). Their mass tends to zero. Their contribution is at most the square root of their mass by \(C_n\le1\) and Cauchy. On the remaining columns \(2r_i r_j\le r_i^2+r_j^2\) bounds the form by \(a_n+\epsilon/2\). Thus \(\limsup(\langle r_n,C_n r_n\rangle-a_n)\le0\), enough for the first step of the proof.

## 3. KILLED · The old abstract spectrum, and a surviving relaxation

Use the normalized list
\[
 1,\quad c\pm\mathrm i y,\quad -\beta\ (N\text{ times}),\qquad
 \beta=(1+2c)/N,\quad y^2=c^2+(1+N\beta^2)/2,
\]
where \(1-4c^3-3c(1+N\beta^2)-N\beta^3=0\). The defining polynomial decreases strictly on the positive axis. For Turn 57 take \(N=32,\ a=5/14\), so \(.281<c<.282\). Apply (5) with \(m=4,\ p=\sqrt2-1\), remembering to multiply the list by \(a\). Direct rational bounds give
\[
 a(y+pc)>.321,\quad A_p+pa<.311,\quad pU<.094,\quad V<.043.
\]
But \((.321-.311)(.321-.094)>p^2(.043)/4\). The matrix in (5) has largest eigenvalue strictly below \(.321\). Thus **no row-equalized kernel realizes this list**, with or without extra zero eigenvalues. The lab encloses \(\pi\) by alternating arctangent sums and checks the inequalities before rounding.

**BARRIER · The new scalar tests alone still do not imply the cubic.** Take \(N=64,\ a=100/299\). Now \(.2894<c<.2895,\ y<.777\). The first three power sums vanish. All later ones are positive by \(2(c^2+y^2)^2+64\beta^4<1\) and the moduli bound. The squared-modulus budget, (4) with zero imbalance, and \(2c\le B-2\) hold. Even the doubly regular scalar version of (5) passes for every displayed slope. Indeed a lower bound for its margin on the offending pair is
\[
 F(p)=\frac{1+p\arctan p}{\pi}+p(.71a-1/2)-.777a.
\]
Here \(\alpha=\pi-2\arctan p\). This function is convex since \(F''=2/[\pi(1+p^2)^2]\). The tangent at \(47/100\) is positive at both 0 and 1. The lab checks both endpoint inequalities using a lower alternating sum for the arctangent. The real negative entries pass immediately. This is only a list. In particular (3) contains information about the *same* eigenvectors and their harmonics which the scalar tests have discarded.

## 4. PROVED · An all-cutoff density theorem from the negative spectral part

**Theorem.** For every feasible kernel with \(a\ge2/5\), (1) holds at all \(q\ge4\). Together with [Turn 53 §2](dag_turn53_global_datg.md) this gives every \(q\ge3\) for \(a\ge(9-\sqrt{33})/8\), and for doubly regular kernels at \(a\ge2/5\).

Equalize the rows and use eigenvalues of \(M/a\) from now through this section. Let \(c\) be the largest positive real part among **nonreal** pairs, or zero if none. Let \(R=(B-2)/2\). Equation (4) bounds the sum of squared nonprincipal real parts by \(R\). Entrywise nonnegativity of the gap gives the additional estimate
\[
                         c^2\le u= B(B-2)/12.                   \tag{7}
\]
Indeed the two Schur vectors for a conjugate pair each have gap Rayleigh quotient \(-2ac\). Their two diagonal entries on the negative part \(G_-\) are at least \(2ac\). Thus \(\|G_-\|_F^2\ge8a^2c^2\). The top positive eigenvalue of \(G\) is at least \(2ac\), by taking absolute values in a Rayleigh quotient. Consequently \(12a^2c^2\le\|G\|_F^2\le g\). More generally \(4a^2\sum_{\Re\lambda>0}(\Re\lambda)^2\le\|G_-\|_F^2\) for the normalized nonprincipal eigenvalues.

There is a useful strengthening. Since \(Z\ge0\), the sum of positive gap cubes dominates the sum of absolute negative cubes. The latter is at least \(2(2ac)^3\), by convexity applied on the same two Schur vectors to \(G_-\). The squared norm of \(G_+\) is therefore at least \(2^{2/3}(2ac)^2\). Hence
\[
 (8+4\cdot2^{2/3})c^2\le B(B-2),\qquad c^2<1/10
 \quad(2\le B\le5/2).                                        \tag{8}
\]

### 4.1. PROVED · A variance form of reciprocal charging

For \(g\le1/5\) we have
\[
 2D_3\ge-3\sigma^2/8,\qquad
 S_3\ge B(3-B)^2/2-\min\{3\sigma^2/(32a^3),\,3B(B-2)^2/64\}.  \tag{9}
\]
Here are the details of the charge. In this paragraph use \(d_i=(G\mathbf1)_i\), \(t_{ij}=\int G_{ik}G_{jk}\), \(b_i=(d_i-g)^2/d_i\) on positive degrees, zero otherwise. Write \(Y_{ij},U_{ij}\) for common outgoing and incoming mass, \(N=Y+U\), and \(d\Delta=G_{ij}G_{jk}G_{ki}\,dx_i dx_j dx_k\), with \(dx_i\) denoting the probability law. From [Turn 53 (2)](dag_turn53_global_datg.md), or expansion of the three products,
\[
 D_3=3\int GY-Z,\qquad \int G(Y-U)=\sigma^2.
\]
For example, if \(p_0=\operatorname{tr}(C^2 C^*)\), the two pair integrals are \(a^2+\sigma^2-2p_0\) and \(a^2-2p_0\), respectively. Set \(N'_{ij}=N_{ij}+(b_i+b_j)/2\). Integrating each pair against its third index cancels its denominator. Thus
\[
 2D_3\ge\int\left(\sum_{\rm pairs} N'_{ij}/t_{ij}-2\right)d\Delta,
\]
since \(\int d_i b_i\le\sigma^2\). All denominators on positive triples are positive.

Order the three common gap masses as \(P=t_{ij}\ge Q\ge R_0\). Three independent votes toward a fourth site, with probabilities given by the two arc rates and the gap rate, give \(\sum N\ge 1-\sum d+P+Q\). Indeed when all three votes are nongaps two coincide, and the common triple gap term is at most \(R_0\). Set \(E=(b_i+b_j)/2+b_k\). Using the cheaper denominators for the two remaining pairs gives
\[
 P\left(\sum N'/t-2\right)\ge
 1-\sum(d-b)-[P-Q-E(P/Q-1)].
\]
The bracket is at most \((\sqrt P-\sqrt E)_+^2\), by completing a square when \(E<P\). For \(m_0=\min(d_i,d_j)\) this is at most \(g^2/m_0\). If \(m_0\ge g\) use \(E\ge(m_0-g)^2/m_0\) and otherwise use \(P\le m_0\). The right side is consequently at least
\[
 1-6g+g^2/d_k+g^2/\max(d_i,d_j).
\]
The new step is to retain the variance instead of bounding both denominators by a worst degree. For every \(d>0\)
\[
 8d\left((1-6g)/2+g^2/d+\frac{(d-g)^2}{8d}\right)
       =(d-3g)^2+4(1-5g)d\ge0 .
\]
We may therefore charge at most \((b_i+b_j+b_k)/(8P)\) on this triple. For each of the three summands replace \(P\) by the common gap mass on an incident pair and integrate to get at most \(\int d_i b_i\). This proves the first bound in (9). Finally \(Z\le\int d_i^2=g^2+\sigma^2\) and \(\int GY\ge\sigma^2\), so a negative \(D_3\) requires \(\sigma^2<g^2/2\). Use \(S_3=(D_3+h^2)/(2a^3)\) with the cubic threshold \(h=3a-1\) to obtain the second bound, also immediate if \(D_3\ge0\).

### 4.2. PROVED · Paying the remaining deficit with the fourth trace

For a nonreal normalized eigenvalue \(z=t+\mathrm i y\) the exact square
\[
 \Re z^4=(y^2-3t^2)^2-8t^4                                    \tag{10}
\]
bounds its loss. For one member of each conjugate pair put \(v_j=t_j^2\). Retaining the column variance in (4) gives
\[
 \sum v_j\le R/2-\sigma^2/(4a^2)\le 1/8 .
\]
Suppose first that every \(v_j\le1/10\). Then \(S_4\ge1-16\sum v_j^2\). If \(\sigma^2\le a^2/10\), convexity gives \(\sum v_j^2\le(1/10)^2+(1/40)^2\), by filling the largest coordinate first. If \(\sigma^2\ge a^2/10\), the total is at most \(1/10\), so \(\sum v_j^2\le1/100\). Thus (9) and (10) give the following simultaneous bounds.

| Range | Loss \(e\) in \(S_3\ge B(3-B)^2/2-e\) | Floor \(v\) in \(S_4\ge v\) |
|---|---:|---:|
| \(\sigma^2\le a^2/10\) | \(3B/320\) | \(83/100\) |
| \(\sigma^2\ge a^2/10\) | \(3B(B-2)^2/64\) | \(21/25\) |

For \(q=4,5,6\), put \(B=2+x/2\). In either row the polynomial
\[
 (q-B)\left[ B(3-B)^2/2-e+v\lambda_q-r_q\right]
\]
has degree four. In the basis \(\binom4i x^i(1-x)^{4-i}\) its smallest coefficients, in cutoff order, are \((9,93,1277)/6400\) for the first row and \((3,381,5159)/25600\) for the second. They follow by replacing \(x^j\) with coefficients \(\binom ij/\binom4j\) for \(i\ge j\), zero otherwise. Thus (1) holds. For larger cutoffs use \(\lambda_q\ge\lambda_6\) and \(r_q\le98/135<r_6(5/2)\).

It remains to handle a pair with \(v_j>1/10\). By (8) its real part is **negative**, say \(-s\). Necessarily \(B>12/5\), and all remaining nonprincipal real squares sum to less than \(1/20\). Thus every positive real part on another nonreal pair is at most \(1/\sqrt{40}\). The total imaginary squares are at most \(1+R\le5/4\) by \(S_2\ge0\). For \(q=4,5,6\), \(\lambda=\lambda_q\le9/14\). In the exceptional pair the combined coefficient \(3s-6\lambda s^2\) is nonnegative, so we can discard its imaginary terms together. All negative real cubes cost at most \(R^{3/2}/\sqrt2\) **on pairs**. To include real singletons as well, the exceptional pair costs \(2s^3\) and the remaining cubes cost at most \((R-2s^2)^{3/2}\). Their sum is at most \(1/(8\sqrt2)\), since \(2s^3+(1/4-2s^2)^{3/2}\) is increasing for \(1/10\le s^2\le1/8\). By (10) the other fourth-power losses are at most \(4(1/20)^2\). We obtain
\[
 S_3+\lambda S_4\ge 1-\frac{15}{4\sqrt{40}}-\frac1{8\sqrt2}
                                      +\frac{99}{100}\lambda .
\]
At four use \(\lambda\ge15/32\), at five and six use \(\lambda\ge15/26\). These exceed the requirements at \(B=12/5\) after substitution. Again six covers all larger cutoffs. This proves the theorem.

## 5. PROVED · All zero-diagonal soft tournaments

**Theorem.** Suppose \(C_{ii}=0\) and \(C_{ij}+C_{ji}=1\) for \(i\ne j\). For arbitrary positive masses, arbitrary reciprocal rates and arbitrary row imbalance, \(G_q(h)\ge0\) for all \(q\ge3\).

For three, [Turn 53 §3.1](dag_turn53_global_datg.md) applies directly. For clarity, writing \(m=1/2-a,\ s_k=\sum x_i^k\), its bound is
\[
 D_3/3\ge m(1/2-3m)+(5m-1/2)s_2/12.
\]
This is nonnegative for \(0\le m\le1/6\), using \(s_2\le2m\) when the coefficient is negative. For higher cutoffs §4 covers \(B\le5/2\). We use two arguments for the remaining range. Neither trims the tournament.

### 5.1. PROVED · The middle range by a rank-one Hermitian part

Let \(5/2\le B\le11/4\). After conjugation by \(X^{1/2}\), the Hermitian part of \(M/a\) is \((vv^T-X)/(2a)\) with \(v=\sqrt x\). In any Schur basis its positive diagonal entries sum to at most \(B/2\), by domination by the rank-one term. The sum of squares of negative entries is at most \(\sum x_i^2/(4a^2)\le B(B-2)/4\le33/64\), by domination by the diagonal term and the average score. The Perron root is at least one, so the other positive real parts sum to at most \(3/8\).

At coefficient \(1/2\), the contribution of \(-s+\mathrm i y\) is at least \(-s^3+s^4/2\), since \(s\le\sqrt{33}/8<23/32\). For \(c+\mathrm i y\) with \(c>0\) it is at least \(-9c^2(1+c)^2/2\), by completing the square in \(y^2\). The positive nonreal parts occur in pairs, so their squared sum is at most \(2(3/16)^2\). Real positive terms cost nothing. Consequently
\[
 S_3+S_4/2\ge \tfrac32-\tfrac{33}{64}\left(\tfrac{23}{32}
   -\tfrac12(\tfrac{23}{32})^2\right)-9(3/16)^2(1+3/16)^2>4/5.
\]
Here \(\lambda_q\ge1/2\) and \(r_q<4/5\) by §1.

### 5.2. PROVED · A reverse flow for arbitrary kernels

Use masses \(m_i=x_i/a\) of total \(B\) and the ordinary matrix \(P_{ij}=C_{ij}m_j\) in this section. Write \(d_i=\sum_jP_{ij}\ge1\). This \(P\) is unrelated to the earlier orthogonal projection.

For any \(0<\theta<1\) there exist weights
\[
 0\le w_i\le m_i,\quad \sum w_i=W=1+\sqrt{1-\theta^2},\qquad
 u_j=\sum_i w_i P_{ij}\ge\theta w_j d_j.                         \tag{11}
\]
To prove this, iterate \(w_j\mapsto\min(m_j,u_j/(\theta d_j))\) simultaneously from \(m\). The monotone decreasing sequence has a nonzero limit. Indeed a stationary probability \(\pi\) for the row-stochastic matrix \(P_{ij}/d_i\) gives a nonzero lower solution \(\epsilon\pi_i/d_i\) for sufficiently small \(\epsilon>0\). Such a probability follows, for example, from a subsequential limit of Cesàro averages.

At the fixed point let \(W_0=\sum w_i\), let \(S\) be the saturated set \(w_i=m_i\) of mass \(s\), and put \(D=\sum w_i d_i\), \(D_S=\sum_S w_i d_i\). The total inflow into \(S\) is \((1-\theta)D+\theta D_S\), by equality outside. Internal pair capacity and the trivial upper bound from outside give
\[
 (1-\theta)W_0+\theta s\le sW_0-s^2/2.
\]
In particular \(s>0\) and \(W_0>\theta\). Completing the square gives
\((W_0-1)^2\ge1-\theta^2+(s-W_0+\theta)^2\).
The lower branch is excluded by \(W_0>\theta\), so rescale down to \(W\). This proves (11).

### 5.3. PROVED · A rooted identity and a quartic payment for reciprocal pairs

With zero diagonal, write \(b_i=(P^2)_{ii},\ Q_i=\sum_j P_{ij}^2\). For general missing pairs use the entry matrix \(G=J-C-C^T\). Directly expanding the last edge of a triangle gives
\[
 \frac{(P^3)_{ii}}{m_i}
  =(Pd)_i-\tfrac12 d_i^2+\tfrac12 P_{i\bullet}G P_{i\bullet}^T
      -\sum_j(P^2)_{ij}G_{ji}.                                  \tag{12}
\]
Indeed the subtracted arc term on two independent exits is \(\sum_{jk}P_{ij}P_{ik}C_{jk}\), which symmetrizes. A tournament has \(G=I\), giving exactly \(Q_i/2-b_i\) in the last two terms.

Choose \(\theta=4/5, W=8/5\). Multiply (12) by \(w_i\) and sum. The first two terms give at least \(W/2\), since
\[
 \sum_i w_i\big((Pd)_i-d_i^2/2\big)
 = W/2+\sum_i\big[u_i(d_i-1)-w_i(d_i-1)^2/2\big]\ge W/2.
\]
The weighted left side is at most \(S_3\). Columnwise Cauchy, excluding the zero diagonal, gives
\[
 \sum_i w_i Q_i\ge\sum_j\frac{u_j^2}{W-w_j}
          \ge\theta^2\sum_j\frac{w_j^2}{W-w_j}.
\]
No \(w_j=W\) is possible by (11). Also \(S_4\ge\sum b_i^2\) by nonnegativity of the off-diagonal terms of \(\operatorname{tr}((P^2)^2)\). Complete the squares \(\lambda b_i^2-w_i b_i\). This proves, for every \(\lambda>0\),
\[
 \boxed{\quad S_3+\lambda S_4\ge
 \frac W2-\frac{W^2}{4\lambda}
       \left(1-\theta\sqrt{2\lambda/W}\right)_+^2-\mathcal E,\quad}   \tag{13}
\]
where
\[
 \mathcal E=\sum_i w_i\left[
   \sum_{j\ne i}(P^2)_{ij}G_{ji}
   -\tfrac12\sum_{j\ne k}P_{ij}P_{ik}G_{jk}\right].
\]
For the scalar step maximize \(r/(4\lambda)-\theta^2r/[2(W-r)]\) over \(0\le r<W\) and multiply by \(\sum w_i=W\). This gives (13) by one square, as checked in the lab. The formula displays the exact additional term to control when some off-diagonal pairs are incomplete. The calculation gives no sign for that term.

For tournaments \(\mathcal E=0\). If \(B\ge11/4\), at four we have \(\lambda_q\ge3/5\) and \(r_q<2/3\). At all \(q\ge5\), \(\lambda_q\ge2/3\) and \(r_q<8/11\), by §1 and the endpoints at five and six. At the two indicated coefficients (13) is strictly greater than \(2/3\) and \(8/11\), respectively. The rational lower bounds \(.866,.9128\) for the two square roots suffice. This closes the tournament theorem.

**PROVED · Series consequence.** For either class just proved and the corresponding cutoffs, each supercritical coefficient of
\[
 e^{-R}\left(1+\frac{-\log\det{}_3(I-RM)}{1-aR}\right),
 \qquad R=ze^{aR},
\]
is nonnegative, by [Turn 57 (7)](dag_turn57_global_datg.md). The argument proves signs coefficient by coefficient.

**OPEN.** The two-parameter floor of Turn 57 (9) requires estimates at earlier times as well. Neither (1) nor the series consequence asserts those estimates.

## 6. PROVED · What a negative direction actually forces inside its sides

Let \(f\) be real, centered, of unit norm, with \(\langle f,Gf\rangle=-\mu<0\). Let \(f_\pm\) denote its positive and negative parts, \(m=\int f_+=\int f_-\), \(R=\|f\|_\infty\), and let \(E_\pm=\langle f_\pm,G f_\pm\rangle\). The exact identities are
\[
 E_++E_-=(\langle |f|,G|f|\rangle-\mu)/2,\qquad
 2\langle f_+,G f_-\rangle=E_++E_-+\mu.                       \tag{14}
\]
For each side use measure \(f_\pm dx\), and let \(b_\pm\) be the minimum score of the **completed** tournament \(C+G/2\) on that measure, restricted to its support. Then
\[
 \boxed{\quad R^3T_3\ge
 \sum_{\epsilon=\pm}\big[b_\epsilon^3-3m E_\epsilon/2\big]_+ .\quad} \tag{15}
\]
Indeed the full tournament bound in [Turn 57 §3.2](dag_turn57_global_datg.md) scales to \(b_\epsilon^3\). Telescope the three factors of the triangle product when undoing completion. Each change costs at most \(m E_\epsilon/2\) after integration, since the other two factors are at most one. The two all-internal traces are disjoint and reweight by at most \(R^3\). Keeping the actual completed tournament trace, \(m^3/2-(3/2)\int d_{\rm completed}^2 f_\epsilon\,dx\), gives a stronger version. Formula (15) and the last observation of §2.3 give corresponding bounds on \(G_q\) and \(L\).

**KILLED · A compulsory positive internal triangle payment.** On the continuum circular interval \(1/3<a<1/2\), the first cosine has \(\mu=\sin(2\pi a)/\pi\). Each sign side is an interval of length one half. Its induced orientation is acyclic in linear order. In fact **every** internal return of positive length vanishes. Nevertheless \(D_3=0,\ Z=0,\ L=-g(1-2g)/4\), by the exact winding formula and (2). Even a full tournament conclusion would only give the cube of the *internal minimum score*, which can be zero. The exact universal nonnegative floor for these two internal traces on this family is zero.

**KILLED · A bounded total negative spectral mass at equality.** Take the finite half-diagonal interval of order \(n=5k\) and steps \(1,\dots,2k\), \(k\ge2\). Then \(a=2/5+1/(2n)\) and \(D_3=0\). Indeed the step deficits of a returning triple sum to \(k\), so \(n^2 T_3=\binom{k+2}2+1/8\), including the entirely stationary term. The nonconstant gap eigenvalues are
\[
 -\frac{\sin((4k+1)\pi j/n)}{n\sin(\pi j/n)},\qquad 1\le j<n.
\]
For \(j\equiv1\pmod5,\ j\le n/20\) the numerator sine is at least \(1/4\). The magnitude on this subsequence is at least \(1/(4\pi j)\). Thus \(\operatorname{tr}G_-\) and the sum of positive nonprincipal real parts of \(M\) diverge along exact cubic equality cases. Here the latter sum is half the former by circulant diagonalization. The same subsequence works at exactly fixed density \(2/5\) on the circle by the integral Fourier formula. An unweighted sum cannot itself serve as a dimension-free positive penalty growing without bound.

**PROVED · Exact controls.** For the four-cycle tower the first contrast is \((1,1,-1,-1)\) on the four outer cells. For the alternating example use sizes \((11,9,11,9)\), complete successor joins, internal interval degrees \((5,3,5,3)\), half diagonal, and contrast \((1,0,-1,0)\). The lab multiplies the integer matrices before dividing by their normalizations.

| Kernel | \(a\) | \(\mu\) | \(T_3\) | \(Z\) | \(L\) | \(D_3\) |
|---|---:|---:|---:|---:|---:|---:|
| \(C_4^{\circ3}\), half diagonal | \(43/128\) | \(11/64\) | \(1/32768\) | \(63/1024\) | \(-189/8192\) | 0 |
| Alternating, half diagonal | \(29/80\) | \(11/40\) | \(353/64000\) | \(243/16000\) | \(-1827/64000\) | \(27/8000\) |

**OPEN.** The optimal global trace floor for prescribed \((a,\mu)\), or for a prescribed negative spectral part, is not determined by (14)–(15). The two controls and the circle distinguish the internal and total trace questions.

## 7. PROVED · Directed cuts and two obstructions to symmetric constructions

Use the normalization of [Turn 57 §6](dag_turn57_global_datg.md). Let
\[
 w_j=h^{q-j}/(q-j)!,\quad \mathcal W=\sum_{j=3}^q w_j C^{j-2},
 \quad K_q=\sum_j w_j T_j,\quad H=-qG_q'(h).
\]
Here the derivative holds traces fixed. A cut with exit profile \(r\), entrance profile \(s\), \(r+s\le1\) and \(\int r=a\) has cost \(\langle r,\mathcal W s\rangle\). In a mixture of constant entrance coverage \(a\), its gain over copies is \(K_q\) minus mean cost. At three \(K_3=T_3\).

### 7.1. KILLED · The symmetric two-type insertion, including all internal choices at three

Take any centered \(|f|\le1\), including a rescaled negative gap eigenfunction. With equal probabilities on signs \(u=\pm1\), choose
\[
 r_u=a+ut f,\qquad s_u=a-us f,\qquad 0\le s,t\le a,
\]
assuming pair feasibility. The mean cost is exactly
\[
 a^2\sum_j w_j a^{j-2}-st\langle f,\mathcal W f\rangle.           \tag{16}
\]
For a centered real eigenfunction of the compression with eigenvalue \(\xi\), the quadratic term is \(\|f\|^2\sum_j w_j\xi^{j-2}\) because the compression of every power is the power of the compression. In general a negative gap direction controls only the first power.

Suppose at three that \(T_3<h^2/2\) and \(a>1/3\). Write \(U\) for the mean return with one new site and \(V\) for that with two, and \(T_B\) for the entirely new trace. Let the internal two-type kernel have both row scores at least \(a\). Then
\[
            U,V\ge a^3-a^2g/2\ge h^2/2,
            \qquad T_B\ge a^3-(1/2-a)^3\ge h^2/2.              \tag{17}
\]
For \(U\), use \(\langle f,Cf\rangle=-\langle f,Gf\rangle/2\le g/2\) by entrywise nonnegativity. For \(V,T_B\), first trim internal rows to \(a\), which only reduces those terms. With internal rates \(B_{uv}\) the normalized operator has eigenvalues \(a,\eta\), where
\(\eta=\frac14\sum_{u,v}uvB_{uv}=(B_{++}+B_{--})/2-a\).
Since the trace of the rates on the diagonal is at most one and the two off-diagonal rates sum to at most one, \(|\eta|\le1/2-a\). Now \(V=a^3-st\|f\|^2\eta\), by the inner product of the two old profiles. Also \(T_B=a^3+\eta^3\) for the trimmed block. Subtracting \(h^2/2\) from the two scalar bounds in (17) gives \((2a-1)(2a^2-4a+1)/2\) and \((2a-1)(8a^2-20a+5)/8\), both nonnegative on this interval.

Thus all three differences in the cubic interaction polynomial of Turn 57 §6.3 are strictly positive. In particular no insertion mass can help this construction at a negative input. This conclusion permits unequal indegrees. It does not cover distinct exit and entrance directions or unrestricted menus.

### 7.2. KILLED · Circular predecessor and successor windows in any ordering

Split atoms into intervals if necessary and order them on a circle by any rule, including any phase or eigenvector ranking. Let \(B\) now be the circular interval operator of width \(a\). Use a uniform new point with its circular exits and entrances. The one-new cost is
\[
                U=\operatorname{tr}(CB^2)\ge h^2/2
                       \quad (1/3<a\le1/2).                    \tag{18}
\]
To see this, a forward distance \(d\in(0,1)\) has price
\(k(d)=(d-g)_+\) for \(d\le1-a\) and \(1-d\) for \(d\ge1-a\), by interval convolution. Subtract \(h\) per arc, a common total shift for \(C,B\). On \(d<a\) the forward price is at most \(h\) and at most its reverse price \(d\). On a gap both prices are at least \(h\). Hence the circular choice minimizes the shifted price separately on each pair. Its own cost is \(T_3(B)=h^2/2\). This proves (18). In the interaction test with this same internal circle, a necessary condition for a strict improvement is
\[
 \operatorname{tr}(C^2B)-T_3<
       -2\sqrt{(U-T_3)(h^2/2-T_3)/3}.
\]
This is the discriminant condition for the odds polynomial. The first-order obstruction leaves this directed mixed term available.

### 7.3. PROVED · Negative modes with independently optimized entrances

Consider ordinary cyclic kernels on \(\mathbb Z/n\) with step sets
\[
 \begin{array}{c|l}
 17&1,2,3,4,8,10\\
 19&1,2,5,6,7,9,15\\
 22&1,3,4,7,8,9,16,17 .
 \end{array}
\]
At frequency \(k\), take \(R=\{i:ki\bmod n<d\}\), where \(d\) is the number of steps. This is a top level set of the cosine centered at phase \((d-1)/2\) in residue units. The gap eigenvalue is \(-2\sum_{s\in S}\cos(2\pi ks/n)/n\). Put \(p_j=\#\{i\in R:j-i\in S\}\) for \(j\notin R\), \(u=3d-n\), \(t=\#\{(i,j)\in S^2:-i-j\in S\}\). In \(n^{-2}\) units the balanced gain is \(t\) minus the sum of the \(d\) smallest prices. The free gain is \(t-du+\sum_j(u-p_j)_+\). Average all translates to obtain a mixture of uniform coverage, so the gain is independent of the old dual prices.

| \(n,k\) | \(u,t\) | Smallest \(d\) prices | Balanced gain | Free gain |
|---|---|---|---:|---:|
| 17, 2 | 1, 9 | 0 0 1 1 1 2 | 4 | 5 |
| 19, 4 | 2, 15 | 0 1 1 1 2 2 2 | 6 | 6 |
| 22, 5 | 2, 15 | 1 1 1 1 1 2 2 3 | 3 | 4 |
| 22, 1 | 2, 15 | 2 2 2 2 2 2 2 3 | −2 | −1 |

The lab certifies all four signs and the extremal frequencies in the first three rows by rational Taylor enclosures. In the last row the mode is still negative for the gap. Even the best entrance set loses for this exit set at uniform price. All four old cubic defects are positive. Thus these are actual noncopied wins and a failure of an arbitrary-mode rule, with no implication that the leading rule wins on hypothetical negative inputs.

## 8. PROVED · Doubly regular balanced MaxCut under four-cycle substitution

Use half diagonals and let \(\phi\) be the ordered monochromatic gap cost in a link, minimized with equal masses of each color, as in [Turn 57 §7](dag_turn57_global_datg.md). The root is included. Put \(\mathcal B=3\int\phi-2Z\) in the regular case. For a finite ordinary orientation with a half diagonal the root has no gap to anyone in the link. The corresponding integer statistic in Turn 57 uses unordered edges and excludes the root.

**Theorem.** Take four equal cells with complete successor joins. Inside them put arbitrary doubly regular probability kernels with common gap degree \(f\le1/3\). Then
\[
                    \mathcal B_{\rm outer}
                  =4^{-3}\sum_{i=0}^3\mathcal B_i .             \tag{19}
\]
In particular the balanced test passes throughout iterated four-cycle substitutions whose terminal links pass. The local optimum can always be taken with the two adjacent cells monochrome and opposite, and the root cell internally balanced.

Work in units of one cell. The root's link consists of its internal link and the two full adjacent cells. The internal link has no gap to either adjacent cell. All pairs between the latter two are gaps. Start with any feasible coloring. Relative to the better of the two opposite monochromatic choices let the two misplaced masses be \(u\ge w\), \(u+w\le1\), interchanging cells and colors if needed. The unordered cross cost removed by restoring the two whole colors is \(u+w-2uw\). Internal costs in those cells can rise by at most \(f(u+w)\), since every changed unit has that gap degree. Rebalancing the root link requires a transfer of \(u-w\), costing at most \(f(u-w)\). These estimates hold also for fractional colors by coupling old and new assignments. The total increase is at most \(2fu\). For \(u\le1/2\) the saved cost is at least \(u\). Otherwise its minimum is at \(w=1-u\), where subtracting \(2u/3\) leaves \(2(u-2/3)^2+1/9\). This proves the asserted optimizer.

In ordered units the local cost in cell \(i\) is now \(\phi_i+2f\). In the gap triangle trace, a mixed triple must have two sites in one cell and the third opposite it. Its contribution before scaling is \(3f\) per repeated cell. The terms \(3(2f)-2(3f)\) cancel, giving (19). The argument also applies to equal finite cells with integral balanced colorings when the internal links have even size after the root is removed. In that convention the root is removed throughout and the same repair moves whole vertices.

**OPEN.** This rules out creating a regular failure by this substitution from passing interiors. It does not settle independent balanced MaxCuts on arbitrary doubly regular supports. The negative example in Turn 57 has unequal indegrees.

## 9. PROVED · Exact reproduction

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn58_global_datg_lab.py
~~~

The lab checks the two different spectral lists, the polynomial and square identities, the reciprocal and missing-pair rooted formula, the nonconverse, the two structured trace calculations, the directed cuts and the balance repair. Its finite certificates complement the parameter proofs.

**OPEN · Remaining obstruction.** The unweighted spectral mass and the symmetric sign construction both lose information about directed ordering. The phase calculation retains that information before its harmonic terms are discarded. The reverse flow retains it in the difference \(\mathcal E\) in (13). No universal bound paying that difference, or contradiction from the general interacting game, has been established here.
