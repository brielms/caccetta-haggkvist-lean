# Pure DATG 113 · Direct all-\(q\) CH closure strike 25

## Coupled Schur traces, one exceptional row and growth of successive subsets

### Results and scope

Write \(QFree(K)\) for absence of positive closed walks of length at most \(K\). All vertex sets here are finite and nonempty. Graphs have neither loops nor parallel arcs. A row is a tail. We use \(A\) for adjacency, \(O,I\) for successor and predecessor sets and \(H_j\) for the Boolean relation of reach in **one through \(j\)** steps. Its row at \(v\) is \(X_j(v)\), with \(X_0=\varnothing\). Write \(J=\mathbf1\mathbf1^\top\).

| Predicate | Unconditional result here | Remaining scope |
|---|---|---|
| Gate 7, FredholmBinomialHolds | All scalar soft kernels at \(a\ge49/125=0.392\) for every \(q\ge3\), and at \(a\ge7/20=0.35\) for every \(q\ge4\). Two sparse graph theorems in §4. | Active densities below these bounds outside the proved classes |
| L09 | At \(a\ge49/125\) in its score window, a finite lower certificate on the entire closed interval \([0,1/a]\) | The resolvent itself is asserted only on its positive convergence interval. No optimality claim for the cutoff |
| Gate 5, \(\overline G_q\) | A determinant-free equivalence using any nonzero nonnegative score vector. Canonical one-row, degree, cut and near-Eulerian exclusions in §6 | General strict primals. A reversed directed split **does fail**, as shown in §6.4 |
| Gate 6, StrictSubsetGrowthK | \(d>5k/8\), \(d>k-5k^{4/5}\), and no even frontier \(k=2d-4\ge10\). Quantitative fiber restrictions | Existence at larger degrees |
| Weighted CH | Two constructive certificates, positive equality and strict separations at each \(q\ge2\) | Neither test is asserted necessary |

In the table the Gate 6 bounds concern nonvacuous instances of order at least two. The full CH problem and all three unrestricted gates remain open in this work. The results are mathematical proofs with an exact finite replay. No Lean declarations are added. Comparisons of novelty are relative to the workspace.

Three source distinctions matter. [Carbon 6, §§2–3](../carbon6_gates4_6_7_8_ssg_fredholm_pbk_taustar_allq/report.md) supplies the reset and Schur starting points. In [DATG 102, Theorems 4.2 and 6.1](../astra_datg102_uniftwinq_gbar_fredholm_strike15_allq/report.md), the one-row theorem uses a **symmetrized** split and the prime Hamiltonian test has **no** \(QFree(q)\) hypothesis. Adding the latter would discard the quantitative part of the trace problem. Vanishing of the first \(q\) returns at vertex zero is special to certain families. [Carbon 1, §1](../carbon1_linear_window_beyond_q_and_multilayer_repairs_allq/report.md) provides the layered repair method. We give the requisite order and growth proofs in §5, including the finite bridge. The sources of the predicates are [Core](../../../LeanCH/DATG/Core.lean), [HodgeAndFredholm](../../../LeanCH/DATG/HodgeAndFredholm.lean), [AllQComplementaryGames](../../../LeanCH/DATG/AllQComplementaryGames.lean), [AllQOAIAndL02](../../../LeanCH/DATG/AllQOAIAndL02.lean) and [Capstone](../../../LeanCH/DATG/Capstone.lean).

## 1. The cubic estimate

Let \(x\) be a probability, \(C\ge0,\ C+C^\top\le J,\ Cx\ge a\mathbf1\), and put \(T_j=\operatorname{tr}((C\operatorname{diag}x)^j)\). This permits arbitrary real off-diagonal entries subject to the displayed conditions, extending the binary-off-diagonal gate. Averaging gives \(a\le1/2\). Remove zero masses. For \(a>0\) multiply row \(i\) by \(a/(Cx)_i\). Every trace can only decrease by the walk formula. Up to the final transfer we use this equalized kernel and the same letters.

The gate, multiplied by \(q!\), is
\[
 h^{q-1}\le\sum_{j=3}^q f_{qj} h^{q-j}T_j,\qquad
 f_{qj}=\frac{q!}{j(q-j)!},\qquad h=(qa-1)_+ .                 \tag{1}
\]
At \(h=0\) it holds by nonnegativity, with \(0^0=1\). This covers \(q=2\). For \(q=3\) in the active range it is \(2T_3\ge(3a-1)^2\).

For context, a hypothetical \(QFree(q)\) graph of order \(n\) with \(q\delta^+\ge n\) would violate (1) after taking \(x\) uniform, \(C=A+\epsilon I\) and \(a=1/q+\epsilon/n\), with \(\epsilon>0\) sufficiently small and at most \(1/2\). Every contributing closed walk of length at most \(q\) consists only of holds, since any nonempty sequence of genuine steps would close. Thus \(T_j=n(\epsilon/n)^j\), so the right side has order \(\epsilon^q\) against a positive multiple of \(\epsilon^{q-1}\). This explains both the unrestricted implication of a full proof and why the high-density intervals alone do not settle it.

**Theorem 1.** Every such kernel satisfies the sharp cubic inequality for \(a\ge a_0=49/125\).

Use independent \(x\)-distributed indices throughout. Set \(G=J-C-C^\top,\ d_i=E_j G_{ij},\ g=1-2a,\ V=E(d_i-g)^2\). Define
\[
 Y_{ij}=E_z C_{iz}C_{jz},\quad U_{ij}=E_z C_{zi}C_{zj},\quad
 t_{ij}=E_z G_{iz}G_{jz},\quad
 Y=E G_{ij}Y_{ij},\quad U=E G_{ij}U_{ij},\quad Z=E G_{ij}G_{jk}G_{ki}.
\]
The two identities needed from gap charging are
\[
 Y-U=V,\qquad 2T_3-(3a-1)^2=3Y-Z.                            \tag{2}
\]
Indeed if \(F=E C_{ij}C_{ik}C_{jk}\), expanding one gap gives \(Y=E(1-a-d_i)^2-2F,\ U=a^2-2F\). Expanding the product of three \(1-G\)'s gives both \(1-3g+3(g^2+V)-Z\) and \(2T_3+6F\), proving (2).

Put \(b_i=(d_i-g)^2/d_i\) for \(d_i>0\), zero otherwise, and \(B_{ij}=Y_{ij}+U_{ij}+(b_i+b_j)/2\). Then \(E G_{ij}B_{ij}\le2Y\), including the possibility of gap-isolated sites. On each triple with positive weighted gap product, its three common-gap masses are positive. Order the sites so that \(P=t_{ij}\ge Q=t_{jk}\ge R=t_{ik}\). With \(r=P/Q\), it will suffice to show
\[
 B_{ij}+r(B_{jk}+B_{ik})\ge2P.                               \tag{3}
\]
Indeed division by \(P\) and increasing the last coefficient to \(1/R\) bounds the sum of the three reciprocal charges below by two. Multiply by the gap product and integrate. Each pair charge contributes at most \(E G B\), since the third-site integral cancels its denominator. Thus \(2Z\le6Y\).

Here is a finite proof of (3). Its gain over the degree-only vote bound comes from retaining the three separate outgoing marginals, the ordering \(Q\ge R\), and the ratio \(P/Q\). Given a fourth site \(z\), independently label each of \(i,j,k\) by 0, 1 or 2 with probabilities \(G_{iz}, C_{iz}, C_{zi}\) and their counterparts. Draw fresh labels even at repeated indices. For a word \(w=(i',j',k')\) let \(p,q',e\) indicate two zeros at \(ij,jk,ik\) respectively. Write \(m_{uv}\) for equality of two nonzero labels. The expectations of these six indicators are the three common-gap masses and the three \(Y_{uv}+U_{uv}\). Each outgoing label has probability \(a\).

At ratio \(r\) set \(w_1=w_2=(1+r)/2,\ w_3=r\). A tangent lower bound for \(w_i b_i\), after averaging over the labels, is supplied by
\[
 D_i=(w_i-\tau_i^2/w_i)[i'=0]-2(w_i-\tau_i)(1-2a_0),
 \qquad 0\le\tau_i\le w_i .                                   \tag{4}
\]
Here the label in (4) is that of position \(i\). This follows from \((g-\tau_i d_i/w_i)^2\ge0\) and \(g\le1-2a_0\). For each of 27 words certify
\[
 m_{12}+r(m_{23}+m_{13})-2p+\sum_i D_i
 -\sum_i h_i([w(i)=1]-a_0)-z(p-rq')-b(q'-e)\ge0.              \tag{5}
\]
The \(h_i,b\) are nonnegative. The last two subtractions have expectations zero and nonpositive respectively. Thus (5) gives (3).

For precision, the integer array **VOTES** in the companion verifier is part of the finite proof. Each row gives \(10^4r\) followed by \(10^7\) times \((h_1,h_2,h_3,z,b,\tau_1,\tau_2,\tau_3)\). Use linear interpolation of the **affine bounds** (4) at successive nodes, as well as of \(h,z,b\). Their weighted prices interpolate exactly since the \(w_i\) are affine. For endpoint residuals \(D,D'\) of (5), the three degree-two Bernstein controls are
\[
 D,\quad [D+D'-(r'-r)(z'-z)q']/2,\quad D'.
\]
The verifier checks all controls on 14 panels from 1 to 6. At 6 the multiplier \(z\) vanishes, so the proof applies unchanged to any larger actual ratio by using 6 on the left of (3). This proves Theorem 1. The constant in the cubic inequality is attained, for instance, at the one-site kernel \(C=1/2\). We have not proved minimality of \(a_0\).

## 2. Orthogonal Schur decomposition through degree seven

Write \(X=\operatorname{diag}x,\ M=X^{1/2}CX^{1/2},\ u=\sqrt x\). Triangularize in a unitary basis starting with \(u\), possible since \(Mu=au\) and the compression on \(u^\perp\) can be triangularized recursively by choosing a unit eigenvector. Write the diagonal as \(a,\alpha_i+\mathrm i\omega_i\) and the strictly upper triangle as \(N\). Let \(A_*=\sum\alpha_i^2,\ W_*=\sum\omega_i^2\), omitting the first eigenvalue. With \(H=X^{1/2}GX^{1/2}/2,\ K=(M-M^\top)/2\), the exact energy equations are
\[
 A_*+\tfrac12\|N\|_F^2=\|H\|_F^2-g^2/4\le ag/2,\qquad
 W_*+\tfrac12\|N\|_F^2=\|K\|_F^2\le a/2,\qquad
 W_*=a^2+A_*-T_2.                                             \tag{6}
\]
Indeed the Hermitian part is \(uu^\top/2-H\), giving \(\alpha_i=-v_i^*Hv_i\) on all other basis vectors. Each triangular off-diagonal contributes half its squared modulus to either energy. The inequalities use \(G^2_{ij}\le G_{ij}\) entrywise and \((C_{ij}-C_{ji})^2\le C_{ij}+C_{ji}\). The last identity is the trace of the square. In particular the two losses from nonnormality are identical.

**Theorem 2.** For every positive score,
\[
 T_4\ge J_4:=a^4-a^2(1-2a)^2.                                \tag{7}
\]
For \(a\ge1/3\) we also have
\[
\begin{aligned}
 T_5+\tfrac35a^2 T_3&\ge J_5:=\tfrac85a^5-\tfrac12 a^4(g+3/10),\\
 T_6+\tfrac34a^2 T_4&\ge\tfrac74a^6-\tfrac12 a^5 g,\\
 T_7+\tfrac9{10}a^2 T_5+\tfrac14a^4 T_3
   &\ge\tfrac{43}{20}a^7-\tfrac12a^6(11g/5+1/4).
\end{aligned}                                                  \tag{8}
\]
These statements pass to the original kernel by nonnegative coefficients.

For (7), real eigenvalues contribute nonnegatively. For nonreal ones use \(\Re\lambda^4=(\omega^2-3\alpha^2)^2-8\alpha^4\). Real matrices have conjugate pairs, hence \(\sum_{\omega\ne0}\alpha^4\le A_*^2/2\). This halves the loss in the Carbon 6 quartic bound.

For (8) put \(z=\alpha/a,\ y=\omega^2/a^2,\ p_j=\Re(z+\mathrm i\sqrt y)^j\). Conjugacy and (6) give \(|z|\le1/2,\ 0\le y\le3/4\) for nonreal pairs. On this rectangle the following three polynomials are nonnegative:
\[
 p_5+3p_3/5+z^2+3y/10,\quad p_6+3p_4/4+z^2,\quad
 p_7+9p_5/10+p_3/4+11z^2/5+y/4 .                             \tag{9}
\]
Use \(p_j=\sum_l(-1)^l\binom j{2l}z^{j-2l}y^l\). The exact tensor Bernstein check in **schur** uses degree \((7,3)\), quartering a rectangle if any control is negative. Seven leaves suffice. For real eigenvalues \(z^2\le1/2\), and the odd cases follow from
\(|z|(z^2+3/5)\le1,\ |z|(z^4+9z^2/10+1/4)\le11/5\). Sum (9), restore the Perron term and apply (6). In particular one can retain the exact \(A_*,W_*\) in place of their bounds on equalized kernels. This gives the full coupled estimate, for example the loss in the first line is \(a^3(A_*+3W_*/10)\).

All Bernstein computations here use the basis \(\binom nk t^k(1-t)^{n-k}\) on the affine unit interval. Its functions are nonnegative and sum to one. The verifier evaluates at \(t=i/n\) and solves the rational interpolation system. Invertibility follows from the degree bound and distinct nodes, and linear independence follows by dividing by \((1-t)^n\) and using \(t/(1-t)\). Tensor conversion applies this twice. These are whole-interval sign proofs.


## 3. The density intervals and the analytic comparison

**Theorem 3.** Equation (1) holds for every \(q\ge4\) if \(a\ge7/20\), hence for every \(q\ge3\) if \(a\ge49/125\).

### 3.1. The finite four-site inequality

Set \(t=4a-1\). For \(q\ge5,\ h=qa-1\), write
\[
 X_q=f_{q3}h^2-\tfrac35 f_{q5}a^2,\qquad Y_q=f_{q4}h,\qquad
 Z_q=f_{q5}J_5-h^4 .
\]
The following is the entire additional finite calculation.
\[
\begin{array}{ll}
 8t T_3+6 T_4-t^3\ge0 & (7/20\le a\le41/100),\\
 X_qT_3+Y_qT_4+Z_q\ge0 & (7/20\le a\le9/25,\ q=5,6).
\end{array}                                                    \tag{10}
\]

Here are the construction and decoding rules for the exact proof in **flags**. Sample four independent sites and, conditional on the sites, independently orient each pair in either direction or leave it empty with the specified probabilities. Pair randomness is fresh even for equal sites. Every simple cycle on distinct sample positions therefore has expectation \(T_j\). There are \(3^6=729\) labelled outcomes, 42 up to permutation. Enumerate in increasing ternary code on pairs \((i,j)\), \(i>j\), lexicographically with the first digit least significant, and keep the first representative of each orbit. Let \(F(i,j)\) equal 1 for an arc from \(i\) to \(j\), 2 for the reverse and 0 otherwise. In each representative sum over all 24 permutations \(i,j,k,l\).

* Let \(T,V\) count the cycles \(ijki,ijkli\). Define the cost column entry to be \(12(8t T+6V-24t^3)\) in the first line and \(X_q T+Y_q V+24 Z_q\) in the second.
* Put \(u=F(i,j),v=F(i,k),w=F(j,k)\). Group by the smaller of \(9u+3v+w\) and \(9v+3u+((-w)\bmod 3)\). For each type take the sum of \([i\to l]-a\) over its permutations. These rows have expectation zero by conditioning on the first three sites and edges. Use just the first 14 of 15 types in order of discovery, as in **data**.
* A square specified by a type \(g'\in\{0,1\}\) and a nine-vector \(c\) has entry
\[
 \sum_{i,j,k,l}[F(i,j)=g']\,c_{3v+w}\,c_{3F(i,l)+F(j,l)} .
\]
Conditional on the first two sites and their edge, the other two factors are independent with the same mean. Thus every such row has nonnegative expectation. The array **cuts** gives the integer vectors.

For each band of **PANELS**, form the rows \(M\) consisting of constant 24, the 14 equalities, then the listed squares. At each node (given in thousandths), the string indexes columns in base-58 digit order \(0,\ldots,9,a,\ldots,z,A,\ldots,V\), starting at zero. Columns 0 through 41 are the representatives. Further columns are negative unit vectors on the respective square rows with zero cost. Solve \(M_{\rm selected}^\top y=c_{\rm selected}\), then discard the constant multiplier. Check nonnegative square multipliers. Between consecutive nodes interpolate these multipliers and the equality multipliers linearly. For each original column verify that cost minus the resulting row combination has strictly positive degree-five Bernstein controls. Explicitly the degree-five control of a product \(yM\) of two affine factors at index \(k\) is
\[
 \frac{(5-k)(4-k)y_0M_0+k(5-k)(y_0M_1+y_1M_0)+k(k-1)y_1M_1}{20}.
\]
This follows by multiplying the degree-one basis functions and elevating with \((t+(1-t))^3\). There are 16 intervals and \(16\cdot42\cdot6=4032\) strictly positive checks. Taking expectations gives (10). The selected columns merely compress rational multipliers. All inequalities are checked on **every** column, with no reliance on how the columns were selected.

### 3.2. Propagation

For \(41/100\le a\le1/2\), Theorem 1 and (7) prove the first inequality in (10) by
\(4t(3a-1)^2+6J_4-t^3\ge0\).
For \(q=5,6,7\) the first five traces suffice by (8), since subtracting the target and dividing by \(h^{q-5}\) leaves at least \(X_q T_3+Y_q T_4+Z_q\). Use (10) on its specified intervals. On \([9/25,1/2]\) for \(q=5,6\) and \([7/20,1/2]\) for \(q=7\), the three polynomials
\[
 X_q,\qquad 8tY_q-6X_q,\qquad
 8tZ_q+X_qt^3+(8tY_q-6X_q)J_4
\]
have nonnegative degree-six controls (**analytic**). Substitution of the first line of (10), now available throughout, and (7) proves the claim. The quintic coupling is used here. The sixth and seventh estimates are independent additional bounds.

To see directly why higher cutoffs follow, divide (1) by \((q)_3 h^{q-3}\), writing \((q)_j=q!/(q-j)!\). For each old trace \(j\ge4\) the new weight is \(j^{-1}\prod_{r=3}^{j-1}(q-r)/(qa-1)\), nondecreasing in \(q\) since \(ra\ge1\). The cubic weight is constant. The target \(h^2/(q)_3\) decreases from \(q=7\) onward, since for \(u=q-1/a\ge q-3\),
\(3u^2-(q-2)(2u+1)\ge3(q-3)^2-(q-2)(2q-5)=q^2-9q+17>0\)
there. The new trace is nonnegative. This proves Theorem 3 on the entire scalar domain, without a global inference from five high-density tests to lower densities.

### 3.3. L09

**Theorem 4.** On the L09 score window \(1/q\le a\le1/(q-1)\), \(q\ge3,\ a\ge49/125\), the finite trace comparison through degree six holds on \([0,1/a]\). Consequently \(2\operatorname{tr}(K_R^3)\ge\mathcal B_q'''(R,a)\) everywhere on the positive convergence interval, where \(K=CX,\ K_R=K(I-RK)^{-1}\).

Only the window with \(q=3\) intersects this interval of densities. In the [analytic convention](../../../LeanCH/DATG/AnalyticResolventDATG.lean) put
\[
 b_j=-(ja-1)\sum_{i=0}^2(-1)^i\binom ji(1-ia)^{j-2}.
\]
The coefficient of \(R^{j-3}\) in the difference is
\((j-1)(j-2)T_j-b_j/(j-3)!\), by counting compositions into three positive parts. The benchmark series is entire. To check signs, the \(j\)-fold convolution of \([0,a]\)'s indicator is
\(\sum_i(-1)^i\binom ji(x-ia)_+^{j-1}/(j-1)!\), by integrating the triangular case successively. It is symmetric, increasing to its center and decreasing thereafter, since the next derivative is the previous function at \(x\) minus that at \(x-a\). Differentiate at 1 to obtain \(b_j\) up to the negative factor \(-(ja-1)(j-2)!\). In particular \(b_j\le0\) for \(ja\ge2\). Also \(b_3=(3a-1)^2,\ b_4=t^3-4t b_3\).

Put \(D=2T_3-b_3,\ W=6T_4-b_4,\ E=b_4-6J_4\). We have \(D\ge0,\ W\ge-4tD,\ W\ge-E\). For \(a\ge101/250\), \(E\le0\) and all later coefficients are nonnegative. For \(a_0\le a\le101/250\) use the following degree-six checks in **analytic**:
\[
 E\le17/1000,\qquad b_5/2\le14/1000,\qquad -b_6/6\ge4/100,
\quad 12[J_5-3a^2(b_3+1/25)/10]-b_5/2\ge17t/1000 .
\]
If \(D\le1/25\), the polynomial through degree six is at least
\(D+WR+(17t/1000)R^2\). Up to \(R=1/(4t)\) this is nonnegative by \(W\ge-4tD\). Afterwards the first two terms are at least \(-(17/1000)(R-1/(4t))\), by minimizing over \(D\ge0\) at the intersection of the two bounds for \(W\). The result follows from \(tR^2-R+1/(4t)\ge0\). If \(D>1/25\), the lower bound is \((40-17R-14R^2+40R^3)/1000\), positive separately on \([0,1]\) and \(R\ge1\). This proves the finite assertion. At an equalized kernel \(I-K/a\) is singular. At an unequalized kernel convergence can stop even earlier. A finite value at every point of the closed interval would therefore be an invalid resolvent claim.

## 4. Sparse Hamiltonian hosts

Here \(x\) is uniform, \(a=d/n,\ s=qd-n>0\), and the graph is oriented and \(d\)-outregular. Write \(W_j=\operatorname{tr} A^j\). The exact integer target is
\[
 \sum_{j=3}^q f_{qj}s^{q-j}W_j\ge n s^{q-1}.                  \tag{11}
\]
If \(I(0)=\{n-1\}\), every first return at zero consists of one exit, a walk in the deletion of zero ending at \(n-1\), and the unique entrance. Thus the first-return coefficients for \(j\ge2\) are \(n^{-j} A_{0,\hat0} A_{\hat0}^{j-2}e_{n-1}\). There is no general vanishing through \(q\).

**Theorem 5 (removing entrances).** Assume \(d\ge2\) and the order conclusion of §5 for \((q,d)\). For any set \(U\) of vertices of indegree one with \(|U|<d\), a cycle of length at most \(q\) exists wholly outside \(U\). In particular (11) holds whenever
\[
 (q)_3\ge ns^2,\qquad q!\ge ns^{q-1}.                         \tag{12}
\]
The conclusion applies irrespective of cyclic ordering or primality. It covers all \(n=qd-1,\ q\ge4,\ 2\le d\le q\) within that order window, including \(3q\ge4d\) and \(q\ge62,\ d\le q\).

Indeed a deletion loses at most \(|U|\) arcs from surviving tails, each of which retains an exit. For each lost arc clone any retained head once, with all incidences lifted by complete joins. A short return projects to a short return, and the resulting order is at most \(n\), with floor \(d\). The order theorem gives a contradiction if the deletion were free. A cycle of length \(j\) gives \(W_j\ge j\). The sequence \((q)_j s^{q-j}\) has decreasing successive ratios \((q-j)/s\), so its minimum on \(3,\ldots,q\) is at an endpoint. This proves (12), including the stated specialization. If girth is known to be at least \(\ell\ge3\), replace the first condition by \((q)_\ell\ge ns^{\ell-1}\).

**Theorem 6 (a weighted budget for missing forward steps).** Fix a cyclic ordering, \(1\le s<d,\ n=qd-s,\ q\ge3\). For \(0\le h\le s\) let \(m_h\) be the number of tails missing the step \(d-h\). Put
\[
 C_s=\binom{s+q-1}{q-1},\qquad
 L_s=\sum_{h=0}^s m_h\binom{s-h+q-2}{q-2}.
\]
Then \(W_q\ge n C_s-q L_s\). In particular (11) holds if
\[
 q L_s\le n(C_s-s^{q-1}/(q-1)!).                            \tag{13}
\]
All steps outside the measured band are unrestricted, subject to the graph hypotheses. To prove this count rooted positive one-turn circuits with successive step deficits summing to \(s\). All compositions work since \(s<d\). Fixing a missing step and its position fixes the root once the remaining deficits are specified. A union bound gives the claim. This uses no monotonicity assumption for replacing an arc by a longer one.

For a concrete infinite prime family at every \(q\ge3\), let \(d\ge4,\ 1\le s\le d-3\). Start with steps \(1,\ldots,d\). At each of \(n-d,\ldots,n-2\) replace the step to zero by step \(d+1\), and at zero replace step 2 by step \(d+1\). Thus all \(m_h=1\) in the band, \(L_s=C_s\). The product \((q-1)! C_s/s^{q-1}=\prod_{i=1}^{q-1}(1+i/s)\ge1+q(q-1)/(2s)\) is at least \(n/(n-q)\) since \(n-q\ge2s/(q-1)\). This proves (13). The Hamiltonian cycle remains and only \(n-1\) enters zero. All backward wraps have linear separation at least \(n-d-1>d+1\) as \(n\ge2d+3\), excluding digons. The degrees at zero force nonnormality. A closed walk of length at most \(q\) winds once since \(q(d+1)<2n\). At most two steps exceed \(d\), one at zero and one wrap. Thus there are no returns before \(q\), and one through zero requires \((q-1)d+1\ge n-1\), impossible. In particular all first returns through \(q\) vanish at zero.

A module is a set seen identically in both directions by every exterior vertex. If a proper nonsingleton module contains zero and \(n-1\), the cycle predecessors are forced in successively. If it contains zero without \(n-1\), all its other members \(u\) belong to \(1,\ldots,d-1\). But \(n-d+u-1\) enters \(u\) and misses zero, forcing an impossible further member. If zero is exterior, let \(i<j\) be the first and last members. The exterior vertex \(i-1\) must enter both, so \(j-i\le d\). For \(j=n-1\) the target zero distinguishes them. Otherwise \(j+d\) distinguishes when \(j\le n-d-1\), and \(j-(n-1-d)<i\), the largest wrap target, distinguishes in the remaining case. This proves primeness. With fixed \(s\) and growing \(d\), the density decreases to \(1/q\).


## 5. Growth inputs and the subset barrier

### 5.1. A self-contained repair lemma

**Lemma 7.** Let the minimum outdegree be at least \(d\) in a \(QFree(K)\) graph. Let \(K_0(d)\) denote the respective lower endpoint. For \(d=1,2\) take \(K\ge2\), for \(d=6,7\) take \(K\ge7,8\) respectively, and otherwise take
\[
 K\ge K_0(d)=\min\{\lceil4d/3\rceil,\max(62,d)\}.
\]
Then every \(X_j\) has at least \(jd\) vertices through \(\lceil K/2\rceil\), and the order is at least \(Kd+1\). If \(d\ge600\) in this range, the same growth holds through \(K-\lceil17d/50\rceil\). In particular this last horizon reaches \(\lfloor0.66K\rfloor\) when \(d=K\).

**Proof.** The order implication follows by summing forward ball sizes at the two middle radii, since after transposing one relation they are disjoint and avoid the diagonal. Induct on \(d\) at fixed \(K\), trimming to constant outdegree \(d\). Degree one follows by walking. At \(d=2\) the same argument below works for \(K\ge3\), and at \(K=2\) the radius is one and the order bound is immediate. Assume \(K\ge d\). The second radius cannot fail because a sink in the acyclic first shell has \(d\) fresh exits. For a first deficiency \(j\ge3\), let \(X=X_{j-1}\), \(A,C,F\) be the last three shells there (missing shells are empty). Write
\[
 a=|X|,\ b=|L_j|=d-v,\ c=|A|,\ e=|C|,\ f=|F|,\qquad L_i=X_i\setminus X_{i-1}.
\]
Then
\[
 a\le jd-1-b,\quad c\le d+v-1,\quad c+e\le2d+v-1,\quad
 c+e+f\le3d+v-1.                                             \tag{14}
\]
All exits from \(X\setminus A\) stay in \(X\), and rows of \(A\) retain at least \(v\) exits. The case \(b=0\) contradicts the order bound at \(d-1\), since \(\lceil K/2\rceil d-1\le K(d-1)\) for \(d\ge3\). For \(d=2\) and odd \(K\), this gives equality. Hence \(1\le v\le d-1\) and \(a>Kv\). At \(d=2\) this already contradicts (14).

We seek a graph projecting into \(X\), with floor \(D=d-1\) and order at most \(KD\). Use positive integer multiplicities on retained points and all allowed joins. Every short walk projects, and a row retaining an exit can pay a deficit by cloning that exit. This proves the first test \(a+c(b-1)\le KD\).

Here are three further upper bounds. Each time an upper bound strictly below \(KD+1\) suffices.

1. **Prefix deletion.** If \(c\le K\), order \(A\) topologically. Deleting the first \(r\le u=\min(c,d-1)\) saves at least \(rb-e(r-1)\) from the first bill. For \(1<r<u\), set \(R=r-1,\ L=u-r,\ \theta=(R/(R+1))^L\). An alternative saving before rounding up is
\[
 (r+R)(b-1)+1-eR+\theta\{u-1-R(b-1)\}.                       \tag{15}
\]
To see it, delete \(r+i\) points with probabilities \((R/(R+1))^i/(R+1)\) for \(i<L\) and the remaining probability \(\theta\) at \(i=L\). For \(i<L\) add \(R+i\) shared copies of the first survivor. The expected deletion length is \(r+R-R\theta\). Each row of \(C\) pays at most \(R\) in expectation. In fact start its deficit bound at \(R\) and increase it by one for each further adjacent deletion. At a bound \(h\ge R\) and incidence \(t\in\{0,1\}\) to the next point, the conditional expected bill is at most \((h(1-t)+R(h+t))/(R+1)\le h\), by backwards induction, since stopping with incidence pays zero. Surviving rows in \(A\) lose no exits. Subtracting shared copies now gives (15). Some integral bill attains at least the ceiling of the expected saving.

2. **Sampling a layer.** For \(Y=A\) retain \(P=X\setminus A\). Put \(E=v-\lfloor(c-1)/K\rfloor\ge1\). Every induced nonempty part of \(A\) has a vertex of internal degree at most \(\lfloor(c-1)/K\rfloor\), by the lower-degree order bound (the floor is at most one). Remove these vertices successively, in removal order. Each vertex without an exit to \(P\) has at least \(E\) earlier exits. Fix \(E\) such exits. Sample \(Y\) independently at rate \(1/t\), and put
\[
 u=1-1/t,\quad M=\max(2,(1-u^E)^{-1}),\quad
 p=MD/t,\quad w=\max\big\{\max_{1\le z<d}(z-1)u^z,\ MDu^d\big\}.
\]
From every sampled start, keep a chain of size-\(D\) fibers. Stop at an exit to \(P\), paying at most \(D-1\) extra copies of that exit, or at an exit among the fixed earlier choices that is sampled. Otherwise proceed to the earliest fixed choice. Along the deterministic continuation path the tested sets are disjoint. If the \(P\)-stop is \(l\) steps away, the expected cost is at most
\(D(\sum_{i=0}^l u^{iE}+u^{lE})\le MD\), by summing the geometric series. The same is true conditional on sampling the start. Overlapping chains are paid only once if desired.
A row of \(C\) with \(z<d\) exits in \(A\) pays at most \((z-1)_+\) copies on a miss and nothing on a hit. For \(z=d\) a miss starts a chain at the earliest of its exits. All later tests use points strictly earlier than the missed set. The resulting expected order bound is
\[
 a-c+cp+ew.                                                   \tag{16}
\]

3. **Moving the sampling one layer back.** Every vertex of \(A\) can reach \(P\) internally in \(X\), by the earlier-exit argument. Keep the \(m=(c-d+S)_+\) closest such vertices in \(A\), \(3\le S\le d\), breaking ties arbitrarily. Each has a chosen successor closer to \(P\). Now sample \(Y=C\), retaining as fixed points \(P\setminus C\) and the \(m\) points. Each \(C\)-row lost at most \(d-S\) exits, so use \(E=S-\lfloor(e-1)/K\rfloor\ge1\) with the same proof. The removal-order bound now uses degree at most two, justified by (14) and induction. The fixed set is nonempty even at \(j=3\), since then \(c\ge d-1\) by the second-radius bound and regular trimming. If \(r\) of the \(m\) chosen successors lie outside \(A\), at most \(m-r\) points inside need a full fiber to serve the other choices. Each exterior choice costs at most \(MD\) in expectation by cloning or starting a chain. Hence the \(m\) points and their repairs cost at most \((m-r)D+r+rMD\le m(1+MD)\). Rows of \(F\) pay as in (16). This gives
\[
 a-c-e+m(1+MD)+ep+fw .                                       \tag{17}
\]

For the finite induction \(3\le d<150\), **boxes** uses the two smallest allowed \(K\) of opposite parity, taking \(j=\lceil K/2\rceil,\ a=jd-1-b\) as upper bounds. It loops through all \(v,c\) in (14), first using the internal order, private and prefix tests or (16). Take \(e_{\max}=2d+v-1-c\). In (17) use the removal bound at \(e_{\max}\), then \(e=e_{\max}, f=d\) only when \(p-1\ge w\). This maximizes the affine expression under \(e+f\le3d+v-1-c\). The maximum in \(w\) occurs at \(\min(d-1,t)\) for the first term by the consecutive ratio. The exact lists of \(S,t\) are in **boxes**. For both sampling tests the monotonicity used when replacing a layer size by its upper bound follows because a larger degeneracy allowance can only decrease \(E\), increasing the cost bounds. All 3,285,801 nominal tuples are covered. For the same parity, increasing \(K\) by two increases \(a\)'s upper bound by \(d\) and the budget by \(2(d-1)\). One may keep every earlier degeneracy upper bound. The preliminary test \(a\le Kv\) is used only for \(2v\ge d\), except at the single pair \((d,K)=(7,8)\). For that even progression the verifier starts the uniform argument again at \(K=10\).

For \(d\ge150\), the available difference \(K(d-1)-a\) is at least \((d-3)d/2\). For \(6\le v\le10\), (16) with \(t=16,\ E\ge5\) has \(p\le0.23d,\ w\le6\). For \(v\ge11\), \(E\ge10\) gives \(p\le0.14d,\ w\le6\). Their respective extra costs are bounded by \(0.23(d+9)d+18d,\ 0.28d^2+18d\). For \(v\le5\) use (17) with \(S=11,\ t=12,\ E\ge9,\ p\le0.18d,\ w\le5\). When \(m>0\), \(m\le15,\ e\le d+10,\ f\le2d+14\), giving cost above \(a\) at most \(15(1+2.16d)+0.18(d+10)d+10d+70\). For \(m=0\) it is at most \(0.18(2d+4)d+5(3d+4)\). All four bounds are strictly below the available difference at 150 and remain so after division by \(d^2\). The estimates on \(w\) use decreasing \(du^d\) from 150. This finishes the half-radius induction.

Finally a first deficiency beyond half through \(K-\lceil17d/50\rceil\) permits repairs at \(D=d\), now using the order conclusion just proved. The private bill is \(a+cb\), and \(w\) uses \(zu^z\) instead of \((z-1)u^z\). The same bounds on \(p,w\) hold, since \(\max zu^z=(t-1)u^{t-1}\) for unrestricted positive integers. We may assume \(c>d/3\) by the private bill. In the last case \(e\le5d/3+4\) now suffices. All four bounds are below \(0.34d^2\) from 600 onward. This proves the extended assertion. \(\square\)



### 5.2. Non-singleton iteration

Assume \(n>1\), as needed for the nonvacuous SSG predicate, and let \(k\ge2\). Denote the union of exits by \(N(S)\), and let \(C_k(S)=\bigcup_{i=2}^kN^i(S)\). Suppose the graph is \(QFree(k)\) and for every nonempty proper \(S\)
\[
 k|N(S)|\ge(k-1)|S|+|C_k(S)|+1 .                            \tag{18}
\]
No row is empty by singleton testing. Moreover \(N(V)=V\), since iterating from \(V\) stabilizes on a nonempty set, which cannot be proper by (18). Every proper nonempty \(S\) expands by at least one. Indeed if its increment is nonpositive, choose a proper set with globally minimum increment \(z\le0\). All future increments are at least \(z\), including zero at \(V\). But \(N^k(S)\subset C_k(S)\) and (18) bound the sum of the next \(k-1\) increments by \((k-1)z-1\).

For any degree floor \(d\le\delta^+\) with \(k-1\ge K_0(d)\), the reset at radius \(i=k-1,k\) gives
\[
 |X_i(u)|\ge(i-1)d+1.                                        \tag{19}
\]
Use \(d\) independent copies sending to \(d\) exits of \(u\) on top of \(X_i(u)\). Earlier shells retain their exits, the last shell sends only to the copies. A walk returning through a copy needs at least \(i+1\) steps, and any other return was already present. The order bound on the reset proves (19). At radius 1 only the trivial assertion is needed. New rows in a reset have minimum degree \(d\) even if the original graph was irregular.

**Theorem 8.** Every graph as in (18) satisfies \(\delta^+>5k/8\) and \(\delta^+>k-5k^{4/5}\). The entire even frontier \(k=2\delta^+-4\ge10\) is excluded.

First take \(d=\delta^+\) in the window of (19). For a minimum row \(v\) let \(x_j=|X_j(v)|,\ \alpha=|O(v)\setminus C_k(v)|,\ B=(k-2)d+1\). By (18) at the singleton and (19),
\[
 x_k\le k(d-1)+\alpha,\qquad \alpha\ge k+1-d.                \tag{20}
\]
For **every** nonempty \(S\), \(C_k(S)\) contains a whole \(X_{k-1}(u)\) for \(u\in N(S)\), so has size at least \(B\). Apply (18) to \(X_j(v)\), proper by freeness. The clean exits counted by \(\alpha\) are disjoint from \(N(X_j(v))\) for \(j<k\). Thus
\[
 x_{j+1}\ge\alpha+\left\lceil\frac{(k-1)x_j+B+1}{k}\right\rceil,
 \quad
 x_j\ge d+(1-r^{j-1})[k(d+\alpha)-3d+2],\qquad r=1-1/k.       \tag{21}
\]
This is the extra information lost when only the singleton is used.

At \(k\ge3\), \(k(1-\beta)>1\) for \(\beta=r^{k-1}\). Substitute (20) at the least possible \(\alpha\) into the real relaxation of (21). Necessarily
\[
 (k+1-3\beta)d\ge(1-\beta)(k^2+k+2)-1 .
\]
At \(d=5k/8\) the right side minus the left is
\(3(k^2+k)/8+1-\beta(k^2-7k/8+2)>0\). Indeed \(\beta<3k/[8(k-1)]\) follows from \(r^k<1/e,\ e>8/3\), and clearing the resulting denominator \(64(k-1)\) gives \(21k^2-8k-64>0\). If \(d\le5k/8\), the window holds for \(k\ge6\) by \(4d\le3(k-1)\), and for \(3\le k\le5\) directly. At \(k=2\), degree one would force \(C_2(v)\) empty. For \(k\ge16\), \(5k/8\ge(k+4)/2\). At the remaining even \(k=10,12,14\), the integer recurrence in **subset_checks** rules out \(d=(k+4)/2\). Increasing \(\alpha\) by one raises every iterated lower bound after the first step by at least one, justifying the endpoint test.

For the stronger asymptotic assertion assume \(k\ge124,\ d<k,\ L=k-d\ge24\). Otherwise the stated conclusion is immediate. Take
\[
 j=\lfloor L/2\rfloor,\qquad s_*=\lfloor L^2/(32k)\rfloor .
\]
Inside \(X_k(v)\) let \(P_s\) consist of vertices at directed distance exactly \(s\) **to** the last shell \(L_k(v)\). For \(0\le s\le s_*\) the set \(W=X_k\setminus\bigcup_{i=0}^sP_i\) contains \(O(v)\), since an exit is at least \(k-1\) steps from that shell. It is contained in \(X_{k-1}\), so
\(N(W)\subset (W\cup P_s)\setminus (O(v)\setminus C_k(v))\).
Indeed a successor closer than \(s\) would put its predecessor in the deleted layers. Strict expansion gives \(|P_s|\ge\alpha+1\), and also rules out an empty last shell.

Reset now at \(k\) with all exits of \(v\). Every \(u\in P_s\) reaches every copy in \(s+1\) steps, hence its positive \(j\)-ball contains these copies and all of \(X_h(v)\), \(h=j-s-1\). By (21), using \(1-r^m\ge m/k-\binom m2/k^2\) (the first two inclusion-exclusion terms for independent events), \(d+\alpha\le2k\), and (20),
\[
 x_h\ge hd+(h-1)(L-3-(h-2)).
\]
We have \(h-1\ge L/3\) since \(s\le L/32\), and the parenthesis is at least \(L/2-1\). Thus \(d+x_h-jd\ge L^2/16\) after subtracting \(sd\le L^2/32\). More than \(L^3/(32k)\) distinct rows enjoy this excess.

Write \(m=x_k+d\le(k+1)d\) for the reset order. All its rows have positive \(j\)-ball size at least \(jd\) by Lemma 7. At \(k-j\ge62,\ d\le k-j\), applying (19)'s reset construction to the reset itself gives at least \((k-j-1)d+1\). Sum these complementary counts using disjointness after transposition. Then
\[
 L^5/(512k)<m(m-2-(k-1)d)\le2(k+1)k^2<3k^3 .
\]
This implies \(L^5<1536k^4\) and proves the theorem. The proof uses the full-radius reset twice. The super-half horizon alone would not give (21).

### 5.3. Fiber sizes, overlap and degree spread

Let \(s=|S|,\ t=|N(S)|\) and \(d\) be **any** available degree floor for (19), possibly clamped below the minimum. For every proper nonempty \(S\),
\[
 (k-1)s\le kt-B-1.
\]
There is a stronger bound. Put \(U=(k-1)d+1,\ D=U+1+(k-1)s-kt\). Define \(F_*=[d-1+\beta((k-3)d+2)]/[k(1-\beta)]\). Then
\[
 (k-1)s\le k(t-d)+d-2+F_* .                                  \tag{22}
\]
Indeed the clean mass \(\alpha=|N(S)\setminus C_k(S)|\) is at least \(D\) since the positive ball union contains a singleton \(k\)-ball. If \(D>0\), all earlier ball unions are proper, else \(N(V)=V\) would force no clean mass. The same recurrence starting at \(t\) gives
\(\beta t+(1-\beta)(k\alpha+B+1)\le U+\alpha-D\).
Use \(t\ge d,\ \alpha\ge D\) to get \(D\le F_*\). When \(D\le0\) this is automatic. This proof applies for \(k\ge3\).

Thus a family of rows contained in a pool of size \(d+w\) has size at most \(\lfloor(kw+d-2+F_*)/(k-1)\rfloor\) if the family is proper. In particular use \(w=0\) for minimum-row twins. If each row adds at most \(h\) points outside a fixed minimum row and the family contains that row, use \(w\le(s-1)h\). If outgoing degrees are at most \(d+\Delta\) and all pairs intersect in at most \(\lambda\), a separate sharp second-moment bound is
\[
 t\ge\frac{s d^2}{d+(s-1)\lambda},\qquad
 \sum_{i<j\in S}|O_i\cap O_j|\le\tfrac12(\Delta^--1)s(d+\Delta),
\]
where \(\Delta^-\) is maximum indegree. Indeed the loads on the pool have sum \(m\ge sd\), square sum at most \(m+s(s-1)\lambda\) and at most \(\Delta^-m\). Apply Cauchy and monotonicity in \(m\). Equality in the first bound requires and suffices that all row sizes equal \(d\), all pair intersections equal \(\lambda\), and all positive loads coincide. In the second, equality for \(\Delta^->1\) requires and suffices that every row has size \(d+\Delta\) and every positive load is \(\Delta^-\). Thus for a pool of size \(T\) with \(d^2>T\lambda\), one can additionally cap \(s\) by \(\lfloor T(d-\lambda)/(d^2-T\lambda)\rfloor\) and \(\lfloor T\Delta^-/d\rfloor\). These are incidence equalities. We claim no attaining SSG graph or optimal universal SSG floor.


## 6. The exceptional row and strict primals

For \(a+b=q,\ a,b\ge1\), in this section \(a,b\) are integers. Distinguish
\[
 B=(H_a+H_b+H_a^\top+H_b^\top)/2,\quad L=qA-B,\qquad
 L^\to=qA-H_a-H_b^\top .                                      \tag{23}
\]
The middle symmetric game is \(\overline G_q\). We discuss both matrices, writing \(L\) generically where indicated. The negative mask is bounded by \(J-I\) by complementary disjointness. A strict primal is a probability \(w\) with \(Lw>0\) in every row. Consequently \(I+qA-J\le L\), and any probability with \(L^\top p\le0\) supplies a weighted CH dual. The convex hull of the columns of \(L\) either meets the strictly positive orthant or admits a nonzero nonnegative separating normal, giving precisely this alternative after normalization. The conditional clipping assertion on this domain fails exactly when a strict primal exists. The lower-boundary parabolic violations on other domains therefore supply no such witness. At \(q=2\) the matrix is skew, so a strict primal is impossible by self-pairing.

### 6.1. Amplifying any nonzero nonnegative score

**Theorem 9.** For each fixed \(q>2\), separately for each game in (23), the following existence statements on free graphs are equivalent, allowing changes of graph.

1. A strict primal exists.
2. \(L\mathbf1\ge0,\ L\mathbf1\ne0\).
3. \(L\mathbf1=\kappa e_v\) with \(\kappa=q-[\min(a,b)=1]\) for the symmetric game. For the directed game in the ordered range \(a\le b\), use \(\kappa=q-[a=1]\).

For the directed game outside the ordered range, statements 1 and 2 are still equivalent. No determinant is required for sufficiency. This is an existence equivalence, without a claim that the original weak witness itself admits a strict primal.

For 1 to 2, approximate a strict law by a strictly positive rational one, clear denominators and use independent clones in those multiplicities. No short positive walk within a fiber can project to a return. Cross-fiber reach lifts exactly, so every clone has its original row's scaled score.

For 2 to 1, let the graph have order \(n\), scores \(r_i\ge0\), \(r_v=\eta>0\). Form words of length \(K\) with adjacency governed by the first differing coordinate. By induction on the number of coordinates this graph is free, and reach to a different first-coordinate block is exactly base reach. A short walk within one block cannot leave and return. Hence the score of a word \(u\) is \(\sum_{i=1}^K n^{K-i}r_{u_i}\). Put identical word graphs around a directed \((q+1)\)-cycle with complete consecutive joins. This adds zero score, since each directed radius \(j\) exposes exactly \(j\) full external layers.

Let \(G_t\) be words containing \(v\) among their first \(t\) positions, in all layers, and \(U_t\) their complement. With \(b_*=\max(a,b)\) choose \(1=t_0<\cdots<t_{b_*}=K\) recursively so that
\[
 q(q+1)((n-1)/n)^{t_j}<\eta n^{-t_{j-1}}.
\]
For each \(j\ge1\) delete every arc from \(G_{t_{j-1}}\) into \(U_{t_j}\). A donor first belonging to the indicated prefix family at \(t_{j-1}\) loses at most \((q+1)n^K((n-1)/n)^{t_j}\) exits over all deletions by nesting. Its score remains positive even ignoring all ball rebates. All other words in \(G_K\) retain positive score. After deletion no path of length at most \(b_*\) leads from \(G_1\) to \(U_K\), by induction on length. Every word in \(U_K\) formerly received an arc from \(G_1\) in the preceding layer and loses no exits. Its backward reach term therefore gives a strictly positive rebate. This proves 1 by uniform normalization. The amplification also works for any fixed convex combination of the splits with a positive backward term.

For completeness, here is the canonical one-row step. Minimize order among strict failures. A strict law has full support, since restriction to its support preserves arc loads and can only reduce reach. A null vector of either sign could be added in one direction until a coordinate first vanished, so \(L\) is invertible. The same argument with a column having a negative coordinate shows \(T=L^{-1}\ge0\). The graph is strong by restriction to a sink component. In particular it has at least three vertices. Let \(\xi\) be half the number of radii equal to one for the symmetric case. In the directed ordered case let \(\xi=0\) and set \(c=q-[a=1]\), while in the symmetric case put \(c=q-\xi\). Thus \(\kappa=c-\xi\).

Choose an integer \(k\ge2\) clearing denominators so \(n_i=\kappa k(T\mathbf1)_i\) are integers at least two. Independent blowup gives constant scores \(\kappa k\). Place copies in more than \(qk\) cyclic layers. At each shift \(1,\ldots,k\) put full joins except the matching of identical clone labels. No short mixed walk closes. At every radius \(j\ge2\) external reach is full at shifts \(1,\ldots,jk\). A shift-one hole is filled by first taking an internal exit. At larger shifts use two or more positive shifts at most \(k\), avoiding the previous and final forbidden labels at intermediate choices. This still holds if the shift-two matching between layers 0 and 2 is transposed at two labels, since at most two labels are excluded at a choice. Complete external joins would have added zero, and each missing arc costs \(c\) at its tail and rebates \(\xi\) at its head. Scores are thus zero. If \(\xi=0\), restore one missing arc. Otherwise use the transposition and take one transposed label with copies \(u,v,t\) in layers \(0,1,2\). Delete \(u\to t\), restore \(u\to v\) and \(v\to t\). No larger ball changes since shift-one holes decreased and at most four labels are excluded in the longer path choices, with at least six available. Both degree vectors increase by \(e_v\). This proves 3, and 3 implies 2 immediately. All the layered graphs can be taken strong by the consecutive joins. \(\square\)

### 6.2. Accounting, cuts and spectrum

Use \(B\) now for the chosen negative mask. Suppose \(L\mathbf1=\kappa e_v,\ \kappa>0\). For the symmetric game the row demand is **half the sum of both forward and both backward balls**. In both versions
\[
 \kappa=q|E|-\sum_i (|X_a(i)|+|X_b(i)|),\qquad
 qd_i^+\le n-1+\kappa[i=v].                                  \tag{24}
\]
In particular \(\kappa\) is an integer and \(n\ge1+q\max_{i\ne v}d_i^+\). For the symmetric version the sum of the four ball sizes at each vertex is even, and \(L^\top\mathbf1=\kappa e_v+q(d^--d^+)\). For any cut \(S\), writing \(F_j(S)=\sum_{i\in S}|X_j(i)\cap S|\), one has
\[
 q e(S,S^c)-B(S,S^c)=\kappa[v\in S]-q e(S,S)+F_a(S)+F_b(S).    \tag{25}
\]
Here a matrix on two sets denotes its rectangular sum. In particular if \(S\) contains \(v\) and is exit-closed, \(qe(S,S)\ge F_a(S)+F_b(S)+\kappa\). Any nontrivial terminal component receiving an arc also inherits nonnegative scores with some strict improvement by removing external backward terms. A singleton terminal receiving arcs would have a negative score. Thus a nonzero weak witness always yields a strong nonzero weak core by taking a receiving terminal, or the component of a positive row if all components are isolated.

Both masks are one in **both** directions on an adjacent pair. Therefore
\[
 \operatorname{tr}L=0,\quad
 \operatorname{tr}L^2=-2q|E|+\operatorname{tr}B^2\le-q|E|-\kappa<0.
\]
The bound uses \(0\le B_{ij}\le1\) and (24). Some eigenvalues must be nonreal, and the symmetric part has largest eigenvalue at least \(\kappa/n\). If invertible, the \(v\)-column of the inverse is constant \(1/\kappa\). Replacing one column of \(2L\) by the sum shows \(2\kappa\mid\det(2L)\). These last facts are restrictions on the exceptional representation, not restrictions on a minimum weighted witness.

Let \(d=\delta^+,\ E_+=\sum(d_i^+-d)\). Whenever both radii have zero-loss growth, (24) becomes
\[
 qE_+-\kappa=\sum_i (|X_a(i)|-ad+|X_b(i)|-bd)\ge0.            \tag{26}
\]
This excludes every outregular exceptional graph there, also for any nonzero weak score. It covers the middle in Lemma 7 and every split through its super-half horizon. One cannot replace \(d\) by each row's own degree. If \(\Delta^+\le q\) and \(d>0\), set \(t_0=2+\lfloor(q-\Delta^+)/d\rfloor\). For \(j\le t_0\) through radius \(q\), \(|X_j(i)|\ge d_i^++(j-1)d\). Indeed a previous acyclic ball supplies a sink with \(d\) fresh exits. Otherwise a shortest cycle in it has length at least \(q+1\) and has no chord, so one of its vertices has at most \(|X_{j-1}|-q\) internal exits. Thus \(|X_j|\ge q+d\), which suffices. In (26) this gives
\[
 \kappa\le (q-[a\le t_0]-[b\le t_0])E_+ .
\]
In particular if both radii qualify, either canonical score forces \(E_+\ge2\). For \(d\ge600\) in the lemma’s range, Lemma 7 also certifies (26) simultaneously for all splits with both radii at most \(q-\lceil17d/50\rceil\).

For symmetric \(q>2\), or directed \(a\ge2\), a strong nonzero weak core has \(d\ge2\). Both forward and reverse \(j\)-balls have at least \(j\) vertices by walking. A degree-one row would have to bind, with exact forward growth to some radius at least two. In a strong graph a ball grows by at least one until exhausting the other vertices (an exit to the root before radius \(q\) is forbidden). Thus its unique successor also has degree one. Propagation contradicts a positive score. An outregular degree-two core is impossible in the middle by (26), so \(\Delta^+\ge3\) there. For an exceptional representation, (24) then gives \(n\ge2q+1\) on a strong witness, and \(n\ge3q+1\) if any nonexceptional row is high. Isolated zero-score vertices would invalidate a global minimum-degree claim on an unrestricted padded representation.

### 6.3. Irregular exclusions

**Theorem 10.** Suppose the graph is strong, \(d=\delta^+\ge2,\ q\ge2d-1,\ a\le b\le q-d+1,\ \delta^-\ge d\), and \(d_u^+>d\) implies \(d_u^->d\). This includes Eulerian graphs with arbitrary maximum degree. In the symmetric game, or the directed game for \(a\ge2\), a single positive exceptional score must satisfy
\[
 qm-2(d-1)\le\kappa\le qm-2,\qquad m=d_v^+-d\ge1.             \tag{27}
\]
Neither canonical value \(q,q-1\) is possible.

First, in either orientation all radii through \(q-d+1\) have zero-loss growth and equality descends to all earlier radii. At a first deficiency or an equality immediately after surplus, \(b'=|L_j|<d,\ c=|L_{j-1}|\le2d-b'\). The previous ball has floor at least \(d-b'>0\), so private restoration to \(d\) has order at most
\(jd-b'+b'(2d-b')\le jd+d(d-1)\le qd\), contradicting Lemma 7. This also covers \(b'=0\).

Call degree-\(d\) rows low. They bind with \(d^-=d,\ |X_2^\pm|=2d\). Take a sink \(x\) of the acyclic \(O(u)\) for low \(u\). It is low and its exits are exactly the fresh second shell. Hence \(X_j(u)\subset O(u)\cup X_{j-1}(x)\) for all \(j\ge2\), by following the second step and then the remaining path. Iteration gives \(|X_j(u)|\le jd\) at every radius. The reverse argument works because indegree-\(d\) vertices are low.

There must be a low-to-high arc by (26) and strength. Choose a last high \(w\) in a topological ordering of \(O(u)\) at such a low \(u\). It cannot fit all its exits into the fresh \(d\) positions and hence enters a low \(t\in O(u)\). Via \(u\to w\to t\), both \(j\)-balls of \(w\) have at most \((j+1)d-1\) points for \(j=a,b\), since each longer ball at the appropriate low vertex also counts \(w\). Both strictly exceed \(jd\) by equality descent. This puts the score in (27) with \(m=d_w^+-d\), strictly positive, so \(w=v\). The residue lies between 2 and \(q-2\) when \(q\ge2d\), or between 1 and \(q-2\) otherwise.

There is a stronger middle exclusion at \(d=2,\ \delta^-\ge2\), even without the implication on high rows or exceptional uniqueness. Low rows have indegree two and forward second ball four by the preceding descent. Some low \(u\) enters a high \(w\). In \(O(u)=\{w,x\}\), the high row must enter \(x\), and \(O(w)=\{x\}\cup O(x)\), with \(x\) low. Thus some low row has its two successors also receiving from another common predecessor. For any such row \(x\), its successors \(y,z\) cannot satisfy \(y\to z\), since then the sink \(z\) is low but receives from \(x,y\) and the distinct other common predecessor. The same holds in reverse. Both successors must therefore be low with identical two exits. Each belongs to the same class, with the other as the second common predecessor. This nonempty exit-closed low class contradicts strength. Thus a strong middle weak core with \(\delta^-\ge2\) has \(\delta^+\ge3\).

### 6.4. Exact refutation of the reversed directed variant

For \(q=7,\ a=6,\ b=1\) take the 12 rows
\[
 123,\quad24,\quad345,\quad456,\quad57,\quad67,\quad7,\quad
 \{8\},\quad\{9\},\quad\{10\},\quad\{11\},\quad\{0\},
\]
where a digit string lists individual vertices. Except for the wrap, all steps increase the label. Reaching 7 from 0 takes at least three steps, and the return takes five, so this graph is free. It is strong by the spanning cycle. With
\[
 x=(49,23,16,10,37,7,8,44,50,49,49,49)^\top
\]
direct multiplication gives
\[
 (7A-H_6-A^\top)x=(1,3,3,6,3,3,1,3,2,1,1,1)^\top .
\]
Normalize by the sum. The verifier also establishes primeness and checks all other directed splits and all symmetric ones on this graph by exact duals. This failure is outside \(a\le b\). It refutes neither that ordered assertion nor Gate 5. It demonstrates the risk of identifying the two matrices in (23).


## 7. Two constructive weighted certificates

Put \(M=I+qA\) in this section. Weighted CH means \(\max_{x\in\Delta}\min_i(Mx)_i\le1\). A probability \(p\) with \(M^\top p\le\mathbf1\) proves this by pairing. Uniform \(x\) then gives \(1+q\delta^+\le n\). Positive equality means a pair of strictly positive probabilities satisfying \(Mx=M^\top p=\mathbf1\).

**The two tests.** Group vertices by one of the following integer labels. Both are computed before choosing a law.
\[
 \mathcal C_i=2(\overline G_q\mathbf1)_i+2(n-1),\qquad
 \mathcal B_i=q d_i^-+n-1-|X_{q-1}(i)|.                       \tag{28}
\]
The first measures the middle cut balance of §6. The second adds the entrance demand to the room left by a long forward ball. In particular
\(\mathcal B_i=(q+1)d_i^-+|\{j\ne i:j\notin X_{q-1}(i),\,j\not\to i\}|\)
by freeness. This uses the disjointness count underlying the reset argument and charges the full radius \(q-1\), where a pointwise zero-loss assumption would be unjustified.

For either grouping ask, for every probability \(x\), whether some label class \(S\) satisfies
\[
 q\sum_{i\in S}((Mx)_i-1)-\sum_{i\in S}(1-(Mx)_i)_+\le0.      \tag{29}
\]
This tests the scores after charging one additional copy of each deficit alongside \(q\) copies of every row. There is no tuning constant. In particular any strict primal for \(M-J\) violates (29).

**Theorem 11.** Each test constructs a dual by the following finite linear system:
\[
 p\in\Delta,\quad M^\top p\le\mathbf1,\quad
 q p_i\le(q+1)p_j\quad\text{whenever labels agree}.            \tag{30}
\]
The test is equivalent to feasibility. On a graph passing that test positive equality holds exactly when
\[
 x=M^{-1}\mathbf1>0,\qquad p=M^{-\top}\mathbf1>0,\qquad
 \mathbf1^\top x=1,\qquad p\text{ satisfies its label ratios}. \tag{31}
\]
All ratios between positive equalizer coordinates within a class are then strict.

Indeed (29)'s expression is the minimum of the linear scores against \(q\mathbf1_S+\mathbf1_T,\ T\subseteq S\), applied to \(Mx-\mathbf1\). Normalize each of these vectors to sum one, which preserves the sign test. Their convex hull consists precisely of the laws with the indicated ratios. On a class take \(\beta=\min_{i\in S}p_i/q\), so that \(p|_S=q\beta\mathbf1_S+z,\ 0\le z_i\le\beta\). If \(\beta>0\), write \(z/\beta\) as the mean indicator of independent coordinate choices. If zero the whole class vanishes. Summing these mixtures and normalizing proves the hull claim. Separating its image under \(M^\top\) from the closed lower orthant ending at \(\mathbf1\) if disjoint gives a nonnegative separating vector, normalizable to a probability violating (29). Conversely a feasible law proves (29) by averaging. For a direct rational construction enumerate full-rank binding subsystems and keep a feasible solution. A compact nonempty polytope has such a point since a direction preserving a maximal-rank set of tight constraints would otherwise lead to a new boundary and increase rank.

Now \(\det M\equiv1\bmod q\). At positive equality any feasible dual binds by pairing with positive \(x\), so must equal the one in (31). The two inverse sums agree by transposition. Conversely (31) supplies the pair. Clearing denominators by \(\det M\) makes every coordinate numerator of \(p\) congruent to 1 modulo \(q\), excluding \(q p_i=(q+1)p_j\). The tight powers with steps \(1,\ldots,d\) on \(qd+1\) vertices realize equality for both tests by the uniform laws.

### 7.1. Two families separating the tests

**Theorem 12.** At every \(q\ge2\) there are unbounded orders of strong prime two-sided irregular nonnormal free graphs passing each one of (28) strictly while failing the other even weakly, the uniform dual, and both existential tests F and G of [DATG 102, §8](../astra_datg102_uniftwinq_gbar_fredholm_strike15_allq/report.md).

Write \(g=q+1\) and let \(d\ge\max(16,10(q-1))\) be any multiple of \(q-1\). Use the following parameters.
 
| Intended failed test | \(q\ge3\), pair \((e,t)\) | \(q=2\), pair \((e,t)\) |
|---|---|---|
| \(\mathcal C\) | \((qd,1)\) | \((2d-1,2)\) |
| \(\mathcal B\) | \((qd/(q-1),1)\) | \((2d-2,3)\) |

Take a directed \(g\)-cycle of blocks \(U,V,S_2,\ldots,S_q\). Inside \(U,V\) put powers of orders \(m=qd+1,\ N=qe+1\) and respective step bounds \(d,e\). The \(S_i\) are singletons. Use complete forward consecutive joins, deleting just the arcs from the first \(t\) labels of \(U\) to one vertex \(v\in V\). Denote these tails by \(E\).

Mixed returns need at least \(g\) crossings. Internal returns need at least \(g\) steps by displacement. The graphs are strong by internal strength and nonempty joins. The ordinary \(U\)-vertices have indegree \(d+1\), outdegree \(d+N\), witnessing nonnormality on the diagonal of \(AA^\top-A^\top A\). The missing incidences give both irregularities. Each internal power is prime. In a proper nonsingleton module pick the first member \(a\) after a nonmember. All members lie within the \(d\) consecutive positions beginning there, since its predecessor must enter all. For the last member \(b\), the exterior target \(b+d\) distinguishes \(b,a\) (with \(e\) in the second block). The entire block is distinguished by the deleted incidence. If a module meets several but not all blocks, an exterior predecessor from a disjoint preceding block enters some member but no member in a different block. If it meets all blocks, any outside vertex would have to be anticomplete to the module in both directions, by looking at preceding and succeeding blocks. This contradicts strength.

For labels, every reach of radius at least two is unchanged by the deletion. A missing arc can be bypassed through a predecessor of \(v\) internal to \(V\). For two or more crossings, at least one endpoint of the defective interface is intermediate and can be chosen to avoid a hole. No short walk returns to its own block after leaving. In the restored graph the middle mask is \(J-I\), since forward and backward complementary radii cover the other blocks and cover the internal tight power except the root. Likewise \(X_{q-1}\) misses exactly the immediate predecessors among other vertices. Put \(r=2[q=2]+[q=3]\). These observations give the complete table.

| Vertex | \(\mathcal C\) | \(\mathcal B\) |
|---|---:|---:|
| \(i\in U\) | \(2q(d+N)-(2q-r)[i\in E]\) | \(g(d+1)+[q=2][i\in E]\) |
| \(i\in V\) | \(2q(e+1)+rt[i=v]\) | \(g(e+m)-qt[i=v]\) |
| \(S_i\) | \(2q(m[i=q]+[i\ne q])\) | \(g(N[i=2]+[i\ne2])\) |

In particular the \(q=2\) long forward ball is itself the exit set, accounting for the extra unit at the deleted tails. For \(q\ge3\) the \(U\)-values of \(\mathcal C\) are strictly largest. For \(\mathcal B\) they lie strictly between the small singleton value and both \(V\) and the first singleton. The only cross-size ties are \(e+1=m\) for \(\mathcal C\) or \(e+m=N\) for \(\mathcal B\), since nonzero exceptional offsets are excluded by divisibility. For \(q=2\) the ordinary \(V\), exceptional \(v\), singleton triples of \(\mathcal C/4\) are \((2d,2d+1,2d+1)\) and \((2d-1,2d+1/2,2d+1)\) respectively. Those of \(\mathcal B\) are \((12d,12d-4,12d-3)\) and \((12d-3,12d-9,12d-9)\). Again \(U\) is separated from all three.

Give mass \(1/g\) to each block, uniform within, obtaining \(p\). For the passing label every class has constant mass per vertex. In the restored graph with matrix \(\widehat M\) the same law equalizes both sides, by the internal tight powers and the consecutive joins. In the deleted graph all columns still bind except \(v\), which is strictly slack. For a strict certificate add
\[
 \epsilon\,\widehat M^{-\top}(e_v-p_v\mathbf1)
\]
to \(p\). This preserves total mass by the restored primal equalizer. All columns except \(v\) decrease by \(\epsilon p_v\), and for sufficiently small positive rational \(\epsilon\) all ratios and positivity persist, as does the slack at \(v\). Halving from 1 until feasible constructs such an \(\epsilon\).

For failure, let \(X_i\) denote the block masses of **any** feasible weighted dual, indexed cyclically from 0. Averaging columns in block \(i\) gives \(\sigma_i=1-qX_{i-1}-X_i\ge0\) except \(\sigma_1\ge-q/N\). Their sum is zero. Applying the maximum norm to \(q(X_{i-1}-1/g)=-(X_i-1/g)-\sigma_i\) gives
\(|X_i-1/g|\le q/((q-1)N)\le2/N\).
Any \(w\in V\) has an internal successor different from \(v\). Its column requires \(q(X_0+p_w)\le1\), so \(p_w\le1/(gq)+2/N\). A tie with a singleton requires \(p_w\ge(q/g)(1/g-2/N)\), strictly larger since \(N>20g\). This proves the failed label claim against all laws.

### 7.2. Excluding F, the uniform dual and G

F would give a probability \(p\), \(\ell=\max p_i,\ z=(1-\ell)/q\), with every incoming mass at most \(z\). Since every row has an exit, \(\ell\le z\). A nonexceptional \(V\)-column and \(S_2\) give \(X_0,X_1\le z\), yet \(X_0+X_1\ge1-(q-1)\ell=2z+(q-2)(z-\ell)\ge2z\). Thus both equal \(z\), leaving no room for any internal predecessors of nonexceptional \(V\)-columns. They exhaust \(V\), impossible. Uniform success implies F.

G requires at least a strictly positive skew-balanced law \((A-A^\top)p=0\). Write \(h=p(E)\), and let \(K_U,K_V\) be the internal adjacency differences. Then
\[
 K_U p_U=(X_q-X_1)\mathbf1+p_v\mathbf1_E,\qquad
 K_V p_V=(X_0-X_2)\mathbf1-h e_v .
\]
Sum the entries and pair with the internal laws, using zero column sums and skew-symmetry. This yields \(X_q-X_1=-tp_v/m,\ X_0-X_2=h/N,\ h=tX_0/m,\ p_v=X_1/N\). The singleton equations give \(X_{i-1}=X_{i+1}\) for \(2\le i\le q\) cyclically. Odd \(q\) forces \(X_q=X_1\), impossible. Even \(q\) gives \(X_0=X_1\).

Let \((Sz)_j=z_{j+1}\) cyclically on \(V\) and \(T=S^{-e}\), a full cycle with \(T^q=S\). Telescoping gives
\[
 (I-S)K_V=I+S-S^{e+1}-S^{-e}=(I-T)(I-T^{q-1}).
\]
Cancel \(I-T\) on the zero-sum subspace to obtain
\[
 (I-T^{q-1})p_V=-h\left(\sum_{i=0}^{q-1}T^i e_v-\tfrac qN\mathbf1\right).
\]
At \(e_w=T^{q-1}e_v\), positivity gives \(p_v>h(1-q/N)\). Consequently \(m>t(N-q)\), contradicting \(e\ge d+1\). This finishes both separations. \(\square\)

## 8. Verification and limitations

The accompanying **verify_astra_datg113.py** contains all proof data, integer graph generators and rational calculations. Run from the workspace root with assertions enabled.

~~~bash
OMP_NUM_THREADS=1 /usr/bin/time -v /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg113_gates5_6_7_schur_traces_gbar_and_ssg_strike25_allq/verify_astra_datg113.py
~~~

The sign certificates and the induction bridge in §§1–5 are finite parts of universal proofs. The following additional checks are controls and searches.

* **soft** tests 1,095 active scalar comparisons, including nonuniform laws and fractional entries. It checks (2) on a subcollection, both Schur energy identities on rational real Schur blocks and all trace expansions through seven. **sparse** checks 54 prime examples and 627 legal Hamiltonian swaps aimed at lowering (11). No tested swap improved the starting margin. This is limited evidence about the sparse region.
* **controls5** exhausts the \(3^{10}\) labelled orientations with possible nonedges on five sites, selecting 348 strong free graph/cutoff pairs at 3 and 4. It also tests 42 larger cyclic graphs with deleted steps and greedy arc insertion. The 1,416 game checks include three positive directed cases at \((7,6),(8,7),(9,8)\) in the order (cutoff, forward radius). The compact additional witness in §6.4 is checked separately. No symmetric failure or failure with shorter forward radius was found. For a game matrix \(L'\) scaled by two, the verifier takes \(t>\max L'_{ij}\) and maximizes \(\sum x_i\) subject to \((tJ-L')x\le\mathbf1,\ x\ge0\) by integer tableau pivots. A value above \(1/t\) yields a strict primal by scaling. Otherwise the returned nonnegative dual is checked by multiplication. Only those direct sign checks are needed as evidence.
* **subset_checks** checks integer endpoint exclusions for 1,993 pairs through \(k=80\), plus scalar controls for the asymptotic argument. **separations** independently builds both families at \(q=2,3,4\) and checks reach, strong connectivity, primeness, labels, dual loads, degree failures and the cyclic factorization. The six orders are 97, 95, 244, 154, 605 and 285. **strict_labels** constructs the perturbed law and directly verifies every strict ratio and incoming bound using integers. It computes the zero-sum correction in the large block by a cyclic recurrence and checks that solution in the original equations. Primeness is checked by closing pairs under exterior distinguishers. A set containing a previously certified generating pair also generates the full graph.

The final timed run exited with status 0 in **14.74 seconds**, with **89,640 KiB** peak resident memory, no warnings under **-W error** and no local bytecode cache. The replay uses no floating-point arithmetic, external solver, network or auxiliary input. The finite searches do not decide the remaining universal statements.

