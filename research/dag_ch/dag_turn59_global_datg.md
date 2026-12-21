# Turn 59 · Local cubic stability and a spectral obstruction to triangle freedom

**OPEN · Main question.** I do not prove unrestricted CH(3) or the unrestricted sharp cubic. This paper concerns only \(1/3<a<3/8\). All the results below allow an indefinite gap operator. Each status label governs the argument that follows it.

**PROVED · Main results.** Write \(h=3a-1\). In any circle ordering, distance at most \(h^4/(5120\cdot16^3)\) in \(L^1\) from the width-\(a\) interval suffices for the **sharp** cubic. Distance below \(2(1-\sqrt{2/3})h\) suffices for **strict positivity**. In every ordering both circular mixed traces are at least \(h^2/2\). The second of these inequalities closes the mixed-term question of [Turn 58 §7.2](dag_turn58_global_datg.md).

**PROVED · Spectral results.** A five-site sum of squares excludes the surviving \(100/299\) spectrum of Turn 58. In fact, even after deleting any one conjugate pair, a triangle-free ordinary input would need normalized squared imaginary parts summing to more than \(1/1000\). A quantitative phase bound, an exact second-harmonic identity and a joint scalar optimization describe which information is lost in going to the eigenvalues alone.

**BARRIER.** A radius growing faster than \(h\) in the sense \(\epsilon(h)/h\to\infty\) would imply unrestricted closure of the corresponding assertion. A new two-pair list survives the scalar tests specified in §8. No matrix realization is claimed.

## 1. PROVED · Setup and the two different local questions

Work with a probability law \(x\), positive on its finite support, or on the unit circle with Lebesgue measure. Write \(0\le C,\ C+C^T\le J\), with \(J\) the all-ones kernel. Products integrate with respect to the law, so on atoms the operator matrix is \(M=C\operatorname{diag}x\). Traces \(T_j\) are cyclic integrals. Put
\[
 a=\min C\mathbf1,\qquad g=1-2a=a-h,\qquad G=J-C-C^T,\qquad D=2T_3-h^2.
\]
Use essential infima on general spaces. Reducing rows proportionately to score \(a\) only decreases the triangle trace. We work after that reduction. For the distance assertions it suffices to have the indicated distance **after** reduction. A distance bound before trimming can be used with a factor of two, since the removed mass is at most the original distance to a kernel of constant score \(a\). Splitting atoms into identical copies preserves all integrals.

An ordering means a uniform circle coordinate, obtained after splitting atoms if necessary. Write \(B(x,y)=1_{\{0<(y-x)\bmod1<a\}}\) in those coordinates and \(E=C-B\). The coordinate need not be injective. In §2 one can condition each profile on the coordinate, since this preserves the capacity constraint, the bilinear integral against \(B\), and the distances to binary reference profiles. As an operator, this pullback of \(B\) acts by circle convolution on functions of the coordinate and by zero on their orthogonal complement. The reverse two-step price on distance \(d\) is
\[
 k(d)=\begin{cases}(d-g)_+&0\le d\le1-a,\\1-d&1-a\le d\le1.\end{cases}
\]
Integrating over \(0<d<a\) gives \(T_3(B)=h^2/2\). Cyclicity gives the exact expansion
\[
 D=6\operatorname{tr}(B^2E)+6\operatorname{tr}(BE^2)+2\operatorname{tr}(E^3).       \tag{1}
\]
In particular \(U=\operatorname{tr}(CB^2)\ge h^2/2\). Subtract \(h\) per arc. On a forward pair of distance below \(a\), the forward price is at most both \(h\) and the reverse price. On a gap both prices are at least \(h\). Thus \(B\) minimizes the shifted price separately on each pair, and the total shift is fixed.

**KILLED · Linear coercivity in the edit distance.** Replace the interval of steps \((a-s,a)\) by \((a,a+s)\), with \(0<s<\min(h,1/2-a)\). The distance is \(2s\), whereas \(\operatorname{tr}(B^2E)=s^2\). The angular payoff also vanishes at this boundary when its cutoff is matched to \(a\). Its loss on this edit is of order \(s^2\). Even reordering an unchanged kernel can create a nonzero distance in a fixed ordering. Positivity of the first variation alone does not control (1).

**PROVED · A linear radius for direct positivity.** Set \(\delta=\|E\|_1\). Deleted interval mass is \(\delta/2\). On each old cyclic triple its lost product is bounded by the sum of the three deletion rates. The largest integral of \(k\) on deleted mass \(m=\min(\delta/2,h)\) is \(hm-m^2/2\), by filling the highest prices first. Thus
\[
 T_3(C)\ge h^2/2-3(hm-m^2/2)>0
     \quad\text{if}\quad \delta<2(1-\sqrt{2/3})h.                 \tag{2}
\]
We next prove the sharp sign, which requires control even for edits concentrated on exceptional vertices.

## 2. PROVED · An exact one-vertex inequality for the interval

Let \(r,s\ge0,\ r+s\le1,\ \int r=a\). Interpret these as exits and entrances at a new vertex. Write \(b=\int s\) and \(rBs=\iint r(x)B(x,y)s(y)\). Then
\[
 \boxed{\quad J_B(r,s)=2rBs-2hb+h(a+g)\ge0.\quad}                \tag{3}
\]
There is also a quantitative conclusion. For \(0<\tau\le h/16\), if
\[
 J_B(r,s)<h\tau^2/256,
\]
then for some \(z\) the sum of the two \(L^1\) distances to \(B(z,\cdot), B(\cdot,z)\) is at most \(\tau\).

### 2.1. PROVED · Occupation of intermediate prices

Put \(p(y)=\int_{y-a}^y r(x)\,dx,\ w=1-r,\ M_0=\max p,\ m_0=\min p\). In this paragraph abbreviate them to \(M,m\). We have \(0\le m\le M\le a\). For every continuous nonnegative \(F\),
\[
 \int w F(p)\ge \int_m^M F(t)\,dt,\qquad
 \int wp=a^2-\int rp\ge a^2/2.                                 \tag{4}
\]
Indeed \(-p'=r(y-a)-r(y)\le w(y)\). Integrate from a maximum forward to a minimum using an antiderivative of \(F\). The second inequality follows from pair capacity on two independent exits. These statements apply also to fractional profiles.

Let \(H=\int w\min(p,h)\) and
\[
 V=\int [(h-p)_+(w-s)+(p-h)_+s].
\]
Then \(J_B=2(H-ah+h^2/2)+2V\), since \(2a-h=1-a\). If \(m<h<M\), subtract from \(\min(t,h)\) its secant on \([m,M]\). The secant has slope \((h-m)/(M-m)\) and intercept \(m(M-h)/(M-m)\). Apply (4) to its nonnegative remainder, a tent of area \((h-m)(M-h)/2\). This gives
\[
 J_B-2V\ge
 \frac{(h-m)(a-M)^2+m(M-h)(2g+m)}{M-m}.                        \tag{5}
\]
If \(M\le h\), the bound is \(g^2\) by (4). If \(m\ge h\), it is \(2hg+h^2\). All are nonnegative.

In fact \(J_B\ge h(a-M)^2+2V\). For \(m<h/2\) in (5) the first coefficient is at least \(h/(2a)\). For \(m\ge h/2\), the second value in the convex combination is \(m(2g+m)\ge hg\ge h(a-M)^2\). The two exterior cases follow from \(a<3/8,\ g>1/4\).

### 2.2. PROVED · Locating the two profiles

Write \(d=a-M\) and take the maximizing window \(r_0=1_{(z,z+a)}\). Then \(\|r-r_0\|_1=2d\), and the window prices differ uniformly by at most \(d\), since positive and negative discrepancies each have mass \(d\). Off that window the ideal price \(p_0\) falls linearly from \(a\) to zero and stays zero. There the set \(p_0<h\) is exactly \(s_0=1_{(z-a,z)}\), up to endpoints.

For \(\eta>0,\ d+\eta<h\), the part off the window with \(|p_0-h|\le d+\eta\) has measure at most \(2(d+\eta)\). Elsewhere off the window the wrong choice relative to the available capacity \(w\) costs at least \(\eta\) per unit in \(V\). The missing capacity there is at most \(d\), and at most \(d\) entrance mass lies inside the window. Hence
\[
 \|r-r_0\|_1+\|s-s_0\|_1\le 6d+2\eta+V/\eta .
\]
Under the small-cost hypothesis of §2 we have \(d<\tau/16\), \(V<h\tau^2/512\). Taking \(\eta=\tau/16\) proves the assertion. In particular zero cost forces a circular copy.

### 2.3. KILLED · The second circular insertion term as a source of descent

Apply (3) to \(r=C(u,\cdot),\ s=C(\cdot,u)\) and average over \(u\). Since the average entrance mass is \(a\), this proves
\[
 \boxed{\quad \operatorname{tr}(C^2 B)\ge h^2/2
                  \quad\text{in every ordering}.\quad}          \tag{6}
\]
Together with §1, this puts both mixed terms above \(T_3(C)\) at a negative input. The entirely new term is also above it. In [Turn 57 §6.3](dag_turn57_global_datg.md) all three coefficients of the cubic odds test are then positive. No insertion mass with these circular profiles and this circular interior gives descent. Equivalently the triangle integral of \((1-v)C+vB\) is at least \((1-v)^3T_3(C)+(1-(1-v)^3)h^2/2\).

## 3. PROVED · Sharp local stability in unrestricted \(L^1\)

**Theorem.** With arbitrary column scores and no pointwise error hypothesis,
\[
 \boxed{\quad \|C-B\|_1\le\epsilon_0(a)=\frac{h^4}{5120\cdot16^3}
                 \quad\Longrightarrow\quad 2T_3(C)\ge h^2.\quad} \tag{7}
\]
The radius is a sufficient one. The proof works in any circle ordering.

Use the identity from [Turn 53 §1](dag_turn53_global_datg.md)
\[
 D=3\iiint G_{ij}C_{ik}C_{jk}-\iiint G_{ij}G_{jk}G_{ki}.          \tag{8}
\]
For a direct check let \(v=C^*\mathbf1\) and \(p_0=\operatorname{tr}(C^2 C^*)\). The first integral without the factor three is \(\|v\|^2-2p_0\). Expansion of the last integral gives \(1-6a+3(3a^2+\|v\|^2)-2T_3-6p_0\). This proves (8) and reorganizes the entire cubic in (1), including both nonlinear terms.

Set \(\tau=h/16\). Call a vertex typical if its summed row and column errors against its own circular position are at most \(\tau\). The atypical mass is at most \(e=2\delta/\tau\). A vertex is good if it is within the same tolerance of the two profiles at **some** position. The remaining bad set has mass \(b\le e\). The best-position distance is measurable since the profiles are continuous in \(L^1\) as the position varies. For the pair estimates it suffices to take minimizing positions for the two vertices in question. There is no need for their joint distribution to be uniform.

**All three vertices good.** Write \(Y_{ij}^+\) and \(t_{ij}^+\) for the common exits and common gaps integrated over the good set only. For good \(i,j\) whose representative positions are at shorter circular distance \(d\le1/3\),
\[
 Y_{ij}^+\ge a-d-2\tau-b,\qquad
 t_{ij}^+\le (g-d)_++2\tau .
\]
These are the intersection lengths of two translated exit intervals or two translated gap intervals, with their two profile errors. Each gap row has error at most the sum of the two directional errors. Removing bad integration sites costs at most \(b\) on the lower side. Thus \(Y_{ij}^+\ge t_{ij}^+\), since \(a-d-(g-d)_+\ge h/3\) and \(4\tau+b\le h/3\) under (7). Among any three positions at least one pair has shorter distance at most \(1/3\). In particular each good triple has at least one pair in the measurable set \(L=\{(i,j):Y_{ij}^+\ge t_{ij}^+\}\), regardless of how ties are resolved. On the good set we therefore have
\[
 \iiint G_{ij}G_{jk}G_{ki}\le 3\iint_L G_{ij}t_{ij}^+
 \le 3\iint G_{ij}Y_{ij}^+ .
\]
This proves the good-only contribution to (8) is nonnegative.

**Exactly one bad vertex.** At such a vertex write \(r,s\) for its two actual profiles and \(t=1-r-s\). For fixed bad vertex the contribution divided by three, integrated in the other two good vertices, has integrand
\[
       2t_i C_{ij}r_j+s_i G_{ij}s_j-t_iG_{ij}t_j.
\]
This counts both placements as a gap endpoint and the placement as common exit. Replace the good-good kernel by \(B\) and its gap by \(G_B\), at a cost of at most \(6\delta\), since \(\|G-G_B\|_1\le2\delta\). Extending the remaining integration to all pairs can add at most \(6b\) in positive terms. Over all pairs the resulting expression is exactly
\[
 2tBr+sG_Bs-tG_Bt=2rBs-2h\int s+h(a+g)=J_B(r,s).
\]
Expand \(t=1-r-s\) and use both constant marginals of \(B\). Since the vertex is bad, §2 gives a lower bound \(h\tau^2/256\) on this expression.

**At least two bad vertices.** The negative product in (8) loses at most \(3b^2\). Combining all parts yields
\[
 D\ge 3b\left[h\tau^2/256-6\delta-7b\right]\ge0.
\]
Indeed \(6\delta+7b\le20\delta/\tau\), and (7) is \(\delta\le h\tau^3/5120\). This completes the proof.

### 3.1. PROVED · Why a uniform radius would already close the problem

For either assertion separately, a theorem on a neighborhood with \(\epsilon(h)/h\to\infty\) at zero implies its unrestricted version throughout the target band. Take any putative violation with fixed \(h>0\) and place a rescaled identical copy in each of \(n=3k+1\) successive equal cells, sending completely to the next \(k\) cells. The new score is \((k+a)/n\), so the excess is \(h/n\). A returning triple cannot change cells, as its total cell increment would lie between 1 and \(3k<n\). Thus the new trace and sharp defect are the old ones divided by \(n^2\). In the natural order each row differs from the new circular interval only within the home cell and the possible terminal boundary cell, for distance at most \(2/n\). Such violations would enter the proposed neighborhood. Conversely a global proof of course gives every radius. If indefiniteness is required, any sharp violation has it by [Turn 57 §3.3](dag_turn57_global_datg.md).

**OPEN.** The reduction supplies no upper bound on a true stability radius. It neither produces a violation nor determines the optimal radius. In particular (2) and (7) answer different questions.

## 4. PROVED · Quantitative phase control and the compulsory second harmonic

Let \(z=r e^{2\pi i\theta}\) be centered and of unit \(L^2(x)\) norm. Choose the conjugation so \(\langle z,Cz\rangle=c+i y\) has \(y\ge0\). This applies to every Schur vector of the compression off constants. Angles here are in turns. For \(1/3\le u\le3/8\), put
\[
 p=\cot(\pi u),\quad f(t)=\sin(2\pi t)+p(\cos(2\pi t)-1),
 \quad F=f_+,\quad A=1/\pi-pu.
\]
Then \(f\) is positive precisely on \((0,u)\). Let \(b=\int r,\ m_k=\int r e^{2\pi i k\theta}\), \(t=\theta_j-\theta_i\bmod1\), and \(B_\theta=1_{0<t<u}\). Define
\[
 \Delta_u=\iint r_i r_j |f(t)|\,|C_{ij}-B_\theta(i,j)|,\qquad
 H=\sum_{k\ge2}|m_k|^2/k^2,\qquad
 W_u=1-b^2+H+\Delta_u.
\]
The exact price is a **weighted** distance. By the boundary edit in §1 it cannot be replaced by an unweighted distance with two-sided constant factors. With \(f_k=2\int_0^u f(t)\cos(2\pi k t)\,dt\), the identity is
\[
 y+pc=p\langle r,Cr\rangle+A b^2+
                         \sum_{k\ge2} f_k|m_k|^2-\Delta_u .       \tag{9}
\]
This convention counts the two conjugate harmonics together. It agrees with the coefficients of Turn 58 §2.2. Indeed \(C f=F-|f|\,|C-B_\theta|\) pointwise, and \(m_1=0\). Integration by parts gives
\[
 \pi(1-k^2) f_k=1+\cos(2\pi ku)-(p/k)\sin(2\pi ku).
\]
At \(u=1/3\) the numerator is at least \(3/8\) for \(k\ge2\), by the three residue classes. Thus
\[
 W_{1/3}\le9\big[A+p\langle r,Cr\rangle-y-pc\big].              \tag{10}
\]
Here \(A>1/9\). At a variable cutoff we retain \(H\) explicitly. Nonpositivity of all the Fourier coefficients is not assumed there.

### 4.1. PROVED · An explicit distance estimate

Arrange the space in phase order with a suitable cut and split ties by any nonatomic refinement. Equivalently assign each phase its cumulative rank, uniform over its jump interval when the phase has positive mass. In that order
\[
                       \|C-B_u\|_1\le80\sqrt{W_u}.              \tag{11}
\]
Here \(B_u\) uses **uniform rank** distances. To prove this let \(\mu\) be the unweighted phase law. Its nonzero Fourier coefficients differ from the weighted ones by at most \(\|1-r\|_1\le\sqrt{2(1-b^2)}\). The periodic primitive of \(\mu-dt\), centered by subtracting its mean, has squared norm \(\sum_{k\ge1}|\widehat\mu(k)|^2/(2\pi^2 k^2)\). This is Parseval applied to the cumulative discrepancy, whose distributional derivative is \(\mu-dt\). By the triangle inequality its norm is at most \((\sqrt H+\pi\sqrt{(1-b^2)/3})/(\sqrt2\pi)\le\sqrt{W_u}\). Choose a nonatomic cut where its absolute value is at most this norm. The new cumulative discrepancy has \(L^1\) norm at most twice the norm. For sorted phases the integral of the absolute displacement \(e_i\) between phase and uniform rank equals the area between the distribution function and the diagonal, by integrating the crossing indicators. Hence \(\int e_i\le2\sqrt{W_u}\).

Let \(d\) be the distance of the rank difference to \(\{0,u\}\) on the circle. Pairs with \(d\le\eta\) have mass at most \(4\eta\). Pairs with \(d\le4e_i\) or \(d\le4e_j\) have combined mass at most \(32\int e\). On all other pairs membership in the interval agrees, and the phase difference has boundary distance at least \(d/2\). We used here that
\[
 |f(t)|=2|\sin(\pi t)\sin(\pi(u-t))|/\sin(\pi u)
                  \ge \operatorname{dist}(t,\{0,u\}).
\]
For the short arc use \(\sin(\pi x)\ge2x\) for \(x\le1/2\) and the larger of the two lengths is at least \(u/2\). On the other arc its larger length lies between \(5/16\) and \(2/3\). Thus the remaining weighted discrepancy is at most \(2\Delta_u/\eta\). Dropping the amplitude weight costs at most \(2\sqrt{2W_u}\) by Cauchy. Taking \(\eta=\sqrt{W_u}\) proves (11), with the zero case by a limit.

**PROVED · Consequences.** If \(W_a\le(\epsilon_0(a)/80)^2\), the sharp cubic follows. If \(80\sqrt{W_a}<2(1-\sqrt{2/3})h\), then \(T_3>0\). More generally use \(80\sqrt{W_u}+|u-a|\) in either comparison. In particular a zero-trace input requires
\[
  A+p\langle r,Cr\rangle-y-pc\ge
       \left(\frac{2(1-\sqrt{2/3})-1/3}{240}\right)^2 h^2
                   \qquad(u=1/3).                              \tag{12}
\]
The small positive numerator matters. One cannot simply use width \(1/3\) in place of width \(a\) in (7). Nor can one replace \(\langle r,Cr\rangle\) by \(a\) with arbitrary columns. If \(\sigma^2=\operatorname{Var}(G\mathbf1)\), Turn 58 (4) gives \(\langle r,Cr\rangle\le ab^2+\sigma b\sqrt{1-b^2}+\frac12\sqrt{g-g^2}(1-b^2)\). This states the variance price explicitly.

### 4.2. PROVED · A second-harmonic constraint without division by a small price

Set \(w=e^{2\pi i u},\ z_2=r e^{4\pi i\theta}\), and \(Q=e^{2\pi i t}\). The identity
\[
 Q^2-(1+w)Q+w=2\sin(\pi u)e^{\pi i u} Q f(t)
\]
has exactly the two boundary zeros. Consequently, with \(K(t)=e^{2\pi i t}F(t)\),
\[
 \left|\langle z_2,Cz_2\rangle-(1+w)(c+i y)+w\langle r,Cr\rangle
 -2\sin(\pi u)e^{\pi i u}\sum_{k\in\mathbb Z}\widehat K(k)|m_k|^2\right|
 \le 2\sin(\pi u)\Delta_u .                                    \tag{13}
\]
The sum includes \(m_0=b\). This follows by integrating the polynomial and replacing \(Cf\) by \(F\). The Fourier series converges absolutely since the periodic function is continuous and piecewise smooth with derivative of bounded variation. The error is linear in the actual weighted slack.

In a finite full Schur basis starting with the constant vector, let \(q_j\) be the squared projections of \(z_2\), and let \(\lambda_j\) be the diagonal, starting with \(a\). The same leftmost Rayleigh quotient in (13) obeys
\[
 \left|\langle z_2,Cz_2\rangle-\sum_j q_j\lambda_j\right|^2
 \le \left(\iint C^2_{ij}-\sum_j|\lambda_j|^2\right)
                          (1-\sum_j q_j^2)/2.                    \tag{14}
\]
Here \(C^2_{ij}\) in the integral means the square of the entry. Cauchy on the strictly upper triangular part proves the formula. In particular \(q_0=|m_2|^2\), and the squared projection on \(z\), when it is a Schur vector, is at most \(1-b^2\), by subtracting \(br\) from \(r^2\) using centering. Nonnormality has a quantified cost. It would be incorrect to identify this second harmonic with an eigenvector in general.

There is also a direct eigenvalue consequence when (11) is small. Put \(\mu_j=\int_0^u e^{2\pi i jt}dt\). For a nonzero isolated \(\mu_j\) of the interval, let \(d_j\) be its distance to the rest of the distinct spectrum including zero. If \(\sqrt{80}\,W_u^{1/4}<d_j/2\), the disk of radius \(d_j/2\) around it contains the same algebraic multiplicity for \(C\). Indeed the operator distance is at most the Hilbert–Schmidt distance, at most the square root of (11). The interval is diagonal in the Fourier basis. The Neumann resolvent test on the disk boundary works throughout the straight interpolation, so the contour projection has constant finite rank. This conclusion applies to the second harmonic as well as the first.

## 5. PROVED · Exact optimization of the scalar phase and Parseval relaxation

This section specifies precisely which maximum is evaluated. The full realizability problem also includes the common entry matrix in (13)–(14). We do not identify it with the scalar relaxation.

Normalize the eigenvalues by \(a\), put \(B_*=1/a\), and in this section abbreviate \(B_*\) to \(B\). Write \(c_i+i y_i\) for nonprincipal normalized eigenvalues. In the weighted function convention orthonormality gives \(\sum_i |z_i(v)|^2\le 1/x_v-1\) for centered Schur vectors. In Euclidean coordinates the right side is \(1-x_v\). The exact budgets, before normalization, are
\[
 \begin{split}
 \|PCP\|_F^2&=a-a^2-\sigma^2-\iint C_{ij}(1-C_{ij}),\\
 \|PGP\|_F^2&=g-g^2-2\sigma^2-\iint G_{ij}(1-G_{ij}),\\
 4a^2\sum c_i^2&\le\|PGP\|_F^2,
 \end{split}                                                    \tag{15}
\]
where \(P\) projects off constants. These follow by removing the constant blocks and taking the diagonal of the Hermitian part. An extra subtraction of \(g^2/4\) in the first line is false even for binary equal-column kernels, when the first equality gives \(a-a^2\).

Put \(r=(B-2)/4,\ Y=B/4,\ R=\sum c_i^2,\ s=2r-R\).

### 5.1. PROVED · Joint second-harmonic and column budgets

Use a full Schur basis starting at the constant. Write \(N\) for the strictly upper triangular part in **original** units and \(N'\) for its restriction off the constant. In this basis the compressed gap has diagonal \(-2ac_i\) and off-diagonal part \(-N'-(N')^*\). The constant row of \(N\) has squared norm \(\sigma^2\). Consequently (15) gives the exact identity
\[
 \|N\|_F^2=\sigma^2+\|N'\|_F^2
       =2a^2s-\tfrac12\iint G_{ij}(1-G_{ij}).                 \tag{15a}
\]
In particular a phase estimate using all of \(2a^2s\) for column variance leaves zero off-diagonal freedom in the compression.

Here is a simultaneous version of (14). For any family of second harmonics from §4.2 let \(\alpha_{it}\) be the coordinates of harmonic \(i\) in this one basis. Define \(L_{i,kt}=\overline{\alpha_{ik}}\alpha_{it}\) for \(k<t\), and split its columns into \(L_0\) for \(k=0\) and \(L_+\) for \(k>0\). Let \(e_i\) be the complex expression inside the absolute value of (13) with its first Rayleigh quotient replaced by \(\sum_t|\alpha_{it}|^2\lambda_t\). Set \(\rho_i=2\sin(\pi u_i)\Delta_{u_i}\) for that vector. For every complex vector \(\xi\),
\[
 |\xi^*e|\le\sum_i|\xi_i|\rho_i+
    \sigma\|L_0^*\xi\|_2+
    \sqrt{2a^2s-\tfrac12\iint G_{ij}(1-G_{ij})-\sigma^2}\,
                  \|L_+^*\xi\|_2 .                            \tag{15b}
\]
Indeed the missing Rayleigh terms form the vector \(L\,\mathrm{vec}(N)\) on strictly upper entries. Apply (13) and Cauchy separately to the two column groups. The same \(\sigma\) occurs in the phase lines for every vector. This retains cross terms between harmonics even when they are far from orthogonal.

### 5.2. PROVED · A one-variable formula for the scalar relaxation

Consider arbitrary conjugation-closed lists satisfying
\[
 R\le2r,\quad \sum y_i^2\le1+R,\quad
 \sum(c_i^2+y_i^2)\le B-1,\quad |c_i+i y_i|\le1,
\]
and all scalar lines of Turn 58 (5) in normalized form
\[
 |y_i|+p_m c_i\le\lambda_{\max}
 \begin{pmatrix}A_m&p_m\sqrt{2s}/2\\p_m\sqrt{2s}/2&p_m\sqrt{2r}\end{pmatrix},
 \quad p_m=\tan(\pi/(2m)),\quad A_m=B/\pi+p_m(1-B/2+B/(2m)).
                                                                    \tag{16}
\]
Here \(m\) runs over all integers at least two. The second budget follows from nonnegative second trace. These are simultaneous restrictions. We keep the pairwise and higher moment restrictions separate.

**Exact maximum.** Let
\[
 d(c)=\sqrt{r-c^2},\quad t(c)=\min_{m=3,4}(A_m-p_m c)^2.
\]
Then the exact maximum of \(3\sum_{c_i>0} c_i y_i^2\) for this relaxation is
\[
 \boxed{\quad 6\max_{\sqrt{r/2}\le c\le\sqrt r}
       \left[c\,t(c)+d(c)(Y-t(c))\right].\quad}                 \tag{17}
\]
This is a one-variable exact evaluation rule. It only needs the two endpoints, the line crossing and the stationary points on each smooth piece. For the latter solve
\(d[t+(c-d)t']-c(Y-t)=0\), retaining roots of the unsquared equation on that piece. For unnormalized traces multiply by \(a^3\).

**Proof.** Use one representative per nonreal pair. A largest positive real part \(c\) among them below \(\sqrt{r/2}\) gives at most \(6Y\sqrt{r/2}\), already attained at the left endpoint. Otherwise every other such real part is at most \(d'=\sqrt{r-s/2-c^2}\), and their total imaginary-square budget including the first is at most \(Y-s/2\). A list without a positive pair costs zero.

We record the elementary bounds used below. On the indicated interval the minimum of \(A_m-p_m c\) over all slopes occurs at 3 or 4. The line at 2 exceeds that at 3 by \((1-p_3)(1-c)-B(1/4-p_3/3)>0\). The line at 5 exceeds that at 4 by \((p_4-p_5)(B/2-1+c)-B(p_4/8-p_5/10)>0\). The latter increases with \(B\) at fixed \(c\) and is positive already at \(B=8/3,c=.288\). Convexity in \(p\) of
\[
         B(1+p\arctan p)/\pi+p(1-B/2-c)
\]
then disposes of all smaller slopes. Further,
\[
  t>.62^2,\qquad Y-t\ge 3r/5,\qquad
  \sqrt Y\,p_m^2/(A_m-p_m\sqrt{2r})<3/5\quad(m=3,4).
\]
Indeed \(A_3>.91, A_4>.84\). For the middle bound replace \(t\) by \((A_3-p_3\sqrt{r/2})^2\), convex in \(B\) since the quantity squared is positive and convex. Check the two endpoints. The lab includes rational comparisons.

Let \(t'\) be the actual imaginary square on the first pair. The top eigenvalue in (16) exceeds \(A_m\) by at most \(p_m^2 s/[2(A_m-p_m\sqrt{2r})]\), by the quadratic equation. Hence \(t'-t\le3s/5\), using \(\sqrt{t'},\sqrt t\le\sqrt Y\) and the active slope at \(s=0\). Dividing the objective by six, its excess over the displayed value at \(c\) is at most
\[
 (c-d')(t'-t)-s d'/2-(d-d')(Y-t)\le0 .
\]
For \(s>0\), use \(d-d'=s/[2(d+d')]\) and
\(2(d+d')(c-d')\le(c+d)^2/2\le r\). The case \(s=0\) is immediate.

For attainment take exactly two pairs with real parts \(c,d\) and imaginary squares \(t,Y-t\). The second slope requirement holds since \(d\le.354\) and every scalar line at \(s=0\) is at least
\[
 B/\pi-(B/2-1+.354)^2/B>.66
\]
there. Use \(\arctan p\ge\pi p/4\) on \([0,1]\), complete the square and check the endpoints of the concave lower bound in \(B\). Also \(Y-t\le.75-.62^2<.66^2\), and each squared modulus is at most \(r+Y\le1\). All budgets hold. This proves (17).

### 5.3. PROVED · Actual kernels stay strictly below (17)

There is a **uniform positive gap** between (17) and the normalized objective on finite kernels throughout the open band. This assertion gives no numerical size for the gap.

Suppose a sequence approaches (17), allowing \(B\) to converge anywhere in the closed parameter interval. The maximum in (17) varies continuously, by rescaling the interval of maximization to a fixed interval. Neither endpoint can maximize. At \(c=d\) the right derivative of the bracket is \(2t-Y>0\), even at a crossing of lines. At \(d=0\) moving inwards gains \(d(Y-t)\) of square-root order against a Lipschitz loss. Hence after a subsequence the largest positive pair has limiting \(c\) strictly between the endpoints. In the upper-bound proof the estimate \(Y-t>3r/5\) is strict even at the limiting parameters. Thus \(s\to0\), since any positive limiting \(s\) gives a strict loss. As \(c>d\) in the limit, the first imaginary square must tend to \(t(c)\).

It follows that the column variance tends to zero by (15a), and one fixed phase line, \(m=3\) or \(4\) after extraction, is asymptotically saturated. By [Turn 58 §2.4](dag_turn58_global_datg.md) the kernels in phase order converge in \(L^1\) to the interval of width \(u=(m-1)/(2m)\). Its second Fourier eigenvalue has real part \(\sin(4\pi u)/(4\pi)<0\) for either width. The resolvent argument of §4.2 therefore forces a nonprincipal eigenvalue with real part bounded away from zero on the negative side. Padding by zero under atom splitting has no effect on this conclusion.

This spends a fixed positive amount of \(R\) outside the positive pairs. If the amount is at least \(\eta>0\), the bound \(d'\) on every remaining positive pair can be reduced to \(\sqrt{\max(0,(d')^2-\eta/2)}\). The loss stays positive since the limiting \(d>0\) and \(Y-t>0\). This contradicts approach to (17).

**BARRIER.** Formula (17) does not impose a zero first trace, the full harmonic matrix, or the short-walk constraints. The unrelaxed maximum over kernels is open here. In the actual cubic \(T_3/a^3=1+\sum c_i^3-3\sum c_i y_i^2\), negative real parts paired with imaginary parts can be essential. A bound on the adverse sum alone discards this compensation.

## 6. PROVED · An entrywise obstruction to the surviving spectrum

Here the fourth and fifth walks are probes of the **same cubic**. No assertion at another cutoff is needed. Write \(S_j=T_j/a^j\). For every equalized soft input in the band,
\[
 \boxed{\qquad S_5+S_4/4\le 99/50+(1000/27) S_3 .\qquad}        \tag{18}
\]
In particular a list with \(S_3=0\) and \(S_5+S_4/4>1.98\) is impossible. The proof uses exact finite polynomial inequalities on five sampled positions. The numerical discovery LP is unnecessary for replay.

### 6.1. PROVED · The rational certificate

Thin all rates to \(C'=C/(3a)\), so every row has score \(1/3\). Sample five independent labels numbered 0 through 4. Independently for each unordered pair of positions choose a direction or no arc with the prescribed conditional rates. This definition includes repeated old labels. For \(i<j\), use sign \(w_{ij}=1\) for \(i\to j\), \(-1\) for its reverse, zero otherwise. Write \(I_j\) for the indicator of \(0\to1\to\cdots\to j-1\to0\), for \(j=3,4,5\). Its expectation is \(S_j/3^j\).

The [exact lab](dag_turn59_global_datg_lab.py) supplies two arrays **DEGREE** and **SQUARES**, all entries divided by \(10^6\) before use. They define the following short verification identity. A bar denotes averaging over all permutations of the five positions.
\[
 \overline{\ \frac{99}{50}+1000 I_3-243 I_5-\frac{81}{4} I_4
 +\sum_{i=0}^3 D_i(w_{0123})(1_{w_{i4}=1}-1/3)
 -\sum_\ell F_{t\ell}(v_3) F_{t\ell}(v_4)\ }\ \ge0 .            \tag{19}
\]

* **DEGREE** is read in groups of four, indexed by the 32 triangle-free four-position isomorphism types. Take the lexicographically least representative under permutations, pairs in lexicographic order and \(-1<0<1\), and sort these representatives. Use that group's four entries for \(D_i\) only when the labeled restriction is literally the representative. Use zero otherwise.
* Put \(t=13+w_{01}+3w_{02}+9w_{12}\) and \(v_j=13+w_{0j}+3w_{1j}+9w_{2j}\). For \(t=0,1,3,4\) the rows at that key of **SQUARES** give respectively 11, 12, 9 and 12 functions on indices 0 through 26. At every other key the sum is empty.
* For each of the 582 five-position types, sum over its distinct labelings. The multiplier \(12\cdot10^{12}\) clears all denominators. There are 317 types with zero triangle indicator throughout the orbit. Their smallest averaged residual is \(91355056293/20000000000000>0\). For the other types the largest required multiplier of \(I_3\) is \(2928963945332603/3000000000000<1000\). The routine `five_site` checks every integer inequality and that the orbits partition all \(3^{10}\) words. This is a coefficient certificate for one inequality, with no testing of the target sign on sampled graphs.

The expectation of the degree term vanishes by conditioning on the first four labels and their internal signs. Conditional on the first three labels and their internal signs, the two extensions have independent identical laws. Each last product therefore has nonnegative conditional expectation, the square of a conditional mean. Exchangeability removes the bar. This proves (18), including for arbitrary column scores. The arrays were obtained by separating negative eigenvectors of the three-root conditional second moment matrices and rounding a dual solution. Only the integer identity is used.

### 6.2. KILLED · The \(100/299\) list from Turn 58

For the normalized list \(1,c\pm i y,-\beta\) with 64 copies of the last entry, put \(\beta=(1+2c)/64,\ u=1+64\beta^2\), \(y^2=c^2+u/2\). Its zero cubic requires
\[
                  1-4c^3-3cu-64\beta^3=0.
\]
The polynomial decreases and the root is between \(.2894\) and \(.2895\). Expansion gives
\[
 S_5+S_4/4=F(c,u)+64\beta^4(1/4-\beta),\qquad
 F(c,u)=5/4-8c^5-2c^4-c^2u+5cu^2/2+u^2/8.
\]
Lower-endpoint substitution on positive terms and upper-endpoint substitution on negative terms gives more than \(2.04\). This contradicts (18). The exclusion is independent of the multiplicity of extra zero eigenvalues and of any Jordan structure.

## 7. PROVED · A necessary amount of imaginary spectrum outside every pair

Take any normalized nonprincipal conjugate pair \(c\pm i y\). List the remaining nonprincipal eigenvalues individually as \(d_j+i v_j\), including real singletons. Define
\[
                  E_*=S_2+\sum_j v_j^2 .
\]
Then
\[
 \boxed{\qquad E_*\le1/1000\quad\Longrightarrow\quad
                         S_3>1/10000.\qquad}                    \tag{20}
\]
Thus a zero-trace ordinary input must have a second nonreal pair with aggregate imaginary energy outside any chosen pair bounded away from zero. If needed one may append a zero pair as a dummy pair. The condition in (20) involves the reciprocal trace for a soft kernel.

Suppose instead \(S_3\le1/10000\). Put \(R=\sum d_j^2\le1/2\) by (15), \(u=1+R-E_*\). Then
\[
 y^2=c^2+u/2,\qquad
 4c^3+3cu=1+\sum d_j^3-3\sum d_jv_j^2-S_3 .                  \tag{21}
\]
Since \(|\sum d_j^3|\le R^{3/2}\), the right side is positive. Also \(c<1/3\), as at \(1/3\) the left side is at least \(4/27+1+R-.001\), larger than \(1+R^{3/2}+.003\). In the other direction,
\[
          4c^3+3c(1+R)\ge1-R^{3/2}-.005,
          \qquad c\ge c_0=59/200-R/3.
\]
For the last implication substitute \(R=(.71 x)^2\) in \(1-R^{3/2}-.005-4c_0^3-3c_0(1+R)\), using \(R^{3/2}=(.71x)^3\). The degree-six Bernstein coefficients on \([0,1]\) are all positive, with minimum \(14621/2000000\). This covers \(R\le1/2\).

The principal term and chosen pair contribute \(F(c,u)\) to the left side of (18). For \(0\le c\le1/3\), \(.999\le u\le1.5\), the derivative in \(u\) is at most 3. At \(u=1+R\), \(F\) increases in \(c\), as \((5/2)u^2-2cu-8c^3-40c^4>0\). The other pure real parts contribute at least \(-R^2/2\), since \(d_j\ge-1/\sqrt2\). Their imaginary corrections cost at most \(2E_*\). Indeed the correction per entry is
\[
  -(10d_j^3+3d_j^2/2)v_j^2+(5d_j+1/4)v_j^4,
\]
and a nonreal entry has \(|d_j|\le1/2\) by conjugacy and \(R\le1/2\). Hence
\[
 S_5+S_4/4\ge F(c_0,1+R)-R^2/2-5E_*
                      >249/125-.005 .
\]
The last polynomial comparison follows by putting \(R=x/2\). After subtracting \(249/125\), the degree-five Bernstein minimum is \(18207651/40000000000\). The lab computes these coefficients by the exact rule \(x^j\mapsto\binom ij/\binom nj\) at index \(i\ge j\) in degree \(n\), zero otherwise. Now \(249/125-.005>99/50+1000/(27\cdot10000)\), contradicting (18). This proves (20).

## 8. BARRIER · What remains after the scalar tests

The following **formal** list passes the scalar phase inequalities, the two trace budgets, every nonnegative power-sum test, (18) and the necessary spread from (20), while having \(S_3=0\). It has no claimed eigenvectors. The common-kernel constraints (13)–(14) and the underlying five-site probabilities require more than their scalar consequences.

Use \(B=299/100,\ c=17/50,\ d=-3/20,\ b=(1+2c+2d)/64\). Take
\[
 1,\quad c\pm i\sqrt Y,\quad d\pm i\sqrt Z,\quad -b\ (64\text{ times}),
 \qquad Y=\frac{283118369}{501760000},\quad
 Z=\frac{8903987}{100352000}.
\]
These choices solve the first three zero-moment equations. Direct rational arithmetic gives \(S_4,S_5>0,\ S_5+S_4/4<1.87\), and \(2(c^2+Y)^3+2(d^2+Z)^3+64b^6<1\), proving positivity thereafter. Also \(R=2c^2+2d^2+64b^2\le(B-2)/2\) and \(1+R+2(Y+Z)\le B\). The phase bound even passes in the zero-variance form. A common lower bound for the margin is
\[
            B(1+p\arctan p)/\pi+p(1-c-B/2)-.752.
\]
It is convex, and its tangent at \(.51\) is positive at 0 and 1, by the rational alternating-series bounds in the lab. The spread condition holds for either choice of pair.

**PROVED · A realization would need nontrivial Jordan blocks.** In exactly the 69 stated dimensions, every realization must have geometric multiplicity at most 57 at \(-b\), against algebraic multiplicity 64. Indeed, for any nonnegative matrix \(N\) with first two traces zero we have \(N_{ii}=0\) and \(N_{ij}N_{ji}=0\). Write \(N+bI=UV^T\) at rank \(k\), with rows \(u_i^T,v_i^T\). The real \(k\)-by-\(k\) matrices \(A_i=u_i v_i^T\) satisfy
\[
       \operatorname{tr}(A_i A_j)=b^2\,1_{i=j}.
\]
Their span is positive definite for the trace pairing. Projection to the symmetric part is injective on this span, since on skew matrices the quadratic form is nonpositive. Thus \(69\le k(k+1)/2\), or \(k\ge12\). Apply this with \(N=M/a\). At zero third trace one has additionally \(\operatorname{tr}(A_i A_j A_k)=0\) unless all indices coincide, by the same entrywise argument. This leaves nondiagonalizable realizations to be excluded. Appending extra zero eigenvalues changes the dimension in the rank argument.

**OPEN.** Exclusion of the old list and (17)–(20) do not complete a spectral proof. The two-pair test does not certify the existence of marginal five-site probabilities or the common phase geometry of two actual vectors. Those are additional restrictions.

## 9. PROVED · What the rooted equalizer and interacting game can detect

In this section let \(m_i=x_i/a,\ P_{ij}=C_{ij}m_j\), so \(P\mathbf1=\mathbf1\). Direct expansion of the closing edge gives the exact identity from [Turn 58 (12)](dag_turn58_global_datg.md)
\[
 D_i^{\rm root}=\sum_j (P^2)_{ij}G_{ji}
                    -\tfrac12 P_{i\bullet}G P_{i\bullet}^T
              =\tfrac12-(P^3)_{ii}/m_i .
\]
In the band, \(I+3M\) is invertible. A putative eigenvalue \(-1/3\) would be nonprincipal and its square \(1/9\) exceeds the unnormalized real-square budget \((g-g^2)/4\le1/16\). Thus
\[
 (I+3M)^{-1}\mathbf1=(1+3a)^{-1}\mathbf1,\qquad
 \min_{w\ge0,\,\sum w=1}\sum_i w_i D_i^{\rm root}
                   =\tfrac12-\max_i (P^3)_{ii}/m_i .
\]
At zero trace every rooted term is exactly \(1/2\). Optimizing the weights without a new constraint is equivalent to asking for an already positive rooted return.

**PROVED · The missing comparison.** For any exits \(r\) of mass \(a\) let \(p=C^*r\), \(w=1-r\). Pair capacity gives the exact first moment
\[
 \int wp=a^2/2+\langle r,G r\rangle/2.
\]
Unlike (4), this need not give occupation at intermediate prices. For the copies at root \(u\) put \(r=C(u,\cdot),\ s=C(\cdot,u)\). The averaged identity
\[
 D=2\int_u\left[\int w\min(p,h)-ah+h^2/2
       +\int \big((h-p)_+(w-s)+(p-h)_+s\big)\right]             \tag{22}
\]
uses \(\int rCs=T_3\) after averaging and \(\int_u\int s=a\). In the last integral both summands are integrated. At zero trace \(p s=0\) almost everywhere at every positive-mass root. Formula (22) isolates exactly the shortage in the truncated first moment after the entrance term is paid. Equation (4) supplies such an occupation estimate for the reference interval, which is why (6) holds. It does not give it for the old kernel itself.

**KILLED · The individual-root occupation bound.** Fix \(e=(1-5a/2)/2>0\). Give four sets \(U,R,F,S\) masses \(e,a,a/2,1-3a/2-e\). Send \(U\) fully to \(R\), put rate \(1/2\) on \(R\times R\), send \(R\) fully to \(F\), send \(F\) to \(S\) at rate \(a/|S|\), and send \(S\) fully to \(U\) and to \(R\) at rate \((a-e)/a\) on the latter join. All other rates vanish. This is a legal nonatomic kernel of score \(a\) at every point. At a root in \(U\), \(r=1_R,s=1_S\), so \(p\) takes values \(a/2\) on \(R\), \(a\) on \(F\), and zero elsewhere. Thus \(\int w\min(p,h)=ah/2<ah-h^2/2\). Even \(2rCs-2h\int s+h(a+g)<0\) since \(|S|>a\). This only kills separate rootwise payment. The kernel has positive triangles elsewhere.

**OPEN · Remaining wall.** To finish by (22) requires a genuinely simultaneous constraint on the shortfalls at different roots. The nonnegative mixed terms of §2 exclude the full circular insertion as a way to get that constraint at a negative input. The local theorem and the five-site certificate exclude neighborhoods of two different obstructions. I have no argument that every zero-trace input belongs to either excluded region.

## 10. PROVED · Reproduction

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn59_global_datg_lab.py
~~~

The standalone integer and rational lab contains the complete dual data for (19). It checks the algebraic certificates in §§2–9. The analytic estimates, measure arguments and implications are proved in the text.
