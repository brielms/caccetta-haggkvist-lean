# Turn 18 · Track B · Heights, substitutions and cyclic cuts

**OPEN.** I do not close CH at three or for general cutoffs. All the strict failures below have positive excess. The [lab](dag_turn18_trackB_lab.py) distinguishes exact sign checks from numerical discovery. The [report](turn18_trackB_report.md) summarizes the results.

**PROVED.** Sharp A3 holds for every positive right equalizer on an orientation of an undirected triangle-free graph at three. There is also an all-cutoff hereditary theorem for tight interval exteriors with slack leaves. A moment lower bound vanishes on every tight interval tree. The cut theorem extends to directed cycles with arbitrary acyclic tails and to a class with many cyclic components. Both A1 and the scalar Green inequality imply the desired mass sign.

**BARRIER / KILLED.** There is no positive absolute excess window, uniform in the cutoff, on which A2 holds. Already a bounded added mass suffices. At four, optimizing over every level on the unperturbed heavy construction still gives a positive form on its positive-mass support. Single-entry rounding of A3 encounters interior local maxima.

## 1. PROVED · Normalization and the two Green implications

Take integer \(q\ge3\), \(h=q-2\). Use a matrix \(K\ge0\) with diagonal at most \(1/q\), other entries at most one and oriented off-diagonal support of girth greater than \(q\). The finite graph convention is \(K=I/q+A\). Write
\[
 Kw=\mathbf1,\quad w>0,\quad p=w/q,\quad W=\sum w=qP,\quad
 \delta=W-q,\quad R=K\operatorname{diag}w,\quad
 c=K^Tw,\quad z=W-1-c,\quad \mu=W-2.
\]
Thus \(R\mathbf1=\mathbf1\), \((p^TR)_i=p_i c_i\), \(p^Tz=P\mu\), and \(z=(\mathbf1\mathbf1^T-K-K^T)w>0\). In graph notation \(z=hp+qFp\). Set
\[
 N=\operatorname{diag}z-hR,\quad T=h\operatorname{diag}(1/z)R,\quad
 H=\operatorname{sym}(\operatorname{diag}(w)N),\quad
 m=(z-h)/q,\quad \Phi=1-h\sum p_i/z_i .
\]
Here sym denotes the average with the transpose. Weighted A2 is \(H\succeq0\). In finite coordinates \(H=q^2 X Q_p X\) with \(X=\operatorname{diag}p\). See [Turn 15, §1](dag_turn15_trackB.md) for the exact lift of these forms, including stationarity and the Green boundary.

### Theorem 1 · PROVED · No left equalizer or minimality is required

Let \(\pi\) be any stationary probability and \(M=\pi^Tm\). Then
\[
 \rho(T)\le1\ \Longrightarrow\ M\ge0\ \Longrightarrow\ P\ge1,
 \qquad p_L^TS\mathbf1\ge0\ \Longrightarrow\ P\ge1,
 \qquad \Phi\ge0\ \Longrightarrow\ P\ge1.                       \tag{1}
\]
Here \(L=\{z\le h\}\), \(U=L^c\), and \(S\) is the Schur complement of \(N_{UU}\). A stationary probability is supported on closed classes. On each such class take a positive Perron vector of the restricted \(T\), with eigenvalue \(\rho_*\). Taking logs of the row equations, Jensen and stationarity give
\[
 \log\rho(T)\ge\log\rho_*\ge\log h-\sum_i\pi_i\log z_i
 \ge\log(h/\pi^Tz)
\]
for the stationary probability of that class. Average the resulting height inequality across classes. For the upper bound on \(M\), on the support of \(\pi\) put \(f_i=p_i/\pi_i\). The reversed stochastic kernel \(R^*_{ij}=\pi_jR_{ji}/\pi_i\) gives \(c_i\ge(R^*f)_i/f_i\). Thus \(\sum\pi_i\log c_i\ge0\) and \(\pi^Tc\ge1\). This gives \(M\le P-1\). Cauchy gives \(\sum p_i/z_i\ge P/\mu\), proving the last implication.

For scalar Green, the following version of the [foundation](dag_foundation.md) power identity records exactly what is used. For any \(v>0\),
\[
 \sum_i p_i v_i^{-h-1}(Nv)_i
 =\delta\sum_i p_i v_i^{-h}
 -\sum_{ij}p_i R_{ij}v_i^{-h}
 \left[(v_i/v_j)^h+h v_j/v_i-h-1\right].                     \tag{2}
\]
Expand the first ratio using \(p^TR=p\odot c\). The brackets are nonnegative by AM–GM. The high restriction has row sums of \(T_{UU}\) strictly below one. Impose \(v_L=1\) and \((Nv)_U=\varepsilon\mathbf1\) for \(\varepsilon>0\). The solution is positive, and tends to the harmonic extension as \(\varepsilon\downarrow0\). If \(\delta<0\), (2) gives \(p_L^T(Nv)_L\le\delta p(L)<0\) uniformly, since the high terms on the left are positive. The low set is then nonempty by the mean height. This proves (1) even when the limiting extension has zeros. On a strong graph the harmonic extension is positive for nonempty boundary, so (2) at that vector is an exact deficit formula. At \(P=1\), nonnegative scalar energy there forces constant extension and \(z=h\) by equality and the mean. A1 or A3 at equality also forces flat height on a strong graph by the Jensen or Cauchy equality cases.

**BARRIER.** An arbitrary nonsymmetric M-matrix need not encode \(p^TR=p\odot c\) with \(c=W-1-z\). Any proposed abstract countermodel retaining this balance and stochasticity obeys (1). No girth input occurs in this step.

## 2. PROVED · Exact substitution calculus

### Theorem 2 · PROVED · One vertex or many, finite or continuous

Take inner systems \(K_i,p^i,P_i,z^i,R_i\) in the preceding units. Use constant off-block densities \(A_{ij}\), \(A_{ii}=0\), and diagonal blocks \(\gamma_i K_i\), \(\gamma_i>0\), respecting the entry caps and girth. Ordinary substitution has \(\gamma_i=1\) and unaltered vertices are singletons. A type with old diagonal \(d_i>0\) can use \(\gamma_i=qd_i\) to recover that diagonal on a singleton. This specifies the scaling convention, which matters for a partial diagonal. The zero-scale case has identical rows within that block and is interpreted by direct aggregation or a limit when available.

Assume the compressed equations have a positive solution \(x\). Define
\[
 (\operatorname{diag}(\gamma_i/P_i)+qA)x=\mathbf1,\qquad
 y_i=x_i/P_i,\quad a_i=\gamma_i y_i,\quad \nu_i=p^i/P_i,
 \quad D_{ij}=q A_{ij}x_j,
\]
\[
 t_i=q\sum_{j\ne i}(1-A_{ij}-A_{ji})x_j+q(1-\gamma_i)x_i.
\]
Then
\[
 p'_{iu}=y_i p^i_u,\quad P'=\sum x_i,\quad Z_{iu}:=z'_{iu}=t_i+a_i z^i_u,
 \quad R'_{ii}=a_iR_i,\quad R'_{ij}=D_{ij}\mathbf1\nu_j^T\quad(i\ne j).        \tag{3}
\]
These identities follow by multiplication and the formula for \(z\). Conversely invertible inner systems force these block proportions. The left solution uses transposed exteriors and inner left laws. Primes used for counterexamples require both signs checked separately.

**Sharp A3.** The exact answer is
\[
 \Phi'=1-h\sum_i x_i\,\mathbb E_{\nu_i}(t_i+a_i z^i)^{-1}.       \tag{4}
\]
For \(t_i\ge0\) and a passing child, concavity of \(u/(a_i+t_i u)\) at \(u=1/z^i\) bounds the block contribution before multiplying by \(h\) by \(x_i/(t_i+a_i hP_i)\). In ordinary substitution a flat tight child (\(P_i=1,z^i=h\)) preserves the old block mass, height and A3 exactly. General substitution has **neither monotonicity direction**. Replacing zero-based vertex 1 by a directed five-cycle increases \(\Phi\) from zero on the directed four-cycle. On base10 it decreases from \((0.1305,0.1306)\) to \((0.1299,0.1300)\), with both equalizers positive. The lab verifies these rational intervals.

**Stationary sign.** Let \(\bar\pi\) be stationary for \(\bar R=\operatorname{diag}a+D\). Conditional on a block of positive stationary mass and \(a_i<1\),
\[
 \lambda_i^T=(1-a_i)\nu_i^T(I-a_i R_i)^{-1},\qquad
 qM'=\sum_i\bar\pi_i(t_i+a_i\lambda_i^T z^i-h).               \tag{5}
\]
Incoming transitions reset the conditional law to \(\nu_i\) and have total mass \((1-a_i)\bar\pi_i\). This proves the formula. At \(a_i=1\) use the actual stationary conditional law of the closed block. Inner stationary averages alone generally lose the reset information.

**A1.** For a strong exterior of at least two blocks and irreducible full system put \(Z_i=\operatorname{diag}(Z_{iu})\). The Perron root \(s\) is the unique solution above every internal radius \(\rho(h a_i Z_i^{-1}R_i)\) of
\[
 \rho\left(\operatorname{diag}\big(h\nu_i^T(s Z_i-h a_iR_i)^{-1}\mathbf1\big)D\right)=1. \tag{6}
\]
Indeed the internal restrictions have strictly smaller radius by irreducibility. Solve the block equations for a Perron vector and take its \(\nu_i\)-averages. Conversely lift any positive averaged solution by the same resolvents. Each scalar resolvent is positive and strictly decreasing in this range, giving uniqueness. Equivalently compare the internal radii and then the reduced matrix at 1. For reducible systems one can use the block equations directly, or take the maximum over strong diagonal restrictions with their original heights. For flat tight insertions (5) and (6) give invariance of \(M\) and A1's radius, the latter also by lifting the old Perron vector.

**Single cuts.** Let \(S_i\) be arbitrary selected labels of child \(i\), \(s_i=p^i(S_i)\), \(b_i=y_i s_i\). Write \(C(v)=v^THv/q^2\), using indicators for sets. Expanding (3) gives
\[
 C'(S)=\sum_i \gamma_i y_i^2 C_i(S_i)
       +q^{-1}\sum_i t_i b_i-h\sum_{i\ne j} A_{ij} b_i b_j.       \tag{7}
\]
In particular a whole flat tight child contributes zero internal cost and recovers the old cut for ordinary substitution. A partial selection retains its internal cost.

### Theorem 3 · PROVED · Cubic residual with arbitrary selected subblocks

Here is an exact assembly rule for [Turn 15, (22)](dag_turn15_trackB.md). It includes the terms that would be lost by treating a partially selected block as one vertex. Write \(\epsilon_u=1\) in finite graph coordinates, \(1/N\) for a size-\(N\) type, and 0 in the continuous limit. For any system define the open-arc and gap matrices
\[
 A^o=K-\operatorname{diag}(\epsilon)/q,\qquad
 F^o=\mathbf1\mathbf1^T-K-K^T-h\operatorname{diag}(\epsilon)/q.
\]
On equal-size lifts these are exactly the fractions of open arcs and gaps. Use disjoint whole labels \(S,T\), remainder \(U\), with indicators implicit in restrictions \(p_S\). For \(u\in S\) let
\[
 m=A^op_S,\quad n=(A^o)^Tp_S,\quad G=F^op_S,\quad
 a=\epsilon\odot p+qm,\quad C=q F^op_U,\quad V=q A^op_T.
\]
In this paragraph \(C\) denotes the exterior gap vector. Let \(s=p(S)\), \(2f=p_S^TG\), \(D_0=(s^2-\sum_S\epsilon_u p_u^2)/2\), and \(\langle g\rangle=\sum_S p_u g_u\). Then the cubic polynomial, the edge residual and the final residual of (22) are exactly
\[
 \begin{split}
 \mathcal R&=2qsf-sD_0+\langle a(m-n)\rangle,\\
 J&=\langle Cm-(V+a)(m-n)\rangle,\\
 U_0&=\langle C(s-m)+V(s+m-n)\rangle,\\
 \mathcal R+J+U_0&=s[2q f+\langle C+V\rangle-D_0].              \tag{8}
 \end{split}
\]
The arc sum collapses by its two margins. In particular \(J\) is the sum of the nonnegative arc slacks in (22) for actual graphs.

To substitute, compute each inner vector with the internal block matrix \(\gamma_i K_i\), actual output \(\epsilon\) and weights \(p^i\) before rescaling, denoting these local vectors by hats. They need no row equation. For \(b_j^E=y_jp^j(E_j)\) and \(G_{ij}=1-A_{ij}-A_{ji}\) off the diagonal, the new vectors in block \(i\) are
\[
 \begin{array}{ll}
 m'=y_i\widehat m+\sum_{j\ne i}A_{ij}b_j^S,&
 n'=y_i\widehat n+\sum_{j\ne i}A_{ji}b_j^S,\\
 G'=y_i\widehat G+\sum_{j\ne i}G_{ij}b_j^S,&
 a'=y_i\widehat a+q\sum_{j\ne i}A_{ij}b_j^S,\\
 C'=y_i\widehat C+q\sum_{j\ne i}G_{ij}b_j^U,&
 V'=y_i\widehat V+q\sum_{j\ne i}A_{ij}b_j^T .
 \end{array}
\]
Use \(s'=\sum b_i^S\), \(\langle g\rangle'=\sum_i y_i\langle g'_i\rangle_i\), and the displayed diagonal correction in \(D_0\). These affine rules and (8) require only local first and second moments. They follow by partitioning each sum, and apply even to subsets cutting several modules. At \(\epsilon=0\) they give the continuous polynomial. For integer lifts use \(1/N\) until the end. The identities do not assert universal nonnegativity of residuals for arbitrary formal non-graph inputs.

## 3. PROVED · A covariant lower bound and an all-cutoff A3 class

### Theorem 4 · PROVED · An optimal bound from the minimum and two moments

Use the summary
\[
 (P,l,V),\qquad l=\min z,\qquad V=\sum p_i(z_i-\mu)^2,\qquad d=P-1 .
\]
The mean is determined by \(P\). Under (3) the **exact** recursions are
\[
 \bar z_i=t_i+a_i\mu_i,\quad l'=\min_i(t_i+a_i l_i),\qquad
 V'=\sum_i x_i(\bar z_i-\mu')^2+\sum_i y_i a_i^2 V_i .        \tag{9}
\]
This is the variance decomposition by blocks. Store the summaries together with the exterior equations. For nonconstant height put
\[
 \tau=\mu+\frac{V}{P(\mu-l)},\qquad
 B_{\rm mom}=\frac{2d-hV/(l\tau)}{\mu}.
\]
For flat height use \(B_{\rm mom}=2d/\mu\). There is an exact remainder
\[
 \Phi-B_{\rm mom}=
 h\sum_i p_i\frac{(z_i-l)(z_i-\tau)^2}{l\tau^2z_i}\ge0.       \tag{10}
\]
Expand and use the two moments. A distribution on \(l,\tau\) with mean \(\mu\) has variance \(V/P\) and attains the bound. This proves optimality among arbitrary height distributions given these summary data. Realizability of such a distribution by graphs is a separate question.

This replaces the stationary lower bound of Turn 15, (27), by a covariant lower bound for **A3**. It does not estimate the discarded stationary residual. Every flat tight substitution tree has \(P=1,l=h,V=0\), by (3), so (10) gives exactly zero, including on \(C_4^{\circ3}\) and \(C_7^{1,2}[C_4^7]\). On flat systems it vanishes only at tightness. The exact obstruction to a negative bound is \(hV>2d l\tau\) in the nonflat case, with the remainder in (10) still available to A3. The lab found no negative instance. Universal nonnegativity is **OPEN**.

### Theorem 5 · PROVED · Tight interval exteriors with general leaves

Fix \(q\), put \(\kappa=8/(q+2)\). Start with any children satisfying
\[
 P_i\ge1,\qquad V_i\le\kappa(P_i-1).                          \tag{11}
\]
At any number of levels use ordinary interval exteriors \(C_{qr+1}^{1,\ldots,r}\), \(r\ge1\), with positive equalizers at each node. Then every internal node satisfies (11) **and** sharp A3, strictly if its mass exceeds one. No A3 assumption on a child is needed at the first assembly. In particular flat leaves of any mass at least one work. These include regular balanced intervals of arbitrary slack, positive-equalizer finite DAGs and independent sets. Indeed any finite DAG with an arc has an arc into a sink, impossible for a positive right equalizer. More generally one may use balanced leaves with \(P_i\ge1\) whenever the resulting compressed solution is positive.

**Proof.** Use \(x_i,y_i\) of (3), \(\gamma_i=1\), \(d_i=x_i-y_i\ge0\), \(n=qr+1\), and write \(P,d,\mu\) for the parent. Cyclic subscripts are understood. The row equations give
\[
 y_i=1-q\sum_{j=1}^r x_{i+j},\quad
 0<y_i\le x_i<1/q,\quad \sum d_i=nd,\quad Y:=\sum y_i=1-qr d .
\]
In particular \(d\ge0\). Partition all other labels into \(q\) windows. The middle \(h\) windows are gaps. Thus
\[
 x_i=d+q^{-1}\sum_{j=0}^{q-1}y_{i+jr},\quad
 t_i=h-\sum_{j=1}^{h}y_{i+jr}\ge h(1-1/q),\quad
 \bar z_i=t_i+q x_i-2y_i\ge h(1-1/q+x_i).
\]
Consequently \(\bar z_i-\mu=y_{i+(q-1)r}-y_i\). Let \(S\) shift by \(r\), and set
\[
 A=dY-\sum_i y_i d_i
   =\frac1{2q}\sum_{j=1}^{q-1}\|y-S^jy\|^2\ge0.               \tag{12}
\]
For the equality take the inner product of the first window formula with \(y\). Each intermediate shift has squared distances to the two endpoints summing to at least half the squared endpoint distance. Summing these inequalities gives
\[
 \|y-S^{q-1}y\|^2\le\frac4{q+2}\sum_{j=1}^{q-1}\|y-S^j y\|^2
 =q\kappa A .
\]
Equation (9) and (11) give \(V\le\kappa(A+\sum y_i^2d_i)\le\kappa d\).

Now use the exact reciprocal decomposition
\[
 \begin{split}
 J:=\sum p'_{iu}(Z_{iu}-\mu)^2/Z_{iu}
 &=\sum_i x_i(\bar z_i-\mu)^2/\bar z_i\\
 &\quad+\sum_i(\mu/\bar z_i)^2 y_i^3
           \sum_u p^i_u(z^i_u-\mu_i)^2/Z_{iu}.
 \end{split}                                                  \tag{13}
\]
It follows by expanding \(1/Z\) about the block mean with quadratic remainder. We have \(x_i/\bar z_i\le1/(qh)\) and \(y_i/\bar z_i^2\le1/(qh^2)\), since \(x/(1-1/q+x)^2\) increases up to \(1/q\). Use \(Z_{iu}\ge h(1-1/q)\) and \(y_i^3(P_i-1)=y_i^2 d_i\) in (13). Then
\[
 J\le\frac{\kappa}{h}\left[A+
 \frac{(\mu/h)^2}{q-1}\sum_i y_i d_i\right]\le\frac{\kappa d}{h}.
\]
Indeed \(Y\le1-qd\), \(\mu/h\le1+qd\), and \((1-u)(1+u)^2\le32/27<q-1\) on \([0,1]\). Finally \(\mu^2\Phi=2d\mu-hJ\ge d(2\mu-\kappa)\). This is strict for \(d>0\). If \(d=0\), (11) at the parent implies flat height. This proves the induction.

**OPEN.** The exterior here has exact order \(qr+1\). The proof does not extend the induction to arbitrary slack exteriors or all leaves satisfying only \(\Phi_i\ge0\).

## 4. PROVED · Direct A3 reductions and a proof at three

### Theorem 6 · PROVED · Terminal reduction, including continuous systems

Delete any nonempty initial set \(S\) with no incoming arcs from its nonempty complement \(T\). The restricted weights still equalize \(T\). Put \(s=w(S),t=w(T),b=K^Tw_S,e=\sum_S w_i b_i\). Here \(t>1\) by the row equation and the diagonal cap. On \(T\), \(z_j=z_j^T+s-b_j\), where the superscript denotes the restricted system. We have \(0\le b_j\le s\) and \(\sum_T w_j b_j=s-e\). Therefore
\[
 \sum_T w_j(1/z_j^T-1/z_j)
 \ge\frac{s(t-1)+e}{(t-1)(W-1)},\qquad
 \sum_S w_i/z_i=\frac{s}{W-1}+\sum_S\frac{w_i b_i}{(W-1)z_i}
 \le\frac{s(t-1)+e}{(t-1)(W-1)} .
\]
Use \(z_j^T\le t-1,z_j\le W-1\) in the first bound and \(z_i=W-1-b_i>t-1\) on \(S\) in the second. Thus deleting the initial set increases or preserves \(\sum w/z\), strictly if \(e>0\), as always for actual graphs.

It suffices to handle one terminal strongly connected component. A terminal singleton has \(w_i=1/K_{ii}\ge q\) and contributes \(w_i/(w_i-2)\le q/h\). This proves A3 on acyclic continuous supports, on all supports of order at most \(q\), and whenever a terminal singleton exists. In finite coordinates it also handles any directed graph with a sink and a positive right equalizer.

### Theorem 7 · PROVED · Every orientation of an undirected triangle-free graph at three

Assume only a positive right equalizer. Equality holds exactly for the singleton and the directed four-cycle.

After Theorem 6 take a nontrivial strong graph. Write \(x=3p=w\), \(G_i=x(F_i)\), \(z_i=G_i+x_i/3\). A predecessor equation gives \(x_i<1\). On \(i\to j\), **all** exits of \(j\) are gaps of \(i\), by undirected triangle exclusion. Hence
\[
 G_i\ge1-x_j/3\ge2/3+x_i/9.                                  \tag{14}
\]
Weighted Mantel gives \(W-\sum x_i^2/3\le W^2/4\), hence \(W\ge8/3\). For the short proof, let \(D_i\) be undirected neighbor mass and \(e\) total arc mass. On edges \(D_i+D_j\le W\), so \(\sum x_iD_i^2\le We\), and Cauchy gives \(4e^2\le W^2 e\).

Put \(a_i=x_i/z_i,\ b_i=x_i/(x_i+G_i)\). Give vertices independent exponential clocks of rates \(x_i\). Retain a vertex if first among itself and its gaps. Retained vertices form a clique, and the individual inclusion probabilities are \(b_i\), so \(\sum b_i\le2\). The identity \(a_i=b_i(1+2a_i/3)\) reduces the goal \(\sum a_i\le3\) to \(\sum b_i(a_i-3/4)\le0\).

For a high vertex \(a_i>3/4\), (14) gives
\[
 x_i=3/4+t,\quad G_i=3/4+t/9+d,\quad
 0<t<1/4,\quad 0\le d<8t/9.
\]
As \(b_i\le9/16\) and \(z_i\ge1\), its charge is at most \((3t/8)(1-9d/(8t))\). Every predecessor \(k\) has \(x_k\le3/4-3t\), hence \(3/4-a_k\ge 2t/(1-4t/3)\) by (14). Also \(b_k\ge x_k/(W-x_i)\). Distinct high vertices have disjoint predecessor sets, because no row can hit two masses above \(3/4\). Their total credit for \(i\) is at least
\[
 \frac{2t}{1-4t/3}\frac{5/12-7t/9-d}{23/12-t},
\]
by substituting \(x(I_i)=W-x_i-(1-x_i/3)-G_i\) and \(W\ge8/3\). This dominates the charge strictly by linear interpolation in \(d\). At zero, after clearing positive factors, the difference is
\[
 2(5/12-7t/9)-\tfrac38(1-4t/3)(23/12-t)
 =11/96-2t/9-t^2/2\ge1/36.
\]
At \(d=8t/9\) the charge is zero and the numerator \(5/12-5t/3\) is nonnegative. Thus any high gives strictness. With no highs any low gives strictness as well. Equality requires every \(a_i=3/4\), whence every \(x_i\ge3/4\) by (14). The row equations force equality of all these weights and one exit per row. There is one gap per vertex, giving exactly the directed four-cycle.

**BARRIER.** Directed triangle exclusion alone gives neither the clique bound two nor (14). Transitive triples affect both steps.

### Theorem 8 · PROVED · Extremal equations on the type domain

Write \(F_*= \sum w_i/z_i\). At an invertible \(K\) with positive right law, put \(b_i=w_i/z_i^2\), \(\ell=1/z-(\sum b)\mathbf1+Kb\), and solve \(K^T\lambda=\ell\). Then
\[
 \partial_{K_{ij}}F_*=w_j(w_i/z_j^2-\lambda_i),\qquad
 \sum_i\lambda_i=-\sum_i b_i.                                \tag{15}
\]
Indeed \(dw=-K^{-1}(dK)w\) and \(dz=(\sum dw)\mathbf1-(dK)^Tw-K^Tdw\). Take \(w^T\ell\) for the second identity. At a maximum the displayed derivative is zero at a free cell, nonpositive at an allowed zero and nonnegative at a cap. Only individually girth-compatible additions are meant. Some row has negative multiplier and must fill every allowed cell, including its diagonal. These conditions concern the one-sided problem. They persist with strictly positive left law because that is an open condition.

At fixed \(w\), transfer transition mass between two cells of a row. From column \(k\) to \(j\) the derivative is \(w_i(z_j^{-2}-z_k^{-2})\), and strict convexity of the two reciprocals precludes two partial cells at a maximum. Thus occupied cells fill lower heights first, with at most one partial cell per row. This argument needs no inverse.

**Column reduction.** Keep \(R\) fixed. Feasibility of \(K_{ij}=R_{ij}/w_j\) amounts to independent bounds
\[
 w_j\ge l_j=\max(qR_{jj},\max_{i\ne j}R_{ij}).
\]
Differentiate \(F_*=\sum w_j^2/[(W-1)w_j-\sum_k w_kR_{kj}]\) to get
\[
 \partial_{w_i}F_*=
 -\frac{(W-1-z_i)^2}{(W-1)z_i^2}
 -\sum_j(w_j-R_{ij})[z_j^{-2}-(W-1)^{-2}]\le0.              \tag{16}
\]
Here \(\sum_j(w_j-R_{ij})=W-1\). Every used column gives strictness in its own derivative. Also \(\partial_{w_i}z_j=1-R_{ij}/w_j+[i=j]c_j/w_j\ge0\). Hence compressing to the lower bounds can only worsen the signs of A3, \(M,R^tm\) and A1. It can change the left sign. For a one-sided extremum every used column has a saturated cell and \(w_i\le q\).

For compactness, delete unused columns by Theorem 6. For a row with nonempty off-diagonal out-set of mass \(t\), orientation implies some vertex of that set has internal row score at most \(t/2\), by averaging with \(w\). Its exits outside that set are support gaps of the root by triangle exclusion. Thus gap mass is at least \(1-t/2\), even when the bound is negative. Writing \(d=K_{ii}\), this gives
\[
 z_i\ge (1-2d)w_i+t-(1-dw_i)+1-t/2
 \ge 1/2+(1-3d/2)w_i ,
\]
using \(t\ge1-dw_i\). With no off-diagonal exit, \(w_i\ge q\) and \(z_i\ge h\). Denominators stay away from zero. At fixed order the closed box of compressed systems allows zero weights and singular matrices. Delete zero weights in a limit, which preserves the remaining rows and heights. There are finitely many supports. Consequently if a strict failure exists up to that order, a maximizing failure of least order may be taken strong, positive, with a saturated entry in every column, at most one partial entry per row and the height order just described. Equation (15) applies when invertible. No finite realization is inferred for a singular optimizer.

### BARRIER / KILLED · Local endpoint rounding

At three take the eight-cycle, add arcs
\[
 02,\ 13,\ 15,\ 40,\ 46,\ 52,\ 57,\ 60,\ 62,\ 72,\ 73
\]
using two digits for tail and head. Use diagonal \(333/1000\), cycle densities \(999/1000\), added densities \(999/4000\), and replace the cycle entry \(12\) by \(t\). The lab verifies both equalizer signs at \(t=62/200,63/200,64/200\), with same nonzero determinant sign throughout the interval by affinity. Cramer's numerators are affine as well. \(F_*\) at the middle exceeds both endpoint values strictly. The analytic nonconstant function therefore has a strict interior local maximum. This kills coordinate quasiconvexity, even with positive left law. It does not preclude a different global rounding argument or exhibit an interior maximum in the full box.

## 5. PROVED · Crossing directed cycles at three

Throughout this section the ambient graph is finite and strong, \(q=3\), \(x=3p\), so \(0<x_i<1\). Use \(G_i=x(F_i)\), \(d_i=x(O_i\cap S)\) and
\[
 9C(S)=\sum_{i\in S}x_i(G_i-d_i),\qquad
 G_i\ge B(x_i),\quad B(t)=8/13+5t/39.                          \tag{17}
\]
The latter is [Turn 15, Lemma 5](dag_turn15_trackB.md) with \(u=8/13\), \(u+u^2<1\). Masses in the proof, including unordered gap mass \(f\), use \(x\).

### Theorem 9 · PROVED · A selector criterion with paths and cycles

In each nonempty \(O_i\cap S\) choose a **sink of the induced out-neighborhood**, denoted \(j=\sigma(i)\). Thus \(O_j\cap O_i\cap S=\varnothing\). Mark some of the chosen arrows, with at most one marked arrow arriving at any vertex. Require the following two conditions.

1. If \(i\to j\) is unmarked and \(x_i<x_j\), no \(k\in O_j\cap S\) has a chosen successor pointing to \(i\).
2. If a marked path ends at \(i\) with last arrow \(s\to i\), require an unmarked successor \(j=\sigma(i)\), and require that \(\sigma(j)\), if defined, does not point to \(s\).

Then \(C(S)\ge0\). There is strict slack if \(S\) has an internal sink. The empty marking works in the absence of directed four-cycles in \(S\). Marking every chosen cycle works if the only offending first arrows in condition 1 lie on such cycles.

**Corollary.** Suppose every strong component of \(S\) is a singleton or an induced chordless directed cycle, and each nonempty internal out-neighborhood has a sink. Mark exactly the chosen arrows internal to cyclic components. They form a partial injection. An unmarked chosen arrow crosses components, so cannot start a closed walk. A path of marked arrows can end only by choosing an exit from its component, so condition 2 holds as well. This includes a directed cycle with any upstream DAG joined by single exits per upstream vertex into the cycle, and arbitrary downstream acyclic tails. More generally the only possible failure of the sink hypothesis in this component class is an out-neighborhood containing a whole cyclic component with no exit inside that neighborhood. In particular a directed cycle with ordinary attached directed paths is covered, including a four-cycle.

**Proof of the criterion.** Put \(\alpha=9/20,\ r=3\alpha=27/20\). Reserve at \(i\) the mass
\[
 u_i=x((F_i\cap S)\setminus O_{\sigma(i)}),
\]
taking all internal gaps at a sink. For a chosen arrow \(i\to j\) put \(t=x_i,b=x_j,f_i=(t-b)/3\). Triangle exclusion and the sink choice give
\[
 G_i-d_i\ge u_i+f_i.                                         \tag{18}
\]
Indeed the exits of \(j\) outside \(O_i\) lie in gaps of \(i\), disjoint from the reserved gaps, and the overlap of exits is at most \(1-t/3-d_i\). Combining with (17) gives two useful lower bounds
\[
 \begin{split}
 G_i-d_i&\ge\alpha u_i+(1-\alpha)(B(t)-d_i)_+-(b-t)_+/3,\\
 G_i-d_i&\ge\alpha u_i+f_i+(1-\alpha)(B(t)-d_i-f_i)_+ .       \tag{19}
 \end{split}
\]
For the second take the maximum of the two original bounds, using (18) alone when the positive part vanishes. The first follows by discarding positive \(f_i\) and bounding the loss for negative \(f_i\). At a sink use the first line without a charge.

For a head \(j\), let \(C_j\) consist of the unmarked tails choosing \(j\) with \(x_i<x_j\). In this paragraph put \(a=x(C_j),t=x_j,d=d_j,m=1-t\). The reserved sum \(\sum_k x_k u_k\) includes \(2f(C_j)+ad\). A gap inside the fiber counts at both ends since \(O_j\) misses \(I_j\). For \(i\in C_j,\ k\in O_j\cap S\), the pair is a gap by the choice at \(i\) and triangle exclusion. It counts in the ordered slot \((k,i)\) of \(x_k u_k\) by condition 1. The tail \(i\) determines its fiber, and \(k\) cannot also choose \(j\). Thus these slots are distinct and disjoint from all within-fiber slots.

We need the following estimate in a triangle-free orientation (directed triangles forbidden). On a set of mass \(a\) with each internal outmass at most \(m\),
\[
 R_0:=\sum x_i^2+2f\ge(a-m)_+^2/4.                           \tag{20}
\]
Induct on size. Take a maximum-outmass vertex \(i\) and let \(A,B\) be its internal predecessors and successors. A vertex of \(A\) misses at least its outmass in \(A\) from the possible exits into \(B\), by maximality. These missed pairs are gaps by triangle exclusion. Hence \(f(A,B)\ge e(A,A)\) and after deletion \(R'_0\ge x(A)^2\). For \(b=a-m>0\), if \(R'_0<b^2/4\) then \(x_i+G_i^{\rm int}\ge b-x(A)>b/2\). The increment \(x_i(x_i+2G_i^{\rm int})\) is at least \(x_i b/2\), which covers \([b^2-(b-x_i)_+^2]/4\). Apply induction. This proves (20).

Each tail in \(C_j\) has outmass there at most \(1-t\). After the reserved payments, its fiber's net charge is bounded above by
\[
 a(t-rd)/3-(a-m)_+^2/12\le
 D(t,d):=(t-rd)_+(1-rd)_+/3.                                 \tag{21}
\]
Here \(\alpha\ge1/3\) allows (20), and maximizing the quadratic gives the last inequality. At an ordinary charged vertex or sink, \((1-\alpha)t(B(t)-d)_+\ge D(t,d)\). On \([0,t/r]\) use convexity of \(D\) and check both endpoints, since \((1-\alpha)B(0)>1/3\) and \(rB(t)\ge t\). At a sink the comparison is strict.

**Signed payment.** At a marked tail, or an unmarked tail with \(t\ge b\), use the second line of (19) and
\[
 tf_i=(t^2-b^2)/6+(t-b)^2/6.
\]
The exact inequality needed is
\[
 (t-b)^2/6+(1-\alpha)t(B(t)-d-(t-b)/3)_+\ge D(t,d),
 \qquad b\le d.                                               \tag{22}
\]
Only \(d<t/r\) needs checking. Write \(\lambda=d/t,\ \beta=1-b/t\), so \(0\le\lambda\le20/27\) and \(1-\lambda\le\beta\le1\). Divide by \(t\). The difference
\[
 t\beta^2/6+(1-\alpha)(8/13+5t/39-\lambda t-\beta t/3)_+
 -(1-r\lambda)(1-r\lambda t)/3
\]
is piecewise affine in \(0\le t\le1\). At zero use \((1-\alpha)8/13>1/3\). At one and \(\lambda\ge1/2\), use \(\beta\ge1-\lambda\ge(3/2)(1-r\lambda)\). For \(\lambda\le1/2\), replace the positive part by its argument and complete the square in \(\beta\). The lower bound is
\[
 (1-\alpha)(29/39-\lambda)-(1-\alpha)^2/6-(1-r\lambda)^2/3,
\]
concave with endpoint values \(787/31200,3017/62400\). At a hinge \(1/t=(39\lambda+13\beta-5)/24\), hence \(\lambda\ge16/39\). After clearing factors we need
\[
 12\beta^2\ge(1-r\lambda)[(39-24r)\lambda+13\beta-5].
\]
Use \((39-24r)20/27<5\) and \(12\beta\ge12(1-\lambda)\ge13(1-r\lambda)\). This proves (22).

Marked arrows form disjoint paths and cycles. The signed differences telescope on each. An ordinary unmarked nonsink with successor mass \(b\) retains at least \((t^2-b^2)_+/6\) above its obligations by the preceding rules. At a marked path terminal \(s\to i\to j\), write \(u=x_s,t=x_i,b=x_j\). The endpoint debt is therefore at most \(\min(t,b)^2/6\). The slot \((j,s)\) is a gap counted in \(u_j\) by condition 2 and the sink choice at \(s\). It was unused because \(s\) is a marked tail. These slots are distinct for distinct terminals. In addition \((t-u)_+^2/6\) at \(s\) is unused since \(d_s\ge t>u\) implies \(D(u,d_s)=0\). Together they suffice by
\[
 (t-u)_+^2+6\alpha bu\ge\min(t,b)^2,
\]
obtained by replacing \(t,b\) by their minimum and using \(6\alpha\ge2\). Path initial terms are nonnegative. Summing all payments proves the assertion.

### PROVED · Exact restrictions on a smallest negative set

Take a negative set of minimum cardinality. For every nonempty \(T\subseteq S\), subtract \(C(S\setminus T)\ge0\) from \(C(S)\). With arc masses in \(x\)-units this gives
\[
 9 C(T)<e(T,S\setminus T)+e(S\setminus T,T).
\]
In particular \(G_i<d_i+x(I_i\cap S)\), the underlying induced graph is connected, and every proper component union in the condensation must obtain more incident arc mass than its nonnegative internal cut cost. For an initial or final union only the one possible direction contributes. If \(S\) has more than one component then \(9C(S)\) is the sum of their nonnegative internal costs minus the total intercomponent arc mass. This is the obstruction to deducing strong connectivity just by deleting a component.

**OPEN.** I have no proof that a smallest negative set must be strong, nor a general feedback-vertex-one theorem. Theorem 9 forces either a sinkless internal out-neighborhood or, for every sink choice and allowed marking, an unpaid opposite selected two-path or a terminal conflict. The case of no directed four-cycle only needs the sink condition. A full-set simplification is useful. If every \(O_i\) has a sink, choose it at every vertex. The overlap \(U\) of [Turn 13, Theorem 7](dag_turn13_trackB.md) is zero, so \(0\ge P(1-P)/2+V_1/6\) and \(C(V)=P(P-1)\ge0\). Thus a full-set failure needs a sinkless neighborhood, which contains a directed cycle of length at least four. At \(P<1\), (1) also forces \(\Phi<0,M<0\). A negative proper cut alone would not give that mass premise by this argument.

## 6. BARRIER / KILLED · The excess window for A2

### Theorem 10 · PROVED · A bounded added mass suffices

There are finite strong prime examples with positive equalizers, \(H\) indefinite, every nonempty single cut strictly positive, and
\[
 q\longrightarrow\infty,\qquad q(P-1)\longrightarrow2 .
\]
In particular **no absolute \(\varepsilon>0\)** protects A2 on \(1<P\le1+\varepsilon\) uniformly over all cutoffs. This does not disprove a cutoff-dependent neighborhood.

Use the boundary construction of [Turn 15, (8)](dag_turn15_trackB.md). For clarity take the interval of order \(n=qd+1\) and width \(d\), with \(I\) the last \(d\) vertices and \(S\) the first \(d\). Add \(I\to b\to c\to S\), with all used entries one except \(K_{bc}=1/T,\ T>1\). All diagonals start at zero. The right weights are \(1/d\) on old vertices and \(0,T\) on \(b,c\), and the left has \(T,0\) there. We have \(z_S=h+1/d,\ z_c=q-1+1/d+T\) and \(z>h\) everywhere. The path from \(S\) to \(I\) advances at least \((q-2)d+2\), ensuring girth. The old interval matrix \(A_0\) is invertible by subtracting consecutive rows and using \(\gcd(n,d)=1\). Since \(A_0^{-1}\mathbf1_I=e_0\) and \(0\in S\), the new homogeneous equations force every entry to vanish as well.

Minimize exactly over \(v=\mathbf1_S+u e_c\). The cost is
\[
 \frac h2+\frac q{2d}+T z_c u^2-hT u,\qquad
 u_*=\frac{h}{2z_c},\qquad
 v_*^THv_*=\frac h2+\frac q{2d}-\frac{h^2T}{4z_c}.            \tag{23}
\]
In contrast to sending \(T\) to infinity, put \(d=q,\ T=2+20/q\). Multiplying the minimized expression by \(4qz_c\) gives
\[
 -2(6q^2-56q+61)<0\qquad(q\ge9).
\]
The boundary excess is \(2+21/q\) in \(W\)-units. For fixed \(q\), perturb to
\[
 K(a)=(1-a)K_0+a\operatorname{diag}(\mathbf1_n,4/T,4/T).
\]
The old derivatives obey \(w'_{\rm old}=(1-1/d)\mathbf1/d-w'_b e_0\). The last row forces \(\sum_S w'_i=-3\), so \(w'_b=4-1/d>0\). Reflection exchanges the left and right laws. Both become positive with strict entry bounds for sufficiently small \(a>0\).

For each such perturbation take equal type size \(N\), internal cyclic steps through \(k_i=\lfloor NK_{ii}-1/q\rfloor\) and cyclic offsets \(0,\ldots,\lfloor NK_{ij}\rfloor-1\) on supported pairs. The rounded type matrix has diagonal \((1+qk_i)/(qN)\) and crossed entries \(\lfloor NK_{ij}\rfloor/N\). By continuity choose \(a\) and then \(N\) so the excess changes by less than \(1/q\), preserving the strict signs. This is an existence proof with a terminating rational search, for example dovetail \(a=2^{-j}, N=2^k\) by increasing \(j+k\) and check the displayed strict inequalities. Turn 15, Theorem 1 gives finite strong primeness and exact pullback. Since \(z>h\), all cuts pass strictly by the potential formula below. This proves the sequence claim.

**PROVED · Smaller explicit certificates.** Already \(d=1,T=8\) gives cost \(q-1-2(q-2)^2/(q+8)<0\) for \(q\ge14\). With \(a=10^{-6},N=10^9+1\) the following are exact integer floors on the rounded matrices, with the same rational vector \(u_*=(q-2)/(2(q+8))\).

| \(q\) | types | \(\lfloor10^6 v_*^THv_*\rfloor\) |
|---:|---:|---:|
|14|17|−90,887|
|20|23|−4,142,819|
|31|34|−13,128,139|

The lab checks \(9<W-q<9.001\) and both height minima above \(h\). The formulas for \(K(a),N,k_i\) and offsets specify all integer data.

### Theorem 11 · PROVED · All levels on the boundary family at three and four

At \(q=3,4\) the restriction to the positive-mass labels of this boundary family is positive definite for every \(d\ge1,T>1\). Use the positive comparison vector equal to one on \(S\), \(u_*\) at \(c\), and
\[
 b_0=\frac{h}{2(T+1/d)+h}
\]
on the remaining old labels. Divide each output row of \(H\) by its mass. The \(c\) row is zero. Every old label outside \(S\) has height \(T+h+1/d\), with at most \(d\) of its \(2d\) old neighbors in \(S\). Its output is at least \((T+1/d)b_0-h(1-b_0)/2=0\). Each \(S\) row gives
\[
 h/2+q/(2d)-h(d+1)b_0/(2d)-h^2T/(4z_c)>0.
\]
At four this follows from \(1-1/(T+1)-T/(T+3)>0\) and \(2/d>1/[d(T+1)]\). At three use \(b_0<1/3,\ T/z_c<1\). The symmetric matrix has nonpositive off-diagonals and connected support. Scaling by this comparison vector makes it a graph Laplacian plus nonnegative diagonal with some strict slack, proving positive definiteness. The omitted zero-mass label has limiting diagonal \(z_b>0\) in the mass normalization \(\operatorname{diag}(w)^{-1/2}H\operatorname{diag}(w)^{-1/2}\), and vanishing crossed entries. Hence for each fixed \(d,T\) the same conclusion holds for sufficiently small interior perturbations and sufficiently accurate rounding.

**OPEN.** Uniformity over perturbations with changing \(d,T\), other cores, A2 at three or four in general, and \(P\downarrow1\) for a **fixed** \(q\ge5\). The new family has \(\delta\to2\). Whether failure is possible as \(\delta\to0\) remains unresolved.

### PROVED · An exact cut algorithm including all split types

For an indicator \(u\) the type cost is
\[
 u^THu=\sum_i w_i(z_i-h)u_i+
 h\sum_{ij} w_i R_{ij}(u_i-u_j)_+.                          \tag{24}
\]
In a lift take \(u_i\in[0,1]\) to be the selected fraction of each type. Each biregular pair has uniform endpoint marginals under its incidence measure. Its selected-to-unselected fraction is at least \((u_i-u_j)_+\). Thus (24) is a lower bound for the lifted cost in the same units. Integrate indicators \(\mathbf1_{u_i>s}\) from zero to one. The right side equals the average of the corresponding whole-type costs. As every type cut lifts, the two minimum values coincide.

Equivalently put \(a=H\mathbf1\), use symmetric capacities \(-H_{ij}\) for \(i\ne j\), source capacities \((-a_i)_+\) and sink capacities \((a_i)_+\). Subtract the total source capacity from the cut. Expansion gives the same indicator energy. Clearing denominators, the lab certifies a feasible integer flow and a cut of matching value, allowing the empty cut. A zero minimum certifies nonnegativity, without claiming strictness.

## 7. PROVED · Threshold comparison for the counterexample supports

Use the threshold functional \(V_D(x;b)=\|(b\mathbf1-qAx)_+\|^2+(q/h)x^TFx\). With a uniform mass \(x_i/N\) in each type and the **rounded** matrix \(K_N\), its value is
\[
 N\sum_i(b-q(K_Nx)_i+x_i/N)_+^2
 -\|x\|^2/N+\frac qh x^T(\mathbf1\mathbf1^T-K_N-K_N^T)x.       \tag{25}
\]
Indeed \(qA\) removes the holding entry from \(B\), and \(qF=q\mathbf1\mathbf1^T-B-B^T-hI\). With \(K_N=K+O(1/N)\) the fixed-profile limit is infinite unless \(qKx\ge b\mathbf1\), in which case only the last quadratic term remains, including at ties. The rounding rate matters at a tie. At \(x=w/q,b=1\) for the given rounded matrix the first two terms cancel, giving \(P(qP-2)/h\).

### Theorem 12 · PROVED · Strict passage on interior lifts for every \(b>0\)

The heavy supports (including arbitrarily many consecutive auxiliary labels), the 13-type support at five, the compact ten-type support at three, the two paired transports used here and the interval wraps satisfy the support threshold inequality at every profile. Their interior type limits and the finite lifts used below with \(N>1+qk_i\) pass **strictly** for \(b>0\).

Here are the needed support arguments. Removing arcs only increases the functional. For a substitution, sum each inner functional with threshold \((b-q(A_{\rm out}x)_i)_+\) at block totals \(x\), then add the outer gap term. This proves composition. A sink suffices. For an interval of width \(r\) and order \(n\ge qr+1\) put \(y=(b-qAx)_+\), \(X=\sum x,Y=\sum y\). The disjoint window proof of Turn 12, §5 gives
\[
 x_i\le X-b+\tfrac1q\sum_{j=0}^{q-1}y_{i+jr},\quad
 \tfrac qh(Fx)_i\ge b-\tfrac1h\sum_{j=1}^h y_{i+jr},\quad
 V-b^2\ge(X-b)(b-Y).
\]
The last bound follows by multiplication by \(x_i\), then the first bound and shifted correlations at most \(\|y\|^2\). A failure minimized along its ray would have \(V=bY<b^2\) by differentiation, forcing \(X>b\) by \(Y\ge nb-qrX\), a contradiction. The ray minimum exists since after all breakpoints the quadratic part is nondecreasing. For \(n>qr+1\), equality at \(b>0\) would give \(Y=b,X>b\). Equality in the correlations forces \(y\) invariant by shift \(r\), so at least two coordinates are positive. At every such coordinate the first window inequality must be tight, giving \(x_i=X-b+y_i\). Summing these coordinates exceeds \(X\). Thus slack intervals are strict.

* In the heavy support retain the old interval, transfer the first auxiliary mass to old label zero and discard the other auxiliary labels. Old predecessors of that auxiliary label all point to zero. Every old gap of zero is a gap of the auxiliary label. The new residuals on old labels and the total gap term are bounded by the original ones. This works for chains with any number of intermediate labels as used in the lab.
* At five complete to the six-cycle substitution with blocks \((\{0,\ldots,5\},6,7,8,\{9,11\},\{10,12\})\). The first block is a six-cycle and the last two have arrows \(9\to11,12\to10\). All required arcs of the 13-type support are present.
* In the first paired copy use distance labels \(1,\ldots,q+1\) to the split label \(E\). Its arcs are \(i\to i-1\) for \(i\ge2\), \(1\to E,q+1\), and \(E\to q,q+1\). This is a cycle substitution with \(E,q+1\) forming one two-label block. The sole exit to the second copy is \(E\to E'\). Transfer the mass of \(E'\) to distance \(q\), discard the second copy, and retain the first. The old neighbors of \(E'\) are \(E\) and either distances \(q-1,q\) or \(q,q+1\), all in the closed undirected neighborhood of \(q\). The arc \(E\to q\) pays for the exit. No old residual or total gap cost increases. In compact zero-based labels this transfers 9 to 0 in the first five labels. Interval wraps use composition directly.

For the finite lift complete every used cross block. If any inner threshold is positive, the corresponding slack interval is strict. If all vanish, equality for the exterior at \(b>0\) is impossible since the derivative of \(V-b^2\) in \(b\) is then \(-2b\) at a putative minimum. This proves strictness even for nonuniform weights. For the hard limit let \(A\) be the support. The gap matrix in (25) dominates \(F_A+(h/q)I\), strictly on the diagonal for interior diagonals, while \((b-qAx)_+\le x\) by feasibility. The limit then strictly exceeds \(b^2\) by the support theorem. This also explains why unweighted support passage need not be strict.

**OPEN.** A threshold proof for arbitrary supports is not supplied. The comparison above uses the indicated support folds and substitutions.

## 8. PROVED · Sharp A3 on continuous directed cycles at every cutoff

### Theorem 13 · PROVED · Arbitrary diagonal and arc densities, one-sided

If a terminal strong component is a singleton or a directed cycle with no extra arcs in that component, sharp A3 holds. This includes **every continuous system of order at most \(q+1\)** and every off-diagonal support of maximum outdegree one. In a nontrivial strong cycle equality requires order \(q+1\), full cycle entries and full diagonal entries. No invertibility or left law is needed.

By Theorem 6 work on the terminal cycle, directed from \(i\) to \(i+1\), with \(n\ge q+1\). By (16) compress all columns. Put
\[
 a_i=R_{ii},\quad b_i=1-a_{i-1},\quad
 s_i=w_i-b_i,\quad t_i=w_i/q-a_i,\quad
 \omega=q/(q+1),\quad g_i=w_i b_{i+1}.
\]
Here \(w_i=\max(b_i,qa_i)\), \(s_i,t_i\ge0\), and \(g_i\) is the open flow from \(i\). We have
\[
 \sum(s_i+t_i)=(1+1/q)W-n,\qquad
 w_i-\omega=-(w_{i-1}-\omega)/q+s_i+t_{i-1}.
\]
Thus \(\delta=W-q\ge0\) and
\[
 \sum|w_i-\omega|\le(q+1)\delta/(q-1),\qquad
 \sum s_i+\sum|b_i-\omega|\le(q+1)\delta/(q-1).              \tag{26}
\]
The second follows from \(b_i-\omega=t_{i-1}-(w_{i-1}-\omega)/q\).

**Flow variation.** The height identity is \(w_i(z_i-\mu)=g_i-g_{i-1}\). Define \(L=\sum(g_i-g_{i-1})_+\). Since \(g_i=b_i b_{i+1}+s_i b_{i+1}\),
\[
 L\le\sum s_i+\sum(b_{i+1}-b_{i-1})_+
 \le\sum s_i+\sum|b_i-\omega|\le\frac{q+1}{q-1}\delta.        \tag{27}
\]
For the middle comparison the positive variation is half the absolute variation. If \(0<l\le\min z\), the positive part of \(z-\mu\) is at most one, since \(z=\mu+1-c\) and \(c\ge0\). The two signs carry the same total variation. Consequently
\[
 J_w:=\sum_i w_i(z_i-\mu)^2/z_i
 \le L\left[\frac1{\mu+1}+\frac{\mu-l}{l}\right]
 =\mu L\left[\frac1l-\frac1{\mu+1}\right].                    \tag{28}
\]
By the reciprocal expansion, \(q\mu^2\Phi=2\delta\mu-hJ_w\). Thus it suffices to show \(hL(1/l-1/(\mu+1))\le2\delta\).

**The height floor.** In \(z_i\), the outgoing unused capacity contributes \(s_{i+1}\), the diagonal contributes \(w_i-2a_i\ge0\), and the next \(h\) masses \(w_{i+2},\ldots,w_{i+h+1}\) are gaps. Let their sum be \(B\). Summing \(w_k\ge1-w_{k-1}/q\) gives \((q+1)B\ge qh-w_{i+1}\). Since \(w_{i+1}\le1+s_{i+1}\),
\[
 z_i\ge l_0=h-(q-1)/(q+1).                                  \tag{29}
\]
For \(q\ge5\) we already have \(h(q+1)/[(q-1)l_0]<2\). After clearing denominators the difference has numerator \(k^3+9k^2+20k+4\) at \(q=5+k\). This proves strictness for \(\delta>0\).

For \(q=4\), \(l_0=7/5\). If \(W\le7\), the factor \(h(q+1)(1/l_0-1/(\mu+1))/(q-1)\) is at most \((10/3)(5/7-1/6)<2\). For \(W>7\) use
\[
 \sum w_i/z_i=\frac{W+\sum w_i c_i/z_i}{W-1}
 \le\frac W{W-1}(1+1/l_0)<2,
\]
since \(\sum w_i c_i=W\).

**At three.** For \(n\ge5\) there are at least two consecutive gaps. Their mass is at least \(1+2w_{i+2}/3\ge13/9-2s_{i+1}/9\). Thus \(l=13/9\) suffices in (28). For \(n=4\), resolve the recurrence in (26) through four steps. The most negative coefficient of \(s_j+t_{j-1}\) is \(-1/[3(1-3^{-4})]\), so
\[
 w_i\ge3/4-9\delta/20,\quad
 z_i\ge w_i-2a_i+s_{i+1}+1-w_{i+1}/3
 \ge2/3+4w_i/9\ge1-\delta/5.
\]
For the second bound use \(w_{i+1}=1-a_i+s_{i+1}\), \(a_i\le w_i/3\). For \(0\le\delta\le19/16\),
\[
 (1-\delta/5)^{-1}-(2+\delta)^{-1}<1
\]
by monotonicity and the upper endpoint. This suffices with \(L\le2\delta\). For larger \(\delta\), compression gives \(g_i\le1\). Indeed either \(w_i=b_i\le1\) or \(g_i=3a_i(1-a_i)\le3/4\). Four numbers in \([0,1]\) have positive cyclic variation at most two, by summing absolute differences and halving. Now \(l=2/3\) suffices since \(3/2-1/(2+\delta)<\delta\) at \(19/16\) and the difference in favor of the right side is increasing. This closes the four-cycle as well.

Equality on the compressed cycle requires \(\delta=0\), whence \(n=q+1,\ s=t=0,\ w_i=\omega\) by (26). Any nontrivial compression strictly increases \(\sum w/z\), proving the equality statement. Finally, on at most \(q+1\) vertices a nontrivial terminal component must consist of a spanning \((q+1)\)-cycle, and a chord would create a short cycle. This proves the small-order claim.

**OPEN.** For a branching terminal component the divergence identity still holds, but the product \(b_i b_{i+1}\) in (27) is specific to one successor and predecessor. For a general stochastic system the same reasoning as (28) gives the sufficient condition
\[
 h\left(\frac1{\min z}-\frac1{\mu+1}\right)
 \frac12\sum_i w_i|1-c_i|\le 2\delta .
\]
This is a sufficient test using the two extreme heights. The moment bound (10) retains different information and does not require flow variation.

## 9. PROVED · Exact computational scope

Run in this directory with the supplied offline environment.

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn18_trackB_lab.py
~~~

The lab reuses the read-only Turn 15 matrix constructors, fraction solves and integer comparison witnesses. All searches are in memory. The recorded deterministic run used 57 starts and 421 rounded endpoints, counting repeated outcomes of different objectives separately. There are 42 rounds of 16 numerical proposals per objective. The moves include single-cell inverse updates, fixed-\(R\) column changes, mass transfers within a row and correlated perturbations. The objectives are the smallest mass-normalized A2 eigenvalue, a nested cut sweep, A3, A1, \(M\), scalar Green, the bound (10), and the third step at three. Scalar Green search uses a penalty for an empty boundary. The exact replay treats the empty boundary as zero. Both equalizer signs are required for replay, so the experiments sample a smaller domain than the one-sided theorems.

Starts include base10, Mirror14, Best14, \(S_5\), the two Turn 13 matrices, both paired transports, 22 seeded saturated supports of orders 6 through 16 at three and four, short and longer chains, repeated interval wraps, thin paired systems, compact, small5 and a wider interval at four. The rounded replay uses \(N=1+q10^{22}\) and the integer rule in §6. The cutoff counts were

| \(q\) | 3 | 4 | 5 | 6 | 7 | total |
|---:|---:|---:|---:|---:|---:|---:|
| endpoints |176|126|49|42|28|421|

* **PROVED for these matrices.** A3 and (10) passed on all 421. A1 and \(M\) passed, as did all 176 third-step checks at three. There were 174 nonempty low boundaries and each scalar energy was strictly positive. Every cut minimum including empty was zero, by (24). Eleven full A2 tests failed, all at \(q\ge5\). All 57 endpoints of the thin searches passed A2 with \(0<W-q<1001/10^6\). The latter are the wrap searches at three through seven and the thin paired searches at five through seven.
* **PROVED for the separate replays.** The 43 named and constructed systems printed by the lab include all 20 admissible controls from the control list, the three extra finite controls, both Turn 13 matrices, compact, small5, six heavy systems and ten paired matrices. The table below gives selected floors after multiplication by \(10^8\). The two problematic tight products now have exact zeros. Six further nested heavy matrices passed A2, A3, (10), the scalar, stationary and spectral tests and all cuts. They replace the final label of a four-label auxiliary chain by another heavy chain or by base10, the Turn 13 four-cutoff support or small5 as appropriate. The scaling \(\gamma_i=q K_{ii}P_i\) preserves the compressed outer mass. The threshold fold still discards the entire final block. The lab separately checks 168 rational continuous cycles and 1,165 nonempty finite cuts.
* **Certification method.** Positive rational comparison vectors with strictly positive output certify the nonsingular M-matrix tests, including symmetric positive definiteness. A failure of A2 requires an integer vector with negative rational quadratic value. For stationarity the lab either solves the normalized linear equations exactly or certifies \(z-h+Ru-u>0\) with a rational \(u\), which suffices after averaging. Scalar Green uses an exact high-block solve. The threshold checks include the support incidences, the equalizer and off-equalizer profiles. The all-profile conclusions rely on §7. The lab verifies the signed comparisons, polynomial identities and substitution formulas used above. The general proofs include induction, order arguments and Perron theory beyond these arithmetic checks.

| system | \(\Phi\) | \(B_{\rm mom}\) | \(M\) |
|---|---:|---:|---:|
|base10|13057144|12631646|11135550|
|Mirror14|4745458|4274400|2807380|
|Best14|4867787|4742016|2696418|
|\(S_5\)|23076923|23076923|55939849|
|nested|193806|193787|97592|
|\(C_7^{1,2}[C_4^7]\)|0|0|0|
|\(C_4^{\circ3}\)|0|0|0|
|Turn 13 at three|21099189|18782194|23774538|
|Turn 13 at four|12382429|11857937|18734624|
|compact|1000443|968782|537151|
|small5|20352016|20306424|16006486637|

**OPEN · Remaining separation.** At three, a finite strong full-set failure needs a sinkless out-neighborhood. A smallest continuous A3 maximizing failure must have branching and order at least \(q+2\), with the saturation and height-order restrictions in §4. A3 could still fail at positive excess. Neither the cut proof nor the stationary implication rules that out. The data give no universal sign for A1, A3, scalar Green, \(M\), the third step at three, the moment bound, or arbitrary single cuts.
