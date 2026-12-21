# Turn 46 · Whole-plane UHP in DATG

**OPEN · Scope.** Unrestricted CH at three and at general cutoff remains open here. The results concern whole families and necessary conditions on hypothetical first failures. A sequence of first failures means a uniform asymptotic implication from the indicated finite hypotheses. A single fixed conjecture cannot literally have different least orders. Section 1 specifies the weaker hypotheses under which its asymptotics have independent content.

**PROVED · Conventions and inputs.** A legal digraph is finite, loopless, oriented and has directed girth greater than the integer \(q\ge3\). Rows are tails. Use \(O_i,I_i,F_i\) for exits, predecessors and distinct nonneighbors. Write \(G[x]=x^TGx,\ p(U)=\sum_{i\in U}p_i\) and
\[
 k=q-1,\quad h=q-2,\quad m=qh,\quad N=n-1,\quad J=\mathbf1\mathbf1^T,\quad
 F=J-I-A-A^T,\quad B=I+qA,\quad K=B-J .
\]
For \(w\ge0,\ W=\sum w_i,\ r=b\mathbf1-Aw,\ 0<c<1\), put
\[
 \Phi_c=\|r_+\|^2-\|(r-cw)_+\|^2+(F+(1-c)I)[w]/m-cb^2,\qquad
 \mathcal V(x,b)=\|(b\mathbf1-qAx)_+\|^2+(q/h)F[x]-b^2 .
\]
The orders \(n_\Phi\le n_V\le n_{\rm CH}\) concern a zero at nonzero input with \(0\le b\le W\), a strict negative clipped excess \(\mathcal V\) for \(x,b\ge0\), and \(Kx>0,\ x\ge0\), respectively. Orders can be infinite. We use the minimality and reversal results of [T38](dag_turn38_uhp_datg.md), [T40](dag_turn40_uhp_datg.md), [T42](dag_turn42_uhp_datg.md) and [T44](dag_turn44_uhp_datg.md), and the inverse bounds of [A41](dag_turn41_trackA.md) and [A43](dag_turn43_trackA.md). A prime graph has no proper nonsingleton module, where a module has uniform incidence in each direction with every outside vertex. Saturated means that no further arc can be added legally. Clique restrictions concern the underlying undirected graph. A positive tight law is a probability \(p\) with \(Bp=\mathbf1\), balanced when also \(B^Tp=\mathbf1\). Symbols are local to their sections. The [lab](dag_turn46_uhp_datg_lab.py) checks algebra and finite certificates. Proofs of quantified statements are in the text. Sampled calculations have no role as universal quantifiers.

## 1. PROVED · Branch 1, exposed pairs and erasure gradients

Use the binary minimal failure at \(n_V=n_{\rm CH}<\infty\). We use T44 §3.1, including its allowance for a zero inverse diagonal. With \(H=K^{-1}\ge0,\ e=(1+\mathbf1^TH\mathbf1)^{-1}\),
\[
 p=eH\mathbf1,\quad \lambda=eH^T\mathbf1,\qquad Bp=B^T\lambda=\mathbf1,\qquad
 P=\mathbf1^Tp=\mathbf1^T\lambda=1-e,\qquad p_i,\lambda_i\ge e/k .
 \tag{46.1}
\]
The two clipped tests hold on every vertex erasure. We also use clipped validity on arbitrary legal graphs of the sampled order, which is strictly smaller. More generally the asymptotic proof only needs the equalizers, sums and floors in (46.1) with \(e>0\), the erasure tests, and validity at the uniform input \(x_i=1/s,\ b=1\) for all legal orders \(s\) up to some bound tending to infinity.

### 1.1. PROVED · Sharp variance and a finite change of measure

For a measurable kernel \(0\le D\le1\) on a probability space with zero directed triangle integral, the sharp bound at mean \(a\) is
\[
                    \int D(1-D)\le a-2a^2,\qquad 0\le a\le1/2.       \tag{46.2}
\]
Indeed the positive support has area at most \(1/2\). On independent sampled positions its loopless support has no directed triangles almost surely. On \(s\) positions it has at most \(s^2/2\) arcs, even allowing double pairs. Remove a double pair and use induction since each third position contributes at most two incidences with that pair. Without a double pair the bound is immediate. Divide the expectation by \(s(s-1)\) and let \(s\) grow. Cauchy on the support proves (46.2). The kernel \(2a\,\mathbf1_{x<y}\) on the unit interval attains it and satisfies \(D+D^T\le1\). Thus at \(1/3\) the answer is \(1/9\). A cyclic three-part blowup with all three parts positive has directed triangles.

Put \(\mu_i=1/n,\ \nu=p/P,\ \xi=\lambda/P,\ C_p=\sum(\mu_i-\nu_i)^2/\nu_i,\ C_\lambda=\sum(\mu_i-\xi_i)^2/\xi_i\).
For \(U=B/q\), \(U\nu=U^T\xi=\mathbf1/(qP)\), whence
\[
 \left|\mu^TA\mu+\frac1{qn}-\frac1{qP}\right|
 =|(\mu-\xi)^TU(\mu-\nu)|\le\frac{\sqrt{C_\lambda C_p}}{qP}.       \tag{46.3}
\]
Apply Cauchy with pair weights \(\xi_i U_{ij}\nu_j\) to the two relative errors. This uses both orientations without assuming unweighted regularity. The reciprocity in T44 (I4) controls inverse weights. No mean-square convergence of the weights themselves is needed.

### 1.2. PROVED · Saturation of exposed pairs by stratified sampling

Along any sequence as above with \(ne\ge c_0>0\), fix \(R>1,\ 0<\epsilon<1/4\). Ordinary independent sampling with unrestricted row variance would lose a constant here.

Represent label \(i\) by a space of mass \(\nu_i\). A light label \(np_i\le R\) is a single atom. Each heavy label is a uniform circle. On different labels use \(A\), on light diagonals use zero and within each circle put an arc for positive clockwise displacement strictly below \(1/q\), in units of circumference. Call this kernel \(W_0\). It is binary and oriented. All directed cycle integrals of lengths \(3,\ldots,q\) vanish. A walk crossing between labels projects after contraction to a closed directed walk, and inside a circle the displacements cannot sum to a positive integer. Every row has integral \(1/(qP)+O_q(R/(nP))\) by (46.1). We have \(e\le k/(n+k)\).

Initially separate heavy space from light atoms and bin light atoms by \(np_i\) in ratios \(1+\epsilon\) starting at \(c_0/k\). There are nested coarse and fine partitions refining these bins, with respective conditional block means \(C,D\), such that
\[
       \|D-C\|_2\le\epsilon,\qquad
       \sup_{S,T}\left|\int_{S\times T}(W_0-D)\right|\le\eta(t),      \tag{46.4}
\]
where \(t\) is the coarse size and \(\eta(t)>0\) can be prescribed arbitrarily. Both sizes are bounded independently of \(n\). Given the coarse partition, refine by both sets of each violating rectangle. Each step increases squared projection norm by at least \(\eta(t)^2\) and multiplies size by at most four. If the first test fails at the end, promote the fine partition and repeat. At most \(1/\epsilon^2\) such promotions are possible by orthogonality. These finite recursions give the asserted uniform bounds. Light atoms are never split. All integrals until otherwise stated use the lifted law \(\nu\). The row integrals of \(D\) satisfy the same estimate as for \(W_0\), and \(D+D^T\le1\). Telescoping each simple directed cycle of length \(\ell=3,\ldots,q\) gives integral at most \(\ell\eta(t)\) for \(D\). Fixing the other positions leaves two separate bounded factors against the replaced edge, controlled by averaging over their level sets.

Choose an integer \(s=s(t)\) with \((t+1)/s\le\epsilon^2\), then \(0<\tau=\tau(t)\le\epsilon/\sqrt s\). Call an ordered pair available when \(D>\tau\), an unordered pair exposed when at least one direction is available, and double when both are. Let \(L_0\) denote the double indicator and \(U_0\) the exposed indicator, both symmetric. Choose \(\eta(t)\) small enough that
\[
 \sum_{\ell=3}^q s^\ell\ell\eta(t)/\tau^\ell\le\epsilon^2,\qquad
               (4\eta(t)/\tau^4)^{1/4}\le\epsilon^2 .
\]
For \(q\ge4\), \(\int L_0\le\epsilon^2\), since the four-cycle integral of a symmetric indicator is at least the fourth power of its mean by two applications of Cauchy, and here it is at most \(4\eta(t)/\tau^4\).

Arrange the coarse cells consecutively on a unit interval and divide that interval into \(s\) equal strata. This merely decomposes the law into an average of \(s\) probability laws, splitting atom probabilities if needed. At most \(t\) strata meet more than one coarse cell. Draw \(X_i\) independently, one from each stratum. Exclude loops on positions. With probability at least \(1-\epsilon^2\) the available graph has no directed simple cycle of length \(3,\ldots,q\). Indeed sum the expected cycle products over distinct stratum indices and majorize by the sum over all indices using independent copies even at repeated indices. This is \(s^\ell\) times the corresponding integral. Divide by \(\tau^\ell\) and sum.

For \(d_i=s^{-1}\sum_{j\ne i}D(X_i,X_j)\),
\[
 \mathbb E\sum_i(d_i-1/q)^2
 \le \epsilon^2+t/s+s\big(1/s+O_q((R+1)/n)\big)^2 .               \tag{46.5}
\]
Condition on \(X_i\). Omitting its own stratum costs at most \(1/s\) in the conditional mean. For a nonmixed column stratum use \(C(X_i,X_j)\), constant there, as a predictor. The summed conditional variances after normalization are at most \(\|D-C\|_2^2+t/s\), using the trivial bound one on mixed strata.

On the good event, orient every exposed pair. First discard unavailable entries and increase the remaining fractions on each such pair to total one. The fractional outdegrees are at least \(s(d_i-\tau)\). Round so each row keeps at least its floor. Give each vertex as many demand copies as its floor and match them to distinct incident pairs allowing this tail. Every set of copies has enough neighbors since fractional contributions to its represented vertices sum to at least its size and each pair supplies at most one. The matching follows by augmenting paths, since a failed augmentation would give a deficient reachable set. Orient remaining pairs arbitrarily in allowed directions. This graph is legal, including for \(q=3\) where double availability was permitted.

Write \(a_s\) for the number of exposed unordered pairs divided by \(s^2\), defined even on bad draws. On good draws clipped validity at the uniform input gives
\[
 a_s\le 1/q-1/(2s)+(h/(2q))\sum_i(1-q\,\mathrm{out}_i/s)_+^2 .
\]
The expected last sum restricted to good draws is \(O_q(\epsilon^2)+o_n(1)\) by (46.5), the loss \(\tau+1/s\) per normalized row and the choices above. All sizes are bounded before sending \(n\) to infinity. On bad draws \(a_s\le1/2\). Conversely
\(\mathbb E a_s\ge\frac12\int U_0-1/(2s)\)
by restoring the omitted same-stratum pairs with fresh independent draws. Off exposed pairs \(D+D^T\le2\tau\), while \(\int D=1/q+o_n(1)\). Consequently
\[
 \boxed{\quad\int U_0(1-D-D^T)=O_q(\epsilon^2+\tau)+o_n(1).\quad}   \tag{46.6}
\]
Outside double pairs the integral of \(D(1-D)\) tends to zero in the successive limits \(n\to\infty,\epsilon\downarrow0\). On a singly exposed pair the larger entry has complement at most \(1-D-D^T+\tau\). For \(q\ge4\) the same conclusion holds on the entire square.

### 1.3. PROVED · The new asymptotic bounds

Under the finite hypotheses of §1, for fixed \(q\),
\[
 \boxed{\quad \limsup ne<3/16\quad(q=3),\qquad ne\longrightarrow0
                         \quad(q\ge4).\quad}                       \tag{46.7}
\]
Restrict to a subsequence with \(ne\to E>0\) and both reciprocal variances convergent, possible by (46.1). Lift uniform counting \(\mu\) proportionally within each label. Its density relative to \(\nu\) is bounded by \(k/c_0\). Thus the exceptional integrals in (46.6) are small also under \(\mu\otimes\mu\). Moreover \(\mu^TD\mu=\mu^TA\mu+o(1)\) in the successive limits, where kernel products mean integrals. Indeed the rectangle estimate extends by level sets with loss \((k/c_0)^2\), and the added internal arcs cost at most \(1/n\).

For \(q=3\) the available support has \(\mu\)-area at most \(1/2+o(1)\). Sample \(s\) independent positions now from \(\mu\), and use the double-pair induction of §1.1. The triangle probability is at most \((k/c_0)^3\,3s^3\eta(t)/\tau^3\). By symmetry the ordered support area equals \(\tfrac12\int (U_0+L_0)\,d\mu^2\). Also \(U_0\ge D+D^T-2\tau\). Hence
\[
 \int D(1-D)\,d\mu^2
 \le \tfrac14\int L_0\,d\mu^2+o(1)
 \le \tfrac14(1-2\mu^TA\mu)+o(1).                                \tag{46.8}
\]
For \(q\ge4\) use zero plus \(o(1)\) instead.

To pass through T44 (I2), keep fine light cells of at least \(\sqrt n\) labels. In each put \(w_i\propto1/p_i\) normalized to mass one on the cell, \(z_i=\mathbf e_i-w,\ a_i=p_i/(1-w_i),\ V=A^T\mathbf1,\ \tau_i=qV^Tz_i/N\). At \(x=p-a_i z_i,\ b=1-a_i\tau_i\), let \(J_i^*\) be the squared ordinary residual of row \(i\) plus the squared negative residuals of the other rows. Writing \(\delta_p=e(1+qP/h)\), the exact zero-error form is
\[
 \sum_i\frac{\delta_p/a_i^2+J_i^*/a_i^2+q^2(V^Tz_i)^2/N}{1-w_i}
 \le\sum_i\frac{q^2\|Az_i\|^2+(q/h)F[z_i]}{1-w_i}.              \tag{46.9}
\]
The threshold is nonnegative because \(\tau_i\le q(1-w_i)\) and \(qp_i\le1\) from a predecessor. Such a predecessor exists since \(\lambda_i<1\) and \(B^T\lambda=\mathbf1\). Expansion and division by \(a_i^2(1-w_i)\) cancel the linear terms by \(\sum z_i/p_i=0\) in each cell. The lab checks the identity with the actual erasure excess restored. Here \(w_i=O(n^{-1/2})\), \(|F[z_i]|\le4\). The omitted cells lose at most \(R^{-2}+o_n(1)\) in \(n^{-3}\sum p_i^{-2}\). We have
\[
 n^{-2}\sum_i\|Az_i\|^2\le (1+\epsilon)^2\int D(1-D)\,d\mu^2+
                              \epsilon^2+1/R .                   \tag{46.10}
\]
Indeed the inverse-weighted column mean differs from the uniform mean by at most \(\epsilon\), and the latter minimizes squared error separately at each row. Compare to \(D\) on light by light blocks. On either cell the ratio between the uniform and weighted conditional measures costs at most \(1+\epsilon\), and under the weighted conditional product law the squared error averages to \(D(1-D)\). Charge the heavy rows at most \(1/R\) since they number at most \(n/R\).

Divide (46.9) by \(n^2\) and pass successively in \(n,\epsilon,R\), with \(R\) last tending to infinity. The signed gap term disappears. The two nonnegative terms on the left can be discarded for the uniform bound. At \(q\ge4\) the right side vanishes, impossible. At three let \(C_*\) be the larger limiting reciprocal variance. Apply the construction separately to both orientations, noting that \(\mu^TA\mu\) is unchanged. Jensen gives \(n^{-3}\sum p_i^{-2}\ge(1+C_p)^2/P^2\). Thus (46.3) and (46.8) give
\[
 4 E(1+C_*)^2\le \tfrac94(1-2(1-C_*)/3)=\tfrac34(1+2C_*).
\]
This gives the non-strict bound. At equality both reciprocal variances must vanish and the normalized nonnegative corrections in the retained-cell tests must tend to zero in the same limits. The Gram cap and signed aggregate inequality of A43 were not needed here.

**PROVED · The endpoint is impossible by a trace parity obstruction.** Suppose \(E=3/16\). Take a diagonal sequence of the partitions above with \(R\to\infty,\epsilon\to0\), increasing \(n\) sufficiently fast at each step that the preceding errors tend to zero. Write \(L=L_0,\ G=1-U_0\) and use uniform lifted measure throughout. Equations (46.3), (46.6) and (46.8) force
\[
 \int L\to1/3,\qquad \int G\to1/3,\qquad
 b(x)=\int L(x,y)\,d\mu(y)\ \longrightarrow\ 1/3\quad\text{in }L^1 .
\]
For the last assertion apply (46.9) to **any union** \(J_0\) of retained cells. The error in (46.10) is uniform over those choices when restricting the integral to columns in \(J_0\). Under counting measure \(1/(np_i)\to1\) in \(L^1\) since the reciprocal mean tends to one and \(n^{-3}\sum p_i^{-2}\to1\) by equality. Hence
\[
 (3/4)\mu(J_0)\le (9/4)\int_{J_0} b\,d\mu+o(1).
\]
Take all retained cells with \(b<1/3\), using constancy on cells and vanishing omitted counting mass. The negative deviation vanishes and the mean gives the rest.

Put \(Q(x,y)=\int L(x,z)L(z,y)\,d\mu(z)\). A double path of length two with exposed endpoints creates an available triangle in one of the two orientations. Thus \(\int Q(1-G)=o(1)\) and \(\operatorname{tr}L^3=o(1)\), by the triangle bound above. Since \(\int Q=\int b^2\to1/9\), Cauchy on \(G\) gives
\[
             \operatorname{tr}L^4=\int Q^2\ge1/27-o(1).
\]
All operators here have finite rank. Zero out rows and columns where \(b>1/3+\zeta\), choosing \(\zeta\downarrow0\) slowly enough that their measure vanishes. The traces of powers two through four change by \(o(1)\), by bounding the integrands on tuples touching removed rows. The resulting symmetric kernel has all absolute eigenvalues at most \(1/3+\zeta\) by its row bound. Divide its eigenvalues by that quantity to get numbers \(u_i\in[-1,1]\). Then
\[
 \sum u_i^2\to3,\qquad \sum u_i^3\to0,\qquad
 3-o(1)\le\sum u_i^4\le\sum u_i^2 .
\]
Consequently \(\sum u_i^2(1-u_i^2)\to0\). The terms with \(|u_i|\le1/2\) carry vanishing square mass and the others have total shortfall from unit squares tending to zero. Exactly three terms therefore have absolute value tending to one. Their cubes cannot sum to zero. This proves the strict form of (46.7) without assigning a numerical size to the extra separation.

**PROVED · Consequence for regularity.** Outregularity of degree \(d\) gives \(p=\mathbf1/(1+qd)\) since \(B\equiv I\pmod q\) has nonzero determinant. Thus \(qd\ge n,\ ne\ge n/(n+1)\). The same holds in reverse. This excludes regularity in either direction asymptotically for every fixed cutoff. The next result is finite.

### 1.4. PROVED · Finite exclusion of either regular direction at four

Suppose \(q=4\) and all outdegrees are \(d\). Write \(a=qd-n\ge0,\ v_i=|I_i|\). Erase \(i\), put weight one on every survivor and set \(b=n\). In fact at any cutoff the average clipped excess is
\[
 E_q(a)=\frac{n+a}{q}(q-a)_+^2+
          \frac qh(n-2)(n-1-2(n+a)/q)-n^2 .                      \tag{46.11}
\]
There are \(v_i\) affected rows, and the gap sum loses \(2(N-d-v_i)\). In particular the individual value equals
\(E_q(a)+((q-a)_+^2+2q/h)(v_i-d)\).
This average decreases for \(a\ge0\) when \(n\ge q+1\), by differentiation on either piece. At four \(E_4(1)=-11(n-3)/4<0\), so \(a=0,\ n=4d\). The individual values \(4+20(v_i-d)\ge0\) force all \(v_i=d\). If \(d\le4\), both neighborhoods at any vertex are acyclic. A sink among exits has all its \(d\) exits in the gap, and a source among predecessors has all its \(d\) predecessors there. These sets are disjoint by girth. This requires \(n\ge4d+1\). Hence \(d\ge5\).

**BARRIER · Single-cell test.** In this last balanced regime the uniform-cell version of (46.9) rescales to survivor weights one and \(b=(n+1)(n-1)/n=n-1/n\). Its excess is \(4+(d-1)/n^2\), since the linear term in the threshold change at \(n\) vanishes. Even retaining the full corrections in that particular test does not yield the contradiction.

**PROVED · Vary after erasing.** Put \(C=A^TA,\ R_0=16d^2+4d\). Define a zero-diagonal matrix \(G\) by
\[
 G_{ji}=2(2d-1-F_{ji})-16 C_{ji}\qquad(j\ne i).
\]
For any signed change \(v\) of the survivor weights with \(v_i=0,\ v_j\ge-1\), the clipped excess is bounded above by
\[
 4+2G_{:i}^Tv+v^T(16C+2F)v\le 4+2G_{:i}^Tv+R_0\|v\|^2 .
\]
Indeed the ordinary residual at erasure is \(4A_{:i}\), zero also in the erased row. Include that row's square for the upper bound and use the nonnegative symmetric matrix row sum for the last estimate. Taking \(v=-G_{:i}/R_0\) is feasible since \(G_{ji}\le4d\). Proper validity gives \(\|G\|_F^2\le4nR_0\).

There are at most \(nN/2\) positions supporting \(A^2\). Opposite two-step walks would close in four steps. By Cauchy on their counts, and then on the two Gram matrices,
\[
 2nd^4/N\le \|A^2\|_F^2=\langle C,AA^T\rangle\le\|C\|_F^2.
\]
Center \(C\) by \((d/4)J\), losing \(d^4\) in squared norm, then remove the diagonal, losing \(9d^3/4\). Off the diagonal \(G=-16(C-(d/4)J)-2(J+F)\). Thus
\[
          16\sqrt{d^4-9d^3/4}-4n\le2\sqrt{nR_0}.
\]
Division by \(16d^{3/2}\) gives
\(\sqrt{d-9/4}\le1/\sqrt d+\sqrt{1+1/(4d)}\).
At five the left exceeds \(8/5\) and the right is less than \(9/20+21/20\), and the sides move apart. This contradiction also applies after reversal.

**PROVED · Higher-cutoff finite tests.** Formula (46.11) still applies without inregularity. When \(a=0\) and both directions are regular, the same argument with \(C-(d/q)J\) gives, for \(q\ge4\),
\[
 q^2\sqrt{\left(2nd^4/N-d^4-n d^2(1-1/q)^2\right)_+}
 \le 2(q/h)n+\sqrt{nE_q(0)(q^2d^2+(q/h)(N-2d))}.               \tag{46.12}
\]
Here the correction off the diagonal is \(-(q/h)(J+F)\) and the same feasible gradient step uses the displayed row sum. **BARRIER.** Since \(E_q(0)=((q-1)(q-4)n+2q)/h\), the test has a linear starting excess above four. **OPEN** for a finite exclusion at every higher cutoff, and for general irregular Branch 1. The vanishing assertion (46.7) makes no claim about a bounded-order verification.

## 2. PROVED / OPEN · Two caps, priced outgoing arcs and dense sorting

Use the first-parameter equations of [T44 §1](dag_turn44_uhp_datg.md). In this section \(N=n-1,\ m=q(q-2),\ M=mc,\ \delta=1-c,\ \gamma=1+M,\ D=F+\delta I\). With \(0<c<1,\ w>0,\ W=\sum w_i,\ b'=W-b\), put \(r=b\mathbf1-Aw,\ s=(-r)_+,\ t=(r-cw)_+,\ l=(r+s-t)/c,\ d=w-l,\ z=w+Ml\). Write \(S,T\) for the strict positive supports of \(s,t\), \(E\) for their common complement, and \(s_*,t_*\) for the sums of the errors. At a first zero,
\[
 \mathbf1^Tl=b,\quad
 Dw=M(A^Tl-t),\quad Dz=M(Ad-s),\quad
 A^Tz=b'\mathbf1-cd-s+\gamma t.                                  \tag{C1}
\]
For an induced-minimal failure of \(\Phi_1\ge0\) these hold at the first parameter on its binary support. Recall that
\(\Phi_c=\|r_+\|^2-\|(r-cw)_+\|^2+D[w]/m-cb^2\). Thinning only increases it. The local result below needs neither global minimality nor prior validity of the one-cap inequality.

### 2.1. PROVED · All underlying triangle-free graphs at three

**Theorem 2A.** Choose any collection of marked arcs such that each marked \(i\to j\) has \(O_i\cap O_j=\varnothing\) and the marked tails entering each head form an independent set. One permissible choice is to mark every arc with
\[
             O_i\cap O_j=I_i\cap I_j=\varnothing .
\]
Suppose, for every \(i\), deleting its marked successors destroys all directed cycles through \(i\). Then \(\Phi_1\ge0\) at \(q=3\). This includes **every orientation of every triangle-free underlying graph**, with no order, degree or regularity assumption. Complete substitutions of valid cells and all subsequent deletions and fractional thinnings are covered by T42 §5.3.

**Proof.** Keep the original marks on restrictions. Every strongly connected induced subgraph on at least two labels still gives every row a marked successor, since the row lies on a cycle there. In a minimal induced failure, strong by T44 §1, each marked arc gives \(O_j\subseteq F_i\) by the first intersection test and legality. By (C1),
\[
 3((A^Tl)_i-t_i)=(Dw)_i/c>w(O_j)=b-cl_j+s_j-t_j.
\]
On strong induced sets consider the strict system using *all* inherited marks
\[
 3((A^Ty)_i-\tau_i)+y_j+\tau_j>Y=\mathbf1^Ty
       \quad(i\to j\text{ marked}),\qquad y,\tau\ge0.           \tag{C2}
\]
Indeed \(l,t\) would solve it.

Choose such a set of minimum order. Write \(x=y+\tau\). Because \((A^Ty)_i\le Y-y_i\), each marked arc gives \(x_j>Y+3(x_i-Y)\). At a maximum this forces \(\max x<Y\). Hence every row receives positive \(y\)-mass. A source strongly connected component of the support of \(y\) has at least two vertices. Restriction to it preserves the entire incoming \(y\)-mass on its rows and can only lower \(Y\). All its marked tests persist. Minimality thus forces **every** strict witness on the chosen set to have \(y>0\). In particular a zero \(y_i\) carrying positive \(\tau_i\) cannot obstruct restriction.

Normalize \(Y=1\) and maximize the least left side. The optimum \(L>1\) is attained since the strict witnesses have \(x<\mathbf1\). Linear programming duality gives nonnegative prices \(f_{ij}\) on the marked arcs with sum one. Write \(p_i=\sum_j f_{ij},\ a_j=\sum_i f_{ij}\). The dual bounds are \(a\le3p,\ 3Ap+a\le L\mathbf1\), by collecting the \(\tau,y\) coefficients, respectively. Complementary slackness gives **equality in every row** of the latter bound since every optimal \(y\) is positive.

Put \(V=p^TFp-a^TAp\). Then
\[
 V=\sum_{i,j}f_{ij}\,p(F_i\setminus O_j)
   \ \ge\ \sum_{i,j}f_{ij}\sum_{k\ne i} f_{kj}
   \ \ge\ \|a\|^2-\|p\|^2 .
\]
Indeed two distinct marked tails entering \(j\) are nonadjacent by hypothesis. For the displayed choice the second intersection test at the later tail guarantees this. Neither is an exit of \(j\). The last bound uses \(\sum_j f_{ij}^2\le p_i^2\). In particular \(V\ge0\) independently. Pairing the equal scores with \(2p+a\) and expanding \(F=J-I-A-A^T\) gives
\[
 3(L-1)=2(\|a\|^2-\|p\|^2)-\|p-a\|^2-3V\le0,
\]
a contradiction. This extends the selector charge of A43 §2 to a fractional choice with an extra upper-error variable. The source-component step is essential to the equalities. \(\square\)

**PROVED · Scope with unbounded cliques.** Take a transitive clique \(c_1,\dots,c_h\), \(h\ge3\), independent nonempty layers \(X_h\to\cdots\to X_1\to Y\), and separate independent layers \(R_i\). Use complete indicated joins and add \(Y\to R_i\to c_i\to X_i\) for all \(i\), and \(R_1\to X_h\). Use no other arcs. Every cycle passes through \(Y\) and has length at least four. Every exit set is acyclic. Each arc outside the clique is marked, as can be checked from the consecutive layers and the distinct input and output layers of the clique. Any return through \(c_i\) must pass through \(X_i\), since its exit from the clique is at an index at least \(i\). This proves the hypothesis. With all auxiliary layers of size at least two, every indegree is at least two, so no private successor is available. The case \(h=3\) is \(K_4\)-free.

**PROVED · The freedom to choose marks matters.** For \(h\ge4\) add \(R_h\to X_h,X_{h-2}\) to this construction. The only new cycles pass through \(Y\) and still have length at least four. The added exits in each affected neighborhood give only the internal join \(c_h\to X_h\), so acyclicity persists. The row \(c_h\) now has no exit passing both intersection tests, since \(R_h\) is a common predecessor. Keep all earlier marks except that rows in \(R_h\) now mark just \(X_{h-2}\). This is a sink choice and every return from those rows passes through that layer. The other marked tails at \(X_{h-2}\) are \(c_{h-2}\) and \(X_{h-1}\), nonadjacent to \(R_h\). No other marked fiber gains an internal arc. Theorem 2A still applies.

**OPEN.** A sink of \(O_i\) gives just the first intersection test. Arbitrary acyclic outgoing neighborhoods can lose the internal marked successors needed on the positive-price component. General \(K_4\)-free graphs also allow adjacent incoming tails.

### 2.2. PROVED · An outregular window retaining both error masses

Let every outdegree be \(d_0\), put \(\Delta=\max d_i^-\), \(G=n-c-d_0-\Delta\), \(R_w=\sum_i(\Delta-d_i^-)w_i\). Assume \(n_\Phi<n_{\rm CH}\), so \(\sigma=N-qd_0\ge0\). Then \(R_w>0\) by (C1) and the doubly regular exclusion of T42 (27). Summing the two \(D\)-equations, including the deficits in the second on both sides, gives
\[
 M d_0 b=GW+M t_*+R_w,\qquad
 M\Delta b'=G(W+Mb)+M s_*+\gamma R_w.                           \tag{C3}
\]
Indeed \(z+Md=\gamma w\). The out-ball inequality in T44 (1.11) gives \(G>0\). Set \(\rho=0\) without a clipped-order gap, and otherwise set
\[
 \rho=\sqrt{\delta\,(1+1/(mn))}\qquad(n_\Phi<n_V).
\]
By T42 (26), Cauchy and \(\sum z_i=W+Mb>b'\), we have \(t_*\ge \rho b,\ s_*\ge\rho b'\). In particular
\[
 \frac{G}{M(d_0-\rho)}
 <\frac bW<
 \frac{M(\Delta-\rho)-G}{M(\Delta-\rho+G)},\qquad
 \boxed{G(n-c-2\rho)<M(d_0-\rho)(\Delta-\rho)}.                 \tag{C4}
\]
The positive denominators follow first from (C3). Multiplying out the interval proves the box. Thus the earlier degree-product bound can be applied after subtracting \(\rho\) from **both** degrees and \(2\rho\) from \(n-c\). At three \(G\ge\delta+d_0-\lfloor(d_0-1)/3\rfloor\), by choosing the internal CH row in a successor set. Hence \(b/W>2/(9c)\), improving \(1/(2+9c)\). Along \(d_0\to\infty,\ \sigma=o(d_0)\) the box gives \(\liminf c\ge1/2\), since \(\Delta/d_0\le4/3+o(1)\).

With a sink in each \(O_i\) at three, \(G\ge d_0+\delta,\ \Delta\le d_0+\sigma\). Even dropping \(\rho\) from the error floors gives
\[
 \delta[3d_0(d_0+\sigma)+4d_0+\sigma+\delta]<2d_0\sigma .
\]
There is also an exact exclusion. If a fractional choice of sinks, with total one in every row, has column loads at most \(\min(3,1+\sigma)\), then no first zero is possible. Sum (C2) for \(l,t\) with these prices. The left side is at most \(3d_0b-3t_*+(1+\sigma)b+3t_*=nb\), impossible. This use of (C2) requires only \(O_i\cap O_j=\varnothing\), without any incoming test or component restriction.

**PROVED · Packing discrepancy and support counts.** Let \(u=\sqrt\gamma,\ \alpha=1+u,\ \nu=\alpha c-1,\ H_0=N+\delta-\alpha d_0,\ R=ub+b'\). For *every* packing \(B^T\eta\le\mathbf1\) of mass one, put \(\xi=\mathbf1/n,\ f=\mathbf1-(I+\alpha A^T)\eta,\ X=\alpha(b\mathbf1-Aw)-w\). Collect the coefficients of \(\eta-\xi\) in T44 (1.8), using \(X=\nu l-d-\alpha s+\alpha t\). The result is
\[
 \frac{u\alpha W}{2}\|\eta-\xi\|_1
 \ \ge\ u(\eta-\xi)^TX
 =u f^Tw+\frac{H_0(W+Mb)+(u-\nu)R+
      \alpha(u-1)(s_*+u t_*)}{n}.                               \tag{C5}
\]
Indeed \(\operatorname{osc}X\le\alpha W\) by looplessness. One can retain \(f^Tw\ge(1-\alpha/q)(1-1/q)W\) since every vertex has an exit, so \(\eta_i\le1/q\). The bound applies also to a closest packing in total variation.

In the positive semidefinite form T44 (1.5), take the all-ones direction and threshold velocity \(d_0+x\). This yields, simultaneously for all real \(x\),
\[
 m\{x^2|S|+(x-c)^2|T|\}
 \le n(N-2d_0+\delta)+mn x^2-M(d_0+x)^2.                        \tag{C6}
\]
In particular \(x=cd_0/(n-c)\) minimizes the right side, giving \(n(N-2d_0+\delta-Md_0^2/(n-c))\). **BARRIER.** The degree and packing inequalities allow small positive \(\delta\) with nonzero slack. They do not exclude arbitrary outregular first zeros.

### 2.3. PROVED · Dense sorting with arbitrary masses

**Theorem 2B.** At a global first two-cap zero or a global minimum of clipped excess at threshold one on the first failing order of Branch 2, use \(w,b\) for the actual input and threshold (thus \(w=t,b=1\) in T44 §4). Take any nonempty set \(U\) of rows whose **common** exit set has mass at least \(b\). With \(B_0=V\setminus U,\ L=w(U)\), let
\[
 P=\{i\in B_0:w(O_i\setminus U)<b\},\quad
 K=\#\{w(O_i\cap U):i\in P,\ 0<w(O_i\cap U)<L\}.
\]
Then
\[
 \begin{array}{ll}
 n_V\text{ first failure}: & |U|\le K+1,\quad
          \text{equality requires an underlying clique on }U,\\
 n_\Phi\text{ first zero}: & |U|<K+\omega(U)\quad
          \text{if }U\text{ is not a clique},
 \end{array}                                                    \tag{C7}
\]
where \(\omega\) is the underlying clique number. For a high-slack set with \(s_i\ge a>0\), the common-exit hypothesis holds automatically if \(\sum_{i\in U}(W-b-s_i)\le W-b\), by the union bound. Also \(P\subseteq\{i\notin U:s_i<L\}\). Thus (C7) uses only distinct incoming masses from rows which might unclip. In particular \(K\le n-|U|\), so the second line gives \(2|U|<n+\omega(U)\) in its nonclique case. For instance with \(U\) the whole strict lower-error set and common exits as stated, the first line gives \(2|U|\le n+1\).

**Proof.** On \([0,L)\) sort the exterior incidences as in the pair operation T44 (4.3a). At \(x\) use predecessors with \(L-w(O_i\cap U)\le x\) and successors with \(x<w(I_i\cap U)\), both indexed by exterior labels \(i\). This preserves incidence mass in each direction. A predecessor and successor at the same point have a common old intermediary, since the two corresponding masses sum to more than \(L\). In particular the two sets are disjoint. All points have the original common exits.

Partition at just the \(K\) interior predecessor thresholds from \(P\). In each interval take a record attaining maximum total exterior neighbor weight there and give it the full interval mass. This preserves incoming totals from \(P\), leaves other exterior rows clipped to zero and cannot increase the exterior gap cost, by comparison with the integral. We may subdivide a record into consecutive copies. Join **all** records by a complete transitive order, from earlier to later. Any traversal from an exterior label through consecutive internal vertices of a walk to another exterior label can be projected to a path through one old label. The entering predecessor persists until the final record by nesting. Thus a forbidden cycle projects to a forbidden closed walk of no greater length. Each replacement row still has zero clipped cost.

For Branch 2 only \(K+1\) records are needed and all internal gaps disappear. Fewer labels contradict minimal order. At equality, an internal gap would strictly lower the objective at the same order. For this last assertion choose a minimum value over all graphs of the first order at threshold one, as in the first clipped minimization of T35. Equivalently the unconditional count \(|U|\le K+1\) holds for any negative witness, and the equality assertion uses this minimum-value convention.

For two caps the old internal \(D\)-cost is at least \(\delta L^2/\omega(U)\), strictly so for a nonclique. Indeed \(F[w_U]+\|w_U\|^2\ge L^2/\omega(U)\) by moving mass from a nonadjacent pair to one endpoint without decreasing the arc sum, iterating to a clique, then applying Cauchy. The remaining \(cF[w_U]\) is strictly positive on a nonclique. Split an interval of length \(a\) into \(\lceil a\omega(U)/L\rceil\) equal records. At most \(K+\omega(U)\) records result, of maximum mass \(L/\omega(U)\). Thus the new internal diagonal costs at most \(\delta L^2/\omega(U)\), with no gaps. Strict improvement at no larger order contradicts the minimum order and then the least parameter by continuity. This proves (C7). **OPEN.** Large individual slacks need not supply the required common exits.

### 2.4. PROVED on the sampled matrices · Exact endpoint search

The lab saturates six Hamiltonian starts subject to acyclic outgoing neighborhoods, and six with a distinguished row over a directed square subject to \(K_4\)-freeness. It also tests one rational thinning of each. These are seeded adversarial samples. For each matrix it searches *all induced supports and contact patterns* by T44 (1.12)–(1.13). At an induced-minimal negative endpoint with \(b=1\) one can choose a maximally contacting minimum with
\[
 H=F+3A_E^TA_E-3(P_T A+A^TP_T+P_T)\succ0,\qquad
 Hw=3(A_E^T\mathbf1-\mathbf1_T).
\]
Here \(A_E\) retains the contact rows and \(P_T\) is the diagonal indicator. Positive diagonals require \(\sum_{i\in E} A_{ij}^2>[j\in T]\). We reject an impossible contact principal block or a row with no exit, then use exact positive pivots and back substitution and test the original clips and both stationary value identities.

On the acyclic-neighborhood samples, 103,339 systems survived preprocessing, including 76,057 with nonempty \(T\). Of these systems 1,507 were positive definite and 639 feasible. On the square samples the corresponding totals were 16,563, 10,340, 438 and 226. No feasible column had a strict error or a negative value. These exclusions cover **all inputs on the sampled supports**, with no implication for arbitrary supports. The lab also checks the selector charge on rational distributions in the clique construction and exercises 48 weighted sorting operations, saving 196 labels in total.

## 3. PROVED / KILLED · Local sinks and terminal components at three

Use the actual off-diagonal support of \(0\le L\le I/3+A\), \(p>0\), \(Lp=\mathbf1/3\), \(P=\sum p_i\). Write \(x=p_X\) with zero extension,
\[
 b_i=3P-1-3(L^Tp)_i-3(Lx)_i,\qquad 3C(X)=x^Tb.
\]
Write \(O_i,I_i,F_i\) for the exit, predecessor and gap sets, \(T_i=O_i\cap X\), \(E_i=O_i\setminus X\), \(t_i=p(T_i)\). A selector chooses a sink \(j=\sigma i\) of each nonempty \(T_i\) for \(i\in X\). An empty \(T_i\) makes \(i\) terminal.

### 3.1. PROVED · A clipped allowance at each head

**Theorem.** If a selector exists, then \(C(X)\ge0\) when every rate from \(X\) to its exterior is at most **\(51/61\)**. Under weighted CH on every proper induced set, **\(17/20\)** suffices.

**Proof.** Put \(D=I/3+A-L\), \(\delta=Dp\), \(\delta^X=Dx\), \(\epsilon=D^Tp\). For \(j=\sigma i\) use the notation of T44 (R4)
\[
 z_i=\sum_{r\notin X}L_{ir}p_r,\quad M_i=p((O_i\cup F_i)\setminus X),\quad
 U_i=p((F_i\cap X)\setminus O_j)+\delta_i^X,
\]
\[
 b_i=p_i-p_j+3Q_i,\qquad Q_i=U_i+M_i-z_j+\delta_j^X+\epsilon_i .
 \tag{R10}
\]
A site \(y\in T_j\) is usable for \(i\) if it is terminal or \(\sigma y\not\to i\). Write \(e_i\) for the usable mass (zero for terminal \(i\)), \(Z_y\) for rows using \(y\), and \(X_y=p(Z_y)\). Transfer \(\eta=1/3\) by setting \(b_i'=b_i-\eta X_i+\eta e_i\). The weighted sum is unchanged. By T38 §2.1, in every subset \(S\) of children of \(j\),
\[
 m_i=p(O_i\cap S),\qquad f_i=p(F_i\cap S),\qquad U_i\ge f_i+X_i .
\]
Indeed each row using \(i\) is a gap of \(i\) outside \(O_j\) and cannot be a sibling. T44 (R5)–(R6) give, when \(m_i>0\), some \(k\in O_i\cap S\) with
\[
 m_i\le\alpha(U_i+z_k-z_i-p_i/3),\qquad \alpha=5/3
 \quad\text{or}\quad 3/2\ \text{under proper CH}.             \tag{R11}
\]
This uses the minimum closed score on \(O_i\cap S\), at most \(6m_i/5\) or \(m_i\), respectively. The estimate holds again on every smaller subset. At the claimed rate ceiling \(\lambda\) we have \(z_i,z_j,z_k\le\lambda M_i\) since no successor's exterior exit can hit \(i\).

Define
\[
 r=6/17,\quad d=(1-r)/2=11/34,\quad a=r\alpha=3(1-\lambda)/\lambda,
 \qquad \tau_i=p_i/2+a z_i+d\min(p_i,\alpha z_i).
 \tag{R12}
\]
Suppose the cut is negative. Then \(p(X)<1\) by T38 §2.1. A terminal has \(b_i\ge3X_i\) and \(b_i\ge(3+2p_i)/5\) by T38 (3)–(4). Thus \(b_i'\ge(8/9)(3+2p_i)/5>\tau_i\), using \(z_i\le1/3\) and checking the worst endpoint \(p_i=1,\alpha=5/3\). Mark rows with \(b_i'<\tau_i\). Since
\(\sum_X p_i(\tau_i-b_i')_+>\sum_X p_i\max(\tau_i,b_i')\),
some head \(j\) and its marked children \(S\), of mass \(v\), satisfy
\[
 \sum_S p_i W_i < p_j v-p_j\max(\tau_j,b_j'),\qquad
 W_i=p_i/2+3Q_i-\eta X_i+\eta e_i-a z_i-d\min(p_i,\alpha z_i).
 \tag{R13}
\]
If \(z_j=0\), then \(W_i\ge p_i/2+m_i+f_i/2\) by (R11) and \(z_k\le\lambda M_i\) when \(m_i>0\). When \(m_i=0\) use \((a+d\alpha)z_i\le3M_i\). Counting each sibling pair once gives \(v^2/2\) on the left as a lower bound, impossible.

Divide linear quantities by \(z_j>0\), quadratic ones by its square, so \(z_j=1\). Put \(c_i=M_i-1/\lambda\ge0\) and define
\[
 l_i=\alpha+3(U_i+c_i)-m_i-f_i/2-\eta X_i,\quad
 B_i^*=l_i-a z_i-d\min(p_i,\alpha z_i).
\]
We have \(l_i\ge\alpha z_i\) by (R11) with \(z_k\le1+\lambda c_i\), or directly from \(z_i\le1+\lambda c_i\) if \(m_i=0\). Two estimates follow. First,
\[
 \sum_S p_iW_i\ge v^2/2-(1-r)\alpha v+\sum_S p_iB_i^*
 \ge r v^2/2 .                                                \tag{R14}
\]
The first inequality counts pairs using (R10). For the second, use
\(B_i^*\ge(1-r)(\alpha-m_i-f_i/2)-d p_i\), whose diagonal loss cancels exactly by \(2d=1-r\).

For the other estimate let \(s_i=\alpha z_i\) if \(m_i>0\) and \(s_i=\alpha/2\) otherwise. Put \(L_i^*=B_i^*-(1-r)s_i\), \(G=\sum_S p_iL_i^*\), \(\kappa=1/r\). For \(m_i=0\), \(L_i^*\ge0\) since \(l_i\ge\alpha\max(1,z_i)\). Otherwise (R11) gives
\[
 L_i^*\ge (3-\alpha)U_i-f_i/2-\eta X_i+(\alpha/3-d)p_i,
 \qquad
 \kappa L_i^*\ge(\alpha+1/2)U_i+p_i/2 .
 \tag{R15}
\]
Here \(f_i+X_i\le U_i\), \(\kappa(5/2-\alpha)\ge\alpha+1/2\) and \(\kappa(\alpha/3-d)\ge1/2\).

For \(0\le t<\alpha/2\) take \(R=\{i\in S:s_i\le t\}\), \(n(t)=p(R)\). Every member has \(m_i>0\) in the original fiber. Apply (R11) within \(R\) if there is an exit there. Including the case without such an exit, (R15) yields
\[
 m_i^R+f_i^R/2+p_i/2\le t-s_i+\kappa L_i^*,\qquad
 n(t)^2/2\le\int_0^t n(u)\,du+\kappa G.
\]
For the second inequality sum with weights \(p_i\). Differentiating the square root of twice the right side with a positive regularizer and then removing it gives \(n(t)\le t+\sqrt{2\kappa G}\). Integrate \(v-n(t)\) up to \(\alpha/2\) and complete the square in \(\sqrt G\). This gives
\[
 \sum_S p_i B_i^*\ge G+(1-r)(\alpha v/2-\alpha^2/8-\alpha\sqrt{2\kappa G}/2)
 \ge d\alpha v-\frac{1-r}{8r}\alpha^2.
 \tag{R16}
\]

Finally put \(y=v/\alpha\), \(x_0=p_j/\alpha\). After division by \(\alpha^2\), (R14) and (R16) bound the left side of (R13) below by
\[
 \max\{r y^2/2,\ y^2/2-d y-(1-r)/(8r)\}.
\]
The right side is at most \(x_0(y-r)-x_0^2/2-dx_0\min(x_0,1)\), hence at most
\[
 \max\{(y-r)_+^2/(2+4d),\ (y-r-d)_+^2/2\}.
\]
At \(y=37/25\) the first two lower bounds exceed the larger upper bound by \(551/595000\) and \(5693/3570000\), respectively. Below that point divide by \(y^2\) and use monotonicity of both upper ratios. Above it the second lower bound has larger derivative than either upper bound. This contradicts (R13). \(\square\)

### 3.2. PROVED / BARRIER · The crossing cost at unrestricted rates

For a hypothetical negative cut use the **original** T38 transfer \(\eta_0=4/3\) and its colliding \(j,S\), with \(\tilde b=b-\eta_0 X+\eta_0 e\) (here \(X\) in a vector expression denotes the reverse usable masses). Retain the original row target \(1/3\). Set
\[
 Y=p(Z_j\cap O(E_j)),\quad H=p(T_j\setminus O(E_j)),\quad
 R_k=E_k\cap E_j,\quad \rho=\max_{k\in S}p(R_k),
\]
where \(O(E_j)\) is the union of exits. T38 (6), (8) give internal return mass on average greater than \(t_j/2+5\sum_S p_iX_i/(4v)\), and
\[
 p_j\tilde b_j < p_j^2/2+5p_j\rho/3+25\rho^2/18.
\]
There is a simultaneous lower bound **with crossings allowed**
\[
 \tilde b_j\ge (3+2p_j)/5-24t_j/5+9\delta_j/5+3\delta_j^X+3\epsilon_j
              +5X_j/3+4e_j/3+3(H-Y).                          \tag{R17}
\]
Indeed \(E_j\ne\varnothing\) by T38. Some row of \(E_j\) spends at most \(2p(E_j)/5\) there by the averaging lemma. Its remaining exits lie in \(T_j\) or \(F_j\), missing at least \(H+X_j-Y\) there. Substitute \(p(E_j)=(1-p_j)/3+\delta_j-t_j\) in that row inequality and use T38 (3). Each site counted by \(Y\) supplies a crossing \(x\to\sigma x\to j\to r\to x\) for some \(r\in E_j\).

In this same collision T44 (R9) forces a sibling arc \(i\to k\) with
\[
 \sum_{s\in R_k} p_s(L_{js}+L_{ks}-1)_+
 \ge z_k+z_j-M_i
 > z_i+\tfrac45(M_i-z_j)+p_i/3+f_i/2+
 \tfrac45(e_i+U_i-f_i-X_i)+\tfrac95(\delta_j^X+\epsilon_i).
 \tag{R18}
\]
The first inequality uses \(E_j\cup E_k\subseteq(O_i\cup F_i)\setminus X\). Thus the rate excess itself must fund the listed costs, even if the common support is large. Under proper CH, T38 (12a) separately forces a collision above the \(5/9\) return fraction. **OPEN.** At rate one, (R17) still loses \(3Y\) and (R18) can use the entire common mass. The stronger allowance in §3.1 need not choose the T38 collision. These bounds do not settle all local-sink cuts.

### 3.3. KILLED · Both local tests can fail on a prime with every neighborhood sinkless

**PROVED · A replacement.** If \(s\in F_i\) has \(O_s\subseteq F_i\), then \(p(F_i)\ge1/3\) by row \(s\), so \(b_i\ge p_i\) for every cut by T44 (R1). In particular suppose \(O_i\ne\varnothing\), all its members hit a common \(s\), and each predecessor of \(i\) shares an exit with \(i\). The latter is automatic if every out-neighborhood has no sink. Then \(s\in F_i\) by the loop and triangle exclusions, it cannot hit any exit of \(i\), and if \(s\to y\to i\), a shared exit \(k\) gives \(s\to y\to k\to s\). Thus the replacement applies in this extreme common-target situation, where the local packing optimum is three.

**Construction.** For every odd \(d\ge7\), let \(D\) be the binary-step digraph on \(\mathbb Z/(2^d-1)\) of T44 §2.2. Write \(P_u=\{u+2^j:0\le j<d\}\) for its old neighborhoods. Add a vertex \(i\) and sites \(c_j\) indexed modulo \(d\). Use
\[
 a_j=-7\cdot2^j,\quad W_j=P_{a_j},\quad s=0,\quad y=-9.
\]
Keep the old arcs, add \(y\to i,c_0\), and set
\[
 O_i=\{c_j:j\bmod d\},\qquad O_{c_j}=\{c_{j+2},s\}\cup W_j .
 \tag{R19}
\]
All old neighborhoods induce directed cycles of length \(d\) in the old graph, and distinct ones meet in at most one site by uniqueness of nonzero ordered step differences (their absolute values are below half the modulus and the binary valuation recovers the smaller step).

Here are the arithmetic details. Multiplication by a power of two rotates the steps. The \(a_j\) are distinct since a coincidence would give a positive multiple \(7(2^t-1)\) of the modulus with \(1\le t\le(d-1)/2\), too small. No \(W_j\) contains or hits zero since seven is neither a step nor a sum of two steps (the only wrapped two-step sum is one). It meets \(P_0\) exactly at \(2^j\). Adjacent groups \(W_j,W_{j+2}\) are disjoint since 21 is not an ordered step difference modulo \(2^d-1\). Its magnitude is below half the modulus and an odd positive difference would be one less than a power of two.

Also \(y\notin P_0\cup\bigcup W_j\) and \(0\notin P_y\). At \(j=0\) the residue of \(7\cdot2^j-9\) is above the largest step. For \(1\le j\le d-3\) it is odd and greater than one. At \(j=d-2,d-1\) the residues are \(3\cdot2^{d-2}-8\) and \(2^{d-1}-6\), respectively above the largest step and strictly between consecutive steps. The residue \(y-a_0=2^d-1-2\) has more than two binary ones and cannot be a two-step sum even with wrap. Hence no member of \(W_0\) hits \(y\). Finally \(P_y\cap W_0\) contains \(-7+2=-5=y+4\).

**Verification.** The old graph is legal by the binary digit sum of the modulus. The new cycle is directed since \(\gcd(d,2)=1\). A triangle using both parts would have to return via \(y\), excluded by the preceding arithmetic. In \(O_{c_j}\) the extra sites form the path \(c_{j+2}\to s\to 2^j\) feeding \(W_j\). In \(O_y\) they form \(i\to c_0\to(-5)\) feeding \(P_y\). There are no other extra arcs within these neighborhoods. Every neighborhood is therefore sinkless and underlying triangle-free, excluding a four-clique since a legal orientation of a clique is transitive. The graph is strong via the step one, the return from \(y\) and the exits to \(s\).

The old graph is prime. A proper nonsingleton module there has an external exit by strong connectivity, so has at most \(d\) members. Any pair shares at most one predecessor and one successor, forcing each member to have at least \(d-1\) internal exits and as many internal predecessors, impossible. A module in the new graph intersects the old one in a module. An intersection equal to the old graph forces every new vertex into it, since each sees the old graph nonuniformly. An intersection of size one cannot coexist with a new member since each old vertex has \(d\) old predecessors and a new one has at most one. Distinct new vertices have different exit sets in the old part. This proves primeness.

At \(i\), every probability on its exits loads column \(s\) of \(B\) to exactly three. Its sole terminal target is the entire new cycle. Recall the T44 (R3) coverage rule. To pay the square of a nonsingleton triangle-free target one needs a downstream group of tails containing the target, all choosing a common terminal component in their respective exit sets, with an eligible internal exit at each target site. The \(c_j\) have distinct unique terminal choices \(W_j\), so no downstream tail block contains even two sites of this target. This kills T44 (R3) **as a coverage rule**, including fractional uses. The numerical inequality (R3) remains valid. At \(d=7\) the T42 mixed coverage test also fails. No second share is possible and testing the first shares on the target indicator requires \(16\le7\) as in T44 §2.2.

**PROVED · All cuts for the family.** Row \(i\) is paid by the replacement with \(s=0\). Every old row can use the uniform local packing on its old neighborhood, and \(c_j\) can use the uniform packing on \(W_j\). In either case the internal score is \(4/d\), any other old column costs at most \(6/d\) by uniqueness of two-step sums up to order, and each new column costs at most \(3/d\). Thus every row has \(b_i\ge p_i\) by the replacement or T44 §2.1. In particular weighted CH follows by row scaling as in T42 §1. The obstruction is to weight-independent coverage of a specified row. It cannot be a marked row in this family. **OPEN.** Coverage of all actual marks on arbitrary sinkless four-clique-free primes remains unresolved.

**PROVED · Exact checks only.** The lab checks the 135-vertex witness at \(d=7\) by closing every pair under exterior distinguishers, verifying the terminal groups and all local column prices. It also takes the single crossing control of T44 §2.4, scales \(L\) by \(1,51/61,17/20\) with inverse scaling of \(p\), and checks 36 nonempty selector-fiber subsets across those three laws. It checks (R11) directly where needed, without assuming a global proper-CH test for the control. The finite checks supply no universal inference.

## 4. PROVED · Branch 2 and the two rigidity problems

### 4.1. PROVED · Replacing a signed stationary price at every cutoff

Use the units of T44 §4. In Branch 2, \(n=n_V<n_{\rm CH}\), the clipped excess is
\[
 {\cal D}(x,b)=\|(b\mathbf1-Ax)_+\|^2+F[x]/m-b^2 .
\]
Every proper induced graph has nonnegative excess at nonnegative inputs. In this section \(t\) is a positive clipped minimizer at threshold one, \(y=(\mathbf1-At)_+,\ s=(At-\mathbf1)_+,\ \delta=1-\sum y_i\). Write \(S_0\) for the minimum ordinary excess at this threshold, obtained by omitting the positive-part operation, over signed weights. When this minimum is negative the minimizer is strictly positive by [T35 §1](dag_turn35_uhp_datg.md). All weighted CH tests, including on induced sets in either orientation, hold. Take a sequence with \(n\to\infty\), fixed \(q\), on the negative ordinary face \(S_0=-\delta_0<0\) of T40 §3.2. Write \(x=t_0>0,\ r=\mathbf1-Ax\). The inputs from T40 §3.2 and T42 §3 are
\[
 Fx=mA^Tr,\quad \sum r_i=1-\delta_0,\quad
 \|r_-\|_2^2\le\delta-\delta_0,\quad 0<\delta_0\le\delta=O_q(1/n).
\]
In particular \(\|r\|_1=O_q(1)\) by Cauchy and \({\cal D}(x,1)=-\delta_0-\|r_-\|_2^2<0\).
Also \(\|x\|_1=O_q(1)\). Indeed \(x_j\le1+\|r_-\|_2\) by an incoming arc (first failures are strong). At a row furnished by reverse weighted CH, \(x(I_i)\le(\|x\|_1-x_i)/q\), whereas \(x(O_i)=1-r_i\) and \(x(F_i)\le m\|r\|_1\).

**Theorem 4A.** There is a probability \(p\) such that
\[
 \boxed{\ \|p-r\|_\infty+\|A^T(p-r)\|_\infty=O_q(n^{-1/8}),
       \qquad \|p-r\|_2=o(1).\ }                              \tag{D1}
\]
In particular, every incoming set simultaneously has the right mass up to a uniform vanishing error. A small negative square norm alone would give only an order-one error on dense sets.

**Proof.** Let \(C\) index the largest \(K=\lfloor n^{1/4}\rfloor\) positive coordinates of \(r\), taking all if fewer, and put \(u=r_+\mathbf1_C,\ U=\sum u_i\). Outside \(C\), \(r_i^+=O_q(1/K)\). Set \(k'=\lfloor n^{1/8}\rfloor,\ \tau=n^{-1/2}\). For an arbitrary signed column \(h\) of \(\ell^1\) norm at most one, take \(J'\) to be the \(k'\) largest entries of \(Ah\) off \(C\), and let \(c\) be the smallest selected value. More generally the next estimate works for \(|c|\le1\) and \((Ah)_i\le c\) off \(C\cup J'\).

Move to \(x'=x-\theta h,\ b'=1-\theta c\), where \(\theta\) is the largest step in \([0,\tau]\) keeping \(x'\ge0\). It is positive. At a zero coordinate, proper validity after deleting that vertex implies \({\cal D}(x',b')\ge0\). Otherwise \(\theta=\tau\). Erase a smallest coordinate of \(x'\) and lower \(b'\) by its value \(a'=O_q(1/n)\). All surviving residuals weakly decrease and so does the gap form. Proper validity thus gives \({\cal D}(x',b')\ge-2b'a'\). In both cases the lower bound divided by \(2\theta\) is at least \(-O_q(n^{-1/2})\).

For an upper bound, no row outside \(C\cup J'\) increases its clipped cost. On that union apply
\((z+w)_+^2-z_+^2\le 2z_+w+w^2\) with \(w=\theta((Ah)_i-c)\). The linear contribution on \(J'\) is at most \(O_q(\theta k'/K)\). Using \(|F[h]|\le1\), subtract the negative initial excess as an upper estimate by replacing it by zero. After division by \(2\theta\) we obtain
\[
 h^T(Fx/m-A^Tu)\le(1-U)c+
 O_q(k'/K+(K+k')\tau+n^{-1/2}).                              \tag{D2}
\]
For \(h=0,c=1\) the term on \(J'\) is nonpositive, hence \(U\le1+O_q(n^{-1/4})\). Replace \(1-U\) in (D2) by \(D=(1-U)_+\) at this cost and increase \(c\) to the average on \(J'\). The resulting main term is the maximum of \(h^TD A^T\rho\) over the convex hull of uniform laws on all \(k'\)-subsets off \(C\). Separation from this compact convex image plus an \(\ell^\infty\) ball of radius \(O_q(n^{-1/8})\) now gives a single \(\rho\) with
\(\|Fx/m-A^T(u+D\rho)\|_\infty=O_q(n^{-1/8})\). Indeed a separating functional could be normalized to \(\|h\|_1=1\), contradicting (D2). Normalize \(u+D\rho\) to mass one, changing its mass by at most \(O_q(n^{-1/4})\). Since \(\rho_i\le1/k'\), the pointwise bound follows too. Multiply the sup norm by the bounded one-norm to bound the squared two-norm. This proves (D1).

**BARRIER.** This probability need not be the clipped price \(y/\sum y_i\). The argument neither proves \(\|p-r\|_1=o(1)\) nor asserts \(F[t-t_0]\ge-o(1)\).

### 4.2. PROVED · A common dense bound from four prices and a predecessor set

**Theorem 4B.** At \(q=3\) for outregular Branch 2 sequences of degree \(d\to\infty\),
\[
 \boxed{\quad \limsup (n-1)/d<17/5
  \quad\text{if either }\sum_i s_i=o(d)\text{ or } S_0<0.\quad} \tag{D3}
\]
The second alternative has no clipping or slack hypothesis. In particular this excludes the entire cancellation regime above \(39/10\) in T44 §4.3, regardless of the sign or size of \(F[t-t_0]\).

**Proof.** Suppose a subsequential limit \(L\ge17/5\) exists, finite by T44 §4.1. Use \(x=t,\ y=(\mathbf1-At)_+,\ s=(At-\mathbf1)_+,\ p=y/\sum y_i\) for sublinear slack, or \(x=t_0,\ p\) from (D1) on the signed face. Write \(b=\sum x_i-1,\ B_*=5/3,\ P_i=p(I_i)\). With \(r'=y\) in the first case and \(r'=r\) in the second, and \(s'=s\) or zero respectively, T42 (9) and its ordinary version give
\[
 (N-d)b=(1+3\textstyle\sum r'_i)d+1-\sum r'_i+\sum s'_i,
 \qquad 1+3\sum r'_i-b^2+2x^Ts'=4\|r'\|^2-\|x-r'\|^2 .
\]
Thus \(b\to4/(L-1)\le B_*\). We have, uniformly in the row,
\[
 x(F_i)=3P_i+o(1),\quad x(O_i)=1-p_i+s'_i+o(1),\quad
 x_i+x(I_i)+3P_i=b+p_i-s'_i+o(1).
\]
Here \(s'_i=0\) whenever \(p_i>0\). The first estimate uses the image bound of (D1), without summing any pointwise error over a neighborhood. On averaging the last formula over the \(d\) exits of \(j\), each predecessor term includes \(x_j+3p_j\) and the average price is at most \(1/d\). Thus one gets \(x_j+3p_j\le B_*+o(1)\). If \(i,j\) have a common exit then \(3(p_i+p_j)\le B_*+1-p_i-p_j+o(1)\).

Take subsequential limits \(a\ge v\ge c\ge z\) of the first four prices in descending order and let \(S\) be the limiting sum of squares after the top two. Put
\[
 T=1-a-v,\qquad f=1/8,\qquad l=(1-a)/3\ge4/27>f.
\]
Here \(a\le B_*/3\). The energy identity and the two individual caps imply
\[
   4-B_*^2\le g(a)+g(v)+4S,\qquad
   g(x)=4x^2-(4x-B_*)_+^2 .                                   \tag{D4}
\]
The replacement of \(r'\) by \(p\) costs \(o(1)\) in energy by the two-norm bound.

For every positive-price \(i\), if \(j\) is a sink in \(O_i\), its exits are in \(F_i\), giving \(3P_i\ge1-p_j-o(1)\). Otherwise average
\(1-p_j\le 3P_i+x(O_j\cap O_i)+o(1)\) over a CH packing probability \(B[O_i]^T\eta\le\mathbf1\). Each \(\eta_j\le1/3\) by an internal exit, giving
\[
 9P_i\ge 2+p_i-p(O_i)-o(1),\qquad
 P_i\ge f+p_i/4-o(1).
\]
Thus \(P_i\ge\min(l,f+p_i/4)-o(1)\) and for the first label use \((1-v)/3\) in place of \(l\). Any at most three vertices have a source, so eventually there are at least four positive prices. A source on the top three gives \(c\le\max(T-l,4(T-f)/5)\). The top four either have a source or induce a directed square, since a diagonal of such a square would give a triangle. In the square the first label gets at most \(v+o(1)\) internally. In both cases the remaining tail after four has limiting mass at least
\[
 R=\min\{f,(\min((1-v)/3,f+a/4)-v)_+\}.
\]
Bounding the squares after the third by the fourth price times their mass gives
\[
 0\le c\le\min(v,\max(T-l,4(T-f)/5),T-R),\qquad
 S\le c^2+\min(c,T-c-R)(T-c).                                 \tag{D5}
\]

For \(T<(3-B_*)/4=1/3\) the leaders have disjoint exits eventually. There exists a set \(C'\) of positive-price tail vertices receiving from neither leader, of limiting mass \(P\) (passing to a subsequence) satisfying
\[
               P\ge C_*=\min(l,(5-11T)/8).
\]
Indeed, for leaders \(i\to j\) take the priced vertices of \(I_i\). The sink \(j\) in \(O_i\) gives the bound \(l\), and girth excludes arcs from \(j\) to these vertices. For nonadjacent leaders take their common priced predecessors. Each leader \(i\) has \(p(O_i)\le T-P_i+o(1)\). If it has a sink among its exits this gives \(P_i\ge(1-T)/2-o(1)\), hence \(8P_i\ge2+p_i-T-o(1)\) since \(T<1/3\). The same last bound holds in the sinkless case. Add and subtract \(T\) for the union to obtain \((5-11T)/8\).

Reverse CH in \(C'\) supplies a label with \(P_i\le T-2P/3+o(1)\). Moreover, for every member of \(C'\),
\(P_i\ge f+\eta p_i-o(1)\) with \(\eta=\min(1/4,(l-f)/c)\), taking \(1/4\) at \(c=0\). Weight these inequalities by \(p_i\). Inside \(C'\) each unordered pair is counted at most once, and outside it the available incoming mass is at most \(T-P+o(1)\). Hence
\[
 T\ge f+2C_*/3,\qquad
 S\le \frac{C_*(2(T-f)-C_*)}{1+2\eta}+(T-C_*)^2 .               \tag{D6}
\]
Indeed the internal squared sum times \(1+2\eta\) is at most \(P(2(T-f)-P)\), and the combined bound decreases in \(P\) for \(P\le T\).

**PROVED · Exact continuum certificate.** The lab's dense envelope routine excludes (D4) on the whole domain of (D5)–(D6). Start with \([0,B_*/3]\times[0,1/2]\) in \((a,v)\), trim by \(v\le a,\ a+v\le1\), and bisect the longer interval on an inconclusive bound. On each box use the upper endpoint for each \(g\), increasing through \(B_*/3\). Use upper \(T\), lower \(l,R\) by interval substitution, and hence upper \(c\). The right side of (D5) is increasing in \(T\), decreasing in \(R\), and as a function of \(c\) is increasing up to \((T-R)/2\) and convex thereafter. Test the upper endpoint and the smaller of it and that crossing. When upper \(T<1/3\), also apply (D6) with lower \(C_*,\eta\), checking feasibility first. Its bound increases in \(T\), decreases in \(C_*\le T\), and the numerator is nonnegative by feasibility. Of 1019 visited boxes including internal nodes, the greatest depth is 17. On terminal boxes surviving feasibility the largest upper bound for the right side of (D4) minus its left side is \(-4913/143327232\). All comparisons are rational. This proves (D3).

**OPEN.** The remaining dense range and linear slack outside the signed face are unresolved.

### 4.3. PROVED · No independence hypothesis for terminal cycles at four

**Theorem 4C.** In a nonsingleton saturated prime balanced \(K_4\)-free graph at four, suppose \(M=\max p_i\ge1/9\). At every maximum and in either orientation, if \(R=O_c\) is sinkless and \(a=p(Z)\le D=(1-M)/4\) for \(Z=O(R)\setminus R\), then **no terminal component of \(R\) induces a directed cycle**. Thus if each such side has a cycle component as in T44 (I8), the graph is \(C_5\) or \(C_9^{1,2}\). There is no restriction on the length, overlap or independence number of the second spheres.

**Proof.** The case \(M=1/5\) and the upper bound \(M\le1/5\) follow from T42 §2.2, giving \(C_5\) at equality by primeness. Set
\[
 \delta=D-M,\quad 0<\delta\le M,\quad e=D-a\ge0,\quad R'=I_c,\quad
 W=V\setminus(\{c\}\cup R\cup R'\cup Z).
\]
These parts are disjoint by girth, \(p(W)=D+e\), and no vertex of \(Z\) hits \(R'\). For a purported terminal cycle \(H\) of length \(l\ge5\), set
\(p(H)=M+h,\ A_0=p(R\setminus H)=\delta-h\).
For \(z\in Z\), let \(m_z\) count cycle sites missing \(z\) as an exit. Since every cycle row has just one internal successor and all its other exits in \(Z\),
\[
 s=\sum_{z\in Z}p_zm_z=\frac{5(M+h)-lM}{4}-le\le5h/4-5e.
\]
Hence \(0\le h\le\delta\), and \(h=0\) forces identical exterior exits on \(H\), a forbidden module by saturation (T42 §2). Let \(C=\{z:m_z=0\}\) and \(U=\{z:m_z\ge3\}\), with masses \(j,u\). Then
\[
 j\ge a-s\ge D-5h/4>0,\qquad u\le s/3.
\]
Any vertex of \(Z\) hitting a cycle site must miss that site and its next two successors by girth, so belongs to \(U\). Also for every \(z\in C\), \(O_z\cap Z\subseteq U\). Indeed a vertex hit by all but at most two sites receives from two consecutive sites, forming a four-clique together with \(z\) if adjacent to it.

Fix \(z\in C\), and put \(t=p(O_z\cap R)\), \(v=p(O_z\cap Z)\), \(W_0=W\setminus O_z,\ w=p(W_0)\). Since \(O_z\) avoids \(c,R',H\), balance gives
\[
 w\le e+t+v\le e+A_0+u\le\delta-7h/12<D/2 .
\]
Let \(Y\) consist of members of \(R'\) hitting \(H\). For \(y\in Y\), one has \(I_y\subseteq R'\cup W_0\). In particular an incoming arc from \(O_z\cap W\) would complete a directed four-cycle through \(H,z\). Every \(I_y\) has mass at least \(D\). Adjacent members of \(Y\) would have disjoint predecessor sets inside \(R'\), since \(R'\) is underlying triangle-free. This would force \(2(D-w)\le D\), impossible. Therefore \(Y\) is independent, and \(p(Y)\le w\) by the same incoming requirement, also true for empty \(Y\).

Average the external incoming mass of cycle sites uniformly. Its value is
\((1-5(M+h)/l)/4\ge D-h/4\).
A vertex of \(R\setminus H\) or \(R'\) can hit at most half the cycle, since two consecutive hits give a four-clique with \(c\). No exit of \(z\) hits \(H\), by directed triangle exclusion. Count the sources in \(\{c\},R\setminus H,R',W,Z\) respectively to get
\[
 D-h/4\le M+(A_0-t)/2+w/2+w+(u-v)
 \le M+A_0/2+t+3(e+u)/2
 \le M+A_0/2+t+5h/8.
\]
Consequently every \(z\in C\) has \(t\ge\delta/2-3h/8\). Since \(t\le A_0\), this forces \(h\le4\delta/5\), so \(j\ge D-5h/4\ge M\).

Finally, if \(x\in R\) receives from \(C\), it cannot hit \(H\). Its exits in \(Z\) miss all of \(I_x\cap C\). Since \(p(O_x)\ge D\ge a\), this gives \(p(I_x\cap C)\le p(O_x\cap (R\setminus H))\). Weight by \(p_x\) and sum. The underlying graph on \(R\setminus H\) is triangle-free, so its total weighted arc mass is at most \(A_0^2/4\). Indeed degrees in mass at the ends of each edge sum to at most \(A_0\), and Cauchy on the weighted degree sum gives the bound. We obtain
\[
 j(\delta/2-3h/8)\le A_0^2/4\le j A_0/4,
\]
impossible since \(2\delta-h>0\). This proves the exclusion. T44 (I8) supplies a side under consideration for every noninterval, and four-clique exclusion leaves only the stated intervals.

**OPEN.** A surviving noninterval at this mass must have a nonexpanding sinkless side with every terminal component more complicated than a directed cycle. The proof uses the exact one-successor count on \(H\).

### 4.4. PROVED · Forward cycles force reverse defects at three

Assume saturation, primeness, underlying four-clique exclusion and positive probabilities \(Bp=B^T\lambda=\mathbf1\) at three. Put \(g=B^Tp-\mathbf1,\ g'=B\lambda-\mathbf1\). Fix a terminal cycle component \(H\) of \(R=O_i\), of length \(l\ge4\), and set \(Z=F_i,\ d_i=p_i+g_i\). As in §4.3 let \(m_z\) count cycle sites missing \(z\), \(C=\{z\in Z:m_z=0\}\), \(U=\{z\in Z:m_z\ge2\}\). Then
\[
 s=\sum_{Z}m_zp_z=(4p(H)-ld_i)/3,\qquad
 p(C)\ge (1-d_i)/3-s,\qquad p(U)\le s/2.
\]
In particular every marked row (\(d_i>p_i/2\)) of mass at least \(2/17\) with such a component has \(C\ne\varnothing\), by \(p(H)\le(1-p_i)/3\).

For every \(z\in C\) one has the simultaneous test
\[
 \boxed{\quad -g'_z\ge 1-\lambda_z-4\lambda_i-g'_i+
       (3-8/l)\lambda(H)-6\lambda(U)+3\lambda(O_z\cap U).\quad} \tag{D7}
\]
Indeed average the external incoming mass of the cycle measured in the **reverse** law. It equals \((1-4\lambda(H)/l)/3\). The vertices of \(R\setminus H\) and \(I_i\) can hit at most half the cycle each, by four-clique exclusion. Vertices of \(Z\) hitting a cycle site miss that site and the next, by girth. Also \(O_z\cap Z\subset U\) by two consecutive common hits, and no exit of \(z\) can hit \(H\). Therefore the average is at most
\[
 \lambda_i+\tfrac12\lambda(((R\setminus H)\cup I_i)\setminus O_z)
              +\lambda(U\setminus O_z).
\]
Use \(3\lambda(O_j)=1-\lambda_j+g'_j,\ 3\lambda(I_j)=1-\lambda_j\) and \(O_z\cap(\{i\}\cup H)=\varnothing\) to obtain (D7). One can also bound \(2\lambda(U)\le s\max_{u\in U}\lambda_u/p_u\), with zero for empty \(U\).

Take \(\gamma_z\) to be the largest right side of (D7) over all applicable forward rows and components, using zero for an absent test when taking positive parts below. With the **reverse** notation of T44 (I9)–(I10), every assignment of marked rows having sinks to fibers \(S'_j\) of masses \(v'_j\) satisfies
\[
 \sum_{i\in B'_0}\lambda_i(U'_i-\lambda_i/2)
 \ge \frac12\sum_{j:v'_j=0}\lambda_j^2
 +\sum_{j:v'_j>0}\frac{\sum_{z\in S'_j}\lambda_z(\gamma_z)_+^2}{2v'_j}
 +\sum_z\lambda_z(\gamma_z-\lambda_z/2)_+ .                     \tag{D8}
\]
In reverse a row is marked if \(\lambda_i+g'_i>\lambda_i/2\), and \(S'_j\) is the set of marked rows selecting the same full sink \(j\). Here \(B'_0\) consists of marked reverse sinkless rows, and \(U'_i\) is the available reverse bound in (I9), or the actual \(\lambda_i+g'_i\). This follows directly from (I10), since \(\gamma_z>\lambda_z/2\) forces an unmarked reverse row. Interchange the laws and transpose for another simultaneous inequality. Thus forward miss costs charge the opposite budget even when the two sets of marked vertices differ completely. Taking a maximum at each target avoids any assumption of disjointness.

**OPEN.** (D7)–(D8) leave possible overlap of high reverse costs and rows with large missed mass. They do not prove automatic balance at three.
