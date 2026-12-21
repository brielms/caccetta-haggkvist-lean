# Turn 29 · First failures, saturated spectral survivors and repayment

**OPEN · Whole-plane CH.** I do not obtain the full conjecture or a counterexample. Neither first-order branch is eliminated. The new proofs and counterexamples have no upper bound on degree. The [exact lab](dag_turn29_uhp_datg_lab.py) checks the finite examples and polynomial certificates. All statements here are independent of SNC.

**KILLED.** Saturation, primeness, a sinkless out-neighborhood and density approaching \(1/3\) together still do not force the proposed spectral obstruction. The new family has \(n=3r+5\), passes the entire signed border, and is excluded by the row test. Also, full weighted CH in both directions allows a negative signed Schur complement and signed equalizer mass below one.

**PROVED.** At equal first orders the inverse is constrained on both rows and columns. A zero diagonal forces the balanced deletion itself to be prime, even excluding every proper connected nonsingleton module in its undirected graph. At strictly different orders two packing polytopes are strictly separated by the stationary defect, and a transformed matrix is strictly copositive when \(K\) is invertible. For singleton repayment I eliminate the fractional links exactly and prove every cut with independent recipient-side heads under the hypotheses of §6. For local cuts I give an explicit surplus allocation and a bound on negative fibers that works even for chains of negative rows. These tests settle all 32 earlier crossing examples.

## 1. Which hypotheses are automatic?

Use a loopless oriented graph with directed girth \(>q\ge3\), tail rows \(A\), order \(n\), arc count \(N\), minimum outdegree \(r\), \(h=q-2,\ m=qh\). Let \(O_i,I_i,F_i\) denote successors, predecessors and distinct gaps. Write
\[
 F=J-I-A-A^T,\quad B=I+qA,\quad K=B-J,\quad
 V(x;b)=\|(b\mathbf1-qAx)_+\|^2+(q/h)x^TFx .
\]
The threshold assertion is \(V(x;b)\ge b^2\) on \(x,b\ge0\). A strict weighted CH witness has \(x\ge0,\ Kx>0\). Ordinary failure \(n\le qr\) gives one at unit weights. Conversely discard zero coordinates, approximate a strict vector by rational weights and then a large multiple by positive integers \(a_i\equiv1\bmod q\) with bounded rounding errors. Strictness gives \(Ka\ge\mathbf1\). Replace each vertex by the cyclic interval of order \(a_i\) with steps \(1,\ldots,(a_i-1)/q\), using complete joins on old arcs. Projection of a cycle using joins and the step bound inside each interval show that the lift is \(q\)-free. Its minimum outdegree is at least its order divided by \(q\). Thus the weighted and ordinary existence questions agree, though their minimum orders can differ.

Use \(n_{\rm CH}\) for the minimum **weighted** order, \(n_V\) for the minimum threshold order, and infinity if none exists. At a pure weighted minimum every strict vector is positive. A kernel direction signed to reach a zero weight would contradict this. A negative entry of an inverse column would do the same by adding a multiple of that column. Hence \(H=K^{-1}\ge0\). With
\[
 U=B^{-1},\quad p=U\mathbf1,\quad\lambda=U^T\mathbf1,\quad
 P=\sum p=\sum\lambda,\quad e=1-P,
\]
rank-one inversion gives \(e=(1+\mathbf1^TH\mathbf1)^{-1}>0,\ p=eH\mathbf1>0,\lambda=eH^T\mathbf1>0\). Since \(Bp=\mathbf1\), the excess at \(p,1\) is \(-e(1+qP/h)<0\). Thus \(n_V\le n_{\rm CH}\). If both are infinite there is no first failure. From now on \(n_V<\infty\).

**Two qualifications.** It is \(B\equiv I\pmod q\) and \(K\equiv I-J\pmod q\). Full weighted CH gives \(P\ge1\) when \(p\ge0\) or \(\lambda\ge0\). The signed scalar \(P\) needs a separate argument without those signs. Section 3 gives the exact forbidden interval available at a first failure and counterexamples to the implication from weighted CH alone.

### First-order tools used throughout

Fix any first threshold failure. A minimum at \(b=1\) exists by capping coordinates at \(1/q\), which keeps every affected residual zero and cannot increase gap cost. All weights at any minimum are positive by deletion. Set
\[
 y=(\mathbf1-qAx)_+,\quad s=(qAx-\mathbf1)_+,\quad X=\sum x,\quad
 Y=\sum y=1-\delta.
\]
Differentiating and pairing with \(x\) give \(Fx=hA^Ty\), \(Y=V(x;1)<1\). Put
\[
 D=F+mA^TA,\quad L=(q/h)D,\quad v=A^T\mathbf1,\quad
 G_*=\begin{pmatrix}L&-qv\\-qv^T&n-1\end{pmatrix},\quad
 L_0=L-q^2vv^T/(n-1).
\]
For signed \(z,b\), first choose the simultaneous sign with \(b\ge0\). Put \(\rho=\max_i(-z_i/x_i)_+\). If \(\rho x+z\) has a zero, deletion at threshold \(\rho+b\) gives
\[
 (z,b)^TG_*(z,b)\ge\delta(\rho^2+2\rho b).                           \tag{1}
\]
Indeed upper bound each translated residual square by the ordinary square of \(\rho y_i+b-q(Az)_i\). Stationarity cancels the mixed weight term. At \(b=0\) choose a sign giving \(\rho>0\), so \(D\succ0\). Minimizing in \(b\) shows that \(L_0\) is PSD on every coordinate hyperplane and strictly positive on mixed-sign vectors. On centered \(z\ne0\), with \(\Pi=I-J/n,\ A_0=\Pi A|_{\mathbf1^\perp}\), this yields
\[
 \|(mA_0-I)z\|^2>(q-1)^2\|z\|^2+\frac{m^2(v^Tz)^2}{n(n-1)}.          \tag{2}
\]
Expand \(h^2L=(mA-I)^T(mA-I)-(q-1)^2I+mJ\) and remove the mean. Dropping the last term leaves the same strict minimum-singular-value floor for the adjoint.

Write
\[
 a=hD^{-1}v,\quad R=I-mAD^{-1}A^T,\quad r_0=R\mathbf1,\quad
 S=\mathbf1^Tr_0-1 .
\]
Completing the ordinary square at score vector \(\mathbf1+s\) gives optimizer \(a+hD^{-1}A^Ts\) and value \((\mathbf1+s)^TR(\mathbf1+s)\). Choose a minimizing pair with the fewest free positive slacks \(J_0=\{i:s_i>0\}\). The joint quadratic on weights and free slacks has positive definite Hessian up to the factor two. Two-sided variation gives PSD, and following a null line to the first weight or slack zero contradicts deletion or the support choice. Consequently
\[
 R[J_0,J_0]\succ0,\quad F+mA_{\bar J_0}^TA_{\bar J_0}\succ0,\quad
 r_{0,J_0}+R[J_0,J_0]s_{J_0}=0,\quad S+r_0^Ts<0.                    \tag{3}
\]
For \(S\ge0\) the support must contain a row with \(R_{ii}>0,\ r_{0,i}<0\). If \(S<0\), (1) forces \(a>0\). Minimization with \(z_i=0,b=1\) gives \(S+a_i^2/(L^{-1})_{ii}\ge0\). The block inverse with upper block \(L^{-1}+aa^T/S\) is therefore entrywise nonpositive by Cauchy. These arguments also work under just validity on the single vertex deletions.

## 2. PROVED · Equal finite orders, two orientations at once

Every pure minimum, its reverse, and every graph obtained by deleting arcs while retaining a strict witness have all smaller threshold assertions available. Arc deletion itself only increases \(V\) at each nonnegative input. The reverse is a pure minimum by \(H^T\ge0\). The ordinary excess at \(p\) is strictly negative, so \(S<0\) in each orientation.

### Both hyperplane families and the projected graph bound

Write \(\alpha=(q-1)/h\). For \(d=Kz,\ \tau=b-\sum z\), the ordinary excess is
\[
 \|d\|^2-2\alpha d^THd-2\tau\mathbf1^Td+(n-1)\tau^2 .
\]
This uses \(qF=h(J-I)-K-K^T\). Thus
\[
 L_0=K^TMK,\qquad M=I-J/(n-1)-\alpha(H+H^T).                         \tag{4}
\]
The inertia of \(M\) is \(n-1\) positive and one negative by eliminating either block of \(G_*\). The **same** \(M\) is PSD on all \(2n\) hyperplanes normal to rows and columns of \(H\), by (1) in each orientation.

Set
\[
 \begin{gathered}
 Z=U-p\lambda^T/P=H-p\lambda^T/(eP),\quad X_p=\operatorname{diag}p,\quad
 C=n/(n-1)+2\alpha P/e,\quad \bar\lambda=\lambda/P-\mathbf1/n,\\
 W=\Pi-\frac n{n-1}\bar\lambda\bar\lambda^T-\alpha(Z+Z^T),\quad
 g=\alpha(p-\lambda)/e-n\bar\lambda/(n-1),\quad v_k=eZ[k,:]^T/p_k .
 \end{gathered}
\]
Use \(d\mapsto d-(eH[k,:]d/p_k)\mathbf1\) in (4). Expansion gives
\(W+v_kg^T+gv_k^T-Cv_kv_k^T\succeq0\).
The \(p_k/P\) average gives \(W\succeq Ce^2 Z^TX_p^{-1}Z/P\). Since \(ZB\Pi=\Pi,\ \Pi B^T\bar\lambda=-q\Pi v/n\), this is exactly
\[
 \boxed{\Pi L_0\Pi=\Pi B^T\Pi B\Pi-\alpha\Pi(B+B^T)\Pi
       -\frac{q^2}{n(n-1)}\Pi vv^T\Pi
       \succeq\frac{Ce^2}{P}\Pi X_p^{-1}\Pi .}                      \tag{5}
\]
Simultaneously transpose the graph and interchange \(p,\lambda\) throughout. In particular (2) has an additional lower charge \(h^2Ce^2\sum z_i^2/p_i\,/P\) in the weak inequality, and the transposed version has the analogous charge with \(\lambda\). This is stronger than simply transposing the unweighted singular floor.

For a centered \(d\ne0\), \(a_-=-\min_k v_k^Td,\ a_+=\max_k v_k^Td\) are positive by rank and zero weighted mean. The two extremal rows give
\[
 -\frac{d^TWd-Ca_-a_+}{a_+}
 \le 2g^Td-C(a_+-a_-)\le
 \frac{d^TWd-Ca_-a_+}{a_-}.                                         \tag{6}
\]
Use both orientations, for instance at \(d=p-\lambda\) when nonzero. In the second test \(g\) becomes \(-\alpha(p-\lambda)/e-n\bar p/(n-1)\), and the extrema now use normalized columns.

### A clipped inverse inequality on every proper support

For any \(0\ne t\ge0\) with a zero entry write
\[
 w=Ht,\quad \sigma=\mathbf1^Tw,\quad
 \mu=\min_k w_k/p_k,\quad z=w-\mu p,\quad b=\sigma-\mu .
\]
Then \(Bz=b\mathbf1+t\), so \(b\ge0\) at a zero of \(t\). The vector \(z\) has a zero and is nonnegative. Put \(c=p+(q-1)\lambda,\ d_0=e(qP+h)\). The exact deletion inequality is
\[
 \boxed{2\mu c^Tt-d_0\mu^2\ \ge\
       2t^THt+h\left(\|z\|^2-\|(z-t)_+\|^2\right).}                   \tag{7}
\]
Indeed the left side minus the right is \(h(V(z;b)-b^2)\) by \(qF=qJ-hI-B-B^T,\ \sum z=b+e\mu\). One may add \(h(z_i-t_i)_+^2\) at a deleted zero, which here vanishes. Dropping the nonnegative final loss and solving the quadratic gives
\[
 (c^Tt)^2\ge2d_0 t^THt,\qquad
 (Ht)_k\ge p_k\,\frac{2t^THt}{c^Tt+\sqrt{(c^Tt)^2-2d_0t^THt}} .        \tag{8}
\]
These are simultaneous with the column version, even when the two minimizing labels differ. In particular define \(r_i\) by the fraction at \(t=e_i\) and \(s_i\) by the reversed fraction. Then \(H_{ji}\ge\max(p_j r_i,\lambda_i s_j)\) for every entry. Also \(\sum r_i,\sum s_i\le1/e\). When \(H_{ii}=0\) the corresponding lower bound is zero.

### Fusion with arc minimality and arithmetic

Reduce arcs as above until no strict witness survives a further deletion. For \(i\to j\), if \(qH_{ji}<1\), the inverse after deletion is \(H+qH[:,i]H[j,:]/(1-qH_{ji})\), a nonnegative matrix giving a strict witness on multiplication by \(\mathbf1\). Thus \(qH_{ji}\ge1\). The threshold and the unrefined degree bounds are also recorded in the local corpus checkpoint *Arc deletion, inverse thresholds, and the equality endpoint* and [Turn 2](dag_turn2.md).

Let \(D_0=|\det K|,\ \varepsilon=\operatorname{sgn}\det K\). Since \(\operatorname{adj}(I-J)=(1-n)I+J\), off-diagonal entries of \(D_0H\) reduce to \(\varepsilon\bmod q\). In particular they are strictly positive. A zero diagonal requires \(n\equiv2\bmod q\). Put \(b_0=[-D_0]_q\), least nonnegative residue. Then each arc satisfies \(qH_{ji}\ge1+b_0/D_0\). An exact endpoint requires \(n\equiv1\bmod q\), so is impossible in the zero-diagonal case. The diagonal equations of \(KH=HK=I\) now give
\[
 \lambda_i/e\ge H_{ii}-1+(1+b_0/D_0)d_i^+,\quad
 p_i/e\ge H_{ii}-1+(1+b_0/D_0)d_i^-,\quad
 P/e\ge\operatorname{tr}H-n+(1+b_0/D_0)N .                          \tag{9}
\]
These use the full coefficient of each degree.

Here is a joint trace restriction which charges concentrated inverse entries even if they do not occur on arcs. Define
\[
 L_{ji}^{\rm low}=\max\{p_jr_i,\lambda_i s_j,\ [i\to j](1+b_0/D_0)/q,
                    [i\ne j][\varepsilon]_q/D_0\},\qquad
 u_{ji}=(L_{ji}^{\rm low}-p_j\lambda_i/(eP))_+ .
\]
For a nonnegative vector \(u\) with \(k\) positive coordinates put
\(J_*(u)=\|u\|^2+(\sum u)^2/(n-k)\), excluding \(k=n\) as impossible. Since \(Z\) has zero row and column sums, its corresponding squared norms are at least \(J_*\) on the respective rows and columns of \(u\), by Cauchy on the remaining entries. Taking traces in both versions of the averaged inequality yields
\[
\begin{split}
 2\alpha\left(\operatorname{tr}H-\frac{p^T\lambda}{eP}\right)
 +\max\left\{
 \frac n{n-1}\|\bar\lambda\|^2+\frac{Ce^2}P\sum_j J_*(u_{j,:})/p_j,\
 \frac n{n-1}\|\bar p\|^2+\frac{Ce^2}P\sum_i J_*(u_{:,i})/\lambda_i
 \right\}\le n-1 .                                                   \tag{10}
\end{split}
\]
Each row of the lower matrix must also sum to at most \(p_j/e\), each column to at most \(\lambda_i/e\). Equations (5)–(10) give tests using the same graph. Arc minimality is not automatically preserved by saturation.

**OPEN.** These restrictions do not prove a contradiction for a strictly positive inverse. Section 5 treats the zero diagonal.

## 3. PROVED / KILLED · The earlier threshold order

Suppose \(n_V<n_{\rm CH}\). Every graph of this order and every smaller graph satisfies weighted CH in both directions. Thus \(n\ge qr+1\). The linear alternative for the convex hull of the columns of \(K\) and the open positive orthant, and its transpose, supplies nonempty polytopes
\[
 \mathcal P=\{w\ge0:\mathbf1^Tw=1,\ Bw\le\mathbf1\},\qquad
 \mathcal Q=\{\eta\ge0:\mathbf1^T\eta=1,\ B^T\eta\le\mathbf1\}.
\]
A weak witness \(Kz\ge0,\ z>0\) must be an equality. Indeed pairing with \(\eta\) forces \(B^T\eta=\mathbf1\). Every coordinate of \(B^{-T}\mathbf1\) reduces to one modulo \(q\) since \(\det B\equiv1\), hence \(\eta>0\). Pair again. The transpose statement is identical.

### A strict stationary separator even with inactive rows

Put \(u=x+hy,\ f=Kx=(1-X)\mathbf1+x-y+s\). Then
\[
 \boxed{K^Tu+(q-1)f=h(\delta\mathbf1+s).}                            \tag{11}
\]
Expand using stationarity and \(qAx=\mathbf1-y+s\). More generally the error on the right is \(-q(Fx-hA^Ty)\). Both \(f\) and \(K^Tu\) must change sign. An everywhere nonpositive vector would make its partner strictly positive, while an everywhere nonnegative one would have to vanish by the weak-witness observation, with the same contradiction. In particular their nonpositive sets are disjoint. For **every** \(w\in\mathcal P,\eta\in\mathcal Q\),
\[
 \eta^Tf=-x^T(\mathbf1-B^T\eta)\le0,\qquad
 (q-1)w^Tf=h(\delta+w^Ts)+u^T(\mathbf1-Bw)>0.                         \tag{12}
\]
Thus the stationary defect separates the entire polytopes with a quantified gap. For example
\(\|w-\eta\|_1(\max f-\min f)\ge2h(\delta+w^Ts)/(q-1)\).
There can be no simultaneous packing. Equivalently with \(d=x-y\),
\[
 (w-\eta)^Td\ge h\delta/(q-1)+\eta^Ts-w^Ts/(q-1).
\]
The charging of slack on the two sides is different. The corresponding cover calculation in [Track A Turn 27, §3](dag_turn27_trackA.md) uses a different defect.

There are also support restrictions. If \(X\le1\), any nonpositive \(f_i\) must be an active residual row with \(y_i\ge x_i+1-X\). Some such inequality is strict. If \(J_0\ne\varnothing\), weighted CH on \(J_0\) gives a label \(i\in J_0\) with
\[
 qx(O_i\setminus J_0)\ge1+s_i+x_i-x(J_0).
\]
This follows by subtracting the internal \(B\)-score from the full one. For \(T=\{y>0\}\ne\varnothing\), the two tests at \(y\) give
\[
 \min_{i\in T}(y_i+q(Ay)_i)\le Y,\qquad
 \min_{i\in T}(y_i+(q/h)(Fx)_i)\le Y,
\]
using the induced graph on \(T\). These tests do not require the same minimizing label.

For an outregular graph of degree \(d>0\), take \(w=\mathbf1/n\) and set \(g=n-1-2d,\ c=A^T\mathbf1-d\mathbf1,\ T_0=g+md^2,\ \Delta=(n-1-qd)(n-1+hd)\). Summing stationarity and the residual equation gives
\[
 q(g+d)X=n+(md-1)Y+\sum s_i,\qquad
 q(g+d)c^Tx=\Delta+T_0\delta+g\sum s_i .
\]
In particular \(c\ne0\). At \(s=0\), \(X<1\) since \(n+md-1\le q(g+d)\) in this range. Here \(x=a\), \(S=-\delta\), and every reverse packing satisfies
\[
 \eta^T(y-a)\ge 1-X
 =\frac{(q-1)(n-1-qd)+(md-1)\delta}{q(g+d)} .
\]
The equality uses \(q(g+d)-(n+md-1)=(q-1)(n-1-qd)\). The uniform forward packing must be separated from **every** reverse packing by this same signed price \(a-y\) with the additional gap (12). Both-degree regularity excludes the branch entirely. I have not forced \(s\ne0\) for general outregular graphs.

### An inverse cone constraint

The vector \(p\) is signed a priori. Since \(Bp=\mathbf1\), it has a positive entry. If \(P<1\), full weighted CH forces a negative entry. Test \(p\) in \(L_0\), which is strictly positive on mixed signs by (1). The exact value is
\[
 p^TL_0p=(P-1)\left((qP+h)/h-(P-1)/(n-1)\right).
\]
Consequently
\[
 \boxed{\quad P\ge1\quad\text{or}\quad P<-hn/[q(n-1)-h].\quad}         \tag{13}
\]
At \(P=1\) the same argument gives \(p>0\) by reduction modulo \(q\), and then \(\lambda>0\) by the packing argument. In particular \(K\) is invertible exactly off this endpoint by the determinant lemma. This endpoint requires **saturation**. A safe extra arc would make \(p\) a positive weak witness with a strict coordinate on a graph of the same order, impossible by the same packing argument. Also \(p\ne\lambda\) by (12). In the reverse graph \(\lambda\) gives threshold equality with strictly positive residuals, but the gradient there is \(-2(q-1)K\lambda/h\ne0\), since the nullspace of \(K\) is spanned by \(p\). Thus the reverse is itself a first threshold failure. Both orientations admit strictly violating points with every residual positive by small perturbations of their equality vectors. This need not describe the minimizing faces.

When \(K\) is invertible, define \(H=K^{-1}\) without imposing a sign. Then \(M\) in (4) is **strictly copositive**, even if \(S<0\). First, no first failure has a sink, which alone supplies the threshold square, or a source, whose deletion leaves all other residuals unchanged and only removes nonnegative costs.

Take \(d\ge0,\ d\ne0,\ z=Hd\). Mixed signs give strict positivity by (1). Strict positivity of \(z\) is ruled out by the weak-witness observation. If \(z\ge0\) has proper support, apply that observation on the support. This forces \(d=0\) there, so \(d^Tz=0\). Singleton support would require every other vertex to point to the unique label, making it a sink. Thus \(d\) has at most \(n-2\) nonzero entries and \(\|d\|^2-(\sum d)^2/(n-1)>0\).

If \(z\le0\), then \(\max d\le\|z\|_1\) by \(d=Bz+\|z\|_1\mathbf1\). With \(m_0=\min d,\ M_0=\max d\), Cauchy on all but a minimum coordinate gives
\[
 \|d\|^2-(\sum d)^2/(n-1)\ge-2m_0M_0,\qquad -d^Tz\ge m_0M_0 .
\]
This proves strictness for \(m_0>0\) since \(\alpha>1\). For \(m_0=0\), equality would require \(d\) constant and positive except at exactly one zero, with \(z\) supported on that zero since \(d^Tz=0\). Then \(Kz=d\ge0\) forbids any arc into that label, making it a source. In particular
\[
 H_{ii}<\frac{n-2}{2\alpha(n-1)},\qquad
 M_{ij}+\sqrt{M_{ii}M_{jj}}>0.
\]
At an equal-order pure minimum the opposite test \(\mathbf1^TM\mathbf1=-C<0\) always holds.
If \(S<0\), \(a>0\) is necessary, and \(Ka\) must have both signs since \(a^TL_0a\le S<0\). Equivalently the unique negative direction in inertia cannot be witnessed on either signed orthant in \(K\)-coordinates. This is compatible with indefinite copositive matrices in general.

### KILLED · Weighted CH alone does not force \(S\ge0\) or \(P\ge1\)

Use outgoing binary masks, bit zero first, at three. For
\[
 (2,260,968,17,35,967,137,265,520,73)
\]
the uniform probabilities on \(\{2,3,4,5\}\) and \(\{0,1,3,8\}\) belong respectively to \(\mathcal P,\mathcal Q\). Hence both weighted CH assertions hold. This saturated strong prime has a sinkless row, \(D\succ0\), and passes (2), yet
\[
 S=-890/747,\quad P=21274/21313,\qquad \min a_i=-107/249.
\]
It fails a principal minor and (13), so is **not** a first failure. A second example
\((70,76,8,528,545,583,132,284,575,65)\)
has \(P=-962/79\), with packings uniform on \(\{5,6,7,8\}\) and \(\{2,3,6,9\}\) respectively. The lab reconstructs the examples by deterministic search and checks the certificates. These are exact refutations of implications from the packing premise, not tables of small-order progress.

## 4. KILLED · Saturated primes can pass the full signed test arbitrarily near density \(1/3\)

### Construction

For every \(k\ge3\) start with \(C_{3k+1}^{1..k}\) and substitute the directed four-cycle \(a\to b\to c\to d\to a\) at zero. Add a single label \(e\) with
\[
 O_e=\{a\}\cup[1,k-1],\qquad I_e=\{c,d\}\cup[2k,3k].
\]
All intervals here are ordinary index intervals. The graph has \(n=3k+5,\ r=k\). It is strong. The base has no short return and \(O_e\) sends no arc to \(I_e\), so it remains triangle-free. The old graph is saturated since both interval factors are saturated. For every gap of \(e\), there are two-step paths in both directions. For \(b\) use \(a,c\) as intermediates. For \(j\in[k,2k-1]\), use a step from \([1,k-1]\) to \(j\) and a step from \(j\) to \(2k\). Thus every missing directed edge is blocked. The row at \(2k+1\) is sinkless. It contains the entire four-cycle and \(e\), which points to \(a\), and each exterior successor there points into the four-cycle.

For primeness, a module is a set with uniform incidence from each outside vertex in both directions. The interval base is prime. An arc pair forces all intermediate labels of its short interval into a module. A gap pair has disjoint outgoing intervals, forcing a consecutive pair as well. A consecutive pair \(i,i+1\) forces \(i+k+1\) and the intermediate vertices from \(i+1\), so one iterates around the cycle. The substituted graph has as its only proper nonsingleton module the four-cycle. In fact a module meeting two cells projects to a base module, and if all cells are met an omitted member of the four-cycle distinguishes exterior labels. The new label distinguishes that four-cycle. A module containing \(e\) meets the old graph in a module, and a pair of \(e\) with an internal member is distinguished by exterior \(k\). A pair with an exterior label is distinguished by the mixed incidences of \(e\) to the cycle. Finally the four-cycle together with \(e\) is distinguished by \(k\). This proves primeness.

### Dirichlet reduction of the entire signed form

Write \(A_0\) here for the original cyclic interval, \(P_k\) for its step-\(k\) permutation, and \(n_0=3k+1\). Aggregate the five exceptional weights into the weight \(z_0\) at zero, denoting their individual column by \(b=(b_a,b_b,b_c,b_d,t)^T\). Use \(\theta\) for the threshold in adjacency units, so the true threshold is \(3\theta\). Define
\[
 d_j=(A_0z)_{jk\bmod n_0}-\theta,\qquad
 u=(\sum d_j+\theta)/k,\qquad z_{jk\bmod n_0}=u-d_j-d_{j+1}-d_{j+2}.
\]
The last identity follows because three consecutive outgoing intervals in this order partition the complement of the initial label. It gives an invertible parametrization, with \(\theta=ku-\sum d_j\). For the base the ordinary excess divided by three is
\[
 z^TF_0z+3\|A_0z-\theta\mathbf1\|^2-3\theta^2
       =ku^2+\sum_{j\bmod n_0}(d_j-d_{j+1})^2 .                     \tag{14}
\]
For a verification, the constant mode follows by substitution. At a nontrivial character \(\xi\), set \(v=\xi^k\), so \(\xi=v^{-3}\) and the interval eigenvalue is \(\lambda=-1/(1+v+v^2)\). Then \(-1-2\Re\lambda+3|\lambda|^2=|1-v|^2|\lambda|^2\). The modes are orthogonal.

Let \(H_5\) have outgoing masks \((2,4,24,17,1)\) in the order of \(b\), \(F_5\) its gap matrix, and set
\[
 z_k=u-d_1-d_2-d_3,\quad r=d_0\mathbf1+H_5 b-e_5 z_k,\quad
 d_2=u-\sum b-d_0-d_1 .
\]
Here \(e_5\) denotes the last unit column. Relative to (14), the exact additional terms are
\[
 b^TF_5b+2t(d_4-d_1)+3(2td_2+t^2+\|r\|^2-d_0^2).                    \tag{15}
\]
Indeed \(e\) loses the exit to \(k\) and gains predecessor \(2k\), changing gap cost by \(2t(z_k-z_{2k})\). Only exterior row \(2k\) gains an exit. The five internal residuals replace row zero.

### Exact positive definiteness and exclusion by every row

There is a path of length \(\ell=3k-3\) from \(d_4\) back to \(d_0\). For fixed endpoints its Dirichlet minimum is \((d_4-d_0)^2/\ell\) by equal increments. Use the ten variables
\(v=(u,d_0,d_1,d_3,b_a,b_b,b_c,b_d,t,d_4)\).
Let \(M\) represent \(ku^2+\sum_{j=0}^3(d_j-d_{j+1})^2\) plus (15) after the substitution for \(d_2\), and \(C\) represent \((d_4-d_0)^2\). These definitions specify the integer matrices without a long entry list. The lab checks by exact elimination
\[
 M|_{u=0}\succ0,\qquad
 \det(\ell M+C)=944784(k-1)^9(327k^2-863k+846)>0.
\]
The restriction is independent of \(k\), and the determinant sign follows by shifting \(k\) by three. Hence \(G=M+C/\ell\succ0\) by a scalar Schur complement. The omitted Dirichlet fluctuations are positive definite. The **full** signed border is positive definite, implying (2) and \(S>0\).

In fact **all \(R_{ii}<0\)**. Here are reproducible certificates. With \(T=G^{-1}\) and \(h_0\) the coefficient column of
\(ku-(\ell+1)(d_0+d_4)/2-d_1-d_2-d_3\),
put \(b_0=h_0^TTh_0+\ell(\ell^2-1)/12\). This is the inverse quadratic form on \(\theta\), since the eliminated zero-endpoint path has inverse Green function \(\min(i,j)-ij/\ell\), verified by second differences. Its row sums are \(i(\ell-i)/2\). For a row with output-minus-threshold linear form \(c^Tv\) in
\[
 r_1,\ldots,r_5,\quad d_1,\quad d_2+t,\quad d_3,\quad d_4
\]
the fixed-threshold inverse form is \(c^TTc-(c^TTh_0)^2/b_0\), by projecting off \(\theta\). The row diagonal is one minus three times this number. The lab constructs each of the nine rational functions directly from (14)–(15). In each case **both** numerator and denominator of the negated diagonal, after cancellation and the shift \(k=3+u\), have nonnegative coefficients and positive constant terms. This proves the strict signs on the whole half-line.

At any remaining row take only path fluctuations of zero sum. They keep \(\theta\) fixed. The restricted inverse form on that coordinate is
\[
 \frac{w}{\ell}-\frac{3w^2}{\ell(\ell^2-1)},\qquad w=i(\ell-i).
\]
By concavity it is enough to check \(w=\ell-1,\ell^2/4\). Both exceed \(1/3\) for \(\ell\ge6\), by the same coefficient check. The unrestricted fixed-threshold inverse form is at least this large. Thus no positive slack support passes (3), and the empty support fails by \(S>0\). This resolves the saturation question for (2) and the signed minors, without producing a threshold violation.

### An independent family that needs the slack magnitude

For \(k\ge3\), set \(a=2^{k-2},\ d=2a,\ m=4a-1\) locally. Index the two sides \(U,V\) of a complete bipartite orientation by nonzero binary \(k\)-vectors. Send \(U_i\to V_j\) precisely for odd dot product. The incidence matrix \(C\) has \(CC^T=a(I+J)\) by independent linear equations for two distinct rows. Fix \(U_0\) denoting **one distinguished nonzero label**. Add \(x\) with sole predecessor \(U_0\), pointing to all other \(U\) and the \(d\) neighbors of \(U_0\) in \(V\).

This graph has \(n=4r+3\) with \(r=d-1\). It is triangle-free since none of \(O_x\) points to \(U_0\). Distinct same-side rows have two-step walks in both directions. Each gap of \(x\) is a \(V\)-vertex reaching it via \(U_0\) and reached via another \(U\). These facts imply saturation and strong connectivity. The bipartite part is prime since any mixed pair forces every remaining label by adjacency to exactly one side, and same-side pairs have distinct profiles. The new label is mixed on that part and has no twin there, so primeness persists. Its outgoing row is sinkless by the common-neighbor count and the positive reverse degree at \(V\).

Use cells \(U_0,U\setminus U_0,V_1,V_0,x\), where \(V_1=O_{U_0}\cap V\). Their sizes and adjacency quotient are
\[
 b=(1,2d-2,d,d-1,1)^T,\qquad
 Q=\begin{pmatrix}0&0&d&0&1\\0&0&a&a&0\\0&d-1&0&0&0\\
 1&d-2&0&0&0\\0&2d-2&d&0&0\end{pmatrix}.
\]
Both orientations preserve cell constants by the incidence counts. On contrasts of zero sum in each cell \(F=-I,\ A^TA=AA^T=aI\). Thus \(D=(3a-1)I\) and \(R=-I/(3a-1)\) there. On cell constants let \(W=\operatorname{diag}b,\ v=Q^Tb,\ M=bb^T-W-WQ-Q^TW+3Q^TWQ\). The lab checks every leading minor of \((n-1)M-3vv^T\) by nonnegative coefficients after shifting \(a=2+u\). This proves full signed positivity. For \(R_c=I-3QM^{-1}Q^TW\), the individual diagonal in cell \(i\) is \(((R_c)_{ii}-(b_i-1)/(3a-1))/b_i\). The same certificate gives negative signs in the four old cells, positive at \(x\), with \((R_c\mathbf1)_x<0\). Thus the first row-sign test alone allows \(x\). However its best slack excess is
\[
 S-\frac{(r_0)_x^2}{R_{xx}}
 =\frac{2(2a-1)(66a^2-47a+3)}{(6a-1)(30a^2-11a-5)}>0 .
\]
This excludes the last support. Unlike the first family, clipping can improve the signed minimum here but cannot make it negative on a permissible first-failure face.

## 5. PROVED · A zero inverse diagonal forces a prime balanced deletion

Return to equal finite orders and any pure minimum. If \(H_{jj}=0\), let \(w=He_j,\ \sigma=\sum w,\ Y=D-j\), using \(D\) here as the graph name. Off-diagonal positivity follows already from the adjugate residues. On \(Y\), \(w_Y/\sigma=\nu>0\) has sum one and \(B_Y\nu=\mathbf1\). This gives threshold equality at \(\nu,1\). Stationarity gives \(B_Y^T\nu=\mathbf1\), since the derivative at a tight law is \(-2(q-1)K_Y^T\nu/h\). Hence \(K^Tw=t e_j\) and \(w=tH^Te_j\), forcing \(t>0\). For \(O=O_j,\ I=I_j\),
\[
 q\nu(O)=1+1/\sigma,\qquad q\nu(I)=1+t/\sigma .
\]
These sets are disjoint and separated, meaning no path from \(O\) to \(I\) of length \(1,\ldots,h\). The graph \(Y\) is saturated. Adding a safe arc \(a\to b\) there would give \(B'\nu\ge\mathbf1\) with strictness at \(a\), so
\[
 V'(\nu;1)\le\|\nu\|^2+(q/h)\nu^TF'\nu
     =(q-2\nu^TB'\nu)/h<1,
\]
contradicting smaller-order validity.

### A one-sided extension inequality

Suppose \(G\) is balanced tight with positive probability \(v\), and \(|G|+1<n_V\). For disjoint separated \(S,T\) in \(G\),
\[
 qv(S)\ge1\quad\Longrightarrow\quad v(S)+(q-1)v(T)\le1 .              \tag{17}
\]
Add \(z\) with \(T\to z\to S\) and weight \(\epsilon\), keeping \(v\) fixed and threshold one. The new residual is zero. At zero the value is one and the right derivative is
\[
 -\frac2h\big[(qv(S)-1)+(q-1)(qv(T)-1)\big].
\]
This follows by differentiating the residuals of \(T\) and the new gap pairs. Validity gives (17). The reverse version interchanges \(S,T\). The strict order hypothesis is needed.

### Module elimination

Suppose \(M\) is a proper nonsingleton module of \(Y\), of mass \(b\). All internal right scores on \(M\) are constant by uniform exterior incidence, and likewise for the left scores. Their constants agree by pairing with \(\nu_M\). Call the common value \(c\). If \(c>b\) the internal law is a smaller strict witness. If \(c<b\), contract \(M\) to a single label of mass \(b\). The other scores stay one and the contracted score exceeds one, contradicting the threshold test just used for saturation. Quotient cycles lift through the module. Thus \(c=b\), and both the normalized internal law and the quotient law are balanced tight. Both orders are at most \(n_V-2\).

If at most one of \(O,I\) touches \(M\), contract it and assign the entire contracted label to that side if touched. This preserves separation, contradicting (17). If both touch, put
\[
 u=\nu(O\cap M)/b,\quad v=\nu(I\cap M)/b,\quad
 x=(1/q-\nu(O\setminus M))/b,\quad y=(1/q-\nu(I\setminus M))/b .
\]
Then \(x<u,\ y<v\). Assign the contracted label first to the outgoing side, then to the incoming side. Both assignments preserve separation because paths beginning or ending there lift using the corresponding touched vertex. Each enlarged side is heavy. Inequality (17) and its reverse yield
\[
 x+(q-1)y\ge1,\qquad (q-1)x+y\ge1 .
\]
Inside \(M\), if \(u\ge1/q\) the first linear expression at \(u,v\) is at most one by (17), impossible. If \(v\ge1/q\) use the second. If both are smaller, both upper bounds hold trivially. This proves **primeness**, without any restriction on the module factors.

There is a further strict expansion condition. For \(1<|S|<|Y|\), put \(W=O(S)\setminus S\). Then
\[
 \nu(S)+q\nu(W)>1.                                                    \tag{18}
\]
Every internal score is at least \(1-q\nu(W)\), so weighted CH gives the weak inequality. Equality forces all internal scores to be exactly \(\nu(S)\) by the threshold test at the normalized law. In particular every member sends to all of \(W\). An outside label with an arc into \(S\) must send to every member. Otherwise a missing such arc is safe, since any obstructing return path exits \(S\) through \(W\) and can start at any member by using its first exterior step, contradicting the existing arc. Reverse incidences from \(S\) are uniform by construction. This makes \(S\) a module. Apply the argument also in reverse.

### Connected modules of the undirected graph

In fact every proper undirected module of this deletion is an **independent set**. For \(q\ge4\) even these modules must be singletons. The first assertion follows from a general orientation lemma.

Let \(C\) be an undirected module in any triangle-free orientation carrying a positive balanced law. Every exterior neighbor of \(C\) is adjacent to all of \(C\). On an internal arc \(i\to j\), every exterior successor of \(j\) is a successor of \(i\), by triangle exclusion. Thus
\[
 h_i=q\big(\nu(O_i\cap C)-\nu(I_i\cap C)\big)
\]
is nondecreasing along the arc, by equality of total incoming and outgoing mass at each label. But
\[
 0\ \ge\sum_{i\to j\ {\rm in}\ C}\nu_i\nu_j(h_i-h_j)
     =q^{-1}\sum_{i\in C}\nu_i h_i^2\ \ge0 .
\]
Consequently all the exterior inclusions on internal arcs are equalities. Every connected component of \(C\) is a **directed** module, as other components have no incidence with it. Primeness now implies the first assertion.

In an independent module all masses agree, since \(2\nu_i+q\nu(O_i\cup I_i)=2\). Two members therefore have identical outgoing mass. Different outgoing sets would give paths of length two in opposite directions via distinct neighbors, hence a directed four-cycle. For \(q\ge4\) this is impossible, and identical sets give a directed module. At three, every such pair must instead admit both paths. Their two nonempty sets of intermediate labels have equal mass and no edge between them, since either direction would close a triangle.

### Classification under arbitrary reorientation

Consider the **undirected** graph of any heterogeneous substitution tree whose nonleaf nodes are powers of cycles of orders \(qd+1\), with edges of circular distances \(1,\ldots,d\) for the local integer \(d\ge1\). Among all orientations, the ones of girth \(>q\) carrying a positive balanced tight law are **exactly** independent choices of forward or reverse cyclic interval at every node.

First, the normalized law is unique already on the undirected graph. With undirected adjacency \(E\) it satisfies \((2I+qE)\nu=2\mathbf1\), and the rational noninteger \(-2/q\) cannot be an eigenvalue of an integer matrix. The canonical tree law divides mass equally among the children at each split. It solves both balance equations in the canonical orientation by induction. Every nonsingleton child is connected, so the preceding lemma forces uniform orientations of all joins. Within a child the internal right and left scores are constant and equal. Their sum is fixed by \(2I+qE\) on the child and the canonical law, hence each equals the child mass. Thus both the normalized child law and the quotient law are balanced, and on the quotient each vertex has exactly \(d\) successors.

It remains to orient one such quotient. The neighbors of a vertex form two cliques, indexed by left and right distances. Cross edges are exactly the pairs whose distances sum to at most \(d\), so the cross neighborhoods are nested. A shortest directed cycle within these neighbors would be chordless. There is no triangle, and a chordless cycle of length at least four would require two vertices in each clique with incomparable cross neighborhoods. Hence each out-neighborhood has a sink \(j\). Its \(d\) exits must lie in the gaps of the original vertex \(i\), by the sink property and triangle exclusion. If \(j=i+a,\ 1\le a\le d\), then \(j\) has exactly \(a\) undirected neighbors among those gaps, namely \(i+d+1,\ldots,i+d+a\). The left case is the reflection. Thus \(a=d\) and every exit of \(j\) is on that same side. Repeating at \(j\) forces the same choice in steps of \(d\), visiting every vertex since \(\gcd(d,qd+1)=1\). This proves the classification. Conversely the indicated choices preserve both balance and girth by substitution.

This rules out the entire search for new examples by switching orientations on these underlying graphs. Even allowing changes of the underlying graph, the usual two-arc degree-preserving switch cannot leave **any** saturated graph within the girth constraint. A new arc \(i\to j\) was blocked by a short simple return from \(j\) to \(i\). That return uses neither an outgoing arc at \(i\) nor an incoming arc at \(j\), precisely the two deletions of the switch. This leaves other underlying graphs and more general changes to consider.

### Classification scope and the tailored deletion test

Nontransitive saturated balanced examples exist at both cutoffs and indeed for all \(q\). In \(C_{qd+1}^{1..d}\) replace just zero by \(C_{q+1}\), for \(d\ge1\). Both factors are saturated since a missing forward step has a return of at most \(q-1\) interval steps. Every internal gap and exterior gap thus stays blocked. The outer children have mass \(1/(qd+1)\) each, shared uniformly in the inserted cycle. Both balanced equations follow by substitution. The different ordinary degrees exclude transitivity.

For clarity, the earlier tree exclusion of heavy pairs here needs no first-order hypothesis. At a cyclic node, sets of touched children \(S,T\) have \(T\cap(S+[1,hd])=\varnothing\). A cyclic interval sum grows by at least one per extra offset until full. Thus if both masses exceed \(1/q\), both sizes must be \(d+1\), and \(T\) meets \(S\) since \(S+[0,hd]\) has size at least \(|S|+hd\) or fills the cycle. Two shared children would leave total mass at most \(2d/(qd+1)<2/q\). In the sole shared child both conditional masses still exceed \(1/q\). Descent to a singleton is impossible.

The lab independently checks all nonempty source sets and maximal separated targets on the one-insertion examples with \(d=1\) at three and four. It also checks the actual one-variable deletion quadratics, including the nonheavy signs. In detail, write \(a=q\nu(I)-1,\ b=q\nu(O)-1\), and let \(I_i\) be incoming sets in \(Y\). At threshold one, give old vertex \(i\) zero, retain all other old weights and give the new label weight \(s\ge0\), deleting row \(i\). Keep clipping at the new row and ordinary squares elsewhere. The excess upper bound is
\[
 \begin{split}
 E_i-2s C_i+q^2(|I|-[i\in I])s^2,\quad
 E_i&=(q^2|I_i|-1)\nu_i^2+(q\nu_i[i\in O]-b)_+^2,\\
 C_i&=(b+(q-1)a)/h+
 q\nu_i(q|I\cap I_i|-[i\in I]+[i\notin I\cup O]/h).
 \end{split}                                                        \tag{19}
\]
Indeed the old surviving residuals before adding \(s\) are \(\nu_k+qA_{ki}\nu_i\), and stationarity cancels the first variation from removing \(i\). Expanding gives (19). Its necessary signs are \(E_i\ge0,\ (C_i)_+^2\le q^2(|I|-[i\in I])E_i\). The checked examples have no heavy pair. Tests of (19) on nonheavy pairs are regression checks, not a proof about a hypothetical heavy pair.

**OPEN.** I found no balanced saturated non-tree example. I do not claim that all such graphs are trees. In the equal-order branch any obstruction now has to be prime and satisfy (18) in both directions in addition to (19). The argument does not apply the smaller-order derivative test to \(Y\) itself.

## 6. PROVED / OPEN · The arbitrary singleton problem

In this section \(L\) denotes a link matrix with entries in \([0,1]\), diagonal at most \(1/3\), and oriented triangle-free off-diagonal support. Let \(Lw=\mathbf1,\ w>0,\ W=\sum w\ge3,\ \beta=(W-2)\mathbf1-L^Tw\). The proper CH hypothesis used below is that on a nonempty proper set \(S\) some internal outgoing rate, including the diagonal, is at most \(w(S)/3\). The reverse version can use a different label. Merely knowing the mass bound on closed subsystems does not supply all the rate inequalities used here.

Write \(f_{ij}=w_i L_{ij}w_j\). For a single debtor \(i\) of mass \(x\), direct repayment asks for
\[
 x(-\beta_i)\le\sum_{j\in O_i}\min(f_{ij},w_j(\beta_j)_+).
\]
Equivalently, for every \(Y\subseteq O_i\) test
\[
 D(i,Y)=x\beta_i+x\zeta+\sum_{j\in Y} w_j(\beta_j)_+\ge0,\qquad
 \zeta=\sum_{j\in O_i\setminus Y}L_{ij}w_j .                           \tag{20}
\]
Minimize separately at each head to see the equivalence. Unlike a restriction on \(|O_i|\), the set \(Y\) consists only of heads at which the recipient budget is being charged.

### An exact link elimination, independent of order

Fix \(w\) and upper bounds \(\widehat L\) on the links, with the same support restrictions and \(\widehat Lw\ge\mathbf1\). Write \(\widehat f_{ij}=w_i\widehat L_{ij}w_j\),
\(c(S)=(W-2)w(S)\), and
\[
 m_k(S)=\min(w_k,\sum_{l\in S}\widehat f_{kl}).
\]
Permit zeroing any off-diagonal link and let \(Y\) range over the template successors. The worst value of (20) over **all** choices \(0\le L\le\widehat L,\ Lw=\mathbf1\) equals
\[
 \boxed{x(W-1)-m_i(\{i\}\cup Y)+
 \max_{Z\subseteq Y}\left[c(Z)-\sum_k m_k(\{i\}\cup Z)\right].}         \tag{21}
\]
Unused template heads can always be dropped in a minimizing cut. The value is also meaningful if \(i\) is not a debtor, since a strictly negative cut would force it to be one.

**Proof.** Row flows have independent boxes with totals \(w_k\). Replace each positive-part cost by the maximum of \(t_j(c(\{j\})-\sum_k f_{kj})\) for \(0\le t_j\le1\). Finite linear programming duality, or the bilinear minimax theorem on compact polytopes, interchanges minimizing flows with maximizing prices. In every row reward column \(i\) by one and columns in \(Y\) by \(t_j\). In row \(i\) also reward all of \(\{i\}\cup Y\) by one because \(x\zeta=x-\sum_{j\in\{i\}\cup Y}f_{ij}\). Fill in decreasing reward order. At every price level \(u\in(0,1]\) the nested upper set \(\{i\}\cup\{j:t_j\ge u\}\) receives its full possible \(m_k\), and row \(i\) also fills the larger set to its possible cap. The resulting dual value is the average of the brackets in (21) plus its constant. Threshold prices taking only zero and one attain the best bracket. This proves exactness. The formula tests a full box, including rates that might fail a separate proper-CH assumption if that assumption has only been checked on a particular \(L\).

### Every independent set of recipient-side heads passes

For nonempty \(Y\) put \(y=w(Y),\ Z=O_i\setminus Y\), and let \(F\) be the **intersection** of the external outgoing sets of its members. Suppose
\[
 \sum_{j,k\in Y} f_{jk}\le y^2/3,\qquad
 w(F)\ge1-y/3\quad\text{or}\quad
 \sum_{j\in Y}\sum_{k\in Y\setminus\{j\}} L_{jk}w_k
             \le (|Y|-1)x/3 .
\]
Here the first bound is required in either case. Then **(20) holds**, regardless of \(|O_i|\). In particular both spending bounds are automatic for independent \(Y\), including every singleton. Identical exterior supports with the first bound also suffice, by averaging the row equations over \(Y\).

First, a useful exterior observation. For \(R\subseteq Z\) nonempty with no arcs to \(Y\), some row of \(R\) spends at most \(w(R)/2\) internally by orientation and the diagonal cap. Its other exits lie in \((Z\setminus R)\cup F_i\), since it cannot hit \(i\) or any predecessor of \(i\). Consequently
\[
 w(Z)+w(F_i)\ge1+w(R)/2,\qquad
 \beta_i+\zeta\ge 2x/3+y+w(Z)+w(F_i)-2+\zeta
                    \ge x/3+w(R)/2.
\]
The last step uses \(y+\zeta\ge1-x/3\). This settles \(Y=\varnothing\) when \(O_i\ne\varnothing\) by taking \(R=O_i\). If \(O_i\) is empty, \(x\ge3\) and \(\beta_i\ge0\). It also settles \(Z\cap F\ne\varnothing\), by taking that intersection, since each of its members receives from every \(Y\)-row.

Hence assume \(Z\cap F=\varnothing\) and \(\beta_i+\zeta<0\). All exterior exits of the \(Y\)-rows lie in \(Z\cup F_i\), of mass \(a<1-x/3\) by the same bound on \(\beta_i+\zeta\). Write \(z=w(Z),\ f=w(F),\ s=x+y,\ d=1-x/3-y\). A union bound on the missed exterior sets gives
\[
 f\ge 1-y/3+(|Y|-1)(1-a)
       -\sum_{j\in Y}\sum_{k\in Y\setminus\{j\}}L_{jk}w_k .
\]
Indeed row \(j\) needs at least \(1-w_j/3-\sum_{k\in Y\setminus\{j\}}L_{jk}w_k\) exterior mass. Thus \(f\ge1-y/3\) in either case. We have \(z\ge\zeta\ge d_+\). No member of \(F\) hits \(i\) or \(Y\). Thus
\[
 \beta_i+\zeta\ge 2s/3-1+z+\zeta\ge1-4y/3.
\]
Only \(y>3/4,\ s<3/2\) needs attention. Then \(F\) is nonempty. Choose \(k\in F\) of internal rate at most \(f/3\) by proper CH. Let \(G=O_k\setminus F,\ t=w(G)\). It misses \(i,Y\), has \(t\ge1-f/3\), and sends nothing to \(Y\) by triangle exclusion, since every \(Y\)-member hits \(k\). Therefore
\[
 \sum_Y w_j\beta_j\ge y(2y/3+f+t-2)\ge y(4y-3)/9 .
\]
If \(x\le y/3\) this pays. Otherwise \(s>1\).

Let \(m=W-s-f-t\), \(z_G=w(Z\cap G),\ z_M=z-z_G\). Bound the total incoming rate into \(\{i\}\cup Y\). Row \(i\) spends \(1-\zeta\), rows of \(Y\) spend at most \(y^2/3\) in weighted total, and \(F\) spends nothing. Rows of \(G\) spend at most \(x\), except that \(Z\cap G\) spends zero. The remaining rows spend at most one, except \(Z\setminus G\) which spends at most \(y\). Thus
\[
 D(i,Y)\ge s(s+f-2)-x-y^2/3+yt+(s-1)m
           +2x\zeta+x z_G+(1-y)z_M .
\]
When \(y>1\), use zero instead of \(1-y\) in the last summand. Insert \(m\ge3-s-f-t,\ t\ge1-f/3,\ f\ge1-y/3\) successively. The respective coefficients are \(s-1,\ 1-x,\ 1-(1-x)/3\), positive since \(x<3/4\). This gives
\[
 D(i,Y)\ge -(3-y)d/3+(4y-3)/9+
       [2x+\min(x,(1-y)_+)]d_+ .
\]
For \(d>0\), \(y<1\), and \(3x>y>(3-y)/3\), while \(2x+1-y>(3-y)/3\) by \(x>y/3\). This proves the claim.

**Consequences.** A negative singleton cut must charge **both ends of an arc**. Every nonempty subset of the remaining successors \(Z\) must hit \(Y\). An independent out-neighborhood guarantees full singleton repayment at unbounded outdegree, with arbitrary exterior overlaps and partial rates. More generally, if \(O_i\) is acyclic, all its internal links are at most \(2/3\), and each successor spends at most \(x/3\) off-diagonally within \(O_i\), then every \(Y\) passes. Indeed orientation gives the first spending bound by summing over unordered pairs, and a sink of each \(Y\) contributes zero to the second. These results extend the exceptional-cut proof of [Turn 28, §6](dag_turn28_uhp_datg.md).

The independent case has genuine debtors of arbitrarily high degree. Use four layers with links only forward cyclically and on the diagonal. For \(m\ge2\) take a singleton of mass \(x=1/(4m)\), then \(m\) heads of mass \(y=(1-x/3)/m\) each, then a common label of mass \(c=1-x\) and \(m\) private labels of mass \(b=1/(12m^2)\) each, then a singleton of mass \(t=3(1-x)\). The first and last singleton use full forward links and diagonal \(1/3\). Each head sends fully to the common label and its own private label, with diagonal \((1-c-b)/y\in[0,1/3]\). The third layer sends at rate \(1/t\) to the last and has zero diagonal. All row equations hold, \(W\ge3\), and the first label has \(\beta=-1/(12m)\). Proper CH in either direction follows even for the full layer template. If a layer is absent use a terminal occupied layer. Otherwise average the four bounds \(w(\text{layer})/3+w(\text{next layer})\) on the induced rates. Their average is one third of the mass of the induced set.

### Arbitrary partial rates on cyclic interval supports

Put \(p=w/3,\ P=\sum p\), and let \(A\) now be any triangle-free template containing the support. Write
\(D=Bp-\mathbf1\ge0,\ \eta=(B/3-L)^Tw\ge0\).
For an arc \(i\to j\) define \(e_{ij}=p(F_i\setminus O_j)-p(O_i\cap O_j)\) in the template. Since \(O_j\subseteq O_i\cup F_i\), direct expansion gives
\[
 \beta_i=p_i-p_j+D_i+D_j+\eta_i+3e_{ij}.
\]
For a further arc \(j\to k\),
\[
 2\beta_i+\beta_j=3(P-1)+D_i+2D_j+2\eta_i+\eta_j+
 3[2e_{ij}+e_{jk}+p_i+p(O_i)+p(O_j)+p(O_k)-P].                     \tag{22}
\]
If \(e_{ij}\ge0\) and the bracket is nonnegative, \(\beta_i<0\) implies \(p_j>p_i+D_i,\ \beta_j\ge-2\beta_i\). The available link rate \(L_{ij}w_j\ge3p_j-D_i>-\beta_i\) since \(D_i\) counts all lost row rate. Thus this single head pays. Distinct assigned heads suffice for the full direct flow.

For \(C_{3d+1}^{1..d}\) take \(j=i+d,\ k=i+2d\). The gap sets are the next rows and the three outgoing intervals partition the complement of \(i\), so both errors and the bracket vanish. Summing \(Bp\ge\mathbf1\) gives \(P\ge1\). The assignment is a permutation. **All direct cuts pass for arbitrary fractional links supported by this template**, without a left law or proper-CH premise. This statement uses all positive labels of the template. It does not assume that missing labels can be inserted with zero mass and arbitrary row equations.

**OPEN.** For an arbitrary support the remaining multiple-budget cuts in (21) need not have a common exterior or a usable pair as in (22). I have no universal proof or admissible counterexample for them.

## 7. PROVED · Local sink cuts with surplus retained

Use the continuous normalization \(p=w/3,\ Lp=\mathbf1/3,\ P=\sum p\) at three. The exact support \(A\) excludes the diagonal. Write
\[
 T_i=O_i\cap X,\quad E_i=O_i\setminus X,\quad g_i=p(F_i),\quad
 D=I/3+A-L,\quad \delta_i=(Dp)_i,\quad\delta_i^X=(Dp_X)_i,\quad
 \epsilon_i=(D^Tp)_i,
\]
where \(p_X\) is zero extended. The relay cut in these units is
\[
 C(X)=\sum_{i\in X}p_i w_i,\quad
 w_i=P-1/3-(L^Tp)_i-(Lp_X)_i
     =g_i-p(T_i)+\delta_i+\delta_i^X+\epsilon_i .                     \tag{23}
\]
Here \(w_i\) denotes a **row margin** for the rest of this section. The masses are \(p_i\). In the finite case \(L=I/3+A\) the three corrections vanish. No lower bound on \(P\) is used.

For a local-sink cut each nonempty \(T_i\) with \(i\in X\) has a sink \(j\) in that induced set. For rows choosing \(j\), let \(S\) be the fiber, and put
\[
 m_i=p(O_i\cap S),\quad f_i=p(F_i\cap S),\quad
 u_i=p((F_i\cap X)\setminus O_j),\quad c_i=p(E_i)+p(F_i\setminus X)-p(E_j).
\]
The sink property gives \(T_j\subseteq F_i\). Also \(c_i\ge0\) by triangle exclusion and \(u_i\ge f_i\) since every member of \(S\) points to \(j\). Subtracting the row equations gives
\[
 3w_i=p_i-p_j+3Q_i,\qquad Q_i=u_i+c_i+\delta_j+\delta_i^X+\epsilon_i. \tag{24}
\]

### Negative fibers have mass strictly less than one third

For now choose only negative rows. They have \(T_i\ne\varnothing\) by (23). Then \(p_i<p_j\), \(f_i+\delta_i^X<(p_j-p_i)/3\), and \(m_i\le(1-p_i)/3+\delta_i^X-p_j\). Write \(v=p(S)\). For every \(i\in S\),
\[
 d_i=p_i/3+p(I_i\cap S)>v-(1-2p_j)/3 .
\]
Indeed \(d_i=v-2p_i/3-m_i-f_i\). Choose a minimum \(d=d_i\), and put \(A_i=I_i\cap S\). If empty then \(d=p_i/3<p_j/3\). Otherwise orientation gives \(k\in A_i\) with \(p_k/3+p(I_k\cap A_i)\le p(A_i)/2\), by weighting with masses and counting pairs. Any other predecessor of \(k\) in \(S\) belongs to \(F_i\), since \(k\to i\) and triangles are forbidden. Hence
\[
 d\le p(A_i)/2+f_i=(d-p_i/3)/2+f_i,\qquad
 d\le2f_i-p_i/3<2p_j/3 .
\]
It follows in either case that
\[
 \boxed{v<1/3,\qquad \sum_{i\in S}p_i(-w_i)<p_jv/3.}               \tag{25}
\]
The strict inequality for cost uses (24). Thus any selector on negative rows with \(w_j\ge1/9\) at all chosen heads pays the whole cut. In particular it suffices that \(p(T_j)\le(1+3p_j)/18\). To see this, an outgoing row in \(O_j\) has internal rate at most \(p(O_j)/2\) by orientation, hence \(g_j\ge1/3-p(O_j)/2=(1+p_j)/6-\delta_j/2\). If \(O_j\) is empty, \(p_j\ge1\) and \(\delta_j=(p_j-1)/3\); in that exceptional case use the separate observation below.

**Terminal exception for partial systems.** A label with no exterior-to-itself outgoing links has \(L_{jj}p_j=1/3,\ p_j\ge1\). It cannot be selected by a negative row, since for any selected \(j\), \(\delta_i^X\ge p_j-(1-p_i)/3\) and (24) implies \(p_j<1/2\). Thus the outgoing-row estimate is always applicable at selected heads.

### Arbitrarily long chains terminating inside the cut

Suppose every negative row admits a local sink which is either negative or terminal in \(X\) (\(T_j=\varnothing\)). Choose a terminal whenever available, otherwise a negative sink. Mass strictly increases along the chosen edges by (24), so each chain ends at a terminal \(j\). Its direct children have total mass \(v_j<1/3\). Every deeper negative ancestor \(k\) has no terminal out-neighbor by the priority rule. Because \(j\) has no exit in \(X\), all these ancestors lie in \(F_j\), of mass \(g_j\). Each ancestor costs strictly less than \(p_kp_j/3\), by (24) and monotonicity along the path. The whole tree therefore costs less than \(p_j(v_j+g_j)/3\). But
\[
 3w_j-g_j\ge 2g_j+3\delta_j\ge (1+p_j)/3>1/3.
\]
Different trees use distinct terminal budgets. This proves \(C(X)\ge0\), strictly if there is debt, with arbitrary branching, depth and crossing diamonds. It includes the case when every negative row has a local sink terminal in the cut. The argument allows partial rates and needs no proper CH assumption.

### A collision-safe payment for the discarded diamonds

For this proof take the **finite** law \(Bp=\mathbf1\). Choose sinks for all unpaid rows \(U=\{i\in X:6w_i<p_i\}\). A row with \(T_i=\varnothing\) and \(O_i\ne\varnothing\) is paid by the outgoing-row estimate above. A global sink has \(p_i=1\) and is isolated, since all other masses are positive. A cut containing it has nonnegative cost from every row by the gap of mass one, and an isolated label outside the cut similarly pays all rows. Thus we can assume no isolates.

Put \(v_j=p(S_j)\) on the chosen heads and zero elsewhere. The exact accounting is
\[
 \boxed{3C(X)=\tfrac12\|p_X-v\|^2+
 \sum_{h\in X\setminus U}p_h(3w_h-p_h/2)
 +\sum_{i\in U}p_i[3Q_i-m_i-f_i/2].}                               \tag{26}
\]
Indeed the sum of \(p_i(m_i+f_i/2)\) in each fiber is its unordered distinct-pair mass. Expand the square and use (24). The middle sum is the **available surplus**. The individual charges still needed are at most
\[
 p_i d_i,\qquad d_i=(m_i+f_i/2-3Q_i)_+\le(m_i-5f_i/2)_+ .
\]
The following structural bounds let us assign those charges to crossings instead of forbidding them.

When \(m_i>0\) choose any \(k\in O_i\cap S_j\). Set
\[
 t=p(O_i\cap O_k\cap S_j),\quad D_{ik}=T_i\cap T_k\cap F_j,\quad
 R=(O_k\cap O_j)\setminus O_i,\quad \eta_k=p_k/6-w_k>0 .
\]
Then
\[
 d_i\le
 \begin{cases}
 (2t-m_i-p_i+f_i/2)_+,&R=\varnothing,\\
 (2p(D_{ik})+t-p_i/3-3f_i/2-2\eta_k-2c_i)_+,&R\ne\varnothing .
 \end{cases}                                                        \tag{27}
\]
For the proof \(m_k\le t+f_i\) by triangle exclusion. Subtract the two row equations outside the fiber to obtain
\[
 p_i+3m_i-p_k-3m_k\le3(u_i-f_i+c_i+p(R)).
\]
Indeed exits of \(k\) in \(X\setminus S_j\) missed by \(i\) lie among the \(u_i-f_i\) gaps since \(j\) is a sink at \(k\). Outside \(X\), exits missed by \(i\) are gaps of \(i\), and those outside \(O_j\) have mass at most \(c_i\). The rest cost at most \(p(R)\). When \(R\) is empty, use \(p_k+t\le m_i\) to get \(3Q_i\ge2m_i+p_i-2t\).

Otherwise \(R\subseteq E_k\). Put \(K_R=T_k\cap O(R)\). A member of \(R\) with internal score divided by three at most \(p(R)/2\) has its remaining exits in \((E_k\setminus R)\cup F_k\cup K_R\). Its row equation gives \(w_k\ge p_k/3+p(R)/2-p(K_R)\). Every return in \(K_R\) is a gap of \(j\) by \(j\to R\), triangle exclusion and the sink condition at \(k\). It is either in \(D_{ik}\) or a gap counted in \(u_i-f_i\). Hence
\[
 p(R)\le2[p(D_{ik})+u_i-f_i]-p_k/3-2\eta_k .
\]
Substituting and moving \(6u_i\) to the left gives
\(3Q_i\ge m_i+p_i/3-t+2f_i-2p(D_{ik})+2\eta_k+2c_i\).
This proves (27).

**Surplus theorem.** Use the minimum of the structural upper bounds for each \(d_i\), or the exact value. Any fractional allocation of the resulting costs to paid \(h\) among the selected heads and diamond vertices, with capacity \(p_h(3w_h-p_h/2)\) **once per vertex**, yields \(6C(X)\ge\|p_X-v\|^2\) by (26). One can even use other paid vertices in this scalar accounting. It is a cut proof, not a direct shipment along the links.

Here is a version using just the actual diamonds. If the earlier condition \(3t+6p(D_{ik})\le p_i+3f_i\) holds then (27) gives zero charge, combining the empty-\(R\) case with \(m_i\le5f_i/2\) or its opposite. Otherwise it suffices to find \(k\) with **\(t\le p_i/3+f_i\)**, allow arbitrarily large \(D_{ik}\), and require every charged \(h\in D_{ik}\) to be paid with
\[
 3w_h\ge p_h/2+2\sum_{i:\ h\in D_{ik(i)}}p_i .                      \tag{28}
\]
Indeed the empty-\(R\) bound still vanishes and the other is at most \(2p(D_{ik})\). Charge \(2p_i p_h\) per incidence. The sum in (28) prevents double use. Every acyclic fiber permits \(t=0\) by choosing a sink in its internal successor set. There is no limitation on fiber size in (26)–(28).

### The eleven-label obstruction, including every exceptional cut

Use the order \(t,i,j,z,h,l,f,m_0,m_1,m_2,m_3\). The arcs are \(t\to i,j,h,l\), \(i\to j,z,h,l\), the cycle \(j\to z\to h\to l\to j\) with each pointing also to \(f\), then \(f\to m_0,m_1\), and \(m_a\to m_{a+1},t,i\) modulo four. The masses have numerators \((38,29,32,32,32,32,95,53,53,53,53)\) over 413.

The lab identifies exactly the 32 earlier exceptional cuts. They are \(\{t,i,j,h,l\}\) together with **any** subset of \(\{f,m_0,m_1,m_2,m_3\}\). In numerator units \(w_t=2,\ w_i=-1,\ w_h,w_j\ge117\). The only unpaid fiber is \(\{t,i\}\) at \(j\). At \(t\) the sole \(k=i\) has \(t_{\rm common}=0\), no fiber gaps, and \(D_{ti}=\{h\}\). The old test asked for \(192\le38\). In (28) only \(2\cdot38\) is charged per unit of \(h\), with \(3\cdot117>16+2\cdot38\). Even the crude entire pair charge \(38\cdot29\) is below the reserved capacity \(32(3\cdot117-16)\). Independently the only genuinely negative row \(i\) has chosen head \(j\) with \(w_j>1/9\), so (25) also pays it. This explains the positive sign without assuming any return-diamond smallness.

For the original \(X=\{t,i,j,h,l\}\) alone the exact margins are \(w_h=212/413,\ w_j=244/413\) and \(C(X)=21423/170569\). In (26) the available numerator at \(h\) alone is \(32(3\cdot212-16)\), whereas the original negative term in \(C(X)\) has numerator just \(-29\).

**OPEN.** I have not eliminated arbitrary unpaid chains ending at a weak, nonterminal, nonnegative row, nor shown that all such residual charges fit the capacities of (26).


## 8. Exact replay and adversarial scope

Run in this directory with the existing offline environment.

```bash
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn29_uhp_datg_lab.py
```

The script imports the earlier local graph constructors and integer routines read-only. It uses integer pivots for the packing certificates, checked matrix inverses with a common positive denominator, rational scalar arithmetic and exact polynomial operations. The polynomial signs in §4 are identities and coefficient tests with a free parameter. The larger-graph reconstructions are independent checks of the reduction. In §2 and §3 the algebraic identities are also checked on inputs outside the conjectural class, including inputs with short cycles. These are identity tests only. No putative CH failure is assumed to exist in order to run them.

**PROVED for the specified inputs.** On the eleven-label host every nonempty induced set passes both weighted CH tests for every choice of nonnegative masses. The lab finds a nonzero nonnegative integer price with \(Bz\le(\sum z)\mathbf1\) and one with the transpose on each induced set. Pairing proves the claim, which is inherited by any smaller link matrix. The lab also checks every local cut of the original equalizer. All 1,983 are strictly positive. It checks the identities behind (26)–(27) over all selectors on the negative-row cases and identifies the 32 exceptional cuts without assuming their list.

**Adversarial continuous search.** With seed 290903 take 850 draws of \(p=B^{-1}(\mathbf1+D/500)=v/d\), adding increments from 1 through 99 on one through five distinct coordinates. Keep \(v>0,\ \sum v\ge d\). At these masses (21) checks the entire link box \(0\le L\le B/3\). The lab skips labels whose maximum possible incoming mass already precludes debt. For the remaining 695 label and mass choices it computes the maximum over \(Z\subseteq Y\) for every \(Y\) by successive subset maxima. This is a search over admissible weights, with exact optimization over rates at each retained weight.

For the crossing search use integer flows \(M_{ij}=3L_{ij}v_iv_j\), beginning at \(B_{ij}v_iv_j\) and trimming in random order to row totals \(dv_i\). On all 32 template cuts the lab also minimizes \(C(X)\) exactly over the rate box. In units of \(1/(3d^2)\) the minimum is
\[
 (3\sum v-d)v(X)-\sum_k(1+[k\in X])v_k\min\{d,(Bv_X)_k\}.
\]
This follows by filling each row into \(X\) first. The bound applies even if a maximizing fill removes some template arcs. For the negative-row counts the lab checks the actual support after trimming, rechecks local sinks and verifies (25)'s mass bound even when **all** negative rows eligible for a given head are assigned to it. Among the draws, 257 had a tested local cut with a negative row. The least cost among those negative-row cuts was \(313321293/2665140625\).

**Adversarial finite search.** In 620 further draws keep \(t,i\) as singletons and replace other labels by cyclic intervals with (size, step bound) drawn from
\((1,0),(2,0),(3,0),(4,1),(5,1),(7,2),(8,1),(10,3)\), favoring singleton \(j,h\). Recompute the finite right law and keep positive laws. Test every fifth exceptional mask lifted to whole cells and every seventh lifted to first representatives, starting at the first mask in each case. Restrict to actual local-sink cuts. There were 498 draws with a tested negative-row cut, of least such cost \(332836581/2754908645\). Draw counts include repeats. The finite and continuous searches also check the singleton inequalities at the realized flows.

**BARRIER / OPEN.** These attacks did not produce negative local cuts or broken singleton repayment. The searches do not optimize over all masses or all substitutions. Section 4 refutes a spectral implication even at saturation, while its row calculations still rule out both constructed families as first failures. Sections 2–3 and 5 leave both first-order branches possible. Neither a general proof of CH nor a counterexample follows from these results.

