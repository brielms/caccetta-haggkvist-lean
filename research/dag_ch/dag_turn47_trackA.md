# Turn 47 · Track A · Weighted deletion, shipments, conditioning and reverse covers

**OPEN · Scope.** Unrestricted Caccetta–Häggkvist at three and at general cutoff remains open. The conclusions below are conditional bounds on first failures, class theorems and obstructions to proposed certificates. The [report](turn47_trackA_report.md) gives the main results. The [offline lab](dag_turn47_trackA_lab.py) verifies the finite calculations. Universal arguments, including passages to limits, are given here.

**PROVED · Conventions and reductions.** A legal graph is finite, nonempty, loopless, oriented and has directed girth greater than the integer \(q\ge3\). Adjacency has tail rows. Write \(O_i,I_i,F_i\) for exits, predecessors and distinct nonneighbors, \(1\) for the constant column, \(J=11^T\), \(e_i\) for a coordinate vector, \(M[x]=x^TMx\), and \(x(U)=\sum_{i\in U}x_i\). Use
\[
 k=q-1,\quad h=q-2,\quad m=qh,\quad F=J-I-A-A^T,\quad
 B=I+qA,\quad K=B-J,\quad L=I+(q/h)F.
\]
Symbols are local to sections. T39, T43 and T45 in the conditioning argument also refer to the corresponding Track A notes. Write \(\mathcal V(x,b)=\|(b1-qAx)_+\|^2+(q/h)F[x]-b^2\).
Nonnegativity for nonnegative inputs implies \(L[z]\ge1\) on \(Bz\ge1,\ z\ge0\) since at one the clipped residual is at most \(z\). As \(hL=qJ-B-B^T\), a cover of mass \(Z<1\) has \(hL[z]\le qZ^2-2Z<h\). A strict \(Kx>0\), \(x\ge0\), would supply such a cover by scaling. In particular minimum outdegree \(d\ge n/q\) would give one by taking constant weight \(1/(1+qd)\). Compare [A45](dag_turn45_trackA.md), [A43](dag_turn43_trackA.md), [A41](dag_turn41_trackA.md), [A39](dag_turn39_trackA.md), [T44](dag_turn44_uhp_datg.md) and [T46](dag_turn46_uhp_datg.md).

## 1. PROVED · The weighted limit and the cost of double orientations

**PROVED · Main theorem.** In binary Branch 1, using the smaller-order tests of T46 §1,
\[
 \boxed{\quad \limsup ne<1/7\ (q=3),\qquad ne\longrightarrow0\ (q\ge4).\quad} \tag{47.1}
\]
Moreover at three \(ne\to0\) if for **one** of \(p,\lambda\), say \(p\), there is a fixed \(C<\infty\) such that
\[
                   \sum_{np_i>C}p_i=o(1).                         \tag{47.2}
\]
This includes one-sided total-variation convergence to uniform. At higher cutoffs the conclusion was already proved in T46. At three T46 had the strict bound \(3/16\).

**PROVED · Quantifiers.** At a common first order \(n_V=n_{\rm CH}\), take \(H=K^{-1}\ge0,\ e=(1+1^TH1)^{-1},\ p=eH1,\ \lambda=eH^T1\). Use T44 §3.1, in particular
\[
 Bp=B^T\lambda=1,\qquad \sum p_i=\sum\lambda_i=P=1-e,\qquad p_i,\lambda_i\ge e/k .
\]
One may instead take any sequence of increasing orders with these equalizer, sum and floor identities for some \(e>0\), two-sided threshold validity on every erasure and uniform-input validity at \(b=1\) on every legal graph of order up to a bound tending to infinity. This specifies a uniform implication without positing many different least orders for a fixed assertion. Only forward tests are used for \(p\).

### 1.1 PROVED · The regular graphon question without a minimality hypothesis

Let \(W\in[0,1]\) on a probability square have \(W+W^T\le1\), zero directed triangle integral and both marginals \(1/3\). Then
\[
             \boxed{9\int W(1-W)\le 2-\sqrt[3]2<1.}              \tag{47.3}
\]
The proof allows positive \(W(x,y)W(y,x)\). It gives the requested strict bound also in the version forbidding them. T46 (46.2) at mean \(1/3\) alone does not enforce regularity.

Take block conditional expectations tending to \(W\) in squared mean on common finite partitions of both axes, by approximation by finite sums of rectangle indicators. Work in the orthonormal cell basis, with cell weights incorporated in the operator. For a block approximation \(D\), \(M=3D-J\) kills constants in both directions, where \(J\) now denotes the constant kernel. The symmetric part on the centered space is \(-3(J-D-D^T)/2\) there, of norm at most \(1/2\) by the row and column sums of the nonnegative gap. Hence every real eigenvalue has modulus at most \(1/2\). Write \(r\) for the sum of squared real eigenvalues, \(u\) for the sum of squared moduli of all nonreal eigenvalues, with multiplicities. In triangular form \(r+u\le\|M\|_{\rm HS}^2\) (orthonormally triangularize by successively taking an eigenvector). Pair conjugates to get
\[
       -\operatorname{tr}M^3\le r/2+u^{3/2}/\sqrt2.
\]
At fixed total the right side is convex in \(u\), so its maximum is at an endpoint. The left side tends to one by the triangle integral and the constant block of \(3D\). Thus \(\liminf\|M\|_{\rm HS}^2\ge\sqrt[3]2\). Expanding the square proves (47.3).

**OPEN · Sharpness.** The clockwise interval of length \(1/3\) on the circle gives zero variance. The exact supremum in each regular version is undetermined here. The following argument uses all smaller orders even for a regular limit.

### 1.2 PROVED · Weighted column redistribution with a pointwise limit

Pass to a subsequence \(ne\to E>0\), possible for testing any positive upper limit by \(e\le k/(n+k)\). Give label \(i\) a circle of length \(\nu_i=p_i/P\) in a probability interval. Between labels put \(A\), inside each circle the rule of clockwise displacement in \((0,1/q)\) in circumference units. This binary kernel \(W_n\) has row integrals exactly \(1/(qP)\). Cycles of lengths three through \(q\) have zero integral by contraction of consecutive equal labels or by adding displacements. Lift uniform counting proportionally, with density \(f_n=P/(np_i)\) on label \(i\), of mean one and uniformly bounded by the floor.

After common rearrangement we can use a cut limit \(W\) and a strong \(L^2\) limit \(f\) of these densities. At level \(j\) refine the previous partition by dyadic bins of \(f_n\) of mesh \(2^{-j}\), then until the block approximation of \(W_n\) has rectangle discrepancy at most \(2^{-j}\). Each failing rectangle splits cells by its two sets and gains at least \(4^{-j}\) in squared projection norm. Sizes are bounded at each level. Order the refinement trees, pad by empty cells and take a diagonal subsequence with limiting lengths and block integrals at every level. Arrange cells as nested intervals to the first levels tending to infinity using atomlessness. Limiting block means are consistent and converge in \(L^2\) by telescoping squared projection norms. This gives \(W\), and the density bins give \(f\) by their vanishing oscillation. At fixed level moving endpoints costs \(o(1)\) in measure. The triangle inequality with the rectangle estimates proves cut convergence. The limit has \(W+W^T\le1\), is nonnegative, has row integral \(1/q\) and the same vanishing cycle integrals. Indeed the inequalities hold on limiting blocks and cycle integrals pass by telescoping one edge at a time, holding other positions fixed and using level sets on the two remaining factors.

The key local inequality is
\[
 \boxed{\quad (2k/h)E f(x)^2\le
        q^2\int f(y) W(y,x)(1-W(y,x))\,dy \quad\text{a.e.}\quad}  \tag{47.4}
\]
Fix a positive limiting column cell \(C\) in a density bin with lower endpoint \(l>0\). Use its finite antecedent and set \(w_i=\nu(C\cap i)/\nu(C)\), where \(\nu\) denotes lifted length and \(i\) its whole label. Put \(z_i=e_i-w,\ a_i=p_i/(1-w_i)\) on this support. Here \(\max w_i=O_C(1/n)\). Erase with \(p-a_i z_i\) at threshold one, and multiply the ordinary excess test by \(w_i/a_i\). Restoring the erased square and dropping clipping only raises the excess. The constant term at \(p\) is \(-\delta=-e(1+qP/h)\), and the linear terms cancel by \(\sum w_i z_i=0\). Thus
\[
 \delta\sum w_i(1-w_i)/p_i\le
 \sum w_i\frac{p_i}{1-w_i}\{q^2\|Az_i\|^2+(q/h)F[z_i]\}.         \tag{47.5}
\]
This is a weighted least-squares projection of each row onto its constant on the cell. With \(Y=qA\) the removed squared norm under column weights \(w\) is exactly \(\|Yw\|^2\), by centering. A cell can split labels. Its conditional weights come from \(p\) itself, avoiding the global \(E/k\) factor in A45 (B13).

The gap term is \(o(1)\) by \(\|z_i\|_1\le2\), and \(np_i\le P/l\) on this cell. Bound the weighted mean squared error of \(A\) by using, as predictor on each row cell, the block mean for \(W_n\). Integrate in the row with \(f_n\), in the column conditionally on \(C\). The circle correction costs at most \(1/n\) because a given column sees its own label with counting mass \(1/n\). Replacing \(f_n\) by its row-bin mean costs at most the mesh. The conditional block error is \(D(1-D)\) by binarity, for \(D\) the block mean. Hence (47.5) gives, after passage to that level's limit,
\[
 (2k/h)E\, l\,\mathbb E_C f
 \le q^2 \mathbb E_{x\in C}\int f(y)D(y,x)(1-D(y,x))\,dy
                   +O_q(2^{-j}).
\]
On the zero bin the left side is zero. As levels increase the sides converge in \(L^1\) as step functions of the column, by block convergence and the density mesh. This proves (47.4).

### 1.3 PROVED · Saturation and the symmetric double kernel

Here is the limit form of T46's stratified argument. Write \(U=1_{\{W+W^T>0\}}\). Then \(W+W^T=U\) almost everywhere. To prove this, approximate \(W\) in \(L^2\) within \(\epsilon\) by a block kernel with \(t\) cells. Split the concatenated cells into \(s\) strata of equal mass and take one independent point in each. Allow exactly the positive directions of \(W\) between different positions. Almost surely there are no cycles of lengths three through \(q\) on distinct positions. For \(d_i=s^{-1}\sum_{j\ne i}W(X_i,X_j)\),
\[
           \mathbb E\sum_i(d_i-1/q)^2\le\epsilon^2+(t+1)/s.
\]
Condition on \(X_i\). The bias is at most \(1/s\). Predict each summand on an unmixed column stratum by the block value and pay at most one on the at most \(t\) mixed strata. Independence gives the bound. Complete every exposed pair to unit total in allowed directions, then orient to give each row at least \(\lfloor sd_i\rfloor\) exits. Indeed copies of row demands can be matched to distinct allowed incident pairs since fractional allocation gives Hall's inequalities. Direct unmatched pairs arbitrarily in allowed directions.

For \(a_s\) the number of exposed unordered pairs divided by \(s^2\), the uniform threshold test gives
\[
 a_s\le 1/q-1/(2s)+(h/(2q))\sum_i(1-q\,\mathrm{out}_i/s)_+^2.
\]
Its expected correction is \(O_q(\epsilon^2+(t+1)/s)\), and \(\mathbb E a_s\ge \int U/2-1/(2s)\) by restoring the same-stratum draws. All fixed orders are allowed by the hypotheses. Send \(s\) to infinity and then \(\epsilon\) to zero. Since \(\int(W+W^T)=2/q\), saturation follows.

At \(q\ge4\) the symmetric indicator of double availability must vanish, since its four-cycle integral is at least its mean to the fourth power by two Cauchy inequalities. Thus \(W\) is binary, contradicting (47.4). At three put
\[
 G=J-U,\quad D=1_{\{W W^T>0\}},\quad T(x,y)=9W(x,y)(1-W(x,y)),\quad
 d=D1,\quad g=G1,\quad v=T1,\quad a=\int v,\quad z=\int v^2 .
\]
The product defining \(D\) is pointwise. By saturation \(T\) is symmetric and supported on \(D\), with \(v\le9d/4\). From \(4E f^2\le Tf\), integration and \(\int f=1\) give
\[
                 8E\le a+\sqrt z .                               \tag{47.6}
\]
Indeed with \(u=\|f-1\|_2\), \(4E(1+u^2)\le a+u\sqrt{z-a^2}\), whose quotient is bounded by \((a+\sqrt z)/2\).

**PROVED · Triangle cost in the gaps.** Almost every \(D\)-neighborhood is independent up to null sets, since either orientation between two members makes an available triangle. For almost every double pair \(x,y\), \(g(y)\ge d(x)\). Moreover the gap triangle density rooted at \(y\) is at least \(d(x)^2\), using the whole square of neighbors of \(x\). Average the latter over \(x\) in the neighborhood of \(y\), omitting zero degrees. Symmetrization and \(b^2/c+c^2/b\ge b+c\) for positive \(b,c\) give
\[
 \operatorname{tr}G^3\ge\int d^2\ge16z/81,\qquad
 z\le(9/4)\int gv .                                             \tag{47.7}
\]
The second inequality integrates \(v(x)\le9g(y)/4\) against \(T(x,y)\). Null-set statements follow by integrating forbidden triples and using Fubini, including on the neighborhood square.


### 1.4 PROVED · A two-variable spectral certificate for \(1/7\)

Write \(M=3W-J=S+R\) with \(S=S^T,\ R=-R^T\). Compress to the centered space by orthogonal projection on both sides, denoting compressions by a subscript 0. Put \(u=S1,\ s=\|u\|^2\). All squared operator norms below with subscript HS are integrals of squares. We have
\[
 S=(J-3G)/2,\qquad R1=-u,\qquad
 \|S_0\|_{\rm HS}^2=1/2-2s,\quad
 \|R_0\|_{\rm HS}^2=3/2-a-2s .
\]
Indeed \(M1=0,\ \int G=1/3,\ G^2=G\) pointwise, and \(\|M\|_{\rm HS}^2=2-a\). Also \(\operatorname{tr}(S_0+R_0)^3=-1\) by the upper triangular block form of \(3W\) in the constant and centered splitting.

Let \(b\) be the sum of the largest two positive eigenvalues of \(S_0\), padding with zeros. Put
\[
 r^2=(1-b^2)/2-2s,\quad c=\min(r,1/2+\sqrt{2s}),\qquad
 l=b^3/4-cr^2 .
\]
The two eigenvalues use at least \(b^2/2\) of the squared norm, hence \(r^2\ge0\). Every negative eigenvalue \(-w\) has \(w\le c\). Only \(w>1/2\) needs explanation. For a real normalized centered eigenfunction \(v_0\), set \(m_0=\int |v_0|,\ \theta=\int\operatorname{sgn}v_0\). We have
\[
 2w=3\langle v_0,Gv_0\rangle\le3m_0^2/2,\qquad m_0^2+\theta^2\le1
\]
by keeping same-sign pairs and projecting the sign function onto \(1,v_0\). As \(3Gv_0=2wv_0-2\langle u,v_0\rangle1\), pairing with the sign and using \(3G1=1-2u\) yields
\[
 (2w-1)m_0\le2\sqrt{s}\,(\sqrt{1-m_0^2}+|\theta|).
\]
Since \(m_0^2>2/3\), the asserted cap follows. All spectral calculations here may equivalently be done on common finite block averages of \(G,W\), with the actual block squared norms before passing to a limit. The eigenvalue cap uses only \(0\le G\le1\) and the displayed mean and marginal identities. Bounded scalar parameters have convergent subsequences, and triple traces converge by \(L^2\) convergence. Thus no infinite-dimensional diagonalization is needed.

Now \(\operatorname{tr} S_0^3\ge l\) by charging negative cubes at rate \(c\) per unit square. A real skew matrix has its positive singular values in pairs (on the eigenspace of \(-R_0^2\) for \(\sigma^2>0\), \(R_0/\sigma\) is an orthogonal complex structure). Therefore
\[
 1+\operatorname{tr} S_0^3=3\operatorname{tr}(S_0R_0^TR_0)
       \le(3b/2)(3/2-a-2s).
\]
Indeed in the eigenbasis of \(S_0\) the nonnegative diagonal weights of \(R_0^TR_0\) sum to its trace and each is at most half that trace. Here \(1+l>0\), so \(b>0\). Finally
\[
 27\operatorname{tr}G^3=1+12s-8\operatorname{tr}S^3,\qquad
 \operatorname{tr}S^3=\operatorname{tr}S_0^3+3\langle u,S_0u\rangle
                  \ge l-3cs .
\]
Use (47.7) and \(3g=1-2u\). This gives the complete scalar test
\[
 \begin{split}
 0\le a&\le 3/2-2s-2(1+l)/(3b),\quad a^2\le z,\\
 z&\le(3/2)(1/8+3s/2+3cs-l),\\
 z&\le3a/4+(3/2)\sqrt{s(z-a^2)} . 
 \end{split}                                                     \tag{47.8}
\]

**PROVED · Exact exhaustion of the real parameter domain.** The lab's function `spectral_boxes47` excludes \(a+\sqrt z\ge8/7\) in 2,759 visited rectangles, including internal nodes. Start with \((b,s)\in[0,1]\times[0,1/4]\). Bound \(r^2\) above at the lower endpoints and discard if negative. Use the upper \(r\) and upper \(s\) for \(c\), then the lower \(b\) for a lower \(l\). The first two lines give upper \(A,Z\) on \(a,z\) with the upper \(b\) in the denominator. Discard negative bounds. Reduce \(A\) by \(\sqrt Z\) as an upper cap, and set \(A_-=\max(0,8/7-\sqrt Z)\). Iterate five times
\[
 Z\gets\min(Z,3A/4+(3/2)\sqrt{s_{\max}(Z-A_-^2)_+}),\qquad
 A_-\gets\max(0,8/7-\sqrt Z).
\]
Discard when \(A_->A\). Every square root used for an upper bound is rounded up by integer square root at scale \(10^{10}\). Bisect along the larger of the \(b\)-width and eight times the \(s\)-width, choosing \(s\) at ties. All leaves are discarded, with no tolerance test. These are continuous spectral bounds for unrestricted orders. Equation (47.6) now proves the first assertion of (47.1).


### 1.5 PROVED · A sampling obstruction when all rows have flexibility

**PROVED · Lemma.** Suppose a saturated kernel \(W\) at three has row integral \(1/3\), zero directed triangle integral and
\[
       \operatorname*{ess\,inf}_x \int W(x,y)(1-W(x,y))\,dy>0 .
\]
Then some finite legal graph violates the uniform threshold test at one.

The scale matters. Ordinary rounding could lose one exit at every vertex, far too much here. We will choose arbitrarily accurate samples of size \(s\) divisible by three, correct **component totals** to within \(o(s)\) exits and use matching to put a one-unit discrepancy on only \(o(s)\) vertices. In the proof \(s\) is a sample size, unrelated to §1.4.

**PROVED · Components and independent cells.** Put \(J_0(x,y)=W(x,y)(1-W(x,y))\), symmetric with degrees at least \(\delta>0\). Split along zero cuts into components \(C_1,\ldots,C_m\) having no further positive-measure zero cut. This terminates since each part has measure at least \(\delta\). Within a component, cuts with both sides of measure at least any fixed \(\eta>0\) have a uniform positive lower bound on their integral of \(J_0\). Otherwise take a weak \(L^2\) subsequential limit \(u\in[0,1]\) of the side indicators. This compactness follows by diagonal extraction on a countable orthonormal basis and the norm bound. The integral against \(u(x)(1-u(y))\) passes to the limit by approximating \(J_0\) by finite rectangle sums. Its vanishing and symmetry force \(u\) to be zero or one almost everywhere by the degree lower bound, giving a forbidden cut. Also, finitely many independent sets cover all but an arbitrarily small measure. Indeed \(D\)-neighborhoods are independent by §1.3, and the expected uncovered measure after \(t\) independent choices is at most \((1-\delta)^t\).

Define
\[
 H_j(x,y)=1_{C_j}(x)W(x,y),\quad \phi_j(y)=\int H_j(x,y)\,dx,\quad
 \bar\phi_j=|C_j|/3,\quad
 K_j(x,y)=H_j(x,y)-1_{C_j}(x)/3-\phi_j(y)+\bar\phi_j .
\]
Both marginals of \(K_j\) vanish. Use zero \(W\) between repetitions of a point, including the diagonal. This convention preserves triangle exclusion. For a list of \(s\) points \(x_i\), with \(n_j\) entries in \(C_j\), one has
\[
 \Delta_j:=\sum_{i,l}H_j(x_i,x_l)-s n_j/3
 =s\sum_i(\phi_j(x_i)-\bar\phi_j)+\sum_{i,l}K_j(x_i,x_l).       \tag{47.9}
\]

**PROVED · A finite reserve for the first moments.** Fix an arbitrarily small tolerance \(\epsilon>0\). We give details of the simultaneous approximation because the first sum in (47.9) needs absolute error \(O(\epsilon)\), even in many dimensions. In the affine span of the essential range of \(\phi=(\phi_j)_j\), choose finitely many typical points, called anchors, whose profile vectors have the mean in the relative interior of their convex hull. Indeed the mean is in the relative interior of the closed convex hull, since a supporting functional attaining its mean bound is constant almost surely. Approximate the vertices of a small enclosing simplex there by convex combinations of typical profiles. Use a countable list of independent typical points dense in the essential range, all satisfying the degree and marginal conditions, with all pair and triple conditions valid on distinct points of the list and almost surely with fresh draws. Such a list exists by countable intersection and Fubini.

Choose an anchor profile \(v_0\) and a basis of differences of anchor profiles from \(v_0\). They give linear coordinates on the difference space and a lattice of integer coordinates. In the quotient torus, the closed subgroup generated by all typical profile differences from \(v_0\) has a finite \(\epsilon\)-net of integer combinations of differences from the countable list, in the original profile norm modulo the lattice. This follows by density and compactness. Add the finitely many points used to the anchors. Along unbounded multiples \(s\) of three, \(s(\bar\phi-v_0)\) comes within \(\epsilon\) of the lattice by the pigeonhole principle applied to multiples of \(3(\bar\phi-v_0)\) in the torus (an exact period may also be repeated).

For any \(M\to\infty\), suppose \(s-M\) ordinary points have profile sum \((s-M)\bar\phi+e_0\), with \(\|e_0\|\le\kappa M\) for a sufficiently small fixed \(\kappa>0\). We can add \(M\) anchors with repetitions to give total profile within \(2\epsilon\) of \(s\bar\phi\). Indeed \(\bar\phi-e_0/M\) has a convex representation on the anchors with all coefficients uniformly positive, by reserving a small positive share of every anchor and using the interior ball. Round the \(M\) coefficients in count units to integers summing to \(M\) at bounded error. Modulo the lattice the residual lies within \(\epsilon\) of the subgroup by the choice of \(s\). Correct it by a net element, then by a lattice vector, each implemented by exchanging copies with the base anchor. All exchanges are bounded independently of \(M,s\) since the rounded residual and the net are bounded. The available counts therefore suffice. In dimension zero use one anchor and no exchanges.

**PROVED · Sampling the ordinary points.** Choose a small fixed \(\alpha>0\), then a much smaller \(\beta>0\), and put \(M=\lfloor\alpha\sqrt s\rfloor,\ N=s-M\). Take a fixed finite partition refining components, the disjointified independent sets above with exceptional mass at most \(\beta\), and block approximations to each \(H_j,\phi_j\) of \(L^2\) error at most \(\beta\). Split the concatenated cells into \(N\) equal strata, drawing independent \(X_i\) as before. With probability bounded away from zero we have simultaneously
\[
 \|e_0\|\le C\beta\sqrt N+O(1),\quad
 \left|\sum_{i,l\le N}K_j(X_i,X_l)\right|\le C\beta N+O(\sqrt N),\quad
 \left|\sum_{i\le N} K_j(x,X_i)\right|+
 \left|\sum_{i\le N} K_j(X_i,x)\right|\le C'\sqrt N
\]
for every \(j\) and every anchor \(x\). Here \(C,C'\) can depend on the number of components and anchors, independently of the partition fineness. The lower-order constants can depend on the partition.

For the first and last bounds use the variance of independent sums and the zero mean after summing the stratum laws. In the first bound use the predictor on each unmixed stratum and pay a bounded cost per mixed stratum. For the middle bound put \(\xi_i=\delta_{X_i}-\mathcal L(X_i)\), where \(\mathcal L\) denotes the sampling law. By centering, the entire sum equals \(\sum_{i,l}\int H_j\,d\xi_i d\xi_l\). Diagonal summands vanish on unmixed independent strata. Others cost at most four each and occur on at most \(\beta N+O(1)\) strata. Off diagonal only identical or reversed ordered pairs can have nonzero covariance, by independence and centering. On two unmixed strata subtract the constant block predictor. The second moment of the centered error is at most the mean square of the residual on that rectangle, since subtracting conditional means on both axes is an orthogonal projection. Thus the off-diagonal variance is at most \(2\beta^2N^2+O(N)\). Chebyshev and a finite union bound give the claims.

Choose \(\alpha\) so that the two cross sums with \(M\) anchors and their \(O(M^2)\) internal term together cost at most \(\epsilon s\) in each canonical sum. Then choose \(\beta\) to ensure both the reserve condition and \(C\beta<\epsilon\). Make the reserve correction above. In (47.9) we obtain \(|\Delta_j|\le5\epsilon s\) for all sufficiently large admissible \(s\). Every direction used is legal almost surely, even for adaptive choice among the finitely many anchors.

**PROVED · Cuts and rounding.** The following additional events have probability tending to one, so the sample can meet them too.

* Each ordinary or anchor row has \(W\)-sum \(s/3+o(s)\) and \(J_0\)-degree at least \(\delta s/2\) in the final list. Condition on the row point, omit its own summand and apply the fourth-moment bound \(O(N^2)\) for sums of independent bounded centered variables (only indices occurring at least twice survive). A union bound at error \(N^{9/10}\) suffices. The reserve changes sums by \(O(\sqrt s)\).
* In each component every cut in the list with both sides of size at least \(\delta s/4\) carries at least \(c s^2\) of \(J_0\) for some fixed \(c>0\). To verify this, couple each sampled position to its entire ordinary stratum. Approximate \(J_0\) by a bounded block kernel to \(L^1\) error smaller than one tenth the positive continuum cut bound for side measures \(\delta/8\), and include its cells in the fixed partition before sampling. The sampled absolute errors averaged over distinct positions have expectation at most that error and variance \(O(1/N)\) since disjoint pairs are independent. Mixed strata and diagonals cost \(o(1)\). Thus the block comparison on the original and sampled spaces loses less than half the cut bound with probability tending to one. Drop reserve positions and mixed strata when transferring a cut, assigning the omitted portions of its continuum component arbitrarily. Their measure is \(o(1)\). This proves the assertion uniformly over cuts.

For smaller sides, the degree lower bound gives cut mass at least \((\delta/4)s\) times the smaller cardinality. Consequently in each component the available fractional mass going **out** across any cut is at least \(c_1 s\) times the smaller cardinality, since \(W\ge J_0\) and \(J_0\) is symmetric. Pairs between components have fixed orientations or are gaps. The total fractional exits in each component are therefore integer, and so are the \(\Delta_j\). Request \(s/3\) exits per position, changing by \(\operatorname{sgn}\Delta_j\) on \(|\Delta_j|\) distinct positions of component \(j\). There are enough positions for small \(\epsilon\), as \(n_j/s\to|C_j|\). Subtract fixed exits, including those within the component. The remaining demands are nonnegative for large \(s\) by the flexible degree bound and differ from the old fractional flexible loads by \(o(s)\) per position. Their component total is unchanged. On a subset the total change is therefore \(o(s)\) times the smaller cardinality. Across a cut the flexible mass in **each** direction is at least the \(J_0\) cut bound. This gives Hall's inequalities on the flexible pairs, and a matching realizes all demands exactly.

With \(D_*=\sum|\Delta_j|\le5m\epsilon s\), the resulting uniform excess at one is at most
\[
                  -3/s+15D_*/s^2<0
\]
for sufficiently small \(\epsilon\). Here the squared deficits cost at most \(9D_*/s^2\) and the density error at most \(6D_*/s^2\). This proves the lemma.

**PROVED · Application.** Under (47.2), \(f\ge1/C\) almost everywhere since the exceptional lifted mass tends to zero and \(P\to1\). Then (47.4) and the fixed upper bound on \(f\) give a positive essential lower bound on \(v\), contradicting the lemma. Reverse to use \(\lambda\). Under one-sided \(\ell_1\) convergence to uniform take \(C=2\). Thus a positive \(E\) requires unbounded rescaled tails in both laws, even after discarding sets of vanishing mass.


### 1.6 PROVED / BARRIER · Exactly what the comparison estimates can exclude

Use A41 (15), so \(x,z\) are probabilities and \(U=K^Tx,\ V=Kz\) satisfy \(kU+V,U+kV\le0\). Write
\[
 r=np/P,\quad l=n\lambda/P,\quad
 D_*=\sum_i[(r_i-1)^2+(l_i-1)^2],\qquad \tau=kne/P .
\]
**PROVED · A variance exclusion on the scale of exceptional labels.** Two necessary conditions are
\[
 D_*\ge\frac1{1+k^2}\min_{j\in\mathbb Z,\ j\ge1}
                    \frac{(jh+2\tau)^2}{j},\qquad
 D_*>\begin{cases}2/5&k=2,\\
 (k^2-3)/(k^2-1)& k\ge3.\end{cases}    \tag{47.10}
\]
Indeed \(p^TU=\lambda^TV=e\) and \(U_+,V_+\le1/k\). On the \(j\) labels where \(r>kl\) or \(l>kr\), A45 (B9) at one requires total positive excess of \(r-kl,l-kr\) at least \(2\tau\). Thus \(j\ge1\). Restoring \(h\) per label and applying Cauchy proves the first claim. With (47.1) the minimizing integer is eventually one, since \(2\tau/h<1\).

For the second, set \(a=\max r_i/l_i,\ b=\max l_i/r_i\). Then \(ab>k^2\), since otherwise for \(b/k\le t\le k/a\) both positive parts of A45 (B9) vanish. By equality of sums both maxima exceed one. The two distinct extremal labels cost at least \(\chi(a)+\chi(b)\) in \(D_*\), where \(\chi(x)=(x-1)^2/(1+x^2)\) is the squared distance of \((1,1)\) to the line of ratio \(x\). Decrease the ratios toward one until their product is \(k^2\), strictly reducing the sum. Write them now as \(kw,k/w\), and put \(C=(k+1/k)/2,\ Z=(w+1/w)/2\ge1\). The reduced sum is
\[
          2-\frac{2CZ}{C^2+Z^2-1}.
\]
At \(k=2\) the fraction is largest at one by differentiation. For \(k\ge3\) it is at most \(C/\sqrt{C^2-1}\) by the arithmetic-geometric mean inequality. This proves (47.10). At bounded *mean* variance these restrictions can still leave many exceptional labels.

**BARRIER · Simultaneous numerical tests.** The following algebraic family checks the logical strength of (B9)–(B11) with the new rate. It deliberately allows loops and opposing entries. It is not a legal graph. For fixed \(q\), \(n>q^3\), put
\[
 R=1+k e_1,\quad C=1+k e_2,\quad \alpha=4q,\qquad
 H=\alpha RC^T+I/q,\quad K=qI-\eta RC^T,\quad
 \eta=\frac{q^2\alpha}{1+q\alpha(n+2k)},\qquad A=(J+K-I)/q .
\]
Thus \(K=H^{-1}\), \(0<A_{ij}\le1\) since \(\eta<q/n\). Use \(e,p,\lambda\) from the inverse formula. We have
\(e^{-1}=1+\alpha(n+k)^2+n/q\),
\(p=e[\alpha(n+k)R+1/q]\), with \(C\) on reversal. Consequently \(ne\to0\), both laws are \(\ell_1\)-uniform up to \(O_q(1/n)\), their rescaled entries are bounded and \(D_*=O_q(1)\). Put \(u=e_1-ke_2,\ w=e_2-ke_1\). The vectors \(H^Tu=\alpha C+u/q,\ Hw=\alpha R+w/q\) are positive of equal mass. Normalizing gives actual comparison, with \(U,V\) the same positive multiple of \(u,w\). Thus (B9) holds by its pairing proof, and (B11) holds for **every** shift by A45's norm argument, which only uses the comparison and positive inverse.

Even (B10) holds in both directions. For \(i\ne l\) the squared distance of columns of \(qA\) is at least \(2k^2\) since \((R_i-R_l)(C_i-C_l)\le0\). Thus \(D_{il}\ge 2k^2-2q/h\ge2\) in A45's notation. Meanwhile \(\phi(H_{jj})\le4(\alpha q+1/q)<2\alpha^2\), and all entries of \(H\) are at least \(\alpha\). This shows why combining just the three numerical tests with the improved rate cannot prove the general exclusion. **OPEN** for a legal inverse with all the other incidence and erasure information, even under mean-square convergence of the rescaled laws.

## 2. PROVED / KILLED · Radius kernels and selector packing

### 2.1 PROVED · Two finite characterizations and a more flexible lift

Write \(U_{ij}=1\) for reachability within \(h=q-2\) steps, including holds. On a legal binary host \(D\) let \(A_D,F_D\) denote the adjacency and gap matrices. Call \(P\) a kernel here if doubly stochastic, supported on \(U_D\), with
\[
 h(PA_D+A_D^TP^T)\le 2F_D.
 \tag{R47}
\]
This certificate transports the input by one of two matrices, \(I,P\). For a probability \(b\), let \(g=b^TF_D b,\ l=1-\|b\|^2\). Hold when \(qg\ge hl\), paying \((l-g)/2\le l/q\). Otherwise take \(P\), paying at most \(g/h\). In both cases the chosen matrix \(K\) has \(\|K^Tb\|\le\|b\|\) by Jensen and
\[
 qh(b^TKA_D b)^2\le g(1-\|K^Tb\|^2).
\]
For an actual graph with input probability \(x\) and reachable marginal \(p\), the corresponding bound \(qh(p^TAx)^2\le x^TFx(1-\|p\|^2)\) proves \(D_{q,h}\ge0\). Indeed every nonnegative price vector \(v\) gives mean reachable minimum of \(Ax+v\) at most \(p^TAx+\|p\|\|v\|\le\sqrt{x^TFx/(qh)+\|v\|^2}\).

**PROVED · Direct criterion.** For a given graph delete from the bipartite board \(U\) every move \(i\mapsto j\) with \(O_j\not\subset F_i\), using \(F_i\) as a set. A kernel exists iff this board has perfect matchings and for every nonnegative price \(\pi_{ir}\) on unordered gap pairs, extended symmetrically and by zero elsewhere, some perfect matching \(\sigma\) has
\[
 h\sum_i\sum_{r\in O_{\sigma(i)}}\pi_{ir}\le 2\sum_{i<r}\pi_{ir}.
\]
Zero capacities force the deletions. The remaining doubly stochastic matrices are exactly mixtures of the board's matchings by Birkhoff decomposition. Separate the convex hull of their symmetrized load vectors from the lower orthant with upper endpoint \(2\mathbf1\) if disjoint. Separation supplies exactly such a nonnegative price with the reverse strict inequality for every matching. Equivalently use the finite LP (R47) directly. On a Cayley graph with arcs \(i\to is\), \(s\in S\), averaging over left translations gives an exact reduction to probabilities \(r\) on the word ball of radius \(h\). Put \(c(t)=\sum_a r_a\,1_{a^{-1}t\in S}\). The test is \(h(c(t)+c(t^{-1}))\le2\,1_{t\notin\{1\}\cup S\cup S^{-1}}\) for every group element, since each right shift is a permutation.

**PROVED · Projection criterion.** [A43 §3](dag_turn43_trackA.md) already permits arbitrary hosts with disjoint flexible landing sets. For the binary version with (R47), the following finite search is exact even if stochastic images were originally permitted. Enumerate legal hosts on at most the actual order, nonempty retained sets \(R\), disjoint nonempty landing sets \(L_j\), and single images \(f:R\to V(D)\). Keep precisely the following data.

1. Adjacent retained labels have equal or adjacent images. Each \(w\in L_j\) has \(O_w\subset R\) and \(f(O_w)\subset O^D_j\).
2. Every retained \(i\) can reach \(L_{f(i)}\) within \(h\). Every discarded label can reach every landing set within \(h\).
3. Solve the host kernel LP with \(P_{aj}=0\) if some \(i\in f^{-1}(a)\) cannot reach \(L_j\) within \(h\).

Indeed, testing the copositive gap difference of A43 on basis vectors and their pair sums forces every possible image pair of equal or adjacent roots to be equal or adjacent. The binary landing cost bound forces every supported image of each exit to belong to the required host exit set. Selecting one image per row preserves reachability. Conversely these tests give the A43 bounds entrywise. For \(a=x(R)>0\) project \(x_R/a\) to \(b\) and apply \(K\) as above. Retained roots realize their projected moves by any reachable members of the required landing sets. Discarded roots use the resulting host marginal \(K^Tb\) directly. The landing totals equal that marginal, actual cost is at most \(a\) times host cost and \(x^TFx\ge a^2g\). At \(a=0\) all landing costs vanish. The order bound follows from disjointness. This characterizes existence for these projection rules, without asserting necessity for the shipment inequality.

**PROVED · Overlapping destinations by quadratic tests.** With all roots retained one can dispense with assigned landing sets. Take a stochastic actual-to-host matrix \(H\) and, for each \(K=I,P\), an actual stochastic matrix \(T_K\) supported on \(U\). It suffices that
\[
 F\succeq_c HF_DH^T,\qquad
 HK A_DH^T\succeq_c T_K A,\qquad
 HK K^TH^T\succeq_c T_KT_K^T,
\]
where \(V\succeq_c W\) means \(x^T(V-W)x\ge0\) for all \(x\ge0\). The three tests compare gap, cost and squared marginal norm directly with \(b=H^Tx,\ p=T_K^Tx\). Their entrywise versions suffice. This permits destination overlap whenever the last inequality pays for it. For a purely combinatorial family put a DAG at each position of **any** legal host with (R47), use subsets of forward joins and take internal sinks as landing sets. Require reachability to a local sink and to some sink of each positive kernel destination within \(h\). Positive projected steps of a cycle would form a closed walk in the host. If the host has acyclic outgoing neighborhoods then so does the lift, by ordering the local cell first and then the host exits in topological order. This applies to both the punctured product and the 39-position Cayley host of [A45 §3](dag_turn45_trackA.md). The lab checks missing joins and uneven multiplicities on both at four and five.

### 2.2 KILLED · Direct kernels can fail even after the matching test

**PROVED · Sharp classification.** Replace the positions of the directed \(N=q+1\) cycle by independent cells of positive sizes \(n_i\), with all consecutive forward joins. For every \(q\ge3\), (R47) exists **iff the cell sizes are all equal**. The graph is strong with independent outgoing sets and triangle-free underlying graph. Every size profile passes the adaptive shipment inequality for every input by projection to the cycle with equal shares on shifts \(1,\dots,h\).

To prove necessity, average the probabilities of each destination cell over the starting cell, obtaining \(R_{ij}\). No holds are possible by the zero capacities. Thus \(R\) is stochastic on shifts \(1,\dots,h\), with \(n^TR=n^T\). For distinct nonconsecutive positions \(i,j\), averaging over the two cells gives
\[
 h(R_{i,j-1}+R_{j,i-1})\le2 .
\]
All such inequalities are tight since for fixed \(i\) the first terms sum to one before the factor \(h\), and there are \(h\) partners per position. Summing at fixed \(i\) now gives column sum one at \(i-1\) as well. Therefore
\(\sum_{ij}R_{ij}(n_i-n_j)^2=0\)
by the row, column and stationarity equations. Every positive transition preserves size.

View the cyclic list of sizes as transitions \(n_{i-1}\to n_i\). Any two different positions in this list have the head of one equal to the tail of the other, by tightness for nonconsecutive positions and automatically for consecutive ones. In a nonconstant list a size can therefore be left for another size only once, so its occurrences form one cyclic run. At most one size can have a run longer than one, since loops on two distinct sizes violate the same pair condition. There is a singleton size class, impossible for \(R\) without holds. Conversely uniform shares on the \(h\) forward positions followed by uniform choice in the destination cell give a kernel at equal sizes.

For every \(q\ge4\), take just cell zero doubled. There is a safe perfect matching sending its two labels to positions 1 and 2, positions \(1,\ldots,N-3\) forward by two, and the last two to distinct copies of zero. Thus the capacity obstruction survives Hall's condition.

**KILLED · Strong prime witnesses from the exact search.** The same separation occurs without homogeneous cells. Here are outgoing bit masks in vertex order with bit zero denoting vertex zero. The cell sizes specify consecutive positions of a cycle projection with missing joins.

| \(q\) | sizes | masks |
|---|---|---|
|4|2,2,2,1,1|8,4,48,16,64,64,128,3|
|5|1,2,2,2,1,1|6,8,16,64,32,128,128,256,1|

The lab deletes joins in an asymmetric cycle expansion and stops at the first strong prime at each cutoff passing the zero-capacity matching LP and failing the full LP. Every reachable move including a hold is a variable. For the homogenized inequalities \(Lw\ge0,\ Ew=0,\ w\ge0\), normalization coordinate \(w_0\), infeasibility is replayed with integer multipliers \(\alpha\ge0,\beta\) and \(D>0\) satisfying \(\alpha L+\beta E\le-D e_0^T\). Feasible points are checked with integer scaling. The graph search is sampled. The failures and all-input projection successes are exact. Every row still reaches some member of each required forward cell by consecutive steps. On these two witnesses and the two doubled examples the lab also verifies twelve individual global QP optima using [A39's](dag_turn39_trackA_lab.py) rational marginal oracle. The oracle checks the supporting linear functional against a cheapest reachable destination from each row. **OPEN** whether every strong legal graph with acyclic outgoing neighborhoods admits some kernel projection, or satisfies the radius inequality independently.

### 2.3 PROVED · Arbitrary depth with selected and shared terminals in both colors

Use the minimal selector reduction and notation of [A45 §2](dag_turn45_trackA.md). Thus \(q=3\), each row chooses the last available exit in its own topological order and a sink holds. In a smallest induced packing failure there are positive probability weights \(p\), \(w=P^Tp\), and \(3Ap+w=(1+c)\mathbf1,\ c>0\). Here \(P_{i,\sigma i}=1\) is the selector matrix and the packing target is \(3Ap+P^Tp\le\mathbf1\) for a probability \(p\). For \(S=\sigma^{-1}(j)\), write \(T_i=S\cap O_i,\ m_i=p(T_i),\ e_i=p(F_i\setminus(S\cup O_j))\). A45 (S4) gives
\[
 \sum_S L_S=-3c,\quad
 L_S=p(S)^2-3\sum_{i\in S}p_i(2m_i-e_i)+\sum_{i\in S}(w_i^2-2p_iw_i).
\]
Use (S5) on internal arcs \(i\to a\), namely
\(3e_i\ge3(m_i-m_a)+w_i+2w_a-3p(\sigma^{-1}(a)\cap I_i)\)
and \(e_a\ge\sum_{i\in S:i\to a}w_i\).

**PROVED · Fiber theorem.** Suppose the fiber is a bipartite DAG, and every selected member is a terminal. Arbitrary numbers of terminals in **both** colors may be selected and shared. Require that no label selecting such a terminal \(a\) hits an internal predecessor of \(a\) (clean terminal arcs). Then \(L_S\ge0\). There is no requirement that all nonterminals have terminal exits. Isolated members may first be dropped by the nonnegative original charges as in A45. A further version allowing selected nonterminals is given below.

For any nonnegative masses define the combinatorial function
\[
 f=\sum_i p_i\left(m_i+\min(\{m_i\}\cup\{m_a:a\in T_i\})\right).
\]
Write \(x,y\) for total masses in the two colors. First we need the strengthened prefix bound
\[
 E=(x+y)^2-3f\ \ge\ (\max(0,x-2y,y-2x))^2 . \tag{S47}
\]
Indeed the reverse order argument of A45 (S7) gives \(f\le xy+xG+yH-G^2-GH-H^2\) with \(G,H\ge0,\ G+H\le\min(x,y)\). It applies to this exact sum by taking the first processed successor. The ordinary nonnegative bound follows by the squares in (S7). If \(y\ge2x\), the last five terms are at most \(xy-x^2\). The difference is \((y-2x)(x-H)+G^2+G(H-x)+(H-x)^2\ge0\). Interchange colors for \(x\ge2y\).

In one color take the set \(Z\) of selected terminals with mass \(z>0\). Let \(N\) be the rows hitting at least one of them, of total mass \(n\). Write \(r_i=p(T_i\cap Z)\) on \(N\), \(q_a=p(I_a\cap N)\) on \(Z\), and \(D=\sum_N p_i(z-r_i)=\sum_Z p_a(n-q_a)\). Average (S5) over \(T_i\cap Z\) with weights \(p_a/r_i\). The row contributes at most its summand in \(f\) before the extra payment \(2\sum_{a\in T_i\cap Z}p_aw_a/(3r_i)\) inside \(2m_i-e_i\). All other nonterminal rows use the minimum in \(f\) by (S5) and \(e_i\ge0\). Completing squares in \(w_a\), the loss for this color is at most
\[
 \sum_Z p_a^2(1-q_a/z)_+^2\le (z-n)_+^2+2D .
\]
Use \(p_a^2\le zp_a\) and the slope bound \(2/z\) on the clipped square. For an empty set use zero throughout. Write \(u,v\) for \((z-n)_+\) in the two colors respectively, and \(D_*\) for the sum of both missing masses.

Complete every join \(N\to Z\) in each color. Terminal status is unchanged, acyclicity persists and \(f\) increases by at least \(D_*\). Indeed every changed row already has a terminal exit, and the successor minima elsewhere cannot decrease. Denote this enlarged value by \(f_1\). Now reduce the masses on each \(Z\) proportionally to total \(\min(z,n)\), keeping the graph. Call the new totals \(x_0=x-u,\ y_0=y-v\), and the new value \(f_0\). Then
\[
 f_1-f_0\le u x_0+v y_0 .
\]
Restoring \(u\) increases direct exit mass only on the corresponding \(N\), paying \(un\) in the sum. Their bonuses remain zero. Only nonterminal rows of the first color can gain through a successor's increased exit mass, at most \(u\) per unit mass. Their mass is at most \(x-z\). When \(u>0\), \(n+x-z=x_0\). The other direction gives the second term.

Put \(E_1=(x+y)^2-3f_1\), and define \(E_0\) analogously. It follows that
\[
 E_1\ge E_0+(u+v)^2+u(2y_0-x_0)+v(2x_0-y_0).
\]
We claim \(E_1\ge u^2+v^2\). If both linear coefficients are nonnegative the displayed inequality suffices. Otherwise suppose \(d=y_0-2x_0>0\), exchanging colors if needed. Since \(E_0\ge d^2\), the first lower bound suffices unless \(v(d-2u)>d^2\). In this case \(d>2u\), so (S47) directly at the enlarged masses gives \(E_1\ge(d+v-2u)^2\ge v^2+2d^2\ge v^2+u^2\). Hence \(E\ge u^2+v^2+3D_*\), paying both terminal losses with \(D_*\) left over. This proves the fiber theorem.

**PROVED · Extra allowance.** One may also have selected nonterminals if all arcs into those labels are clean, and for each such label \(i\) the mass of its unselected terminal exits is at least \(2p_i/3\). Indeed cleanliness preserves the minimum bound defining \(f\), and the second charge in (S5) on the unselected terminals pays \(2p_iw_i\) simultaneously. These are mass-dependent sufficient conditions at a putative minimum.

**PROVED / OPEN · Scope.** The tests may be mixed fiber by fiber with (S6) and the earlier tests in every possible induced minimum. If all pass, summing contradicts \(-3c<0\), proving hereditary packing under those hypotheses. The lab verifies the square identities, both prefix bounds, completion, mass reduction and the terminal losses in 240 sampled weighted DAGs. A four-clique-free graph has triangle-free fibers by adjoining their common head. Nonbipartite triangle-free DAGs, general incoming selections on nonterminals, dirty terminal arcs and cyclic fibers remain open for this method.

## 3. KILLED / PROVED / OPEN · Translated windows and collective forcing

### 3.1 PROVED · The original round and its relaxation

Use \(0\le t\le1,\ y\ge0,\ {\bf1}^Ty\le1,\ s=Bt-1\ge0,\ Lt=B^Ty\).
Strictness means \({\bf1}^Ty<1\). Test each \(s_i=0\) and each \(y_i=0\) separately on this weak system. Each empty face forces the partner equation. Impose the entire batch, then test strictness.

Use the [T45 §7](dag_turn45_trackA.md) construction on \(C_N^{1,\ldots,d}\), \(N=qd+1\). Each nonempty exterior group receives from the predecessors of its position and sends to its position and all successors. Allow arbitrary legal interiors and arbitrary subsets of eligible intergroup joins. The core positions may be balanced blocks as there, meaning legal graphs with a positive probability \(p\) satisfying \(Bp=B^Tp=\mathbf1\), with whole joins as prescribed between core and exterior. Let \(a,u\) be core input and price totals, \(b,v\) exterior totals and \(e\) the core slacks (balanced averages for blocks). Write
\[
 D=a+b,\quad Y=u+v,\quad W=D+hY,\quad f=e+b,\quad g=e+kb+hkv,
 \qquad F_0=\operatorname{avg} f,\quad G_0=\operatorname{avg}g.
\]
By grouping and subtracting stationarity as in T45 (C1)–(C2),
\[
 BD=1+f,\quad LD=B^TY+b+kv,\quad
 1-\textstyle\sum Y=\operatorname{avg}(kv-e),\qquad
 a_i-u_i\ge qv_i/2\quad\text{at occupied positions}.
\]
One zero exterior slack forces all five variables there to vanish. In translated order (ordinary step \(d\)), the proposed relaxed equations for every \(r\) are
\[
 qD_r=\sum_{j=0}^{k}(a-e)_{r+j}+qF_0,\qquad
 qW_{r+k}=\sum_{j=0}^{k}(W+g)_{r+j}-qG_0.
\]
The test retains nonnegativity, the five zeros at 0, \(G_0\ge kF_0,\ F_0=1,\ 2a\ge qv\), dropping the occupancy-dependent \(u\) charge and all other exterior information.

### 3.2 KILLED · Every finite radius at every \(q\ge4\)

**PROVED.** There are periodic witnesses even with \(G_0>kF_0\). Restrict their periodic extensions to any proposed window. Thus no family of multipliers of the stated kind exists. At four and five the lab gives periods 21 and 26, respectively. For \(4\le q\le15\) it constructs exact homogeneous primal witnesses with \(N=5q+1\) for \(q\le6\) and \(4q+1\) otherwise. It also checks the original two core matrix equations with the constant 1 in coverage replaced by \(\sum D-F_0>0\). Division by \(F_0>0\) gives the required normalization. These finitely many certificates supply the initial range of the following universal counterexample.

For \(q\ge16\) use period \(h=q-2\), indices \(0,\ldots,h-1\). Take \(b=0\) and all five variables zero at 0. Put
\[
 a_i=1-k^{i-h}\quad(2\le i<h),\quad a_1=a_2/q,\quad
 e_1=h+a_1,\quad e_i=0\ (i\ne1),
\]
\[
 v_1=2a_1/q,\qquad v_i=3a_i/(2q)\ (2\le i\le h-2),\qquad v_{h-1}=0.
\]
Use the period averages for \(F_0,G_0\). Each window is one period plus two positions. Subtracting the forward equation at zero reduces the others to
\(q a_i=(a-e)_i+(a-e)_{i+1}+h\), true by construction. All residuals sum to zero, proving the equations themselves.

Set \(W_0=0\). For a trial \(z\in[1,3/2]\) calculate
\[
 kW_i=W_{i-1}+g_{i-1}+g_i-z\qquad(1\le i<h).
\]
Choose a fixed point \(z=W_{h-1}\). Then \(g_{h-1}=0\) makes this the reverse window equation after subtracting the one ending at zero. Again all residuals sum to zero.

Here are details ensuring feasibility. Write \(c=1-k^{-2},\ R=3hk/(2q)\) and \(\ell=h+(1+2hk/q)c/q\). Then
\(\ell\le g_1\le q\le R,\ Rc\le g_i\le R\) for \(2\le i\le h-2\). The bounds
\[
 q(\ell-3/2)>k^2,\quad Rc-3/2>k,\quad
 2+2R<3k,\quad 2+R<3k/2
\]
follow by clearing positive denominators and expanding at \(q=16\), as checked in the lab. Inductively \(0\le W_i\le3\) and \(1\le W_{h-1}\le3/2\), so continuity gives the fixed point. Also \(W_1\ge(h-3/2)/k>3/q\), and \(W_1+g_1-z=q(g_1-z)/k>k\). Hence for \(i\ge2\), \(W_i\ge1+g_i/k\ge a_i+hv_i\). Taking \(u=(W-a)/h-v\) gives nonnegative prices. Finally \(k\sum v\ge3k(h-3)c/(2q)>h+1/q\ge\sum e\), yielding \(G_0>kF_0\).

**BARRIER.** These are counterexamples to the window implication. They supply no admissible exterior realization. The next theorem uses the lost charge and the global normalization together.

### 3.3 PROVED · A gap condition with arbitrary legal interiors

Let \(r\) be the largest run of unoccupied positions in circular **translated** order, assuming at least one group. Put \(C_k=(37k+15)/(4k)\). If
\[
 \boxed{\qquad \frac{r C_k}{h}+\frac1N<\frac{h}{2k}\qquad}                 \tag{47C}
\]
then even the initial weak system excludes strictness. This permits arbitrarily many holes and gaps growing linearly with \(q\). With no groups the conclusion follows directly from the mass identity. At complete occupancy the same proof works whenever \(1/N<h/(2k)\). At the remaining endpoint \(q=3,N=4\), strictness requires \(\sum v>0\) and the averaged inequality in T45 §7.1 is strict at each \(v_i>0\) by its squared-price term.

**Proof.** Let \(U=B^{-1}\) on the interval core. In the translated order the total variation of any column of \(U\) or \(U^T\), meaning the sum of absolute circular first differences, is at most \(C_k/k\). To see this use the shift \(S\) and renewal series of [T43 §7.2](dag_turn43_trackA.md). On nonconstant modes the inverse has symbol
\(1-(q/k)f(z)\), \(f=(1-\sum_{j=1}^k z^j/k)^{-1}\), from \(B(I-S^q)=qS-kI-S^q\).
Write \(c_j=[z^j]f\). The initial \(c_0=1\) is followed by \(k\) increasing terms \((1+1/k)^{j-1}/k\), with oscillation at most \(7/(4k)\) since \(\exp(1)<11/4\). Each subsequent block of \(k\) is formed by averaging the last \(k\) terms at each step. Its oscillation contracts by \(\theta=(k-1)/(2k)\) since each new average gives old position \(l\) weight at least \(l/k^2\), directly or through the first \(l\) new values. The nested ranges converge to \(2/q\) by taking the limit of \((1-z)f(z)\) as \(z\uparrow1\).

The first two coefficients of \((1-z)(1-qf/k)\) are \(-1/k,-1/k^2\). From indices 2 through \(k\) the absolute differences of \(c\) sum to at most \(7/(4k)\), and the next difference is at most \(1/k\) by \(k(c_j-c_{j-1})=c_{j-1}-c_{j-1-k}\) at \(j=k+1\). From \(j=k+2\) onward, group this recurrence by the block containing \(j-1-k\). The two terms lie in that block's range, so the sum of absolute differences is at most \(7/(4k(1-\theta))\). Fold the absolutely convergent coefficients modulo \(N\), then correct the constant mode from \(-2/k\) to zero at cost \(2/k\) in column norm. The resulting bound is
\[
 k^{-1}\{3+1/k+(q/k)(11/4+7/[4(1-\theta)])\}=C_k/k .
\]

Write \(H=D-Y,\ B_*=\sum b,\ V_*=\sum v\). Here \(hH=kD-W\), with \(B^TW=(q\sum D-1)1-g\). The grouped identities (equivalently A43 §7.3) give \(hH=(kU+U^T)e+k(U+U^T)b+hk U^Tv\) up to a constant vector. Since \(\sum e\le kV_*\), we have
\(\operatorname{TV}(H)\le 2C_k(B_*+kV_*)/h\).
At occupied positions \(H_i\ge b_i+hv_i/2\). The total negative part on the holes costs at most \(r\operatorname{TV}(H)/2\), by descending from and returning to nonnegative endpoints of each run. But \(\sum H=(B_*+kV_*)/N\) by the core equations. Comparison gives (47C)'s contradiction whenever \(V_*>0\), as required. \(\square\)

### 3.4 PROVED · A collective exclusion with seventy independently optional joins

Let \(G\) be the 20-position graph of T45 §7.4. The three collective examples of T45 §7.5 are \(G\), then deletion of \(16\to7\), then the additional deletion of \(17\to4\), in zero-based order. Their determinants \(\det(I+A+2A^T-J)\) are respectively \(2772871,1580439,524421\). In each graph exactly the slack faces at \(i\not\equiv3\bmod4\) are empty, forcing those fifteen prices to zero. Every other original face is feasible.

**PROVED · Pair structure.** Of the pairs of forced prices, precisely the following exclude strictness. Each actually excludes weak feasibility. In \(G\) the pairs form the undirected pentagon
\[
 (2,6),(6,10),(10,14),(14,18),(2,18).
\]
In **both** edited graphs remove \((2,18)\) and add
\[
 (2,10),(2,14),(5,14),(6,14),(6,18),(10,13),(10,16),(12,14),(14,16).
\]
The lab verifies the three original systems, every face and every pair with exact primal or dual certificates. This identifies the shared obstruction without assuming that individual implications suffice.

**PROVED · Robust family.** Use the following lower adjacency \(G_-\) in tail masks, with \(G\) as upper adjacency.
~~~text
34824 2052 637944 0 524288 526337 769929 524288 526336 526337
526337 0 8192 557209 788481 0 526336 526337 563341 2049
~~~
Keep positions 2 and 6 singleton. Substitute arbitrary nonempty legal balanced blocks at all other positions. Require complete joins on \(G_-\) and choose **any bipartite subgraph independently** at each of the 70 joins of \(G\setminus G_-\). No other interblock arcs are allowed. The resulting graph is legal by contracting runs within a block on any proposed short cycle. One original round excludes even weak feasibility.

Here is the general certificate rule behind the assertion. In a balanced substitution at three write \(b_0\) for the homogeneous threshold, \(x,y\) for block totals, \(s=(I+3G)x-b_0{\bf1}\), \(E=Lx-(I+3G^T)y\), and \(d_0=b_0-\sum y\). Use a test \(T\) consisting of fixed singleton slack or price rows. Suppose
\[
 \alpha^Ts+\lambda d_0+\beta^TE+\gamma^TT
 +3\sum_{(i,j)\in G\setminus G_-}
 \left[(\beta_j)_+(x_i+y_i)+(\beta_i-\alpha_i)_+x_j\right]
 \ \le\ -D_0 b_0                                                     \tag{47D}
\]
coefficientwise, with \(\alpha,\lambda\ge0,\ D_0>0\). Then \(T=0\) is impossible. Indeed average the block rows using their balanced probabilities. Internal columns give precisely their singleton coefficients since \(B,B^T,L\) each take that law to the ones vector. For a missing arc from block \(i\) into \(j\), one unit of its tail input or price contributes the change \(3\beta_j\) weighted by the missing fraction under the law at \(j\). One unit of head input contributes \(3(\beta_i-\alpha_i)\) weighted by its missing fraction at \(i\). Each fraction lies in \([0,1]\). Therefore (47D) bounds the actual linear combination from above even for nonuniform joins. At a feasible point with \(b_0>0\) and the test rows zero it must be nonnegative, a contradiction.

For \(T=s_2,s_6,(y_2,y_6)\) respectively the lab gives integer multipliers with \(D_0=369796,1469,657056\). The two slack tests are fixed because both outgoing rows are unchanged. The first two exclusions force the two prices to zero. The third disposes of their intersection. These certificates apply independently of the block orders and require no input caps. **BARRIER.** Strictness or primeness need not persist across the whole family.

### 3.5 PROVED · Sampled search for survivors

The lab filters for strong legal primes with nonzero determinant. It tries seeded cyclic completions with three, four and five orbits through order 24, glues two transitive chains across an arc using random partial joins, and edits a pool of strict examples ranked by ascending number of forced equations. Two of every three edit proposals target a forced coordinate by removing an exit of a vertex with empty slack face or an entrance of one with empty price face. Other proposals toggle one arc. Each accepted LP input has a distinct labeled adjacency. The original zero faces are tested independently using integer witnesses or exact Farkas exclusions. The simultaneous test reuses no assumptions beyond the original system and the resulting forced equations.

Of 261 inputs, 92 admitted strictness. The strict counts by source were 4 of 4 seeds, 1 of 107 orbit completions, 25 of 35 glued graphs and 62 of 115 edits. The smallest observed batch had 10 equations. All 92 failed one original round. There was no survivor to split further.

**OPEN.** This is a sampled result. The universal noncore prime claim and the general attachment theorem beyond (47C) and prior sufficient conditions remain open. The periodic obstruction concerns the proposed relaxation only.

## 4. PROVED / BARRIER / OPEN · Reverse deletion of a predecessor set and mixed exterior prices

### 4.1 PROVED · An escape inequality at a single slack, including large repair cost

Use the first failing covering order and the least cost there over all legal graphs, including their reversals, as in [Turn 45 §5](dag_turn45_trackA.md). In this section only, \(m=1-\delta=Q(z)<1\) is the cost, with \(Q(z)=L[z]\). Write \(C=L[B^{-1}e_i]\). Suppose
\[
 Bz=\mathbf1+t e_i,\quad t>0,\qquad B^T\mu=Lz,\qquad
 z>0,\quad \mu\ge0,\quad \mu_i=0,\quad Z=\mathbf1^Tz\ge1 .
\]
The last condition holds throughout \(D=Ct^2\ge\delta\) by Turn 45 (P7). For completeness, a strict positive-score vector for \(K\) would force \(B^{-1}\mathbf1>0\) of mass below one. Indeed on the simplex maximize the least \(B\)-score. A maximizer at value above one cannot have a zero by proper validity. At an extreme maximizing pair (vector, value), all row inequalities must therefore bind by dimension. Scaling gives the asserted equalizer, whose cost is below one by \(hQ(z)=qZ^2-2z^TBz\) applied at that equalizer. Its cost is also \(m+Ct^2\) by stationarity along \(B^{-1}e_i\), a contradiction. Minimax now gives a probability \(\eta\) with \(B^T\eta\le\mathbf1\), hence \(Z\ge1+t\eta_i\).

Write \(I=I_i,\ H=V(G)\setminus(I\cup\{i\})\), and set
\[
 X=z_i,\quad \gamma=qZ-1,\quad v=z+h\mu,\quad V=\mathbf1^Tv=Z+hm,\quad
 Y=v(I),\quad S=Y^2-\sum_{j\in I}v_j^2 .
\]
Here \(0<X<1/q\) by a tight predecessor, and \(Y>0\). Strong connectivity follows by restriction to a terminal component. Use the following two measures of exits from \(I\) into \(H\),
\[
 W=\sum_{j\in I}v_jv(O_j\cap H),\quad
 M=\max_{a\in H}\big[X A_{ia}+v(I_a\cap I)\big],\qquad
 \Gamma=\gamma-qM\ge0 .
\]
In particular \(M\ge X\) by an exit of \(i\). Define \(\rho=(2q^2-2q+1)/q^3\). Then
\[
 \boxed{2qW+h[(\gamma-qX)^2-\Gamma^2]
      \ \ge\ \rho\, qY/k .}                                      \tag{E1}
\]
The inequality uses proper validity on two disjoint reverse restrictions. It does not require a bound on a repair cost, a price cap, or failure of any game lift.

**PROVED · Consequence.** At every cutoff, there must be an arc from \(I\) into \(H\), regardless of internal structure. Otherwise \(W=0\) and \(M=X\), contradicting the positive lower bound. For a sole predecessor \(j\), some exit of \(j\) other than \(i\) is therefore compulsory. By saturation and [Turn 39 (7)](dag_turn39_trackA.md) every such exit \(a\) satisfies \(I_i\subseteq I_a\), hence \(a\in O_i\) and \(i\to a\) is on no shortest allowed cycle. When the graph is four-clique-free these exceptional targets form an independent set, since each is adjacent to both \(i,j\). The theorem excludes the entire configuration \(I_i=\{j\}, O_j=\{i\}\), even with arbitrarily complicated remaining graph.

In fact with one predecessor write \(J_*=O_j\setminus\{i\}\ne\varnothing\). Every \(a\in J_*\) has \(O_a\subset O_i\) by the same saturation test. The tight rows give
\[
 t=X+kz_a+qz(O_i\setminus(O_a\cup\{a\}))>X .
\]
Thus a single predecessor is excluded whenever \(t\le X\). In the four-clique-free case independence strengthens this to \(t\ge X+qz(J_*)-\min_{a\in J_*} z_a\).

**Proof of (E1).** The complementary identities give
\[
 B^Tv=\gamma\mathbf1-t e_i,\quad Q(v)=m(1+qhm),\qquad
 \gamma^2=1+qhm+2qXt,\qquad qY=\gamma-X-t .
\]
For example \(hL=qJ-B-B^T\) gives the first equation and \(Lv=qm\mathbf1-B\mu\), which paired with \(v\) gives the second. Deleting \(I\cup\{i\}\) in reverse leaves scores at least \(\Gamma\), the actual minimum, so \(Q_H(v_H)\ge\Gamma^2\) by proper validity.

Write \(f=v(F_i)\), \(D_0=(\gamma-Y)/q\) and \(T=\sum_{j\in I}v_jv(I_j\cap I)\). By proper validity on the reverse of \(I\), some \(j\in I\) has \(v_j+qv(I_j\cap I)\le Y\). Otherwise the restriction \(v_I\) could be divided by its least internal reverse score to give a cover of mass below one. External predecessors of members of \(I\) lie in \(F_i\) by triangle exclusion. Thus \(\gamma\le Y+qf\), or \(f\ge D_0\), regardless of internal cycles.
The internal cost \(hQ_I(v_I)\) is \(hY^2+2S-2qT\). The mass of gaps from \(I\) to \(H\), weighted at both ends, is
\[
 Y(V-X-Y-D_0)-S/q+T-W.
\]
This follows by removing the incoming and outgoing contacts from \(Yv(H)\). Hence the internal dispersion terms cancel exactly, giving
\[
 h[Q(v)-Q_H(v_H)]=L_0+2qX(f-D_0)-2qW,\quad
 L_0=h(X^2+Y^2)+2q[XD_0+Y(V-X-Y-D_0)].
\]
It remains to show
\[
 R:=h[m(1+qhm)-(\gamma-qX)^2]-L_0\le-\rho qY/k .             \tag{E2}
\]

Fix \(X,\gamma\), temporarily vary \(m\) and put
\[
 Y(m)=(\gamma-X)/q-(\gamma^2-1-qhm)/(2q^2X).
\]
Over \(0\le m\le1, Y(m)\ge0\), the function \(R+\rho qY/k\) is convex, with quadratic coefficient \(h^2(2qX-1)^2/(4qX^2)\). Substitution gives
\[
 R=h(m-1)(1+qhm)-2\gamma X-hk^2X^2+
    2[(qk^2+1)X-1-qhm]Y+qY^2 .
\]
The lower endpoint with \(Y=0\) is immediate. If it has \(m=0\), use \(Y(0)\le k/q-h/2\), by \(\gamma\ge k\) and \(qX\le1\). This requires \(q=3\) and \(Y\le1/6\). The original formula for \(R\) at zero gives \(R\le-h(\gamma-qX)^2+qY^2\), since \(V-X-Y-D_0=1/q-X-kY/q\) and \(D_0\ge0\). This suffices.

At \(m=1\), \(0\le Y\le(k-X)/q\) since \((\gamma-k)(\gamma+k-2qX)\ge0\). In the substituted formula increase \(R\) by replacing \(\gamma\) in \(-2\gamma X\) by \(k\) and treat \(Y\) as free in this interval. Convexity again reduces to the endpoints. Zero is immediate. At the other end the resulting quadratic \(E(X)\) for \(R\) satisfies
\[
 E''=-2(q^2 k^2+1)/q,\quad q^2 E'(1/q)/2=q^5-4q^4+5q^3-3q^2+q-1>0,
 \qquad E(1/q)=-\rho .
\]
The polynomial has positive coefficients in \(q-3\). Hence \(E(X)\le-\rho\) and \(qY/k\le1\). This proves (E2) and (E1).

### 4.2 BARRIER / PROVED · What orientation changes in the fractional search

**PROVED.** For fractional oriented triangle-free rates, any deficient nonnegative forward cover already yields a deficient cover on the legal binary support. Rounding every positive rate up to one increases cover scores and decreases the quadratic cost entrywise. Furthermore the positive-definite argument from Turn 45 §5.1 is impossible here. A missing pair gives the principal block with diagonal one and off-diagonal three. If there is no missing pair, the supporting tournament is transitive by exclusion of directed triangles. Its sink requires mass at least one, precluding deficiency. Indefiniteness alone does not disprove global minimality on either feasible region.

**PROVED · Sample only.** The lab searches oriented rates on cyclic intervals and on the Turn 45 coupled seed, Relax14 and Mirror14, in both orientations. It reduces random positive arc rates by multiples of \(1/100\), retaining the support, and tries every singleton slack. The initial filter is necessary for a local minimum with positive input and a single slack on these data. For \(U=B^{-1}, T=U^TLU, a=T\mathbf1\), one needs \(T_{ii}>0, t=-a_i/T_{ii}>0\). Invertibility of \(B\) and nonvanishing of each \(T_{ii}\) follow by reduction modulo three, since 100 is a unit. The vectors \(z=U(\mathbf1+te_i)\) and \(\mu=a+tTe_i\) are then forced. Among 289 nonintegral trials and 3370 labels, 443 passed the curvature and slack signs, 51 of those had positive input and eight had nonnegative multipliers as well. The least cost of those eight was
\(52220079748578365933919/50140429107865151857408>1\).
Thus none reached the reverse or game tests. **OPEN** whether an oriented fractional barrier exists. Neither this sieve nor (E1) establishes the full shift implication.

**PROVED · Excluding a continuum of oriented rates.** The following additional check allows every slack set. Let \(A_-\le A\le A_+\) entrywise and use endpoint subscripts also for \(B,L\), so \(L_+\le L\le L_-\). A positive-input deficient forward minimum must give \(0\le z\le1,\ \mu\ge0,\ \sum\mu<1\) and
\[
 B_+z\ge1,\qquad L_-z-B_-^T\mu\ge0,\quad L_+z-B_+^T\mu\le0,
 \qquad (\mu_i=0\ \text{or}\ (B_-z)_i\le1)\quad\text{for every }i.   \tag{E4}
\]
Indeed the active covering constraints have multipliers by separation of feasible first variations. Pairing stationarity with \(z\) gives the price sum. The diagonal of \(L\) gives the input cap, and positive price requires tightness. All signs follow by monotonicity, including the reversed order for the gap cost. No inverse assumption is needed in this test.

On the support of the collective 20-position seed and on Relax14, independently allow every arc rate in \([17/20,1]\). On Mirror14 allow the whole interval \([0,1]\). In **both** orientations of each support, (E4) is infeasible. The support masks are given by the read-only functions pr_seed in A45 and fixtures in A39. The lab solves the relaxation without disjunctions, then branches on any violated disjunction, certifying each terminal exclusion with integer Farkas multipliers. The six trees in the stated support order, forward then reverse, have 19, 21, 17, 33, 1 and 1 nodes. Each child rules out that same violation. In particular no such positive minimum on any of these boxes can realize the reverse-minimality barrier. For any subrates of the cyclic interval supports the whole covering inequality follows already by binary domination and A43 §3. The lab also applies (E4) at equal endpoints to all 289 individual trials. Exactly 32 require branching, and all are excluded in 623 total nodes. **BARRIER.** At a zero input coordinate the stationarity equality may require a further multiplier. The continuum test concerns positive inputs, as required in the complementary barrier.

### 4.3 PROVED · Exterior packing with all signatures in one strongly connected component

The Turn 45 (A1) target is a nonnegative pair of combined positive mass, with \(X=\sum x,\ Z=\sum z\),
\[
 x_j+x(I_j)+2z(O_j)\le X,\qquad
 z_j+2x(I_j)+z(O_j)\le Z,\qquad B[D]z_D\le z(D)\mathbf1 .
\]
The first two tests are the game dual, and the third packs the exterior. Work with \(q=3\), apex \(i\), directed cycle \(C=O_i\) of length \(n=4,5\), predecessors \(I_*\), exterior \(D=F_i\), and \(|P_f|=|C\cap I_f|\le2\). Suppose there is a probability \(\beta\) on \(D\) with
\[
 B[D]\beta\le\mathbf1,\quad \max_{j\in C}\beta(O_j)\le2/n,\quad
 a=\max_{j\in I_*}\beta(O_j),\quad u=\max_{f\in D}(\beta_f+\beta(O_f)).
\]
Extend by zero and use zero for an empty maximum. A sufficient condition for (A1) is
\[
 \boxed{\quad 3u+4a\le 4+(3n-26)/(2b),\qquad b=n(n-2)/4 .\quad}       \tag{E3}
\]
The constants are \(1/2\) on the square and \(38/15\) on the pentagon.

**Proof.** Set \(x_C=\mathbf1, x_i=d=(6-n)/4+bu/2, z_i=e=4+bu-b, z_D=b\beta\), with other entries zero. The two totals are \(X=n+d, Z=4+bu\). At the apex the inequalities are immediate. At a cycle vertex the two loads are bounded by \(2+d+4b/n=X\) and \(2+2d+2b/n=Z\). No cycle vertex can send to a predecessor. Thus at a predecessor only \(2(e+ba)\le X\) is needed, exactly (E3). At \(f\in D\) the first load is at most \(2+2b/3\le X\) by the local packing. The second is at most \(4+bu=Z\). The required packing on \(D\) holds by construction. There is no restriction on legal exits from \(D\) to \(I_*\) or \(C\), or on the pattern of cross-signature arcs.

**PROVED · Strong examples without a protected initial component.** Let \(D\) be one directed cycle listing all subsets of \(C\) of size at most two as signatures in the same order repeated \(r\ge2\) times. Use a directed square on \(I_*\) with one of its members pointing to the first exterior vertex. Every exterior vertex except the first two sends to all of \(I_*\). Include the apex and signature arcs, with no further joins. This is strong via \(I_*\to i\to C\to D\to I_*\). A triangle using the extra entrance into \(D\) is impossible because neither the entrance vertex in \(D\) nor its successor sends back into \(I_*\). Other interblock cycles require four or more steps. Every signature lies on the common exterior cycle and the unique initial component receives from \(I_*\). No nonempty subset of \(D\) is protected from incoming arcs of \(I_*\cup D\) outside the subset. The uniform law on its \(N\) vertices has \(a=1/N, u=2/N\), and each cycle vertex hits fraction \(n/(1+n+\binom n2)\le2/n\). Thus (E3) follows from \(N\ge22\), with nonzero exterior price on every vertex. The lab checks both cycle lengths and two multiplicities directly. **OPEN** for arbitrary exterior incidences beyond the sufficient tests.

## 5. PROVED / OPEN · Reproduction and limits

**PROVED · Verification scope.** From this directory run

~~~bash
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn47_trackA_lab.py
~~~

The lab has one entry point. It uses the prior A39, A41, A43 and A45 lab modules read-only. No network or generated datasets are needed. The scalar exhaustion rounds every bound outwards. Symbolic identities and rational examples check the weighted projection, block traces, moment decomposition, Hall inequalities, comparison model, selector estimates, recurrence bounds and reverse cost algebra. The integration, compactness and sampling existence proofs are mathematical arguments in §1. The finite checks do not replace them.

LP discovery uses numerical proposals in the prior helpers. Every accepted LP result is rechecked by integer primal feasibility or by integer multipliers proving the required inequality, with a homogeneous scale coordinate. Strict exclusion proves that the objective is nonpositive, while empty-face exclusion proves that the scale must be zero. In the shipment QP a feasible convex combination and an exact supporting linear functional certify the optimum. The fractional-rate computations use rational matrices. Fixed seeds reproduce the search counts. Counts refer only to the stated generators.

**OPEN · Remaining implications.** The proof of (47.1) uses binary data and uniform validity on growing smaller orders. It gives no contradiction for arbitrarily small positive \(e\). Neither a comparison exclusion for every legal inverse nor unrestricted CH follows. The direct kernel and window counterexamples kill particular sufficient tests. General adaptive shipment, unrestricted selector packing, one-round exclusion for arbitrary primes and all attachments, the graphical covering-to-game implication and general half-contact packing remain open.

