# Numerical ranges of digraphs without short returns

## Kippenhahn pencils, null compressions and the weighted Caccetta–Häggkvist inequality

**DATG 46**

### Abstract

Fix an integer \(q\ge2\). For the forward interval on \(qd+1\) vertices we determine the cyclic list of exposed vertices, all flat portions and the left abscissa of the numerical range. We give finite formulas for every higher-rank range and an ordered semicircle count for the last rank containing the score pole. Substitution acts on two scalar polynomials per fiber. For a directed cycle of identical fibers, even irregular ones, precisely the bisectors between adjacent cycle frequencies give flat portions.

A single arc prevents strict ordinary separation of the score pole. Positive diagonal changes of metric allow strict separation exactly on acyclic graphs. Applying this obstruction locally gives a weighted degree theorem. Exclusion of a specified null compression on one forward ball produces \(g\) rows with disjoint out-neighborhoods, a bound \((q+1)/g\) on the game and a rigidity statement. We give further criteria from stationary Hermitian pencils and from preconditioned inverse estimates, including a six-term certificate on strong irregular prime examples. Finally we localize an orthogonal switch to four vertices. In a specified model of marked matrix elements, three hidden vertices always permit recovery and four can change equality to strict slack.

These are sufficient conditions and exact calculations on families. They do not establish the unrestricted Caccetta–Häggkvist conjecture.

## 1. Conventions and inputs

All digraphs are finite, nonempty, simple and loopless, with tail rows. Membership in \(\mathrm{QFree}(q)\) means that every directed cycle has length greater than \(q\). Equivalently the binary adjacency \(A\) has \(\operatorname{tr} A^j=0\) for \(1\le j\le q\), since every positive closed walk contains a directed cycle. The graph is oriented. Write \(O(i)\) for the out-neighbors, \(J=\mathbf1\mathbf1^\top\) in the required dimensions and
\[
 M=I+qA,\qquad
 v_q=\max_{x\in\Delta}\min_i(Mx)_i
     =\min_{y\in\Delta}\max_j(M^\top y)_j .                         \tag{1}
\]
Here \(\Delta\) is the probability simplex and we use finite minimax. Weighted CH is \(v_q\le1\), equivalently \(\min_i(w_i+q w(O(i)))\le\sum_i w_i\) for all \(w\ge0\). Uniform \(x\) gives the literal consequence \(n\ge1+q\delta^+\). A cover \(Mx\ge\mathbf1,\ x\ge0\) and a packing \(M^\top y\le\mathbf1,\ y\ge0\) of equal mass \(s\) certify \(v_q=1/s\). Also \(\det M\equiv1\bmod q\). In particular the pole \(-1/q\) never belongs to the spectrum. Positive equality will mean a strictly positive probability with minimum score one in a graph satisfying the weighted bound.

For a complex matrix \(B\) put
\[
 H(B)=(B+B^*)/2,\quad K(B)=(B-B^*)/(2i),\qquad
 T_\theta(B)=\operatorname{Re}(e^{-i\theta}B)
             =\cos\theta H(B)+\sin\theta K(B).
\]
Real part of a matrix here means its Hermitian part. We use the real plane pairing \(a\cdot b=\operatorname{Re}(\bar a b)\) and oriented area \([a,b]=\operatorname{Im}(\bar a b)\). Reversing the angle gives the other common convention. Let
\[
 F_B(u,v,w)=\det(uI+vH(B)+wK(B)),\quad
 W(B)=\{x^*Bx:\|x\|=1\},\quad w(B)=\max_{z\in W(B)}|z|.
\]
The [Kippenhahn theorem](https://doi.org/10.1080/03081080701553768) represents \(W\) as the convex hull of the real boundary generating curve dual to the projective determinant curve, with linear components contributing points. Multiplicities matter in the polynomial. For computation, the largest eigenvalue of \(T_\theta\) is the support value. If \(E\) is its top eigenspace and \(h\) the value, the whole face is
\[
 e^{i\theta}\left(h+i[\lambda_{\min}(T'_\theta|_E),
                         \lambda_{\max}(T'_\theta|_E)]\right).       \tag{2}
\]
Restrictions in quadratic forms denote orthogonal compressions. Indeed equality in the Rayleigh bound forces the vector into \(E\), where the perpendicular coordinate is the Rayleigh quotient of \(T'_\theta\).

Order Hermitian eigenvalues decreasingly. The rank-\(k\) range consists of the scalars \(\lambda\) for which \(PBP=\lambda P\) for some rank-\(k\) orthogonal projection. We use the [Li–Sze theorem](https://arxiv.org/abs/0706.1536)
\[
 \Lambda_k(B)=\bigcap_\theta
 \{z:e^{i\theta}\cdot z\le\lambda_k(T_\theta(B))\}.                 \tag{3}
\]
In particular \(\Lambda_1=W\). For normal matrices this is the intersection of the convex hulls left after any \(k-1\) indexed eigenvalues are deleted. [Li, Poon and Sze](https://arxiv.org/abs/0706.1540) give the universal nonemptiness threshold \(n\ge3k-2\). The right side of a single inequality in (3) need not be the support value of the intersection. By [Gau and Wu](https://arxiv.org/abs/1208.1333), for fixed order even the ranges through \(\lfloor n/2\rfloor+1\) determine \(F\). The forward implication from \(F\) to all the ranges follows directly from (3).

Write \(\kappa(B)=\max(\{0\}\cup\{k:0\in\Lambda_k(B)\})\) and \(k_{\max}(D)=\kappa(M)\). If \(n_+\) denotes strictly positive inertia, (3) gives
\[
 \kappa(B)=n-\max_\theta n_+(T_\theta(B)).                          \tag{4}
\]
Opposite directions exchange strict signs. A null plane of dimension \(k\) is mapped by \(B\) into its orthogonal complement, so \(\kappa(M)\le\lfloor n/2\rfloor\). By affinity \(0\in\Lambda_k(M)\) iff \(-1/q\in\Lambda_k(A)\).

We use [Pillar 2](../astra_datg2_nonnormal_operator_resolvent_lovasz_allq/report.md) for the Fourier samples, weighted stationary identities and equalizer reduction, [Pillar 10](../astra_datg10_directed_quantum_walks_and_nonhermitian_topology_allq/report.md) for the finite walk dilation, [Pillar 11](../astra_datg11_directed_flag_algebras_limits_and_digraphons_allq/report.md) for the kernel comparison and [Pillar 33](../astra_datg33_directed_random_matrix_theory_girko_and_typical_qfree_allq/report.md) for inverse truncation and the source switch. The additional assertions below concern the geometry of the samples and pencils, the graph structure they test, and the amount of vertex information needed to recover the game.

## 2. The boundary of the tight interval

Let \(n=qd+1,\ d\ge1\), and let \(A\) be the adjacency of \(I(n,d)\) on \(\mathbb Z_n\) with forward steps \(1,\ldots,d\). A sum of at most \(q\) steps cannot wrap. Uniform strategies give equality. Use the samples of Pillar 2, Theorem 10, with \(x_k=\pi k/n\),
\[
 z_0=d,\qquad z_k=e^{i(d+1)x_k}\frac{\sin(dx_k)}{\sin x_k}
           =\sum_{l=1}^d e^{2ilx_k},\quad 1\le k<n.                 \tag{5}
\]

### Theorem 1. The exposed list and the first negative lobe

The complete factorization is
\[
 F_A=\prod_{k=0}^{n-1}(u+v\operatorname{Re}z_k+w\operatorname{Im}z_k).
\]
Let \(j\) be the **first** minimizer, over \(1\le k\le q\), of
\[
 b_k=\frac12\left(\frac{\sin((2d+1)x_k)}{\sin x_k}-1\right).
\]
Then \(\lambda_{\min}(H(A))=b_j\). The vertices in counterclockwise order are
\[
             d,\ z_1,\ldots,z_j,\ \bar z_j,\ldots,\bar z_1,           \tag{6}
\]
with a duplicate at the join removed. All maximal flat portions are exactly the consecutive segments, including the closing one. The polygon need not be inscribed in a circle.

For \(q>2\) put \(m=2d+1\). There is exactly one zero \(x_*\) in \((\pi/m,2\pi/m)\) of
\[
 m\cos(mx)\sin x-\sin(mx)\cos x=0.
\]
Only the floor and ceiling of \(nx_*/\pi\) need be compared for \(j\). At \(q=2\) the nonconstant real parts all equal \(-1/2\) and \(j=1\).

**Proof.** Simultaneous Fourier diagonalization proves the factorization and gives the hull of the samples. The Dirichlet kernel gives \(\operatorname{Re}z_k=b_k\). When \(d=1\) the hull is the regular \(n\)-gon. When \(q=2\), (5) gives imaginary parts \(\frac12\cot(x_k/2)\) for odd \(k\) and \(-\frac12\tan(x_k/2)\) for even \(k\). Their extremes give (6).

We first reduce the number of candidate samples. For \(q>2\), put \(\beta=(q-2)/q\) and \(a=2\pi r/q\) on each residue \(k=r+lq\), \(1\le r\le q\). Writing \(x=x_k\), one obtains
\[
 1+2z_k=\frac{\sin(a+\beta x)+i(\cos x-\cos(a+\beta x))}{\sin x}.
                                                                    \tag{7}
\]
In a fixed direction, twice the projection plus \(\cos\theta\) therefore interpolates as
\[
 g(x)=\frac{\sin y+\sin\theta\cos x}{\sin x},\quad
 y=a+\beta x-\theta.
\]
The numerator of \(g'\) after multiplication by \(\sin^2 x\) is
\(L=\beta\cos y\sin x-\sin y\cos x-\sin\theta\), with
\(L'=(1-\beta^2)\sin y\sin x\). At an interior local maximum \(\sin y\le0\) and
\(g=\beta\cos y\cos x+\sin y\sin x\le\beta\).
Thus the corresponding projection is at most \(1-1/q\).

There is an induced directed \((q+1)\)-cycle, by taking \(q\) steps \(d\) and then a step one. Any chord would shorten the return. Its compression contains the centered disk of radius \(\cos(\pi/(q+1))>1-1/q\), using \(\cos t\ge1-t^2/2\) and \(\pi^2q<2(q+1)^2\) for integer \(q>2\). Consequently a global supporting sample in a residue must be an endpoint. Indeed a value at an interior sample as large as both endpoints would force an interior continuous maximum at least as high. The endpoints are among \(z_1,\ldots,z_q\) and their conjugates.

On \(0<x<\pi\) the derivative numerator for \(\sin(mx)/\sin x\) has derivative \((1-m^2)\sin(mx)\sin x\). It increases strictly through zero on the first negative lobe and is negative on the preceding positive lobe. Since \(mq/n<3\), no later negative lobe occurs among the candidates. The first lobe contains a sample because \(n/m>1\), and \(2n/m<q\). This proves the two-index assertion, also for \(d=1\).

For the rest assume \(d\ge2,\ q>2\). Write \(s=\pi/n\) and \(z(x)=\sum_{l=1}^d e^{2ilx}\). We shall use
\[
                 1+z(x)=e^{idx}\frac{\sin((d+1)x)}{\sin x}.          \tag{8}
\]
The integer \(k_0=\lfloor q/2\rfloor+1\) belongs to \([n/(2d),n/(d+1)]\). For the upper inequality, writing \(h=\lfloor q/2\rfloor\) reduces it to \(h\le(q-h-1)d\), true for \(q>2,d\ge2\). Hence \(b_{k_0}\le-1\). In particular the real point \(-1\) belongs to the hull by conjugation and convexity.

Here are details excluding a second arc of candidate vertices. For \(x=ks>\pi/(d+1)\), \(k\le q\), one has \(x<\pi/2,\ 0<u=\pi-dx<x\). Then
\[
 1+\bar z_k=e^{iu}\sin(x-u)/\sin x,\qquad -1<b_k<0 .
\]
Take \(r=q-k+1,\ t=rs\). We have \(dt=u+(d-1)s>u\) and
\((d+1)r\le q+d-1\le(n+1)/2\). The first inequality uses \((d+1)k\ge n+1\), the second \((q-2)(d-2)\ge0\). If \(2(d+1)r\le n\), then \(b_r\ge0\). In the only other possibility \(2(d+1)r=n+1\), equality holds in both preceding inequalities, \(x-u=s\), and \(k,r\ge2\). Thus
\[
 1+b_k\le \frac1{2\cos s},\qquad
 -b_r\le\frac{\sin(s/2)}{\sin(2s)}
       =\frac1{4\cos(s/2)\cos s}.
\]
Their sum is less than one since \(s<\pi/6\) and \(1/\sqrt3+1/3<1\). In either case \(b_r>b_k\). By (8) the ray from \(-1\) to \(z_r\) has angle \(dt\in(u,\pi/2)\). Comparing slopes and real coordinates puts \(\bar z_k\) in the triangle with vertices \(-1,d,z_r\). This disposes of the samples beyond \(\pi/(d+1)\), and shows \(x_j\le\pi/(d+1)\).

On the remaining arc \(0\le x\le\pi/(d+1)\) the tangent turns strictly counterclockwise. Indeed \(z'=2iX B(X)\), \(X=e^{2ix}\), \(B(X)=1+2X+\cdots+dX^{d-1}\). Every root \(\rho\) of \(B\) is inside the unit circle, by
\((1-X)B=1+\cdots+X^{d-1}-dX^d\) and strictness of the triangle inequality on the circle except at one. Each factor contributes \(2\operatorname{Re}(X/(X-\rho))>0\) to the turning rate. The tangent angle starts at \(\pi/2\) and stays below \(2\pi\), since \(z=e^{i(d+1)x}R\) with \(R=\sin(dx)/\sin x>0\) decreasing, by the decrease of \(t\cot t\).

For \(0<i<j\) the tangent at \(x_i\) has angle \(\alpha_i\in(\pi/2,3\pi/2)\) by the real-part monotonicity before \(x_*\). All earlier arc points lie strictly to its left by integration of the tangent directions. For later points the signed distance first increases and can then only decrease. At the endpoint \(-1\) it is positive because \(\arg(1+z(x))=dx\) increases, so \([z',-1-z]>0\). Reflection of an upper point into the lower half-plane increases the signed distance since \(\cos\alpha_i<0\). Thus these samples are exposed. The rightmost point \(d\) is unique by (5).

Finally \(x_j>\pi/(2d)\) by (8) and \(b_j\le-1\). Subsequent samples up to \(\pi/(d+1)\) have real parts in \([b_j,-1]\) and, excluding a possible endpoint \(z_k=-1\), increasing arguments from \(-1\) by (8). They lie in the triangle \(-1,z_j,\bar z_j\) by the same slope comparison on the left. If \(b_j=-1\), then \(z_j=-1\) since \(n/(2d)\) is not integral, and there are no later samples in that arc. Otherwise \(z_j,\bar z_j\) are the ends of the left face. This proves (6). \(\square\)

**A distinction about cyclic order.** For \(d=2,\ q>2\) one has \(j\ge2\) by \(x_j>\pi/(2d)\). If these vertices lay on a common circle its center \(c\) would be real by reflection symmetry. With \(X=\cos(2x_k)\), its equation would read
\[
 2+2X-2c(2X^2+X-1)+c^2-R^2=0
\]
for the three distinct values \(k=0,1,2\). This is impossible for a nonzero polynomial of degree at most two. The word cyclic in (6) refers only to the order of traversal.


## 3. All ranks on the interval

### Theorem 2. A finite polygon formula and the score depth

For distinct sample locations in (5) form the list
\[
 \mathcal N=\{\,\pm i(z_a-z_b):z_a\ne z_b\,\}.
\]
For \(h\in\mathcal N\) let \(p_k(h)\) be the \(k\)-th largest of the \(n\) numbers \(h\cdot z_l\), counting repetitions. Then
\[
 \boxed{\ \Lambda_k(A)=\{z:h\cdot z\le p_k(h)\ \text{for every }h\in\mathcal N\}.\ } \tag{9}
\]
In particular this list of at most \(n(n-1)\) inequalities computes all ranks, including segments, points and empty sets. If desired, intersect each pair of nonparallel bounding lines and retain the intersections satisfying the list. Their convex hull gives the answer with the empty hull allowed.

Put \(\mu_l=1+qz_l\), and define
\[
 N_a=\#\{l:[\mu_a,\mu_l]>0\}
       +\#\{l:[\mu_a,\mu_l]=0,\ \mu_a\cdot\mu_l>0\}.
\]
Then the last admissible rank and the first excluded rank are
\[
                 k_{\max}=qd+1-\max_{0\le a<n}N_a,\qquad k_{\max}+1.  \tag{10}
\]
This is a finite formula in \(q,d\) alone. At \(q=2\) it gives \(d\). For \(q>2\) the \(q\) sequences
\[
        \arg\mu_{r+lq},\quad 0\le l<d,\quad 1\le r\le q,
\]
taken in \((0,2\pi)\), are strictly increasing and each spans less than \(\pi\). Thus (10) takes \(O(n\log q)\) angular comparisons by merging, adding the constant ray and sweeping a semicircle. Equality tests in (10) are essential.

**Proof.** Between successive directions in \(\mathcal N\) the ordering of all projections is fixed. The angular gaps are less than \(\pi\) because the samples span the plane and both normals are used. Each intervening normal is a nonnegative combination of the two endpoint normals with the same \(k\)-th sample valid at both ends by continuity. This proves (9) from (3). Boundedness follows from inclusion in \(W\), which justifies the vertex prescription even in lower dimension.

No \(\mu_l\) vanishes. The maximum in (4) for a normal matrix counts the most rays in an open semicircle. Starting at its first occupied ray and counting up to but excluding its antipode gives (10). Conversely such a finite half-open count fits in an open semicircle by a sufficiently small backward rotation. At \(q=2\) the nonconstant scores lie equally on the two imaginary rays, with a single positive real constant score.

For the ordering use (7), with \(y=a+\beta x\) now unrotated. Up to a fixed rotation and positive scale the score is
\[
             2i\sin x\,(z+1/q)=e^{iy}-\cos x-i\beta\sin x .
\]
The right side never vanishes for \(0<x<\pi\) since \(\beta<1\). The numerator of its argument derivative is
\[
  2\beta(1-\cos x\cos y)-(1+\beta^2)\sin x\sin y.
\]
It is positive when \(\sin y\le0\). Otherwise, with \(t=\tan(x/2),\ u=\tan(y/2)\), it equals
\[
 \frac{4(t-\beta u)(\beta t-u)}{(1+t^2)(1+u^2)}.
\]
If \(y<\pi\), then \(y\ge\pi-\beta(\pi-x)\), whence \(u\ge\cot(\beta(\pi-x)/2)>t/\beta\) by strict convexity of the tangent on the positive quadrant. If \(y>2\pi\), then \(y-2\pi\le\beta x\), so \(u<\beta t\). These exhaust the positive sine intervals. The imaginary part of \(z\) vanishes inside the interval only at \(y=2\pi-x\), where \(z=-1\). Hence no jump across the positive ray occurs. At the two limits the angles are
\[
 \begin{array}{c|cc}
 r&0+&\pi-\\ \hline
 1&\pi/q&\pi/2\\
 1<r<q&\pi r/q&\pi+\pi(r-1)/q\\
 q&3\pi/2&2\pi-\pi/q .
 \end{array}                                                       \tag{11}
\]
These follow by substitution, using the first nonzero Taylor terms at the two vanishing endpoints. This proves the span bound. A pointer to the first excluded ray never moves backward in the doubled ordered list. It suffices to start at the first copy of each coincident ray. \(\square\)

**A density consequence.** For \(q>2\) let \(\ell_r(\phi)\) be the length in \(0<x<\pi\) on which the preceding continuous score angle lies in \([\phi,\phi+\pi)\) modulo \(2\pi\). Each preimage is an interval or empty by (11). The mesh in a residue is \(q\pi/n\). Counting mesh points in each interval, and allowing one extra point for the constant mode, gives
\[
 \left|\frac{k_{\max}}n-
 \left(1-\frac1{q\pi}\sup_\phi\sum_{r=1}^q\ell_r(\phi)\right)\right|
 \le\frac{q+1}{n}.                                                  \tag{12}
\]
No simplicity of the spectrum or generic position assumption is needed. This is a depth of the sampled score rays. The point-gap winding in Pillar 10, §3 counts a different object.

## 4. Substitution and support lines

For \(G[H_1,\ldots,H_m]\) replace vertex \(i\) by the nonempty graph \(H_i\) and each base arc by a complete join. This preserves \(\mathrm{QFree}(q)\) exactly when the base and fibers belong to the class. A closed walk using joins projects, after deleting stationary steps, to a positive closed walk of no greater length. The converse follows by choosing representatives.

### Theorem 3. Two fiber polynomials and the cyclic faces

For the base adjacency \(G\) and fiber adjacencies \(B_i\) use the following notation, with \(e_i\) the ones column **inside** fiber \(i\):
\[
 C=vH(G)+wK(G),\qquad D_i=uI+vH(B_i)+wK(B_i),\qquad
 f_i=\det D_i,\quad a_i=e_i^*\operatorname{adj}(D_i)e_i.
\]
For the substituted adjacency \(A\),
\[
 \boxed{\quad F_A=\det\big(\operatorname{diag}(f_i)+
                            \operatorname{diag}(a_i)C\big)
       =\sum_{S\subseteq[m]}\det C[S]\prod_{i\in S}a_i\prod_{i\notin S}f_i .\quad} \tag{13}
\]
Thus two polynomials per fiber suffice for all ranks. In (3) use the \(k\)-th largest real root in \(t\) of \(F_A(-t,\cos\theta,\sin\theta)\). For the left abscissa take the smallest root at \(\theta=0\). At a repeated support root use (2) on the block pencil below for the endpoints.

If each fiber has common in- and outdegree \(b_i\) and order \(h_i\), put
\[
 B_0=\operatorname{diag}(b_i)+\operatorname{diag}(\sqrt{h_i})G
                                 \operatorname{diag}(\sqrt{h_i}).
\]
Then \(A\) is unitarily equivalent to \(B_0\oplus\bigoplus_i B_i|_{e_i^\perp}\). The determinants multiply, \(W\) is the convex hull of the union and the directional lists for all ranks are merged with multiplicity. Zero-dimensional summands are omitted.

For \(A=C_L[H]\), \(L=q+1\), denote the fiber adjacency by \(B\), its order by \(h\), its two polynomials by \(f,a\), and \(\omega=e^{2\pi i/L}\). Then
\[
 \begin{split}
 A&\simeq\bigoplus_{j=0}^{L-1}(B+\omega^j J_h),\\
 F_A&=\prod_{j=0}^{L-1}\{f+a(v\cos(2\pi j/L)+w\sin(2\pi j/L))\},\\
 W(A)&=\operatorname{conv}\bigcup_j W(B+\omega^j J_h),\\
 \min\operatorname{Re}W(A)&=\lambda_{\min}\left(H(B)+
                                   \min_j\cos(2\pi j/L)\,J_h\right).
 \end{split}                                                        \tag{14}
\]
For every rank, sort the combined spectra of \(T_\theta(B)+c_jJ_h\), \(c_j=\cos(2\pi j/L-\theta)\), before applying (3). The maximal flat portions of \(W(A)\) have **exactly** the normals \(\theta=(2j+1)\pi/L\).

More explicitly put \(c=\max_j c_j,\ R=T_\theta(B)+cJ_h,\ \lambda=\lambda_{\max}R\), and \(E=\ker(R-\lambda I)\). The supporting line has coordinate \(\lambda\). At a bisector put \(s=\sin(\pi/L)\). Its perpendicular coordinates fill the interval
\[
 \left[
   \lambda_{\min}((T'_\theta(B)-sJ_h)|_E),\
   \lambda_{\max}((T'_\theta(B)+sJ_h)|_E)
 \right].                                                         \tag{15}
\]
Except possibly at \(L=3,\theta=\pi\bmod 2\pi\), \(E\) is a line. With unit generator \(x\) the flat length is then \(2s|\mathbf1^*x|^2\). This includes nonsymmetric and nonregular fibers.

**Proof.** Let \(U\) have columns the \(e_i\) extended by zero outside their own fibers. The full Hermitian pencil is
\[
                        D+UCU^*,\qquad D=\bigoplus_i D_i .
\]
For generic \(u\), \(U^*D^{-1}U=\operatorname{diag}(a_i/f_i)\). The matrix determinant lemma and expansion by principal minors give (13), which extends by polynomial identity through every singular fiber. Also \(a_i=\det(D_i+e_i e_i^*)-f_i\). For a direct inertia implementation when \(D\) and \(C\) are invertible, take the two Schur complements of
\(\left(\begin{smallmatrix}D&U\\U^*&-C^{-1}\end{smallmatrix}\right)\). This gives componentwise
\[
 \operatorname{In}(D+UCU^*)=\operatorname{In}D+
 \operatorname{In}(-C^{-1}-\operatorname{diag}(a_i/f_i))-
 \operatorname{In}(-C^{-1}).
\]
At singular values (13) or direct Hermitian elimination avoids any inversion. The regular assertion follows by splitting off normalized constants, as in the tight setting of Pillar 2, Theorem 12. Fourier transformation of the cycle gives (14) by the rank-one determinant formula and monotonicity in the coefficient of \(J_h\).

For the face assertion, the largest sector support is \(\lambda\) by monotonicity. We prove that no top eigenvector of \(R\) is orthogonal to \(\mathbf1\), apart from the stated exception. For a unit vector \(x\) of zero sum compare its Rayleigh quotient with that of \(|x|\). Off the diagonal every real entry of \(R\) is at least \(b=c+\min(0,\cos\theta/2)\), and the absolute imaginary entries are at most \(a_0=|\sin\theta|/2\), since the fiber is oriented. The gain from the real part is at least \(b\|x\|_1^2\) by the zero sum. The possible loss from the imaginary part is at most \(a_0(\|x\|_1^2-1)\).

For \(L\ge4\), \(c\ge1/\sqrt2\) gives \(b\ge a_0\), with \(b>0\). For \(L=3\) and \(\cos\theta\ge0\) use \(c\ge1/2\). Otherwise write \(\delta=|\theta-\pi|\le\pi/2\) modulo a period. Then \(c\ge\cos(\pi/3-\delta)\), so \(b\ge(\sqrt3/2)\sin\delta\). Except at \(\delta=0\) the gain is again strictly positive after losses. This proves the assertion and simplicity by dimension. At the exceptional angle \(R=(J_h-B-B^\top)/2\) is nonnegative and has a nonnegative unit top vector, hence at least one vector with nonzero sum.

Any tied block with \(c_j<c\) can contribute only a vector in \(E\cap\mathbf1^\perp\), by equality in the rank-one comparison. It contributes a perpendicular coordinate already available from the maximizing blocks. Away from a bisector the maximizing block is unique and simple. At a bisector the two maximizing blocks have perpendicular coefficients \(\pm s\), yielding (15) by (2) and the direct sum. The interval has positive length by testing a vector in \(E\) with nonzero sum. \(\square\)

**Why the second polynomial matters.** An out-star and an in-star with \(r\ge2\) leaves have the same two polynomials by transposition. Their values are \(1/r\) and \(1\), respectively, by playing uniformly on the sink leaves in the first graph and at the sink center in the second. Even \(F\) alone need not determine \(a\). For example take a complete join from an independent set of size \(b\) to one of size \(c\), padding with isolated vertices to order \(N\). In the two normalized constant directions its matrix is \(\left(\begin{smallmatrix}0&\sqrt{bc}\\0&0\end{smallmatrix}\right)\) and the rest vanishes. Thus \(F\) depends only on \(N,bc\). The coefficient of \(v^2/u^3\) in \(\mathbf1^\top(uI+vH)^{-1}\mathbf1\) is \(bc(b+c)/4\), which distinguishes \((1,6)\) from \((2,3)\) at \(N=7\). An edge as base with a singleton as the other fiber detects the difference in (13). All these acyclic examples work at every cutoff.


## 5. The score pole and diagonal changes of metric

For \(D=\operatorname{diag}(d_i)>0\) write \(B_D=D^{1/2}BD^{-1/2}\), so \(W_D(B)=W(B_D)\) is the range for the inner product \(x^*Dy\). The metric is independent of the strategy in (1).

### Theorem 4. Strict separation, its closure and positive equality

For fixed \(D\) one has
\[
 \begin{split}
 -1/q\notin W_D(A)
 &\iff \exists\theta\in(-\pi/2,\pi/2): T_\theta(M_D)\succ0\\
 &\iff H(M_D)\succ0
 \iff DM+M^\top D\succ0 .                                          \tag{16}
 \end{split}
\]
The pole is on the boundary iff \(H(M_D)\succeq0\) is singular. In particular
\[
 \operatorname{dist}(-1/q,W_D(A))
      =\max(0,1/q+\lambda_{\min}H(A_D)).
\]
The following are exact graph classifications.

* In the ordinary metric strict separation holds exactly on edgeless graphs. With at least one arc, boundary contact is equivalent to \(q=2\) and the underlying graph being a disjoint union of cliques.
* Some positive diagonal metric gives strict separation iff the graph is acyclic. For \(q>2\) even the existence of a weakly accretive metric is equivalent to acyclicity.
* At \(q=2\) some metric gives \(H(M_D)\succeq0\) iff each strong component is a tournament and every join between two components is empty or complete in one direction. Singletons are allowed.

Every graph admitting such a weak metric satisfies weighted CH. Acyclic graphs have \(v_q=1\) iff some vertex receives an arc from every other vertex and is a sink. Positive equality there forces a singleton. On a nonsingleton with weak accretivity, positive equality occurs exactly at \(q=2\) on a tournament admitting a probability \(x>0\) with \((A-A^\top)x=0\), and these are exactly its positive optimizers. In that case \(D\) is scalar and the pole lies on the boundary.

**Proof.** The numerical range of a real matrix is conjugation invariant, convex and contains the real values of both extreme real-part quotients, attained on real vectors. Here \(1\in W(M_D)\). Strict separation of zero is therefore equivalent to positive minimum real part, which also proves the distance formula after scaling. Any separating normal has positive cosine by testing a coordinate vector. Averaging with the conjugate normal gives the unrotated inequality. Congruence gives the last equivalence of (16).

For an arc \(i\to j\), the two-coordinate range of \(A_D\) is a disk of radius \(\sqrt{d_i/d_j}/2\) centered at zero, by varying the moduli and relative phase of two coordinates. Thus if there is an arc, a real point strictly between the two real extrema is interior, by convexity and the presence of a disk. This also proves the boundary assertion, the edgeless case being immediate. Every weak metric must satisfy
\[
                       d_j\ge (q/2)^2d_i\qquad(i\to j),              \tag{17}
\]
strictly for a strict metric. Multiplication along cycles gives the necessity statements. On a DAG number the vertices in topological order and set \(d_i=R^{2i}\). Every entry of \(A_D\) is at most \(1/R\), so \(R>qn\) suffices even by the Frobenius norm.

At \(q=2\) every arc within a strong component has equal endpoint weights by (17). The unit diagonal PSD matrix \(H(M_D)\) is a Gram matrix. Its entry on each such edge is one, so the corresponding Gram vectors coincide, hence coincide throughout the component. This forces a tournament inside and identical rows across it. The condensation is acyclic, so between components only one direction is possible, and the identical rows force complete joins whenever nonempty. Conversely take the preceding topological scaling on components, constant within each. The Gram matrix on one representative per component tends to the identity as \(R\to\infty\). Repeating each representative gives exactly \(H(M_D)\), proving sufficiency. With \(D=I\) every edge forces identical Gram vectors even across strong components, yielding the disjoint-clique classification and its converse.

On a DAG a sink row scores at most one. Equality forces the entire mass at that sink, giving the criterion and the positive case. At \(q=2\), for any oriented graph,
\[
 x^\top Mx=1-2\sum_{\{i,j\}\text{ nonadjacent},\,i\ne j}x_i x_j
 \quad(x\in\Delta),
\]
where the sum is over unordered pairs. This bounds the minimum score by one. With \(x>0\) equality forces a tournament and every row tight. There \(M=J+A-A^\top\), giving the stated equation and its converse. Such a tournament is strong, since summing the balance equation against \(x_i\) over a proper source component would give a strictly positive cross term. Now (17) forces the metric to be scalar. \(\square\)

**Equality allowing zeros.** Under the weak metric hypothesis there is also a component description. Equality holds iff some sink component receives a complete join from every other component. For a DAG this was proved above. In the remaining case \(q=2\) each component is a tournament, whose game has value one since subtracting \(J\) leaves a skew-symmetric game of value zero by minimax. In a sink component the minimum score cannot exceed its total mass, by rescaling its internal law. Thus equality forces all mass in that component, which must then receive every other join. Conversely an optimal internal law extended by zero gives score two on all outside rows under that condition. Finally every DAG with at least one arc admits a metric with boundary contact. Interpolate its diagonal weights continuously from a strict metric to the identity and use the first zero of the minimum Hermitian eigenvalue, which exists by the arc disk. This distinguishes boundary contact for a chosen metric from positive equality of the game.

**Comparison of hypotheses.** On the step kernel of a finite oriented graph with any positive cell masses, Pillar 11, Theorem 10 asks for nonpositivity of \(A+A^\top\) on ordinary zero-sum vectors of cell integrals. This is equivalent to a complete multipartite underlying graph. Indeed a nonadjacent pair gives a zero quadratic form on its coordinate difference. Polarization on the contrast space forces the two rows to differ by a constant, zero by inspection of those coordinates. Thus nonadjacency including equality is an equivalence relation. Conversely the contrast form is minus the sum of squared part totals. This tests a different sign and subspace from (16). A disjoint union of two arcs admits a strict diagonal metric and fails the contrast condition. A transitive tournament of order at least two passes the contrast test and fails ordinary strict separation. In the reverse direction ordinary strict separation trivially implies the contrast condition. At the level of step kernels Pillar 11 bounds a degree floor. Applying it to an unmodified adjacency does not by itself account for the diagonal score term.

Pillar 2, Theorem 5 is a localization test on a **normalized, centered** walk. For instance on \(C_{q+1}\) at the uniform equalizer, the centered operator is normal with spectrum \((1+q\omega^j)/(q+1)\), \(1\le j\le q\). Its Schur defect vanishes. For \(f(z)=z^q,\ q>2\), the positive diagonal remainder \( (q-1)\sum_i(x_i^2-x_i^q)\) at equality forces a negative localization summand there. Conversely the spectral localization can succeed where (16) fails for every metric. Take the shift on injective \(q\)-tuples over \(q+d\) letters with all \(d\) absent letters allowed as new last entries. It is regular in both directions, with no return through time \(q\) since the same letter cannot recur that soon. For \(d\ge2q\) a buffer tuple disjoint from a prescribed pair of tuples connects them. Pillar 2, §3.4, with no omissions bounds the nonconstant spectral radius of \((I+qA)/(1+qd)\) by \(((1+q^2)/d)^{1/q}\). Taking \(d\ge(1+q^2)(q-1)^q\) puts it within the sufficient \(z^q\) disk for \(q>2\), while for \(q=2\) that localization is automatic. The graph is cyclic. Section 7 gives the price of replacing a spectral domain by a field of values. Neither the root transport theorem nor a stationary gap supplies a diagonal separation of the raw score on a cycle.

## 6. Higher rank as a local graph test

For any graph let \(\tau\) be the least number of vertices whose deletion leaves a DAG, and \(\nu\) the largest number of vertex-disjoint directed cycles with no arcs between different cycles. Then
\[
             \nu\ \le\ \min_{D>0\ {\rm diagonal}}\kappa(M_D)
                         \ \le\ \tau .                              \tag{18}
\]
Each cycle has an edge with \(d_i\ge d_j\), hence a unit null vector supported on the two endpoints by the disk calculation. Distinct selected cycles have zero cross entries. Conversely scale the surviving DAG strictly by (16). A null plane meets that coordinate space only in zero. Both bounds are equalities for disjoint unions of directed cycles. In the ordinary metric, \(s\) disjoint isolated arcs have depth \(s\) by the same argument and invertibility. Thus a large score depth alone need not imply any directed cycle.

### Theorem 5. A sharp cycle threshold and a forward-ball certificate

A graph in \(\mathrm{QFree}(q)\) containing a directed cycle satisfies
\[
             \kappa(I+qA)\ge
             \left\lfloor\frac{m}{\pi}\arccos(1/q)\right\rfloor
             \ge \lfloor q/2\rfloor ,                              \tag{19}
\]
where \(m\) is its directed girth. The last constant is best possible, attained by \(C_{q+1}\).

Suppose a root \(t\) has no sink reachable from it, including itself. Put
\[
 B=\{v:\text{some walk from }t\text{ to }v\text{ has length }1,\ldots,q\},
 \qquad F=V\setminus B .
\]
Either of the following tests suffices.
\[
 \begin{array}{ll}
 {\rm (i)}&0\notin\Lambda_{\lfloor q/2\rfloor}(I+qA[B]),\\
 {\rm (ii)}&-1/q\notin W_D(A[B])\quad\text{for some positive diagonal metric}.
 \end{array}                                                       \tag{20}
\]
In fact the conclusion holds for **any** \(B\) containing the displayed ball, excluding \(t\), and passing either test. Let \(g\) be the least positive length of a walk from \(t\) into \(F\). Then \(q+1\le g<\infty\) and there is a set \(R\) of \(g\) rows, including \(t\), with pairwise disjoint out-neighborhoods. In particular
\[
              v_q\le(q+1)/g,\qquad n\ge g\delta^+ .                  \tag{21}
\]
Equality in the game bound holds iff \(R\) induces a directed \(g\)-cycle and every vertex outside \(R\) sends to at least two members of \(R\). Its unique optimal column law in that case is uniform on \(R\). In particular positive equality at one forces the entire graph to be \(C_{q+1}\).

**Proof.** A shortest directed cycle is induced, since a chord together with the complementary path yields a shorter cycle. In a direction \(\theta\), the nonnegative projections of its score eigenvalues \(1+q e^{2\pi i j/m}\) are counted by a closed arc of length \(2\arccos(-\cos\theta/q)\ge2\arccos(1/q)\) on the frequency circle. The uniform grid puts at least the floor in (19) in any such arc. Apply (3) and extend the compression by zero outside the cycle. For the second inequality use
\((q+1)\arcsin(1/q)\le(q+1)\pi/(3q)\le\pi/2\), by the chord bound for the convex arcsine on \([0,1/2]\). At \(m=q+1\) the upper bound for odd \(m\) follows from invertibility. For even \(m\), a rank \(m/2\) range of the cycle adjacency is contained in \(\{0\}\), by using two independent diameters with their two opposite half-planes in (3). Thus it cannot contain \(-1/q\).

Both tests force \(B\) acyclic by (19) and Theorem 4. Restrict the construction to the vertices reachable from \(t\), a set closed under outgoing arcs. Every reachable point of \(B\) reaches \(F\), since otherwise one could continue indefinitely in a finite DAG. Give each reachable vertex its distance to \(F\), with \(F\) at level zero. The shortest positive exit from \(t\) has \(g\ge q+1\), all its out-neighbors have level at least \(g-1\), and levels \(1,\ldots,g-1\) all occur. In each of these levels choose the topologically last vertex \(u_i\) of the reachable part of \(B\). All its outputs have level at least \(i-1\). If an output had level at least \(i\), following a shortest continuation to \(F\) would visit level \(i\) strictly later in the topological order. Thus all its outputs have level exactly \(i-1\).

Take \(R=\{t,u_1,\ldots,u_{g-1}\}\). The disjoint rows yield (21) by counting and by using their uniform dual law, the packing principle of [Pillar 5, §3.1](../astra_datg5_dowker_nerve_equivariant_topology_allq/report.md). For detail, every column receives at most one outgoing incidence from \(R\) and only columns in \(R\) receive the diagonal contribution. Equality therefore forces the maximizing law to be supported on \(R\), every selected row to bind and every column in \(R\) missing an \(R\)-predecessor to have zero mass. The only possible internal edges are \(u_i\to u_{i-1}\) with \(u_0=t\), and \(t\to u_{g-1}\). Even for a missing edge its target has mass zero. Hence the full cyclic equations \(x_i+q x_{i-1}=(q+1)/g\) hold modulo \(g\). Their unique solution is uniform, since the homogeneous multiplier \(-q\) cannot have \(g\)-th power one. This forces all those edges present. An outside row then needs at least two hits because \(q<q+1\le2q\), and the same uniform law proves sufficiency. \(\square\)

**Scope.** One may always use a nontrivial sink strong component for the test, extending its dual by zero, or use a sink row directly for weighted CH. A set \(F\) meeting all cycles with a member \(t\) having no positive walk to \(F\) through time \(q\) satisfies the second test on its complement. In particular this works when deleting a single vertex destroys all cycles. More generally, in a strong graph suppose removal of a complete rectangle \(U\times V\) of arcs leaves a DAG. Each path in that DAG from \(V\) to \(U\) has length at least \(q\) by closing with a removed arc. One may choose a topologically last \(t\in U\). It has no remaining outgoing arc, since every vertex can reach \(U\) in the DAG by following a path up to the first removed arc. Thus \(F=U\) works. Moreover scaling the DAG to strict accretivity and adding back the rank-one rectangle gives \(\kappa(M_D)\le1\) by restricting to the kernel of the added term. It is exactly one by (18). This supplies marked examples with many vertices in every cyclic class. Test (20) is local. Where a ball itself contains a cycle, (19) explains its failure.


## 7. Stationary fields of values and polynomial certificates

For an irreducible stochastic walk \(P\) using only arcs of \(A\) let \(\pi\) be its stationary probability, \(h=\sqrt\pi\) and \(L=D_{\sqrt\pi}P D_{\sqrt\pi}^{-1}=1\oplus T\) on \(\mathbb Ch\oplus h^\perp\). Jensen's inequality gives \(\|L\|\le1\). Thus
\[
 W_\pi(P)=\operatorname{conv}(\{1\}\cup W(T)),\qquad
              w_\pi(P^m)=1\quad(m\ge1).
\]
For \(P\) itself only constants attain the value one, since equality forces a fixed vector. More generally, meeting the unit circle at \(\zeta\) requires \(Pf=\zeta f\), and equality in Jensen forces \(f(j)=\zeta f(i)\) on every positive transition. Thus \(\zeta^\ell=1\) for every directed cycle length in the support. Conversely this condition defines the phases consistently by path lengths from a fixed root, by appending a common return path.

There is a finite polygonal outer bound. Decompose the flow \(\pi_iP_{ij}\) into positive multiples of simple directed cycles by successively subtracting the smallest edge flow on a cycle. The residual remains balanced and loses an edge at each step. In the stationary quadratic quotient each cycle contributes its cyclic-shift quotient, with weight proportional to its coefficient times the sum of \(|f|^2\) on the cycle. Hence \(W_\pi(P)\) lies in the convex hull of the roots of unity of those cycle lengths, all greater than \(q\). Occurrences of a vertex on different cycles must use the same function value, so equality of this outer bound is not automatic.

For the unnormalized nonnegative adjacency \(w(A)=\lambda_{\max}(H(A))\) by taking absolute values, and [Berger's power inequality, in Pearcy's proof](https://doi.org/10.1307/mmj/1031732779) gives \(w(A^m)\le w(A)^m\). The vanishing traces impose no strict factor even for \(1\le m\le q\). On every regular graph of common in- and outdegree \(d\), all these radii are \(d^m\) by the constant vector and the row and column norm bound. On a single arc \(A^2=0\), \(w(A)=1/2\). The determinant itself does see the trace constraint, since \(F_A(u,1,i)=\det(uI+A)\), and Newton identities recover all the traces.

For a polynomial \(p(z)=\sum_{j=0}^q c_jz^j\), Pillar 10, Theorem 7.1 gives a permutation unitary \(U\) and isometry \(J_0\) with \(p(L)=J_0^*p(U)J_0\). Consequently
\[
 W(p(L))\subseteq\operatorname{conv}p(\sigma U),\quad
 \|p(L)\|\le\max_{\sigma U}|p|,\quad
 \operatorname{tr}p(L)=nc_0.                                       \tag{22}
\]
In fact \(J_0e_i,\ldots,U^qJ_0e_i\) are orthonormal by absence of returns. Projecting their linear combination gives \(\|p(L)e_i\|^2\le\sum|c_j|^2\). On the centered space the vectors
\(b_i=(e_i-h_i h)/\sqrt{1-\pi_i}\) satisfy the simultaneous constraints
\[
 b_i^*p(T)b_i=\frac{p(0)-\pi_i p(1)}{1-\pi_i},                      \tag{23}
\]
by the diagonal of (22). These are stronger than separate trace conditions on the powers.

**An equality consequence for a walk with full arc support.** Pillar 10, (16) gives \(\pi_i\le1/(q+1)\). If equality holds at one vertex, a stationary path window of \(q+1\) vertices visits it at most once and has expected number of visits one. Every allowed window therefore visits it once. There can be no cycle avoiding that vertex. Theorem 5 with its complement as \(B\) proves weighted CH, with positive equality only on the directed \((q+1)\)-cycle. Full support matters in transferring a statement about allowed windows to the original graph.

### Theorem 6. Directional bounds for the weighted stationary test

Use now the **holding walk** for a positive weight \(x\) on a strong graph, scaled so \(s=Mx\ge\mathbf1\). Write \(X=\sum x_i,\ u_i=x_i/s_i,\ S_j=\sum u_i^j\). Use \(K_0=D_s^{-1}MD_x\) in place of \(P\) and \(T\) for its centered stationary block. Let
\[
 f(z)=z^2g(z)=\sum_{j=2}^q a_jz^j,\qquad
 \sum a_j=1,\quad a_j\ge0,\qquad
 B_f=S_2-\sum a_j S_j .
\]
Put \(G(z)=|z|^2+(q-1)\operatorname{Re}f(z)\). The following tests each imply \(X\ge1\).

1. Suppose on \(W(T)\) one has the scalar inequality
\[
 -G(z)\le b+\ell\cdot z+
            \sum_{\alpha} c_\alpha(h_\alpha\cdot z-t_\alpha)_+,
 \qquad c_\alpha\ge0,\quad |h_\alpha|=1.                           \tag{24}
\]
Here \(\ell\) is any complex number and the list is finite. With \(H_\alpha=\operatorname{Re}(\bar h_\alpha T)\), it suffices that
\[
 (n-1)b+\ell\cdot\operatorname{tr}T+
     \sum_{\alpha}c_\alpha\sum_j(\lambda_j(H_\alpha)-t_\alpha)_+
                  \le (q-1)B_f .                                  \tag{25}
\]
The right side may be increased by any certified lower bound on the sum of the row slack \(E\) and Schur defect \(\eta\) of Pillar 2. For a single threshold only the eigenvalues above it are charged. In particular a rank bound \(\lambda_{r+1}(H_\alpha)\le t_\alpha\) permits replacing its inner sum by \(r(\lambda_1(H_\alpha)-t_\alpha)_+\).

2. Suppose \(\Omega\) is a \(K_*\)-spectral set for \(T\), meaning \(\|p(T)\|\le K_*\sup_\Omega |p|\) for rational functions with poles off the set. It suffices that
\[
 \left((q-1)K_*\sup_\Omega|g|-1\right)\|T\|_F^2\le(q-1)B_f.         \tag{26}
\]
One can take \(\Omega=W(T)\), \(K_*=1+\sqrt2\), by [Crouzeix–Palencia](https://arxiv.org/abs/1702.00668). One may replace \(K_*\sup |g|\) by any smaller valid upper bound on \(\|g(T)\|\), including the norm inequality in (22) applied to the holding walk. Its trace and orthogonality assertions would require absence of holds. For \(f=z^q\) this gives the numerical-radius bound \((1+\sqrt2)w(T)^{q-2}\), with the bound one available for the constant polynomial.

**Proof.** Use Pillar 2, Lemma 4 and Theorem 5, in the finite polynomial case. In the notation here they give
\[
 \begin{split}
 q(X-1)&=E+\eta+(q-1)B_f+\sum_{\lambda\in\sigma(T)}G(\lambda)\\
       &=E+(q-1)B_f+\|T\|_F^2+(q-1)\operatorname{Re}\operatorname{tr}(T^2g(T)),
 \end{split}                                                       \tag{27}
\]
where \(\eta=\|T\|_F^2-\sum|\lambda|^2\ge0\) and
\(E=q\sum_{ij}(\pi_i/\pi_j)x_j(K_0)_{ij}(1-1/s_i)\ge0\).
Here \(\pi\) belongs to the holding walk. In a unitary Schur basis of \(T\) the diagonal of \(H_\alpha\) consists of the projections of the eigenvalues of \(T\). Each such diagonal entry is a convex combination of eigenvalues of \(H_\alpha\) with doubly stochastic coefficients given by squared basis overlaps. Jensen for the positive part and summation therefore give (25) as an upper estimate for \(-\sum G(\lambda)\). For (26) use
\(\left|\operatorname{tr}(T^2g(T))\right|\le\|T\|_F\|Tg(T)\|_F\le\|T\|_F^2\|g(T)\|\) in the second line of (27). \(\square\)

**How to turn the tests into graph assertions.** For a prescribed law, a zero minimum settles the question. Otherwise normalize by the minimum, delete zero coordinates and restrict to a sink strong component. Its scores are unchanged. For every law on a graph, it suffices by Pillar 2, §3.3 to test on every induced strong subgraph at its positive equalizer \(M_S^{-1}\mathbf1\) when positive. A singleton is immediate. A single successful test on the reverse graph at \(M^{-\top}\mathbf1>0\) also supplies a packing of mass at least one on the original. At an equalizer \(s=\mathbf1\), and the affine term in (24) can be set to zero to avoid using the unknown total in (25).

For a concrete choice of the majorant, \(G\) is Lipschitz on the unit disk with constant \(L_f=2+(q-1)\sum j a_j\). If \(G\ge0\) on a convex polygon \(Q_0\) in that disk, then \(-G(z)\le L_f\operatorname{dist}(z,Q_0)\) there and elsewhere in the disk. For a rectangle aligned with two orthogonal axes the sum of the four outward violations bounds this distance, giving (24) directly. For \(f=z^q,\ q>2\), a square inscribed in the radius \((q-1)^{-1/(q-2)}\) disk always works. Conditions (24)–(25) allow offending projections with a quantified budget. They can lose information by convex majorization. Setting the majorant to zero just requires pointwise Pillar 2 localization throughout \(W(T)\), stronger than testing the spectrum. Similarly the factor in (26) can be costly. We make no uniform improvement claim over the eigenvalue or Schur tests.

## 8. Resolvents, deflation and a prime family

Let \(d_0=\operatorname{dist}(-1/q,W(A))\). For \(d_0>0\), Crouzeix–Palencia gives \(\|M^{-1}\|\le(1+\sqrt2)/(q d_0)\). In fact for every matrix \(B\) and \(\zeta\notin W(B)\),
\[
 \|(\zeta I-B)^{-1}\|\le1/\operatorname{dist}(\zeta,W(B)),           \tag{28}
\]
by testing \((\zeta I-B)x\) against the unit vector \(x\). The same estimates hold in any specified Hilbert metric. For a single pole the factor one wins. Theorem 4 shows exactly why neither bound with the **raw** \(d_0\) gives a positive floor on a graph with an edge. Invertibility alone does not license the functional calculus with a pole on the spectral set.

For a shift polynomial \(p_q(z)=\sum_{j=0}^q(-qz)^j\),
\[
 \|p_q(A)\|\le(1+\sqrt2)\max_{W(A)}|p_q|,\quad
 \operatorname{tr}p_q(A)=n,\quad Mp_q(A)=I-(-qA)^{q+1}.
\]
When the pole is excluded, applying the same calculus to the remainder gives
\[
 \|M^{-1}-p_q(A)\|
 \le (1+\sqrt2)\max_{W(A)}\frac{|qz|^{q+1}}{|1+qz|}.
\]
The estimates are useful only with appropriate geometry. There is no convergence inference from short traces. The optimal numerical-range constant of a normal matrix is one. A nonzero square-zero matrix has a disk of radius \(\|B\|/2\) by the orthogonal splitting at its kernel, and \(p(z)=z\) already requires two. For the matching scalar upper bound normalize \(\|B\|=2\). For \(|p|\le1\) on the unit disk, Schwarz–Pick gives \(p(B)=aI+bB\) with \(|b|\le1-|a|^2\). The two orthogonal kernel blocks bound its norm by the norm of \(\left(\begin{smallmatrix}|a|&2|b|\\0&|a|\end{smallmatrix}\right)\), namely \(|b|+\sqrt{|b|^2+|a|^2}\le2\). We use no general constant-two assertion for elliptical ranges.

For clarity, the discrete Kreiss constant here is
\(\mathcal K(B)=\sup_{|z|>1}(|z|-1)\|(zI-B)^{-1}\|\), infinite if the spectrum meets the open exterior. If \(w(B)\le1\), (28) and the limit at infinity give exactly one. Thus \(\mathcal K(L)=1\) in stationary coordinates and \(\mathcal K(A/w(A))=1\) when \(A\ne0\). For nonnegative matrices of spectral radius at most one, Pillar 33, §7 reduces the supremum to positive reals. A bound \(\mathcal K(B)\le K_0\) permits the floor \((|z|-1)/K_0\) at exterior shifts only. For example \(A=R B,\ qR<1\) gives \(s_{\min}(M)\ge(1-qR)/K_0\). No such exterior normalization with finite constant is possible on a directed cycle, since a cyclic binary graph has spectral radius at least one.

**A sector estimate.** For a proper open convex domain containing \(W(B)\) and containing a sector of opening \(2\alpha\), \(0<\alpha\le\pi/2\), [Badea, Crouzeix and Delyon, Theorem 3.2](https://arxiv.org/abs/math/0501184) give the complete spectral constant bound
\[
 K_\alpha=1+\frac2\pi\int_\alpha^{\pi/2}
                      \frac{\pi-x+\sin x}{\sin x}\,dx .
\]
In particular the open right half-plane has constant one. If \(H(B)\succeq aI\), \(a>0\), apply the translated half-plane result with boundary just below \(a\) and pass to the limit. For \(t>0\) this bounds the \(q\)-step rational shift
\[
 \|(I-tB)^q(I+tB)^{-q-1}\|\le (1+ta)^{-1}.                          \tag{29}
\]
Indeed \(|1-tz|\le |1+tz|\) on that half-plane. On the bounded field itself the Crouzeix–Palencia bound is
\((1+\sqrt2)(1+ta)^{-1}\rho_t^q\) with
\(\rho_t=\max_{W(B)}|(1-tz)/(1+tz)|<1\). For the Cayley transform \(C_t=(I-tB)(I+tB)^{-1}\), the identity
\[
 B^{-1}=2t(I+tB)^{-1}\sum_{j=0}^{q-1}C_t^j+C_t^q B^{-1}
\]
therefore has a remainder of norm at most \((1+\sqrt2)\rho_t^q/a\), by applying the bounded calculus to the whole remainder. These estimates apply after preconditioning as well.


### Theorem 7. A rank margin and a preconditioned packing

Let \(B=L_0 M R_0\) for real invertible \(L_0,R_0\). For \(0\le r<n\) put
\[
 \gamma_r(B)=\max_\theta\lambda_{n-r}(T_\theta(B)).
\]
Then \(0\notin\Lambda_{r+1}(B)\) iff \(\gamma_r(B)>0\). In that event
\[
                s_{r+1}^{\uparrow}(B)\ge\gamma_r(B),                \tag{30}
\]
with singular values in increasing order. At rank zero, a positive margin is exactly the distance from zero to \(W(B)\). For larger \(r\) the margin is a directional separation and need not be the distance to the intersection in (3).

Let \(B=\sum_i s_i l_i r_i^\top\) be a real singular decomposition in increasing order, and \(P_l,P_r\) the projections deleting the first \(r\) left and right directions respectively. Write \(b=R_0^\top\mathbf1\). For any \(z\) whose residual \(e=b-B^\top z\) satisfies \(P_r e=e\), put \(y=L_0^\top z\) and \(\epsilon=\|e\|/\gamma_r(B)\) with positive margin. Weighted CH follows if
\[
 y_j\ge\epsilon\|P_l L_0 e_j\|\quad\text{for every }j,\qquad
 \mathbf1^\top y\ge1+\epsilon\|P_l L_0\mathbf1\| .                   \tag{31}
\]
Here \(e_j\) denotes a coordinate vector. One admissible choice is \(z=\sum_{i\le r}(r_i^\top b)l_i/s_i\). A certified smaller positive floor may replace \(\gamma_r\). For \(r=0\) one may use any approximate \(z\), including the transpose of the rational approximation above applied to \(b\).

**Proof.** Reverse the direction in (3) to obtain the exclusion equivalence. On the top \(n-r\) eigenspace in a maximizing direction, \(\|Bx\|\ge |x^*Bx|\ge\gamma_r\) for unit vectors. Singular min-max gives (30). At rank zero use the supporting line through a nearest point of a compact convex set. The omitted-vector argument of Pillar 33, Theorem 7 now applies to \(B^\top z=b\). Explicitly \(B^{-\top}e\) belongs to \(\operatorname{ran}P_l\) with norm at most \(\epsilon\), and the exact packing candidate is \(M^{-\top}\mathbf1=y+L_0^\top B^{-\top}e\). Pairing with the coordinate vectors and the ones vector gives (31). This shows which marked vectors have to be transformed as well as the matrix. \(\square\)

For \(L_0=R_0=I\), the first usable \(r\) is exactly \(k_{\max}\). For the diagonal similarity use \(L_0=D^{1/2}, R_0=D^{-1/2}\), so the coordinate margins in (31) carry the metric factors. An arbitrary left preconditioner changes the numerical range and the right-hand side bookkeeping. It does not assert new separation of the original pole.

### A six-term certificate on strong irregular prime graphs

Take \(n=q+4\), let \(S_{i,i+1}=1\) be the cyclic forward shift, indices modulo \(n\), and put \(A=S+e_0e_3^\top\). Its shortest cycle has length \(n-2\), since a simple cycle either takes the chord or follows the entire cycle. It is strong and irregular. Unequal in- and outdegree at vertex zero show nonnormality by the diagonal of the self-commutator. A module is a set to which every outside vertex has uniform incidence in each direction. Any proper module of size at least two receives a crossing cycle arc. Its tail has to be zero, the only vertex with at least two outputs. Thus the module is one consecutive run starting at one and is contained in \(\{1,3\}\), impossible. This proves primeness.

Set \(B=S^\top M/q=I+e_1e_3^\top+S^\top/q\) and \(v=(e_1-e_3)/\sqrt2\). Then
\[
 H(B)\succeq (1/2-1/q)I+\tfrac12 P_{v^\perp}
                         +(I+S)^\top(I+S)/(2q).
\]
Indeed the rank-two symmetric term has eigenvalues \(\pm1/2\) with negative direction \(v\). For any \(x\), let \(b=\|P_{v^\perp}x\|,\ c=\|(I+S)x\|\). Since \(v^\top S v=0\),
\(\sqrt2|v^*x|\le c+2b\), whence \(\|x\|^2\le c^2+5b^2\).
The last two terms of the displayed bound dominate
\(\min(1/10,1/(2q))\|x\|^2\). Including the first term gives \(H(B)\succeq I/10\) for every \(q\ge2\). Thus \(s_{\min}(M)\ge q/10\), certified by a single numerical-range inequality. The raw field has zero pole distance.

Put
\[
 u=\frac1{q+1},\qquad z=-1/q,\qquad a=\frac{u}{1+z^2},\qquad
 y=u\mathbf1-a\sum_{j=0}^{5}z^j e_{2-j}.
\]
All six indices are distinct and \(y_0=a\). Telescoping against \(I+qS^\top\) and then adding the chord gives
\[
 \mathbf1-M^\top y=-qaz^6 e_{-3},\qquad
 \|M^{-\top}\mathbf1-y\|\le 10a/q^6=:\epsilon .
\]
The minimum coordinate is \(u-a=a/q^2>\epsilon\). The alternating sum is less than one, so \(\sum y_i>(n-1)u=1+2u\). Also \(10n/q^6<2\) since \(n=q+4\le3q\) and \(q\ge2\). Thus \(\sum y_i>1+\sqrt n\,\epsilon\). The exact inverse packing is positive with mass strictly greater than one, proving \(v_q<1\). The uniform dual fails whenever \(1+2q>n\). This proof uses no singular vectors and no exact solve. The graph also passes Theorem 5, which illustrates the overlap of the tests.

## 9. What vertex information the pencil loses

For a real matrix, transposing the pencil changes \(w\) to \(-w\) and leaves the determinant unchanged. Hence \(F_{A^\top}=F_A\). We give a stronger ambiguity that keeps the constant vector and almost all vertex directions. We use the following precise observation model. The observer knows \(n\), the marked unit vertex vectors \(e_i\) and \(\mathbf1\) through matrix elements
\[
                b^\top p(A,A^\top)c,                              \tag{32}
\]
where \(b,c\) range over those vectors and \(p\) ranges over words, including the empty word. Equal data allow a matching of the marked labels. The length of a word is its number of letters. A marked positive vertex ray singles out its unit vector.

### Theorem 8. Four forgotten vertices are necessary and sufficient for ambiguity

For each \(q\ge2\) there are strong \(\mathrm{QFree}(q)\) graphs on \(n=3q+5\) vertices, neither isomorphic nor opposite up to isomorphism, agreeing in (32) for **all** lengths with \(n-4\) vertices marked. They have identical \(F\), all \(\Lambda_k\), numerical ranges, shifted singular lists, Kreiss profiles and optimal scalar and complete numerical-range spectral constants. Their values are \(1\) and the strict rational value in (34) below.

Conversely, for every oriented graph of order \(n\ge3\), marking \(n-3\) vertices and taking only lengths through three in (32) determines the graph up to isomorphism and hence determines \(v_q\). This is a worst-case threshold on the displayed orders for this model. It does not assert that a bare determinant with a list of labels encodes the marked matrix elements.

**Construction and certificates.** Use one child from Pillar 33, Theorem 8, without paths. For clarity we specify its data and the precise certificate used here. Let \(m=2q+1,\ B=I(m,2)\), with \(I(m,2)\) denoting the interval adjacency, and \(R=(I+qB)^{-1}\). Four sources \(s_0,s_1,s_2,s_3\) point to both 1 and 2. At the three additional heads \(0,3,4\) use supports \(\{s_0,s_i\}\) in order \(i=1,2,3\). Switch by complementing those three supports within the sources. The orthogonal reflection \(J_4/2-I_4\) on the sources fixes their sum and implements this change. Each child is \(q\)-free.

The unswitched child has value one with both laws uniform on the core. In the switched child put
\[
 b=q(e_1+e_2),\quad a^\top=b^\top R=e_0^\top-e_0^\top R,\quad
 h=\max_i a_i,\quad t=(mh)^{-1},\quad \beta=(1+t/m)^{-1}.             \tag{33}
\]
For a maximizing \(j\), the cover on the core is \(\mathbf1/m+t R e_j\), extended by zero. The packing there is \(\mathbf1/m-t a\), extended by \(t\) at \(s_0\) and zero on the others. These are the child certificates of Pillar 33. Their checks use \(h\ge q/m\) by the column sums in \(a^\top(I+qB)=b^\top\), and \(R_{ij}\ge-h\) by the first row and circulancy. The common heads alone give source score \(2q/m+th=1\), the core cover scores are \(\mathbf1+t e_j\), and the core packing loads are \(\mathbf1\). Source loads are at most \(t\le1/q\). The common mass is \(1+t/m\), giving the claimed \(\beta\in(0,1)\).

Place this **one** child in slot zero of \(C_{q+1}\), all other slots singletons, with complete cyclic joins. This preserves the girth constraint and gives strength. The reflection, extended by the identity elsewhere, conjugates the full adjacency and fixes \(\mathbf1\) and \(n-4\) vertex vectors. Conjugacy intertwines rational functions and, after tensoring the reflection with an identity, matrix-valued rational functions. This proves the assertions about both functional calculus constants. Equality of \(F\) alone is not used to infer those constants.

For a child value \(\alpha\in\{1,\beta\}\), optimal play within the child reduces the game to diagonal \((\alpha,1,\ldots,1)\) and cyclic superdiagonal \(q\). Indeed at given slot totals the best possible minimum in each slot is achieved simultaneously by the corresponding scaled child law, and likewise for the dual maxima. The cover totals solve \(q z_{i+1}=1-\alpha_i z_i\), and the packing totals solve the backward equations. Each recurrence maps \([0,1/q]\) into itself with contraction factor at most \(1/q\), so both solutions are positive. Their sums agree by pairing the two systems. Writing \(c=(-1)^q/q^{q+1}\), the \(q\) ordinary steps around the cycle give \(z_0-1/(q+1)=(-1/q)^q(z_1-1/(q+1))\). Summing the cover equations now yields
\[
 z_0=\frac{1+c}{(q+1)(1+c\alpha)},\qquad
 \boxed{\quad v_q(\alpha)=
 \left(1+\frac{(1-\alpha)z_0}{q+1}\right)^{-1} .\quad}                \tag{34}
\]
It is one at \(\alpha=1\) and strictly smaller at \(\beta\). In the unswitched graph the outdegrees of the sources are \(6,4,4,4\), core outdegrees are three, and singleton outdegrees are one or \(2q+5\). The switched graph has indegree seven at each common head, whereas the first graph has no outdegree seven. Thus the graphs are not opposites. Different values preclude isomorphism as well.

**Recovery.** Let \(Q\) be the orthogonal projection onto the three hidden axes and \(h=Q\mathbf1\). Since \(Q=I-\sum_{\rm marked}e_i e_i^\top\), data through length two give the Gram matrix of
\[
 h,\quad QA e_i,\ QA^\top e_i\quad(i\text{ marked}),\qquad
 QAh,\ QA^\top h .                                                 \tag{35}
\]
The two final triples are the internal outdegrees and indegrees. All marked-to-marked entries are already given. Matching Gram matrices give an isometry on the spans, extending to an orthogonal transformation between hidden spaces carrying \(h\) to \(h\).

If a cross-incidence triple is nonconstant, it or its complement in \(h\) is a coordinate vector. The transformation carries this vector to a coordinate vector since its image is a binary triple of the same weight. On the two remaining axes it fixes the sum, so can only permute them. After this relabelling all cross incidences and all hidden bidegrees match. On three oriented vertices the labelled bidegrees determine an empty graph, a single edge and each two-edge graph (a path or one of the two stars). With three edges they distinguish a transitive order from a directed triangle and fix the transitive order. Only the orientation of the directed triangle remains. If the cross triples distinguish at most one individual axis via a singleton or its complement, swapping the other two is allowed. If they distinguish at least two, form their unit vectors \(a,b\) from those triples and \(h\). The entry \(a^\top A b\) is given by (32) through length three, by expanding the projections \(Q\). It resolves the orientation.

If all cross triples are constant, every hidden permutation preserves the cross data. The internal arc count and squared norms of the two degree triples suffice up to permutation. With two arcs the norm pairs are \((4,2),(2,4),(2,2)\) for the two stars and path. With three arcs they are \((5,5),(3,3)\) for the transitive and cyclic cases. With at most one arc there is only one type at each count. This completes recovery. \(\square\)

**Intrinsic cone marking.** For the full operator, specifying the positive orthant \(C\) up to orthogonal transport specifies its unordered unit extreme rays and hence their sum \(\mathbf1\). In these data the game is exactly
\[
 \max\{t:\ x\in C,\ \langle\mathbf1,x\rangle=1,\ Mx-t\mathbf1\in C\}.
\]
Even the section \(C\cap\{\langle\mathbf1,x\rangle=1\}\) suffices by taking its cone. For equality testing a smaller datum on the full-support locus is available. If \(M^{-1}\mathbf1,M^{-\top}\mathbf1\ge0\), then \(v_q=1/(\mathbf1^\top M^{-1}\mathbf1)\) by (1). The scalar is marked by the constant vector alone, but the two sign tests use the cone. The reflection preserves that scalar even in (34), which explains why a scalar coronal of the score cannot replace the sign tests.


## 10. Scope and exact reproduction

The pencil recognizes the short-trace condition and all unmarked scalar compression ranges. It can force acyclicity on a chosen forward ball. In a different direction the stationary test asks for directional eigenvalue budgets on a law-dependent operator. The preconditioned test uses a positive floor and retains the coordinates needed for packing. What is missing for an unrestricted proof is a reason for at least one such certificate to exist on every possible obstruction. The switch in §9 separates equality from strict slack. It gives no counterexample to the conjecture and does not rule out a universal upper bound proved from coarser data.

The companion [exact Python verifier](verify_astra_datg46.py) has no package dependencies. Run from the repository root with assertions enabled.

~~~bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg46_kippenhahn_numerical_ranges_crouzeix_allq/verify_astra_datg46.py
~~~

**Polynomial normalization.** The literal \(F_A\) need not have integer coefficients. Even a single arc gives \(u^2-(v^2+w^2)/4\). The program computes every coefficient of
\[
 G_A(u,r,s)=\det(uI+rA+sA^\top),\qquad
 \widehat F_A(u,v,w)=G_A(u,v-iw,v+iw)=F_A(u,2v,2w)
\]
as integers. Divide the coefficient of \(u^iv^jw^k\) by \(2^{j+k}\) to recover the requested normalization exactly. For \(G\), evaluate the characteristic coefficients at \(r=1\) and integer \(s\) by Faddeev–LeVerrier with checked exact divisions. Interpolate each degree by Newton differences and restore \(r\) by homogeneity. The involution \(r\leftrightarrow s\) and cancellation of odd powers of \(w\) are checked. For substitutions a separate Bareiss determinant evaluates each \(f_i,a_i\) and the small determinant in (13), including singular evaluations. Agreement on \(u=1,\ r,s\ge0,\ r+s\le n\) at integer nodes proves the entire degree-\(n\) identity, since the products \(\binom rj\binom sk\), \(j+k\le n\), have triangular evaluation matrix with unit diagonal.

**Inertia.** The real symmetric representative of \(X+iY\) is \(\left(\begin{smallmatrix}X&-Y\\Y&X\end{smallmatrix}\right)\) and doubles every inertia count. Symmetric elimination uses scalar pivots or, if all diagonal entries vanish, a nonsingular off-diagonal two-by-two pivot of inertia \((1,1,0)\). Only positive common factors are dropped in the Schur complements. For the polynomial cross-check the order of vanishing of \(\widehat F_A(u+t,v,w)\) at zero gives nullity. Sign variations at \(t\) and \(-t\) count negative and positive eigenvalues exactly by real-rootedness. Thus a directional threshold tests every rank in that direction.

**Fourier signs.** No sampled angles are rounded. For \(X=2\cos(2\pi/n)\), the two coordinates \(2\operatorname{Re}z_k,\operatorname{Im}z_k/\sin(2\pi/n)\) are integer polynomials in \(X\) from the cosine and sine recurrences. This common positive change of axes preserves orientation and semicircle membership after moving the pole as well. The real cyclotomic factor is obtained by removing proper divisor factors from the polynomial of distinct \(2\cos(2\pi j/n)\), \(0<j<n/2\). The desired root is largest. The interval from \(2-40/n^2\) to \(2\) isolates it by \(4\sin^2(\pi/n)<40/n^2\) and \(4\sin^2(2\pi/n)\ge64/n^2\) when a second root exists. The code checks the bracket signs on its integer grid. Polynomial remainder detects equality. For nonzero remainders, bisection and an explicit derivative bound certify the sign, with an assertion failure if precision ever proves insufficient.

| Finite check | Coverage |
|---|---|
| Complete cyclic hull, turns, supporting edges, two independent depth counts | \(2\le q\le9,\ 1\le d\le4\) |
| Fourier walk traces by cyclic convolution, Newton identities, determinant coefficients, rational separating inertia at the last rank | The same grid restricted to \(qd+1\le21\) |
| Uniform edge fibers, unequal fibers including a cycle, and mixed fibers over \(I(2q+1,2)\) | \(2\le q\le7\), 18 substitutions |
| Stationary cyclic cells of sizes \(2,3,1,\ldots,1\), contraction, centered moments, directional inertia and the shift polynomial identity | \(2\le q\le14\) |
| Prime chord family, module closure, rotated positive diagonal forms on balls, dual rows, preconditioned floor, residual and exact inverse check | \(2\le q\le14\) |
| Four-axis switches, conjugacy fixing the other axes, separate full polynomials, strong connectivity, non-opposition and matching rational strategies | \(2\le q\le8\), orders 11 through 29 in steps of three |
| Hidden labelled bidegree ambiguity | All 27 oriented graphs on three labelled vertices |

The timed run of the command above exited with status zero in 5.49 seconds, with peak resident set 16,544 KiB, no warnings and no Python cache files in the deliverable directory. These are measurements for one run. The finite checks supplement the proofs and do not extrapolate any statement in \(q\).

