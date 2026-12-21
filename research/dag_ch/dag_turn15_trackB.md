# Turn 15 · Track B · What one cut, two levels and two copies detect

**BARRIER / KILLED.** For every integer \(q\ge3\), both two-sided tests fail on the **same indicator on both shores**, even for finite strong prime graphs with \(P\downarrow1\) and strict one-sided signs. The ratio of the negative cut value to the excess times the cut mass is unbounded in magnitude. For every \(q\ge5\), weighted A2 fails on a two-level vector on a different family on which **every single cut passes**. Both phenomena occur with positive left and right equalizers.

**PROVED.** The full energy tests admit exact type reductions. At three, the corrected A2 cut inequality holds on every acyclic subset, and the full principal form is positive definite on every set with a dominating source. There are extensions to other cutoffs, an exact fourth-vertex bound for stationary energy, and a stronger coalescence inequality.

**OPEN.** CH at three and in general. The counterexamples have \(P>1\). They leave open A2 at three and four, general A2 single cuts, A1, sharp A3, stationary \(M\), scalar Green energy and the third power at three. A finite search cannot settle a universal positive sign. See the [exact lab](dag_turn15_trackB_lab.py) and [report](turn15_trackB_report.md).

## 1. PROVED · Conventions and a full type reduction

Take a finite strong oriented graph with girth greater than \(q\ge3\), at least two vertices, outgoing adjacency \(A\), \(B=I+qA\), \(F=\mathbf1\mathbf1^T-I-A-A^T\), \(h=q-2\). Write \(Bp=B^Tr=\mathbf1\), \(p,r>0\), \(P=\sum p=\sum r\), \(X=\operatorname{diag}p\), \(Y=\operatorname{diag}r\). Use
\[
 z=(hI+qF)p,\quad z^\star=(hI+qF)r,\quad R=BX,\quad
 m=(z-h\mathbf1)/q,\quad \delta=q(P-1),\quad M=\pi^Tm,
 \quad R^T\pi=\pi,\quad\sum\pi=1.
\]
The one-sided operator is \(N_z=\operatorname{diag}z-hR\). For
\(Q_p=\operatorname{diag}(Fp/p)-h(A+A^T)/2\) the useful normalization is
\[
 v^TXN_zv=q(Xv)^TQ_p(Xv),\qquad
 \mathcal L[u,v]=\sum r_i z_i^\star u_i^2+\sum p_i z_i v_i^2-2h u^TYBXv. \tag{1}
\]
All stars include reversal. The letter \(K\) below means the continuous type matrix of [Turn 13, Lemma 1](dag_turn13_trackB.md), distinct from the game matrix \(B-\mathbf1\mathbf1^T\).

### Theorem 1 · PROVED

Use types of size \(N\), internal circulant steps \(1,\ldots,k_i\), and offsets \(0,\ldots,h_{ij}-1\) on each supported cross pair. Let
\[
 J_{ii}=1+qk_i,\quad J_{ij}=qh_{ij}\ (i\ne j),\quad K=J/(qN),
 \quad Kw=K^Ty=\mathbf1,\quad W=\sum w=\sum y=qP.
\]
Require \(1\le k_i<N/q\), \(0<h_{ij}<N\) on the arcs of a strong \(q\)-free support, with zero elsewhere. Each copy has right and left weights \(w_i/(qN),y_i/(qN)\). Row and column counts give on types
\[
 R=K\operatorname{diag}w,\quad
 z=(W-1)\mathbf1-K^Tw,\qquad z^\star=(W-1)\mathbf1-Ky.          \tag{2}
\]
Here and below the same letter denotes the restriction to type-constant functions. The diagonal in (2) includes the holding term. Indeed \(hI+qF=q\mathbf1\mathbf1^T-B-B^T\).

* Every \(R^t m\) pulls back. Stationarity aggregates to the unique stationary probability on types. Uniform splitting also lifts it by the column counts. This proves the exact assertion for \(M\).
* A1 uses \(T=h\operatorname{diag}(1/z)R\). Its positive Perron vector lifts, so the spectral radii agree. Sharp A3 uses \((h/q)\sum w_i/z_i\). For scalar Green energy, prescribe one on \(z\le h\) and solve \(N_zv=0\) on \(z>h\). The interior restriction of \(T\) has row sums below one. Uniqueness lifts the solution and the boundary energy is \(\sum_{z_i\le h}w_i(N_zv)_i/q\).
* Put \(D_w=\operatorname{diag}w,\ U=\operatorname{diag}(y)R\) and \(\operatorname{sym}C=(C+C^T)/2\). The matrices for **\(q\) times** the two forms on the left and right of (1) are
\[
 H=\operatorname{diag}(wz)-h\operatorname{sym}(D_w R),\qquad
 L=\begin{pmatrix}\operatorname{diag}(y z^\star)&-hU\\-hU^T&\operatorname{diag}(wz)\end{pmatrix}.       \tag{3}
\]
Products inside a diagonal are entrywise. In particular \(H\) scales the original A2 by \(q^2\). For numerical eigenvalue tests one may use the mass normalization \(D_w^{-1/2}HD_w^{-1/2}\) and its two-shore analogue. The signs agree by congruence.
* For nonnegative vertex prices \(a,b\) the free quadratic sign, in the same units as \(L\), is
\[
 \sum_i y_i(z_i^\star-h)a_i+\sum_j w_j(z_j-h)b_j+
 h\sum_{ij} U_{ij}\frac{(a_i-b_j)^2}{2(a_i+b_j)}\ge0,           \tag{4}
\]
with \(0/0=0\). The exact energy replaces the last fraction by \((\sqrt{a_i}-\sqrt{b_j})^2\). This is the free pair of [Turn 13, (18)–(20)](dag_turn13_trackB.md).

**Why these tests suffice on the entire graph.** For (3), replace entries on each type by their root mean square, separately on each shore. The diagonal terms stay fixed. Each nonnegative interaction is a sum over a biregular incidence, with uniform endpoint marginals even on the internal holding-plus-arc block. Cauchy–Schwarz bounds the average product by the product of these two root mean squares. Thus the replacement can only decrease energy. For (4) use arithmetic means and Jensen for the convex perspective of a square, continuous at the origin in the nonnegative quadrant. Conversely every type test lifts. This proves both directions, without assuming that a minimizing price is unique.

**Finite transfer.** The matrix of the full graph is invertible since \(\det B\equiv1\pmod q\), and the restriction is therefore invertible. A mixed short cycle projects after deleting internal steps to a forbidden closed walk. An internal one cannot traverse \(N\) labels. Strong connectivity follows from step one and the support. For primeness, a proper module within one type lies in a successor window by an entering step-one arc. The furthest successor of its last member distinguishes it from the first if they differ. A module partially meeting a type and also another forces both orientations to the other type, using the two directions across the internal cut. A proper union of types is distinguished by a strictly partial cross pair. For an invertible real interior matrix with positive equalizers use
\[
 k_i=\lfloor NK_{ii}-1/q\rfloor,\qquad h_{ij}=\lfloor NK_{ij}\rfloor . \tag{5}
\]
Strict signs of the continuous tests persist for sufficiently large \(N\). For a Green test defined by a height threshold, this continuity assertion fixes the boundary or assumes no threshold ties. Equality and individual numerical values at an arbitrary real input need not survive rounding. No saturation conclusion follows. In the following proofs a boundary matrix is used only to obtain a strict sign with a specified positive interior perturbation.

## 2. PROVED · Single cuts and the correct coefficient

Write \(o_i=p(O_i),\ \iota_i=p(I_i),\ g_i=p(F_i)\) for outgoing, incoming and gap mass. Use \(e(S,T)=\sum_{i\in S,j\in T}p_ip_j A_{ij}\), \(f(S)\) for internal **unordered** gap mass and \(f(S,S^c)\) for crossing gap mass counted once. Then
\[
 \begin{aligned}
 C(S)&=(X\mathbf1_S)^TQ_p(X\mathbf1_S)\\
 &=2 f(S)+f(S,S^c)-h e(S,S)\\
 &=(P-1)p(S)+(q-1)e(S,S^c)-e(S^c,S).                        \tag{6}
 \end{aligned}
\]
The first line of the expansion uses \(\sum_S p_i g_i\). The second uses \(g_i=(q-1)o_i-\iota_i+P-1\). Thus the internal gap coefficient is **2 for all cutoffs**. The literal test on \(\mathbf1_S\) in the original coordinates gives \(\sum_S g_i/p_i-h\#A[S]\). The proposed coefficient \(h+2\) gives a weaker inequality and does not give the asserted full-set equivalence. In (6), \(C(V)=P(P-1)\). A universal proof already encounters CH at this set, by the least strict support reduction of [Turn 1, §2](dag_foundation.md).

For left and right sets \(S,T\), write \(r_S,p_T\) for zero extensions and \(u=\mathbf1_S,v=\mathbf1_T\). Put \(c=r_S^TBp_T\). The exact cut and the free quadratic indicator value are
\[
 \begin{aligned}
 C_L(S,T)&=\sum_S r_i z_i^\star+\sum_T p_i z_i-2hc\\
 &=h\|r_S-p_T\|^2+q\left[\sum_S r_i(Fr)_i+\sum_T p_i g_i-2h r_S^TAp_T\right],\\
 C_{\rm sq}(S,T)&=C_L(S,T)-\tfrac h2[r(S)+p(T)-2c].             \tag{7}
 \end{aligned}
\]
At \(S=T\) the squared norm is the discrepancy on that set. For fixed \(S\) an optimal right set takes exactly the strict inequalities \(z_j<2h(B^Tr_S)_j\), or \(z_j<h/2+h(B^Tr_S)_j\) for the square cost, with ties optional. This proves the lab's reduction of \(4^n\) pairs to \(2^n\) left sets.

**PROVED · Two levels.** Let \(H_0\) be the symmetric mass matrix of (6). For \(T\subset S\),
\[
 \mathbf1_T^TH_0\mathbf1_S=C(T)-\tfrac h2[e(T,S\setminus T)+e(S\setminus T,T)].
\]
Equivalently for disjoint \(T,D\) the profile \(\mathbf1_T+t\mathbf1_D\) costs
\(C(T)+t^2 C(D)-ht[e(T,D)+e(D,T)]\). For \(0<t<1\) this is a nested superlevel test. If both cuts pass, positivity at every nonnegative ratio requires and suffices for \(h^2[e(T,D)+e(D,T)]^2\le4C(T)C(D)\). Arbitrary chains use the bilinear formula term by term. Section 3 violates this two-set condition.

## 3. BARRIER / KILLED · Weighted A2 for every \(q\ge5\)

### Theorem 2 · PROVED

For each such cutoff there are finite strong prime graphs with \(P>1\), \(z,z^\star>h\) entrywise, and a negative A2 vector with exactly two positive levels. Thus **all individual A2 cuts on all vertices pass strictly when nonempty**, as do the exact and free two-sided forms on nonzero profiles. Indeed (6) also reads \(C(S)=\sum_S p_i m_i+h e(S,S^c)\), and (4) has strictly positive potentials. The examples have strict A1 and \(M>0\).

**Construction.** Take \(d=4,2,1\) for \(q=5,6,\ge7\), respectively. Set \(n=qd+1\), and let \(A_0\) be the cyclic interval of steps \(1,\ldots,d\). Put \(S=\{0,\ldots,d-1\}\), \(I=\{n-d,\ldots,n-1\}\). Adjoin two labels \(b,c\) and use, initially,
\[
 K_0=\begin{pmatrix}A_0&\mathbf1_I&0\\0&0&1/T\\\mathbf1_S^T&0&0\end{pmatrix},
 \qquad w=(\mathbf1/d,0,T),\quad y=(\mathbf1/d,T,0),\qquad T>1.    \tag{8}
\]
The shortest trip from \(S\) to \(I\) has forward displacement at least \((q-2)d+2\) and the new return takes three edges. The support is strong and \(q\)-free. Row differences show \(A_0\) is invertible since \(\gcd(n,d)=1\). Also \(A_0^{-1}\mathbf1_I=e_0\), so the kernel equations for (8) force first the \(c\) coordinate, then the \(b\) coordinate, then the old vector to vanish.

Write \(W_0=q+1/d\). At (8), \(W=W_0+T\), \(z_S=h+1/d\) constantly, \(z_c=W-1\), and all other heights exceed \(h\). Reflection \(i\mapsto n-1-i\) and exchange of \(b,c\) gives the starred assertion. With \(v=\mathbf1_S+h e_c/(2T)\), the old internal interaction has mass \((d-1)/(2d)\). Hence
\[
 v^THv=h+1/d-h(d-1)/(2d)-h^2/4+\frac{h^2(W_0-1)}{4T}.          \tag{9}
\]
The limit is \(-1/8,-1/2\) at five and six and \(h+1-h^2/4\le-1/4\) thereafter. Fix \(T\) large enough for strict negativity and \(h/(2T)<1\). Also the limiting sharp A3 left side as \(T\to\infty\) is \((h/q)(1+1/(h+1/d))<1\).

Now take
\[
 K(a)=(1-a)K_0+a\operatorname{diag}(\mathbf1_n,4/T,4/T).
\]
For small positive \(a\) the matrix is interior. Differentiating the old equations gives \(w'_{\rm old}=(1-1/d)\mathbf1/d-w'_b e_0\). The last row gives \(\mathbf1_S^Tw'_{\rm old}=-3\), so \(w'_b=4-1/d>0\). Reflection gives the missing left mass as well. Apply (5). The two positive levels in (9) are constant on whole types, and the strict single-cut proof used the individual heights, so also covers cuts splitting types.

**PROVED · Integer instances.** Take \(T=1000,a=10^{-6},N=10^{13}+1\). Each displayed cell is the floor after multiplication by \(10^{12}\), with \(H\) as in (3). The lab solves the two laws again after rounding.

| \(q\) | types | \(\min z-h\) | \(v^THv\) |
|---:|---:|---:|---:|
|5|23|251003938608|−114415394793|
|6|15|501003251107|−476971547354|
|7|10|1001000001107|−205223108621|
|8|11|1001000001107|−1926955182736|
|10|13|1001000001108|−6838907419740|

**PROVED · Thirteen types at five.** A smaller support works within the search size range. Begin with six internal labels \(0,\ldots,5\) on a cycle and five more \(6,\ldots,10\) on a path. Put unit arcs from the whole cycle to 6 and from 10 to the whole cycle, with diagonal \(1/5\) on all eleven labels. Reduce the cycle edge \(5\to0\) to \(9/10\). Append labels 11 and 12, initially of zero diagonal, with entries
\[
 K_{8,11}=K_{9,11}=1028053/1713005,\quad K_{11,12}=1/1000,
 \quad K_{12,0}=K_{12,10}=1,\quad K_{12,1}=7549/68745.
\]
All other unspecified entries are zero. Take \(a=1/200000\), multiply the whole matrix by \(1-a\), and add diagonal \(a/10\) on the original labels and \(4a/1000\) on the two new labels. Apply (5) with \(N=10^8+1\). For \(v=e_0+e_{10}+3e_{12}/2000\) the exact floors of \(10^{12}v^THv\) and \(10^{12}(\min z-3)\) are \(-20319383005\) and \(7181088546\). Both orientations have heights strictly above three.

**OPEN.** In (9) letting \(d\to\infty\) gives limiting constant \(h(2-h)/4\). This particular obstruction stops at four. The large excess in (8) leaves the small-excess A2 problem distinct.

## 4. BARRIER / KILLED · Both two-sided signs for every cutoff

### Theorem 3 · PROVED

At each \(q\ge3\) there exist strong prime examples with \(P>1\) arbitrarily close to one, strict A2 in both orientations, and negative values of both (7) for equal sets and also for disjoint sets. The construction isolates low heights under the coupling \(U\). The limiting right law lives on the first copy and the left law on the second. The coupling can then join matching low types without sending mass across the cut.

**Pairing principle.** Start with a one-sided boundary matrix \(K_0 w=\mathbf1\), \(w>0\), with closed entry bounds and strong admissible support. Designate a label \(E\) and let \(d_i\) be distance **to** \(E\). Use
\[
 \widehat K=\begin{pmatrix}Y&G\\D&Y^T\end{pmatrix},\quad
 G=\tau e_Ee_E^T,\quad \widehat w=(x,\varepsilon\mathbf1),\quad
 \widehat y=(\varepsilon\mathbf1,x),\quad x=(1+\rho)w.          \tag{10}
\]
Row-scale \(K_0+\eta I\) to make \(Yx=\mathbf1-\varepsilon G\mathbf1\), with \(0<\eta<\rho/q\). The original denominators are at least \(1+\rho\), giving strict interior bounds. Require
\[
 D=D^T,\qquad Dx=\mathbf1-\varepsilon Y^T\mathbf1,\qquad
 D_{ij}>0\Longrightarrow d_i+d_j\ge q-1.
\]
These give both equalizer equations. A mixed simple cycle uses the unique forward bridge and one backward bridge, so has length at least \(q+1\). The two strong copies are connected both ways. As in [Turn 13, §3.3](dag_turn13_trackB.md), choose \(\eta\) avoiding the determinant roots, then \(\tau>0\) sufficiently small using triangularity at zero.

Here is the repair used throughout. In a connected symmetric pattern with a loop at a root and positive regular weights, correct the row sums of \(x_iD_{ij}x_j\) along a rooted spanning tree. Fix the demand at each leaf by changing its parent edge symmetrically, remove it, then use the root loop. The changes vanish continuously with the errors. Designated rows of vanishing limiting weight are handled first by fixing their incident densities against positive neighbors. Repair each remaining component separately.

If \(D\) has a component \(G_0\) isolated from all other labels, take \(S\) on the second copy and \(T\) on the first, both indexed by \(G_0\). In the limit of zero pairing parameters the transport has no boundary on this cut. Both values in (7) become
\[
 \frac2q\sum_{i\in G_0}w_i(z_i-h).                            \tag{11}
\]
Taking **both copies** of \(G_0\) on both shores gives exactly the same limit, since the added masses vanish. Strict negativity persists in both tests under all sufficiently small perturbations.

**Two regular labels suffice.** Put \(n=q+1,\ s=1/q,\ \omega=1/(1+s),\ u=1/n\). Let \(C=sI+S\) on the regular cycle \(0,\ldots,q\), \(S_{i,i+1}=1\) cyclically. Write \(b=-C^{-1}e_{q-1}\), \(x_0'=\omega\mathbf1+ab\) and use the split of [Turn 13, (5)](dag_turn13_trackB.md)
\[
 K_0=\begin{pmatrix}C&e_{q-1}\\ v^T&s\end{pmatrix},\quad
 v=e_q+\frac{1-(x_0')_q-sa}{(x_0')_0}e_0,\quad w=(x_0',a).
\]
The extra label is \(E\). For small \(a>0\) the entry bounds hold, \(W=q+ua\), and any detour through \(E\) is at least as long as the old route. The regular derivatives of \(z-h\) at zero are
\[
 g=u\mathbf1-C^Tb-e_q-s e_0,\quad
 b_q=-1/(1-(-s)^n),\quad b_j=(-s)^{j+1}b_q\ (0\le j<q).
\]
Take \(G_0=\{2,q\}\). Then
\[
 g_2+g_q=2u-1+\frac{s+(-s)^q+s^2-s^4}{1-(-s)^n}<0.           \tag{12}
\]
At three the value is \(-1/10\). For \(q\ge4\) the fraction is at most \((1/4+1/16+1/256)/(1-1/1024)<3/5\). The derivative in (11) is \(2\omega(g_2+g_q)/q\).

The distances \(1,\ldots,q+1\) correspond to \(q-1,q-2,\ldots,0,q\). In \(G_0\) they are \(q-2,q+1\), so every pair works. The other regular group has distances \(1,\ldots,q-3,q-1,q\). In each group of size \(m\), number in increasing distance from 1 to \(m\) and put density \(1/(2\omega)\) on pairs whose index sum is \(0\) or \(1\bmod m\). In the complement the sum is at least \(m=q-1\). Each row meets two labels, the reflections generate translation by one, and the last index has a loop in the symmetric pattern. Such a loop joins different copies in the actual support. Connect \(E\) just to distances \(q-1,q\) with equal densities meeting its prescribed demand. Its limiting weight at \(a=0\) is zero, so the regular demands hold there. Use the repair above first for small \(a\), then for the pairing parameters. All used entries are strictly interior. Apply (5).

**Strict one-sided signs.** For completeness, normalize \(H\) by \(D_w\). At \(a=0\) on the first copy its regular matrix is \(h(I-\operatorname{sym}(\omega C))\) with simple constant kernel. The extra diagonal is \(h+u\). Eliminate the extra coordinate. On the regular test with entries one in mass coordinates, the pre-elimination polynomial at extra entry \(1+t\) is
\[
 W\delta+2at(\delta+q\xi_E/2)+at^2(z_E-has),\qquad
 \xi_E=1-(K_0^Tw)_E=u+O(a).
\]
This follows from (3) and \(H\mathbf1=w\odot(\delta\mathbf1+q(\mathbf1-K_0^Tw)/2)\). Minimizing in \(t\) gives
\(a[qu-(qu)^2/(4(h+u))]+O(a^2)>0\).
The regular Schur complement in mass coordinates is analytic at zero, since its eliminated cross column has a factor \(a\) and its diagonal a simple factor \(a\). The remaining mean-zero block stays positive definite. Eliminating that block changes this value only by \(O(a^2)\), as the mixed terms vanish at zero. The second copy adds positive diagonals \(W-1\) in the mass normalization at zero pairing parameters. Reversal exchanges the copies. Strictness survives perturbation and rounding.

Sharp A3 also follows directly from A2 by the gap Laplacian identity in [atg3, A1–A3](../../docs/atg3.md). In fact \(2XQ_pX=\operatorname{diag}(pz)-hpp^T-h(\operatorname{diag}(pg)-XFX)\). The last parenthesis is positive semidefinite. Drop it and test on \(1/z\). Strict A1 follows by testing a Perron vector in (1), strict \(M\) by [Turn 11, (27)](dag_turn11_trackB.md), and strict scalar Green sign at every nonempty low boundary by harmonic extension.

### PROVED · Explicit certificates

At three a smaller example has \(N=5000\), ten types, and integer matrix \(J=\left(\begin{smallmatrix}Y&G\\D&Y^T\end{smallmatrix}\right)\) with \(G_{44}=3\) its sole nonzero entry, zero-based, and
\[
 Y=\begin{pmatrix}
 4999&14997&0&0&0\\0&4999&14997&0&0\\0&0&4999&14997&14997\\
 14997&0&0&4999&0\\5733&0&0&14997&4999
 \end{pmatrix},\qquad
 D=\begin{pmatrix}
 9945&8952&0&0&9903\\8952&9987&0&0&9894\\
 0&0&9987&10959&0\\0&0&10959&9888&0\\9903&9894&0&0&0
 \end{pmatrix}.
\]
In units of \(10^{-12}\) with floors, \(P\) gives 1006059776970. The equal cut \(S=T=\{2,3,7,8\}\) gives \((-236912664,-371979413)\) in (7). The disjoint cut \(S=\{7,8\},T=\{2,3\}\) gives \((-584407584,-667681923)\), the two exact minima over type cuts to the displayed precision. These are 50,000-vertex graph certificates.

For the systematic family the lab takes \(a=10^{-3},\rho=10^{-7},\varepsilon=10^{-8},\eta=10^{-10},\tau=10^{-3},N=1+q10^{13}\). The table gives floors at scale \(10^{12}\) for equal cuts. It checks both choices of shores and full A2 after rounding.

| \(q\) | \(P-1\) | exact \(C_L\) | free \(C_{\rm sq}\) |
|---:|---:|---:|---:|
|3|83450008|−49322702|−49330203|
|4|50115005|−114439267|−114459258|
|5|33447336|−142173264|−142198253|
|6|23922859|−148064738|−148093298|
|8|14001390|−140986308|−141019627|
|10|9202910|−128136938|−128173286|
|16|3787720|−95384775|−95425935|

### BARRIER / KILLED · The stronger free quadratic already fails on six vertices

Use the crown \(L_i\to R_i, R_i\to L_j\ (i\ne j)\), three labels per side, \(q=3\). It is strong and bipartite. Each missing pair on one side has both directed two-step connections, proving saturation. The lab checks every proper nonsingleton for a distinguisher. In the order left then right, \(3p\) is constant by side with values \((6,15)/17\), \(3r\) has the reversed values and \(z=(14,35)/17\) by side. At \(S=\{R_i\}, T=\{L_i\}\),
\[
 C_L=24/289,\qquad C_{\rm sq}=-6/289 .
\]
The full exact form is positive definite, as verified by a rational positive comparison vector in the lab. Thus even restricting to saturated primes at three does not rescue the free quadratic assertion.

## 5. PROVED · Unbounded relative failure near equality

### Theorem 4 · PROVED

For every fixed \(q\ge3\) one can make
\[
 \frac{C_L(S,S)}{\delta(r(S)+p(S))}\longrightarrow-\infty
 \quad\text{with } P\downarrow1.                              \tag{13}
\]
The same follows for the free quadratic by (7). In particular no fixed multiple of the excess term in the cut test suffices. Here too the one-sided forms can be strictly positive.

**First copy.** Start with the cycle on \(q+2\) vertices of unit weights, score \(t_0=q+1\), excess \(d_0=1\). Repeatedly wrap the graph at zero in the directed \(n=q+1\) cycle. In the common units of [Turn 8, (20)–(24)](dag_turn8_dagt.md), put
\[
 \lambda_i=\frac{1-(-1/q)^i}{1-(-1/q)^n},\quad
 x_{ji}=t_j+\lambda_i d_j\ (1\le i\le q),\quad
 t_{j+1}=nt_j+q\lambda_1d_j,\quad d_{j+1}=d_j/n .
\]
The old block weighs \(t_j+d_j\). These equalities follow from the cycle rows and their sum. Write \(U_0=\sum_{i=1}^{q-2}\lambda_i,\ \beta=nU_0/q\). In unnormalized \(D^0=t(z-h)\) each old entry shifts by \(-U_0d_j\) and labels 1 and 2 are born at \(U_0d_j/q,-U_0d_j/q^2\) respectively, by direct substitution. Summing the geometric shifts, at depth \(m\) these are
\[
 D^0_{j1}=\beta d_m,\qquad D^0_{j2}=\beta d_m-(\beta/q)d_j.
\]
Take \(G_0\) consisting of the last two labels 1 and every label 2 except the last. With \(x_G\) its total weight and \(w_i=qx_i/t_m\),
\[
 w(G_0)\to \omega+\omega/n+1/n=1+q/n^2,\qquad
 \frac{\sum_{G_0}x_iD_i^0}{q d_m x_G}
 =\frac\beta q-\frac{\beta\sum_{j=0}^{m-2}x_{j2}d_j}{q^2d_m x_G}\to-\infty.        \tag{14}
\]
Indeed \(t_jd_j\) increases by \(q\lambda_1d_j^2/n\) to a positive finite limit. This proves the geometric mass limit and linear divergence of the numerator sum. The seed and its reverse are strictly A2 after sufficiently many wraps by Turn 8, §6.

**Making the cut isolated.** Use the wrapped \(B/q\) as first copy and append a zero limiting mass label \(E\). Put \(b=\lfloor q/2\rfloor\). Its only entering edge comes from top label \(b\) with sufficiently small positive density. Give it diagonal \(1/(2q)\) and equal outgoing densities to top \(b+1,b+2\) of reciprocal combined mass. These are interior for large \(m\), and the extension is invertible by continuity from zero entering density. Distances to \(E\) are \(b\) at top 1, \(b+1\) throughout the old block, and \(q+1,q\) at the two exits. Thus there is no new short cycle. The zero mass adds a positive diagonal to the normalized A2 matrix, since the entering density is small.

Use (10). Within \(G_0\) all pairs are allowed by \(2b\ge q-1\), so start with constant density \(1/w(G_0)\). Connect \(E\) symmetrically to the two farthest labels as before. For designing the remaining transport, collapse all old labels outside \(G_0\) to one group. The sorted distances of the remaining \(q\) groups are
\[
 1,\ldots,b-1,\ b+1,\ldots,q+1 .
\]
Their limiting masses are \(\omega\) except at index \(b\) with mass \(\zeta\omega\), where \(\zeta=1-1/q-1/n>0\). Interpolate **transported masses** with coefficients \(1-\zeta,\zeta\) between the following endpoint plans.

1. Delete index \(b\) and use the two reflections of §4 on the remaining \(q-1\) groups of mass \(\omega\).
2. Use the two reflections on all \(q\) groups of mass \(\omega\). At four instead use every off-diagonal pair with density \(1/(3\omega)\). The distances there are \(1,3,4,5\).

All pairs satisfy the distance condition because the sorted distances dominate the indices. The margins interpolate exactly. The only possible increase above \(1/(2\omega)\) is at the exceptional self-pair, absent at three and four and of density at most \(1/(2\omega\zeta)<1\) for \(q\ge5\). The deletion pattern is connected with a loop and the full pattern attaches the exceptional group. Repair for finite large \(m\), then expand the collapsed group by constant densities with the same margins. Connectivity and a loop remain. Give \(E\) a small positive weight, row-scale the first matrix to preserve its equation, and meet its backward demand first. The two regular components can now be repaired as in §4. Decreasing the other perturbations in (10) and rounding preserves all strict signs for each fixed \(m\). At zero secondary mass the cut ratio is (14) by (11). For any prescribed negative bound choose \(m\) first and then the perturbations, keeping the excess positive and arbitrarily small. This proves (13) on finite primes.

## 6. PROVED · Cut estimates from directed balls

Use \(x_i=qp_i\) on actual vertices, \(W=\sum x_i=qP\), \(d_i=x(O_i\cap S)\), \(G_i=x(F_i)\). Every \(x_i<1\) by the equation at a predecessor. In this section arc and gap masses written with subscript \(x\) use these scaled weights. The target is
\[
 q^2 C(S)=\sum_{i\in S}x_i(G_i-hd_i).                          \tag{15}
\]

### Lemma 5 · PROVED · Opposite radii

Let \(k=\lfloor q/2\rfloor,\ l=q-k\), and choose \(0<u<1\) with \(u^k+u^l\le1\) and \(\kappa=1-u\ge1/q\). For any positive weights on an induced nonempty set \(T\), some label has
\[
 x_i/q+x(O_i\cap T)\le\kappa x(T).
\]
Indeed, induct on size. The singleton case holds. If all rows exceed \(a=\kappa x(T)\), the open forward balls of positive path lengths at most \(j\le q-1\) avoid their root and are nonempty. For the ball mass \(b_j(i)\), \(b_1(i)>a-x_i/q\). Applying induction inside a ball and counting its new exits gives \(b_{j+1}(i)>a+u b_j(i)\) through radius \(q-1\). Thus
\[
 b_j(i)>x(T)(1-u^j)-u^{j-1}x_i/q .
\]
The \(k\)-ball relation and transpose of the \(l\)-ball relation are disjoint. Therefore \(\sum_i x_i(b_k(i)+b_l(i))\le x(T)^2-\sum_i x_i^2\), contradicting the last display because \((u^{k-1}+u^{l-1})/q\le1\).

Apply the same expansion in the original graph with score one, using weak inequalities. The open ball through radius \(q-1\) avoids root and predecessors. Subtracting the exits gives
\[
 G_i\ge\sum_{j=1}^{h}u^j+(1-u^h)x_i/q,\qquad
 \gamma=h^{-1}\sum_{j=1}^{h}u^j.                               \tag{16}
\]
At three one can use \(u=8/13\). At \(q\ge4\), \(u=2^{-2/(q-1)}\) works since both powers are at most one half and \(u\le1-1/q\) (for example \((1+1/(q-1))^{q-1}<3<4\)). AM–GM gives \(\gamma>1/2\) by strictness for \(h>1\). At three this is immediate from the chosen value.

### Theorem 6 · PROVED · Mass windows, sharp A3 and stationary energy

1. The full A2 principal form on \(S\) is positive definite if
\[
 \sum_{i\in S}\frac{h x_i}{2G_i+h x_i}<1.                     \tag{17}
\]
Indeed replace the vector by its absolute value, drop the nonnegative gap adjacency term in \(2Q_p=2\operatorname{diag}(G/x)+h(I+F-\mathbf1\mathbf1^T)\), and use weighted Cauchy. This includes \(x(S)\le2\gamma\). At three it also includes **every set with a dominating source**. In original units (16) gives \(g_i\ge(8+5p_i)/39\). If the source has weight \(a\) the left side of (17) is at most
\[
 \frac{39a}{16+49a}+\frac{13(1-a)}{16}<1,
\]
since the numerator of the difference over \(16(16+49a)\) is \(48-269a+637a^2>0\). This proves all nested tests supported there.
2. For \(s=x(S)\ge1\), the incoming crossing mass is at most \(W-s\). From (6),
\[
 q^2 C(S)\ge (W-q+1)s-W .
\]
Consequently **every cut passes** if \(W\ge 2\gamma(q-1)/(2\gamma-1)\), by joining this large-set range to (17).
3. Sharp A3 holds for \(W\ge q/(2-1/\gamma)\). In fact \(z_i\ge h\gamma\). Writing \(c_i=W-1-z_i\) gives \(c\ge0\) and \(\sum x_i c_i=W\). Hence
\[
 \sum x_i/z_i=\frac{W+\sum x_ic_i/z_i}{W-1}
 \le \frac W{W-1}(1+1/(h\gamma)).
\]
Multiply by \(h/q\).
4. A separate stationary bound valid even on type matrices is
\[
 qM\ge \tfrac12+(2-\sqrt3)(W-1)-(q-1).                        \tag{18}
\]
For a row \(a=K_{i,:}^T\), \(w^Ta=1\). Stationarity gives \(\pi\le w\). Put \(t=\pi\odot a\), \(\alpha=\pi^Ta\). Then
\[
 1-\alpha=\pi^T(\mathbf1\mathbf1^T-K)(w\odot a)
 \ge t^T(\mathbf1\mathbf1^T-K)t\ge\alpha^2/2
\]
since \(K+K^T\le\mathbf1\mathbf1^T\) entrywise. Thus \(K\pi\le(\sqrt3-1)\mathbf1\). Use \(w=\pi+(w-\pi)\) and \(\pi^TK\pi\le1/2\) in \(qM=W-q+1-w^TK\pi\). For an actual graph take \(K=B/q,w=x\).

**OPEN.** These large-mass results do not apply at the needed small excess. In particular (18) does not imply the sign at \(W=q\).

## 7. PROVED · Acyclic cuts at three and transitive sets at higher cutoffs

### Theorem 7 · PROVED · At three every nonempty acyclic set has strictly positive cut

In this proof return to **original** \(p\)-units. Topologically order \(S\). Let \(d_i=p(O_i\cap S)\), let \(\ell_i\) be the mass of earlier gaps, and put \(B_i=(8+5p_i)/39\). For a nonsink of \(S\) choose its last successor \(j\). All of \(O_j\) avoids \(i,I_i\) by triangle exclusion, and its internal part lies after every internal successor of \(i\). Therefore \(O_j\setminus O_i\) lies in the gaps of \(i\), disjoint from the earlier gaps. Since the overlap is at most \(o_i-d_i\),
\[
 g_i-d_i\ge\ell_i+(p_i-p_j)/3.                              \tag{19}
\]
More generally, without acyclicity let \(U_i=\bigcup_{j\in O_i\cap S}(O_j\setminus S)\). Then
\[
 p(F_i\setminus S)\ge p(U_i\setminus O_i)
 \ge p(U_i)-o_i+d_i
 \ge d_i-d_j+(p_i-p_j)/q\qquad(j\in O_i\cap S).
\]
The first inclusion is exactly the triangle exclusion. It allows taking the whole union before subtracting the outside exits of \(i\). For a transitive tournament with last vertex \(j\), the precise external estimate is
\[
 p(F_i\setminus S)\ge p(O_j)-p(O_i\setminus S)
 =d_i+(p_i-p_j)/q \quad(i\ne j).
\]
It holds for any cutoff. In general (19) has the same proof with \(q\) in its denominator. The last exit is what permits one to use the entire internal outgoing mass at once.

Take \(\alpha=9/20\). Equations (16) and (19) give
\[
 g_i-d_i\ge\alpha\ell_i+(1-\alpha)(B_i-d_i)_+-(p_j-p_i)_+/3 .\tag{20}
\]
If \(B_i\ge d_i\) take a convex combination, otherwise use (19) alone. A sink satisfies (20) without the final charge by \(g_i\ge\max(\ell_i,B_i)\).

For each \(j\) collect the charged vertices choosing it into \(C_j\). Put \(a=p(C_j),t=p_j,m=1/3-t\). The earlier-gap sum contains \(f(C_j)\) and \(a d_j\). Indeed each member of \(C_j\) misses every internal successor of \(j\) by the order and its last choice. These pairs are distinct across the charges, because the earlier endpoint determines the fiber and a successor of \(j\) cannot belong to \(C_j\).

Each member of \(C_j\) has outgoing mass there at most \(m\). In its topological order, the upper bound on the arc mass is the sum of left rectangles of \(\min(v,m)\) in reverse order, hence at most \(\int_0^a\min(v,m)\,dv\). It follows that
\(\sum_{C_j}p_i^2+2 f(C_j)\ge(a-m)_+^2\). Consequently
\[
 \begin{aligned}
 L_j&=\sum_{C_j}p_i(t-p_i)/3-\alpha f(C_j)\\
 &\le at/3-\tfrac\alpha2(a-m)_+^2
 \le mt/3+t^2/(18\alpha)\le t/9 .
 \end{aligned}
\]
Also \(L_j\le at/3\). At \(d_j=0\) the first bound is strictly covered by \((1-\alpha)tB_j\). At \(d_j=B_j\) the second is covered by \(\alpha a B_j\), since \(\alpha(8+5t)/39\ge t/3\) for \(0\le t\le1/3\). Interpolate, then use monotonicity above \(B_j\). Thus
\[
 L_j\le\alpha a d_j+(1-\alpha)t(B_j-d_j)_+ .
\]
Sum (20) with weights \(p_i\). No gap or vertex payment is used twice. A sink exists and has strict slack in this last comparison, including for an empty fiber. This proves the claim with no smaller-order assumption.

### Theorem 8 · PROVED · A source and a sink

Suppose \(S\) has a source hitting all others and a sink hit by all others. Every transitive tournament has this property. Then \(C(S)>0\) unconditionally for \(3\le q\le6\), and at **every** cutoff if \(P\ge1\).

Use scaled units as in §6, \(s=x(S)\). The singleton case follows from (16). Let the source and sink have distinct labels of weights \(x,t\) respectively. Then \(x\le s\le1+(1-1/q)x\). Let \(B\) now denote the mass of the open positive-length ball of radius \(h\) from the sink. The ball misses all of \(S\) and all external predecessors of \(S\), since each member reaches the sink in at most one step. Therefore
\[
 B\ge1+a-ct,\quad a=\sum_{i=1}^{h-1}u^i,\quad c=u^{h-1}/q,\qquad
 G_i\ge B-(1-x_i/q-d_i)\quad(i\in S).                        \tag{21}
\]
Here the ball denotes the reached vertices and the same symbol in inequalities denotes their mass. At three use Theorem 6. For four through six choose \(u=7/10,5/7,79/100\) respectively in Lemma 5. By orientation \(2e_x(S,S)\le s^2-\sum_S x_i^2\). Substitution of (21) in (15) followed by completing the square in \(t\) gives
\[
 q^2 C(S)\ge as-b s^2+D x^2,\qquad
 D=1/q+(h-1)/2,\quad b=(h-1)/2+c^2/(4D).
\]
The polynomial is concave in \(s\), positive at \(s=x\) since \(D>b\), and positive at \(s=1+ex\), \(e=1-1/q\). The exact three checks for the latter are \(D-be^2>0\) and \(e^2(a-2b)^2<4(D-be^2)(a-b)\), verified by rational substitution in the lab.

For the all-cutoff assertion suppose \(W\ge q\). When \(s\le1\) use (17). Otherwise the incoming cut mass is at most \(W-s-B\) by disjointness. The outgoing mass is \(s-\sum_S x_i^2/q-e_x(S,S)\). In (6) these give, with \(v=s-1\in[0,1]\),
\[
 \begin{aligned}
 q^2 C(S)&\ge Wv+B-\tfrac{q-1}2s^2+\tfrac{(q-1)h}{2q}\sum_S x_i^2\\
 &\ge B-(q-1)/2+v-v^2/[2(q-1)] .
 \end{aligned}
\]
Use \(x\ge qv/(q-1)\) in the second line. For \(4\le q\le10\) the choices
\(10^4u=7000,7071,7578,7937,8203,8408,8572\) in order satisfy Lemma 5 and \(1+a-c>(q-1)/2\). For \(q\ge11\), use \(u=2^{-2/(q-1)}\). AM–GM gives
\[
 B\ge \tfrac{q-2}2\,2^{2/(q-1)}-1/q
 > \tfrac{q-2}2+\tfrac{2(q-2)}{3(q-1)}-1/q\ge(q-1)/2.
\]
The strict step uses \(\log 2>2/3\) by integrating \(1/x\) on \([1,2]\) and using its midpoint. This finishes the proof.

**OPEN.** The hypothesis \(P\ge1\) in the last argument is consequential. It excludes the least strict case one needs for CH. No unrestricted acyclic conclusion at higher cutoffs, general cyclic cut theorem, or implication from (20) to the full nested form at three is used here.

## 8. PROVED · A cubic identity with a common exterior

### Theorem 9 · PROVED · Arbitrary localization and improved transport

Return to original \(p\)-units. For disjoint \(S,T\) with \(s=p(S)>0\), set
\[
 m_i'=p(O_i\cap S),\quad n_i'=p(I_i\cap S),\quad G_i'=p(F_i\cap S),
 \quad a_i=p_i+qm_i',\quad C_i=q\,p(F_i\setminus(S\cup T)),\quad V_i=q\,p(O_i\cap T).
\]
Write \(f=f(S)\), \(D=e(S,S)+f\) and let all arc sums in this subsection be internal. On \(i\to k\),
\[
 d_{ik}=C_i-V_i+V_k-a_i+a_k\ge0 .
\]
Indeed the exits of \(k\) outside \(S\cup T\) lie in the union of the exits and gaps of \(i\) there. Multiply this inclusion in mass by \(q\) and use the two row equations. This works for **any** common exterior \(T\).

Use the polynomial of [Turn 13, (28)](dag_turn13_trackB.md)
\[
 \mathcal R_S=2qsf-sD+\sum_{i\to k}p_i p_k(a_i-a_k).
\]
Expanding the repeated labels gives \((q-2)p_i p_k^2\) on an arc and \((2q-1)p_i p_k(p_i+p_k)\) on a gap. The coefficient of the product on a distinct triple is twice \(q\) times its gap count, minus three, plus twice \(q\) times the number of common tails, minus \(q\) times the number of directed two-paths. In order transitive, path with gap ends, fork out, fork in, single edge, independent, the six values are \(q-3,q-3,4q-3,2q-3,4q-3,6q-3\). A directed triangle gives \(-3q-3\). The lab enumerates all 27 labelled possibilities.

Collecting coefficients yields the identity
\[
 \begin{aligned}
 L(S,T)&=2qf+\sum_S p_i(C_i+V_i),\\
 s[L(S,T)-D]&=\mathcal R_S+\sum_{i\to k}p_i p_k d_{ik}\\
 &\quad+\sum_S p_i[C_i(s-m_i')+V_i(s+m_i'-n_i')].             \tag{22}
 \end{aligned}
\]
For \(T=\varnothing\), \(L(S,T)\) equals \(q\sum_S p_i g_i\), the positive part of the single cut. Moreover for any nonnegative internal arc weights \(t_{ik}\) with row sums \(r_i'\le p_i\) and column sums \(c_i'\le p_i+r_i'\),
\[
 L(S,T)\ge 2qf+\sum_{i\to k}t_{ik}(a_i-a_k).
\]
This follows by summing \(a_i-a_k\le C_i-V_i+V_k\). The baseline \(t_{ik}=p_i p_k/s\) gives \(D+\mathcal R_S/s\). On each arc with \(a_i>a_k\) add
\[
 \Delta t_{ik}=\frac{p_i p_k}{s}\frac{\min(s-m_i',s+m_k'-n_k')}{s}.
\]
The row increase is at most \(p_i(s-m_i')/s\), and the column increase at most \(p_k(s+m_k'-n_k')/s\), by summing the indicated end's factor and bounding the opposite mass by \(s\). These are the available slacks even before crediting increased rows. Define
\[
 B_S=D+\mathcal R_S/s+\sum_{a_i>a_k,\ i\to k}\Delta t_{ik}(a_i-a_k).
\]
The gain is strict whenever an internal arc has \(a_i>a_k\). Optimizing \(T\) one exterior vertex at a time gives
\[
 q\sum_S p_i g_i\ge B_S+q\sum_{k\notin S}p_k
            [p(F_k\cap S)-p(I_k\cap S)]_+.                    \tag{23}
\]
In particular the right side may be subtracted from the required \(qh e(S,S)\) to locate the remaining cut deficit. Its sign relative to that target is open.

**A second improvement.** If \(|S|>1\), put \(d=\min_S p_i\). The repeated terms imply
\(\mathcal R_S\ge(q-2)dD+2qd f\), and the last line of (22) is at least \(d(L(S,T)-2qf)\). Hence
\[
 L(S,T)\ge\frac{s+(q-2)d}{s-d}D .                             \tag{24}
\]
Use the maximum of this and \(B_S\) whenever convenient. For a singleton use zero.

### PROVED · Coalescence and the LP

At three take any selector \(\sigma(i)\in O_i\), with fibers \(S_j=\sigma^{-1}(j)\) and common exterior \(T_j=O_j\). Write \(E_0=\sum p_i p(F_i\setminus O_{\sigma(i)})\), \(U=\sum p_i p(O_i\cap O_{\sigma(i)})\), \(V_1=\|p-\sigma_*p\|^2/2\). Then \(\sum L(S_j,T_j)=3(E_0+U)\). Let \(B'_S\) be the maximum just described, zero for empty sets. Since \(3P(P-1)=3(E_0-U)-\sum D(S_j)+V_1\) by [Turn 13, (26)](dag_turn13_trackB.md),
\[
 6U\ge 3P(1-P)+V_1+\sum_j(B'_{S_j}-D(S_j)).                    \tag{25}
\]
Every nonsingleton fiber gives explicit positive surplus. One can take a selector minimizing each row's overlap, so the left side becomes \(6U_{\min}\), retaining the **same** selector on the right. This also bounds \(6H_{\rm LP}\) by the longest-selector inequality in Turn 13, (29). No minimization over incompatible fibers is needed.

### Theorem 10 · PROVED · A fourth vertex and the stationary law

Fix root \(i\), \(S=O_i\), \(s=o_i\), and write \(e_{ij}=p(F_i\setminus O_j)\) for \(j\in S\). Start with \(T=\{i\}\cup I_i\). Every \(V_j=0\) by triangle exclusion, and \(C_j=q p(F_j\cap F_i)\). Thus
\[
 q\sum_{j\in S}p_j e_{ij}
 =L(S,T)-2q f(S)+q\sum_{k\in F_i} p_k p(O_k\cap S).
\]
Adding any \(k\in F_i\) to \(T\) changes \(L\) by \(q p_k[p(I_k\cap S)-p(F_k\cap S)]\). Use precisely the negative changes, as in (23), to obtain the selector-free bound
\[
 q\sum_{j\in S}p_j e_{ij}\ge
 B'_S-2q f(S)+q\sum_{k\in F_i}p_k\max\{p(O_k\cap S),s-2p(I_k\cap S)\}
 =:\mathcal B_i.                                            \tag{26}
\]
The maximum follows by partitioning \(S\) into exits, predecessors and gaps of \(k\). The fourth vertex selects the out-neighborhood. The remaining coefficients use only that neighborhood, its internal triples and incidence to the root gaps.

At three use the jump kernel \(A_{ij}p_j/o_i\) and
\(J_o=\sum_{i\to j}\pi_i p_j(o_j/o_i-1)\ge0\).
Indeed its logarithmic correction vanishes by the equal marginals of \(\pi_i p_j\) on arcs, and \(t-1\ge\log t\). For each arc,
\(m_i=e_{ij}-p(O_i\cap O_j)+o_j-o_i\). Averaging gives [Turn 11, (10)](dag_turn11_trackB.md), now with the lower bound
\[
 \boxed{\quad M\ge J_o+\sum_i\frac{\pi_i}{3o_i}
     [\mathcal B_i-3e(O_i,O_i)] .\quad}                         \tag{27}
\]

**PROVED · A further row estimate.** In the original choice \(T=\{i\}\cup I_i\), all the \(V_j\) vanish. Thus the transport argument following (22) needs no column constraints here. In each row take a largest positive drop, or zero if none. Define
\[
 \mathcal D_i=\sum_{j\in S}p_j\left[a_j-\min_{k\in\{j\}\cup(O_j\cap S)}a_k\right]
                 +q\sum_{k\in F_i}p_k p(O_k\cap S).
\]
The arc residual gives \(C_j\ge a_j-a_k\), so (27) holds with \(\max(\mathcal B_i,\mathcal D_i)\) in place of \(\mathcal B_i\). On every tight interval on \(3d+1\) labels of steps 1 through \(d\), the improved bound is exact. With the root at zero and common atom \(p=1/(3d+1)\), the set \(S=\{1,\ldots,d\}\) is transitive, \(a_j=p+3(d-j)p\), and \(C_j=3(d-j)p\), since the root gaps are \(d+1,\ldots,2d\). The last successor realizes the whole drop, including the zero at the last row.

**PROVED · Finite comparison.** The two lower bounds below are (27) and its row refinement. All entries are floors at scale \(10^{12}\). The last column uses (25) with the row-minimum selector, breaking ties by least label.

| graph | \(M\) | (27) | refined | \(U_{\min}\) | surplus in (25) |
|---|---:|---:|---:|---:|---:|
|base10|111355509163|65584296417|65742724596|0|18270413731|
|Mirror14|28073802233|10173033715|18921290034|10014858386|44162907059|
|Best14|26964181795|−3051857141|15311360080|0|0|
|\(S_5\)|559398496240|559398496240|559398496240|0|2963265306122|

**BARRIER / KILLED · Nonnegativity of the lower bound.** On \(C_7^{1,2}[C_4^7]\) the original and refined lower bounds are \(-97/5103\) and \(-1/252\), with \(M=0\). On the threefold lexicographic power of \(C_4\) the refined value is \(-1/64\) at \(M=0\). Even the positive-excess control `nested` has refined lower bound strictly below zero while \(M>0\).

**OPEN.** This does not refute \(M\ge0\). It identifies a loss in (22) when the exact residuals are discarded. Neither (25) nor (26) supplies a matching upper estimate for \(U_{\min}\) on a hypothetical strict minimum.

## 9. PROVED · Exact lab scope

Run in this directory with

```bash
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn15_trackB_lab.py
```

Use `--certificates` for the recorded matrices and additional rational data. Use `--steps 0` for just the deterministic constructions and identities. The script imports only the permitted control module from this project. It independently materializes a 20-vertex irregular lift of a four-cycle and compares both full mass matrices, the coupling, the two laws, the heights, the transition action and the scalar tests to the four-type calculation. It uses single-threaded small matrices and no remote jobs.

**Continuous search.** The common search has 36 starting points. Four are based on base10, Mirror14, Best14 and the five-pair crown. Two use the partial ten- and eleven-type matrices from Turn 13. Eight use the connected and split backward transports at cutoffs three through six. The remaining 22 start at a cycle at each order 6 through 16, for three and four, adding legal arcs in seeded random order to saturation. Every missing ordered pair is rechecked. The starting densities mix back toward the cycle as needed for positivity. Each of the 22 supports is saturated. The partial finite realizations admit additional arcs.

The six objectives are mass-normalized bottom eigenvalues of (3), a free-quadratic price value, sharp A3 margin, A1 margin and stationary sign. A seventh at three minimizes the third-power row minimum. Scores use positive scaling by the absolute excess clipped to \([10^{-8},1]\), and fixed positive factors have no effect. For (4) the initial prices are squared entries of the mass-unscaled bottom vector of \(L\). Four price evaluations with multiplicative gradient updates screen proposals. Per starting point and objective, 80 rounds propose 12 density moves each. Single-coordinate moves use the Sherman–Morrison inverse denominator and positivity bounds, with additional multi-entry random moves every third round. An annealed acceptance rule keeps a separate best record. All 234 selected matrices are rounded by (5) at \(N=1+q10^{20}\), then checked independently. This gives 224,640 numerical proposals. These are labelled search records, with no claim of distinctness or optimality.

**Certificates.** Every reported matrix is checked for integer congruences, degree bounds, strong support, all forbidden lengths, exact positive solves and both margins of \(U\). A positive vector \(v\) with \(Zv>0\) certifies a symmetric matrix with nonpositive off-diagonals by positive diagonal scaling and strict diagonal dominance. For \(Z=N_z\) the same witness gives A1 by the strict Perron comparison. A negative symmetric sign uses a rational vector with negative quadratic evaluation. The stationary vector and the harmonic extension are solved rationally. All displayed floors use integer division, including negative values.

For (4) take positive rational prices and let \(t=(a_i-b_j)/(a_i+b_j)\). The derivatives of the edge fraction are \(t-t^2/2,-t-t^2/2\). Add the linear potentials to the corresponding edge sums. If every resulting coordinate is nonnegative, the tangent plane through the origin certifies the inequality everywhere by convexity and homogeneity. A negative dot product with the prices is a failing witness. Numerical iterations propose the prices, and integer rounding and rational tests decide both signs.

**Finite outcomes.** All 234 selected points passed strict A2, A1, sharp A3 and \(M\), and 98 had a nonempty low boundary with strictly positive scalar energy. All 126 records at three had strictly positive minimum \(R^3m\). All 234 were also checked for both two-sided signs. Exactly 25 failed the exact sign, all from the split starts. Those 25 and six additional \(S_5\) records failed the free quadratic sign.

**PROVED · Additional targeted searches.** The large-mass construction in §3 is outside those 234 records. Three further A2 searches start at the 13-type example and at the \(q=6,7\) instances of (8) with the displayed perturbation. They use the same 80 rounds and 12 proposals per round. After rounding the selected matrices, the lab evaluates integer vectors obtained by taking the absolute bottom eigenvector in mass normalization, dividing by \(\sqrt w\) entrywise and rounding at scale \(10^{24}\). The exact floors of \(10^{12}v^THv/(v^TD_wv)\) are \(-127013406797,-1105954643662,-924549322098\), respectively. These are certified negative values. No optimality of the vectors or density choices is asserted.

**Exact cut sweep.** In each row below the first column minimizes \(qC(S)\) over nonempty type sets, since the lab divides \(H\) by \(q\). The other columns minimize (7) with empty sets allowed. Values are floors at scale \(10^{12}\). The last two rows use the actual partial incidences of Turn 13, §2.

| input | one-sided | exact two-sided | free two-sided |
|---|---:|---:|---:|
|base10|5333644457|0|0|
|Mirror14|13187022612|0|0|
|Best14|4456043908|0|0|
|\(S_5\)|39183673469|0|−57142857143|
|ten types at three|750077191|0|0|
|eleven types at four|2170111635|0|0|

The lab also checks the interpolation plan in §5 and the labelled triple coefficients through cutoff 40, the wrap ratio at depth 100 for seven cutoffs, and the rational constants of §§6–7. The limiting and all-cutoff arguments are mathematical proofs. No Lean formalization or exhaustive continuous optimization is claimed.

**OPEN · Remaining distinction.** At three the acyclic theorem forces a negative single cut to contain a directed cycle. At five and above no argument from single cuts alone can prove full A2 on this class. For the two-sided forms even equal-set cuts and a bounded increase of the excess coefficient fail. The stationary and scalar targets remain separate exact questions.
