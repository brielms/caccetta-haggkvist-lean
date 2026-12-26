# Two equitable cells, bipartite girth and the first three colors

**Directed Algebraic and Topological Graph Theory · Pillar 71**

## Abstract

The independent two-cell obstruction in [Pillar 60, §9, question 2](../astra_datg60_grand_50pillar_synthesis_and_allq_strike3/report.md) is impossible. On sinkless bipartite graphs the exact maximum game value is \((q+1)/(2\lfloor q/2\rfloor+2)\). We give all equality cases, the sharp product of the two minimum outdegree densities, and a quantitative loss for distinct rows. The proof uses Ning's stationary odd-walk argument.

We also prove the weighted bound for **all finite two-orbit actions**, allowing arbitrary internal relations. A product-set lemma derived from DeVos's classification extracts a one-sided periodic subset with two simultaneous size guarantees. The equality quotients when both cross entries exceed one have an explicit parametrization.

For three colors we give a path reduction, two exact tests for a genuine three-way obstruction and cofactor restrictions at a lexicographic minimum. Prime examples distinguish knowledge of the value from knowledge of the girth. At any prescribed order residue, universal closure of symmetric two-color games on strong prime irregular graphs is equivalent to the regular directed girth conjecture at the same cutoff. The equivalence extends to \(k\) stable colors whenever \(2\le k\le q-1\). The general problem with internal edges remains open.

## 1. The game on colors

Fix any integer \(q\ge2\). Graphs under investigation are finite, nonempty, simple and have no positive closed directed walk of length at most \(q\). Write \(D\in\mathrm{QFree}(q)\). Taking a shortest closed subwalk gives the equivalent cycle condition. In particular there are no loops or opposite arcs. Auxiliary relations, formal matrices and negative controls are identified explicitly. Put
\[
 h=\lfloor q/2\rfloor+1,\quad g=q+1,\quad A_{xy}=[x\to y],\quad
 M=I+qA,\qquad N=M-\mathbf1\mathbf1^\top .                       \tag{1}
\]
Let \(O(x),I(x)\) be the open successor and predecessor sets. For a matrix \(Q\) use finite minimax with probability simplices,
\[
 v(Q)=\max_{z\in\Delta}\min_i (Qz)_i
     =\min_{p\in\Delta}\max_j (p^\top Q)_j,\qquad v_q(D)=v(M).
 \tag{2}
\]
A graph passes when \(v_q\le1\), is tight at equality, and fails when \(v_q>1\). Uniform column play on a passing graph gives \(1+q\delta^+\le |V|\). On a graph regular of in- and outdegree \(d_0\), uniform play on both sides gives \(v_q=(1+qd_0)/|V|\).

In an equitable partition each vertex of cell \(i\) has \(B_{ij}\) exits into \(j\), and each vertex of \(j\) has a constant number of entrances from \(i\). With cell sizes \(m_i\), column \(m=(m_i)_i\) and \(D_m=\operatorname{diag}(m_i)\), put
\[
 B^{\rm rev}_{ji}=m_i B_{ij}/m_j,\quad S=I+qB,\quad
 Q=S D_m^{-1},\quad H=Q-\mathbf1\mathbf1^\top,\quad
 R=H D_m=S-\mathbf1m^\top .                                    \tag{3}
\]
Then \(v_q(D)=v(Q)\). Indeed, the mean score in cell \(i\) for a law of cell masses \(z\) is \((Qz)_i\) by the incoming counts. Making the law uniform inside each cell realizes these means everywhere. This proves both inequalities, also on any union of cells. Stable directed 1-WL starts with one color and refines by the old color and separate incoming and outgoing color multisets. Its partition is equitable. This is the exact recovery of [Pillar 35, Theorem 5](../astra_datg35_directed_model_theory_twin_width_wl_ultraproducts_allq/report.md).

Call \(i\to j\) **heavy** when \(i\ne j,\ H_{ij}>0\). Write \(D_i=-H_{ii}\). For two cells use sizes \(m,l\), internal degrees \(r,s\), cross degrees \(a,b\), in that order. In Pillar 60's notation
\[
 d=m-1-qr,\quad f=l-1-qs,\quad X=qa-l,\quad Y=qb-m,\quad
 R=\begin{pmatrix}-d&X\\Y&-f\end{pmatrix},\quad K=XY-df .        \tag{4}
\]
With \(d,f\ge0\), failure is equivalent to \(X,Y>0,\ K>0\). Indeed the strict inequalities on per-vertex weights are \(Xz_2'>dz_1'\), \(Yz_1'>fz_2'\). They require positive weights and give a nonempty interval for their ratio precisely as claimed, including a zero deficit. Still assuming nonnegative deficits, with both entries heavy equality means \(K=0\) by the weak inequalities. For arbitrary signs evaluate the smaller of the two affine scores at \((t,1-t)\) at both endpoints and any isolated intersection in the unit interval. The maximum over these candidates is exact by piecewise linearity.

## 2. Bipartite girth and the diagonal score

### 2.1. Sharp densities and local loss

Use nonempty independent shores \(U,V\) with positive probability laws \(\lambda_U,\lambda_V\), measuring each set with its own shore's law. Put
\[
 \alpha=\min_{x\in U}\lambda_V(O(x)),\qquad
 \beta=\min_{y\in V}\lambda_U(O(y)).                             \tag{5}
\]
For uniform laws these are \(a/l,b/m\) using **minimum** degrees.

**Theorem 2.1.** Suppose both minima are positive. Then
\[
 h(\alpha+\beta)\le2,\qquad \alpha\beta\le h^{-2}.               \tag{6}
\]
The product bound also holds with a zero minimum. For \(h\ge3\), sum equality forces a directed \(2h\)-cycle of independent classes with complete joins to the next class and no other arcs. Each class has probability \(1/h\) in its shore. These are exactly the product maximizers. For \(h=2\), sum equality means a complete bipartite orientation with constant outgoing mass on each shore. Product equality additionally requires both masses \(1/2\).

For an equitable cross graph with positive cross degrees, uniform laws and \(h\ge3\), let \(c_x\) be the largest multiplicity of one outgoing set among the vertices of \(O(x)\). Then
\[
 2-h(\alpha+\beta)\ge
 \frac{1}{m}\mathbb E_{x\in U}(1-c_x/a)
 +\frac{1}{l}\mathbb E_{y\in V}(1-c_y/b).                       \tag{7}
\]
The theorem also applies after discarding all internal edges.

The unweighted sum and balanced extremizers are [Bo Ning, Theorems 1.5 and 1.8](https://www.researchgate.net/publication/413762427_Bipartite_analogs_of_the_Caccetta-Haggkvist_conjecture). We use [U6, §2](../astra_u6_sovereign_datg_field_and_full_ch_synthesis/report.md), retaining a local loss and treating equality in the sum. A different route to the open out-mass bound is [Ai, Gutin, Hao and Liu, Theorem 1.5](https://arxiv.org/pdf/2612.37087#page=2). We do not need that result.

**Proof.** Set \(\eta_V=\alpha,\eta_U=\beta\). Normalize the target probabilities on each outgoing set to obtain a stochastic matrix \(P\) with \(P_{xy}\le\lambda(y)/\eta_{S(y)}\), where \(S(y)\) is the shore of \(y\). Double a stationary probability to obtain \(\mu\) of mass one on each shore. Existence follows by a subsequential limit of Cesàro means of iterated laws, whose differences under one transition tend to zero. Each step swaps shores.

Let \(R_j(x)\) consist of the endpoints of walks of odd lengths from 1 through \(2j-1\). Write
\[
 F_j^U=\sum_{x\in U}\mu_x\mu(R_j(x)),\qquad
 b_V=\eta_V\sum_{y\in V}\mu_y^2/\lambda(y),                     \tag{8}
\]
and exchange shores for the other quantities. Stationarity and the cap give \(F_1^U\ge b_V\) by replacing each arc indicator by \(\eta_V P_{xy}/\lambda(y)\). Also \(b_V\ge\eta_V\) by Cauchy–Schwarz. For \(x,z\in U,\ 1\le j<h\),
\[
 P_z(R_{j+1}(x))\ge
 \sum_{y:\,z\in R_j(y)}P_{xy}
 +\sum_{y\in V}\frac{\eta_V P_{xy}P_{zy}}{\lambda(y)} .          \tag{9}
\]
If the first sum is positive then a walk from \(x\) to \(z\) of length at most \(2j\) places every exit from \(z\) in the left set. The two sums have disjoint positive terms by exclusion of returns of length at most \(2j\), and the cap on \(P_{zy}\) gives an upper bound of one. Otherwise the second sum is at most \(P_z(O(x))\) by the cap on \(P_{xy}\). Average against \(\mu_x\mu_z\) to get \(F_{j+1}^U\ge F_j^V+b_V\). Thus
\[
 2\ge F_h^U+F_h^V\ge h(b_U+b_V)\ge h(\alpha+\beta).             \tag{10}
\]
Odd reach stays on the other shore. The product follows by the arithmetic-geometric mean inequality.

Equality forces \(\mu=\lambda\) on each shore and equality in the first-step caps on every arc, so every row has its prescribed minimum mass. Each vertex has a predecessor. When \(h=2\), integrate orientation over \(U\times V\) to obtain the stated equivalence. For \(h\ge3\), equality in (9) at \(j=1\) for \(x\to y\to z\) gives \(O(x)\subseteq I(z)\cup O(z)\). If \(y,y'\in O(x)\) have different rows, equal target masses supply \(z\in O(y)\setminus O(y')\) and \(z'\in O(y')\setminus O(y)\). The inclusion gives \(z\to y'\), \(z'\to y\), a forbidden four-cycle. Thus all successors of any fixed vertex belong to a single class of identical rows. The class graph has outdegree one and positive indegrees, so consists of cycles. All joins along them are complete since every head has a predecessor and its class has just one preceding class. Each cycle needs at least \(h\) classes per shore, giving \(\alpha,\beta\le1/h\), hence equality, a single cycle and the indicated masses. The examples attain the bounds.

For (7) the uniform shore probabilities are stationary by equitability. For each \(z\in O^2(x)\) the slack in (9) at \(j=1\) is the fraction of \(O(x)\) adjacent to \(z\) in neither direction. Any two successors adjacent to every such \(z\) have identical rows by the four-cycle argument. Hence at least \(a-c_x\) missing incidences contribute to the sum over \(z\), and the mean slack is at least \((1-c_x/a)/m\). Use the other shore as well. Both slacks survive in (10). \(\square\)

Thus the exact maximum product is \(1/h^2\) over varying orders, attained by the cycle. For **average** densities the answer instead is \(1/4\) by orientation, attained acyclically by placing half of one shore first, the other shore next and the remaining half last, orienting every cross pair forward. Fixed sizes may preclude the equality structures.

### 2.2. Restoring the diagonal

**Theorem 2.2 (cyclic layers).** Suppose all arcs advance one layer in a cyclic partition into \(b\ge2\) nonempty layers. Put \(t=\lfloor q/b\rfloor+1,\ G=bt\). If the graph has no sink then
\[
                 v_q(D)\le(q+1)/G.                              \tag{11}
\]
Equality holds precisely when there is a terminal directed \(G\)-cycle with every outside vertex sending to at least two of its vertices. In particular the only strong extremizer is the cycle. For bipartite graphs take \(b=2\). With sinks allowed the exact maximum over bipartite graphs is one. A graph with a sink attains one exactly when some sink receives from every other vertex.

**Proof.** Suppose a nonnegative measure \(\nu\) gives every open row mass at least \(d_0>0\). For two layers at forward distances \(j,b-j\), use all reaches of those exact lengths as the two cross relations. Every row reaches mass at least \(d_0\) by taking a path up to the last step and all choices there. A return in \(2i\) cross steps lifts to a return in \(ib\) steps, excluded for \(1\le i<t\). For layer masses \(a_1,a_2\), (6) gives \(td_0(1/a_1+1/a_2)\le2\), hence \(a_1+a_2\ge2td_0\). Drop zero-mass endpoints before applying (6), retaining the already formed reach relation. Each layer has positive mass by the last-step bound. When \(t=1\) use \(a_i\ge d_0\). Summing over all pairs gives \(\nu(V)\ge Gd_0\).

For a column law \(w\) of minimum score \(c\), choose any \(f(x)\in O(x)\). The measure \(qw+f_*w\) has mass \(q+1\) and gives every open row at least \(c\). This proves (11). A stronger version with \(u=c/(q+1)\) is
\[
 Gu\le 1-(1-1/q)\sum_x(w_x-u)_+ .                              \tag{12}
\]
Indeed truncate \(w\) above \(u\). Every row hitting a truncated atom now sees at least \(u\). Each other row has deficit at most \((w_x-u)_+/q\), which can be sent to \(f(x)\). Apply the open bound to the repaired measure, with the zero case immediate.

At equality in (11), (12) gives \(w_x\le1/G\) and \(w(O(x))\ge1/G\). By minimax for \(A\) there is a row law \(p\) with \(p(I(y))\le1/G\). Pairing gives \(w(O(x))=1/G\) on \(\operatorname{supp}p\), hence \(w_x=1/G\) there by the original scores. Also \(p(I(x))=1/G\) at every such \(x\) since \(w_x>0\). Thus every vertex of that support has a predecessor in it. A cycle there needs at least \(G\) vertices by the grading and girth. It exhausts \(w\), which is uniform on it. A chord would make a shorter cycle. Each outside vertex must hit at least two cycle vertices by its score. If \(c_i\to z\) leaves the cycle, girth at least \(G\) allows only \(c_{i+1},c_{i+2}\) as return targets of \(z\), and the grading permits only the second. This proves terminality. Conversely uniform cycle play suffices. A sink bounds the score by its own mass, so equality at one forces all mass there and exactly the stated entrances. A singleton realizes one. \(\square\)

One can sharpen (11) using the actual girth \(g_0\) of a sinkless layered graph. It is a multiple of \(b\). Apply the open-mass argument with cutoff \(g_0-1\), so its multiplier is \(g_0\), and keep the original coefficient \(q\) in the repair of \(w\). This gives \(v_q\le(q+1)/g_0\) with the same equality description using \(g_0\) in place of \(G\). The cycle of length \(g_0\) attains it.

This recovers the strong bipartite equality statement of [Pillar 55, §7.4](../astra_datg55_directed_kernels_quasikernels_grundy_games_allq/report.md). In particular every bipartite graph passes at every residue. On the \(2h\)-cycle both densities are \(1/h\), so both cross entries can exceed one whenever \(q>h\).

### 2.3. Exclusion of the proposed arithmetic

Put \(m=cu,l=ct_0\) with \(\gcd(u,t_0)=1\). Integrality of incoming counts gives \(a=t_0 A_0,\ b=u B_0\). For positive degrees (6) forces
\[
        h(A_0+B_0)\le2c,\qquad
        c(A_0+B_0)\ge2h A_0B_0\ge(q+1)A_0B_0.                 \tag{13}
\]
In (P9) of Pillar 60, \(0<c-q A_0B_0/(A_0+B_0)<1/2\). But (13) puts the difference at least \(A_0B_0/(A_0+B_0)\ge1/2\). This excludes the entire proposed region, including its polynomial family, before any antichain, diameter or minimality assumptions. In the question's numerical example with sizes five and degrees two and three, the two affine scores intersect at first-cell mass \(5/13\), giving value \(53/65\).

For cross matrices \(P:U\times V,\ T:V\times U\) in tail-row notation, \(PT\) has both sums \(ab\) in the equitable case. The column sum follows by multiplying the incoming counts \(ma/l,lb/m\). Its powers count alternating walks, so freeness on this subgraph is equivalent to
\[
 \operatorname{tr}((PT)^j)=0\qquad(1\le j<h).                  \tag{14}
\]
Nonnegativity makes the first trace equivalent to \(P\circ T^\top=0\). For \(ab>0\) the normalized product \(PT/(ab)\) has at least \(h\) distinct nonzero eigenvalues. Otherwise the first \(s<h\) vanishing moments of its \(s\) distinct nonzero eigenvalues give an invertible Vandermonde system on their multiplicities after factoring out each eigenvalue. The eigenvalue one precludes the empty list. The cycle attains this spectral bound. The support count (9) also uses the intermediate vertices. Undirected even-cycle estimates cannot rule out the large complete rectangles of the extremal blow-ups.

## 3. A product lemma for arbitrary finite groups

A subset is right periodic by \(L\) if \(PL=P\), and left periodic if \(LP=P\). The next result gives the two numerical requirements of [Pillar 39, (7)](../astra_datg39_directed_nonabelian_harmonic_analysis_uncertainty_allq/report.md) without a prescribed period. Section 4 removes its additional invariance requirement.

**Theorem 3.1.** Let \(X,Y\) be nonempty subsets of a finite group \(\mathcal G\), of sizes \(x,y\), with \(XY\ne\mathcal G\). For any \(0\le R_0<\min(x,y)\) there are \(L\le\mathcal G\) of order \(s\) and a nonempty \(P\subseteq XY\), periodic by \(L\) on at least one side, such that
\[
 |P|=ps,\qquad (p+1)s\ge x+y,\qquad
                   p\ge2\lfloor R_0/s\rfloor+1 .              \tag{15}
\]
The last inequality is important when \(x,y\) both barely exceed a multiple of \(s\). The sum bound alone can then allow an even count one unit too small.

**Structural input.** We invoke the finite case of [Matt DeVos, *The Structure of Critical Product Sets*, Theorem 2.3](https://arxiv.org/pdf/1301.0096#page=24), including the definitions in §§1.5 and 2, the shared edge description in [Lemma 13.8](https://arxiv.org/pdf/1301.0096#page=129) and the type descriptions in the [proof of Theorem 14.5](https://arxiv.org/pdf/1301.0096#page=142). This is the deep external input to the two-orbit result. We spell out the deductions from the classification, including its dihedral alternatives. No general assertion that a small noncommutative product is itself periodic is used.

**Proof.** If \(|XY|\ge x+y-1\), use \(L=\{1\}\) and \(P=XY\). Otherwise put \(Z=\mathcal G\setminus(XY)^{-1}\) and enlarge \(X,Y\) maximally while preserving \(XY\). It suffices to prove the bounds for the enlarged sizes. Now \((X,Y,Z)\) is a maximal triple of nonempty sets avoiding \(1\) in \(XYZ\). Maximality means each consecutive product is the complement of the inverse of the remaining set, by cyclic rotation. The deficiency is
\[
 \delta=x+y+|Z|-|\mathcal G|=x+y-|XY|>0.                        \tag{16}
\]
We argue by induction on group order for any ordered consecutive pair. This formulation is invariant under rotations of the triple, reversal with inversion, and translations of the form \((uXv^{-1},vYw^{-1},wZu^{-1})\). Indeed the relevant product is translated or inverted, and periodicity transfers by conjugation, with sides exchanged if necessary. These are the similarities in the classification.

Two observations will organize the proof.

* If the product is one-sided periodic of order \(s\ge\delta\) and one factor has size divisible by \(s\), use the whole product. Writing \(m_0=\lfloor R_0/s\rfloor\), one size is at least \((m_0+1)s\) and the other exceeds \(m_0s\). Equation (16) gives \(|XY|>2m_0s\).
* Suppose the sizes are \(is+x_0,js+y_0\), with \(0<x_0,y_0<s,\ x_0+y_0\le s\), and the product contains a portion periodic of order \(s\) and of size \((i+j)s\). Here \(i,j\ge m_0\). Unless they are both \(m_0\), that portion suffices. If both are \(m_0\), suppose the portion is bi-invariant by a subgroup of order \(s\) in normalized coordinates, and the remaining product is the product of the two residual sets inside that subgroup. Apply induction there at \(R_0-m_0s\). Adjoining the full portion to the resulting subset adds \(2m_0s/s'\) to the count at the smaller period \(s'\mid s\), exactly the increment required in (15). The sum bound adds \(2m_0s\). This argument also works when the remaining product is translated, provided the full portion admits the transported period. In the applications one can normalize the three partial cosets simultaneously.

**Pure and exceptional cases.** In a pure beat one side is a subgroup of order \(s\) and the other sides are unions of cosets with the corresponding shared period. The deficiency is \(s\). For the product complementary to the subgroup use its complement, which is bi-invariant. In a pure cyclic chord all sides are periodic by a normal subgroup of order \(\delta\). In a pure dihedral chord the lifted reflection stabilizers at the three interfaces have order twice that of the normal subgroup, equal to \(\delta\) by the dihedral progression formula. Thus the first observation applies in each case.

For Theorem 2.3(3a–d) the three interface stabilizers have orders at least \(\delta\). At an outer interface the product has that period and the adjacent factor has size divisible by its order. For (a–c) the assertion follows from the stated size identities. For (d) the seven rows have respective normalized deficiencies
\[
 1/12,\ 1/60,\ 1/60,\ 1/60,\ 1/30,\ 1/30,\ 1/30 ,
\]
obtained by summing the three side fractions and subtracting one. Each is at most the reciprocal of the largest interface index in its row. This again gives the first observation.

**Impure beats and cyclic chords.** In an impure beat, in suitable coordinates one side is contained in a proper subgroup \(L\). Each other side consists of full cosets off \(L\) and one nonempty partial coset inside \(L\). The three portions in \(L\) form a maximal triple of the same deficiency there. If \(X\subset L\) and \(Y\) has \(j>0\) full cosets outside, these are invariant under left multiplication by \(L\) and lie in \(XY\). Since \(x+|Y\cap L|\le s=|L|\) by the nonempty third portion and \(R_0<x\le s\), take those \(j\) cosets. With none, recurse entirely inside \(L\). Invert and reverse for \(Y\) distinguished. When \(Z\subset L\), the product contains all of \(\mathcal G\setminus L\), with the remaining part \((X\cap L)(Y\cap L)\). In an impure cyclic chord the full portions off the proper normal subgroup are bi-invariant and there is again one partial coset per side giving a maximal triple of the same deficiency. In both situations the number of full cosets in the product is \(i+j\) by subtraction in (16), and \(x_0+y_0\le s\) follows by avoiding the inverse of one element of the residual third set. Apply the second observation.

**Impure dihedral chords.** Here the outer normal subgroup \(L\) has order \(s\). Each of the three sets has four end cosets and an even number of full cosets away from them, since the dihedral progressions have even size. At the ends, after translating the cosets into \(L\), the labels lie on the directed sides of a \(2\)-by-\(2\)-by-\(2\) octahedron. The three vertex pairs are denoted \(U,V,W\), and the sides \(A,B,C\) go cyclically from \(U\) to \(V\) to \(W\) to \(U\). A triangle's product avoids the identity. The sum of the twelve label sizes is \(6s+\delta\) by the prechord count. A partial label (proper and nonempty) must lie on a triangle of partial labels. Otherwise either it can be filled freely, contradicting maximality, or a triangle with three nonempty labels has a full label, which is impossible.

In type 0 all labels are empty or full and \(\delta=s\) as in DeVos, Theorem 14.5, proof of part 3 of the claim. Use the first observation. In type 1 the only partial labels lie on one triangle, giving a maximal triple of the same deficiency in \(L\). All remaining portions are bi-invariant, so the second observation applies just as for cyclic chords.

In type 2 the partial triangles share one edge. Denote its label on \(U_1V_1\) by \(A_0\), the others by \(B_i,C_i\) on \(V_1W_i,W_iU_1\), \(i=1,2\). These five partial labels exhaust the partial edges. We record the subgroup information in the classification explicitly. After translating at the shared vertices one has the following two alternatives.

1. In type 2B, \(A_0=K_1\cap K_2\), and \((K_i,B_i,C_i)\) are pure beats in \(L\) with \(K_i B_i=B_i,\ C_iK_i=C_i\).
2. In type 2A, \(A_0\subset K\le K'<L\). The triple \((A_0,B_1,C_1)\) is an impure beat with \(A_0\) the confined side relative to \(K\), and \((K',B_2,C_2)\) is a pure beat with \(K' B_2=B_2,\ C_2K'=C_2\). The choice of the confined side here is the one given by the construction in Lemma 13.8, using the minimal coset containing the shared label. In the first beat the two exceptional cosets can be aligned by translation at \(W_1\).

A period common to the two \(B_i\) on the left transports to the same conjugate on the original two cosets. Indeed the two translated labels have form \(v(B\cap E_i)w_i^{-1}\) with the same \(v\). For the \(C_i\) the common multiplier is on the right, by \(w_i(C\cap F_i)u^{-1}\) with the same \(u\). All full \(L\)-cosets admit these periods by normality. This explains why no two-sided period of the partial pieces is needed.

In type 2B put \(k=|K_1\cap K_2|\). Each of the two pure pairs has total size \(s\). The deficiency is \(k\) by the type 2B formula, and all three set sizes are multiples of \(k\). The preceding transport makes every side one-sided periodic of order \(k\), so the first observation applies to the complement of the inverse of any side.

In type 2A write \(k=|K|\). The residual triple inside \(K\) has deficiency \(\delta\). The full parts of \(B_1,C_1\) have sizes summing to \(s-k\), and \(|B_2|+|C_2|=s\). Thus the five partial labels total \(2s+\delta\). Exactly four of the other seven labels are full. Each side contributes an even number of these four. To see this, if \(U_1V_2\) is full then both \(V_2W_i\) are empty, and if \(U_2V_1\) is full then both \(W_iU_2\) are empty. Both premises together leave too few full edges. With exactly one, \(U_2V_2\) and the two remaining spokes must be full. With neither, a full \(U_2V_2\) would allow at most one spoke per \(W_i\), so all four spokes and no other edges are full.

Now count full portions in units of \(k\), leaving one proper nonempty residual piece per side. The full portion of \(A\) is an even multiple of \(s\). Those of \(B,C\) are even multiples of \(s\) plus respective extras strictly between 0 and \(2s\), since \(B_2,C_2\) are proper nonempty. These extras sum to \(2s-k\), an odd multiple of \(k\). Hence the three full counts are pairwise different. For any consecutive pair the complement of the inverse of the third side, outside its one residual coset, is periodic on one side of order \(k\) by the common endpoint argument. Its size is \((i+j)k\) by the common deficiency of the residual and original triples. The two residual sizes sum to at most \(k\). Since \(i\ne j\), the second observation needs no recursion. This finishes the classification and the proof. \(\square\)

## 4. Two orbits without commutativity

**Theorem 4.1.** If a finite group acts by automorphisms with two orbits, \(v_q(D)\le1\). In the doubly heavy case put \(u=Q_{12}-1,\ v=Q_{21}-1\). Then
\[
                 D_i\ge (u+v)/2\qquad(i=1,2).                 \tag{17}
\]
Equality of the game at one in this regime occurs exactly for the following quotient data. The cutoff is odd, \(q=2r_0+1\), and there are integers \(j,k_1,k_2\ge0\) with
\[
 c_i=1+qk_i,\quad m_i=(qj+r_0+1)c_i,\quad
 B_{ii}=jc_i+k_i,\qquad B_{ij'}=(j+1)c_{j'}\quad(i\ne j').      \tag{18}
\]
All these data occur.

**A counting fact.** For finite subsets \(U,V\) of a finite group containing the identity with \(U\cap V^{-1}=\{1\}\), one has \(|UV|\ge |U|+|V|-1\). Here is a proof. In the reflexive relation \(\Gamma(x)=xV\), minimize \(|\Gamma Z|-|Z|\) on sets containing \(x\) but no other predecessor of \(x\). The intersection \(K_x\) of the minimizers is a minimizer by submodularity, since images preserve unions and the image of an intersection lies in both images. Translations make the sizes of all \(K_x\) equal. If \(y\ne x\) lies in \(K_x\cap\Gamma(x)\) then \(x\notin K_y\). If \(x\notin\Gamma K_y\), the union of the kernels is feasible at \(x\) and the intersection at \(y\). Submodularity forces equality at both, hence \(K_y\subset K_x\), impossible by equal sizes and \(x\notin K_y\). Thus each saved exit \(x\to y\) charges \(x\in\Gamma K_y\setminus K_y\), outside \(\Gamma(y)\) since \(y\in K_x\). At each root these incoming charges are distinct and disjoint from its unsaved exits. Summing shows the common minimum is at least \(|V|-1\). Use \(U\) at the identity. Consequently if both sets contain a subgroup \(L\) and \(U\cap V^{-1}=L\), removing \(L\setminus\{1\}\) from \(U\) gives
\[
                    |UV|\ge |U|+|V|-|L|.                       \tag{19}
\]

**Proof of Theorem 4.1.** Write \(n=|\mathcal G|\), choose orbit basepoints \(o_i\), stabilizers \(L_i\), and masks \(S_{ij}=\{s:o_i\to so_j\}\). They are left \(L_i\)- and right \(L_j\)-invariant. A path composes by multiplying its successive masks, and a return to \(o_i\) means that product meets \(L_i\). Thus \(B_{ij}/m_j=|S_{ij}|/n\). At cell 1 abbreviate \(L=L_1,\ell=|L|,\ A_0=S_{11},a=|A_0|,\ X=S_{12},Y=S_{21},x=|X|,y=|Y|\). Here these letters denote group sets and counts, independently of (4). With \(F=L\cup A_0\), (19) gives \(|F^q|\ge\ell+qa\). Indeed only pauses can give a product in \(L\) at positive lengths through \(q\). Thus \(D_1\ge0\), and the same holds at cell 2. By (4) it suffices to treat \(x,y>n/q\), which by orientation \(x+y\le n\) implies \(q>2\).

Apply (15) to \(XY\), which misses \(L\), with \(R_0=n/q\). If \(P\) has a left period, invert the words and reverse all arcs for this estimate, exchanging the inverted cross masks. This preserves the internal counts and the desired symmetric right side of (17). Write \(PH_0=P,\ |H_0|=s,\ |P|=ps,\ n/s=qm_0+t,\ 0\le t<q\). Set \(q=2r_0+\epsilon,\ \epsilon\in\{0,1\}\). A \(P\)-letter costs two and an \(A_0\)-letter costs one. Arbitrary pauses from \(L\) are allowed because the original masks absorb them. No word of positive cost at most \(q\) meets \(L\).

We give the growth argument of [Pillar 39, §4](../astra_datg39_directed_nonabelian_harmonic_analysis_uncertainty_allq/report.md) with the invariance assumptions removed. Write \(T=(F^2\cup P)\setminus L\). Iterating (19) on \(L\cup T\) and a final \(F\) if needed gives
\[
 n\ge\ell+r_0|T|+\epsilon a,\qquad
 nD_1=n-\ell-qa\ge r_0(|T|-2a).                               \tag{20}
\]
For any \(J\supseteq P\) with \(FJ\cap L=\varnothing\), write \(b=|FJ|-|J|\). Applying (19) to \(F,L\cup J\) gives \(|A_0\cap FJ|\le b\). Applying it to \(F,F\cup J\) gives \(|F^2\cup FJ|\ge\ell+2a+|J|-|A_0\cap J|\). Since \(J\subseteq FJ\) and \(P\subseteq FJ\), subtraction yields
\[
 |T|\ge ps+|F^2\setminus(FJ\cup L)|\ge ps+2a-2b.              \tag{21}
\]
Neither \(J\) nor \(P\) needs to be bi-invariant by \(L\).

The nested sets \(F^iP,\ 0\le i\le q-2\), are right \(H_0\)-periodic and miss the identity, hence miss \(H_0\). Some increment is at most \(m_0s\), since otherwise \(n/s-1\ge p+(q-2)(m_0+1)\ge qm_0+q-1\), impossible. Thus \(nD_1\ge r_0s(p-2m_0)\). Moreover \(J=\bigcup_{i=1}^{r_0}P^i\) has size at least \(r_0ps\) by iterating (19) with the **trivial** subgroup on \(\{1\}\cup P\). The positive part remains right periodic and misses \(H_0\).

For even \(q\), \(r_0p\le n/s-1\) forces \(p=2m_0+1,\ t\ge r_0+1\). Therefore
\[
 n(u+v)/2\le s(q(p+1)/2-n/s)=s(q-t)<r_0s\le nD_1.              \tag{22}
\]
For odd \(q\), \(FJ\) also misses \(H_0\), so \(b\le s(n/s-1-r_0p)\). Put \(w=qp-2n/s\). Equations (20)–(21) give
\[
 nD_1\ge r_0s\max(1,w+2)\ge s(w+q)/2\ge n(u+v)/2 .            \tag{23}
\]
The middle comparison follows separately for \(w\le-1\) and \(w\ge-1\), and binds only at \(-1\). Repeat at cell 2 with \(YX\). This proves (17), hence \(D_1D_2\ge uv\), excluding strict failure.

At game equality \(u=v=D_1=D_2>0\) by the product comparison, and (22) excludes even \(q\). In (23) we need \(w=-1\), so \(p=2m_0+1,\ t=r_0+1\), and \(x=y=(m_0+1)s\). Also \(nD_1=r_0s\). The second application of (21) must attain the bound on \(b\), hence \(FJ=\mathcal G\setminus H_0\). Its left \(L\)-invariance gives \(L\le H_0\). Thus \(s/\ell\) is integral and \(\ell+qa=(qm_0+1)s\) gives \(s/\ell\equiv1\bmod q\) since \(\ell\mid a\). At the other orbit the period has the same size, as \(nD_i=r_0s\). Consequently \(m_0\) is common and (18) follows with \(j=m_0\).

Conversely let \(I(n,d)\) denote the cyclic graph on \(\mathbb Z/n\) with steps \(1,\ldots,d\), including \(I(1,0)\). Split \(I(q(2j+1)+1,2j+1)\) by parity and replace each vertex of type \(i\) by \(I(c_i,k_i)\), using complete joins on outer arcs. Internal short walks cannot wrap. A return using joins would project to a forbidden outer walk after dropping internal steps. Rotation by two and the independent inner rotations give exactly two orbits. Counting steps gives (18) and the two uniform cell masses \(1/2,1/2\) equalize rows and columns of \(Q\) at one. \(\square\)

For unequal \(k_i\) these tight graphs are nonnormal. For vertices in consecutive outer blocks the common successors consist of the second vertex's internal exits and \(2j\) complete blocks. Common predecessors consist of the first vertex's internal entrances and \(2j\) complete blocks. The block totals agree by alternation, leaving the nonzero difference of the internal degrees. For positive \(k_i\) the replaced blocks are modules.

## 5. Tests on three colors

All tests below use only (3). A principal game means the submatrix on the same subset of rows and columns. Its value can decrease or increase on extension. In particular a failing pair alone does not prove failure of the full game.

### 5.1. Support and topology

For any size, retain only heavy arcs between different cells. If the diagonal entries of \(Q\) are at most one and a terminal strong component of this heavy graph passes on its own, the game passes. Extend its dual by zero. Every outside column receives at most one from every selected row. Thus if all proper principal games pass, a strict failure requires a strongly connected heavy graph.

Suppose all proper principal games pass and \(Hz>0\) for some probability. Restriction to its support forces \(z>0\). If \(Hy\ge0\) and \(y\) has a negative coordinate, moving \(z\) along \(y\) to its first zero and renormalizing gives a contradiction. The vector at the first zero cannot be zero everywhere since its image is positive. Using both signs of a null vector and then the inverse columns proves
\[
 v(Q)>1\quad\Longleftrightarrow\quad
 H\text{ invertible and }H^{-1}\ge0\text{ entrywise}.            \tag{24}
\]
The converse uses \(H^{-1}\mathbf1\), rescaled to total mass one. This gives positive equalizers on both sides by normalizing the row and column sums of the inverse. If instead all proper games pass **strictly** and \(v(Q)=1\), an optimal column law must have full support by restriction. Pairing forces every dual optimum to have signed loads identically zero. For three cells its support is then full. A singleton would need zero diagonal deficit. Two positive row masses with zero signed loads on their own two columns require both off-diagonal entries positive and determinant zero, since the diagonal deficits are positive. Either contradicts strict passage. Hence both laws are positive for three cells and every row and column must have a heavy entry. On three vertices positive in- and outdegrees force either a bidirected star or a directed triangle with at most one extra reverse edge. Indeed in the absence of a triangle, attaching the remaining vertex to a mutual pair in both directions must use the same endpoint. Two mutual pairs already give a star.

### 5.2. A missing pair

**Theorem 5.1 (path reduction).** Suppose \(0\le d,e,f<1\) and
\[
 H=\begin{pmatrix}-d&a&b\\ c&-e&-1\\ t&-1&-f\end{pmatrix}.
 \tag{25}
\]
If the two incident pairs pass then the whole game passes, including with arbitrary internal arcs. Equality holds exactly in the union of the following cases.
\[
 \begin{array}{ll}
 d=0,& c,t\ge0,\\
 d>0,\ a>0,& ca\ge ed,\quad ta\ge d,\\
 d>0,\ b>0,& tb\ge fd,\quad cb\ge d .
 \end{array}                                                    \tag{26}
\]
In particular if every cell is independent the topology itself suffices, since the original graph is bipartite. For two-orbit pairs in a common three-orbit action, the path with arbitrary internals passes by Theorem 4.1 applied to the two induced pairs.

**Proof.** If \(Hz\ge0\) with \(z\ge0\) nonzero, the center has positive mass by the two leaf rows. Normalize it to one, writing the other masses \(x,y\). When \(d=0\), both \(c,t\ge0\) are necessary and sufficient for weak feasibility. Strict feasibility would require \(c,t>0\) and a positive entry among \(a,b\), contradicting a pair. Suppose \(d>0\). If both \(x,y>0\), then \(c,t>0\) and
\[
 ax+by\ge d,\qquad ex+y\le c,\qquad x+fy\le t .
\]
The pair tests give \(ac\le de,\ bt\le df\). Substitution gives \((bc-d)y\ge(de-ac)x\) and \((at-d)x\ge(df-bt)y\). Hence \(bc,at\ge d\), impossible since \(acbt\le d^2ef<d^2\). With \(y=0\) one needs \(ax\ge d,\ ex\le c,\ x\le t\), precisely the second line of (26) by taking \(x=d/a\). Exchange leaves for the third. Strict feasibility on a proper support contradicts passage of that pair. \(\square\)

### 5.3. Two scalar certificates

**Theorem 5.2 (directed triangle).** After a simultaneous permutation suppose
\[
 H=\begin{pmatrix}-D&a&z\\-u&-E&b\\ c&-v&-F\end{pmatrix},
 \quad a,b,c>0,\qquad D,E,F,u,v\ge0,\quad DF-zc\ge0 .
\]
Define
\[
 A_*=ac-Dv,\quad B_*=bc-uF,\quad C_*=DF-zc,\quad P_*=uv+Ec.
 \tag{27}
\]
The game passes if and only if \(A_*\le0\), or \(B_*\le0\), or \(A_*B_*\le C_*P_*\). If \(D,E,F,C_*>0\), equality means precisely \(A_*,B_*>0\) and \(A_*B_*=C_*P_*\). In that case the unique column law is proportional to
\[
                 (vC_*+FA_*,\ cC_*,\ cA_*).                   \tag{28}
\]
This includes a transitive triangle with the reverse of its long edge added, by setting \(u=v=1\) for the two missing blocks.

**Proof.** A strict witness must have positive third mass by row two. Normalize it to one. Row three requires the first mass to exceed \((v x+F)/c\), where \(x\) is the second. Substitution in the first two rows requires \(A_*x>C_*\) and \(P_*x<B_*\). Conversely strictness permits increasing the first mass slightly above its lower limit. The interval is nonempty exactly when both factors are positive and \(A_*B_*>C_*P_*\), including \(P_*=0\). Here and below nonnegative coefficients of positive total give a dual certificate after normalization when the corresponding combination of signed rows is entrywise nonpositive. For the signed rows \(H_i\) use
\[
 U=cH_1+DH_3=(0,A_*,-C_*),\qquad
 V=cH_2+uH_3=(0,-P_*,B_*).
\]
If \(A_*\le0\) use \(U\), if \(B_*\le0\) use \(V\), and in the remaining passing case use \(P_*U+A_*V\).

For completeness, including every zero parameter, weak feasibility is equivalent to at least one of
\[
 \begin{array}{ll}
 D=u=0, & \\
 P_*=0,\ A_*\ge0, & \\
 B_*\ge0, & C_*=0\ \text{or}\ (A_*>0\ \text{and}\ A_*B_*\ge C_*P_*).
 \end{array}
\]
With zero third mass, play on the first cell alone gives the first possibility. If the second mass is positive, normalize it to one and choose the smallest possible first mass \(v/c\), giving the second possibility. On a positive third mass set it to one. The smallest first mass \((vx+F)/c\) is again best in rows one and two. The interval \(A_*x\ge C_*,\ P_*x\le B_*,\ x\ge0\) is nonempty precisely in the third case, by taking zero if \(C_*=0\) and \(C_*/A_*\) otherwise. Thus game equality is weak feasibility with strict failure excluded.

With the stated positive deficits the weak comparison forces positive masses, and at equality both bounds on \(x\) bind. The first mass then binds too since \(D>0\), giving (28). The unique normalized dual follows by \(Q^{-\top}\mathbf1\), since the positive primal forces equality in all dual column constraints and \(S\equiv I\bmod q\) is invertible. \(\square\)

**Theorem 5.3 (two mutual pairs).** With four heavy spokes write
\[
 H=\begin{pmatrix}-d&a&b\\c&-e&z\\t&w&-f\end{pmatrix},
 \quad a,b,c,t>0,\quad d,e,f>0.
\]
Suppose \(P=de-ac\ge0,\ R_0=df-bt\ge0\). Put
\[
                   X=dz+bc,\qquad Y=dw+at.                    \tag{29}
\]
Strict failure holds exactly for \(X,Y>0,\ XY>PR_0\). A weak witness at one exists exactly when
\[
 (P=0,\ Y\ge0)\quad\text{or}\quad(R_0=0,\ X\ge0)
 \quad\text{or}\quad(X,Y>0,\ XY\ge PR_0).                      \tag{30}
\]
Thus equality is (30) with strict failure excluded. When \(P,R_0>0\) it requires \(XY=PR_0,\ X,Y>0\), with unique column law proportional to \((aX+bP,dX,dP)\) and unique dual. In particular, when \(z,w\le0,\ zw\ge ef\) the whole game passes.

**Proof.** For leaf masses \(x,y\) the largest allowed center mass is \((ax+by)/d\). At this choice the remaining signed scores multiplied by \(d\) are \(-Px+Xy,\ Yx-R_0y\). A strict solution for these allows a small decrease of the center mass, and conversely increasing the center to the limit improves both leaf rows. The strict ratio test of (4) and its two coordinate endpoints give the formulas. In terms of the signed rows put
\[
 U=cH_1+dH_2=(0,-P,X),\qquad V=tH_1+dH_3=(0,Y,-R_0).
\]
For \(X\le0\) use \(U\) as dual certificate, and for \(Y\le0\) use \(V\). In the remaining passing case use \(YU+PV\). At positive boundary deficits both leaf inequalities must bind and decreasing the center violates them. This gives the displayed law and dual uniqueness as before. Finally \(X,Y>0\) with nonpositive \(z,w\) would force \(acbt>d^2zw\ge d^2ef\), a contradiction. \(\square\)

**Coverage.** These certificates classify all three-way failures after checking proper principal games. If all proper games pass and there is strict failure, (24) implies a heavy entry in each row and column. A heavy star then has strictly positive deficits by its two passing pairs. Otherwise use (27). For strictly passing proper games the same classification covers equality. Degenerate or failing proper games can always be treated without any support hypothesis by enumerating the vertices of \(Qz\ge c\mathbf1,\ z\in\Delta\) in variables \((z,c)\). At a maximizing vertex with \(j\) positive masses one needs \(j\) independent active score equations together with normalization and the zero coordinates, by the dimension count. Test all such choices and retain feasible solutions. A maximum vertex exists because the optimal face is compact. This explains the small independent solver in the verifier.

| Off-diagonal support on three cells | Conclusion |
|---|---|
| No directed cycle | A terminal cell suffices if its diagonal passes. With independent cells a sink suffices. |
| Just a directed triangle | Independent cells pass by (11) for \(b=3\). With internal arcs use (27) when all three forward entries are heavy. |
| Path with two mutual pairs | Independent cells pass unconditionally. Passing incident games suffice with internals by (25). |
| Directed triangle plus one reverse | Use (27) when the triangle is heavy. No genuinely three-way failure is possible otherwise if proper games pass. |
| Two mutual pairs with an extra direction, or complete symmetric support | Use (29) for a heavy star, otherwise (27) or the terminal heavy component test. |

An unqualified topology assertion in the last two rows is not proved here. Internal arcs are relevant even if the underlying off-diagonal support is sparse.

## 6. Restrictions at every order residue

A **lexicographic minimum** minimizes order and then arc count among weighted failures at this cutoff. Everything in this section is conditional on its existence. Proper induced graphs pass, which supplies diagonal and pair hypotheses unavailable on a general input. Write \(n=|V|,\ e=|E|\).

**Theorem 6.1 (inverse and denominator tests).** On any equitable partition of a lexicographic minimum, \(R\) is invertible and
\[
 q(R^{-1})_{ji}\ge B^{\rm rev}_{ji}.
 \tag{31}
\]
The comparison is strict if a vertex in \(j\) has any distinct nonpredecessor in \(i\). Put \(x'=S^{-1}\mathbf1,\ z=S^{-\top}m,\ W=m^\top x'\). These are positive, \(W=1/v_q<1\), and, writing \(b(\cdot)\) for least common denominator,
\[
 \frac{b(x')b(z)}{b(W)}\mid |\det S|,\quad
 |\det S|>(e-n+1)[\operatorname{sgn}(\det S)(1-n)]_q^+,
 \tag{32}
\]
where the brackets denote the least strictly positive residue. The same tests apply after reversing the graph.

**Proof.** As in (24) on the original vertex set, \(T=N^{-1}\ge0\) and the sums of its rows and columns, normalized by the common total \(1/\varepsilon\), give positive equalizers \(w,p\) at \(1+\varepsilon\). Indeed \(Nw=N^\top p=\varepsilon\mathbf1\). The graph is strong since a proper terminal component inherits a strict failure by restriction. The adjugate obeys
\[
 \operatorname{adj}N\equiv(1-n)I+\mathbf1\mathbf1^\top\bmod q,\qquad
 \det N\equiv1-n\bmod q.                                      \tag{33}
\]
These are the cofactors and determinant of \(I-\mathbf1\mathbf1^\top\), by the rank-one inverse formula for \(n>1\). Hence \(T_{ij}>0\) off the diagonal. Reversal again has a positive strict witness and is lexicographically minimal because its order and arc count agree with the original minimum.

If \(i\to j\) and \(qT_{ji}<1\), deleting the arc gives inverse \(T+qTe_i e_j^\top T/(1-qT_{ji})\ge0\), verified by multiplication. Applying it to \(\mathbf1\) contradicts arc minimality. Thus \(qT_{ji}\ge1\) on arcs. Cell constants are invariant under \(N\) and its inverse by finite-dimensional injectivity, with restrictions \(R,R^{-1}\). Summing over the predecessors of a fixed head gives (31). The diagonal entries of \(NT=TN=I\) also give
\[
 \sum_j T_{ji}>d_i^+-1,\qquad \sum_j T_{ij}>d_i^--1,\qquad
                         1/\varepsilon>e-n .                    \tag{34}
\]
Indeed in the first inequality the left side is \(T_{ii}-1+\sum_{i\to j}qT_{ji}\), and the second is the reverse calculation. Equality would force \(T_{ii}=0\) and an incident arc price exactly one. By (33) the first requires \(n\equiv2\bmod q\), the second \(n\equiv1\bmod q\). Strength ensures an incident arc. Sum either inequality.

Both \(M,M^\top\) preserve cell constants and are invertible over the rationals by \(M\equiv I\bmod q\). Thus \(w/v_q\) has per-vertex values \(x'\), while \(p/v_q\) has cell masses \(z\) by summing the column equations. In \(\mathbb Z^k/S^\top\mathbb Z^k\) the map \([u]\mapsto u^\top x'\bmod\mathbb Z\) has image order \(b(x')\). The class of \(m\) has order \(b(z)\) and image order \(b(W)\). Its cyclic subgroup meets the kernel in order \(b(z)/b(W)\), proving divisibility by the index formula for an integral matrix. Finally \(|\det S|(1-W)\) is a positive integer congruent to \(\operatorname{sgn}(\det S)(1-n)\bmod q\), by the adjugate and \(S\equiv I\bmod q\). Use \(1/(1-W)=1+1/\varepsilon>e-n+1\). This proves the marked denominator bound of [Pillar 60, Proposition 7.1](../astra_datg60_grand_50pillar_synthesis_and_allq_strike3/report.md) together with the blockwise restrictions. \(\square\)

**Corollary 6.2 (two cells).** A minimum has irregular degrees in both directions. For any two-cell partition, (4) must satisfy \(r+s\ge1,\ d,f,X,Y>0\) and
\[
 1\le K=[n-1]_q^+<q,\qquad
 \varepsilon=\frac{K}{m(X+f)+l(Y+d)} .                           \tag{35}
\]
In particular \(n\equiv1\bmod q\) forces at least three stable colors, without exception. With the notation in (13), let \(C=\min(A_0,B_0),\ E=\max(A_0,B_0)\). Then
\[
 \begin{split}
 q(t_0 C-s)-1&>K(r+t_0 E-1),\\
 q(u C-r)-1&>K(s+u E-1),\qquad K<qC/E .
 \end{split}                                                     \tag{36}
\]
Also \(q f\ge Kr,\ qd\ge Ks,\ qY\ge Kma/l,\ qX\ge Klb/m\), with the strictness rule of (31). The two cells cannot be the orbits of any automorphism subgroup.

**Proof.** Constant outdegree \(d_0\) would imply \(1/\varepsilon=n/(1+qd_0-n)\le n\), since uniform column play equalizes. For \(d_0\ge2\) this contradicts (34). Degree one and strength give a cycle, which passes. Reverse for indegrees. Orientation gives \(w^\top Mw\le1\) for every probability when \(q=2\), so a failure requires \(q>2\).

Strength gives positive cross degrees. The cross subgraph contains a cycle and both cells therefore have at least \(h\) vertices. The induced single cells pass, so (4) gives \(X,Y,K>0\). The inverse is
\[
 R^{-1}=K^{-1}\begin{pmatrix}f&X\\Y&d\end{pmatrix}.
 \tag{37}
\]
Each diagonal entry is positive by off-diagonal positivity within its cell. Theorem 2.2 excludes \(r=s=0\). Summing the rows of (37) with multiplicities gives (35)'s margin. With \(L=m(X+f)+l(Y+d)\), expansion gives \(q(e-n)-L=n(q(r+s)-q+1)>0\). Thus \(L/K>e-n>L/q\), and \(K\equiv n-1\bmod q\) by (4). This proves (35). For the first cell, the row and column sums of \(T\) are \((q(t_0 A_0-s)-1)/K\) and \((q(t_0 B_0-s)-1)/K\), respectively, by (37) and reversal. Its out- and indegrees are \(r+t_0A_0,r+t_0B_0\). Taking the stronger of (34) gives the first comparison of (36), and the second cell gives the other. At least one of \(qs+1+K(r-1),qr+1+K(s-1)\) is positive since \(r+s\ge1\). Rearrangement gives the last inequality. Apply (31) and Theorem 4.1 for the remaining claims. \(\square\)

**Corollary 6.3 (three cells).** A minimum with three stable colors has complete underlying support between the colors, has a strongly connected heavy graph, and satisfies
\[
 \det H>0,\quad D_iD_j>H_{ij}H_{ji},\quad
 D_k H_{ij}+H_{ik}H_{kj}>0\qquad(\{i,j,k\}=\{1,2,3\}).         \tag{38}
\]
Equations (31)–(32) also apply with dimension three.

**Proof.** A quotient cycle of length \(b\) through a cell of size \(s_0\) can be run \(s_0\) times from that cell since each required row count is positive. Two of the \(s_0+1\) visits coincide, so \(bs_0\ge q+1\). Strength and \(q>2\) therefore exclude singletons at dimension three. Hence \(H^{-1}=D_m R^{-1}\) is strictly positive by block sums of \(T\). Every proper game passes, so the heavy graph is strong by §5.1. A pair containing a heavy edge has nonnegative principal determinant by (4) or by the opposite sign of the reverse entry. It cannot vanish by inverse diagonal positivity, so \(\det H>0\). Every principal minor of size two is now positive. A missing pair would have minor \(D_iD_j-1<0\), impossible. The off-diagonal inequalities in (38) follow directly from the inverse cofactors. \(\square\)

## 7. Prime examples and the scope of the remaining problem

A module is a set whose members have identical external incidence in both directions. Prime means no proper module has size at least two. Nonnormal means \(AA^\top\ne A^\top A\). Different in- and outdegrees at any one vertex suffice by the diagonal entries.

### 7.1. Exact value and girth blindness on two and three colors

**Theorem 7.1.** At each cutoff there are arbitrarily large strong prime graphs with exactly two, or exactly three, stable colors, irregular in both directions and nonnormal, attaining one and, separately, strictly below one. The tight examples have a unique optimal law on each side. For \(q>2\) each has a strong prime oriented mate with the identical quotient and a forbidden return.

**Proof.** Take \(d\ge4,\ n=qd+1\). Use a core \(c_i\) indexed modulo \(n\) with forward increments \(1,\ldots,d\). Add a satellite \(u_i\) with sole entrance \(c_i\to u_i\) and exits to \(c_{i+1},\ldots,c_{i+d+2}\). For three colors add \(v_i\) in the same fashion with exit bound \(d+3\). The core is strong and every excursion advances between one and \(2d\) in two steps. A closed walk through \(q\) steps therefore cannot wrap. With \(a_0\) satellite types, the outdegrees \(d+a_0,d+2\) (and \(d+3\) when present) distinguish the types, except that with two satellite types the core ties \(u_i\) in outdegree. The core's much larger indegree separates this tie. Rotations give equitability. The satellite degrees give nonnormality and both degree sequences vary.

Uniform column play on the core scores one there and strictly more outside. Uniform row play on the core loads one there and \(q/n<1\) outside. Complementary slackness forces every optimum on either side onto the core, with all core constraints tight. Invertibility of the core matrix modulo \(q\) gives uniqueness. Deleting increment \(d\) everywhere on the core gives strict passage by the same dual, with the old color partition still exact.

For primality, an interval \(I(n,b)\), \(1\le b\le(n-1)/2\), is prime. For a pair at smaller circular distance \(j\ge2\) with first point \(i\), the point \(i+1\) receives from \(i\) alone of the pair. Thus a nonsingleton module contains a consecutive pair \(i,i+1\). It forces \(i-b\), which sends to just \(i\) of this pair. Intermediate points between \(i-b\) and \(i\) distinguish the endpoints by opposite directions. Iteration fills the circle. A module meeting the core in at least two points contains it and hence every satellite by its unique entrance. One core member cannot share a module with a satellite by the core predecessor counts. Satellites alone are distinguished by their entrances or exit lengths. Finally replace the last exit of each \(u_i\) by \(c_{i-1}\). This forms a directed triangle with \(c_{i-1},c_i\) and preserves the counts, orientation, strength and the module proof. This mate is a negative control for \(q>2\). At the orientation cutoff every oriented graph automatically passes the freeness test. \(\square\)

This ambiguity concerns girth alone. Formula (3) precludes a tight and slack pair with identical equitable data.

### 7.2. Distinct three-color certificates beyond the uniform dual

The next two families have nonempty internal arcs and different heavy supports. They show why both tests of §5 matter. An interval of width \(d\) starting at \(i\) below uses offsets \(0,\ldots,d-1\) modulo \(k\).

**Theorem 7.2.** There are strong prime, two-sided irregular, nonnormal three-color examples at every cutoff with a heavy triangle, no heavy reverse, and no uniform dual certificate. All three colors are required by every optimal row law. Whenever \(q>h\) there are also such strong prime irregular nonnormal examples with four heavy spokes, no uniform dual certificate and no heavy triangle. For \(q\le h\) even the two opposite heavy entries are impossible by orientation.

**Proof.** For the triangle set \(b=3,\ t=\lfloor q/b\rfloor+1\), and for the star set \(b=2,\ t=h\). Take \(G=bt,\ k=16G+1\). Repeat \(t\) times the sequence of phases \(A,B,C\) in the triangle, and \(A,(B\cup C)\) in the star, cyclically. Each \(A\)-phase contains \((i,j)\in\mathbb Z/k\times\{1,\ldots,8\}\), and each \(B,C\) has one copy of \(\mathbb Z/k\) at each occurrence. All cross edges advance one phase. Inside each \(B\) add the step \(+1\) on its labels. In both graphs \(A(i,j)\) sees every next \(B\) except \(i,i+j\). The remaining forward exits of a vertex with label \(i\) are intervals starting at \(i\), with widths per target copy given below.
\[
 \begin{array}{c|ccc}
 &A\to C&B\to C&C\to A\\ \hline
 \text{triangle}&0&k-3&k-4\\
 \text{star}&k-1&0&k-3
 \end{array}
 \qquad B\to A\text{ has width }k-2\text{ in the star only}.     \tag{39}
\]
A return with cross edges needs at least \(G\) such edges, and an internal return needs \(k\) steps. Every vertex reaches the next available \(B\) and its label cycle. From all of a \(B\)-phase one reaches all following phases in turn, because every required block has positive indegrees. These facts give strength. Every proper nonsingleton module has a common outside predecessor, so lies in at most two consecutive phases. If it meets both, a predecessor from the phase before the earlier phase distinguishes them. Within one phase the forward rows are distinct. In \(A\) the omitted pairs identify the ordered labels since \(k>16\), in the other types distinct intervals or different widths suffice. Thus both graphs are prime.

The three cells have sizes \(8kt,kt,kt\). The respective (outdegree, indegree) pairs are
\[
 \begin{array}{c|ccc}
 & A & B & C\\ \hline
 \text{triangle}&(k-2,k-4)&(k-2,8(k-2)+1)&(8(k-4),k-3)\\
 \text{star}&(2k-3,2k-5)&(8(k-2)+1,8(k-2)+1)&(8(k-3),8(k-1)).
 \end{array}                                                     \tag{40}
\]
Uniform counts inside each block follow by translation and summing over the eight copies. The degree pairs certify exact colors, irregularity and nonnormality. The triangle has \(q/t\ge3/2\), and the star under \(q>h\) has \(q/t\ge4/3\), directly from the floor definitions. All indicated cross directions are heavy. The uniform vertex dual overloads \(B\) since \(q(8(k-2)+1)>10kt\).

For the triangle, equal row masses on the three types give loads at most \(q/(3t)<1\) by (39), including the diagonal term on \(B\). A law on at most two types gives at least \(q(k-4)/(2kt)>q/(3t)\) on the successor column of its largest atom. This argument applies to cell averages of arbitrary vertex laws as well. For the star every spoke excess is at most \(q/t-1\le1-1/t\), strictly less than every diagonal deficit since \(k>q+1\). The incident pairs pass strictly by (4), and (26) excludes equality. In the other range, \(q\le h\) implies \(2/q\ge1\), precluding two opposite heavy entries. \(\square\)

The triangle and star are separated by their required positive entries. The internal label cycle also prevents an explanation by a cyclic grading of length \(b\), since \(k\equiv1\bmod b\). Increasing \(k\) along \(k=16Gm+1\) preserves all strict comparisons for each positive integer \(m\).

### 7.3. An exact reduction from the regular conjecture

**Theorem 7.3.** Fix \(q\) and any nonempty simple \(d\)-in, \(d\)-out regular free graph on \(n\) vertices with \(d>0\). There are strong prime free graphs with exactly two and exactly three stable classes, both degree sequences irregular and adjacency nonnormal, which fail precisely when \(qd\ge n\). In the three-cell version all three unordered pairs are present. Thus closure of either entire class would imply the regular directed girth conjecture at the same cutoff.

**Proof.** Take a directed \(C_{q+1}\) as outer cycle and put the input graph in each position with complete joins to the next position. This core is strong even for disconnected inputs, since a lap permits arbitrary endpoints in a starting position. Each internal short return is forbidden by hypothesis and any other short return would project to a short return on the outer cycle. Its parameters are
\[
 N=(q+1)n,\qquad D=n+d,\qquad
                 1+qD-N=1+qd-n.                                \tag{41}
\]
We need a strict score also on the satellites, for which the additive unit in (41) is insufficient. Replace every vertex of this strong core by \(C_{q+1}\) with complete joins, obtaining a strong free regular core \(F\) with
\[
 N'=(q+1)N,\quad D'=(q+1)D+1,\quad
 1+qD'-N'=(q+1)(1+qd-n).                                      \tag{42}
\]
The second substitution preserves strength and freeness by the same projection argument.

For each vertex \(i\) of \(F\) add \(i\to u_i\), and for the three-color graph append \(u_i\to v_i\). Every satellite of index \(i\) also sends to **all** the old successors of \(i\) in \(F\). There are no other added arcs. Each step changing index projects to an old arc, and steps at fixed index form an acyclic graph. Thus the graph is free and strong. The core and first satellite have outdegrees \(D'+1,D'\) with two types. With three types the outdegrees are \(D'+1,D'+1,D'\). Core indegree is twice or three times \(D'\) and each satellite has indegree one. These pairs distinguish all types and the block counts are constant. This proves the degree, color and nonnormality assertions.

If \(qd\ge n\), then \(qD'>N'\) by (42), so uniform column play on \(F\) beats one even at the satellites. If \(qd<n\), the uniform core dual loads \((1+qD')/N'\le1\) on the core, \(q/N'\le1\) on each \(u_i\) and zero on the last type if present. This proves the equivalence.

A module inside the satellites containing a \(u_i\) is distinguished from every other satellite by \(i\), and two \(v_i\)'s are distinguished by their respective \(u_i\)'s.

A single core member cannot share a module with any satellites, by at least two other core predecessors against at most one. A module meeting two or more core members contains the corresponding \(u_i\)'s, since each \(u_i\) receives from just one core vertex and cannot point back to it. More explicitly, if outside it would have different incoming bits from two inside vertices. If there were a core vertex outside, strength of \(F\) gives an outside core tail entering the inside core set. That tail misses every inside \(u_i\) whose index is in that set, a contradiction. With every core vertex and \(u_i\) present, every \(v_i\) is forced by its single entrance. This proves primality. \(\square\)

### 7.4. An equivalence and an arithmetic obstruction that survives

**Theorem 7.4 (prescribed residue).** At a fixed cutoff the following two assertions are equivalent.

1. Every regular free graph passes, where regular means equal constant in- and outdegree.
2. Every free graph admitting an equitable partition of any size with \(Q=Q^\top\) passes.

For **each** \(2\le k\le q-1\) and **each** residue \(\rho\bmod q\), either assertion is equivalent to the following restricted assertion.

3. Every strong prime free graph of order \(\rho\bmod q\) with exactly \(k\) stable colors passes if its quotient is symmetric with all off-diagonal entries equal and heavy, every nonempty proper principal game passes strictly, both degree sequences are irregular and the adjacency is nonnormal.

In particular the two-color equivalence holds at every cutoff where a failure is possible. The range includes full three-color support as soon as \(k=3\) is allowed. The restriction to a residue in assertion 3 concerns all graphs of that order class, without the minimum-order hypothesis of §6.

**Proof.** First suppose a symmetric quotient fails and choose a smallest failing principal game. Its induced graph still has a symmetric quotient. By (24), also valid in dimension one, there is a positive rational equalizing law on these cells at a value \(v>1\). Write \(w_i\) for the weight per vertex, so \(\sum m_iw_i=1\). As \(Q=Q^\top\), \(B=B^{\rm rev}\). Choose a rational \(1<v'<v\) so close to \(v\) that \(v-v'<\min_i w_i\). Replace every vertex of type \(i\) by an interval of order \(Lw_i\) and degree \(L(w_i-v+v')/q\) with complete old joins, taking a common positive integer \(L\) clearing denominators. The internal degree is positive and its product with \(q\) is strictly below the order. The new graph is free by projection. Each in- and outdegree is \(Lv'/q\) by the equalizer equations, on total order \(L\). This is a regular failure. The converse follows using one cell. Clearly assertion 2 implies assertion 3.

We prove the remaining implication by construction. Let a regular failure have order \(n\) and degree \(d\). Orientation gives \(q>2\). Use the core in (41), of order \(a=(q+1)n\) and degree \(n+d\). Its surplus \(\sigma=1+qd-n\) satisfies \(1\le\sigma<a\) since \(d<n\). Write \(p=q-1\). Use the outer interval \(I(p^2,p-1)\), free since \(p^2=q(p-1)+1\). A position has exactly one successor and one predecessor of every residue other than its own modulo \(p\), and none of its own residue.

Make residues \(0,\ldots,k-2\) into distinct types and group the rest in type \(k\). Write \(\ell_1=\cdots=\ell_{k-1}=1,\ \ell_k=p-k+1\) for the numbers of residues. Put \(b_k=a\). Choose distinct integers \(b_i\ge2a\) for \(i<k\) so that \(p\sum_i\ell_i b_i\equiv\rho\bmod q\). This is possible by varying \(b_1\), since \(p\equiv-1\bmod q\). Take \(c\equiv1\bmod q\) larger than every \(b_i\) and than \(q(p^2a+1)\).

At each position of type \(i\) place \(cb_i\) vertices. For \(i<k\) give them the interval of degree \(d_i=\lfloor(cb_i-1)/q\rfloor\), writing \(\tau_i=cb_i-1-qd_i\). For type \(k\) substitute the interval \(I(c,(c-1)/q)\) at each vertex of the core in (41), with complete core joins. This graph is regular of degree \(d_k=c(n+d)+(c-1)/q\), with \(1+qd_k=c(a+\sigma)\). The total order is \(pc\sum_i\ell_i b_i\), as prescribed.

Label a position by \((x,y)\in\mathbb Z/c\times\{0,\ldots,b_i-1\}\) in any bijection. Give a vertex the outgoing label \(x\) and incoming label \(x+y\bmod c\). On every outer arc join all pairs except where the outgoing label of the tail equals the incoming label of the head. Each label occurs \(b_i\) times in either role. Two consecutive joins connect arbitrary endpoints, since at most two fractions \(1/c\) of the intermediate position are excluded. This proves strength by walking along unit steps, adding a full lap if necessary. Projection proves freeness.

The cells have sizes \(p\ell_i cb_i\). For \(i\ne j\) one has \(B_{ij}=\ell_j(c-1)b_j\) and \(B_{ii}=d_i+(\ell_i-1)(c-1)b_i\), with the same reversed counts. The total degrees differ precisely as \(d_i-(c-1)b_i\) differ. These numbers decrease strictly with increasing \(b_i\) among the intervals since \(c-1>c/q+1\), and the core type has an even larger degree than the interval of its own size. Hence these are precisely the stable colors, irregular in both directions.

The signed game has a particularly simple form,
\[
 \begin{gathered}
 H=uJ-\operatorname{diag}(\lambda_i),\qquad u=(1-q/c)/p,\\
 \ell_i\lambda_i=1-q/(pc)+\tau_i/(pcb_i)\quad(i<k),\qquad
 \ell_k\lambda_k=1-q/(pc)-\sigma/(pa).
 \end{gathered}                                                 \tag{43}
\]
Here \(J\) is all ones. All \(\lambda_i>0\). On any nonempty index set \(S_0\), both laws proportional to \(1/\lambda_i\) equalize the signed game at \(u-1/\sum_{i\in S_0}1/\lambda_i\). To check the signs, put \(L_i=1/\ell_i\) except \(L_k=(1-\sigma/(pa))/\ell_k\). Then
\[
 p+1/(pa)<\sum_i1/L_i=p+\ell_k\sigma/(pa-\sigma)<p+1 .
\]
The upper bound uses \(\ell_k\le p-1,\ \sigma<a\). Each reciprocal is at least one. Since \((1-q/c)L_i\le\lambda_i\le L_i\), every proper sum of \(u/\lambda_i\) is less than one, whereas the full sum exceeds \((1-q/c)(p+1/(pa))/p>1\) by the choice of \(c\). This proves all game claims.

A module meeting several positions projects to a module of the outer interval. A distinguishing position outside the projection would contain a vertex incident in the distinguishing direction with a chosen member of one position but necessarily missing that incidence with a member of the other. The interval is prime by §7.1, so this projection must be full. Then any outside vertex must miss every module member by comparison with a predecessor and a successor position permitting opposite directions only. In each position at most a fraction \(1/c\) can miss a fixed member of the next. Consequently the module occupies at least \(1-1/c>1/c\) of every position, which no outside vertex can miss in its successor position. Finally within a single position any two vertices differ in at least one of their two labels, and are distinguished from outside by an adjacent position. This proves primality.

Positions \(0,p-1\) have no common successor or predecessor among outer positions. Write \(Z\) for the join from the first to the second and \(T_i\) for the internal matrices. The corresponding block of the commutator is \(ZT_k^\top-T_1^\top Z\), of row sum \((c-1)a(d_k-d_1)\ne0\) since \(b_1\ge2a>a+\sigma\) and \(c>q\). This proves nonnormality and completes the equivalence. \(\square\)

**Proposition 7.5 (separate realization of all three blocks).** Throughout the range \(q>2\) let
\[
 \begin{gathered}
 A=2q^2+q-2,\quad m=l=(q-1)(A+1),\quad a=b=A,\\
 r=2q^2-3q,\qquad s=r-4 .
 \end{gathered}                                                  \tag{44}
\]
These are formal failing two-cell counts at residue \(n\equiv2\bmod q\). They satisfy (13), (31), (32), (35) and (36) as numerical tests, with positive deficits and irregular total degrees in both directions. The internal blocks and the cross graph have simultaneous realizations on the specified sets that are free when tested separately. There is a strong prime nonnormal realization of the counts with a mixed forbidden cycle.

**Proof.** Put \(Z=2q^2-1\). Direct substitution gives
\[
 X=Y=Z,\qquad d=2q^2-2q,\qquad f=2q^2+2q,\qquad K=1.             \tag{45}
\]
Here \(m\equiv1\bmod q\), and \(h\le q-1\) gives (13). All four inequalities of (31) are strict since \(qd, qf,qZ\) exceed \(r,s,A\) for \(q>2\). The differences in the first and second lines of (36) are \(4q+2\) and \(6\), respectively. In (35) the formal margin has reciprocal \(L=m(8q^2-2)\), whereas \(e-n=m(8q^2-4q-10)\). The determinant lemma on \(S=R+\mathbf1m^\top\) gives \(\det S=-1-L\), so the residue factor of (32) is one. Its divisibility holds for every integral \(S\) by the group argument in §6.

On both copies of \(\mathbb Z/m\), take the internal intervals of degrees \(r,s\). For a vertex \(i\) in the first cell send to all second-cell labels congruent to \(i\bmod (q-1)\) except \(i\). From a second-cell label \(j\) send to all first-cell labels congruent to \(j+1\bmod(q-1)\) except \(j+1\). Each cross degree in both directions is \(A\). The internal blocks are free by (45), and cross returns require at least \(2(q-1)>q\) steps. In the union the first-cell label 0 reaches the first-cell label \(-(q-2)\) by two cross steps, since at most two intermediate labels in a class of size \(A+1\) are lost. The internal step \(q-2\) closes a triangle. Strength follows from the internal cycles. Each internal interval is prime by §7.1. A module containing two members of a cell therefore contains that entire cell, forcing the opposite cell by its partial cross incidence. An isolated pair with one vertex of each type cannot be a module because its two total outdegrees differ by four, while members of such a pair differ by at most one.

For nonnormality let \(P\) be the cyclic unit step matrix, \(F,G\) the internal adjacency matrices and \(C\) the first cross block. Then \(C=C^\top\), the reverse block is \(PC\), and all four blocks commute since they are polynomials in \(P\). The upper right block of the commutator is
\[
 C\big[P^{-1}(F-G)-(F-G)^\top\big].                              \tag{46}
\]
The matrix \(C\) is invertible, being a direct sum of all-ones blocks minus identity of size \(A+1>1\). The bracket compares steps \(s,\ldots,r-1\) with \(-r,\ldots,-s-1\), disjoint modulo \(m\) since \(2r<m\). Thus (46) is nonzero. \(\square\)

This example is deliberately nonfree. Its simultaneous translations even give a two-orbit action, so Theorem 4.1 already rules out a free realization with that symmetry. The open issue for the counts is realization with different internal and cross relations whose **mixed** walks also avoid short returns. A free realization of (44) would yield a regular counterexample by Theorem 7.4.

## 8. Interaction at maximum cross density

The following exclusion uses the arrangement of the extremizers in Theorem 2.1. It supplies a strict inequality at a minimum even when the internal blocks have positive degrees.

**Theorem 8.1.** In a two-cell equitable graph with positive cross degrees and passing single cells, let \(\alpha=a/l,\ \beta=b/m\). The following inequality suffices for passage.
\[
       \frac{df}{ml}\ \ge\ \big(q/h-1\big)^2 .                  \tag{47}
\]
With both directions heavy, equality of the game under (47) forces equality in (47) and \(\alpha=\beta=1/h\). Conversely those equalities give game equality. More strongly, a lexicographic weighted minimum with two equitable cells necessarily satisfies
\[
                      h(\alpha+\beta)<2.                       \tag{48}
\]

**Proof.** By (6), in the heavy range
\[
 (q\alpha-1)(q\beta-1)
 \le \big(q(\alpha+\beta)/2-1\big)^2\le(q/h-1)^2 .
\]
Apply (4) and the equality conditions of the two comparisons.

For (48), suppose equality in the sum. We use the following consequence of minimum order. A graph obtained by substituting passing pieces into a passing base, with complete joins on its arcs, passes. Indeed give the base the masses of the pieces. At a winning base row the internal contribution can be made at most the mass of its piece by choosing an appropriate vertex there, with identical external contribution. A zero-mass piece causes no problem. Every smaller free graph passes, as does its reversal.

If the cross orientation is complete, an internal arc \(x\to z\) forces \(O_{\rm cross}(z)\subseteq O_{\rm cross}(x)\), since a missing exit would close a triangle by completeness and a failure requires \(q>2\). Equitability gives equality. Group each shore by its equal cross rows. Completeness makes incoming cross incidences constant on these classes too. Between classes the joins are complete or absent. The pieces are proper and the base is bipartite and free by selecting representatives. Thus the substitution passes.

In every remaining case Theorem 2.1 gives a cycle of complete joins. Number the \(2h\) phases cyclically. An internal arc advancing \(j>0\) phases advances an even number and closes a walk of length \(1+2h-j\) by the complete joins. Hence \(j\le2h-q\le2\). Only within-phase arcs and arcs advancing two phases are possible, and the latter, called shortcuts, require \(q=2h-2\). With shortcuts, heaviness and (6) imply \(q>h\). The number of shortcuts leaving a phase equals the number entering it, by summing equal internal in- and outdegrees there. Thus on each shore every phase starts a shortcut if any does. Two shortcuts whose starting phases are at cyclic distances at least three in both directions would give a return of length \(2h-2\), by joining them across the two positive gaps with complete cross joins. Consequently shortcuts cannot occur on both shores (take starts three apart), and on a single shore they can occur only if \(h\le3\) (otherwise take starts four apart). Composable successive shortcuts are also forbidden, using the remaining \(2h-4\) cross steps.

With no shortcuts apply the substitution argument. Otherwise write \(b_0=m/h,\ c_0=l/h\), taking the first shore to have shortcuts. The other shore gives \(1+qs\le c_0\) by applying the smaller-order bound inside a phase. We claim
\[
                         1+qr\le(q+1)b_0/2 .                    \tag{49}
\]
This follows immediately if \(2r\le b_0-1\). Otherwise every vertex is incident with a shortcut, since two disjoint sets of \(r\) internal neighbors cannot fit inside its phase. In one phase partition the vertices into shortcut heads \(P\) and tails \(T\). They are disjoint by noncomposability and both nonempty by the balanced counts. Heads have all \(r\) internal exits in the phase and tails have all \(r\) internal entrances there. The smaller-order bound on \(P\) and on the reversal of \(T\) gives
\[
 q(r-|T|)\le |P|-1,\qquad q(r-|P|)\le |T|-1 .
\]
Summing proves (49). It follows that \(d/m\ge1/(2h)\), \(f/l\ge(h-1)/h\). On the whole interval \(2\le h\le3\) one has \((h-1)/2-(h-2)^2=(3-h)(2h-3)/2\ge0\). This gives (47) again. This proves (48). \(\square\)

Consequently (13) is strict in its first comparison for a lexicographic minimum with two cells. In the counts (44) it is already strict. Even this refinement does not detect the mixed triangle there.


## 9. Exact checks and closing status

The [standalone verifier](verify_astra_datg71.py) uses integer arithmetic and rational numbers from the Python standard library. From the repository root run

```bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg71_two_cell_bipartite_and_low_color_quotient_ch_allq/verify_astra_datg71.py
```

The computations serve as finite regression tests. The uniform proofs are in §§1–8. In particular the group enumeration does not verify the critical product classification, and the formal tests on hypothetical failures do not establish their realizability.

| Check | Finite scope |
|---|---|
| Bipartite returns | All four states per pair on \(2\times2\) and all three oriented states on \(2\times3,3\times3\). The 20,668 graphs compare integer traces with shortest returns. |
| Bipartite inequalities | 2,644 stationary-law tests with uniform or varying vertex weights, 26 sum equalities, 38 equitable cases, 68 further cyclic models through cutoff 18 and 99 odd members of the (P9) family. |
| Product extraction | Every ordered nonempty pair with proper product in \(S_3\) and the dihedral group of order eight. Both period sides and all subgroups are available. The checks cover 1,627 and 20,940 products respectively. |
| Classification and growth | Seven exceptional size rows, three type 2 patterns and 87,360 possible counts for the type 2A parity calculation. There are 24 heavy two-orbit tests using \(S_3\times C_h\times C_{q+1}\), with 284 checks of growth inequalities including subsets without stabilizer invariance. |
| Three colors | Independent enumeration of game vertices on 22,599 triangle, 4,753 star and 21,886 path matrices. The tests include zero parameters, the explicit dual combinations, weak feasibility and positive boundary laws. These signed integer grids need no graph realization. |
| Families | 76 satellite graphs including negative controls, 10 regular reductions, 13 phase constructions and 960 quotient instances of (18). Stable colors are recomputed by directed refinement on the graphs. |
| Prescribed order | Nine smaller free models of the joins in Theorem 7.4, with exact commutator and module checks. The 1,047 formal tests cover every residue through cutoff 32 for each eligible dimension two and three. |
| Mixed returns | 199 arithmetic instances of (44) and six explicit graphs. The latter check the two kinds of subgraphs separately and exhibit a mixed triangle in their union. |

For the direct prime checks the verifier closes each pair under exterior vertices distinguishing two current members. A proper terminal closure would be a module. For the larger phase graphs it checks the distinct forward neighborhoods used in the proof. For the regular reductions it runs the pair test through core size 125, and for (44) when the cell size is below 300. Where a construction has known symmetries, a return search can use representatives. In the phase models these are representatives for each copy under simultaneous label translation and rotation by one full sequence of phases. In (41)–(42) the finite inputs are cycles, so independent inner rotations and outer rotations are transitive on the core and lift to each satellite type.

**What is settled.** Every bipartite graph in the stated class passes, and (13) excludes the whole independent (P9) region. Two simultaneous heavy directions alone do occur. Every finite two-orbit action passes by §§3–4. A lexicographic minimum at order \(1\bmod q\) would have at least three stable colors. At any residue a two-color minimum would have internal arcs and obey (31)–(37) and (48). A three-color minimum would have all three unordered pairs present and obey (38).

**What remains.** The results do not exclude every non-bipartite two-color minimum at other residues or every three-color minimum. The tests in §5 decide a supplied quotient, leaving the realizability question for failing data. In particular the free realizability of (44) is unresolved. Theorem 7.4 explains the distinction between an order-minimal exclusion and closure of a whole order class. Even with a prescribed order residue, symmetric heavy off-diagonal data and strictly passing proper principal games, universal closure for two stable colors would prove the regular directed girth conjecture at that cutoff. The same equivalence holds for three stable colors in its stated range. No counterexample to weighted CH is obtained here.
