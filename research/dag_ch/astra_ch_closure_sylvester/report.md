# The full Sylvester Jacobian and the two-step CH bound

**[PROVED] Every nonzero generic Eulerian kernel matrix has rank at least three.** Section 1 excludes rank two, including over the algebraic closure of the parameter field. Section 2 gives an exact reduction of the all-rank problem to selecting incoming and outgoing variables on arbitrary oriented graphs. It preserves kernel and cokernel dimensions under a balancing lift, up to the number of layers.

**[OBSTRUCTION]** First-order injectivity fails by an unbounded amount even on QFree(4). The full map recovers all those dimensions on the examples in Section 3. Section 4 disproves a direct rank bound for the finite-skew games at both requested coefficients. The games themselves satisfy the desired sign on those examples.

**[CONJECTURE]** Generic injectivity in ranks at least three on arbitrary Eulerian QFree(2), or even QFree(4), remains open here. So do weighted-Eulerian CH(4) and unrestricted CH(3), CH(4) and CH(q). These are paper arguments and finite checks. No new Lean verification is claimed.

## Setup and evidence

Write \(i\to j\) for an arc of a finite oriented graph, \(A\) for its arc set or indicator matrix, \(O_i,I_i\) for the out- and in-neighborhoods, \(H=H_2\) for the union of one- and two-step ordered pairs, and \(m=|A|\). QFree(\(q\)) forbids directed cycles of length at most \(q\). There are no loops or opposite arcs. Eulerian means \(d_i^+=d_i^-\) at each vertex.

Use independent indeterminates over \(\mathbb Q\) in every diagonal and arc position of \(X,Y\), with all other entries zero. Both matrices and all their principal submatrices are invertible by the diagonal monomial. The map and kernel coordinates are
\[
 \Phi(P,Q)=PY+XQ,\qquad
 Z=X^{-1}P=-QY^{-1},\qquad XZ,\ ZY\ \text{supported on }A .
\]
The inputs are supported on \(A\). The output lies in the coordinate space on \(H\). Write \(\nu(G)=\dim\ker\Phi\). Then
\[
 \dim\operatorname{coker}\Phi=|H|-2m+\nu(G).
\]
Full rank would give the premise of [the existing Lean implication](../../../LeanCH/DATG/HalfRadius.lean#L1028) on QFree(4). The weaker bound \(\dim\operatorname{coker}\Phi\ge\nu(G)\) would suffice too.

### [PROVED] Diagonal normalization and the tied kernel

Left-multiply by \(D_X^{-1}\) and right-multiply by \(D_Y^{-1}\). This replaces \(X,P\) by \(D_X^{-1}X,D_X^{-1}P\), and \(Y,Q\) by \(YD_Y^{-1},QD_Y^{-1}\). It preserves \(Z\) and every allowed support. The normalized arc parameters are independent over the diagonal field. The diagonal ratios in the Laurent expansion supply no extra independent grading. Both diagonals can be fixed to the identity.

If \(X=Y=D+B\), take \(P=BD^{-1}, Q=-D^{-1}B\). The two products cancel, each up to sign being \(B+BD^{-1}B\). Thus every nonzero tied arc matrix gives a defect.

The [Gate B log](../colab_ch_closure_gates/gate_b.log), [driver](../colab_ch_closure_gates/gate_b_sylvester_rank.py) and [summary](../colab_ch_closure_gates/gate_b_summary.json) record 8,072 exhaustive cases and 765,698 search evaluations, of which 578,970 had slack at most two. The search can revisit a graph. The second prime retests apparent failures. All 3,743 tied samples failed. One full modular minor certifies generic rank in characteristic zero for its graph.

## 1. Factoring a putative kernel

Write \(Z=UV^\top\) with both factors of column rank \(r\). Put
\[
 C=XU,\qquad D=Y^\top V,\qquad
 I=\operatorname{rowsupp} U,\quad J=\operatorname{rowsupp} V,\quad
 R=\operatorname{rowsupp} C,\quad S=\operatorname{rowsupp} D .
\]
Here \(I,J\) without subscripts denote supports. Both \(CV^\top,UD^\top\) are arc-supported. Define
\[
 L_X=\sum_i\operatorname{rank} U_{\{i\}\cup O_i},\qquad
 L_Y=\sum_j\operatorname{rank} V_{\{j\}\cup I_j},\qquad
 \Delta_X=L_X-|I|-|S|,\quad\Delta_Y=L_Y-|J|-|R|.
\]
Subscripts on factors select rows. Write \(\partial^- B\) for the vertices outside \(B\) with an arc into \(B\).

### [PROVED] 1.1. A cut and a parameter count at every rank

If \(B\ne\varnothing\) and \(B\times T\subseteq A\), then \(B\cap T=\varnothing\) and
\[
 |B|\,|T|\le e(B,\bar B)=e(\bar B,B)\le |B|\,|\partial^-B|.
 \tag{1}
\]
In particular \(\Delta_X,\Delta_Y\ge0\). Choose dual coordinates making \(r\) independent rows of \(U\) the coordinate vectors, preserving the pairing with \(D\). Partition \(I\) by first nonzero coordinate and \(S\) by last nonzero coordinate. Each \(I_a\) is nonempty and \(I_a\to S_a\) is complete, since the dot product has just one nonzero summand. In each closed out-neighborhood, representatives of distinct first-coordinate classes are independent by echelon form. Thus
\[
 L_X\ge\sum_a (|I_a|+|\partial^- I_a|)\ge |I|+|S|.
\]
Reverse the graph and interchange roles for \(L_Y\).

Let \(N=2(n+m)\) count the independent parameters, and let \(F\) be the field generated over \(\mathbb Q\) by the four factors \(U,V,C,D\), after any chosen basis and scale normalization. Given the factors, \(XU=C\) imposes exactly \(L_X\) independent affine linear equations on the allowed entries of \(X\), separately in each row. The transposed equation for \(Y\) imposes \(L_Y\) more on separate variables. Solve for pivot variables over \(F\). The factor entries together with at most \(N-L_X-L_Y\) entries of \(X,Y\) generate a field containing all \(N\) independent parameters. Consequently
\[
 \operatorname{trdeg}_{\mathbb Q} F\ \ge\ L_X+L_Y.                 \tag{2}
\]
This allows the factors themselves to depend on all parameters.

For rank one make one nonzero entry of \(U\) and one of \(V\) equal to 1, scaling \(Z\) accordingly. At most \(|I|+|J|+|R|+|S|-2\) parameters remain, contradicting (2). This recovers the rank-one exclusion from [the earlier strategy, §2](../astra_wave10_v11_strategy/report.md).

### [PROVED] 1.2. Rank-two line counting lemma

Assume \(r=2\). Label nonzero rows of \(U,C\) by their projective lines and nonzero rows of \(V,D\) by the lines annihilated by those rows under the pairing. Two opposite-side nonzero rows pair to zero exactly when their labels agree. Write \(\mathcal U,\mathcal V,\mathcal C,\mathcal D\) for the four label sets. Put
\[
 k=|\mathcal U|\ge2,\qquad l=|\mathcal D|\ge2,\qquad
 F_0=\mathcal U\setminus(\mathcal C\cup\mathcal D),\quad u=|F_0|.
\]
Then
\[
 \boxed{\Delta_X\ge l-2+u.}                                      \tag{3}
\]

**Proof.** Let \(i=|I|,s=|S|\), and denote classes by \(I_a,S_a\), with an absent class empty. For every \(a\), the join \(I_a\to S\setminus S_a\) is complete. Every vertex in \(I\cap S\) has the same label on the two sides by the zero diagonal. If two such vertices had different labels, they would form a digon. Thus the overlap uses at most one label.

Call a vertex mixed if its closed out-neighborhood meets at least two classes of \(I\). Let \(b=|\partial^- I|\), let \(e\) count mixed vertices outside \(I\), let \(b_a\) count exterior predecessors seeing just class \(a\), and let \(c_a\) count mixed vertices in \(I_a\). Write \(c=\sum c_a\). Then
\[
 b=e+\sum b_a,\quad L_X=i+b+e+c,\quad \Delta_X=b+e+c-s.           \tag{4}
\]
Every \(a\in F_0\) has \(c_a\ge1\). Otherwise \(C_{I_a}=X[I_a,I_a]U_{I_a}\) is nonzero by principal invertibility, and each nonzero row has label \(a\), contradicting \(a\notin\mathcal C\).

Every vertex of \(I\) sends to at least \(l-2\) distinct vertices of \(S\setminus I\). At most its own label and the possible overlap label have been lost. Some vertex sends to at least \(l-1\), by using a vertex of the overlap if it exists. Hence \(bi\ge e(I,\bar I)>(l-2)i\), so \(b\ge l-1\).

By (1) on \(I_a\), for \(a\in\mathcal U\),
\[
 s-|S_a|\le|\partial^- I_a|\le e+b_a+c-c_a .
\]
An internal predecessor outside \(I_a\) sees its own class and \(a\), accounting for the last two terms. Summing, with \(E_0=|S\setminus\bigcup_{a\in\mathcal U} S_a|\), gives
\[
 (k-1)\Delta_X\ge(k-2)b+E_0,\qquad E_0\ge l-k+u .
\]
Using \(b\ge l-1\) yields \((k-1)\Delta_X\ge(k-1)(l-2)+u\). Integrality proves (3) for \(u=0,1\).

Suppose \(u\ge2\). Put \(x_a=|I_a|/i\). Each vertex in a class of \(F_0\) sends to all \(S\), hence to at least \(l-1\) exterior vertices. On the incoming side, each of the \(b_a\) single-class exterior predecessors can hit at most \(|I_a|\) members of \(I\). Counting the cut in both directions gives
\[
 b\ \ge\ l-2+\sum_{a\in F_0}\big[x_a+b_a(1-x_a)\big].           \tag{5}
\]
For any nonempty \(G_0\subseteq F_0\), apply (1) to \(\bigcup_{a\in G_0} I_a\to S\), and upper bound its exterior predecessors as in the single-class count. This gives
\[
 s\le e+\sum_{a\in G_0}b_a+c-\sum_{a\in G_0}c_a,\qquad
 \Delta_X\ge b+\sum_{a\in G_0}(c_a-b_a).                         \tag{6}
\]
If some \(b_a=0\) on \(F_0\), take all such labels for \(G_0\). Each positive \(b_a\) contributes at least 1 in (5), and each zero contributes at least 1 in (6). Otherwise let \(p=\min_{a\in F_0} b_a\ge1\). Since \(\sum_{F_0}x_a\le1\), (5) gives \(b\ge l-2+u+(p-1)(u-1)\). Take a singleton attaining \(p\) in (6). The resulting lower bound \(b+1-p\) is at least \(l-2+u\). This completes the proof.

### [PROVED] 1.3. Exclusion of rank two

Let \(K=|\mathcal U\cup\mathcal V\cup\mathcal C\cup\mathcal D|\). Applying (3) forward and backward gives
\[
 \Delta_X+\Delta_Y
 \ge |\mathcal D|+|\mathcal C|-4
   +|\mathcal U\setminus(\mathcal C\cup\mathcal D)|
   +|\mathcal V\setminus(\mathcal C\cup\mathcal D)|
 \ge K-4.                                                       \tag{7}
\]
Use \(U\mapsto UB,\ V\mapsto VB^{-\top}\), and the corresponding changes in \(C,D\), to make two independent rows of \(U\) the two coordinate vectors. All labels transform by the same projective action. In the reverse application of (3), taking annihilators interchanges the two conventions by a common bijection of label sets. Scale \(V,D\) together to make one nonzero coordinate of \(V\) equal to 1. This scales the kernel and leaves every support and label equality unchanged.

At most \(K-2\) scalar parameters specify the remaining projective lines. For example use \((1,t)\) and the exceptional coordinate line, with annihilator representatives \((-t,1)\) and the other coordinate line. Given the lines, one amplitude per nonzero row suffices, and three amplitudes are fixed. Therefore
\[
 \operatorname{trdeg}_{\mathbb Q}F\le |I|+|J|+|R|+|S|+K-5 .
\]
Equations (2) and (7) demand at least one more parameter. This contradiction excludes every rank-two \(Z\), with no connectivity, regularity or higher-girth hypothesis.

### [PROVED] 1.4. A restriction on all remaining ranks

Choose a nonzero kernel of minimum rank \(r\) over the algebraic closure. In dimension \(r\) label the two sides by their ordinary projective directions in mutually dual spaces. Let \(a\) count distinct directions among \(U,C\) and \(b\) among \(V,D\). Then
\[
  0\le\Delta_X+\Delta_Y\le (r-1)(a+b)-2r^2.                    \tag{8}
\]
In particular rank three needs at least nine directions across the two sides.

First, the linear conditions on \(T\in\operatorname{Mat}_r\) that \(CTV^\top,UTD^\top\) vanish off \(A\) have solution space exactly the scalars. Otherwise subtract an eigenvalue times the identity from a nonscalar solution. The resulting nonzero singular matrix gives a smaller nonzero kernel \(UT'V^\top\).

Take the normalized **vectors** of 1.3 with \(r\) basis rows instead of two. Apply a fully generic \(B\) and an extra independent nonzero scalar on the dual side. The transformed vectors recover \(B\) from those \(r\) rows and the extra scalar by undoing \(B\) and inspecting the fixed coordinate. This adds \(r^2+1\) to their transcendence degree. Among the \((r-1)(a+b)\) affine direction coordinates of the transformed vectors, at least \(r^2-1\) independent conditions hold. Indeed the forbidden pairings vanish. Varying all primal vectors by right multiplication by \(1+tT\) and leaving the dual side fixed gives derivatives precisely the linear conditions above, up to nonzero factors from normalizing representatives. The derivative of a normalization factor multiplies a zero pairing. Thus the Jacobian in direction coordinates has rank at least \(r^2-1\).

For clarity, at a characteristic-zero point of \(M\) coordinates with polynomial relations of Jacobian rank \(h\), the transcendence degree is at most \(M-h\). Choose a transcendence basis from the coordinates. Each coordinate derivation on the rational function field extends to its finite algebraic extension by differentiating minimal polynomials, whose derivatives are nonzero by separability. The resulting derivative vectors are independent on the basis coordinates and annihilated by the Jacobian. This proves the bound. Adding the four support sizes for amplitudes, subtracting \(r^2+1\), and using (2) proves (8).

**[OBSTRUCTION]** In dimension three a covector can annihilate many different lines. The single-label counting step of 1.2 no longer applies. Inequality (8) is compatible with large configurations and does not establish injectivity.

## 2. Exact transfer of kernel dimension to arbitrary graphs

### [PROVED] 2.1. The precise arm selection problem

On any oriented graph \(B\) write \(t_i=d_i^+-d_i^-\), \(k_i=\min(d_i^+,d_i^-)\) and \(t_i^\pm=\max(\pm t_i,0)\). Keep **all** parameters of \(X,Y\). From column \(i\) of \(P\) and row \(i\) of \(Q\) select \(k_i\) input variables each. Let \(\kappa(B)\) be the smallest nullity over those selections. For \(T,S\subseteq V(B)\) set
\[
 K_{T,S}=\{Z:\operatorname{supp} Z\subseteq T\times S,\quad
                 XZ,ZY\text{ supported on } A(B)\}.
\]
Then
\[
 \boxed{\kappa(B)=\max_{T,S}\left(\dim K_{T,S}
           -\sum_{i\in T}t_i^+-\sum_{j\in S}t_j^-\right).}       \tag{9}
\]

Here is the linear selection argument. For a list of vector spaces \(W_i\) inside one ambient space, one independent representative per occurrence exists if each sublist spans at least its size. Induct on the list size. A nonempty proper tight sublist can be solved first, then quotient by its span. The condition in the quotient follows by adjoining that sublist. In the absence of a proper tight sublist, take any nonzero vector from the first space and quotient by its line. Every remaining nonempty sublist had at least one unit of slack. The empty and singleton cases are immediate. For maximum shortfall \(d\), add the same new \(d\)-dimensional summand to every space. Project the resulting independent representatives back, losing at most \(d\) ranks. A sublist with shortfall \(d\) precludes doing better.

Use \(k_i\) copies of the image space of each input group. A worst shortfall may include all copies of each group it uses. A nonzero minor of representatives expands multilinearly into coordinate minors, one of which is nonzero. The chosen independent coordinate columns are distinct and can be padded to their quotas. This also proves that generic subspaces of the prescribed dimensions attain the optimum. For \(Q\)-rows \(T\) and \(P\)-columns \(S\) the full group kernel is exactly \(K_{T,S}\), since multiplication by the invertible matrices preserves the respective zero rows and columns. Subtracting the excess group sizes gives (9). Including a zero-quota group cannot improve the shortfall.

Equivalently impose on \(Z\) independent generic tests, \(t_i^+\) on row \(i\) ignoring coordinate \(i\) and \(t_j^-\) on column \(j\) ignoring coordinate \(j\). The nullity remaining is \(\kappa(B)\). Indeed the map from an allowed \(Q_i\) to \((Q_iY^{-1})_{\ne i}\) is injective. Otherwise \(Q_i\) is a multiple of row \(i\) of \(Y\), with zero diagonal entry, hence zero. Thus generic tests induce generic linear functionals on this input group. The column argument uses \(X^{-1}\) in the same way. All tests are independent over the internal parameter field.

### [PROVED] 2.2. A balancing construction with exact nullity

For any fixed \(q\ge2\) and QFree(\(q\)) graph \(B\) of order \(n\ge1\), let \(k=\sum t_i^+=\sum t_j^-\). Pair positive and negative units in any order \((i_s,j_s)\), \(1\le s\le k\). Put \(M=k+1,\ h=qM+1\). In each of \(h\) cyclic layers place \(B\). From each layer to the layer \(s\) ahead put all pairs for \(1\le s\le M\), except the single pair \(i_s\to j_s\) for \(s<M\). Denote the graph by \(G\). Then
\[
 \begin{aligned}
 \nu(G)&=h\,\kappa(B),\\
 |H(G)|-2|A(G)|&=h\big(|H(B)|-2\sum_i k_i\big),\\
 \dim\operatorname{coker}\Phi_G
   &=h\big(|H(B)|-2\sum_i k_i+\kappa(B)\big).
 \end{aligned}                                                   \tag{10}
\]
Moreover \(G\) is Eulerian and QFree(\(q\)). Indeed the missing arcs change the imbalance by \(-t_i\), and a walk of at most \(q\) steps using a positive shift cannot wrap. A missing pair at shift \(s\) is filled through an internal successor of \(i_s\), which exists since \(t_{i_s}>0\). At shifts \(M+r,\ 1\le r\le M\), use the complete shift \(M\) followed by \(r\). Every target has a predecessor at shift \(r\), including when \(n=1\) since then there are no holes. All \(2M\) cross shifts of \(H\) are complete. Counting and using \(\sum k_i=|A(B)|-k\) proves the second identity.

**Lower bound on nullity.** For fully generic matrices, restrict \(Z\) to diagonal layer blocks. Its internal constraints are those on \(B\). A hole at \((a,i_s)\to(a+s,j_s)\) tests row \(i_s\) of block \(a\) by the cross column of \(Y\), and column \(j_s\) of block \(a+s\) by the cross row of \(X\). Exactly the corresponding one coordinate is missing in each test. The coefficients are disjoint indeterminates and every block gets precisely the tests of 2.1. This yields \(h\kappa(B)\) independent kernel dimensions.

**Upper bound.** Specialize the internal blocks \(X_0,Y_0\) independently generically in every layer. Give \(X\) identity blocks on shift \(M\) and give \(Y\) zero there. The constant matrices are invertible since the product of all internal diagonal parameters occurs uniquely in each determinant. Give both matrices \(\epsilon\) times independent generic blocks on the permitted cells of shifts \(1,\ldots,M-1\). Use formal Laurent series in \(\epsilon\). For a kernel element with integral entries write \(Z=Z_0+\epsilon Z_1+\cdots\), where subscripts here denote coefficients. The constant term of \(ZY\) implies that \(Z_0\) uses only shifts \(0,\ldots,M\), since \(Y_0\) is block diagonal and invertible. In \(XZ\) the constant term at \(M+r\) now forces the shift-\(r\) blocks of \(Z_0\) to vanish for all \(1\le r\le M\). Only the identity at shift \(M\) contributes there.

Next the perturbation term \(Z_0 Y_1\) uses only shifts \(1,\ldots,M-1\). Hence \(Z_1\) again uses only \(0,\ldots,M\). The same argument at \(M+r\) in \(XZ\) makes \(Z_1\) block diagonal, since \(X_1 Z_0\) also has only the smaller shifts. At first order the holes thus test \(Z_0\) with precisely the independent functionals above. Its internal equations hold already at order zero.

A Laurent subspace of dimension \(d\) has \(d\) integral elements with independent constant terms. Scale one nonzero element to minimum valuation zero, choose a coordinate with unit entry, and induct on the codimension-one subspace with that coordinate zero. Thus the specialized nullity is at most \(h\kappa(B)\). A specialized nonzero minor is generically nonzero, proving (10).

**[PROVED] Consequence.** At each fixed girth threshold the universal Eulerian assertion is equivalent to \(\kappa(B)=0\) for every \(B\) in that class. One direction uses (10), the other the fact that all coordinates are selected when \(B\) is Eulerian. This distinguishes existence of a coordinated selection from the arbitrary-arm assertion refuted in [the earlier report](../astra_wave10_v11_strategy/report.md). If the maximum in (9) is positive, (10) gives the exact unused codomain as well as the defect.

### [PROVED] 2.3. A minimal violation must survive both rank and cut tests

Suppose a pair \(T,S\) has strictly positive excess in (9). Even over the algebraic closure, \(K_{T,S}\) must contain a matrix of rank at least three. Indeed the tests of 2.1 leave a nonzero subspace by dimension alone. Embed any one nonzero survivor in a single layer of the generic lift of 2.2, using that layer's tests. Its rank is unchanged. A survivor of rank one or two contradicts 1.1 or 1.3 on the lift. This argument can be made over the larger field of all lift coefficients, since all ranks and dimensions of the original linear systems are invariant under field extension. If every original element had rank at most two, all size-three minors of a general linear combination of a basis would vanish identically over the infinite base field and still vanish after extension.

Now choose an inclusion-minimal positive pair. Let \(f_i\) be the dimension of the projection of \(K_{T,S}\) to row \(i\), and \(g_j\) that to column \(j\). Removing a row or column reduces the dimension by exactly the corresponding projection dimension, so
\[
 f_i>t_i^+\quad(i\in T),\qquad g_j>t_j^-\quad(j\in S).
\]
For \(j\in S\) let \(W\subseteq T\) be the union of the supports of its projected column vectors. Then
\[
                  |\partial^-W|+g_j\le d_j^- ,
           \qquad |\partial^-W|<k_j .
\]
Indeed \(X_{V\setminus I_j,W}\) kills the entire projection and its kernel contains a full-support vector, by avoiding finitely many proper coordinate hyperplanes over an infinite field. Its generic rank equals the matching number, by determinant expansion with distinct variables. The maximum Hall deficiency on the column side is attained by the entire column set. To see this, the matching number is the number of columns minus the maximum deficiency, by adding that many universal right vertices and applying Hall's theorem. If a proper subset attained that deficiency, deleting an outside column would lower the rank, impossible for a full-support dependence. Thus the rank equals the number of neighboring rows, namely \(|(W\cup\partial^-W)\setminus I_j|\). Subtract from \(|W|\) to obtain the bound. The row dual uses the exterior out-boundary.

Consequently every active index has \(k_i>0\). Choose a minimum active \(k_j\), say on the column side. Every vertex of \(W\) has indegree at least \(k_j\), so each has a predecessor in \(W\). The support contains a directed cycle, of length greater than \(q\) on QFree(\(q\)). The row case follows by reversal. These are simultaneous necessary conditions on the same positive pair, including for non-Eulerian bases.

## 3. Polynomial tests, specializations and the first-order obstruction

### [PROVED] 3.1. Consistent positive lengths give actual generic injectivity

Suppose each arc has a positive integer length so that any one- or two-arc walks with the same ordered endpoints have the same total length. For **any** selection of \(k_i\) incoming \(P\)-coordinates and \(k_i\) outgoing \(Q\)-coordinates as above, the restricted Jacobian is injective. This strengthens the counting conclusion obtained by unrolling in the earlier Theorem C. Repeating indeterminates at different times in an unrolling would require justification for a generic rank conclusion.

Scale every arc entry of \(X,Y,P,Q\) by \(z^{\ell_{ij}}\), leaving diagonals alone. A kernel relation remains a polynomial identity, since each output cell gets a common factor. Over the original rational function field, \(\det X(z)\) and \(\det Y(z)\) are coprime. A root of the former is algebraic over the \(X\)-parameter field, and the diagonal monomial of the latter survives evaluation there with coefficient 1 in the independent \(Y\)-variables. Thus the rational matrix
\[
 Z(z)=X(z)^{-1}P(z)=-Q(z)Y(z)^{-1}
\]
is polynomial by the two adjugate expressions. It is nonzero if the original relation was nonzero, by evaluation at 1.

Choose a row or column incident to \(Z(z)\) with smallest \(k_i=d\). Such indices have \(k_i>0\), by the two equations and invertibility. By transposing and reversing if needed, take a column \(j\). With \(W\) the active rows, we have a relation
\[
 X(z)_{:,W} f(z)=\sum_{i\in B_j} p_i z^{\ell_{ij}}e_i,\qquad
 |B_j|=d,\qquad d_v^-\ge d\quad(v\in W),                         \tag{11}
\]
where \(B_j\) is the selected incoming set, the \(p_i\) are scalars, and \(f\ne0\) is polynomial.

For any fixed degree bound on \(f\), (11) is a finite homogeneous linear system in its coefficients and the \(p_i\). To prove full column rank, choose distinct nonzero rational numbers \(z_1,\ldots,z_d\) and independent generic test rows \(a_1,\ldots,a_d\). In each column \(v\in W\) set the diagonal to 1 and choose \(d\) incoming parameters to solve
\[
 a_b X(z_b)_{:,v}=0\qquad(1\le b\le d),
\]
setting the other incoming entries to zero. This is possible since the coefficient matrix on the chosen predecessors \(i\) has entries \(a_{bi}z_b^{\ell_{iv}}\) with distinct nonzero determinant monomials. Set all remaining columns to their diagonal unit vectors. Applying the tests to (11) kills all \(p_i\) by the same determinant argument on \(B_j\). Now \(X(0)=1\) as a matrix, so \(f=0\). This specialization certifies full generic rank for every fixed bound, including the degree of any proposed solution. This proves injectivity.

### [PROVED] 3.2. A specialization on the Mersenne cores

For modulus \(2^b-1\), \(b\ge3\), and steps the \(b\) binary powers, take \(X=1+A,\ Y=1\), where 1 denotes the identity. At target \(j\), the strict second row \(j-s-t\) for two distinct steps \(s,t\) gives
\(Q_{j-s,j}+Q_{j-t,j}=0\).
Indeed distinct sums have two distinct bits, are below the modulus and have a unique unordered representation. A repeated step gives a single bit modulo the modulus. The pair sums force all \(b\) unknowns zero in characteristic different from two, then \(P=0\). This applies to \(D_{15}\) and \(D_{31}\) even though summing the shortcut length identities around the doubling orbit precludes positive lengths.

### [OBSTRUCTION] 3.3. The first Laurent coefficient can lose arbitrarily many dimensions

Use \(X=1+\epsilon L,\ Y=1+\epsilon R\) and let \(\pi\) restrict to \(H\setminus A\). The leading system after eliminating the arc equations is
\[
 \mathcal L(P)=\pi(PR-LP)=0 .
\]
More precisely, put \(Q=-P+\epsilon W\). Then the original equation divided by \(\epsilon\) is \(W+PR-LP+\epsilon LW=0\). Its arc projection solves uniquely for \(W\) as a power series in terms of \(P\), because the coefficient on \(W\) has constant term the identity. Consequently \(\mathcal L\) is a necessary first test. Higher coefficients can kill its kernel.

In (10) take \(B\) to be the transitive tournament on \(n\) ordered vertices. Then
\[
 \boxed{\ \dim\ker\mathcal L_G
     = h\left[\binom n2-\left\lfloor n^2/4\right\rfloor\right],
          \qquad \nu(G)=0.\ }                                   \tag{12}
\]
Here \(\mathcal L_G\) is generic. For the lower bound use \(P\) only on internal arcs. Internal products stay on arcs, since the base is transitive. Only the \(hk\) holes can give constraints, and \(k=\sum_i(n-1-2i)^+=\lfloor n^2/4\rfloor\) with indices starting at zero. For the upper bound give \(L\) just identity blocks at shift \(M\), and give \(R\) only smaller positive shifts. Looking at shifts \(M+r\) from \(r=M\) down to 1 kills all shift-\(r\) inputs. The term from \(PR\) there uses only larger shifts of \(P\). At the hole \((i_s,j_s)\) put a single unit in the corresponding column of \(R_s\) at a successor of \(i_s\), using distinct successors for the different occurrences of that tail. This is legal since \(t_i^+\le d_i^+\), and the resulting \(hk\) coordinate tests on internal inputs are independent. The full nullity follows from 3.1 on the base (take lengths \(j-i\)) and (10). Thus even with independent normalized weights, a proof using only order one cannot work.

### [PROVED] 3.4. A second check on the old local matching obstruction

For the Eulerian D21 blowup, each of \(h>4k\) cyclic layers has vertices \(E,F_1,\ldots,F_k,L\), with internal \(E\to F_i\to L\). Shifts 1 through \(k\) are complete except \(E\to L\). Balance follows since the \(k\) lost external arcs at \(E,L\) compensate their internal imbalances. No short walk wraps. The lengths \(3s+\tau_{\rm head}-\tau_{\rm tail}\), with types \(0,1,2\) and layer shift \(s\), obey 3.1. For this graph
\[
 \dim\ker\mathcal L=(k-1)h,\qquad \nu=0.
\]
Internal inputs alone have \(2kh\) coordinates and only the \(E\to L\) cells of shifts \(0,\ldots,k\) can test them. This gives the lower bound. For an explicit witness let \(L_X\) here denote the arc matrix with weight 2 on each same-type, same-index shift-\(k\) edge and on \(E\to F_s\) at shift \(s\), \(1\le s\le k\). Let \(R_Y\) have weight 1 on \(F_s\to L\) at shift \(s\), and on internal \(F_1\to L\). All unspecified weights vanish.

Grade a cell by head type minus tail type. In the first-order operator with \(L_X,R_Y\), proceed in increasing grade from \(-2\) through 1. At shift \(k+r,\ 1\le r\le k\), the only surviving term of the current grade is \(-2\) times the corresponding shift-\(r\) input translated by \(k\) layers. All lower-grade cross inputs have vanished, and an internal input cannot reach this shift. Hence all cross inputs vanish. At grade 2 there are no input arcs. With \(u_{a,s},v_{a,s}\) the internal \(E\to F_s,F_s\to L\) variables, the remaining equations are \(u_{a,s}-2v_{a+s,s}=0\) and \(u_{a,1}=0\). They have the claimed nullity.

The same weights give a direct full-rank witness \(X=1+L_X,\ Y=1+R_Y\). At grades through 0 the high shifts first kill the cross \(Q\)'s, and the low shifts then kill the cross \(P\)'s. There are no internal variables there. At grade 1 the high shifts again kill the cross \(Q\)'s, while \(P_0=-Q_0\) internally, \(P_r=0\) for \(0<r<k\) and \(P_k(a)=-2Q_0(a+k)\). Here subscripts denote layer shifts. At grade 2, shifts \(k+s\) give \(P_k(a)_{E,F_s}=0\) for each \(s\), killing the internal \(E\to F_s\) variables. Shifts \(s\) now give \(2Q_0(a+s)_{F_s,L}=0\), killing the rest.

**[OBSTRUCTION]** No uniform column sparsity for \(Y\) suffices. For any vector \(v\) supported on the \(F\)'s of layer \(a\) with \(v^\top Y\) zero on all \(L\) columns, \(Z=e_{E_a}v^\top\) is allowed. Indeed each predecessor of \(E_a\) and \(E_a\) itself heads every internal \(F\), and all other possible targets of \(v^\top Y\) belong to \(O(E_a)\). With at most \(p\) nonzeros per column, the constraints from all \(h\) columns of type \(L\) have total rank across the individual layers at most \(hp\), by counting their nonzero entries. These spaces supply at least \(h(k-p)\) kernel dimensions for invertible \(X,Y\). Reversal interchanges \(E,L\) up to reversing the layer order, giving the row analogue for \(X\).

### [PROVED] 3.5. Finite tests where both shortcuts fail

The [verifier](verify_sylvester.py) also tests six Eulerian graphs deliberately combining the doubling obstruction and a positive first-order defect. Take \(h=15,31\) layers, all binary-power shifts modulo \(h\), and an internal transitive tournament on \(n=3,4,5\) types indexed from 0. At each shift omit a matching of pairs as listed in the function named hybrid_search, with the same omissions at every layer. In total the missing pairs give exactly the positive and negative imbalance units of the internal tournament. No same-type edge is omitted. Thus the same-type doubling orbit precludes positive lengths. As in (12), internal inputs alone force first-order defect at least \(h[\binom n2-\lfloor n^2/4\rfloor]\). The orders are \(45,60,75,93,124,155\). The first three graphs are QFree(3) and the last three QFree(4).

For reproducibility the specialization is invariant under layer translation. With indices \(i,j\) in a layer, put weight 1 at all same-type cross positions of \(X\), and set internal blocks of both factors to the identity. For each omitted pair \(i,j\) at shift \(s\), put 7 in \(X\) at \((i,j-1-p_j,s)\) and 7 in \(Y\) at \((i+1+q_i,j,s)\), where \(p_j,q_i\) count earlier occurrences of that head and tail in the iteration order. Other entries vanish. The program checks that all positions are allowed.

Over \(\mathbb F_{47431}\) the program checks a primitive \(h\)-th root and evaluates every character. Specifically, on inputs proportional to \(z^a\) in source layer \(a\), the \(PY\) column for \((i,j,s)\) has coefficients \(Y_{jl,t}\) in cells \((i,l,s+t)\), while the \(XQ\) column has coefficients \(z^t X_{li,t}\) in cells \((l,j,s+t)\). Shifts are reduced modulo \(h\). The extra factor occurs because the \(Q\) input starts \(t\) layers later. These character vectors form a basis by the Vandermonde determinant, so summing the mode ranks gives the entire Jacobian rank. The ranks in order are \(1110,1980,3120,2852,5084,7998\), all full. These finite certificates leave the general higher-rank question open.

## 4. What fails in the unrestricted lift

### [PROVED] 4.1. The rank budget that would imply the finite-skew inequality

Use the conventions of [Theorem E](../astra_wave10_v11_strategy/report.md) and [Carbon v11-T3](../carbon_wave10_v11_strategy/report.md),
\[
 E_c=(1+c)A+(1-c)A^\top-\tfrac12(H+H^\top),\quad
 v(E_c)=\max_{x\in\Delta}\min_i(E_cx)_i,\qquad r=E_c\mathbf1 .
\]
On QFree(4), \(2E_1=4A-H-H^\top\ge 1+4A-J_{\rm all}\), with 1 the identity matrix and \(J_{\rm all}\) all ones. On QFree(3), \(E_{3/2}\ge 1+3A-J_{\rm all}\) by checking arcs, reverse arcs, gaps and the diagonal. Thus the desired game signs would give the unrestricted bounds.

For \(c>1\) the sufficient signed inequality is
\[
 (c-1)\sum r_i^+\le(c+1)\sum r_i^-
 \quad\Longleftrightarrow\quad 2m-|H|=\sum r_i\le c^{-1}\sum |r_i|.
\]
Its universal unweighted form gives the weighted form by integer blowups, scaling and continuity. For positive integer multiplicities the original balls lift exactly, as there are no two-step returns, and positive rationals approximate weights with zeros. At positive value one could choose a probability vector with every row strictly positive, contradicting the weighted inequality. At \(c=1\) the displayed scalar inequality is tautological and alone cannot imply the game sign.

Since \(2m-|H|\le\nu(G)\), a direct attempt is to discard at most \(c^{-1}\sum|r_i|\) input dimensions and obtain injectivity. This requires
\[
                     \nu(G)\le c^{-1}\sum |r_i| .                \tag{13}
\]
The next construction rules it out even when the discarded subspace may be chosen arbitrarily. In contrast, the balance budget \(\sum|t_i|\) in (9) has a different origin and is not refuted by these graphs.

### [OBSTRUCTION] 4.2. Exact counterexamples for every rational \(c\ge1\)

Fix \(q\ge3\), \(h=2q+1\). Choose positive integers \(a,b,t\) and a nonnegative integer \(n\) with
\[
 (c+1)t=(c+\tfrac12)b,\qquad
 (c-\tfrac12)n=(c-1)(a+b),\qquad a>2(c+1)t .
\]
For \(c>1\) also choose \(g=(c+\tfrac12)t\) integral and \(n>q(2g+1)\). This is possible by clearing denominators in \(b,t\), then taking \(a+b\) a sufficiently large multiple of the denominator of \((c-1)/(c-\tfrac12)\). At \(c=1\) put \(n=0\).

Use \(h\) cyclic layers, each split into \(I,J,T,N\) of sizes \(a,b,t,n\) and one neutral vertex. Internal arcs are the complete joins \(I\to J,\ N\to T\), and, when \(n>0\), the circulant on \(N=\mathbb Z_n\) with steps
\[
               B=\{1,\ldots,g\}\cup\{2g+1\}.
\]
Take complete cross shifts 1 and 2 except for the rectangle \((I\cup J)\to T\) removed at shift 1 if \(n>0\), at shift 2 otherwise.

The graph is strongly connected via the neutral vertices. A walk of at most \(q\) steps using a cross arc cannot wrap. Inside \(N\) the sum of at most \(q\) steps is strictly between zero and \(n\), and no other internal cycle exists. Both steps together fill shifts 2 through 4 of \(H\) via a neutral middle, using shift 1 or 2 at each end. When shift 1 has holes they fill via \(N\to T\) inside the next layer. Within \(N\) the union of steps and sums is \([1,3g+1]\cup\{4g+2\}\), so the difference between ball degree and twice the degree is \(g\). Internally there are no other new pairs.

For the two complete cross shifts the baseline contribution to each row is zero. A missing arc subtracts \(c+1\) at its tail and adds \(c-1\) at its head, since the ball is unchanged. Thus the exact rows per layer are

| Vertices | Row of \(E_c\mathbf1\) |
| --- | --- |
| \(I\) | \((c+\tfrac12)b-(c+1)t=0\) |
| \(J\) | \(-(c-\tfrac12)a-(c+1)t\) |
| \(T\) | \((c-1)(a+b)-(c-\tfrac12)n=0\) |
| \(N\), when present | \(-g+(c+\tfrac12)t=0\) |
| neutral | \(0\) |

In fact \(v(E_c)=0\) here. Take the uniform distribution on the neutral vertices as the **row player**. In each column, exactly two neutral layers have arcs into it and two receive arcs from it. Exactly four neutral layers reach it in the ball and four are reached from it, with multiplicity between the two sums allowed. There are no internal neutral pairs. The resulting column values are all \( [2(1+c)+2(1-c)-4]/h=0\). The identical counts hold with the neutral distribution as column player. It gives zero in every row, proving equality.

**Exact nullity.** Every matrix \(Z\) supported on the \(h\) internal rectangles \(I\times J\) works. The closed predecessors of each member of \(I\) head all of that layer's \(J\). The closed successors of each member of \(J\) are all headed by each member of that layer's \(I\). Hence \(\nu\ge hab\).

For the reverse bound take \(Y=1\) and the following \(X\).

* Internally take the identity and, on \(N\) if present, add the permutation of step \(2g+1\).
* At shift 2 take the identity between corresponding layers. The possible holes at that shift do not touch this diagonal.
* At shift 1 for \(n>0\), use an \((a+b)\times n\) matrix of full column rank from \(I\cup J\) to \(N\), zero elsewhere. This is possible since \(n\le a+b\). For \(n=0\) take shift 1 zero.

Now \(P=-XQ\), with \(Q\) arc-supported. At shift 4 the equation kills shift 2 of \(Q\), then shift 3 kills shift 1 of \(Q\). The remaining \(Q\) is internal. The step \(2g+1\) translates \(B\) to a set disjoint from \(B\) without wrap. The non-arc equations on \(N\times N\) therefore kill all \(Q_{NN}\). The holes at shift 1 impose the injective rectangular matrix on \(Q_{NT}\), killing that block too. Only \(Q_{IJ}\) remains. This upper bound uses no invertibility of the specialized \(X\).

Writing \(D_*=b[(c-\tfrac12)a+(c+1)t]\), we have proved
\[
 \nu=hab,\quad |H|-2m=hD_*,\quad
 \dim\operatorname{coker}\Phi=h(ab+D_*),\quad
 \nu-\frac{\sum|r_i|}{c}=\frac{hb}{c}\left(\frac a2-(c+1)t\right)>0.
\]
At each fixed rational \(c\) the gap is unbounded as \(a\) grows. In particular the unused output dimension more than absorbs the entire kernel.

| \(c,q\) | \((a,b,t,n)\) | Order | Nullity | Allowance in (13) | Cokernel |
| --- | --- | ---: | ---: | ---: | ---: |
| \(1,4\) | \((13,4,3,0)\) | 189 | 468 | 450 | 918 |
| \(3/2,3\) | \((99,5,4,52)\) | 1,127 | 3,465 | \(7630/3\) | 7,280 |

**[CONJECTURE]** The actual inequalities \(v(E_1)\le0\) on QFree(4) and \(v(E_{3/2})\le0\) on QFree(3) remain unresolved by this calculation. Restricting to positive-value candidates, or explicitly crediting cokernel dimensions, would evade (13)'s obstruction.

## 5. Reproduction and scope

Run from the repository root

~~~sh
python3 -B -W error research/dag_ch/astra_ch_closure_sylvester/verify_sylvester.py
~~~

The [standalone verifier](verify_sylvester.py) uses only the standard library. It independently enumerates all nonempty labelled Eulerian oriented graphs of orders 3 through 6 with unit diagonals. It verifies full rank for independent weights at one deterministic specialization modulo 1,000,003 and singularity for tied weights. It checks (3) on 3,066 profiles at orders 3 through 5. For each partition of the active rows it includes every admissible target, assigning a fresh label if all active rows head that target, and takes as free every internally mixed class absent among targets. This maximizes the tested right side after moving \(|S|\) to the right. Adding a forced target raises \(|S|\) by one and loses at most one free class.

It compares (9) with explicit coordinate selections on all 729 labelled oriented graphs of order four. It checks full rank on Mersenne orders 15, 31, 63, and checks both maps on D21 orders 36, 65, 102 and transitive-base lifts of orders 39, 84, 145. Section 3.5 describes the six additional finite rank certificates. The two signed examples use actual adjacency bitsets, cyclic layer symmetry, integer pivot checks and rational arithmetic. Their large Jacobians are certified by the block elimination in 4.2. The program does not rerun the earlier time-limited search. No Colab runtime was started.
