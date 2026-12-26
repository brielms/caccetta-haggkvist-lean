# The diagonal, the distance hull and the volume of a directed neighborhood system

**Directed Algebraic and Topological Graph Theory · Pillar 19 · All integer cutoffs \(q\ge2\)**

## Abstract

Three polyhedral constructions retain different parts of a directed graph. The shifted covering game remembers which entry of each closed neighborhood is the tail. Its box truncation admits a local facet test and its probability sections admit substitution over the block masses. We compute a projective model, face polynomial and closed volume for one enlarged cyclic class. We give finite determinant and lattice formulas for arbitrary substitutions and tight intervals, including the full Hilbert bases of the homogenizations.

The distance hull has a unimodular triangulation. We give its face and lattice enumerators and evaluate both for independent cyclic classes. All three distance ranks are maximal. For the arc support, equality between tropical rank and girth on a strong graph characterizes complete cyclic joins and implies the weighted Caccetta–Häggkvist inequality. The tight interval has a different, explicit rank profile.

For numerical covering matrices we classify integrality and integral min–max duality. On a hypothetical induced-minimal failure the deletion certificates obey simultaneous signed complementary-minor inequalities. For neighborhood simplices we derive the mixed coefficients and Hessian inequality, and give a sufficient weighted criterion using monomials supported on rooted trees. Even the entire first-neighborhood volume polynomial can agree for two strong graphs with different optimal scores. The unrestricted all-\(q\) inequalities remain open.

## 1. Conventions and the game

A digraph \(D=(V,E)\) is finite, nonempty, simple and loopless. Use tail rows \(A_{ij}=[i\to j]\), \(n=|V|\), successors \(O(i)\), predecessors \(I(i)\), and closed forward and backward balls \(B_r^\pm(i)\). Write \(g\) for directed girth, infinite on an acyclic graph. The hypothesis \(\mathrm{QFree}(q)\) is \(g>q\), equivalently no positive closed walk of length at most \(q\), since a shortest closed subwalk is a cycle. In particular the graph is oriented. The interval \(I(n,d)\) has steps \(1,\ldots,d\) modulo \(n\). The tight case \(n=qd+1,\ d\ge1\) has girth \(q+1\) by summing forward steps and using \(q\) steps of size \(d\) followed by one unit step.

Write \(M=I+qA,\ J=\mathbf1\mathbf1^\top,\ \Delta=\{x\ge0:\mathbf1^\top x=1\}\). We distinguish five sets
\[
\begin{aligned}
 P=B_q(D)&=\{x\ge0:Mx\ge\mathbf1\}, & R&=P\cap[0,1]^V,\\
 Y&=\{y\ge0:M^\top y\le\mathbf1\}, & Q&=Y\cap\Delta,\qquad K=P\cap\Delta .
\end{aligned}
\]
Thus \(P\) is an unbounded polyhedron. The weighted assertion on this graph is
\[
 \min_i (Mw)_i\le w(V)\quad(w\ge0).                                      \tag{1}
\]
At \(w=\mathbf1\) this gives \(n\ge1+q\delta^+\), the contrapositive of the [literal predicate](../../../LeanCH/DATG/Core.lean#L318). The [soft-kernel predicate](../../../LeanCH/DATG/Core.lean#L401) has different data.

**Proposition 1 (thresholds).** Put
\[
 \gamma=\max_{x\in\Delta}\min_i(Mx)_i
        =\min_{p\in\Delta}\max_j(M^\top p)_j,\qquad
 \beta=\min_{x\in P}\mathbf1^\top x=\max_{y\in Y}\mathbf1^\top y=1/\gamma .
\]
Then (1) holds precisely when \(Q\ne\varnothing\), or \(\beta\ge1\). The set \(K\) is nonempty precisely when \(\gamma\ge1\). A point with every score strictly above one exists precisely when \(\gamma>1\), and it may then be taken positive. If \(\gamma<1\), \(Q\) has full relative dimension in \(\Delta\). At \(\gamma=1\), \(K,Q\) are the two optimal strategy sets.

*Proof.* Separate the convex hull of the columns of \(M\) from the open orthant above the maximal common lower score. A separating normal is nonnegative by unboundedness of that orthant and can be normalized to total one. This proves the game equality, the other inequality following by averaging. The value is positive by the uniform input. Rescale each optimal probability by \(1/\gamma\) and use \(y^\top Mx\) between the two objectives. Mixing a strict law slightly with the uniform law preserves strictness on either side. \(\square\)

Every principal \(M_{SS}\) is the identity modulo \(q\), hence invertible, with both adjugate row and column sums congruent to one. On a graph with all in- and outdegrees \(d\), the uniform saddle gives \(\gamma=(1+qd)/n\), with unique optimal laws by positivity, averaging and invertibility. In particular on a tight interval
\[
 Q=K=\{\mathbf1/n\},\quad L_Q(t)=L_K(t)=[n\mid t],\quad
 \operatorname{Hilb}(Q)=\operatorname{Hilb}(K)=\{(\mathbf1,n)\}.           \tag{2}
\]
Here \(L_F(t)=|tF\cap\mathbb Z^V|\) for integer \(t\ge0\). A point has relative normalized volume one, one nonempty face, and no nonempty facets. The Hilbert basis is for the semigroup of **all** integral points of the cone over \((F,1)\), with grade last. In dimension \(r\) we use \(r!\) times measure giving a cell of the parallel integer lattice volume one. We indicate explicitly when we use ambient volume instead.

Our score and packing conventions follow [Pillar 4, §§1,4](../astra_datg4_beyond_hamidoune_submodular_isoperimetry_allq/report.md), [Pillar 5, §§8–9](../astra_datg5_dowker_nerve_equivariant_topology_allq/report.md) and [Pillar 6, §5](../astra_datg6_first_return_cohomology_and_positive_cocycles_allq/report.md). We work on a fixed graph except where induced minimality is stated. A certificate on a terminal component extends by zero. An arbitrary induced strict witness need not extend.

## 2. Faces, cones and integer points of score sections

### 2.1 The box has a local facet test

**Theorem 2.** Let \(S\) be the sinks, \(U=V\setminus S\), and \(J_0=\{i\in U:O(i)\cap S=\varnothing\}\). In \(R\) fix \(x_S=\mathbf1\). The dimension is \(|U|\), and the complete list of distinct nonempty facets is

* \(x_i=1\) for \(i\in U\),
* \(x_i=0\) for \(i\in U\) if no \(j\in J_0\) has \(O(j)=\{i\}\),
* \((Mx)_i=1\) for \(i\in J_0\) if no \(j\in J_0\cap O(i)\) has \(O(j)\subseteq O(i)\).

The tight interval has \(2n\) facets for \(d=1\), and \(3n\) for \(d\ge2\). Also \(P=R+\mathbb R^V_{\ge0}\).

*Proof.* Rows hitting a sink have strict slack. Taking all free coordinates near one gives strictness elsewhere and exposes each upper facet separately. At zero the excluded singleton-successor condition forces another coordinate to one. If that condition is absent, take all other free coordinates just below one. Every surviving row is strict. A successor \(j\) as in the third exclusion makes row \(i\) dominate row \(j\), strictly at points positive on \(U\). Equality forces \(x_i=0\) as well. Otherwise put tiny positive coordinates on \(O(i)\), set \(x_i=1-qx(O(i))\) and take all remaining free coordinates sufficiently near one. Every relevant successor has an exit outside \(O(i)\), giving strictness there. Each other surviving row is strict by choosing the last perturbation sufficiently small. These witnesses exhaust the defining inequalities. On an interval every successor can step beyond the window. Finally capping a coordinate above one at one preserves every covering row, and increasing coordinates preserves feasibility. \(\square\)

### 2.2 Exact formulas for the whole face lattice and semigroup

The following finite formulas apply also to the general substitutions in §3. They can be exponential. They require only integer determinants, finite intersections and bounded lattice sums, including when a probability section drops dimension.

**Theorem 3 (enumerators).** For \(R\) choose disjoint sets \(Z,U_1\) at zero and one and write \(F=V\setminus(Z\cup U_1)\). For each row set \(T\) of size \(|F|\) with nonsingular indicated minor take
\[
 x_Z=0,\quad x_{U_1}=\mathbf1,\quad
 x_F=M_{TF}^{-1}(\mathbf1-M_{T U_1}\mathbf1).                         \tag{3}
\]
Retain feasible points with \(0<x_F<1\). For \(K,Q\) choose a nonempty support \(F\), use \(M\) or \(M^\top\) respectively, and replace the system on \(F\) by the sum equation and \(|F|-1\) tight score rows, with right side all ones. Require positive entries on \(F\) and feasibility. Remove duplicates. Denote the resulting vertex set by \(X\).

For each inequality take its equality subset of \(X\), and let \(\mathcal F\) be all distinct nonempty intersections, including \(X\) if nonempty. Then
\[
 f_j=\sum_{B\in\mathcal F}[\operatorname{rank}\{(x,1):x\in B\}=j+1].
                                                                         \tag{4}
\]
The maximal proper members give the facets. The order is inclusion. For \(X=\varnothing\) the section is empty, with no nonempty faces or positive grades. Otherwise let \(r=\dim F_0\) for \(F_0=\operatorname{conv} X\). Pull recursively from the first vertex of each face over its facets missing that vertex, in a fixed total order. Write \(\mathcal T\) for the resulting maximal simplices and \(h_v\) for the least positive integer with \(h_vv\) integral. In lattice coordinates on the parallel space,
\[
 \operatorname{Vol}_{\mathbb Z}(F_0)
   =\sum_{\sigma\in\mathcal T}|\det(v_1-v_0,\ldots,v_r-v_0)|.            \tag{5}
\]
One may equivalently take the gcd of the absolute maximal minors of each difference matrix after clearing a common denominator \(b\), divided by \(b^r\), by integer row and column reduction.

Set \(a_v=h_v(v,1)\). For each simplex let \(\Pi_\sigma=\sum_{v\in\sigma}[0,1)a_v\). Choose a direction in the relative interior of the full cone, generic against all simplex walls. In the basis of each cone replace \([0,1)\) by \((0,1]\) wherever this direction has negative coefficient, giving \(\Pi_\sigma^\circ\). With \(\deg\) the last coordinate,
\[
 \sum_{t\ge0}L_{F_0}(t)z^t
 =\sum_{\sigma\in\mathcal T}
 \frac{\displaystyle\sum_{u\in\Pi_\sigma^\circ\cap\mathbb Z^{n+1}}z^{\deg u}}
      {\displaystyle\prod_{v\in\sigma}(1-z^{h_v})}.                   \tag{6}
\]
For the Hilbert basis take the primitive rays and all nonzero lattice points of the **unmodified** \(\Pi_\sigma\). In increasing grade retain \(u\) exactly when no previously retained \(a\) of smaller grade has \(u-a\) in the cone. This is a finite set formula. Apart from the rays all grades are below \(\max_\sigma\sum_{v\in\sigma}h_v\). With \(b=\operatorname{lcm}_v h_v\) another volume formula is
\[
 \operatorname{Vol}_{\mathbb Z}(F_0)
 =b^{-r}\sum_{j=0}^r(-1)^{r-j}\binom rj L_{F_0}(jb).                   \tag{7}
\]

*Proof.* A feasible point is extreme exactly when the active equations determine it. A nonzero kernel permits a two-sided small perturbation, while a convex decomposition must preserve all tight equations. This proves (3) and the sum-equation variant. At the relative interior of a face its active inequalities cut out exactly that face, proving (4). Coning the indicated facets covers a face by tracing rays from the pivot, with disjoint interiors. The recursive orders agree on common faces, proving (5).

Assign a point to the unique cone entered by a sufficiently small step in the generic direction. Precisely the negative-coefficient walls must be open. Splitting each ray coefficient into an integer part and the specified remainder proves (6). With all walls closed for the covering by cones the same splitting using \([0,1)\) proves generation by the stated candidates. A decomposable element contains an indecomposable summand of smaller grade, proving the deletion rule. For \(bF_0\) every ray has grade one. In (6) at least one direction coefficient per simplex is positive by its positive last coordinate. Thus numerator degrees are at most \(r\), and coefficient extraction gives a polynomial in the grade of degree \(r\). Each numerator at one counts the lattice index of its cone, equal to the normalized simplex volume for integral vertices by subtracting the first column. Taking the \(r\)-th forward difference gives (7). More generally expanding the denominators over \(1-z^b\) gives a quasipolynomial of period dividing \(b\), by the same degree bound \(<(r+1)b\). \(\square\)

### 2.3 Tight windows and the deformed cube

**Proposition 4.** On \(I(qd+1,d)\) let \(T_t\) be indexed by words of length \(d\) on \(0,\ldots,t\). Put a unit transition from \((a_0,\ldots,a_{d-1})\) to \((a_1,\ldots,a_d)\) precisely when \(a_0+q\sum_{j=1}^d a_j\ge t\). Then
\[
 L_R(t)=\operatorname{tr}(T_t^n).
\]
Together with (3)–(7) using \(M_{ij}=[i=j]+q[1\le(j-i)\bmod n\le d]\) this is a finite formula for every requested invariant in \(q,d\). In particular (7) uses only \(n+1\) traces once the vertex denominators are known.

For a cycle \(C_n,\ n>q\), label a vertex \(v_S\) by its upper coordinates \(S\subseteq V\). Set the others successively by \(x_i=(1-x_{i-1})/q\), using the constant \(1/(q+1)\) when \(S=\varnothing\). Then
\[
 f_j=2^{n-j}\binom nj,\qquad b=(q+1)q^{n-2},\qquad
 \operatorname{Vol}_{\mathbb Z} R=\sum_{\pi\in\mathfrak S_n}
 \left|\det\big(v_{S_k}-v_\varnothing\big)_{k=1}^n\right|,
 \quad S_k=\{\pi_1,\ldots,\pi_k\}.                                      \tag{8}
\]

*Proof.* A closed word walk with a marked starting index is exactly a cyclic integer vector satisfying the scaled inequalities. No division by rotations occurs. On a cycle the lower coordinate bound follows from \(x_i\ge(1-x_{i-1})/q\) and the preceding cap. The two bounds at each \(i\) are incompatible as equalities. Every choice of one per coordinate gives a unique feasible solution by the recurrence or contraction around the cycle. A partial assignment extends in all ways, and averaging extensions leaves every unspecified bound slack. This gives the cube incidence structure. A run after an upper starts at zero, then \(1/q\), with reduced denominator gaining a factor \(q\) at every subsequent step since its numerator stays prime to \(q\). The longest run has length \(n-1\). The all-lower vertex supplies the coprime factor \(q+1\). Pulling from the smallest subset on each cube face yields exactly the chains in (8). \(\square\)

## 3. Substitution as a polyhedral operation

Let \(D=G[H_1,\ldots,H_m]\) have the indicated internal graphs and complete arcs from block \(i\) to block \(j\) for every \(i\to j\) of \(G\). Write \(h_i=|H_i|\), \(s_i=\sum_a x_{ia}\), \(M_i=I+qA_{H_i}\) and \(\lambda_i=\gamma(H_i)\). A walk using external arcs projects after deleting internal steps to a base walk. Thus freeness is equivalent to that of all the constituents. The scalar game law below is the section version of the [Pillar 15 substitution calculus](../astra_datg15_operadic_substitution_and_grand_allq_unification/report.md).

**Theorem 5 (sections, joins and counts).** Put \(B=\operatorname{diag}(\lambda_i)+qA_G\). The full game has the value of \(B\). For \(K,Q\) respectively the sets of possible block totals are exactly
\[
 \{s\in\Delta_m:Bs\ge\mathbf1\},\qquad
 \{s\in\Delta_m:B^\top s\le\mathbf1\}.                                  \tag{9}
\]
At grade \(t\) the sections over \(s\) are products of the following fibers, with the scalar bounds read componentwise:
\[
\begin{array}{c|c|c|c}
 &\text{totals}&\text{constraints on }u_i\ge0,\ \sum u_i=s_i&
 \text{threshold}\\ \hline
 K&\sum s_i=t&M_i u_i\ge b_i\mathbf1&b_i=t-q\,s(O_G(i))\\
 Q&\sum s_i=t&M_i^\top u_i\le b_i\mathbf1&b_i=t-q\,s(I_G(i))\\
 R&0\le s_i\le h_i t&M_i u_i\ge b_i\mathbf1,\ u_i\le t\mathbf1&b_i=t-q\,s(O_G(i))
\end{array}                                                               \tag{10}
\]
For \(P\) remove the caps and upper limits in the last row. In (10) the totals are always nonnegative. For a nonempty bounded section \(F_0\),
\[
 L_{F_0}(t)=\sum_{s\text{ integral in (10)}}\prod_i
        \#\{u_i\text{ integral in the indicated fiber}\}.              \tag{11}
\]
For a positive grade this also detects empty sections. When \(t=0\) the homogeneous system always counts the origin.

Here is an explicit finite Cayley construction at grade one. For each child form the finite list of affine candidates \(u_{i\ell}(s)\) by solving its sum equation and \(h_i-1\) independent active equations from (10). Take each tuple of candidates. Cut the totals domain by all their feasibility inequalities, obtaining a bounded polytope \(T_\ell\) for \(K,Q,R\). The desired polytope is
\[
 \operatorname{conv}\bigcup_\ell
       \{(u_{i\ell_i}(s))_i:s\in\operatorname{vert}T_\ell\}.             \tag{12}
\]
All total vertices here can be taken by intersecting independent bounding hyperplanes in the totals space. Labeling each tuple by a new simplex vertex and then forgetting the label realizes (12) as a projection of a Cayley polytope. In fact all the listed images are extreme after duplicates are removed. This gives the exact faces, Hilbert basis and volume by (4)–(7), including for \(C_{q+1}[H_i]\) by taking successor \(i+1\) and predecessor \(i-1\). Before the score cuts the simplex itself is the free join of the block simplices. For fixed proportions \(s\) the attainable score vectors are the Minkowski sum
\[
 \sum_i s_i\operatorname{conv}\{M e_{ia}:a\in H_i\}.                  \tag{13}
\]
Thus the fractions \(s\) couple the children. A free join of their separate certificates would in general be incorrect.

*Proof.* Each external contribution is constant throughout a block, giving (10). At prescribed totals the best internal minimum is \(s_i\lambda_i\) and the least internal dual maximum is the same, including at zero mass. These choices can be made simultaneously. This proves the value law and (9). Integer totals partition lattice points, proving (11). At fixed totals every nonempty fiber is a bounded convex hull of its candidate vertices. Products of these lists generate the product. On the feasibility domain of a tuple its image is affine, so its values are convex combinations of the images of total vertices. The reverse inclusion follows by convexity. The image of each tuple domain is the face obtained by imposing its chosen active equations, because at fixed totals these equations determine all coordinates. The totals recover the parameter, so the map is an affine isomorphism onto that face. This proves the vertex assertion as well. Finally splitting a probability by blocks proves (13). \(\square\)

**Corollary 6 (rigid totals).** Suppose \(G=I(m,d)\), \(m=qd+1\), and every \(\lambda_i\le1\). If any inequality is strict, \(\gamma(D)<1\). Otherwise
\[
 Q(D)=\prod_i m^{-1}Q(H_i),\qquad K(D)=\prod_i m^{-1}K(H_i).            \tag{14}
\]
For either product the Ehrhart count vanishes unless \(m\mid t\), when it is \(\prod_i L_i(t/m)\). If the child dimensions are \(r_i\) and \(r=\sum r_i\), the normalized volume is \(m^{-r}r!\prod_i(\operatorname{Vol}_{\mathbb Z}F_i/r_i!)\). Nonempty faces are products of nonempty faces. At grade \(mk\) take tuples of child points of common grade \(k\). Keep precisely those admitting no simultaneous splitting at any common intermediate grade \(0<j<k\), within the finite bound of Theorem 3 including its rays.

*Proof.* Summing \(Bs\ge\mathbf1\) forces every depressed coordinate to vanish and every row of \(M_Gs\) to equal one. Invertibility forces \(s=\mathbf1/m\), excluding any depression. With no depression summing on either side fixes the same totals and (10) gives (14). Lattice grades, product faces and the direct sum of parallel lattices give the remaining claims. \(\square\)

For independent children, at integral totals each factor of (11) is the coefficient \([z^{s_i}]\,(z^L+\cdots+z^U)^{h_i}\). Use \((L,U)=(0,b_i)\) for \(Q\) and \((\max(0,b_i),t)\) for \(K,R\). An inverted interval contributes zero. Otherwise this is
\[
 \sum_{j=0}^{h_i}(-1)^j\binom{h_i}j
 \binom{s_i-h_iL-j(U-L+1)+h_i-1}{h_i-1},                              \tag{15}
\]
where a top smaller than the bottom gives zero. Expand the geometric sum to prove the formula. In particular (7),(11),(15) require no integration for the volume.

### 3.1 Closed geometry for an enlarged cyclic class

**Theorem 7.** In \(C_m,\ m=q+1\), replace class 0 by \(h\ge2\) independent vertices, keeping the other classes single. Write \(r=q+h-1\), \(B_j=\sum_{k=0}^j(-q)^k,\ c_j=B_{q-j}/B_q\) for \(1\le j\le q\). The certificate polytope has dimension \(r\). Its nonempty faces and normalized volume satisfy
\[
\begin{aligned}
 \sum_{k=0}^{r}f_k z^{k+1}
 &=(1+z)^h-1+\big((1+z)^q-1\big)
                  \big((2+z)^h-1-h(1+z)\big),\\
 \operatorname{Vol}_{\mathbb Z}Q
 &=\frac1{m^r|B_q|}\sum_{\ell=2}^h(-1)^{h-\ell}\binom h\ell
      \frac{(\ell-1)^r}{\prod_{j=1}^q(\ell-(\ell-1)c_j)}.                \tag{16}
\end{aligned}
\]
In particular there are \(h+q(2^h-h-1)\) vertices, and \(h=2\) gives a simplex. For all \(h\), \(K=\varnothing\) by Corollary 6 since \(\lambda_0=1/h\).

*Proof.* Write \(p_a\) for the individual masses in block zero, \(t_0=\sum p_a\), \(t_1,\ldots,t_q\) for the other masses. Put
\[
 z_j=1-t_j-qt_{j-1},\quad Z=\sum_{j=1}^q z_j,\quad b=1-qt_q .
\]
The conditions are \(z\ge0,\ 0\le p_a\le b\) and nonnegative totals of sum one. Summing and solving the recurrence gives
\[
 t_0=b+Z=1/m+\sum_j c_jz_j,\quad
 b=1/m-\sum_j(1-c_j)z_j,\quad
 t_i=1/m+(-q)^i(t_0-1/m)-\sum_{j\le i}(-q)^{i-j}z_j.                  \tag{17}
\]
Here \(|c_j|<1\) by the geometric series. No hidden nonnegativity cuts on \(t_i\) are needed. Check the simplex \(z\ge0,b\ge0\) at its vertices. At zero the totals are uniform. At \(b=0,z=Z e_j\), start with \(t_q=1/q\) and compute backwards \(t_{i-1}=(1-t_i-[i=j]Z)/q\). For \(Z\in[0,1/q]\) the outputs stay in this interval, and the map \(Z\mapsto t_0\) has slope of absolute value at most \(1/q\). Its fixed point exists and is unique, and \(t_0=Z\) forces total one by summing the recurrence. This is exactly the vertex from (17). Convexity gives nonnegativity, strict for \(b>0\). Feasibility forces \(b>0\) since otherwise all \(p_a=0\), whence \(Z=0\), contradicting (17).

Divide by \(b\) to obtain a projective equivalence
\[
 0\le y_a=p_a/b\le1,\quad v_j=z_j/b\ge0,\qquad
 \sum_a y_a=1+\sum_j v_j,\quad
 b=\big[m(1+\sum_j(1-c_j)v_j)\big]^{-1}.                              \tag{18}
\]
Positive denominators in both directions preserve segments and faces. For \(v=0\) the face is a simplex. Otherwise choose the positive \(v\)'s, and specify each \(y\) as zero, one or free in \((0,1)\). At least two must be one or free, which suffices by taking free entries near one. With \(s\) positive and \(f\) free, the dimension is \(s+f-1\). This proves the first formula. The vertices are \(y=\mathbf1_S\) with \(S\ne\varnothing\), \(v=0\) for singletons and \(v=(|S|-1)e_j\) otherwise. Recover the actual vertices by (17),(18) before computing lattice data. Facets are all upper bounds on \(y\), all lower bounds on \(v\), and all lower bounds on \(y\) when \(h>2\).

Use the lattice chart \(p_1,\ldots,p_{h-1},t_1,\ldots,t_q\). Replacing the last \(q\) variables by \(z\) has absolute Jacobian \(|B_q|\). Indeed replacing \((t_0,\ldots,t_q)\) by \((t_0,z)\) is unimodular and at fixed \(z\) the total has derivative \(B_q\) in \(t_0\). At fixed \(z\), complement the \(p_a\) to \(b-p_a\), with total \((h-1)b-Z\). Inclusion-exclusion on the caps gives chart volume
\[
 \frac1{(h-1)!}\sum_{\ell=2}^h(-1)^{h-\ell}\binom h\ell
                  [(\ell-1)b-Z]_+^{h-1}.
\]
Indeed a nonnegative simplex of total \(s\) has chart volume \(s^{h-1}/(h-1)!\), and exceeding any chosen caps translates that simplex. Each positive term already requires \(b>0\). Substitute (17) and integrate over \(z\ge0\). Integrating one coordinate at a time gives
\(\int [a-\sum d_jz_j]_+^{h-1}dz=(h-1)!a^r/(r!\prod d_j)\)
for positive \(a,d_j\). Multiplying by \(r!/|B_q|\) proves (16). \(\square\)

## 4. Distance polytropes and their two decompositions

Use min-plus operations, minimum and addition, with absent entries \(+\infty\). Put \(d_{ij}=d_D(i,j)\). Pin coordinate 0 to zero in the quotient by constants. The row convention matters:
\[
 \mathcal L=\operatorname{tconv}_{\min}\{d_{i:}\}
 =\{x:x_j-x_i\le d_{ij}\}=\{x:x_j-x_i\le1\ (i\to j)\}.                 \tag{19}
\]
Indeed triangle inequalities give the constraints for any finite columnwise minimum of shifted rows, and feasible \(x\) satisfies \(x_j=\min_i(x_i+d_{ij})\). The middle description follows by summing along paths. We use the finite-coordinate part when infinities occur. Distances are min-plus idempotent by the zero diagonal. For \(i\ne j\), \(d_{ij}+d_{ji}\ge q+1\) by freeness. With more than one strong component the hull is unbounded, by decreasing potentials along a topological order of the component graph. Apply bounded volume and Ehrhart formulas on strong graphs. The singleton gives a point.

**Proposition 8 (shortcut costs).** On a strong graph with an arc, give each arc a real cost \(a_{ij}\), including any direct shortcut. The min-plus matrix \(T\) with these entries and infinity elsewhere has eigenvalue
\[
 \lambda=\min_C\frac{\sum_{e\in C}a_e}{|C|}
 =\min_{1\le k\le n}\frac{\min_i(T^{\odot k})_{ii}}k .
\]
For costs \(a-\lambda\) let \(D^*\) be the shortest-path closure including empty paths. For each vertex \(c\) on a minimizing cycle, \(h_i=D^*_{ic}\) satisfies \(\min_j(a_{ij}+h_j)=\lambda+h_i\). The corresponding difference hull uses the rows of \(D^*\) in (19). In particular unit arc costs give eigenvalue one while the distance matrix itself has eigenvalue zero.

*Proof.* Split a closed walk into simple cycles and average. Subtraction leaves no negative cycle, so a shortest simple path suffices. Take its first edge for the eigen-equation, and use the zero cycle at \(c\). Conversely any eigenvector gives the lower bound on all cycle means by summation, and following minimizing successors gives equality on a cycle. The triangle and diagonal proof of (19) still applies. In the positive lengths of [Pillar 6, §2](../astra_datg6_first_return_cohomology_and_positive_cocycles_allq/report.md), a shortcut with cost at least that of its bypass gives a redundant **unshifted** difference inequality. Shifting costs per edge changes a bypass by its length times the shift. \(\square\)

### 4.1 Exact face and alcove enumerators

**Theorem 9.** For strong \(D\), \(\mathcal L\) has dimension \(n-1\) and exactly \(|E|\) facets when \(n>1\). Write \(X=\mathcal L\cap\mathbb Z^V\) in the pinned chart and
\[
 T(a)=\{i\to j:a_j-a_i=1\},\qquad
 \mathcal T=\{\bigcap_{a\in S}T(a):\varnothing\ne S\subseteq X\}.
\]
If \(c(T)\) counts weak components including isolated vertices, its ordinary face vector is
\[
 f_j=\#\{T\in\mathcal T:c(T)=j+1\}.                                   \tag{20}
\]
The tropical type cells for the given row generators are exactly the relative interiors of these faces. In particular the vertices are the integral potentials with connected tight graph.

There is also a finer decomposition. For \(a\in X\) let \(N_j(a)\) count ordered partitions \(P_0,\ldots,P_j\) of \(V\) into nonempty parts, with \(0\in P_0\), such that on \(u\to v\in T(a)\) the index of \(v\) is at most the index of \(u\). Put \(c_j=\sum_{a\in X}N_j(a)\). Then
\[
 L_{\mathcal L}(t)=\sum_{j=0}^{n-1}c_j\binom{t-1}{j}\quad(t\ge1),\qquad
 \operatorname{Vol}_{\mathbb Z}\mathcal L=c_{n-1}.                      \tag{21}
\]
Thus the volume counts strict orders with root first, heads before tails on tight arcs. The Hilbert basis consists of all \((a,1)\), \(a\in X\).

*Proof.* Zero is strict. To expose one arc put its endpoints at \(-1/2,1/2\), the other entries at zero, then repin. The rank of tight equations is \(n-c(T)\) since the homogeneous solutions are constant on components. A connected tight graph forces integer coordinates by walking along an undirected spanning tree. Each face is generated by its vertices, and an average has exactly the common tight arcs, proving (20). The minimum allowed shift of row \(i\) above \(x\) is \(\max_j(x_j-d_{ij})=x_i\). Equality at \(j\) is equivalent to a tight directed path from \(i\) to \(j\) (allow the empty path), by summing along a geodesic. The type recovers all tight arcs and is determined by them.

Take coordinate floors \(a\). They satisfy the arc bounds. The fractional parts have value zero on \(P_0\) and take \(j\) strictly increasing values between zero and one on the remaining parts. Exactly the stated restrictions are needed at the tight arcs. Choosing these values on the grid of mesh \(1/t\) proves (21). Closures are simplices of the integer difference arrangement \(x_i-x_j\in\mathbb Z\). They meet face to face since crossing or merging ordered levels gives the walls of that arrangement. In top dimension the consecutive vertex differences are unit coordinate vectors in some order, so the triangulation is unimodular. Expanding a grade-\(t\) lattice point in such a cone gives integral nonnegative coefficients by unimodularity. \(\square\)

**Interval formula.** For \(n=qd+1\) the distances are \(\lceil((j-i)\bmod n)/d\rceil\) by the maximum step and greedy decomposition. For every \(t\) use the following explicit set of cyclic words:
\[
 \mathcal W_t=\{y\in\mathbb Z_{\ge0}^n:\sum y_i=nt,\quad
    \sum_{a=0}^{j-1} y_{i+a}\ge(j-1)t\quad(1\le j\le d,\ i\bmod n)\}.
                                                                         \tag{22}
\]
Then \(L_{\mathcal L}(t)=|\mathcal W_t|\). In (20),(21) use \(\mathcal W_1\) and mark arc \(i\to i+j\) exactly at equality in its window. This gives \(f_j\) and volume solely by finite word and partition sums in \(q,d\). Equivalently for the Ehrhart count take \([z^{nt}]\operatorname{tr}(U^n)\) on \((d-1)\)-letter words in \(0,\ldots,nt\). Append \(b\) with weight \(z^b\) when every newly ending window passes, deleting the oldest letter and adding parallel weights. Indeed \(y_i=t-x_{i+1}+x_i\) is an affine lattice bijection by telescoping and pinning. For \(d=1\) this gives a simplex, \(f_j=\binom n{j+1}\), \(L(t)=\binom{nt+n-1}{n-1}\), volume \(n^{n-1}\).

**Substitution formula.** For a strong nontrivial base, distances between distinct blocks are base distances. Within \(i\) they are \(\min(d_{H_i}(a,b),\ell_i)\) with \(\ell_i=\min_{i\to j}(1+d_G(j,i))\). Project an excursion and lift it with arbitrary final vertex, as in [Pillar 7, §4.1](../astra_datg7_directed_ricci_curvature_and_magnitude_allq/report.md). For \(t\ge1\) let \(F_{i,t}(h)\) be the number of integral internal vectors in \([0,h]^{h_i}\) with minimum zero and internal rises at most \(t\) per arc. Then
\[
 L_{\mathcal L(D)}(t)=\sum_{m\in t\mathcal L(G)\cap\mathbb Z^{V(G)}}
       \prod_i F_{i,t}\left(\min_{j\to i}(t+m_j-m_i)\right).            \tag{23}
\]
Pin one block minimum to zero in the sum. Indeed subtract the minimum \(m_i\) in each block. All external inequalities reduce to the bounds shown on the internal ranges. This is a lattice bijection modulo constants. For (20),(21) take the very same choices at \(t=1\), repin the chosen vertex, mark the internal equalities, and for \(i\to j\) mark the complete set of pairs from minimizers in \(i\) to maximizers in \(j\) precisely when \(\max x_j-\min x_i=1\) (block notation). This is a finite component and order formula even with cyclic children.

### 4.2 Closed expressions on independent cyclic classes

**Theorem 10.** Let the base be \(C_g,\ g>q\), with independent classes of sizes \(a_i\), \(\sum a_i=n\). Let \(A_a(z)=\sum_{\pi\in\mathfrak S_a} z^{\operatorname{des}(\pi)}\). Then
\[
 L_{\mathcal L}(t)=[z^{gt}]\frac{\prod_i A_{a_i}(z)}{(1-z)^n},\qquad
 \operatorname{Vol}_{\mathbb Z}\mathcal L=g^{n-1}\prod_i a_i!.            \tag{24}
\]
Set
\[
 F_{a,0}=1,\qquad F_{a,1}=(1+z)^a-1,\qquad
 F_{a,2}=z^{a+1}+(1+2z)^a-2(1+z)^a+1 .
\]
Using cyclic subscripts and bits \(b_i\),
\[
 \sum_{j=0}^{n-1}f_jz^{n-1-j}
  =\sum_{b\in\{0,1\}^g} z^{-\sum b_i}\prod_i F_{a_i,b_{i-1}+b_i}-z^n .    \tag{25}
\]

*Proof.* For ranges \(h_i\) and minima \(m_i\) take slacks \(s_i=t+m_i-m_{i+1}-h_{i+1}\). The \(h,s\) are nonnegative, have total \(gt\), and determine the minima modulo constants. A block of exact range \(h\) after subtracting the minimum has \((h+1)^a-2h^a+(h-1)_+^a\) choices by inclusion-exclusion. The generating series of \((h+1)^a\) is \(A_a(z)/(1-z)^{a+1}\) by sorting the \(a\) labels from \(0,\ldots,h\), breaking ties by index and requiring strict rise at descents. The second difference multiplies by \((1-z)^2\), and each slack supplies \(1/(1-z)\). This proves (24) by taking the leading coefficient and using \(A_a(1)=a!\).

For (25) set \(b_i=1\) exactly when the join has tight arcs. With one incident active join choose any nonempty endpoint set. With two choose disjoint nonempty minimum and maximum sets, or identify both with the whole class. Weight each touched vertex by \(z\). Each active complete bipartite graph starts as one component, contributing a divisor \(z\) to codimension weight. An identified class glues two components, costing an extra \(z\). This accounts for the factors by \(n-c(T)\), unless all joins are active and all classes identified. That pattern would require all slacks and ranges zero and contributes the spurious \(z^n\). Every other pattern is realizable. Assign positive range for disjoint sets or a proper one-sided set, zero range for identified or full one-sided sets, and positive slack on inactive joins. Scale the positive quantities to total \(g\), recover the minima, and place unspecified interior vertices at intermediate heights where necessary. With neither side active a constant block suffices. The tight arcs determine the selected sets uniquely. \(\square\)

## 5. Which tropical rank can see the score?

We distinguish the distance matrix from the min-plus arc matrix \(A^\infty\), zero on arcs and infinite elsewhere. Taking the ordinary adjacency zeroes as cheap transitions would define a different question. Following [Develin, Santos and Sturmfels](https://arxiv.org/abs/math/0312114), use the largest square with a unique finite minimum assignment for tropical rank, the minimum ordinary rank of a lift of the prescribed valuations for Kapranov rank (infinity lifts to zero), and the minimum number of min-plus rank-one summands for Barvinok rank. One may use series over an infinite characteristic-zero field with the required real exponents. The ranks are nondecreasing in this order. A unique least determinant term cannot cancel, and a tropical factorization lifts by taking monomials with positive leading coefficients and multiplying the two ordinary factors, so no leading terms cancel.

**Theorem 11 (rank profiles).** All three ranks of \(d_D\) are \(n\). For \(I(qd+1,d)\) the three ranks of \(A^\infty\) are
\[
             (n-d+1,\ n-d+1,\ n),
\]
and adding zero-cost holds on the diagonal gives \((n-d,n-d,n)\).

*Proof.* The distance diagonal gives the unique zero assignment. Even representing the zero potential in (19) needs every row since its shift must be nonnegative and only its own diagonal can attain zero there. For the interval, rotate columns so that consecutive row supports start at \(i\) and have length \(a=d\) or \(d+1\). A uniquely matched square must have a row meeting its columns once. Otherwise following alternate matched pairs gives an alternating cycle. Its size is at most \(n-a+1\), attained on the first \(n-a+1\) rows and columns by triangularity. For distinct rational labels \(t_j\) evaluate \(\prod_{k\notin S_i}(z-t_k)\) at \(t_j\) in row \(i\) with support \(S_i\). This constant lift has rank at most \(n-a+1\) by its degree. A rank-one finite support is a rectangle. No rectangle can contain two of the starts \((i,i),(j,j)\) since both nonzero opposite displacements would be at most \(a-1\), while \(2(a-1)<n\). Use one rectangle per row for the matching upper bound. \(\square\)

**Theorem 12 (minimum support rank).** Let \(D\) be strong of order greater than one. Then \(\operatorname{trank} A^\infty\ge g\), with equality exactly on independent nonempty cyclic classes with all joins to the next class complete and no other arcs. The same equivalence holds for each of the other two ranks. In particular equality of any rank with \(g\) gives
\[
                         \gamma\le(q+1)/g\le1.                         \tag{26}
\]
The game value is one exactly for the bare \(C_{q+1}\) within this class. If the distance hull is a simplex, the graph is a directed cycle by the facet count in Theorem 9.

*Proof.* A shortest cycle \(c_i\to c_{i+1}\) is induced, as a chord shortens it. The cycle rows and columns give a unique matching of size \(g\). Suppose no larger uniquely matched square exists. For any vertex put
\[
 P(v)=\{i:c_{i-1}\to v\},\qquad S(v)=\{j:v\to c_j\}
\]
with indices modulo \(g\). For every arc \(u\to v\), \(S(u)\cap P(v)\ne\varnothing\). Indeed if both endpoints are exterior, adjoin row \(u\) and column \(v\) to the cycle square. The matching using \(u\to v\) is unique unless \(u\) can take some \(c_j\) whose old row \(c_{j-1}\) takes \(v\). For cycle endpoints the intersection follows directly. Thus both sets are nonempty at every vertex.

For exterior \(v\), the two-edge path through \(v\) from \(c_{i-1}\) to \(c_j\) implies \(j=i\) or \(i+1\) whenever \(i\in P(v),j\in S(v)\), by closing around the cycle. In particular the intersection has at most one element since \(g\ge3\). A single element would give a uniquely matched extension by row and column \(v\), as the diagonal is absent. Hence \(P(v)=\{i\}\), \(S(v)=\{i+1\}\). The same holds on the cycle. The intersection rule forces every arc to advance one layer. A missing arc \(u\to v\) between successive layers now gives a uniquely matched \(2\times2\) block on rows \(c_i,u\) and columns \(c_{i+1},v\), with the usual matching on all other layers. Neither endpoint can be the representative by the definitions of \(P,S\). This contradicts the rank bound. Conversely the \(g\) rectangles give the Barvinok upper bound.

The uniform law on representatives has load at most \((q+1)/g\). For \(g=q+1\) use Corollary 6 and the independent child values \(1/a_i\). A simplex in dimension \(n-1\) has \(n\) facets, so on a strong graph it forces one exit at every vertex. \(\square\)

The same lower bound and necessity of complete cyclic support hold for arbitrary finite arc costs when tropical rank is \(g\). Every unique matching used in the proof remains uniquely minimizing. Arbitrary costs on the rectangles need not factor. The general alcove property alone imposes no additional hypothesis on a strong input. On the tight interval the rank above \(g\) is \((q-1)(d-1)\) for the arc matrix, yet the game stays at equality by (2).

## 6. Orders, path packings and blocking

### 6.1 A finite order model in the presence of cycles

The naive order inequalities \(0\le x_i\le x_j\le1\) along arcs identify every strong component, giving the order polytope of the reachability order on the condensation. For a local version form the poset on \((v,s)\), \(0\le s\le q\), generated by \((u,s)<(v,s+1)\) on arcs. Define
\[
 \mathcal M_q^{\rm path}=\{a\ge0:\sum_{v\in P}a_v\le1
          \text{ for every directed path of at most }q\text{ edges}\}.
\]
A path may consist of a singleton. One can also impose the inequalities only on directed flags, meaning consistently ordered complete subgraphs with at most \(q+1\) vertices. This relaxation contains the path body since every such flag has a spanning directed path.

**Proposition 13.** The path body is the section of the layered chain polytope with \(z_{v,s}=a_v\). Equivalently its lift to the order polytope is given by
\[
 x_{v,0}=a_v,\qquad x_{v,s}=a_v+\max(\{0\}\cup\{x_{u,s-1}:u\to v\}),
 \qquad x_{v,s}\le1.
\]
The transfer respects every integer dilation.

*Proof.* A chain extends to a path through its skipped layers, and the projected walk cannot repeat by freeness. Every required path lifts. For any nonnegative chain weights the recurrence with \(z_{v,s}\) in place of \(a_v\) computes the largest chain weight ending there. Its inverse subtracts the indicated maximum, recovering nonnegative weights from order coordinates. All formulas commute with dilation and preserve the lattice. This is the [Stanley transfer](https://math.mit.edu/~rstan/pubs/pubfiles/66.pdf) on the layered poset. The equal-copy condition becomes piecewise linear on the order side. \(\square\)

For instance on \(C_{q+1}\) the path body is the simplex, while flags give just edge inequalities. The constant \(1/2\) passes every flag there and fails the path test.

**An exact cyclic section.** On \(C_n\) with \(n=q+2\) the maximal paths under consideration omit exactly one vertex. At grade \(t\) and total \(s\) the inequalities are \(a_i\ge(s-t)_+\). Hence
\[
 L_{\mathcal M_q^{\rm path}}(t)
 =\sum_{s=0}^{\lfloor nt/(n-1)\rfloor}
        \binom{s-n(s-t)_++n-1}{n-1},\qquad
 \operatorname{Vol}_{\mathbb Z}\mathcal M_q^{\rm path}=\frac n{n-1}.
\]
Subtract the common lower bound and count weak compositions. At grade one the real sections up to total one form the simplex on zero and the unit vectors. Above total one they form the pyramid on the same unit-vector facet with apex \(\mathbf1/(n-1)\), by the translated simplex description. Its height in the primitive sum coordinate is \(1/(n-1)\), proving the volume and exhibiting a fractional vertex of a section of the integral layered chain polytope. Integrality of the latter follows from the transfer on each simplex of fixed order of the order coordinates, where the map is linear and the vertices are zero-one upper sets.

**Open rows inside balls.** The rooted ball packing is a third body. For each root \(r\) place mass on \(B_{q-1}^+(r)\) with nonnegative entries and loads \(\sum_{u\to j}\ell_u\le1\). Freeness gives zero load at \(r\). An integral transversal of the eligible open rows has size at least \(q\) in a sinkless graph, since following choices in the transversal for \(q\) steps from \(r\) produces \(q\) distinct targets. Whenever these packings have total at least \(q\) at every root, trim to \(q\) and stack the rows to get
\[
 T\mathbf1=q\mathbf1,\qquad TA\le J-I .
\]
A stationary probability \(\pi^\top T=q\pi^\top\) exists by averaging iterates of \(T/q\) and taking a convergent subsequence. Then \(\pi^\top M\le\mathbf1^\top\). This recovers the [Pillar 4 transversal](../astra_datg4_beyond_hamidoune_submodular_isoperimetry_allq/report.md#4-packing-outgoing-rows-in-balls) and [Pillar 6 packing](../astra_datg6_first_return_cohomology_and_positive_cocycles_allq/report.md#51-fractional-capacity-and-exact-duality). The integral transversal bound by itself leaves a fractional gap.

### 6.2 Numerical versus incidence blocking

Let \(m_i\) be the rows of \(M\), viewed as vectors. For a set in the nonnegative orthant write \(\operatorname{bl}(F)=\{u\ge0:u^\top x\ge1\ \forall x\in F\}\), and \(\operatorname{abl}(F)\) for the reversed inequality. Then
\[
 \operatorname{bl}(P)=\operatorname{conv}\{m_i\}+\mathbb R^n_{\ge0},
 \qquad
 Y=\operatorname{abl}\big(\downarrow\operatorname{conv}\{M e_j\}\big).
                                                                         \tag{27}
\]
Here downward closure stays in the orthant. The second equality is direct. For the first, separation from the upward hull gives a nonnegative separating price with strictly positive minimum on that hull since the separated point is nonnegative. Scale that minimum to one to obtain a witness in \(P\). The converse follows by averaging. Equivalently, for costs \(c\ge0\)
\[
 \min_{x\in P} c^\top x=\max\{\mathbf1^\top y:y\ge0,\ M^\top y\le c\}.     \tag{28}
\]
Indeed the right side is the largest scalar \(s\) with \(c\) above \(s\) times a row mixture, and (27) tests each positive \(s\). Compact truncation gives attainment. In particular the product of minimum cost and the least possible maximum load divided by capacity for a probability row law is one for strictly positive capacities, by scaling. This is the width–length identity in this normalization.

**Theorem 14 (integral min–max classification).** For \(q\ge2\) the following are equivalent.

1. Every nonsink has a successor in the sink set \(S\).
2. \(P\) is integral.
3. The unit-cost covering optimum is attained integrally.
4. For every nonnegative integral \(c\), (28) has integral optimizers on both sides.

The full packing polytope \(Y\) is integral exactly for the edgeless graph.

*Proof.* Under 1, \(P=\mathbf1_S+\mathbb R^n_{\ge0}\). Use the cover \(\mathbf1_S\) and dual \(y_s=c_s\) on sinks, zero elsewhere. Either 2 or 4 implies 3. An integral unit optimum can be capped to \(\mathbf1_T\). For an optimal dual, equality in (28) forces each positive dual row \(i\) to meet the cover with numerical weight one. Hence \(i\in T\) and \(O(i)\cap T=\varnothing\). Each column \(j\in T\) must be tight, and can receive only \(y_j\), so \(y_j=1\). Any exit would overload its target. Thus \(T=S\), proving 1. Finally \(e_i/q\) is an axis vertex of \(Y\) for every nonsink, while without arcs \(Y\) is a cube. \(\square\)

**Numerical minors.** Specify deletion of a column as removing its incident rows and then the column, and contraction as erasing the column only. Ignore duplicate rows, vacuous systems and infeasible empty-row constraints. For minors of these numerical matrices the sole minimally nonintegral system up to redundant coordinates and duplicate rows is \([q]\). Indeed mark every column forced to at least one by a singleton coefficient-one row. All rows meeting a mark are satisfied. If no rows remain the polyhedron is an orthant translate. Otherwise choose an inclusion-minimal remaining support \(S'\). Rows of this support have at most one possible position of a coefficient one across all of them, since two different surviving centers would give opposite arcs. There is a column \(j\in S'\) of coefficient \(q\) throughout, including when the support is singleton by the marking rule. Delete outside \(S'\) and contract all but \(j\) to obtain \([q]\). The original system already has minimum \(x(S')=1/q\), by placing \(1/q\) at \(j\) and one everywhere outside \(S'\), proving nonintegrality. The one-entry system is minimal by inspection.

For the ordinary clutter take the inclusion-minimal closed rows of \(H=I+A\). Idealness means integrality of its covering polyhedron. Its minors stay \(0/1\). There is an exact square test for a minimally nonideal clutter. For any row system \(N\) test all nonsingular square \(N_{T,F}\), retaining \(u=N_{T,F}^{-1}\mathbf1>0\) when \(N_{:,F}u\ge\mathbf1\). Require a nonintegral retained vector for the original and none for each one-column deletion and contraction after reducing rows. This is necessary and sufficient. The active-set proof of Theorem 3 without caps gives exactly the covering vertices. Deletion projects the polyhedron since one can always fill the deleted column to one, and contraction takes its zero face. Both preserve integrality (projection of an integer hull is the hull of projected integer points). Thus checking immediate minors suffices. This finite criterion uses no regular-core assumption.

**Two incidence criteria.** Write \(\tau,\tau^*\) for integral and fractional transversal numbers. If \(\tau^*(H)\ge q\) then (1) holds, since \(qx\) covers \(H\) for \(x\in P\). In particular idealness together with \(\tau(H)\ge q\) suffices. In a sinkless graph the open rows have \(\tau(A)\ge q+1\) by following transversal successors until a cycle forms. If \(\tau^*(A)\ge q+1\), take a packing \(y\ge0,\ A^\top y\le\mathbf1\) of mass at least \(q+1\) by (28) with these rows. Each entry is at most one by an exit, so normalizing gives a certificate. Positive equality in (1) then forces all column bounds tight, every \(y_i=1\), all indegrees one and \(n=q+1\), hence a bare cycle. A failure therefore has a nonideal open clutter and a minimally nonideal ordinary minor. On a tight interval \(\tau(A)=\lceil n/d\rceil=q+1\) by the cyclic gap condition for meeting every \(d\)-window, whereas \(\tau^*(A)=n/d\) by summing and using uniform weights. Thus open idealness is unnecessary.

Every certificate on a sinkless graph has at least \(q\) positive entries because an exit bounds each by \(1/q\). A prescribed set of exactly \(q\) tails supports one iff their **closed** rows are disjoint. All masses must be \(1/q\), and a shared column would carry either two full loads or a full load plus a positive diagonal.

### 6.3 Sparse optima and signed square minors

**Proposition 15.** The unit minimum has an optimal vertex of support at most \(s\) and in \(k^{-1}\mathbb Z^V\) iff some \(|T|=|F|\le s\) gives a nonsingular \(N=M_{T,F}\) such that
\[
 u=N^{-1}\mathbf1>0,\quad M_{:,F}u\ge\mathbf1,\quad
 \frac{|\det N|}{\gcd(|\det N|,(\operatorname{adj}N\,\mathbf1)_i:i\in F)}
       \ \mid\ k,                                                        \tag{29}
\]
and some feasible packing vertex has total \(\mathbf1^\top u\). Obtain the latter list by the same support test on \(M^\top\) with reversed feasibility inequality, allowing the empty support. A minimum at support at most \(q\), or on a grid with \(k\le q+1\), certifies (1).

*Proof.* The active-set characterization, Cramer's rule and (28) give the equivalence. Any cover of total below one must have sinkless induced support, since a row with no successor in the support needs its own coordinate at least one. Its support contains a cycle of at least \(q+1\) vertices, so on the grid its total is at least \((q+1)/k\). \(\square\)

**Theorem 16 (a square obstruction and its deletion faces).** Put \(C=M-J\). Hereditary weighted CH is equivalent to the absence of any nonempty principal \(C_{UU}\) with an entrywise nonnegative inverse. In particular an induced-minimal failure is characterized by this inverse property on \(V\) and its absence on all proper principal submatrices. On such a failure set \(B=C^{-1}\), \(b_i=B e_i,\ c_i=\mathbf1^\top b_i\). Then
\[
\begin{gathered}
 B\ge0,\quad B_{ji}>0\ (j\ne i),\quad
 (\det C)B\equiv(1-n)I+J\pmod q,\\
 K=\operatorname{conv}\{b_i/c_i:i\in V\},\qquad
 \operatorname{Vol}_{\mathbb Z}K=|\det B|/\prod_i c_i,\\
 Z=B\operatorname{diag}(c_i^{-1}),\qquad
 MZ=J+\operatorname{diag}(c_i^{-1}).                                  \tag{30}
\end{gathered}
\]
The strict region is the relative interior. In each deletion \(i\) a further simultaneous test applies.

* If \(B_{ii}=0\), the unique certificate of \(D-i\) is the normalized row \(B_{i:}\) with the zero coordinate removed.
* If \(B_{ii}>0\), there is a probability \(\alpha\) on \(V\setminus\{i\}\) such that for **every** \(k\ne i\)
\[
 \sum_{j\ne i}\alpha_j
 \frac{B_{ik}B_{ji}-B_{ii}B_{jk}}{B_{ji}}\ \ge0.                         \tag{31}
\]
For a matrix satisfying the inverse conditions, this is also sufficient for a certificate on that deletion. The transpose satisfies all these tests as well.

With indices in increasing order the numerator in (31) equals
\[
 \frac{-(-1)^{j+k+[j<i]+[k<i]}}{\det C}
 \det C_{V\setminus\{i,k\},\,V\setminus\{i,j\}}.                        \tag{32}
\]
Thus the constraints couple complementary square minors by one common law per deletion. Separate choices of \(j\) for different columns are insufficient as a test of (31).

*Proof.* In an induced-minimal failure a strict law \(a\) is positive by restriction to support. If \(Cz\ge0\) and \(z\) has a negative coordinate, follow \(a+tz\) to its first zero coordinate. The image remains strictly positive, contradicting minimality after restriction. Thus \(Cz\ge0\) implies \(z\ge0\). Apply to both signs of kernel vectors and then to inverse columns. Conversely any nonnegative inverse on a principal block sends \(\mathbf1\) to a positive strict witness there. Shrinking a failure proves the hereditary statement. This also proves reversal invariance of induced minimality by transposing inverse matrices.

Modulo \(q\), \(C\equiv I-J\). The polynomial identity \(\operatorname{adj}(I-J)=(1-n)I+J\) follows by multiplying and using \(\det(I-J)=1-n\) for \(n>1\). Hence the off-diagonal entries of \(B\) cannot vanish. For \(x\in K\), \(x=B(Cx)\) is the unique convex expansion with coefficients \(c_i(Cx)_i\). This gives the simplex, its strict region, and the last identity in (30). The column matrix preserves the sum functional, so its determinant on the parallel hyperplane is its full determinant. This proves the volume, recovering [Pillar 5, Theorem 9.1](../astra_datg5_dowker_nerve_equivariant_topology_allq/report.md#9-the-geometry-of-a-smallest-hypothetical-failure) with the cofactor proof of off-diagonal positivity.

Extend a deletion certificate \(p\) by \(p_i=0\). Write \(C^\top p=t e_i-z\), \(z\ge0,z_i=0\). Pairing with \(a\) gives \(t>0\). Hence
\[
 p_k=tB_{ik}-\sum_{j\ne i}z_j B_{jk}.
\]
At \(k=i\), zero diagonal forces \(z=0\) by off-diagonal positivity. Otherwise \(\alpha_j=z_jB_{ji}/(tB_{ii})\) is a probability. The remaining inequalities \(p_k/t\ge0\) give (31). Conversely take \(t=1\) and recover \(z,p\) by these formulas. Invertibility gives \(p\ne0\), so normalization works. For (32), permute the selected two rows and columns to the front of the inverse in order \(i,j\) and \(i,k\). The determinant of the leading inverse block is the complementary determinant divided by the permuted original determinant, by block elimination using the complementary block. If that block is singular the identity follows by continuity from perturbations through invertible blocks. Restoring order gives the two index swaps in the exponent and reversing the determinant gives the minus sign. \(\square\)

**Equalizers and arithmetic.** With \(\rho=1/(\mathbf1^\top B\mathbf1)\), \(x=\rho B\mathbf1\), \(p=\rho B^\top\mathbf1\) are positive laws with \(Mx=M^\top p=(1+\rho)\mathbf1\). They give the unique saddle by averaging and invertibility of \(M\). The optimal cover \(u=M^{-1}\mathbf1\) and unit packing \(M^{-\top}\mathbf1\) are unique and positive. For either vector write \(u=a/h\) in least common denominator. Then \(\gcd(h,q)=1\) by the determinant congruence, \(a_i\equiv h\bmod q\), and
\[
                   h>\sum_i a_i\ge n\, (h\bmod q).
\]
This follows by multiplying its tight system by \(h\) and using \(\beta<1\).

For comparison, a [Lehman pair](https://arxiv.org/abs/1805.07576) has square binary factors with product \(J+kI\) after transposing the second factor. The tight interval has the negative Lehman identity \(TA=AT=J-I\) for tails \(i,i+d,\ldots,i+(q-1)d\) in row \(i\) of \(T\). Their successor intervals partition the complement of \(i\), and the matrices commute by translation. The positive diagonal corrections in (30) come from a numerical simplex. There is no inference that they are a common integer or that the vertex matrix is binary. The ordinary clutter test and the numerical minor classification use different operations from simultaneous induced restriction.

## 7. Mixed volumes of directed balls

For this section \(n\ge2,\ N=n-1\). Put \(S_i=B_r^+(i)\) for any fixed integer \(r\ge1\) and
\[
 P_S(x)=\sum_i x_i\Delta(S_i),\quad
 \Delta(S)=\operatorname{conv}\{e_j:j\in S\},\quad
 V_S(x)=\operatorname{Vol}_{\mathbb Z,N}P_S(x),\qquad x\ge0 .
\]
Use ambient normalized volume in the sum hyperplane, zero in lower dimension. A coordinate simplex on all vertices has volume one. For \(n=1\) the body is a point. The corresponding incoming sum translated by \(-x\) is the base polytope of \(U\mapsto x(B_r^+(U)\setminus U)\) in [Pillar 4, Theorem 1](../astra_datg4_beyond_hamidoune_submodular_isoperimetry_allq/report.md#21-exact-support-and-coarea-formulas). Indeed the support function of our outgoing sum is \(\sum_i x_i\max_{j\in S_i}f_j\). Equivalently it has total \(x(V)\) and subset upper bounds
\[
                 y(U)\le\sum_{i:S_i\cap U\ne\varnothing}x_i .
\]
Summing these bounds over nested superlevel sets, with the minimum level handled by the total, bounds every support functional by the displayed maximum. Assigning each weight to a maximizer attains it. Transpose and translate to obtain the stated base formula.

### 7.1 Coefficients with their normalization

**Theorem 17 (coordinate mixed volumes).** For \(\alpha\in\mathbb N^V\), \(|\alpha|=N\), set
\[
 D_S(\alpha)=
 \left[\ \alpha(U)\le\left|\bigcup_{i\in U}S_i\right|-1
              \quad\text{for every nonempty }U\subseteq V\ \right].
\]
Then
\[
 V_S(x)=\sum_{|\alpha|=N}\frac{N!}{\prod_i\alpha_i!}D_S(\alpha)x^\alpha .
                                                                         \tag{33}
\]
Thus the normalized symmetric mixed volume, polarized to agree with volume on the diagonal, is \(D_S(\alpha)\) on that multiset. Ordinary lattice measure divides (33) by \(N!\). On \(I(qd+1,d)\) use cyclic intervals \([i,i+\min(rd,n-1)]\), by filling each distance with steps of size at most \(d\). At \(r\ge q\) the answer is \((\sum x_i)^N\). On a bare cycle at radius one it is \(N!\sum_j\prod_{i\ne j}x_i\), since any proper selection of its edges is a forest and repeating an edge is forbidden. Substitution uses the distance formula of §4. All expressions hold for the incoming version after reversal.

*Proof.* We include a derivation of the [Postnikov coordinate-simplex formula, Theorem 9.3](https://math.mit.edu/~apost/papers/permutohedron_full.pdf). Give each labeled simplex independent generic real heights \(h_{ij}\) at its allowed vertices, avoiding all alternating cycle equalities in the row–column incidence graph. In the lifted Minkowski sum the lower faces project to a subdivision. Indeed above a given point the least achievable height is a convex piecewise affine function, obtained by minimizing over all decompositions. Its full-dimensional affine regions are the projections of maximal lower faces, allowing the entire lifted body if the function is affine. The regions have disjoint interiors. At slope \(p\) the projected cell is the sum of the faces on indices minimizing \(h_{ij}-p_j\) in each row. The choice of such faces is independent of positive scales.

The bipartite graph of minimizers is a forest since a cycle would telescope the forbidden equality. In each row connect its minimizers by a star on the column vertices. This is the contraction of one incident edge per row and still a forest. Thus the simplex directions are jointly independent and in a full cell form a tree basis of the sum-zero lattice. To see the latter, eliminate leaves, whose incident vectors have unit entry there. Consequently a full cell with row face dimensions \(k_i\) contributes \(N!\prod x_i^{k_i}/k_i!\) by the direct product of standard simplices in these coordinates. This proves polynomiality, also at zero scales by continuity (or by retaining the full-dimensional projected cells in the limit). If the total span is deficient the volume is zero.

To compute the squarefree coefficient for \(N\) labeled rows, a contributing cell must select a pair per row forming a tree. It requires that every nonempty sublist of \(s\) rows see at least \(s+1\) columns. Conversely under this condition deleting any one column leaves a perfect matching by Hall's criterion. For completeness, a maximum matching missing a row would reach only matched columns by alternating paths from that row, and their matched rows together with the starting row would violate Hall's bound.

Let \(m_j\) be the minimum matching cost omitting column \(j\). In each row \(i\) the minimum of \(h_{ij}+m_j\) is attained at least twice. Indeed duplicate row \(i\), minimize the cost of a perfect matching of the resulting square, and exchange the two copies. At \(p_j=-m_j\) the minimizing graph therefore has at least \(2N\) edges on \(2N+1\) vertices. Being a forest, it is a tree with exactly two edges at each row. This cell is unique. For any such slope orient the column tree away from omitted column \(j\) and assign each edge row to its child. This realizes the row-minimum lower bound
\[
 m_j=\sum_i\min_k(h_{ik}-p_k)+\sum_{k\ne j}p_k .
\]
Thus \(p\) is fixed modulo constants. The squarefree coefficient is \(N!\) if the condition holds and zero otherwise. Distinguish \(\alpha_i\) copies of each row with independent heights, so their scales add on projection. Extracting their squarefree coefficient multiplies the coefficient of \(x^\alpha\) by \(\prod_i\alpha_i!\). The sublist condition is exactly \(D_S(\alpha)=1\) by taking all copies of any selected types, ignoring zero multiplicities. This proves (33). \(\square\)

### 7.2 Why the Hessian has at most one positive eigenvalue

**Theorem 18.** The polynomial (33) is Lorentzian, allowing zero, and every nonzero iterated nonnegative directional derivative is log-concave on the positive orthant. If \(W\) is the symmetric polarization of \(V_S\), then for nonnegative vectors and \(N\ge2\),
\[
 W(u,v,z_3,\ldots,z_N)^2\ge
 W(u,u,z_3,\ldots,z_N)\,W(v,v,z_3,\ldots,z_N).                         \tag{34}
\]
In particular the coefficients of \(V_S(su+tv)\) divided by \(\binom Nk\) at \(s^kt^{N-k}\) form a log-concave sequence. Also
\[
                  V_S(u+v)^{1/N}\ge V_S(u)^{1/N}+V_S(v)^{1/N}.          \tag{35}
\]

*Proof.* The general volume theorem is due to [Brändén and Huh, §4.1](https://arxiv.org/abs/1902.03719). Here is a direct proof for these coefficients. Give each row \(N\) distinguishable copies, each carrying a generic vector of
\(L_i=\operatorname{span}\{e_j-e_k:j,k\in S_i\}\).
A list of \(N\) copies is a basis exactly when it passes the sublist condition of Theorem 17. Necessity follows by dimension on the union of any sublist. Sufficiency follows from the tree found there, which exhibits a nonzero determinant for some choice of vectors. Simultaneous genericity follows by avoiding finitely many nonzero polynomial zero sets. In fact any shorter list satisfying the same inequalities is independent for generic choices, by appending full-set rows to reach \(N\) and applying the same argument.

When the total span is full, the support of (33) is precisely the type counts of bases. It has symmetric exchange. Represent two counts by bases using initial copies within each type. For a copy in the first but not the second, expand it in the second basis and re-expand in the first. Its own coefficient one is a sum of products, so some copy in the second but not the first has both coefficients nonzero. Exchanging this pair works both ways. Its type has a deficit in the first count. This proves the required M-convex support condition.

Fix \(N-2\) copies. If dependent, the corresponding coordinate Hessian after differentiation vanishes. Otherwise project the remaining spaces modulo their span, into dimension two. After removing zero spaces the matrix of second derivatives divided by \(N!\) is
\[
                    \mathbf1\mathbf1^\top-\sum_L\mathbf1_L\mathbf1_L^\top, \tag{36}
\]
where each \(L\) collects the types with the same one-dimensional image. A two-dimensional type belongs to none of these classes and can be used twice. This follows because two generic vectors complete the basis unless confined to one line. There are enough remaining copies for both choices. Thus the matrix is nonpositive on the sum-zero subspace. We use the equivalent definition of a Lorentzian polynomial with nonnegative coefficients by M-convex support and at most one positive eigenvalue in every quadratic coordinate derivative. This proves those conditions. Degrees zero and one are immediate.

We give the passage to arbitrary directions to make the signature argument explicit. Induct on the number of strictly positive directions in a contraction to degree two, keeping the other differentiations coordinate ones. Before the last positive direction \(v\), write \(f\) for the resulting cubic, \(H_i=\nabla^2\partial_i f\) and \(H=\sum v_i H_i\). By induction each \(H_i\) has at most one positive eigenvalue. Discard unused variables. For a nonzero cubic the graph of the nonnegative symmetric \(H\) is connected on these variables. Indeed, fix copies for the coordinate differentiations. Bases extending them are connected by single exchanges keeping the fixed copies (expand a desired new basis vector and remove a vector outside the desired basis with nonzero coefficient). A positive differentiation permits deletion of any remaining factor. Hence every pair of distinct types co-occurring in a residual basis appears in \(H\), and consecutive residual bases share a copy since at least three remain. This proves connectedness, including the one-variable case.

By symmetry \(H_i v=H e_i\) and \(v^\top H_i v=(Hv)_i>0\). Subtracting the \(H_i\)-orthogonal projection along \(v\) gives
\[
 H_i\preceq (H e_i)(H e_i)^\top/(Hv)_i,\quad
 H\preceq H D H,\qquad D=\operatorname{diag}(v_i/(Hv)_i).
\]
The symmetric \(K=D^{1/2}HD^{1/2}\) has \(K\preceq K^2\) and a positive eigenvector \(D^{-1/2}v\) of eigenvalue one. Conjugating by its diagonal gives a stochastic matrix, so every eigenvalue has absolute value at most one, and connectedness makes the eigenvalue one simple by the maximum principle. The inequality excludes eigenvalues strictly between zero and one. This completes the induction. Limits allow zero coordinates.

For a nonzero homogeneous derivative \(F\) of degree \(k\ge2\), its Hessian \(H_x\) at \(x>0\) is a positive multiple of such a contraction. Euler's identities give \(H_x x=(k-1)\nabla F\) and \(x^\top H_x x=k(k-1)F\). Projection along \(x\) yields
\[
                    H_x\preceq \frac{k-1}{kF}\nabla F\nabla F^\top .
\]
This is concavity of \(F^{1/k}\), hence log-concavity. Homogeneity and concavity give (35). The same one-positive-direction projection on the final quadratic gives (34), first with positive vectors and then by continuity. Polarizing in two vectors proves the coefficient assertion. \(\square\)

### 7.3 What the mixed support certifies

**Theorem 19 (rooted full exponents).** Use radius one in a strong graph. For \(U\subseteq V\) form the undirected multigraph \(F_U\) of the stars of all tails in \(U\), one edge for each outgoing arc. Then
\[
 \exists\alpha\text{ in (33) with }\alpha_i=d_i^+\ (i\in U)
        \quad\Longleftrightarrow\quad F_U\text{ is a forest}.          \tag{37}
\]
Suppose for each \(r\) in a nonempty set \(R_0\) there are \(q\) distinct tails \(U_r\subseteq R_0\) including \(r\), reachable from \(r\) by paths within \(U_r\), satisfying (37). Then weighted CH holds. One such root already gives \(n\ge1+\sum_{i\in U_r}d_i^+\ge1+q\delta^+\).

*Proof.* For \(S_i=\{i\}\cup O(i)\) a basis of \(L_i\) is the outgoing star. Taking all \(d_i^+\) vectors of each selected type is independent iff the star vectors together are independent, equivalently a forest by cycle summation and leaf elimination. The generic basis model above extends any independent choice to a basis since the full graph is connected. This proves (37), and also that the individual variable degrees in (33) are \(d_i^+\).

The selected stars are connected by the paths. Each tail other than \(r\) has an incoming edge on a rooted spanning tree of the selected tails. No further edge can enter that tree without forming an undirected cycle. Every external head can be touched at most once for the same reason. Thus the open rows are disjoint and omit \(r\). Counting gives the order bound. Stack their indicator rows on \(R_0\) and use a stationary probability on \(R_0\) as in §6.1, extending by zero. \(\square\)

On the tight interval the \(q\) tails \(r+jd\), \(0\le j<q\), meet (37). At equality they give the negative Lehman identity of §6.3. The theorem translates a marked mixed coefficient into a packing. Its converse as a test of weighted CH is false. For \(g=q+1\), take \(C_g[C_g,\ldots,C_g]\). Both degrees are \(g+1\), \(n=g^2=1+q(g+1)\), so this is a tight weighted example. For an internal arc its two tails share the next block. For a cross arc the two tails share the target's internal successor. Hence every reachable selection of at least two tails has a triangle in the undirected union of its stars. Even at exact equality no required monomial exists. This does not exclude other uses of the mixed support.

## 8. Four exact separations on strong free graphs

Each pair below works for every \(q\ge2\). The slack of the game is \(1-\gamma\). We distinguish varying that number from changing the truth value of (1).

**A. Equal Lipschitz Ehrhart polynomials, different minimum outdegrees.** From \(I(qd+1,d)\), \(d\ge3\), delete all arcs into 0 except the unit step from \(n-1\). Call the result \(D\). It contains the spanning unit cycle, stays free by deletion and has \(\delta^+=d-1,\ \delta^-=1\). Compare \(D\) with its reverse. The map \(x\mapsto-x\) interchanges the pinned hulls unimodularly. Even their full face lattices and every dilation count agree, while the minimum outdegrees are \(d-1\) and one.

**B. Equal distance ranks, different weighted slack.** On \(n=qd+1,\ d\ge2\), compare \(I(n,d)\) and \(C_n\). Their distance rank triples are both \((n,n,n)\). The slacks are zero and \(1-(q+1)/n>0\) by the uniform saddles. Both have the triangulation of Theorem 9.

**C. A common dual law with opposite clutter behavior.** Take \(C_{2q+1}\) and add just \(0\to2\) in its mate. Both retain the spanning cycle, and the new cycle has length \(2q>q\). In both graphs all indegrees are at most two so the same uniform law belongs to \(Q\). The closed rows of the first graph form the odd cycle edge clutter. Its all-halves vector is a vertex, since the tight equations \(x_i+x_{i+1}=1\) uniquely determine it on an odd cycle. In the mate the enlarged row zero contains row one, so the reduced clutter is a path. A path incidence matrix is totally unimodular. Change signs of alternate columns to give opposite signs on every edge. A square minor either has a row with at most one nonzero, permitting expansion, or kills the all-ones vector. Appending unit rows preserves the property by expansion, giving integral covering and packing vertices for integral right sides by Cramer's rule. The odd cycle clutter is even minimally nonideal, since deleting a vertex leaves a path and contraction leaves a path with singleton constraints, with later minors integral by §6.2. Thus ordinary idealness is unnecessary for a certificate. A free example without any certificate would itself refute weighted CH.

**D. Identical neighborhood simplices, different saddle values.** Put \(n=4q+3,\ k=2q+1\). Take the forward unit cycle plus \(0\to k\), and the backward unit cycle plus \(1\to k\). The closed out-neighborhood of \(i\) in the forward graph is literally the closed row \(i+1\) in the backward graph. Hence the whole family of Minkowski sums agrees after a cyclic permutation of the weights. Incoming sums likewise agree up to a permutation of output coordinates. The chord displacements in the two orientations are \(s=k,n+1-k\), both odd. The only simple cycles have lengths \(n\) and \(n-s+1>q\).

Relabel in the direction of each cycle with chord tail zero. For the unit successor permutation matrix \(P_0\) set
\[
 U=(I+qP_0)^{-1},\quad U_{ij}=\frac{(-q)^{(j-i)\bmod n}}{1+q^n},
 \quad h=\frac1{q+1},\quad a_s=\frac{qh}{1+qU_{s0}} .
\]
The inverse follows by summing a geometric progression. Direct multiplication by \(I+qP_0+q e_0e_s^\top\) and its transpose gives the two respective solutions with right side \(\mathbf1\)
\[
 x=h\mathbf1-a_s Ue_0,\qquad y=h\mathbf1-a_s U^\top e_s .
\]
Since \(n-s\) is even, \(U_{s0}>0\), and every positive entry of \(U\) is at most \(q^{n-1}/(1+q^n)<1/q\). Thus both solutions are positive. Their common total is
\[
                    \beta_s=nh-\frac{qh^2}{1+qU_{s0}} .              \tag{38}
\]
It is optimal by (28), exceeds one since \(nh-qh^2>1\), and differs at the two displacements. The universal inequalities (34),(35) and even all coefficients of the unmarked first-ball polynomial therefore fail to determine the slack. The specific lost datum here is the matching of rows to their own column in \(M=qH-(q-1)I\). This is an obstruction to recovering the numerical optimum. It does not prove impossibility of bounding it on the whole free class.

One can also see the limitation of the abstract volume inequalities independently of this pair. The proofs of (33)–(35) allow arbitrary nonempty sets, with no return exclusion. The complete family \(S_i=V\) occurs at radius \(q\) on every tight interval. Its polynomial is the pure power \((\sum x_i)^N\). At this radius the sets treat each immediate successor and each distance-\(q\) vertex identically. The extra ingredient in (37) is the first-step incidence with its roots retained.

## 9. Exact finite verification

The proofs above are uniform in the cutoff. The [standalone verifier](verify_astra_datg19.py) supplies finite comparisons by different calculations. Its assertions use integers and rational numbers, with no numerical eigenvalue threshold or tolerance. It reads no repository data. From the repository root run

```bash
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 /usr/bin/time -v /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg19_polyhedral_tropical_ehrhart_lorentzian_allq/verify_astra_datg19.py
```

The recorded run exited **0**, with **zero warnings**, **10.80 seconds** wall time and **35,864 KiB** maximum resident set size. A directory scan found no bytecode cache. Timing and memory are observations on this host.

| Family | Exact checks performed |
|---|---|
| Score geometry | 23 box facet systems, 206 Ehrhart comparisons, six enlarged-class duals, six additional substitutions and 18 comparisons of block-total charts with direct active bases |
| Lattice cones | Eight complete Hilbert lists by opposite pulling orders, with low grades also checked against direct grid enumeration. Cone residues use the adjugate modulo the simplex index. |
| Blocking | 136 free graph/cutoff cases from all 42 oriented four-vertex isomorphism types at cutoffs \(2,3,5,7\) after filtering. There were 239 covering and 1,158 unit packing vertices, 667 distinct feasible nonempty numerical minor systems and 4,175 total-unimodularity minors. |
| Metric and rank | 12 polytropes, 34 dilations, 125 shortest-cycle rank tests with 30 equality instances, and 12 signed shortcut costs tested by cycle means, min-plus walks and the eigen-equation |
| Mixed geometry | 19 volume polynomials, 602 individual polarizations from 1,105 geometric hull evaluations, 1,177 coordinate Hessians, 344 star subsets and ten incoming ball support comparisons |
| Obstructions | Four reversal pairs, four distance-rank pairs, six odd-cycle/chord pairs and eight rematched chord pairs, with eight tight cyclic substitutions failing the rooted monomial test |
| Algebraic controls outside the free class | Eight inverse tests with 1,844 signed complementary-minor checks, and five direct defect-simplex reconstructions |

The following sample includes the full body in every face vector. Volumes of \(R\) are in dimension \(n\), those of \(\mathcal L\) in dimension \(n-1\).

| \((q,d)\) | \(f(R)\) | \(\operatorname{Vol}_{\mathbb Z}R\) | \(f(\mathcal L)\) | \(\operatorname{Vol}_{\mathbb Z}\mathcal L\) |
|---|---|---:|---|---:|
| \((2,1)\) | \(8,12,6,1\) | \(3\) | \(3,3,1\) | \(9\) |
| \((3,1)\) | \(16,32,24,8,1\) | \(116/9\) | \(4,6,4,1\) | \(64\) |
| \((4,1)\) | \(32,80,80,40,10,1\) | \(67985/1024\) | \(5,10,10,5,1\) | \(625\) |
| \((2,2)\) | \(52,150,160,75,15,1\) | \(91975/896\) | \(15,35,30,10,1\) | \(225\) |
| \((3,2)\) | \(254,1029,1687,1428,665,168,21,1\) | \(142396825300037/31376276640\) | \(35,133,210,168,70,14,1\) | \(22393\) |

For example, the box of \(I(5,2)\) has 188 Hilbert elements of maximum grade 14. A list of its 52 primitive vertex rays alone would miss most of the basis. For the dual of a doubled class over \(C_4\) at its tight cutoff, ten elements occur up to grade 47.

**How the comparisons work.** The metric tests compare integral potentials, ordinary faces by tight-mask intersections, volumes by pyramids over facets, and ordered partitions of fractional parts. At a face the lattice directions are constants on the tight components. An additional arc equality defining a facet has primitive normal the difference of two such coordinates, so the integral arc slack is the lattice height in the pyramid calculation. Tropical support rank is checked by recursively peeling uniquely matched squares, with ordinary ranks of explicit lifts and exact rectangle covers as separate computations. The mixed tests expose Minkowski vertices by strict coordinate orders and triangulate with the subset bounds of §7. Polarization by finite differences then recovers the mixed coefficients independently of the union test. For mixed Hessians \(H\), principal minors test positive semidefiniteness of
\((H\mathbf1)(H\mathbf1)^\top-(\mathbf1^\top H\mathbf1)H\).
Integer powers compare each polarized coefficient against geometric interpolation between endpoints, yielding the binomial expansion bound in (35).

The inverse controls deliberately use cycles of length at most the cutoff, including reciprocal two-by-two matrix data for the zero-diagonal branch. Every proper induced subgraph there has a sink. These inputs exercise the formulas in a regime where a failure exists. **None is a free counterexample.** The all-parameter results rest on the paper proofs. No Lean certification is claimed.

## 10. What remains open

1. The main missing step is to preclude a nonnegative inverse of \(I+qA-J\) on every free induced-minimal candidate. The shared deletion laws in (31) constrain its minors. We have no contradiction from the vanishing short closed walks. Thus unrestricted (1) and \(\mathrm{LiteralAllQCH}(q)\) remain open here.
2. The face, Hilbert and volume formulas for general substitutions and interval boxes are finite enumerators. They need not be small. A direct classification of their indecomposable grades and their least Ehrhart periods without triangulation remains to be found.
3. Equality of arc rank and girth forces complete cyclic classes. Full distance rank and the existence of an alcove triangulation are universal. A useful intermediate rank or metric condition treating arbitrary prime inputs is still missing.
4. The first-ball polynomial loses the matching of centers, and the rooted full-exponent test fails even at equality. The examples vary optimal slack, never the truth of weighted CH. Whether a stronger mixed-volume argument retaining the diagonal can force a certificate for every free input is unresolved.

At the universal level the two targets in item 1 are equivalent for each fixed cutoff. Indeed, from a strict positive probability witness \(w\) on a graph, choose positive integers \(h_i\equiv1\bmod q\) with \(h_i/L\to w_i\) as \(L\to\infty\). Such a witness can be made positive by Proposition 1. Replace each vertex by a tight interval of order \(h_i\) and degree \((h_i-1)/q\), allowing a singleton. The new graph is free by projection. Each vertex over \(i\) has \(1+q d^+=h_i+q h(O(i))>\sum_jh_j\) for all sufficiently large \(L\), by strictness at finitely many rows. This contradicts the literal bound. The reverse implication is the uniform input to (1). This reduction explains why the remaining inverse obstruction has the full strength of the problem.

