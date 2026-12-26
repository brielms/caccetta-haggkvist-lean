# Directed intersections and the weighted girth game

**Pure DATG · Pillar 95 · Every integer \(q\ge 2\)**

## Abstract

A short-cycle equation can vanish identically on a representation space and still contribute an entire obstruction direction. We calculate this excess for fixed supports, for variable supports at saturated graphs, and after dividing by change of basis. A second collection of intersections, cut out by score equations, has an ordered real part. Counting its transverse points with a specified sign test recovers the weighted Caccetta–Häggkvist inequality.

Two sufficient conditions come from a smaller complex at the predecessors of one vertex. The first charges the ranks of two restriction maps on obstruction cohomology. The second measures the transfer of two symmetric tensors by a quantized commutator. Its exchange term involves the square of a Gram matrix. For each cutoff we construct pairs of strong prime graphs of equal order on which exactly opposite tests succeed, both degree sequences are irregular, and the adjacency is nonnormal. Neither of the two tests of Pillar 66 nor any of the three tests of Pillar 68 succeeds on these graphs.

Finally, two arrangements of four cyclic cells have the same unmarked deformation complexes, virtual data, adjacency characteristic polynomial and all two-point correlations, but different positive game values. A single cubic trace resolves the ambiguity. We give separate sharp recovery statements for that experiment and for general graphs. The results are sufficient conditions and information bounds. Unrestricted weighted CH remains open here.

## 1. Objects, conventions and the order condition

Write \(V\ne\varnothing,\ n=|V|,\ e=|E|,\ A_{ij}=[i\to j]\) for a finite simple loopless digraph \(D\). Write \(I(j)\) for predecessors, \(O(i)\) for successors, \({\bf1}\) for a vector of ones, \(g=q+1\), and \(\Delta=\{x\ge0:{\bf1}^t x=1\}\). A shortest positive closed walk is simple, by cutting at a repeated vertex. Consequently \(\mathrm{QFree}(q)\) means that all closed walks of lengths \(1,\ldots,q\) are absent. Such graphs are oriented. Throughout,
\[
 M=I_n+qA,\qquad v=v_q(D)=\max_{w\in\Delta}\min_i(Mw)_i
   =\min_{p\in\Delta}\max_j(M^tp)_j .                              \tag{1}
\]
A positive tight pair means \(p,w>0\) in the two simplices with both scores identically one. We also discuss equality on a proper support. Uniform \(w\) shows that \(v\le1\) implies \(1+q\min_i|O(i)|\le n\).

**Lemma 1 (ordered duality).** Both extrema in (1) are attained and agree. On every nonempty principal subgraph \(X\), \(M_X\) is invertible and neither \(M_X^{-1}{\bf1}\) nor \(M_X^{-t}{\bf1}\) has a zero coordinate.

**Proof.** Compactness gives attainment. Pairing gives the inequality from left to right. If the left side is \(c\), the compact convex hull of columns and \([c+\epsilon,\infty)^n\) are disjoint for \(\epsilon>0\). A closest pair exists by truncating the second set to a sufficiently large box. The vector pointing from the first point to the second separates the sets, as follows by differentiating squared distance on line segments from the two minimizers. Its coordinates are nonnegative by the unbounded rays. Normalize to sum one and take a convergent subsequence as \(\epsilon\downarrow0\). This gives a row law with every load at most \(c\). For the last assertions reduce the determinant and each determinant with one column replaced by ones modulo \(q\). They are all \(1\bmod q\), including for the transpose. \(\square\)

We work over \(\mathbb Q\), extend to \(\mathbb C\) for Euler characteristics, and use the ordered reals for probabilities. All products of complexes use cohomological grading with \(E[k]^i=E^{i+k}\). A displayed tangent complex is the fiber at a geometric point unless given over a ring. Its dual is the cotangent complex, with degrees reversed. We record virtual dimension as the alternating sum of tangent dimensions. For a smooth truncation we use the intrinsic Behrend weight, and for an intersection we also specify the virtual class. These operations answer different questions.

The presentations matter. Our main object at \(D\) uses the fixed arrow space, the short trace equations and the score equalizer. We also give the ambient short-cycle model. [Pillar 40, §§2–3](../astra_datg40_directed_algebraic_geometry_nullstellensatz_slice_rank_allq/report.md) studies the classical schemes. The word decomposition of [Pillar 62, §3](../astra_datg62_directed_infinity_categories_quasicategories_segal_allq/report.md) will be used at the level of individual walks. Our two-form pairs positions and momenta. [Pillar 66](../astra_datg66_directed_symplectic_poisson_momentum_polytopes_allq/report.md) starts with skew adjacency. The Koszul complex below resolves a zero section in a polynomial space. The path-algebra resolutions of [Pillar 68](../astra_datg68_directed_operads_koszul_ainfty_bar_cobar_deform_allq/report.md) have different generators. The interface with Pillar 90 is the invertible-arrow chart, where we exhibit the residual simultaneous conjugation explicitly. No character-variety or metric correspondence is assumed.

## 2. The complexes and their counts

### 2.1. An intersection calculation

For \(f=(f_1,\ldots,f_b):\mathbb A^a\to\mathbb A^b\) use the following coordinate algebra of the derived intersection with zero.
\[
 K(f)=k[x_1,\ldots,x_a]\otimes\Lambda(\eta_1,\ldots,\eta_b),
 \quad |\eta_i|=-1,\quad d\eta_i=f_i,\quad dx_j=0.                 \tag{2}
\]
Indeed, in the target algebra the same complex with \(d\eta_i=y_i\) resolves the origin. One factor has injective multiplication by \(y_i\) with quotient \(k\), and the tensor product over the field splits as its constant part and contractible summands. Base change gives (2) directly. This construction keeps repeated or redundant equations.

**Proposition 2 (rank and excess).** With \(J=df_x\), \(\rho=\operatorname{rank}J\), the perfect complexes are
\[
 \mathbb L=[(k^b)^*\xrightarrow{J^t}(k^a)^*]_{-1,0},\qquad
 \mathbb T=[k^a\xrightarrow J k^b]_{0,1},\qquad
 \begin{array}{c|cc}
 &\text{motions}&\text{obstructions}\\ \hline
 \mathbb T&H^0=\ker J&H^1=\operatorname{coker}J\\
 \mathbb L&H^0=(\ker J)^*&H^{-1}=(\operatorname{coker}J)^*
 \end{array}                                                        \tag{3}
\]
of dimensions \(a-\rho,b-\rho\) in the indicated columns, with virtual dimension \(a-b\). Over the algebra itself the cotangent module has free generators \(\delta x_j,\delta\eta_i\), differential \(d\delta\eta_i=\sum_j(\partial_j f_i)\delta x_j\). If the equations reduce by invertible changes of generators to \(\rho\) coordinate functions and \(b-\rho\) zeros, the negative cohomology sheaves are free on the truncation of ranks
\[
 \beta_i=\binom{b-\rho}{i}\quad\text{in degree }-i,\qquad
 B(u)=(1+u)^{b-\rho}.                                              \tag{4}
\]
We call (4) the local intersection Betti polynomial. It counts ranks over the classical ring.

**Proof.** The algebra is free in successive stages on the indicated generators. A derivation to a module is freely specified by their images, with differential obtained by differentiating (2). This computes the derived module of differentials directly on the free presentation. Tensoring with the point and dualizing gives (3). For a square-zero lifting problem, the error of arbitrary lifts of \(x\) changes by \(J\) times the correction. Thus its class in the cokernel is precisely the obstruction. After the stated change of generators the coordinate factors resolve the classical ring as above, leaving an exterior algebra with zero differential. Affine-linear systems always have this description when consistent by elimination. An inconsistent system has a linear combination of generators with differential one, hence is contractible by multiplication by that combination. \(\square\)

Here are the counting conventions and their justifications in the smooth cases used below.

* In the coordinate situation of (4), let \(Y\) be the smooth truncation of dimension \(d=a-\rho\), with trivial excess bundle of rank \(l=b-\rho\). The virtual structure sheaf in the group of coherent sheaves is \((1-1)^l[\mathcal O_Y]\) by alternating (4), with \(0^0=1\). The zero-section virtual cycle is \([Y]\) for \(l=0\) and zero for \(l>0\). Indeed the ordinary normal cone is the rank-\(\rho\) coordinate subbundle of the equation bundle, by taking the associated graded in the coordinate ideal. Intersecting with zero gives the ordinary transverse intersection in these coordinates. In a remaining trivial direction the parallel section at one is disjoint, rationally equivalent to the zero section by the family of constant translates. This computes the refined intersection, including the vanishing. We use this calculation on charts with a globally split excess when asserting the cycle globally.
* For smooth \(Y\) the intrinsic Behrend function is \((-1)^d\). In its normal-cone definition the single cone component projects with multiplicity one in the distinguished cycle, with sign \((-1)^{\dim Y}\). The local Euler obstruction of a smooth component is one, since its tangent bundle already extends on the identity Nash transform and the radial field in a coordinate ball has local index one. Thus \(\chi_c(Y,\nu)=(-1)^d\chi_c(Y)\). A complex affine \(d\)-space has compactly supported Euler characteristic one by its one-point compactification. A torus of positive dimension has zero by deleting the coordinate hyperplanes and inclusion-exclusion. In particular a transverse isolated rational point has degree and weight \(+1\). We never take the degree of a nonproper positive-dimensional cycle.
* For a smooth truncation with a groupoid presentation by a smooth group of dimension \(b_0\), we give the stack weight using smooth pullback with sign \((-1)^{b_0}\). Equivalently the local dimension in the preceding sign is the dimension of the atlas minus \(b_0\). Changing a smooth chart adds its relative dimension to both terms on a common refinement. For positive-dimensional stabilizers we give ordinary Euler numbers only for specified framed or rigidified spaces.

These elementary cases use the conventions of [Behrend, *Donaldson–Thomas invariants via microlocal geometry*](https://arxiv.org/abs/math/0507523). No global comparison theorem for virtual degrees is needed.

### 2.2. Equalizers and the score field

The fixed-level score intersection \(E_D(t)\) has \(f=Mw-t{\bf1}\). At every level it is a transverse point \(w=tM^{-1}{\bf1}\), virtual dimension zero and \(B=1\). The dual uses \(M^t\). The normalized moving-level equations and fixed-level normalization are respectively
\[
 \begin{pmatrix}M&-{\bf1}\\ {\bf1}^t&0\end{pmatrix}
 \binom wt=\binom0{1},\qquad
 Mw={\bf1},\quad{\bf1}^tw=1,\qquad s={\bf1}^t M^{-1}{\bf1}.         \tag{5}
\]
Eliminating \(w\) gives \(st=1\) in the first problem. It is empty for \(s=0\) and otherwise a transverse point of level \(1/s\). The second is empty unless \(s=1\), when its truncation is a point with \(h^1(\mathbb T)=h^{-1}(\mathbb L)=1,\ h^0=0\), virtual dimension \(-1\), \(B=1+u\), zero virtual cycle and Behrend weight \(+1\). These conclusions follow by subtracting the linear combination of the first equations from the last. The dual has the same \(s\). If the arrows vary, the linearized first equation is \(M\dot w+q\dot A w-\dot t{\bf1}\). Near the Boolean adjacency the inverse minor is a unit, so adjoining a fixed-level equalizer to any of the following arrow models eliminates \(w\) and adds only contractible factors.


### 2.3. Short-cycle loci and two kinds of vanishing

In the complete zero-diagonal arrow space of dimension \(N=n(n-1)\), introduce one equation \(m_C=\prod_{ij\in C}X_{ij}\) per simple directed cycle up to rotation of length \(2\) through \(s_0=\min(q,n)\). Put
\[
 b_q=\sum_{l=2}^{s_0}\frac{n!}{l(n-l)!},\qquad
 R_q(D)=\#\{(i,j):i\ne j,\ 1\le\operatorname{dist}_D(i,j)\le q-1\}.
                                                                         \tag{6}
\]
Use (2) with this list. A point over a field lies in the truncation exactly when its nonzero support is free, by the product test. At \(A\) each nonzero differential has exactly one missing arrow, the reverse of a path counted by \(R_q\). Every such reverse occurs, using a shortest path, and different arrows give independent coordinate functionals. Hence \((h^0,h^1)(\mathbb T)=(N-R_q,b_q-R_q)\) and \(\operatorname{vdim}=N-b_q\). The count of equations follows by ordering distinct vertices and dividing by the number of rotations.

Call the graph saturated when every missing arrow is such a reverse. On the open chart inverting the occupied coordinates, one equation for each missing arrow becomes that coordinate times a unit. Every other equation is a multiple of some missing coordinate and can be cleared by an elementary row operation. Thus (4) applies with \(\rho=N-e\), truncation \((\mathbb C^*)^e\), weight \((-1)^e\) and split excess \(b_q-N+e\). At an unsaturated point the rank calculation alone does not imply (4).

There is also a smaller trace list \(f_l=\operatorname{tr}(X^l)/l,\ 2\le l\le s_0\). It detects short returns on Boolean points by nonnegative counting. Its differential is \(\operatorname{tr}(X^{l-1}\dot X)\) by expanding the product and cyclically rotating factors. On a strong free graph of order greater than one, these \(q-1\) differentials are independent. On a shortest cycle, the distance from the first to the vertex \(j\) steps along it is \(j\) for \(1\le j\le q-1\), since a shortcut shortens a closed walk. Evaluating on the reversed entries gives a triangular matrix with nonzero diagonal. In formal coordinates these equations can be used as part of a coordinate system, since an invertible linear term admits a formal inverse by recursively cancelling each next homogeneous error. Thus the completed local trace intersection is smooth, with \(h^0=N-q+1,\ h^1=0,\ B=1\).

For our **fixed-support model** take \(X_{ij}=0\) off \(E\) and retain the trace targets \(l=2,\ldots,q\), even for \(q>n\). Write \(b=q-1\). Each entry of \(X^l\) is the sum of ordered path monomials by matrix multiplication. For every \(1\le l\le q\) each diagonal entry vanishes identically. The same argument works for block transports, for the vertex-marked traces, and for all their derivatives in the permitted arrow directions. Conversely a shortest cycle has a nonzero marked contribution at its length by specialization to ones. In particular the vanishing range is sharp when the girth is \(g\). On the fixed support the derived trace locus \(Z_D\) is exactly
\[
 K_D=k[x_e:e\in E]\otimes\Lambda(\eta_2,\ldots,\eta_q),\quad d=0,
 \qquad (h^0,h^1)=(e,b),\quad \operatorname{vdim}=e-b,\quad
 B=(1+u)^b .                                                        \tag{7}
\]
Its affine weighted Euler number is \((-1)^e\), its virtual cycle zero. The pulled-back list of all \(m_C\) replaces \(b\) by \(b_q\). Indexing equations only by actual short cycles in \(D\) gives an empty list and \(B=1\). In particular short returns vanish in **walk length**. Vanishing of negative Koszul cohomology through the same degrees would be false for (7).

**Boolean ambient version.** There is also a global finite intersection covering every graph at once. Adjoin the \(N\) equations \(X_e^2-X_e=0\) to the \(b_q\) ambient monomials. At any free point the first \(N\) rows have diagonal derivatives \(\pm1\), so the tangent triple is \((0,0,b_q)\), the virtual dimension is \(-b_q\), and \(B=(1+u)^{b_q}\). Indeed the Boolean equations resolve the product of the \(2^N\) point algebras by the one-variable resolution and the factorization into distinct roots. Tensoring with the remaining free Koszul factors preserves the resolution, by filtering by their exterior degree. On a nonfree point a monomial is one and contracts the complex. On every free point the remaining differential is zero. Thus the Behrend function on the truncation is one, the virtual cycle is zero for \(b_q>0\) and the ordinary point sum otherwise. The weighted Euler number is exactly
\[
 \sum_{\mathcal B\subseteq\mathcal C_q}
       (-1)^{|\mathcal B|}2^{\,N-|\bigcup_{C\in\mathcal B}E(C)|},       \tag{7a}
\]
where \(\mathcal C_q\) is the list in (6). Fixing all arrows of the chosen cycles to one leaves precisely the displayed number of Boolean assignments. Expansion of the product of the indicators of avoiding each cycle proves the formula. This model has the same local virtual and Behrend data at the two points in §8.

### 2.4. Derived representations and gauge

Give each vertex a vector space \(k^{r_i}\) and each arrow a map \(X_{ij}:k^{r_i}\to k^{r_j}\). Use the block operator with block \((j,i)\) equal to \(X_{ij}\) and the same \(b\) scalar trace equations. Write
\[
 a=\sum_{i\to j}r_i r_j,\qquad c=\sum_i r_i^2,\quad
 \mathbf R\mathcal M(D)=[\operatorname{Spec}K(f)/\prod_i GL_{r_i}].
                                                                         \tag{8}
\]
Here the derived quotient means the action groupoid of the displayed free differential algebra, with trivial action on its invariant trace generators. At \(X\), put
\(\partial_X(u)_{ij}=u_jX_{ij}-X_{ij}u_i,\ h=\dim\ker\partial_X\).
Its deformation complex and cohomology are
\[
 [\bigoplus_i\mathfrak{gl}_{r_i}\xrightarrow{\partial_X}
       \bigoplus_{i\to j}\operatorname{Hom}(k^{r_i},k^{r_j})
           \xrightarrow{0} k^b]_{-1,0,1},\quad
 (h^{-1},h^0,h^1)=(h,a-c+h,b),\quad \operatorname{vdim}=a-c-b.       \tag{9}
\]
Indeed \(1+\epsilon u_i\) changes arrows by precisely \(\epsilon\partial_X u\) for \(\epsilon^2=0\). The source gives infinitesimal isomorphisms between lifts, leaving the indicated automorphisms and isomorphism classes. The obstruction calculation is (3), and the trace differential vanishes by the walk argument. Dualizing gives \((b,a-c+h,h)\) in cotangent degrees \(-1,0,1\). The classical quotient is smooth of stack weight \((-1)^{a-c}\), with the split exterior factor of (7) and zero virtual cycle by the trivial unused equation. The framed affine atlas has weighted Euler number \((-1)^a\).

For common rank \(r\), invert all arrows and choose a spanning forest in the weak graph, with \(c_0\) components. Fix a frame at each root and propagate it along a tree edge using the matrix or its inverse. This unique gauge makes the forest arrows identities. The free parameters are \(e-n+c_0\) invertible matrices, acted on by one common conjugation per component if the root frames are forgotten. In (9), \(h\) is exactly the sum of dimensions of simultaneous commutants, since a gauge preserving the tree identities is constant on each component. At identity transports \(h=c_0r^2\). In rank one the rigidification is the torus of dimension \(e-n+c_0\), with Euler number zero if positive-dimensional and one otherwise, and sign \((-1)^{e-n+c_0}\). At higher rank the root-framed invertible chart also has zero Euler characteristic if there is a free matrix. Partition that matrix by the first nonzero position of its first column and factor out that entry by scaling the column. Each stratum has a \(\mathbb C^*\) factor. This calculation makes no assertion of a finite Euler integral over \(BGL_r\).

### 2.5. Exact profiles on two tight families

Let \(I(qd+1,d)\) have positive steps \(1,\ldots,d\) modulo \(qd+1\), \(d\ge1\). Let \(C_g^{\circ m}\) be the \(m\)-fold lexicographic power of the directed \(g\)-cycle, with the first different coordinate deciding each cross arrow. Both are strong by the unit steps and complete forward joins. In the interval a walk of at most \(q\) steps advances strictly between zero and the modulus. Any missing step \(r>d\) has return displacement at most \((q-1)d\), expressible as at most \(q-1\) permitted steps by taking successive blocks of size at most \(d\). In a tower a crossing closed walk projects to a positive closed walk in the outer cycle after deleting stationary steps. A missing crossing arrow has return in at most \(g-2=q-1\) joins, and missing internal arrows are handled recursively. These arguments prove freeness and saturation. The steps \(d,\ldots,d,1\) with \(q\) copies of \(d\), or a cycle inside the last level, show exact girth \(g\).

| Graph | \(n\) | In- and outdegree \(d_*\) | \(e\) | \(R_q\) |
|---|---:|---:|---:|---:|
| Interval | \(qd+1\) | \(d\) | \(nd\) | \(N-nd\) |
| Tower | \(g^m\) | \((g^m-1)/q\) | \(n(n-1)/q\) | \(N-n(n-1)/q\) |

The tower degree is \(1+g+\cdots+g^{m-1}\), by the first differing position. In both rows \(M{\bf1}=M^t{\bf1}=n{\bf1}\), giving a positive tight pair, unique by Lemma 1 and pairing. The following table substitutes either row into the actual complexes. The cotangent profile is obtained by reversing the triple.

| Intersection | \((h^{-1},h^0,h^1)\) of \(\mathbb T\) | Virtual dimension | \(B(u)\) | Behrend sign on truncation |
|---|---|---:|---|---:|
| Ambient cycle chart | \((0,e,b_q-N+e)\) | \(N-b_q\) | \((1+u)^{b_q-N+e}\) | \((-1)^e\) |
| Fixed traces | \((0,e,b)\) | \(e-b\) | \((1+u)^b\) | \((-1)^e\) |
| Rank \(r\), identity arrows, quotient | \((r^2,(e-n+1)r^2,b)\) | \((e-n)r^2-b\) | \((1+u)^b\) on atlas | \((-1)^{(e-n)r^2}\) |
| Moving normalized score | \((0,0,0)\) | \(0\) | \(1\) | \(+1\) |
| Unit normalized score | \((0,0,1)\) | \(-1\) | \(1+u\) | \(+1\) |

The score rows fix the graph. Independent products add the triples and multiply \(B\) by the split tensor decompositions. A second independent unit normalization multiplies by another \(1+u\).


## 3. Symplectic and quantized models

### 3.1. Two shifts and the critical intersection

We use the shifted cotangent and Lagrangian-intersection conventions of [Pantev–Toën–Vaquié–Vezzosi](https://arxiv.org/abs/1111.3209) and [Calaque](https://arxiv.org/abs/1612.08101). The following verification is in coordinates. Let \(U\) be the score space, a framed arrow space or their direct sum, with coordinates \(x_i\). On \(T^*[k]U\), \(k=0,-1\), take fiber coordinates \(p_i\) of degree \(k\). The tautological form, its exterior derivative and the paired tangent complex at zero are
\[
 \lambda=\sum_i p_i\,\delta x_i,\qquad \omega=\delta\lambda,\qquad
 \mathbb T_{\rm phase}=E\oplus E^\vee[k],\quad E=\mathbb T_U.        \tag{10}
\]
Here \(\delta\) denotes de Rham differentiation. The form is closed by \(\delta^2=0\) and induces an isomorphism to the dual shifted by \(k\), by the two identity blocks with the graded alternating sign. For a free differential chart such as (2) use all base generators \(x_i,\eta_j\), giving the conjugate of a generator of degree \(d\) degree \(k-d\). The fiber differential is the cotangent lift of the base differential. Explicitly it acts on fiber-linear derivations \(P\) by the graded commutator \([d,P]\), with the shift sign on the shifted module. The identity \([d,[d,P]]=0\) follows by expansion. For example, with momenta identified with the shifted coordinate derivations in (2), the primitive is
\[
 \lambda=\sum_i p_{x_i}\delta x_i-\sum_j p_{\eta_j}\delta\eta_j,
 \quad d p_{x_i}=(-1)^{k+1}\sum_j (\partial_i f_j)p_{\eta_j},\quad
 d p_{\eta_j}=0 .                                                   \tag{10a}
\]
Indeed \([d,\partial_{x_i}]=-\sum_j(\partial_i f_j)\partial_{\eta_j}\). De Rham differentiation has internal degree zero. The minus sign compensates for the odd base generator, since \(|p_{\eta_j}|=k+1\), giving \(d\lambda=0\) term by term. In (10) the base is ordinary and the second sum is absent. In either case the exterior derivative is internally closed as well. In particular the single closed two-form with all higher closed-form components zero supplies the shifted structure. On a quotient's linear deformation complex use (10) with (9) and its dual differential. Its pairing is a chain isomorphism by evaluation. This specifies the deformation complex at the zero covector even in the presence of automorphisms. Its virtual dimension is \((1+(-1)^k)\operatorname{vdim} E\).

For a function \(W\) on ordinary affine space the zero section and graph of \(\delta W\) in \(T^*U\) are Lagrangian. Their primitives restrict to zero and \(\delta W\) respectively, and they have half dimension. The resolution (2) of their intersection is
\[
 \operatorname{Crit}^{\mathbf R}(W):
 \quad d\theta_i=\partial_iW,\quad |\theta_i|=-1,\qquad
 \mathbb T=[U\xrightarrow{\operatorname{Hess}W}U^*]_{0,1}.          \tag{11}
\]
The odd form \(\sum_i\delta\theta_i\wedge\delta x_i\) is internally closed by symmetry of second derivatives and de Rham closed by construction. Its pairing is perfect on the free modules. Thus this really is a \((-1)\)-shifted symplectic intersection. It is transverse exactly when the Hessian is invertible.

Apply (11) to
\[
 W_D(p,w)=p^t(Mw-{\bf1})-{\bf1}^tw,\qquad
 W_f(y,x)=y^tf(x).                                                  \tag{12}
\]
The first has the two unit equalizers as critical equations, with off-diagonal Hessian blocks \(M,M^t\). It has one transverse critical point of weight one. For the second at \(y=0,f(x)=0\) the Hessian blocks are \(J,J^t\), so both \(h^0,h^1\) are \(a+b-2\rho\). For affine-linear consistent \(f\), the truncation is affine of that dimension and \(B=(1+u)^{a+b-2\rho}\) by (4), of virtual dimension zero. For the trace equations restricted to \(D\), \(W_f=0\) and the common dimension is \(e+b\). This gives genuine excess, even when the unit score intersection is transverse.

### 3.2. Relations for arrows, forbidden returns and reduction

For a linear map \(L:U\to V'\) the cotangent correspondence in \(\overline{T^*[k]U}\times T^*[k]V'\) is
\[
 y=Lx,\qquad p=L^t\pi.                                              \tag{13}
\]
The difference of primitives pulls back to zero. Pairing an arbitrary variation with the free variations of \(x,\pi\) shows that its orthogonal satisfies precisely (13), also for shifted momenta. This proves the Lagrangian assertion directly. The same proof with the Jacobian applies to a polynomial map, since the remaining second derivative terms cancel by symmetry. An arc \(i\to j\) contributes \(q e_i e_j^t\) to the score map, and contributes the transpose direction to the transport of mass. Copying an input by the diagonal and summing outputs implements sums of arrows. In a composition the intermediate positions and momenta are determined successively by the two free endpoints, so the eliminated equations have identity pivots.

If \(U_0\subset U\) is a coordinate subspace, \(x\in U_0\) with unrestricted \(p\) is coisotropic. Its orthogonal consists exactly of vertical translations by \(U_0^\perp\), and its reduction restricts \(p\) to \(U_0\). The graph of this reduction is (13) for inclusion, read backwards. The equations \(\delta X_{ji}=0\) on variations whenever \(i\leadsto j\) in \(1,\ldots,q-1\) steps give the coisotropic for first-order return avoidance by (6). On the saturated chart it reduces to the occupied arrows. On a general chart higher products of missing arrows remain in (2). This distinction prevents interpreting a linearized allowed direction as an actual deformation.

**Transversality in the odd phase space itself.** For an affine subspace \(Y\subset U\) the shifted conormal \(N^*[-1]Y\) takes \(x\in Y\) and odd covectors annihilating its directions. Its primitive vanishes, and a vector orthogonal to its tangents must have position in those directions and momentum in their annihilator. It is therefore Lagrangian. For a square affine system \(f(x)=Jx-c\) use \(Y_1=\operatorname{graph}(f)\) and \(Y_2=U\times0\) in \(U\times U'\). At a solution their direction spaces are complementary exactly when \(J\) is invertible, by solving \((u,Ju)+(v,0)=(s,t)\). Their annihilators are then also complementary, and conversely transversality in position degree requires surjectivity of \(J\). Hence the two shifted conormals meet transversely precisely at the ordinary transverse solutions, with zero odd covector. In general their derived intersection has the next shift, \(-2\) at the level of paired tangent complexes. Indeed the matching complex is the fiber of the difference map \(L_1\oplus L_2\to E\) into the odd symplectic tangent space. The kernel is \(L_1\cap L_2\) and the cokernel pairs perfectly with this intersection with shift \(-1\), since \((L_1+L_2)^\perp=L_1\cap L_2\). Placing the cokernel one cohomological degree later gives the claimed shift. This separates transversality of odd Lagrangians from the odd symplectic critical locus in (11).

### 3.3. Odd brackets and obstruction equations

On the polynomial odd cotangent space write \(\theta_i\) for the momenta, use left odd derivatives and set
\[
 \Delta_{\rm BV}=\sum_i\partial_{x_i}\partial_{\theta_i},\qquad
 [f,h]_{\rm BV}=(-1)^{|f|}\big(\Delta_{\rm BV}(fh)
     -(\Delta_{\rm BV} f)h-(-1)^{|f|}f\Delta_{\rm BV}h\big).         \tag{14}
\]
The bracket has degree one. Expanding leaves just the cross derivatives
\(\sum_i((\partial_{x_i}f)\partial_{\theta_i}h+
 (-1)^{|f|}(\partial_{\theta_i}f)\partial_{x_i}h)\).
This gives the graded biderivation rule and skew symmetry with shifted degrees. The graded Jacobiator is a triderivation by cancellation of the mixed terms of the product rule, and vanishes on generators because their pair brackets are constants. Also \(\Delta_{\rm BV}^2=0\) by anticommutation. For degree-zero \(W(x)\), \(d=[W,-]_{\rm BV}\) is (11), and \(\Delta_{\rm BV}d+d\Delta_{\rm BV}=0\) by symmetric second derivatives against antisymmetric odd derivatives. In particular \(d+\hbar\Delta_{\rm BV}\) squares to zero. More generally for even degree-zero actions the master expression is
\(\mathcal E(W)=\tfrac12[W,W]_{\rm BV}+\hbar\Delta_{\rm BV}W\).
The square of the deformed derivation plus Laplacian is bracketing with this expression, by Jacobi and (14) applied twice. For (12) the expression itself vanishes.

### 3.4. A star algebra with finite cyclic traces

Use the normal-ordered constant Poisson product, in the equivalence class of the constant-tensor Weyl product in [deformation quantization](https://arxiv.org/abs/q-alg/9709040),
\[
 f\star h=\sum_{\alpha\ge0}\frac{\hbar^{|\alpha|}}{\alpha!}
        (\partial_p^\alpha f)(\partial_x^\alpha h),\qquad
 H_B=x^tBp,\qquad [H_B,H_C]_\star=\hbar H_{BC-CB}.                 \tag{15}
\]
Indeed \(p_i\) acts as \(\hbar\partial_{x_i}\) with all positions on the left. Leibniz gives (15). Formal exponentials of linear forms also prove associativity coefficientwise, since on three factors the exponent acquires exactly the three ordered pair contractions, independent of parentheses. The first antisymmetric term is the Poisson bracket with \(\{p_i,x_j\}=\delta_{ij}\). The intertwiner from the Weyl product to (15) is \(\exp((\hbar/2)\sum_i\partial_{x_i}\partial_{p_i})\), as follows by applying the product rule to the exponential and collecting the symmetric cross terms. Thus every order is specified.

For precision, let \(C_l\) be the order \(l\) coefficient in (15). The obstruction to extending the earlier terms at order \(l\ge2\) is
\[
 \mathcal O_l(f,h,j)=
 \sum_{a+b=l,\ a,b>0}\{C_a(C_b(f,h),j)-C_a(f,C_b(h,j))\}
 =fC_l(h,j)-C_l(fh,j)+C_l(f,hj)-C_l(f,h)j .                       \tag{16}
\]
This is the coefficient of associativity with the order-zero terms moved across. The obstruction cochain can be nonzero, but its class modulo the displayed coboundaries is zero. No existence theorem is required.

Balanced monomials have equal total position and momentum degrees. At \(\hbar=1\) they preserve the finite spaces \(\operatorname{Sym}^r k^n\) of homogeneous polynomials. Let \(\tau_r\) denote ordinary operator trace there. It is cyclic by summing matrix entries and positive on \(U^*\star U\) over the reals, where \(x_i^*=p_i\) and products reverse. Indeed multiplication and differentiation are adjoints for the orthogonal monomial basis of squared norms \(\alpha!\). On degree one \(H_B\) acts by \(B\), hence
\[
 \tau_1(H_{B_1}\star\cdots\star H_{B_l})=\operatorname{tr}(B_1\cdots B_l).
                                                                         \tag{17}
\]
We use no cyclic trace on the full Weyl algebra, where \(1=[p_i,x_i]_\star\) at this specialization would preclude a normalized trace.

## 4. Substitution with heterogeneous children

Let \(D=G[H_1,\ldots,H_m]\) with nonempty children. Keep internal arrows and insert all joins for base arrows. Let \(P\) be the \(n\times m\) matrix of block indicators, \(n_i=|H_i|\), \(A_0=A_G\). The following rules are compositional even when a child score equalizer has negative entries.

**Theorem 3 (substitution).** The exact matrix, return and score laws are
\[
\begin{split}
 A&=\bigoplus_i A_i+P A_0P^t,\qquad M=\bigoplus_i M_i+qP A_0P^t,\\
 e&=\sum_i e_i+\sum_{i\to j}n_i n_j,\quad
 R_q=\sum_i R_q(H_i)+\sum_{1\le\mathrm{dist}_G(i,j)\le q-1} n_i n_j,\\
 v_q(D)&=\max_{z\in\Delta_m}\min_i\big(v_q(H_i)z_i+q(A_0z)_i\big).
\end{split}                                                          \tag{18}
\]
The return formula assumes free factors. Freeness of the composite is equivalent to freeness of all factors. For \(s_i={\bf1}^tM_i^{-1}{\bf1}\), \(D_s=\operatorname{diag}(s_i)\), the mass vector of the unit column equalizer and its determinant law are
\[
 (I+qD_sA_0)z=D_s{\bf1},\qquad
 w_i=(1-q(A_0z)_i)M_i^{-1}{\bf1},\quad
 \det M=\prod_i\det M_i\cdot\det(I+qD_sA_0).                        \tag{19}
\]
Here \(w_i\) denotes the whole child vector. The analogous dual rule uses \(A_0^t\).

**Proof.** Reading entries gives the first line. A crossing walk compresses uniquely to a base word with one internal walk, possibly constant, for each visit. Conversely the joins permit every such decoration. A cycle crossing between children therefore projects to a positive base return, and a base cycle lifts using one label per child. Short paths between distinct children have the base distance, and short paths within one cannot leave it. This proves the return claims. At fixed masses \(z\) each child receives a constant external score. Its best internal minimum is \(z_i v_q(H_i)\), also when \(z_i=0\). These maxima are simultaneous by using the optimizing laws independently. For (19) adjoin equations \(z=P^tw\) to the unit system. Eliminating \(z\) gives \(M\), and eliminating the invertible diagonal blocks gives the displayed system. Both eliminations use unit triangular operations, proving the determinant identity without dividing by any \(s_i\). \(\square\)

**Complexes.** The tangent of this last gluing has block rows \((\bigoplus M_i,qP A_0)\) and \((-P^t,I)\), with transpose for cotangents. Eliminating the second row removes a contractible position-equation pair for each child. More generally an interface with infinitesimal matching rule \(L:E\to F\) on complexes has tangent \(\operatorname{Cone}(L)[-1]\), explicitly \(E^j\oplus F^{j-1}\) with differential \((x,y)\mapsto(dx,Lx-dy)\). This follows by adjoining a shifted generator for each matching equation as in (2), or directly by differentiating the adjoined generators. The dual gives the cotangent rule and the virtual dimension is \(\chi(E)-\chi(F)\). In particular the formula retains the kernel and cokernel when a matching map drops rank.

For (9) take the direct sum of child gauge spaces and arrow spaces, then add one degree-zero Hom space per cross arrow, with the additional rows \(u_vX_{uv}-X_{uv}u_u\). Keep one copy of the \(b\) global degree-one targets. In the free case all their differentials vanish. The virtual dimension is the sum of the child virtual dimensions plus
\[
 \sum_{i\to j}\Big(\sum_{u\in H_i}r_u\Big)
                \Big(\sum_{v\in H_j}r_v\Big)+(m-1)b.               \tag{20}
\]
The common gauge kernel is the intersection of the child kernels with the cross equations, so (9) computes the actual cohomology. Omitting gauge gives the framed rule. If one starts with separate ghost lists for the children, replace them by the single global list, since each short trace is the sum of the internal traces. For the ambient monomial model one instead keeps \(b_q(n)\) generators, one per ambient cycle, and uses (6),(18). More explicitly a crossing cycle generator is the product along the cyclic base word decorated by internal paths, restricted to distinct lifted vertices and taken once up to rotation. Here words for ambient variables run in the complete base on distinct adjacent letters, with unsupported entries specialized only after differentiation. Differentiating a product omits one arrow at a time. This reconstructs the full complex, including nonlinear residual equations.

**Forms, brackets and quantization.** In independent arrow coordinates (10) and (14) are the sums over child and cross spaces. In score coordinates the summation \(P^t\) and repetition \(P\) use (13). In particular \(P^tP=\operatorname{diag}(n_i)\), so a normalized conjugate to the mass \(z_i=\sum_{u\in H_i}x_u\) is the *average* momentum \(\pi_i=\sum_{u\in H_i}p_u/n_i\). Subtract these averages from momenta and the positions \(z_i/n_i\) from positions. Both remainders sum to zero inside each child. Substitution in \(\lambda\) gives \(\sum_i\pi_i\delta z_i\) plus the contrast pairings. The two pairings are independent and nondegenerate, for either shift. This proves the asserted reduction, including the reciprocal factors.

In fixed vertex coordinates the bilinear part of (12) is the sum of the child actions and \(q(P^tp)^tA_0(P^tw)\). Linear terms add once. For a sum of actions the master expression is the sum of the individual expressions plus the brackets of all unordered pairs, by (14). These cross brackets vanish for the position-only actions on the doubled space \((p,w)\), whose antifields are separate. For the linear odd variables the contraction in (14) splits over the mass and contrast coordinates because the position change and momentum change are inverse transposes. The same holds for the even star contraction. Precisely, for any such decomposition into blocks \(\lambda\), the order \(l\) coefficient is
\[
 C_l=\sum_{\sum l_\lambda=l}\bigotimes_\lambda C^{(\lambda)}_{l_\lambda}
                                                                         \tag{21}
\]
on pure tensors, extended linearly. This is the multinomial expansion of the commuting contraction operators. Equations (16),(21) are an all-orders substitution rule for the obstruction cochains, including mixed contractions. In applying the rule to scores, expand \(H_M\) by (18) **before** multiplying. Discarding cross terms would in general give an incorrect commutator. For example \([H_{\oplus M_i},H_{P A_0P^t}]_\star\) is given by (15), and need not vanish. A linear change of coordinates preserves (15) under inverse transposes by the chain rule. The Lagrangian relation (13) for a noninvertible map is used as a relation, without asserting an algebra homomorphism on all phase functions.

Finally, in an iterated substitution each ordered pair of different leaves contributes at its first separating node. Block sums compose, and a decorated word refines by inserting exactly its subwords at the next level. The primitive restrictions telescope on composing (13), and the multinomial expansion (21) regroups associatively. These facts prove independence of parenthesization in the stated laws. A one-vertex child gives the identity in each construction.


## 5. Ordered virtual points and the game

A complex variety has no intrinsic positive orthant. We use an explicitly ordered selection of real points of zero-dimensional intersections. This avoids inferring inequalities from ranks or from a complex Euler number alone.

**Theorem 4 (three formulations).** Let \(B_t=[M^t\ I_n]\) with an extra last row \(({\bf1}^t,0)\), and \(b_t=\binom{t{\bf1}}1\) in block notation. For each choice \(J\) of \(n+1\) independent columns take the derived solution of \(B_{t,J}x=b_t\), extend it by zero, and retain it when all coordinates are nonnegative. Denote the sum of the retained virtual degrees by \(N_D(t)\), counting bases separately. Then
\[
\begin{split}
 v\le t
 &\ \Longleftrightarrow\ N_D(t)>0\\
 &\ \Longleftrightarrow\ \text{one of these real orthant charts has a transverse}\\[-2pt]
 &\qquad \text{intersection of the zero section and the differential graph}\\
 &\ \Longleftrightarrow\ \exists p\in\Delta\quad
 \tau_1(H_{\operatorname{diag}p}\star H_{D_j})\le t\quad(j\in V),
 \qquad D_j=\operatorname{diag}(M_{ij}:i\in V).
\end{split}                                                         \tag{22}
\]
The graph in a chart is that of the differential of \(y^t(B_{t,J}x-b_t)\). The intersection therefore has the \((-1)\)-shifted structure (11). Equivalently one can require the two \((-1)\)-shifted conormals of §3.2 for \(f(x)=B_{t,J}x-b_t\) to meet transversely over \(x\ge0\). All retained degrees equal their Behrend weights. At \(t=1\) these are formulations of weighted CH.

**Proof.** A nonnegative solution is exactly a probability and its nonnegative slack vector. If the columns on the positive coordinates are dependent, a nonzero dependence has entries of both signs since the columns are nonnegative and nonzero. Move along it to the first zero, decreasing support. After finitely many steps the support is independent. Complete it to a basis by the full row rank, which follows from the slack columns and one probability column. The reverse implication uses the retained solution. Each basis gives a transverse point by (3), and the corresponding Hessian in (11) is invertible with multiplier zero, so the critical chart retains exactly the same point and degree. Equation (17) identifies the last expressions with the column loads. Apply Lemma 1. \(\square\)

The exact value is the least threshold in (22). Equivalently minimize \(t\) under the star inequalities. This uses traces of a joint commuting family on degree one, without a positivity assumption on a formal power series. For a positive tight pair the two unit critical coordinates from (12) must lie in the open simplices. Conversely these two signs and the mass test \(s=1\) give the pair. The pairing of a positive law with a nonnegative vector of slacks forces all slacks to vanish at equality. Hence both strategies are unique by Lemma 1. In particular transversality over \(\mathbb C\) alone cannot decide (22). The redundant fixed normalization in (5) even has zero virtual class at positive tightness.

We will need a version with a boundary.

**Lemma 5 (rigidity on the used support).** Suppose \(p\in\Delta\) has support \(X\), \(M^tp\le{\bf1}\), strictly off \(X\). Then \(v=1\) holds exactly when
\[
 M_X^t p_X={\bf1},\qquad w_X=M_X^{-1}{\bf1}>0,\qquad
 q\sum_{j\in X\cap O(i)}w_j\ge1\quad(i\notin X).                   \tag{23}
\]
The extension by zero is the only optimal column law. The row law is unique if the last inequalities are strict.

**Proof.** At equality the pairing excludes all column mass outside \(X\) and forces the rows in \(X\) to bind. Lemma 1 gives a nonzero entry at every coordinate of \(w_X\), hence positivity. The columns in \(X\) must now bind. Conversely the first equation paired with \(w_X\) gives unit mass, and the remaining tests give feasibility. For the last assertion strict exterior rows force every optimal row law onto \(X\), where the transpose is invertible. \(\square\)

## 6. Two criteria from one incidence calculation

Choose a vertex \(a\) with nonempty predecessor set \(S=I(a)\). Use the entire set. Define
\[
 R=V\setminus S,\quad r=|R|+1,\quad
 U=\{u\in S:I(u)\cap R\ne\varnothing\},\quad Z=S\setminus U,
 \qquad F_{zu}=[u\to z]\quad(z\in Z,\ u\in U).                       \tag{24}
\]
Only anchors with \(U\ne\varnothing\) are tested. The outside positions in \(R\) are retained separately, and one unit of mass is reserved for \(S\) before normalization by \(r\). In phase space this is the reduction with block \(S\) of §4. The tests specify how to distribute the unit. There is no free row law in either test. A graph passes if some anchor passes. Requiring strict bounds off the specified support permits (23).

### 6.1. A cotangent restriction bound

Consider the derived fiber of the internal score response \(y_Z\mapsto F^ty_Z\) at zero. Indeed movements of the \(Z\) coordinates contribute precisely \(qF^ty_Z\) to rows \(U\), and \(q\) is invertible. The cotangent group in degree \(-1\) is
\[
 K=\ker(F:k^U\to k^Z),\quad d=\dim K,\qquad
 \rho(T)=\dim\operatorname{im}(K\to k^{T\cap U})
        =d-\dim\ker F_{*,U\setminus T}.                            \tag{25}
\]
The full fiber has virtual dimension \(|Z|-|U|\), and (4) gives \(B=(1+u)^d\). In particular all the numbers in (25) are differences of excess dimensions of intersections. Write \(X=R\cup\{i\in U:\rho(\{i\})=1\}\) and \(c_j=\sum_{i\in R}M_{ij}\).

**Theorem 6 (test K).** Suppose \(d>0\) and
\[
 d\,c_j+(q-1)\rho(I(j))+\rho(I(j)\cup\{j\})\le rd
       \quad(j\in V),\qquad\text{strictly for }j\notin X.           \tag{26}
\]
Then \(v\le1\). At equality \(K\) is a coordinate subspace. More precisely equality holds exactly when \(K\) is coordinate, (26) is equality throughout \(X\), and the last two tests of (23) hold. Positive tightness is equivalent to \(U=S,\ F=0\), equality throughout (26), and \(M^{-1}{\bf1}>0\).

**Proof.** Over the reals let \(P_K\) be orthogonal projection onto \(K\), extended by zero away from \(U\). The projection diagonal is positive exactly on the visible coordinates in (25). Give weight \(1/r\) to each \(i\in R\), and \((P_K)_{ii}/(rd)\) to each \(i\in S\). The trace is \(d\), so this is a probability. Let \(E_T\) denote coordinate projection. For the map \(K\to k^{T\cap U}\) its Gram operator is the compression of \(E_T\). All eigenvalues lie in \([0,1]\) by the norm inequality for restriction. Its trace is \(\operatorname{tr}(P_KE_T)\) and rank \(\rho(T)\). Thus
\[
 \operatorname{tr}(P_K E_T)\le\rho(T),
 \quad\text{with equality exactly when }E_T K\subseteq K.          \tag{27}
\]
Indeed equality forces every nonzero eigenvalue to be one. A unit eigenvector with eigenvalue one is supported in \(T\), and a zero eigenvector vanishes there. Conversely invariance gives an orthogonal splitting. The score column is the diagonal of \((q-1)E_{I(j)}+E_{I(j)\cup\{j\}}\). Apply (27) twice to bound \(rd(M^tp)_j\) by the left side of (26). This also proves the quantitative bound by the maximum of those left sides divided by \(rd\).

At equality Lemma 5 forces both restriction estimates to be equalities at every \(j\in X\), since both coefficients are positive. Subtraction gives invariance under each singleton projection there. All other coordinates already vanish on \(K\), so \(K\) is spanned by the visible coordinate axes. For a coordinate space all bounds are exact. This proves the converse by (23). If both laws are positive at value one then \(X=V\) by uniqueness, forcing \(K=k^S\). Conversely the stated full-support hypotheses imply (23). \(\square\)

Thus the criterion can be checked by ranks alone. A noncoordinate obstruction space passing (26) forces strict slack. This conclusion uses both nested restrictions, even if their dimensions agree.

### 6.2. A two-particle trace bound

Use the complementary transfers on \(k^U\) and from \(k^U\) to \(k^Z\oplus k^{\{a\}}\). The last coordinate measures the average of the incoming amplitudes at \(a\). Put
\[
 C=I+qA_{U,U}^t,\qquad L=\binom{F}{{\bf1}^t/|U|},\qquad
 W=LC,\qquad G=W^tW,\quad T=\operatorname{tr}G .                    \tag{28}
\]
Extend \(C,L\) by zero to square operators on the whole vertex space. Since \(CL=0\), (15) gives \([H_L,H_C]_\star/\hbar=H_W\). This current is the commutator of the internal score and the normalized boundary measurement. The average fixes the scale relative to the individual \(Z\) coordinates. Let \(Q=H_W\star H_W/2\) at \(\hbar=1\), and let \(N_i=H_{e_i e_i^t}\) be the occupation operator.

**Theorem 7 (test Q).** Let
\[
 b_i=\tau_2(Q^*\star Q\star N_i)=T G_{ii}+(G^2)_{ii},\qquad
 B=2\tau_2(Q^*\star Q)=T^2+\operatorname{tr}(G^2)>0 .              \tag{29}
\]
Here \(G\) is extended by zero and \(b_i>0\) exactly on \(U\). It suffices that
\[
 Bc_j+\sum_{i\in U} M_{ij}b_i\le r B
       \quad(j\in V),\qquad\text{strictly on }Z.                   \tag{30}
\]
Then \(v\le1\), with equality exactly when (30) binds on \(R\cup U\) and the last two tests of (23) hold on \(X=R\cup U\). Positive tightness holds exactly when \(Z=\varnothing\), all (30) bind and \(M^{-1}{\bf1}>0\).

**Proof.** On symmetric tensors of degree two the current \(H_W\) acts by \(W\otimes1+1\otimes W\), by differentiation of a product of two linear forms. As \(W^2=0\), \(Q\) acts by \(W\otimes W\) there and \(Q^*\star Q\) by \(G\otimes G\). Symmetric trace is ordinary tensor trace after multiplying by \((1+\sigma)/2\), with \(\sigma\) the swap. In the ordered basis
\(\operatorname{tr}((B_1\otimes B_2)\sigma)=\sum_{ij}(B_1)_{ij}(B_2)_{ji}\).
Insertion of \(E_{\{i\}}\otimes1+1\otimes E_{\{i\}}\) now gives (29), including the exchange term \(G^2\). Every column in \(U\) has positive last entry in \(W\) by (28), and the others vanish. Thus \(T>0\) and \(\sum b_i=B\). Give \(1/r\) to each exterior position in \(R\) and \(b_i/(rB)\) to \(S\). Its loads are exactly the left sides of (30) divided by \(rB\). Lemma 5 proves all assertions. \(\square\)

Both tests attain positive equality on the following nonuniform examples. In \(C_g\) replace a single vertex by \(C_g\), and use its following singleton as \(a\). Then \(S=U\) is the inserted cycle. Test K has the full kernel and test Q has a single constant row in \(W\), hence equal occupation weights. The two laws both give \(1/g\) per outer cell and \(1/g^2\) per inserted vertex. Internal scores in the inserted cycle contribute \(g/g^2=1/g\) and the join contributes \(q/g\) on either side. The singletons likewise score one. This verifies the equality clauses without a choice of optimizing weights.


## 7. Opposite separations on strong primes

For an even \(m>g\) take \(q\) singletons in a chain \(1\to2\to\cdots\to q\), a disjoint directed cycle \(B_m=(b_i)_{i\bmod m}\), and the joins \(q\to B_m\to1\). At the first \(k\) consecutive cycle positions, \(1\le k<m\), add
\[
                    b_i\longrightarrow z_i\longrightarrow1
                           \qquad(0\le i<k).                          \tag{31}
\]
There are no other arcs. Write \(D(m,k)\) for this graph and \(P=B_m\cup\{z_i\}\) for the group of size \(m+k\). The following pairs have order \(q+2l-2\) at every even \(l\ge16q\).

| Graph | \(m\) | \(k\) | K | Q | Uniform | Both 66 tests | All three 68 tests |
|---|---:|---:|---|---|---|---|---|
| \(D(2l-4,2)\) | \(2l-4\) | \(2\) | pass | fail | fail | fail | fail |
| \(D(l,l-2)\) | \(l\) | \(l-2\) | fail | pass | fail | fail | fail |

### 7.1. Structure and the two new tests

**Theorem 8.** The table holds. Each graph is strong, prime, irregular in both directions, nonnormal, free and has \(v<1\). The failures allow reselecting the anchor or the older tests' supports and parameters.

**Proof of structure.** The joins give strong connectivity, including to and from each new vertex. A cycle entirely in \(B_m\) has length \(m>g\). Any other simple cycle must run along the entire chain, with one or more vertices of \(P\). Thus the shortest cycles have length \(g\), one per \(b_i\), and none meets a \(z_i\). Vertex 1 has indegree \(m+k\) and outdegree one, while \(q\) has indegree one and outdegree \(m\). This proves both irregularities and nonnormality, since the diagonals of \(A^tA,AA^t\) differ. The uniform dual fails at 1 since \(1+q(m+k)>q+m+k\).

A module is a set whose members are indistinguishable in both directions by every outsider. A directed cycle is prime, since for a nonempty proper module a successor outside must receive from all members but has just one predecessor. Delete the new vertices to form the core. A full graph module intersects the core in a core module. Its occupied cells form a module of the base cycle \(C_g\) by testing missed cells. If all cells occur, any omitted \(b_i\) sees 1 and \(q\) differently, so the entire core occurs. This forces all new vertices by nonuniformity. In one cell the intersection is a singleton or \(B_m\), by cycle primeness. The latter forces a new vertex by its marked incoming edge, and then \(q\) outside distinguishes the two types. A singleton \(b_i\) and a new vertex are distinguished by \(q\). A chain singleton \(j\ge2\) and a new vertex are distinguished by \(j-1\), and singleton 1 and a new vertex by a cycle member other than its tail. Finally distinct new vertices have distinct incoming singletons. Thus every proper module has size at most one.

Giving each singleton \(1/g\) and each \(b_i\) weight \(1/(gm)\) yields load one on the chain, \(q/g+1/m<1\) on the cycle, and \(q/(gm)<1\) on the new vertices. Lemma 5 forces strict slack.

**Proof for K and Q.** At any anchor other than 1 at most two predecessors are grouped. At least \(m+k-2\) members of \(P\) would each have weight \(1/r\) in either proposed law, with \(r\le q+m+k\). For \(m\ge16q\),
\(q(m+k-2)>q+m+k\), contradicting the load at 1. At 1 we have \(S=P,\ U=B_m,\ Z=\{z_i\},\ r=g\), and \(F\) selects the marked coordinates. Thus K is uniform within the unmarked positions and zero on the marked positions and the \(z_i\). The chain binds. On \(B_m\) the required remaining inequality, in units \(1/g\), is
\[
                    x_j+q x_{j-1}\le1,                              \tag{32}
\]
where \(x\) is the conditional probability on the cycle. Off support the inequality must be strict, and on \(z_i\) the condition is \(q x_i<g\), automatic. Test K has exact rank estimates by coordinate invariance. It passes with \(m-2>g\) unmarked positions, and fails with two adjacent unmarked positions since \(g/2>1\).

For Q put \(a_0=1+q^2\), \(u_i=e_i+q e_{i-1}\), and
\[
 G_0=\sum_{i=0}^{k-1}u_i u_i^t,\qquad
 G=G_0+g^2{\bf1}{\bf1}^t/m^2,\qquad T=k a_0+\delta,\quad
 \delta=g^2/m .                                                      \tag{33}
\]
This is (28) by reading each row of \(W\). When \(k=m-2\), each diagonal entry is at most \(a_0+\delta/m\). Since \(G\) is positive semidefinite, diagonalizing gives \(G^2\le TG\) in quadratic form order. Hence
\[
 x_i=b_i/B\le 2G_{ii}/T\le 4/(m-2)<1/g .
\]
Here and below \(b_i\) in the quotient denotes the occupation number (29). Thus all cycle inequalities are strict.

For \(k=2\) consider (32) at \(j=0\). Before adding the constant term in (33), \(T_0=2a_0\), \(B_0=6a_0^2+2q^2\) since \(u_0^tu_1=q\). At 0 and \(-1\) the diagonal of \(G_0\) is \(a_0,q^2\) and that of \(G_0^2\) is \(a_0^2+2q^2,a_0q^2\), by multiplying the two rank-one terms. Thus the numerator in (32) exceeds \(B_0\) by \(3a_0(q^3-a_0)\). It can only increase on adding the entrywise nonnegative term. The denominator increases by at most \(4T_0\delta+2\delta^2\), using \(\operatorname{tr}(G_0 H)\le T_0\operatorname{tr}H\) for the added positive matrix \(H\). Now \(g^2\le2a_0,\ m\ge32\), giving \(\delta\le a_0/16\) and an increase less than \(a_0^2\). But \(q^3/a_0\ge 4q/5\ge8/5\). The violation persists. This proves the two opposite directions.

### 7.2. Excluding the symplectic tests on every support

We give the necessary conditions from [Pillar 66, Theorems 14 and 15](../astra_datg66_directed_symplectic_poisson_momentum_polytopes_allq/report.md) and explain why they are necessary. On an induced support \(X\) let \(S_X=A_X-A_X^t,\ K_X=\ker S_X\). The Pfaffian test requires a positive vector spanning the radical line, normalized to a law. The other requires the law \(\operatorname{diag}P_{K_X}/\dim K_X\), positive throughout \(X\). Both require loads at most one, strictly off \(X\). Indeed for the first their Hamiltonian \(h=(I+q|S_X|/2)p\) equals the loads on \(X\) by \(S_Xp=0\). With \(L=\operatorname{diag}(p)S_X\operatorname{diag}(p)\) and \(L^tu_i=e_i-p\), the bound on \(p^th+\max_i\|u_i\|\|Lh\|\) bounds each \(h_i\) by Cauchy–Schwarz. For the second, on a part of size \(s\) with mean load \(\mu\), the two-moment expression is \(\mu+\sqrt{(s-1)\sum(\ell_j-\mu)^2/s}\). It bounds every \(\ell_j\) by projection of a coordinate vector to the sum-zero space. The strict exterior condition is part of both tests.

Each of the \(q+1\) groups \(P,\{1\},\ldots,\{q\}\) has a common successor. Hence its mass is strictly below \(1/q\), either by positivity at that successor or by strict exterior load. All groups must occur. In either radical construction every supported coordinate is nonzero on some kernel vector, and coordinates identical on the kernel have equal masses.

For a kernel vector \(f\) the chain interior equations give \(f_{j+1}=f_{j-1}\), so the odds have common mass \(\alpha\) and the evens \(\beta\). If \(z_i\) occurs, its equation gives \(f_{b_i}=f_1\), using zero extension, so \(b_i\) occurs with mass \(\alpha\). The successor \(b_{i+1}\) receives from \(q\) and \(b_i\). For even \(q\), \(q(\alpha+\beta)\le1\), so the total chain mass is at most \(1/2\), impossible since \(p(P)<1/q\). For odd \(q\), \(2q\alpha\le1\) and \(\beta<1/q\). The total mass including \(P\) is strictly less than
\((q+1)/(4q)+(q-1)/(2q)+1/q=3(q+1)/(4q)\le1\), also impossible.

With no \(z_i\) in the support write \(Y=X\cap B_m,\ y=f|_Y,\ t={\bf1}^ty,\ c=f_1\). The end equations are \(f_2=t,\ f_{q-1}=t\). For even \(q\) this gives \(c=t\) and all chain coordinates equal \(t\). For odd \(q\) the odds equal the free parameter \(c\) and evens equal \(t\). In either case \(f_q=c\) and the cycle equation is \(S_Yy=0\). Conversely all these assignments solve the equations.

A proper \(Y\) with an edge has a path component whose first row forces its second coordinate to vanish identically. Thus \(Y\) is independent or the whole even cycle. In the latter case its radical consists of the two parity constants by the same recurrence. Let \(d=\dim\ker S_Y\). When \(d\ge2\), the full radical has dimension \(d\) for even \(q\), \(d+1\) for odd \(q\). The line test fails. At least \(d-1\) orthonormal vectors in the radical can be supported entirely on \(Y\), by imposing \(t=0,c=0\). The projection law assigns \(P\) mass at least \((d-1)/d\ge1/2\) or \((d-1)/(d+1)\ge1/3\) respectively. Each contradicts \(p(P)<1/q\) in its parity. If \(d=1\), \(Y\) is a singleton. The even case gives the uniform law, and in the odd case the two independent constant blocks both have size \((q+1)/2\), giving the same uniform projection law. Its cycle successor receives \(2q/g>1\). This excludes both tests.

### 7.3. Return products, syzygies and classical trace data

For [Pillar 68, Theorem 7.1](../astra_datg68_directed_operads_koszul_ainfty_bar_cobar_deform_allq/report.md) every predecessor with positive multiplicity needs an available cut of a \(g\)-return through it, since \(q-1>0\). At 1 use any \(z_i\). There is no such cut. Theorem 7.2 there requires coverage of all vertices by the nonzero columns indexed by \(g\)-cycles, again impossible. For the collision test, in **every** length take the positive endpoint counts \(a\) and their next counts \(b=A^ta\). Positivity follows by following incoming arrows backwards. In fact for every positive vector \(a\)
\[
 {\bf1}^ta=\sum_{j=1}^q b_j+a_q < q\max b+\max a .                 \tag{34}
\]
The equality uses \(b_1=a(P)\), \(b_j=a_{j-1}\) for \(2\le j\le q\). Equality in the upper bound would require \(a_q=\max a\ge a_1=b_2=\max b\), whereas \(b_{b_i}\ge a_q+a_{b_{i-1}}>a_q\). This defeats even the terminal half of Theorem 7.3 at every positive syzygy index, where the two endpoint lengths are \(s g,s g+1\). This finishes Theorem 8. \(\square\)

**Proposition 9 (precise comparison with Pillar 40).** The two graphs at equal order have identical truncated trace values, ranks and completed local trace schemes by §2.3. Even the directed cycle of that order has those data, and there the uniform law succeeds. Consequently the numerical trace data and abstract local trace scheme cannot recognize the opposite outcomes in the table. The actual-product coefficient bound of [Pillar 40, §5](../astra_datg40_directed_algebraic_geometry_nullstellensatz_slice_rank_allq/report.md) fails at every elevation on (31), as does its central residue test of §6.

**Proof.** Put \(w_1=3/4,\ w_j=1/[4(q-1)]\) for \(2\le j\le q\), zero elsewhere. The first score is at least one, the \(q-2\) intermediate ones at least \(1/4\), the last \(1/[4(q-1)]\), and each other score at least \(3q/4\). Their product is at least
\[
        L_q=\frac{(3q/4)^{q+3}}{(q-1)4^{q-1}}>1.                   \tag{35}
\]
Indeed \(L_2=243/128\) and \(L_{q+1}/L_q=(3/16)(q-1)(1+1/q)^{q+4}\ge(3/8)(q-1)(1+4/q)\ge9/8\), by splitting the exponent and using binomial lower bounds. A coefficientwise bound on the product times \((\sum w_i)^{N-n}\) by \((\sum w_i)^N\) would persist on evaluation, which is impossible.

For the central coefficient a probability \(p\) with \(M^tp={\bf1}\) is necessary, since exponents of a product of score monomials are \(M^tu\) for the vector of multiplicities \(u\), to be divided by their total. Set \(p_0=p(P)\). Then \(p_j=1-qp_{j-1}\) along the chain. Subtract \(1/g\) and sum from 0 through \(q\). The geometric sum of \((-q)^j\) is nonzero, forcing \(p_j=1/g\) throughout. Summing the cycle column equations gives \(g p(B_m)=m/g\), exceeding \(g p(P)=1\). \(\square\)

**Scope of strict separation.** The classical short-trace scheme is a return detector with no CH acceptance predicate. Its marked point includes the adjacency itself. Nor could any valid CH sufficiency test defeat the unrestricted rational power criterion of Pillar 40. Indeed (22) supplies a rational basic probability at threshold one. Clearing a denominator \(d\) gives integer \(u\ge0,\ \sum u_i=d,\ M^tu\le d{\bf1}\), hence a surviving positive-coefficient term in \((\sum_i X^{M_{i,*}})^d\) modulo \(X_j^{d+1}\) over \(\mathbb Q\). Conversely every surviving term gives that law. Thus numerical indistinguishability and the failures in Proposition 9 are the appropriate distinctions. A strict pass/fail separation from a test equivalent to CH is logically impossible.


### 7.4. What the obstruction and the exchange term change

**Proposition 9a.** There are passing noncoordinate instances of K. Moreover replacing (29) by the one-particle distribution \(G_{ii}/T\) changes the acceptance set in both directions for every \(q\).

**Proof.** First take (31) with \(k=1,\ m\ge16q\) even and add \(b_1\to z_0\). Freeness follows from the same chain argument. At 1 the single row of \(F\) is \(e_0^t+e_1^t\). Its kernel has dimension \(m-1\), sees every cycle coordinate and is noncoordinate. For a cycle column the two restriction ranks are at most one and two respectively, so the additional cost in (26) is at most \(g<m-1\). At \(z_0\) the cost is at most \(2q<g(m-1)\), and the chain binds. Thus K detects strict slack by noncoordinate obstruction cohomology.

For the first exchange example take (31) with \(k=g,\ m\ge32g^3\) even. In (33) the one-particle mass of any position is at most \((a_0+\delta/m)/(g a_0+\delta)<1/g\), so (32) passes. In \(G_0\) both positions 0 and 1 have diagonal \(a_0\) and squared-matrix diagonal \(a_0^2+2q^2\), since each has two off-diagonal neighbors of weight \(q\). The trace of \(G_0^2\) is \(g a_0^2+2(g-1)q^2\), from the \(g-1\) overlapping pairs of rows. Hence the two-particle numerator for (32) at 1 exceeds the denominator by \(2q^2\) before the constant term is added. With \(T_0=g a_0,\ \delta\le1/(32g)\), the denominator increase is at most \(4T_0\delta+2\delta^2<2q^2\) while the numerator cannot decrease. Thus Q fails, including at all other anchors by §7.1.

For the reverse separation keep the chain. Write \(d=16,\ m=qd,\ N=m-d-1\). Take an incoming group \(U=A'\sqcup B'\sqcup\{u\}\) of respective sizes \(d,N,1\), joined completely from \(q\) and to 1. Add \(i\to u\) for each \(i\in A'\). Give each \(i\in A'\) its own new target \(z_i\) and give all of \(B'\) one common new target \(z_*\), each new target sending only to 1. These are all arrows. The subgraph outside the chain is acyclic, and every cycle uses the chain and at least one outside vertex, proving freeness. Both directions to the chain give strong connectivity. At 1 the Gram matrix is
\[
 G=G_0+vv^t,\qquad G_0=I_d\oplus{\bf1}_N{\bf1}_N^t\oplus0,\qquad
 v=m^{-1}(g{\bf1}_d,{\bf1}_N,1)^t,\quad
 \delta=v^tv=(q+3)/(qd)\le1/4.                                    \tag{35a}
\]
In fact the leakage map vanishes on \(u\), hence is unchanged by postcomposing the internal transport with leakage. The average row picks up precisely the \(d\) extra arrows. The only column of \(U\) requiring an extra check beyond its own mass is \(u\). In units \(1/g\) its remaining cost is the expectation of \(E=qE_{A'}+E_{\{u\}}\), with allowance one. For the one-particle rule the numerator is at least \(qd=m\), exceeding \(T=m-1+\delta\). No other anchor can repair this. With \(P=U\cup\{z_i,z_*\}\) denoting all vertices outside the chain, any other predecessor set \(S\) has size at most \(m\). Hence \(b'=|P|-|S|\ge17\), and the load at 1 is at least \(qb'/(q+b'+1)>1\).

For Q at \(G_0\) the denominator minus numerator is
\[
 (m-1)^2+d+N^2-qdm=N^2+d-2m+1
 \ \ge\ m^2/4-3m\ \ge\ 5m^2/32 .                                  \tag{35b}
\]
Here \(T_0=m-1,\ N\ge m/2-1,\ m\ge32\). The denominator can only increase. The increase of \(\operatorname{tr}(E(TG+G^2))\) is at most \(q(4T_0\delta+2\delta^2)\). Indeed the linear-in-\(G\) part contributes at most \(q(2T_0\delta+\delta^2)\), and the two mixed products each contribute at most \(qT_0\delta\) by \(|v^t E G_0v|\le\|E\|\|G_0\|\delta\), with last square at most \(q\delta^2\). This total is below \(m^2/8\) since \(q=m/16\). The allowance therefore holds. Every other position in \(U\) costs just its own conditional mass after the chain contribution. New targets cost at most \(q<g\) in these units and the chain binds. This proves Q and the strict reverse separation. \(\square\)

## 8. Blindness of the unmarked complexes

Choose any even integer \(t\ge2\) with \(L=12t>g\). Take \(L\) cells of size \(g\) around a directed cycle, with complete forward joins. In each marked cell put the directed \(C_g\), and in each unmarked cell put the independent graph. Use one of the following two sets of marks, with all indices taken modulo \(L\):
\[
 D^-:\ tU_-,\quad U_-=\{0,1,4,6\},\qquad
 D^+:\ tU_+,\quad U_+=\{0,1,3,7\}.                                 \tag{36}
\]
Write \(b_i\in\{0,1\}\) for the indicator of the chosen marks. Both graphs are strong by the forward joins, and free because any crossing closed walk needs at least \(L\) joins and each internal return needs at least \(g\) steps. The arrows on \(g\)-cycles are exactly the internal ones. Erase them. Equality of outgoing neighbor sets now recovers precisely the cells. An isomorphism or opposition therefore gives a rotation or reflection of the marked cycle. The unordered gaps, divided by \(t\), are \(1,2,3,6\) versus \(1,2,4,5\), proving that neither is possible.

**Theorem 10.** The two graphs have equal unmarked profiles in (3), (5)–(11) at the corresponding fixed-support and identity-transport points, with the same virtual dimensions, split virtual classes and Behrend/Euler numbers computed there. This includes all common ranks in (9) and both shifted deformation complexes as paired complexes. Their adjacency characteristic polynomials agree. Nevertheless
\[
                       0<v_q(D^-)<v_q(D^+)<1.                       \tag{37}
\]

**Proof of the unmarked assertions.** For clarity the common input data are
\[
 n=Lg,\qquad e=Lg^2+4g,\qquad c_0=1,\qquad
 R_q=(q-1)(Lg^2+4g).                                                  \tag{38}
\]
At each forward distance \(1,\ldots,q-1\) every label in the destination cell is reachable. Within a marked cell exactly the next \(q-1\) positions are reachable in that range, and no short crossing ever returns to its cell. This proves (38), hence equality of the full ambient monomial tangent and cotangent dimensions as well. For that possibly singular ambient enhancement we assert only the linear data and virtual dimension. The Behrend and cycle comparisons are for the specified fixed-support models, their gauge and critical versions, and the smooth local trace charts.

The fixed arrow algebras (7) coincide after a bijection of variables. For invertible arrows the forest description identifies the two entire quotient charts at each common rank, including the unused equation factors. For the framed affine spaces use (7)–(9) and their sign computations. Over a field two complexes of fixed term dimensions and equal differential ranks are isomorphic by choosing bases of images, lifting these to the previous terms and completing by cohomology representatives. For (10) use the isomorphism and its inverse dual, preserving the pairing. For the doubled score Hessian at the critical point the linear change \(\delta w\mapsto M\delta w\) makes the quadratic part \(\delta p^t\delta w'\), independent of the graph. More generally a symmetric matrix of given rank over \(\mathbb C\) is congruent to an identity block and a zero block, by splitting a vector of nonzero square, rescaling and continuing on its orthogonal complement. A nonzero symmetric form has such a vector by polarization. Thus the corresponding Hessian complexes in (11) agree as paired complexes. The mass calculation below shows that both moving normalizations are transverse and both unit normalizations empty. The scalar level of a moving point and the embedding of its positive coordinates are forgotten. No identification of the marked score maps is claimed.

On cell constants the adjacency acts by \(\operatorname{diag}(b_i)+gP\) with \((Px)_i=x_{i+1}\). On the sum-zero part of each cell it acts by the restricted cycle or zero, since complete joins kill contrasts. In the determinant on constants a choice of one forward step forces every row to take a forward step, leaving just two terms. The cyclic permutation has characteristic polynomial \(\lambda^g-1\) by the same expansion, and the constants account for \(\lambda-1\). The full polynomial is therefore
\[
 (\lambda^{L-4}(\lambda-1)^4-g^L)
 \lambda^{(L-4)(g-1)}
 \left(\frac{\lambda^g-1}{\lambda-1}\right)^4 .                     \tag{39}
\]
In particular all unmarked traces agree, since triangularizing a complex matrix by choosing an eigenvector and inducting on the quotient gives the sum of the corresponding eigenvalue powers on the diagonal.

**Proof of the strict gap.** Let \(x_i\) be unnormalized column mass in cell \(i\), divided evenly among its labels. The unit row equations and their unique cyclic solution obey
\[
 qx_{i+1}+\frac{1+q b_i}{g}x_i=1,\quad
 z=-\frac1{qg},\quad y=z^t,\quad
 s=\sum_i x_i=
 \frac{\displaystyle\sum_{k=0}^{L-1} z^k
        \sum_i\prod_{j=0}^{k-1}(1+q b_{i+j})}
      {q(1-z^Lg^4)} .                                               \tag{40}
\]
Indeed each update has constant \(1/q\) and multiplier \(z(1+qb_i)\). Composing around the circle gives multiplier \(z^Lg^4\) of modulus less than one. Iterating backwards in the recursion and summing cyclically gives (40). Each update maps \([0,1/q]\) into \([(q-1)/q^2,1/q]\). The affine composite has a fixed point in the interval by the signs at its endpoints and uniqueness by the multiplier. This proves positivity. The reverse update gives the positive dual and the same total mass by transposition. Summing the equations gives \(L\le(q+1)s\), so \(s>1\). Dividing the two solutions by \(s\) gives matching optimal laws with \(v=1/s\). They are unique by positivity, pairing and invertibility.

Here is the full arithmetic of the difference. For an \(r\)-subset of marks choose each of its possible first points in turn and record the clockwise span \(a\) to its last point in units \(t\), thus omitting the preceding gap. It lies in \(\{1,\ldots,11\}\) for \(r\ge2\). A window of \(k<L\) positions contains this ordered subset in exactly \((k-at)_+\) starts, by placing the first point in one of the first \(k-at\) slots. For a contained subset exactly one ordering applies. Hence the inner sum in (40) is \(L+4qk\) plus the sum of \(q^r(k-at)_+\) over these spans. The multisets are

| Size | \(U_-\) | \(U_+\) |
|---|---|---|
| 2 | \(1,2,3,4,5,6,6,7,8,9,10,11\) | same |
| 3 | \(4,5,6,6,7,8,9,9,10,10,11,11\) | \(3,6,6,7,7,8,8,9,10,10,11,11\) |
| 4 | \(6,9,10,11\) | \(7,8,10,11\) |

For instance the size-four spans are 12 minus each gap. For size three one merges each adjacent gap pair in turn in the cyclic lists \((1,3,2,6),(1,2,4,5)\), then subtracts each of the three resulting gaps from 12. Size two uses each ordered difference. These rules give all entries without a search. At each size the two lists have equal cardinality and equal sum, since the omitted gaps sum to 12 per subset. Thus their difference of ramp sums vanishes for \(k\ge L\). We can sum each ramp to infinity using \(\sum_{k\ge0}z^k(k-at)_+=z y^a/(1-z)^2\), obtained by multiplying the geometric series twice. Subtracting the entries gives the following exact difference of the two numerators in (40), in plus-minus order:
\[
 \frac{q^3 z}{(1-z)^2}\big[
 y^3-y^4-y^5+ y^7+y^8-y^9
       +q(-y^6+y^7+y^8-y^9)\big]
 =\frac{q^3 z y^3(1-y)(1-y^2)(1-g y^3)}{(1-z)^2}<0.               \tag{41}
\]
Here \(0<y=(qg)^{-t}<1,\ gy^3<1\), and \(z<0\). The denominator in (40) is common and positive. This proves (37). \(\square\)

## 9. What must be marked

### 9.1. Sharp correlation order on the whole ambiguous fiber

On the cell space let \(B=\operatorname{diag}(b_i)\), with \(P\) as in (39). In this observation model the block geometry and \(q,t\) are given. An order-\(r\) observation is a cyclic trace of shift powers with at most \(r\) insertions of \(B\), using (17). We also allow the unmarked invariants of Theorem 10. Total shift must be zero modulo \(L\) for a nonzero trace. A word with \(r\) insertions then sums the product of their translated indicators, by multiplication in the cell basis.

**Theorem 11.** All observations of order at most two agree in (36). On the full fiber of the order-two profile among binary cell arrangements, the single extra scalar
\[
 \mathcal T=\sum_{a=1}^2\operatorname{tr}
    (B P^{at} B P^{(3-a)t} B P^{-3t})                               \tag{42}
\]
determines \(v\). The least sufficient correlation order on this fiber is three, and one binary distinction is necessary and sufficient.

**Proof.** The ordered pair differences in the table give all correlations \(\sum_i b_i b_{i+j}\), including the value four at zero. Any arrangement with these numbers has four marks in one coset of \(t\mathbb Z/L\mathbb Z\), since the other offsets have zero count. Normalize the coset, divide by \(t\) and work on 12 positions. The six unoriented pair distances are \(1,2,3,4,5,6\) once each. No cyclic gap exceeds six since then the other arc containing all points would be shorter than six. The gaps are distinct, positive, sum to 12 and are at most six. The smallest must be one, since \(2+3+4+5>12\). The next must be two since \(1+3+4+5>12\). The remaining summands are \(3,6\) or \(4,5\). In the first set 1 and 2 must be opposite in cyclic order to avoid a repeated distance three. In the second they must be adjacent to realize three, and 1 and 5 must be adjacent to realize six, equivalently 2 and 4 are adjacent. Each order is therefore fixed up to reversal and rotation, exactly as in (36). Formula (40) is invariant under both since reversed cyclic windows have the same multiset of products. Expression (42) counts triples with end separation three units and an interior mark. It is zero for the first gap list and one for the second, also after reversal. This proves sufficiency. The two different values (37) with the same earlier observations prove both lower bounds. \(\square\)

A second way to see the delayed information is to count walks. Each walk has \(s'\) forward joins and internal pauses at some of the \(s'+1\) cells visited, with a pause permitted only at a mark. Once the numbers of pauses are chosen, initial and post-join labels give \(g^{s'+1}\) choices, because internal motion is deterministic. Through length \(3t+2\), a walk cannot pause at three distinct cells, which would require at least \(3t\) joins by the span table and three pauses. Counts involving zero, one or two distinct pause sites agree by the pair data. At length \(3t+3\) the only extra pattern consists of \(3t\) joins and three single pauses at the triple in (42), giving exactly \(g^{3t+1}\) additional walks in \(D^+\). Even the separate multisets of start and end count histories through length \(3t\) agree. A starting history uses only the next \(3t\) indicators including the initial site since testing an internal arrow costs one step. Such windows contain at most two marks. Their multiplicities for prescribed pairs of positions are the pair correlations, and subtraction gives singleton and empty multiplicities. Reverse the windows for the end histories.

### 9.2. Recovery on arbitrary graphs

We specify two general observation protocols to avoid an unqualified notion of a smallest datum.

**Theorem 12 (one marked factor, or finitely many conormal charts).** Grant all unmarked power traces of \(A\) and the unmarked profiles of Theorem 10. Permit words in \(H_A\) with extra rank-one factors \(H_{uv^t}\) for known coordinate vectors in the position frame. Then the sharp worst-case bound on the number of extra factors **per queried word** for recovery of \(v\) is one. Alternatively, with the oriented score conormals and the positive orthant, the following finite formula recovers \(v\):
\[
 v^{-1}=\min_{I,J}\left\{{\bf1}^t x_J:
 |I|=|J|,\ \det M_{I,J}\ne0,\ x_J=M_{I,J}^{-1}{\bf1}\ge0,\
                         M_{*,J}x_J\ge{\bf1}\right\}.               \tag{43}
\]
In this basis enumeration one sometimes needs \(n\) score conormals simultaneously.

**Proof.** Equation (17) gives \(\tau_1(H_{uv^t}\star H_A)=v^t A u\), using \(v\) here as the second coordinate vector. Thus one insertion per word recovers all entries. Theorem 10 excludes zero insertions. Even allowing all positive symmetric degrees on the unmarked side would give no distinction. Triangularize \(A\) as in (39). On monomials of degree \(r\) the induced \(H_A\) is triangular by the product rule with diagonal entries \(\sum_i\alpha_i\lambda_i\) for \(\sum\alpha_i=r\), where \(\lambda_i\) are the eigenvalues. Thus all its power traces are already fixed by (39). This counts insertion order, not the total number of oracle queries.

For (43) minimize total mass on \(x\ge0,\ Mx\ge{\bf1}\). It is feasible at \({\bf1}\), has a compact minimizing slice and has positive minimum. Rescaling an optimal law in (1) and conversely normalizing a cover proves reciprocity, since uniform input has positive minimum. Choose an optimum with maximum rank of its active normals. If they do not span, take a nonzero common null direction. Both signs permit small moves, forcing the total-mass derivative to be zero. Move to the first new boundary, which exists by compactness, increasing rank since a newly binding normal is nonzero on that direction. This contradiction proves full rank. Taking the active zero coordinates first, the remaining normals give an invertible minor as in (43), and every tested point is feasible. The normals are precisely the covectors of (13) pulled back from coordinate scores. On the two graphs of Theorem 10 the unique optimal law is positive, so every minimizing basis has \(J=V\). This proves sharpness for the specified protocol. \(\square\)


## 10. Verification and boundaries of the results

The companion [standalone verifier](verify_astra_datg95.py) uses integer arithmetic and rational arithmetic from Python's standard library. Run from the repository root with assertions enabled.

```bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg95_directed_derived_alg_geom_shifted_symplectic_allq/verify_astra_datg95.py
```

| Part | Independent finite checks |
|---|---|
| §2 | 160 homogeneous slices of Koszul complexes with up to three coordinate and three zero equations. Boolean inclusion-exclusion and closed-walk enumeration at orders 1 through 4, cutoffs 2 through 5. |
| §§2–4 | 49 interval and tower profiles for \(2\le q\le8\), widths 1 through 4 and heights 1 through 3. Exact return sets at every order, ambient monomial Jacobians up to order 9, score and gauge elimination up to order 14, rank-two gauge matrices up to order 6. |
| §§3–5 | Odd differential and BV identities on all 64 exterior masks in six variables, star associativity and obstruction coefficients through order six on polynomial inputs, symmetric degree-two traces by monomial action. Heterogeneous joins and Schur complements for \(2\le q\le7\). Transverse primal and dual bases and reduced games on small cyclic substitutions. |
| §§6–7 | All 64 binary two-by-three matrices for the restriction estimate, including 36 noncoordinate kernels. Nonuniform tight examples and both equal-order prime families at \(l=16q,\ 2\le q\le10\). Actual arrows, closures of modules, both tests and exclusions of the other anchors. The exchange comparisons and noncoordinate examples for \(2\le q\le12\). |
| Older tests | 7,490 supports after forced inclusions at \(2\le q\le6,\ m=q+2+(q\bmod2),\ k=1,m-2\). Rational radical bases and orthogonalization, plus six sampled endpoint lengths per graph. Product bounds through \(q=16\). The unrestricted support and depth exclusions are proved in §7. |
| §§8–9 | All \(\binom{12}{4}=495\) normalized patterns, 48 in the specified fiber. 22 graph pairs for \(2\le q\le12,\ t=2,4\). Actual arc supports, reachable pairs, Newton identities for the quotient, separate walk histories, two exact saddle laws, cyclic windows, gap factorization and cubic recovery. |

For the module check with a fixed vertex \(a\), inclusion of \(b\) forces every vertex distinguishing \(a,b\). Closing under these implications gives a module, because every remaining outsider treats each included vertex as it treats \(a\), and therefore treats all included vertices alike. Thus pair closure is ordinary reachability in this implication graph. For the first \(a\) the verifier checks strong connectivity off \(a\) by a forward and a reverse traversal. At each subsequent \(a\) it checks by reverse traversal that every later vertex forces some earlier vertex. Induction then gives full closure for every pair. This also explains why the check does not enumerate all vertex subsets on the large primes.

The recorded run used GNU time around the command above and checked the destination recursively before and after execution.

| Exit | Warnings | Standard error | Wall time | Peak resident memory | Bytecode caches |
|---:|---:|---:|---:|---:|---:|
| 0 | 0 | 0 bytes | 4.44 s | 44,456 KiB | 0 |

The finite calculations test the formulas on their stated grids. The proofs give the quantifiers over all cutoffs, heights, sizes, supports and syzygy depths. The novelty claimed here concerns the particular incidence complex, rank and two-particle criteria, their separations and the marked recovery experiment. The general constructions of shifted cotangent geometry and deformation quantization are background. The derived invariants depend on the stated equations, and the ordered CH statements require the real cone. Neither the unmarked dimensions nor an abstract trace scheme settle the unrestricted conjecture.

