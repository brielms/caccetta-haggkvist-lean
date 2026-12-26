# Directed microlocal sheaves at the girth cutoff

**DATG 72**  
*Conormal cycles, filtered action, stopped directed categories and two weighted Caccetta–Häggkvist tests*

## Abstract

A covector at a vertex chooses the branches from which a section must propagate. A positive time coordinate distinguishes a path from its later continuations. We compute both effects, including their behavior under substitution. The first gives a test by non-characteristic covectors in an observation problem. It detects linear dependence even at the correct Euler index. The second gives a test by embeddings of filtered return spaces. It produces nonuniform probabilities without choosing vertex prices. Both have exact equality criteria allowing zero coordinates. At equality all active round trips cost \(q+1\), and the positive distance shells at a fixed target have equal mass.

For every cutoff we give strong prime examples with irregular degrees and nonnormal adjacency. They fail the fractional critical-region test, positive stochastic transport in every rank, and both the displacement and homology-image tests of the coherent nerve. A delayed exit at the last permitted position is essential to the first separation. A different family shows that even the embedded constant-sheaf characteristic cycle, the entire unsigned flag complex and the two arrival times on each unordered pair do not decide equality.

We compute conormal cycles for both the metric skeleton and the filled flag complex. We work in an ambient cotangent bundle for the singular realization, a positive-time category at the vertex stops, and a directed polygon category on a stopped surface. We give a sheaf model of the latter and an obstruction to *any* full exceptional collection after cyclic gluing. The energy computed here is translation energy in the specified category. The weighted results are sufficient criteria. The unrestricted conjecture remains open in this work.

## 1. Conventions and the game

Fix an integer \(q\ge2\) and put \(g=q+1\). A graph \(D\) is finite, simple and nonempty, with no positive closed directed walk of length at most \(q\). In particular an unoriented edge has a unique direction. Write \(O(x),I(x)\) for successors and predecessors, \(A_{xy}=[x\to y]\), \(\rho(x,y)\) for directed distance (possibly infinite), and \(\gamma_x\) for shortest positive return length. A shortest closed walk is a circuit, by cutting at a repeated vertex. Use
\[
 M=I+qA,\quad
 v_q=\max_{w\in\Delta_V}\min_x(Mw)_x
     =\min_{p\in\Delta_V}\max_y(M^\top p)_y,\quad
 \Delta_V=\{w\ge0:\mathbf1^\top w=1\}.                             \tag{1}
\]
For completeness let \(c\) be the left maximum. The compact convex set \(M\Delta_V\) misses \((c+\epsilon)\mathbf1+\mathbb R_{\ge0}^V\) for every \(\epsilon>0\). A closest pair exists by compactness and truncating the second set to a sufficiently large ball. The vector from the first to the second point separates the sets by differentiating squared distance along segments. It is nonnegative because the second set is upward closed. Normalize to sum one and take a convergent subsequence as \(\epsilon\downarrow0\). This gives the right minimum at most \(c\), and pairing gives the other inequality.

A feasible dual means a probability with \(M^\top p\le\mathbf1\). It gives \(\min Mw\le w(V)\) for every nonnegative law. On unit weights this is the literal conclusion \(|V|\ge1+q\delta^+(D)\), the graphwise assertion in `LiteralAllQCH q`. Equality means \(v_q=1\) unless a particular law is specified.

**Lemma 1 (support and rigidity).** Suppose a feasible dual \(p\) has support \(S\), with strict slack outside \(S\). Put \(B=M_{SS}\). Equality holds exactly when
\[
 (M^\top p)|_S=\mathbf1,\qquad b=B^{-1}\mathbf1>0,\qquad
                         M_{V\setminus S,S}b\ge\mathbf1.            \tag{2}
\]
The unique maximizing probability at equality is \(b\) extended by zero. If the last inequalities are strict, the minimizing probability is unique as well. Literal equality is equivalent to \(S=V\) and \(M\mathbf1=|V|\mathbf1\).

*Proof.* Every principal matrix is the identity modulo \(q\). Its determinant and each coordinate of its adjugate times ones, also after transpose, are \(1\bmod q\). In particular they never vanish. Pair an equality probability with \(p\). It vanishes off \(S\), and every row on \(S\) binds. The only candidate is \(b\), positive by the congruence. Pairing again forces all columns on \(S\) to bind. Conversely (2) gives \(\mathbf1^\top b=p_S^\top Bb=1\) and all required row bounds. Strict outside rows force any optimal dual onto \(S\), where the transpose equations are invertible. For literal equality apply the argument to the uniform maximizing law. \(\square\)

The comparison points are the [substitution operad of Pillar 15](../astra_datg15_operadic_substitution_and_grand_allq_unification/report.md), [critical regions of Pillar 24](../astra_datg24_directed_discrete_morse_and_nonarchimedean_allq/report.md), [flat directed sheaves of Pillar 32](../astra_datg32_derived_directed_sheaves_and_categorified_allq/report.md) and [coherent nerves of Pillar 62](../astra_datg62_directed_infinity_categories_quasicategories_segal_allq/report.md). We specify the hypotheses being separated below.

## 2. The ambient microlocal calculation

### 2.1. Branches and half-spaces

Let \(X=X_D\) be the metric one-skeleton of the directed flag realization, with unit edge lengths. Embed it by \(x\mapsto e_x\) and straight segments in \(E=\mathbb R^V\), with metric rescaled on the edges. Use extension by zero along the closed inclusion. Thus the cotangent space in the formulas is \(T^*E|_X\). A branch point has no intrinsic smooth cotangent bundle. The outward geometric rays \(u_{xe}=e_z-e_x\) for all neighbors \(z\) are linearly independent. A causal sign at \(x\) means negative on incoming rays and positive on outgoing rays, in these outward coordinates. Such a sign exists locally even when no global height has it.

Use bounded complexes of finite-dimensional vector spaces over a field \(k\). A constructible diagram consists of \(F_x,F_e\) and maps \(r_{xe}:F_x\to F_e\) for incidences. On small stars a section is its central value and its prescribed restrictions, and along an open interval it is locally constant. Gluing these opens gives the sheaf. Conversely restrictions recover the diagram by shrinking stars. Subdivision allows additional break points. Write \(\chi\) for alternating dimension and \(\mathrm{fib}(f)=\mathrm{Cone}(f)[-1]\) in cohomological grading. For vector spaces this places source and target in degrees zero and one.

Sections on a small star have no higher functors on diagrams since evaluation is exact. The ordinary sheaf calculation follows by the exact sequence from extension by zero on the punctured star to the sheaf to the central skyscraper. The punctured part has zero derived sections on the star, branch by branch, by comparing the constant sheaf on a half-interval with its endpoint skyscraper. Constant coefficients on an interval have just their value in degree zero, as is seen by taking successive differences on chain covers by overlapping intervals, cofinal under subdivision. On the compact graph the open-edge sequence uses one copy of \(F_e[-1]\) per edge, from the difference of endpoint values on a closed interval. It gives
\[
 R\Gamma(X;F)\simeq
 \left[\bigoplus_x F_x\xrightarrow{\ \delta\ }\bigoplus_{e:x\to z}F_e\right],
 \quad \delta_e=r_{ze}-r_{xe},\quad
 \chi(X;F)=\sum_x\chi F_x-\sum_e\chi F_e .                        \tag{3}
\]
Brackets on complexes denote totalization.

Use the local half-space definition of microsupport. A point is absent if in an open cotangent neighborhood every \(C^1\) test with differential there has zero local cohomology in \(\{\phi\ge\phi(x)\}\) at its test point. This is the [Kashiwara–Schapira convention](https://webusers.imj-prg.fr/~pierre.schapira/ResPapers/Microlemma.pdf). We fix characteristic-cycle signs by the local Morse index, following the [constructible index convention](https://www.kurims.kyoto-u.ac.jp/~kenkyubu/kashiwara/index-theorem.pdf). Here the calculations and the index proof are elementary.

**Theorem 2 (all conormal cones).** At a vertex let \(N=\{e:\xi(u_{xe})<0\}\). On a chamber with no zero slopes,
\[
 \mu_{x,N}F=R\Gamma_{\{\phi\ge\phi(x)\}}(F)_x
       \simeq\mathrm{fib}\left(F_x\xrightarrow{r_N}\bigoplus_{e\in N}F_e\right),
 \quad m_{x,N}=\chi F_x-\sum_{e\in N}\chi F_e.                     \tag{4}
\]
For an affine test this holds also at zero slopes with the strict negative set. The microsupport is exactly the union of

* closed conormals of open edges with nonacyclic \(F_e\), including their endpoint limits,
* closures of the vertex chambers where (4) is nonacyclic.

The characteristic cycle has edge multiplicity \(\chi F_e\) and vertex chamber multiplicities \(m_{x,N}\), with orientations below. In degree zero the two microstalk Betti numbers are \(\dim F_x-\operatorname{rank}r_N\) and \(\sum_{e\in N}\dim F_e-\operatorname{rank}r_N\). For complexes the corresponding kernel and cokernel dimensions on cohomology add, using the cokernel in the preceding degree.

*Proof.* The support triangle is the fiber of restriction to the strictly lower part of a small star. For nonzero slopes the derivative fixes the germ of that part as precisely the indicated disjoint intervals. An affine zero slope contributes nothing. At an edge point a nonzero tangential derivative gives the identity restriction, and a normal linear form gives \(F_e\). Nonzero tests and closedness force all listed cones. At a remaining wall every tangent branch has acyclic edge complex. These branches may be discarded even for oscillating tests, since their restrictions are zero in the derived category. The signs on the other branches are stable and the fiber is zero throughout a neighborhood, including nearby open-edge tests. This proves the opposite inclusion. The Betti formulas follow from the fiber sequence.

Orient each vertex fiber by \(d\xi\). Along an edge parametrized by \(s\) increasing from its tail, put \(\alpha=\xi(u)\), \(d\xi=d\alpha\wedge d\eta\) in oriented coordinates and use \(-ds\wedge d\eta\) on its conormal. At the initial vertex the negative chamber coefficient minus the positive one is \(-\chi F_e\), canceled by the edge boundary \(+\chi F_e\). At the other endpoint both normal conventions reverse. There are no other codimension-one boundaries. These are conic Lagrangian pieces since the tautological one-form restricts to zero and their dimension is \(\dim E\). The local index fixes the vertex coefficients by (4) and the edge coefficient by a tangential minimum. This proves the cycle formula. \(\square\)

Acyclicity of (4) is precisely unique derived propagation from lower branches. The maps \(k\to k\) given by zero and by identity have identical index and different singular support in the one-negative chamber. A vanishing local index alone cannot prove propagation.

**Corollary 3 (index and continuation).** For a generic linear height \(h\) with distinct vertex values, and more generally for a height strictly monotone on the pieces obtained by subdividing at finitely many strict turns,
\[
 (CC(F),dh)=\sum_x m_{x,N_h(x)}=\chi R\Gamma(X;F).               \tag{5}
\]
At an inserted point \(N_h(x)\) means the branches on which the punctured germ is strictly lower, even when the derivative vanishes. These sublevel indices require no independent chambers on two collinear rays. At a cut crossing just one vertex the fiber of restriction from the upper sublevel to the lower is (4). A band avoiding the indicated singular chambers transports derived sections isomorphically.

*Proof.* Excise unchanged intervals using the star and its lower branches. On a band containing no vertex all moving ends extend by constant sections. This proves continuation by composition. Each segment contributes once at its higher end in the sum, giving (3). At a newly inserted minimum the coefficient is \(+\chi F_e\), at a maximum it is \(-\chi F_e\), and at an ordinary point it is zero. These are the local intersection signs for the edge conormal by the one-variable second derivative at a nondegenerate turning point. This also defines the intersection for piecewise linear heights. \(\square\)

### 2.2. Substitution as a calculation with restrictions

In \(D=B[H_i]\) retain internal edges and take every join \(H_i\to H_j\) over \(i\to j\). A closed walk crossing fibers projects after contraction of constant runs to a positive closed base walk of no greater length. Conversely representatives lift base circuits. Thus the cutoff is respected.

Decorate a base vertex \(i\) by a diagram on \(H_i\), and each base edge \(i\to j\) by a rectangular family of complexes \(G_{ab}\) and two maps \(F_a,F_b\to G_{ab}\) for \(a\in H_i,b\in H_j\). Use both incoming and outgoing rectangles when forming the negative set \(J_a\) of cross incidences at \(a\). For pullback from the base the child diagrams are constant and the rectangles repeat the base edge and its maps.

**Theorem 4 (composition).** Write \(L_a\) for the internal Morse fiber at \(a\). There is a natural fiber sequence and index identity
\[
 \mu^D_a\longrightarrow L_a\longrightarrow
    \bigoplus_{ab\in J_a}G_{ab},\qquad
 m^D_a=m^{H_i}_a-\sum_{ab\in J_a}\chi G_{ab}.                     \tag{6}
\]
Here \(ab\) denotes incidence regardless of direction. Include the edge conormals from Theorem 2 for every new edge. These operations compute the complete \(SS\) and \(CC\), and
\[
 \chi_D=\sum_i\chi_{H_i}-\sum_{i\to j}\sum_{a\in H_i,b\in H_j}\chi G_{ab}.
                                                                    \tag{7}
\]
They commute with isomorphisms, singleton units, and contraction of decorated trees, after identifying leaf coordinates. For the actual collapse \(\pi:X_D\to X_B\) the derived direct image has vertex complexes \(R\Gamma(H_i;F)\), edge complexes \(\bigoplus_{a,b}G_{ab}\), and maps given by evaluation at the appropriate vertices followed by restriction.

*Proof.* The decorations give exactly one datum for each cell and incidence. The second map in (6) is projection to \(F_a\) followed by cross restrictions. Taking its fiber adjoins precisely those target summands in (4). Every pair of leaves is first separated at exactly one node of a tree. The total restriction has the same summands and maps in every order up to canonical permutations. Formula (7) follows from (3), or by summing (6). A small base star pulls back to a full child with open collars on its cross incidences. The collars add no derived sections relative to their endpoints by the half-interval calculation. Over an open base edge the preimage is a disjoint union of intervals. These descriptions give the direct image and compose by the same calculation. The maps retained in (6) matter, as the zero and identity example shows. \(\square\)

### 2.3. Closed formulas

Take the constant line. Write \(T_d=I(qd+1,d)\) with forward steps \(1,\ldots,d\) on \(n=qd+1\) vertices, \(d\ge1\). The advance of one through \(q\) steps lies strictly between zero and \(n\). Put \(X_0=*\) and \(X_h=C_g[X_{h-1},\ldots,X_{h-1}]\), using metric realizations here. The in- and outdegrees \(d_*\), number of vertices \(N_*\) and index are
\[
\begin{array}{c|ccc}
 &N_*&d_*&\chi\\ \hline
 T_d&qd+1&d&(qd+1)(1-d)\\
 X_h&g^h&(g^h-1)/q&g^h(1-(g^h-1)/q).
\end{array}                                                       \tag{8}
\]
Indeed the second degree increases by \(g^{h-1}\) at step \(h\). Every edge has unit conormal. At each vertex there are \(\binom{2d_*}{j}\) chambers with \(j\) negative rays, of coefficient \(1-j\). The diagonal map gives \(k\) in degree zero for \(j=0\), zero for \(j=1\), and \(k^{j-1}\) in degree one for \(j\ge2\). Include all edge conormal walls. The causal chamber has \(j=d_*\). For the ordering \(0,\ldots,n-1\) on \(T_d\) count ordinary predecessors and wrapped successors to obtain
\[
 j_x=\min(x,d)+\max(0,x+d-n+1).                                  \tag{9}
\]
For a lexicographic height on \(X_h\), add \(g^{h-1}\) times the number of earlier adjacent outer indices to the internal count. Summing gives (8). Filling transitive triangles can change this skeleton index.


### 2.4. Filling the flags

There is a higher-dimensional version which also explains why the wall rule in Theorem 2 is exact. Let \(K\) be the full directed flag complex. Its nonempty faces are vertex sets admitting an order with all forward arcs. That order is unique because no digons occur. Forget the order for the affine embedding by the same \(e_x\), retaining it in the face labels. On the face poset take any bounded finite constructible diagram \(F_\sigma\) with compatible maps to cofaces. Its sheaf has these stalks on relative interiors and the indicated generizations. One construction is the closed-simplex resolution below. We allow any subcomplex as well.

At an interior point of \(\sigma\) a conormal has equal values \(\xi_i=c\) on its vertices. For a generic one let \(N=\{j\notin\sigma:\xi_j<c\}\), with no equality off \(\sigma\). Extend the diagram by zero on missing faces. Define a cochain complex, totalized with the internal differentials, by
\[
 D^p_{\sigma,N}(F)=
    \bigoplus_{U\subseteq N,\ |U|=p} F_{\sigma\cup U},
 \qquad
 d_{U,U+j}=(-1)^{|\{u\in U:u<j\}|}r_{\sigma\cup U,\sigma\cup U\cup\{j\}}.
                                                                    \tag{9a}
\]
Use any fixed ordering for signs. Changing it changes the summands by orientation signs only.

**Theorem 4.1 (flag conormals).** The affine Morse complex is (9a). The entire microsupport is the closure of the union, over nonempty faces, of generic conormal chambers with nonacyclic (9a). At a generic chamber the characteristic multiplicity in the minimum convention is \(\sum_{U\subseteq N}(-1)^{|U|}\chi F_{\sigma\cup U}\). More globally, put
\[
 \lambda_\tau=\sum_{\omega\supseteq\tau}(-1)^{|\omega|-|\tau|}\chi F_\omega,
 \qquad
 CC(F)=\sum_{\tau\ne\varnothing}\lambda_\tau\,CC(k_{\bar\tau}),
 \qquad \chi R\Gamma(K;F)=\sum_{\tau\ne\varnothing}\lambda_\tau . \tag{9b}
\]
The elementary cycle over a closed simplex consists of inward normal cones at all its faces. Its orientation is specified below. At a generic linear height the sum of vertex indices equals the last expression in (9b).

*Proof.* Let \(J_\tau=k_{\bar\tau}\), constant on the closed simplex with zero extension. Every diagram embeds in \(\bigoplus_\tau J_\tau\otimes F_\tau\) by its restriction maps, with the identity among them at each face. The cokernel vanishes at maximal faces and each iteration removes another maximal layer of the remaining support. This gives a finite functorial resolution, also for complexes by totalization. The maps between elementary summands run from a larger simplex to a contained one, as follows by evaluating at the target face. This resolution realizes the diagram by ordinary sheaves, since on each stalk it is exact. Taking Euler characteristics and inverting the triangular relation \(\chi F_\sigma=\sum_{\tau\supseteq\sigma}\lambda_\tau\) gives (9b) by the subset binomial identity. A closed simplex contributes one to global Euler characteristic by contraction.

In a chart at \(\sigma\) use free tangent coordinates along \(\sigma\), and nonnegative coordinates \(t_j\) for other vertices, subtracting their sum from the coordinate of a fixed vertex in \(\sigma\). A summand \(J_\tau\) through the point allows precisely the extra coordinates \(\tau\setminus\sigma\). If any allowed coordinate has negative slope, the local support complex is zero. In fact on sufficiently small boxes the test is strictly decreasing there. Take a cofinal system of boxes narrow enough in the other coordinates that the entire slice at half the positive extent of this coordinate lies below the test level. The strict lower set retracts to that slice by linear motion in the coordinate. Both the lower part and the full box in the simplex are contractible and nonempty. The same proof works with a nonzero free tangent derivative, choosing the decreasing sign. For an affine conormal with no allowed negative direction the lower set is empty and the contribution is \(k\) in degree zero.

For an elementary summand through \(\sigma\), (9a) is the augmented simplex complex on \(N\cap\tau\), with its empty set in degree zero. When this intersection is nonempty, contracting along one chosen vertex gives zero cohomology (delete it with the insertion sign, and use zero on sets missing it). When empty, just \(k\) remains. In the resolution the terms through \(\sigma\) avoiding \(N\) form a subcomplex after restriction to the chart, by the direction of the maps. All other terms have acyclic test complexes for both procedures. On this subcomplex both calculations are ordinary stalk evaluation with identical maps. This proves (9a) naturally and computes its index. It proves inclusion of all the stated chambers and their limits in \(SS\).

For the reverse inclusion the issue is a covector with zero transverse slopes. At a conormal to \(\sigma\) partition the other indices into strictly negative \(N\), strictly positive \(P\), and zero \(Z\). In a small neighborhood every test keeps the strict derivative signs. Nearby base points have carrier containing \(\sigma\). If one of their additional positive coordinates belongs to \(N\cup P\), the corresponding coordinate is free there and the tangent argument applies. Otherwise the carrier is \(\sigma'=\sigma\cup Z'\) with \(Z'\subseteq Z\). Discard summands missing \(\sigma'\) by shrinking, and pass as above to the subcomplex avoiding \(N\). In every remaining summand the strict lower set and the whole box retract by setting the \(P\)-coordinates to zero, since this only decreases the test function. Restriction of relative cohomology to that slice is an isomorphism, compatible with all face maps. This argument applies to arbitrary \(C^1\) tests, including those oscillating in zero directions. On the slice, the stalk of the remaining complex on any coface \(\sigma''\) through \(\sigma'\) equals the complex of elementary summands containing \(\sigma''\) and avoiding \(N\). It is precisely the affine calculation for \((\sigma'',N)\). Those chambers approach the original point by giving the unused zero coordinates small positive slopes and moving the base point into the coface. If the point is outside the asserted closure, every such stalk is acyclic. The sliced complex is therefore zero, and the local support test vanishes. Nonconormals are handled by a free tangent derivative. This proves the exact wall rule.

For orientation identify covectors and vectors by the Euclidean metric. The inward cones on a closed simplex \(\bar\tau\) are parametrized by
\[
    p\longmapsto (s,s-p),\qquad s=\operatorname{proj}_{\bar\tau}(p).  \tag{9c}
\]
Indeed the closest point is unique by strict convexity and satisfies \((s-p)\cdot(z-s)\ge0\) for all \(z\in\bar\tau\), by testing segments. Conversely expanding the squared norm proves sufficiency. The parametrization is piecewise affine, proper with inverse \(p=s-\xi\), and continuous by uniqueness and compactness. Orient its source by \((-1)^{\dim E}\) times the standard orientation. This gives the vertex orientation in Theorem 2. The graph has no boundary by cancellation on the common walls of the pieces. On each piece the covector annihilates the face tangent, proving the Lagrangian assertion. At a generic conormal each elementary summand contributes one exactly when it contains the face and avoids \(N\), in agreement with (9a). Equivalently one may add a positive tangent quadratic to isolate the point, which leaves the elementary calculation unchanged. Finally a generic linear function contributes once at the unique minimizing vertex of each closed simplex. Summation proves the index formula. \(\square\)

**Corollary 4.2 (flag substitution).** In a substitution each nonempty flag is uniquely a base flag with a nonempty child flag at every occupied site. For the full sheaf computation retain the stalks of these tuples and maps for componentwise inclusion, allowing insertion of occupied sites. To form (9a), insert the negative vertices into their respective children, summing over exactly those insertions whose occupied set remains a base flag and whose child sets remain flags. The same insertion rule with all vertices computes the upper sums in (9b). These finite rules are associative and equivariant.

*Proof.* Between distinct children all comparisons are fixed by the base. An ordered flag therefore lists its child flags in base order without interleaving, and every such list works. Inclusion is precisely the stated partial order. Every possible insertion is determined by its leaf set. Changing parentheses only regroups that set, and the signs in (9a) use the unchanged leaf order. Thus this rule computes the complexes themselves, including their differentials. In particular it retains more than a count of faces. \(\square\)

For the constant line this gives explicit polynomials. Include the empty face in \(P_D(z)=\sum_\sigma z^{|\sigma|}\). Then
\[
 P_{B[H_i]}=\sum_{\sigma\in K_B\cup\{\varnothing\}}
                \prod_{i\in\sigma}(P_{H_i}-1),\quad
 P_{T_d}=1+(qd+1)z(1+z)^d,\quad
 P_{X_h}=1+g(P_{X_{h-1}}-1)+g(P_{X_{h-1}}-1)^2 .              \tag{9d}
\]
In the interval choose the unique first vertex and any subset of its \(d\) successors, already linearly ordered since \(2d<n\). In the tower the base has only vertices and edges as nonempty flags. Start at \(P_{X_0}=1+z\). Both families have full flag index \(1-P(-1)=0\) for \(d,h\ge1\), in contrast to (8). For an individual conormal use the polynomial of allowable insertions on the negative set, including the empty insertion, evaluated at \(-1\). Its value is the multiplicity by (9a). The fiber is the augmented cochain complex of that insertion complex shifted to start at the empty face in degree zero. This computes all cones, including those with zero index but nonzero cohomology, by finite signed incidence matrices.

## 3. Positive time and the cost of a return

The model in this section is a finite or locally finite version of positive-time sheaf theory. For context on translation distance and its symplectic uses see [Asano and Ike](https://arxiv.org/abs/1712.06847). Our displacements are translations of time sheaves. No identification with the Hofer energy of a Hamiltonian is assumed.

### 3.1. Time sheaves and computation of distance

Take right-continuous, constructible persistence modules of finite-dimensional vector spaces, zero sufficiently far to the left, with locally finite breaks. For finite computations use finitely many breaks. Use one copy at each vertex stop, or one for each ordered pair for kernels. These are sheaves on the closed vertical lines in \(X\times\mathbb R\), extended by zero, in the following dual convention. Dualize the fibers, map the break stalk identically to its right interval and by the dual transition map to the left. Conversely these maps recover the module. Thus a birth bar \(P_a\) has sheaf \(k_{[a,\infty)}\), and a finite bar is \(k_{[a,b)}\). We write arrows in persistence direction. Formula (4) on the line excludes every negative temporal covector, since the lower side for such a covector is the right interval. At a positive covector the Morse groups are the dual of the new quotient in degree zero and the dual of the lost kernel in degree one. This identifies both ends, including their signs. We call this positive-time category at the stops the directed Tamarkin model. We keep torsion objects so that their lifetimes remain measurable.

The shift \(U[\epsilon]_t=U_{t+\epsilon}\) in this section is a time shift. An \(\epsilon\)-interleaving consists of maps \(U\to V[\epsilon]\), \(V\to U[\epsilon]\) whose shifted composites are the canonical advances by \(2\epsilon\). The distance is the infimum of such \(\epsilon\ge0\), allowing infinity. Write \(e(U)\) for the infimum of advances making the canonical map zero. A surviving map at every finite advance is the non-displaceability assertion in this model.

**Theorem 5 (translation calculus).** For a sum of bars the energy is the supremum of their lengths, with empty supremum zero, and \(d(U,0)=e(U)/2\). For individual bars \(J=[a,b),K=[c,d)\),
\[
 d(J,K)=\min\left\{\max(|a-c|,|b-d|),\
                         \tfrac12\max(b-a,d-c)\right\}.            \tag{10}
\]
Use zero for the difference of two infinite endpoints. For finite sums of infinite bars the distance is infinite if counts differ, and otherwise it is the maximum difference in absolute value of corresponding sorted births. Take the maximum over stops. Over a finite field there is also a finite exact algorithm for arbitrary finite sums, described in the proof.

*Proof.* An advance acts on a bar wherever both times are in it, proving the energy and zero-distance formulas. A nonzero map from \(J\) to \(K[\epsilon]\) exists just when \(c-\epsilon\le a<d-\epsilon\le b\), with one scalar on the overlap. This follows by commuting with transitions into and out of the overlap. If either bar survives \(2\epsilon\) both maps are needed, forcing the endpoint inequalities in (10). Conversely under those inequalities and survival of either bar both strict overlap conditions hold. For example if \(b-a>2\epsilon\), then \(d-\epsilon\ge b-2\epsilon>a\) and \(c\le a+\epsilon<b-\epsilon\). The other case interchanges the bars. Unit scalars give the required composites. If neither survives, zero maps suffice.

For infinite bars every advance is injective, so the interleaving maps are pointwise injective. Comparing dimensions in both directions gives the sorted inequalities and equality of final counts. Pairing bars in order proves sufficiency. The same argument with one direction gives the filtered embedding test used later.

For the general finite algorithm subdivide the nonnegative \(\epsilon\)-axis wherever the order of two numbers \(a_i-j\epsilon\) changes, using every finite endpoint \(a_i\) and \(j=0,1,2\). On each open piece and at each endpoint form the common time subdivision by these numbers. Enumerate the two matrices of maps on each constant piece of time for the two interleaving arrows, imposing commutation at every break and the prescribed composites. Equivalently enumerate one scalar for every permitted bar-to-bar map as above and check the composites on the subdivision. Comparisons and equations are constant on each parameter piece. This is finite over a finite field. Take the smallest lower endpoint of a feasible piece, or infinity. Rational endpoints use rational comparisons only. Independent stops have independent equations, and any interleaving extends to a larger shift by postcomposing with advances. \(\square\)

### 3.2. Quantization by paths

The elementary propagator of an arrow is the upward time saturation of the unit-speed segment from \((x,s)\) to \((y,s+1)\), allowing waiting at the source and at \(y\). Its endpoint kernel is \(P_1\). In a chart with arclength \(u\in(0,1)\) the front for a source born at \(s\) has sheaf \(k_{\{t\ge s+u\}}\). The change of variables \((u,t)\mapsto(u,t-u-s)\) gives the positive conormal \(\lambda(dt-du)\), \(\lambda>0\), by the half-line calculation (a transverse derivative gives zero local data in the free coordinate). We glue endpoint kernels by summing times and intermediate stops, retaining separate history labels. More precisely use convolution with compact supports. On closed birth rays \(P_a*P_b=P_{a+b}\), since the fiber at time \(t\) is the compact interval \([a,t-b]\) or is empty. Iterated fibers are compact simplices with constant degree-zero generator. Their contraction to a vertex identifies the generators under every parenthesization. Thus this quantization is associative, with the diagonal \(P_0\) as unit. It quantizes a causal relation with multiplicities.

**Theorem 6 (two kernels).** At stops \(x,y\) the history and first-arrival kernels are respectively
\[
 {\cal W}_{xy}=\bigoplus_{m\ge0}P_m^{\oplus(A^m)_{xy}},\qquad
 {\cal R}_{xy}=P_{\rho(x,y)},\qquad P_\infty=0.                    \tag{11}
\]
For positive returns remove the empty word before taking the first arrival. The diagonal then has first bar \(P_{\gamma_x}\). The waiting interval before a return is \([0,\gamma_x)\) with energy \(\gamma_x\) and distance \(\gamma_x/2\) from zero. The earliest positive diagonal birth over all stops is the directed girth. In particular the cutoff excludes all such births up through action \(q\). A return at \(g\) is the first *possible* transition, present precisely at stops on a \(g\)-circuit.

*Proof.* A product of \(m\) arrow kernels has one summand per word of length \(m\) by convolution. On every finite time range only finitely many words occur. Sending every available basis vector to one in \(P_0\) has image the earliest ray, proving (11). The cokernel of the positive-return image in the waiting line gives the indicated bar. A repeated vertex within a \(g\)-return would give a forbidden shorter return. Apply Theorem 5. \(\square\)

For \(T_d\), let \(r\) be the residue \(y-x\) in \([0,n-1]\). The arrival is \(\lceil r/d\rceil\), with positive diagonal \(g\). Indeed every integer in \([m,md]\) is a sum of \(m\) allowed steps by distributing its excess above \(m\). For \(m\ge1\) the exact multiplicity at \(m\) is
\[
 \sum_{\substack{m\le L\le md\\L\equiv r\bmod n}}
 [z^{L-m}](1+z+\cdots+z^{d-1})^m .                              \tag{12}
\]
In particular the first positive diagonal multiplicity is \(\binom{g+d-2}{g-1}\), by distributing deficiency \(d-1\) from \(gd\) with no upper bound active. There is only one possible multiple of \(n\) here. Thus each row of the arrival kernel has one bar at zero and \(d\) at every time \(1,\ldots,q\). For the collection of all nontrivial arrival delays \([0,\rho(x,y))\) from one start, the energy is \(q\). Two distinct starts on the same interval have distance \(q\) between their labeled arrival rows **only when** the larger of the two directed distances is \(q\). In general it is exactly \(\max(\rho(x,x'),\rho(x',x))\), by the triangle inequalities and evaluation at the two starts.

For substitution, distances across blocks are base distances. Within \(H_i\) take the lesser of the internal distance and \(\gamma_i(B)\), also for positive diagonal distances with the internal positive convention. Projection gives the lower bounds, and complete joins lift the minimizing walks with arbitrary endpoints. At height \(h\ge1\) in the cycle tower the positive diagonal is \(g\), and the multiplicity of each first arrival \(j=1,\ldots,q\) per row is \((g^h-1)/q\), by adding one block of \(g^{h-1}\) at each time. All history multiplicities follow by expansion of
\[
 W_D(z)=\sum_{m\ge0}A_D^m z^m
       =\sum_{\ell\ge0} (W_{\rm int}(z)\,zC)^\ell W_{\rm int}(z),  \tag{13}
\]
where \(W_{\rm int}\) is block diagonal with child history series and \(C\) contains just the crossing arcs. Split a word at each crossing to prove (13). At a tower vertex the first positive multiplicity satisfies \(r_0=0,\ r_h=r_{h-1}+(g^{h-1})^{g-1}\). A crossing lap of length \(g\) has no internal step and makes independent choices at the other \(g-1\) blocks. These formulas exhibit both the phase transition and the difference between first arrivals and histories.


## 4. Stops, directed polygons and cyclic descent

The directed construction uses the ordering principle of [Seidel's vanishing cycles and mutation](https://arxiv.org/abs/math/0007115). We define its combinatorial version and prove its equivalence to a specified sheaf category. A graph alone supplies neither a Lefschetz fibration nor a choice of analytic wrapping data. All polygon counts below are in the stated directed surface model.

### 4.1. A surface and its sheaf category

Use the graph \(Q=D\), a nonempty induced subgraph, or a finite level graph. The action window has vertices \((x,i)\), \(0\le i\le L\), and arrows \((x,i)\to(y,i+1)\) above \(x\to y\). The cyclic cover uses \(i\bmod h\), \(h\ge1\), instead. Projection preserves the cutoff. Any induced subgraph on at most \(q\) vertices is acyclic. The windows are acyclic at every length.

For an acyclic \(Q\) order its vertices topologically, by repeatedly deleting a source (following incoming edges forever would give a circuit). Make one circle per vertex and a transverse crossing of the two circles per arrow, with any cyclic order of incidences along each circle. Thicken the resulting four-valent union by oriented crossing squares and bands. A disconnected component consisting of one circle thickens to an annulus. Mark one stop on each boundary component and allow no wrapping through a stop.

Here is an exact surface construction. In a square centered at a crossing take \(\lambda=(s\,dt-t\,ds)/2\). A band has longitudinal coordinate \(s\), transverse coordinate \(t\) and
\[
 \lambda=-t\,ds+d(f(s)t),\qquad d\lambda=ds\wedge dt,\qquad
 Z=f(s)\partial_s+(1-f'(s))t\partial_t.                           \tag{14}
\]
Use oriented rotations of square coordinates to match the axes. Near an end take \(f(s)=(s-s_{\rm center})/2\) in continued square coordinates. The left value is positive and the right negative, so one can interpolate with derivative less than one by inserting a decreasing stretch and smoothing with the end slopes fixed. Thus \(Z\) points out on band sides and is radial on exposed square sides. Use narrow attaching strips, rounding the corners transversely to this outward field (locally both outward boundary inequalities increase along the field). For an isolated annulus take \(f=0\). The cores have zero primitive along them. For the stop charts take a boundary coordinate \(v\) centered at the mark with \(\lambda|_{\partial}=dv\), possible by transversality. Flowing by \(Z\) gives \(\lambda=r\,dv\), \(r=e^{\text{flow time}}\), since \(\lambda(Z)=0\) and \(\mathcal L_Z\lambda=\lambda\). Complete outwards in this coordinate. Cutting along the radial stop at infinity gives the two sector charts \(v\ge0\) and \(v\le0\), with Liouville field \(r\partial_r\) tangent to the cut. On the two charts the Hamiltonians \(r\) and \(-r\) respectively translate into the interior under \(\iota_{X_H}d\lambda=-dH\). All core circles are in the compact part. This is an exact stopped thickening, with no choice of complex structure needed for the calculation.

The directed polygon category has one object per circle, a unit, one crossing generator of degree one for each arrow in its forward direction, and operations on nonunits counted by immersed disks with successive ordered sides on the corresponding distinct circles and corners at the specified crossings. This is a combinatorial grading. In the thickening there is **no** such disk. Collapse the transverse bands and retract the crossing squares to their axes. A side between distinct crossings travels a nonzero reduced path on one circle. At every switch the next edge belongs to the other circle, so the boundary is a nonempty cyclically reduced path in a graph. It cannot contract, as lifting from the empty path to the tree of reduced paths ends at a nonempty path. A bigon would require two crossings of the same pair or an immersed side returning to the only crossing, in which case the same reduced-path argument applies. Thus the differential and all products of two or more nonunits vanish. Units give an associative graded category. In particular its perfect hull, obtained by finite sums, shifts, cones and summands, is independent of ribbon choices and orders of unrelated vertices. We call this the directed Fukaya–Seidel model. For cyclic gluing keep the same local generators and square-zero products without requiring a global ordering. This latter category is the stopped gluing, whose directedness we will test.

**Theorem 7 (sheaf realization).** On \(X_Q\) take \(T_y\) with \(k\) at \(y\) and on each incoming open edge, head maps identity, and zero elsewhere. The thick subcategory they generate in bounded derived constructible diagrams realizes the perfect hull above. Its objects are exactly those whose cohomology has invertible head maps and, after identifying edge fibers with head fibers, nilpotent path action. Nilpotent means that every sufficiently long path acts by zero. For ordinary representations \(U,V\) with invertible head maps the derived Hom is
\[
 \left[\bigoplus_x\operatorname{Hom}(U_x,V_x)
 \xrightarrow{\partial}
 \bigoplus_{a:x\to y}\operatorname{Hom}(U_x,V_y)\right],\qquad
             (\partial f)_a=V_a f_x-f_y U_a.                     \tag{15}
\]
In particular \(R\operatorname{Hom}(T_x,V)\) is the Morse fiber at \(x\) with all outgoing branches lower.

*Proof.* For a cell \(c\) the diagram \(P_c\) supported with identity on cells containing \(c\) in their closures represents evaluation at \(c\). Resolve a diagram by the sum of \(P_c\otimes U_c\) mapping by evaluation to it. The kernel is the sum over incidences \(x<e\) of \(P_e\otimes U_x\), embedded by the difference of the vertex copy and its restriction in the edge copy. At an edge the vertex summands form the free coordinates of the kernel, and at vertices it is zero. Applying Hom gives the incidence differences. For invertible head maps eliminate the edge variables against the head differences, giving (15). For complexes totalize the same resolution.

The head condition is preserved by kernels and cokernels between such diagrams and by extensions. Nilpotence is preserved by subrepresentations and quotients, and exponents add in extensions. The long exact cohomology sequence proves closure under cones and summands. Conversely filter a nilpotent representation by the sums of images of paths of length at least \(j\). The successive quotients have zero arrow maps and split into the \(T_y\). Finite truncations recover every bounded complex with these cohomologies. Formula (15) gives the units in degree zero and one generator in degree one per arrow. In the two-term projective resolutions just constructed, degree-one representatives compose literally to zero, by degree. Taking chain identities and any such representatives therefore gives a quasi-isomorphism on each Hom complex from the polygon category. It remains fully faithful on finite cones by the long exact sequences of Hom, then on summands by taking images of idempotents. Its image generates the indicated hull. \(\square\)

### 4.2. Decompositions, Serre functors and mutation

An exceptional object \(E\) has \(R\operatorname{Hom}(E,E)\simeq k[0]\). An exceptional list has vanishing derived Hom from later to earlier objects. It is full if it generates the thick category. A Serre functor \(S\) is an equivalence representing \(R\operatorname{Hom}(U,V)^*\) by \(R\operatorname{Hom}(V,SU)\) naturally.

**Theorem 8.** On an acyclic graph the list \(T_x\) in topological order is full exceptional. In a window each level gives a semisimple block of a semiorthogonal decomposition. With \(C=I-A_Q\) the Serre matrix on the classes of the \(T_x\), acting on columns, is \(C^{-1}C^\top\). The functor sends the path projective \(B_x(z)=k[\text{paths }x\to z]\) to the path injective \(J_x(z)=k[\text{paths }z\to x]^*\). On a directed circuit it is forward rotation followed by cohomological shift \([1]\). On a strong graph of more than one vertex which is not a circuit even a right Serre functor fails to exist.

*Proof.* The order and the block assertions follow from (15) and generation. To see the projections explicitly, remove a last object \(E\) from \(Y\) by taking the cone of \(R\operatorname{Hom}(E,Y)\otimes E\to Y\). This kills Hom from \(E\). Repeating in reverse order preserves all previous vanishings and leaves zero by generation. Within a level the factors are orthogonal.

On a DAG all representations are nilpotent. The projectives \(B_x\) represent evaluation and \(J_x\) represent its dual. There is a resolution with terms \(\bigoplus_{a:x\to y}B_y\otimes U_x\to\bigoplus_x B_x\otimes U_x\to U\). A relation identifies a path beginning with \(a\) with its shortened path applied to \(U_a\) of the coefficient. Every nonempty path has a unique first arrow, so elimination in decreasing length proves exactness and injectivity. The dual gives injective resolutions. This proves that the bounded representation category embeds derived fully faithfully by (15) and yields the whole hull. Replace projectives by the indicated injectives on complexes, using the maps dual to concatenation. On projective generators evaluation duality gives the representing identity. It extends by totalization and is fully faithful, since the maps between injectives and between projectives have the same path bases and no higher extensions. Injectives generate. The Euler matrix in the simple basis is \(C\) by (15), and \(u^\top Cv=v^\top C S u\) gives the stated matrix. The basis assertion follows from generation by composition factors and the independence of their dimension vectors.

On a circuit write \((RU)_{i+1}=U_i\). Trace-dualize (15). The dual of the arrow column is the vertex column for \((V,RU)\) and conversely. The transposed difference on \(g_{i+1}:V_{i+1}\to U_i\) is \(g_{i+1}V_i-U_{i-1}g_i\) with arrow maps indexed by tail. This is the negative of the corresponding difference, giving the shifted fiber for \((V,RU)\). The calculation extends to complexes by the graded trace pairing. To justify working with complexes of representations here, the path resolution above still works with possibly infinite path projectives in the ambient representation category (each relation has finite support). For the hull one can also split bounded complexes into shifted cohomologies by truncation, since all diagram \(\operatorname{Ext}^{\ge2}\) vanish by the incidence resolution. In detail, in the two ambient categories allowing arbitrary vector spaces the path and incidence resolutions give the same totalized (15) on complexes of representations. The inclusion therefore induces a fully faithful derived functor there. Restrict to the thick hull on the finite \(T_x\), on which all trace pairings are finite. This gives naturality without choosing splittings of cohomology.

For the remaining assertion suppose \(Y_x=ST_x\) represented the dual. For ordinary nilpotent \(U\), \(R\operatorname{Hom}(U,Y_x)\) is concentrated in degrees \(-1,0\). A lowest nonzero cohomology object of \(Y_x\) maps into its corresponding shift by truncation, hence there is no cohomology below \(-1\). Consequently
\[
 \dim\operatorname{Ext}^1(T_x,U)
                 =\dim\operatorname{Hom}(U,H^{-1}Y_x).            \tag{16}
\]
Take \(U=B_z^{\le N}\), generated by the empty path at \(z\), with paths longer than \(N\) discarded. The right side is bounded by \(\dim(H^{-1}Y_x)_z\) independently of \(N\). Summing the left side over \(x\) gives by (15) the sum of the ordinary Hom dimensions plus \(\sum_y(d_y^--1)\dim U_y\). Strong connectivity makes every indegree positive, and some indegree exceeds one unless the graph is a circuit. At that vertex arbitrarily many paths occur by repeating a lap. This contradicts boundedness. \(\square\)

**Corollary 8.1.** A Serre equivalence exists on the glued hull exactly when each weak component is acyclic or a directed circuit. The component formulas in Theorem 8 then specify it completely.

*Proof.* Take a shortest circuit in a cyclic component. It has no chord, since a chord and a return segment would be a shorter circuit. If there is an arrow from an outside \(x\) into it, take the truncated path representation along the circuit alone with all outside spaces zero. It is still cyclically generated by one vector, so the right side of (16) stays bounded. The arrow in question contributes a summand of unbounded dimension to the left side by (15), since \(U_x=0\). For an arrow leaving the circuit, use the opposite graph. Linear duality on path representations reverses arrows, preserves nilpotence and exchanges the two finite thick hulls contravariantly, by the resolution comparison above. A Serre equivalence would give one on the opposite by conjugating its inverse under this duality. Either crossing direction is therefore impossible. Weak connectivity leaves just the circuit. Distinct components are orthogonal direct factors, so the indicated functors on components suffice. \(\square\)

**Proposition 9 (braids).** On adjacent exceptional objects \(E,F\), the moves to \((L_EF,E)\) and \((F,R_FE)\) are inverse braid generators, where
\[
 L_EF=\mathrm{Cone}(R\operatorname{Hom}(E,F)\otimes E\to F),\quad
 R_FE=\mathrm{fib}(E\to R\operatorname{Hom}(E,F)^*\otimes F).     \tag{17}
\]
The left replacement has class \([F]-\chi(E,F)[E]\).

*Proof.* Applying Hom from \(E\) to the first triangle gives zero on \(L_EF\). Applying Hom from \(F\), then Hom into \(L_EF\), gives \(R\operatorname{Hom}(L_EF,L_EF)\simeq R\operatorname{Hom}(F,F)\). All other orthogonalities follow by the triangles, which also preserve generation. The connecting map \(L_EF\to R\operatorname{Hom}(E,F)\otimes E[1]\) is the coevaluation toward \(E\), by applying Hom into \(E\). Its fiber recovers \(F\). Dualizing the argument gives the other inverse. Distant moves commute. On \(E,F,G\) the two length-three braid words finish with \(L_EF,E\) and begin with \(L_{L_EF}L_EG\) or \(L_EL_FG\). Both receive a map from \(G\) whose cone lies in \(\langle E,F\rangle\), and both are right orthogonal to that subcategory. Applying Hom into either target to the two triangles gives mutually inverse comparisons preserving the maps from \(G\). This proves the braid relation on isomorphism classes. Additivity of classes gives the formula. \(\square\)

### 4.3. The obstruction to closing the window

**Theorem 10.** The glued hull has a full exceptional collection if and only if \(Q\) is acyclic. A shortest return of length \(r\) gives a nonzero cyclic class of length \(r\) and independent classes of lengths \(kr\) for \(k\ge1\). On the period-\(h\) cover the first obstruction length is
\[
 \min\{m>0:h\mid m,\ \operatorname{tr}(A^m)>0\},                 \tag{18}
\]
with the trace over integers and empty minimum infinity. In particular a \(g\)-circuit yields the first possible obstruction, and the period-\(g\) cover retains it.

*Proof.* For explicit classes use normalized Hochschild chains of the square-zero graded category relative to the vertex identities. A cyclic tensor has a leading morphism and a string of nonidentity arrows closing back to the start. The boundary multiplies adjacent entries with alternating signs and includes the last-first product with the graded permutation sign. All-arrow words are cycles since each product is zero. The only possible boundaries on them come from a leading identity followed by \(m\) arrows. They are the word minus its rotation, since the last sign is \((-1)^m(-1)^{m-1}=-1\). This description itself gives a complex, since the image has zero boundary. Summing coefficients on a rotation orbit kills every boundary and detects a chosen word, in any characteristic. Repetition gives distinct lengths. A lifted walk returns exactly when it returns downstairs and its length is a multiple of \(h\), proving (18). For \(T_d\) one can replace the trace condition by existence of a multiple of \(qd+1\) in \([m,dm]\) by (12).

To prove the obstruction to *all* exceptional lists directly, use the ambient vertex skyscraper \(K_y\), which represents dual evaluation since a diagram map into it is an arbitrary linear form at \(y\). Given a full exceptional list in the hull, perform the reverse evaluations of Theorem 8 on \(K_y\) in the ambient category. Each evaluation is finite by the incidence resolution. The fiber of the composite to the final remainder is an object \(Y\) in the hull by successive triangles. The remainder is right orthogonal to the hull. Hence \(R\operatorname{Hom}(U,Y)=U_y^*\) for every nilpotent representation \(U\). As in (16) the lowest cohomology test gives \(Y\) no negative cohomology. Thus \(\operatorname{Hom}(U,H^0Y)=U_y^*\). Take \(U=B_y^{\le N}\) at a vertex on a return. The left dimension is at most \(\dim(H^0Y)_y\), while the right is at least \(1+\lfloor N/r\rfloor\) by the same powers that gave the cyclic classes. This is impossible. The converse is Theorem 8. \(\square\)

This argument distinguishes a directed window from its cyclic gluing. In the full constructible diagram category the vertex and edge simples in increasing dimension do form a full exceptional list. The incidence resolution gives their only forward extensions, and the filtration by the open-edge part and vertex quotient gives generation.


## 5. Two certificates

The tests transport different data. In the first, amplitudes traverse a fixed linear system, with the same arrow parameters at every time. In the second, the individual histories may be matched freely but each has a birth deadline. Neither test takes a strategy for (1) as input.

### 5.1. A non-characteristic observation test

Use the constant line on the metric graph. Let \(S\) consist of the stops where the incoming negative chamber has \(\dim H^1\mu\ge2\). By (4) this means at least three predecessors. Require \(S\ne\varnothing\). Give each arrow in \(D[S]\) an independent indeterminate \(u_{zx}\), over the rational function field over \(\mathbb Q\), and put \(L_{xz}=u_{zx}\) on \(z\to x\), zero elsewhere. A state \(f\in W=k^S\) evolves by \(L\). This is the linear realization of (11) obtained by multiplying the arrow labels on each history and adding histories at equal time. It specializes to arbitrary scalar propagation. In particular the same \(L\) acts at every step.

For every stop \(y\), make a test star with one ray for a measurement of \(f_y\) if \(y\in S\), and one ray for each \((x,h)\), \(x\in I(y)\cap S,\ 0\le h<q\). These are copies of incoming branches at successive time slices, with one extra diagonal stop when present. Equivalently take the disjoint corresponding short half-intervals from the time diagram and identify their initial endpoints. Use \(W\) at the center and the line on each ray with restriction
\[
 {\cal O}_y f=\left((f_y)_{y\in S},\
             ((L^h f)_x)_{x\in I(y)\cap S,\ 0\le h<q}\right).      \tag{19}
\]
The first entry denotes one coordinate or none. Quotient the central stalk by the largest skyscraper subsheaf, namely \(\ker{\cal O}_y\). Call the result \(F^{\rm obs}_y\). Use a covector strictly negative on all rays. At a star with no rays the quotient is zero.

**Certificate A.** For every \(y\) require this covector to be absent from \(SS(F^{\rm obs}_y)\). For \(y\notin S\) require a nonzero discarded skyscraper.

**Theorem 11 (index bound and exact equality).** Certificate A gives weighted and literal CH. Write \(k_y=\dim\ker{\cal O}_y\). At equality all \(k_y\) on \(S\) vanish. More precisely equality is equivalent to
\[
 k_y=0\ (y\in S),\qquad
 b=M_{SS}^{-1}\mathbf1>0,\qquad M_{V\setminus S,S}b\ge\mathbf1.    \tag{20}
\]
The optimal law and uniqueness statements are those of Lemma 1. At equality \(D[S]\) has constant indegree \((|S|-1)/q\). A simultaneous test of non-characteristic propagation is possible by finding nonzero maximal minors, using different specializations for different \(y\).

*Proof.* In (4) for the unquotiented star, degree zero is the discarded skyscraper and degree one is the obstruction to extending arbitrary lower data. Removing the skyscraper preserves degree one and kills degree zero. Thus absence from singular support is exactly surjectivity of (19). In that case the local characteristic index of the unquotiented star is nonnegative, and (4) gives the identity
\[
 |S|-[y\in S]-q|I(y)\cap S|=k_y,\qquad
 w(V)-\min Mw\ \ge\ |S|^{-1}\sum_y k_y w_y .                    \tag{21}
\]
For the inequality average the rows on \(S\). Lemma 1 now proves (20) and the rest of the rigidity statement. A nonzero specialized minor is a nonzero polynomial. The product of finitely many such minors is still nonzero in the polynomial ring, giving simultaneous generic surjectivity. \(\square\)

**What the microlocal hypothesis adds.** A useful sufficient test at \(y\) is a selection of disjoint backward chains with \(q\) vertices starting at the active predecessors, all avoiding \(y\). Keep their successive arrows with weight one and kill other arrows. The measurements then read distinct coordinates. There is no shortest-path requirement. More generally the exact minors can be computed in a time expansion with a vertex for every state at each time \(0,\ldots,q-1\). In a minor, sum signed families joining its selected initial coordinates to its observations. Families with a common time-vertex cancel by swapping the prefixes of the first intersecting pair, ordered first by time and vertex, then by incoming source labels. This preserves edge monomials and reverses the permutation. The surviving families are disjoint in space-time. Equal monomials from different times must still be added with signs, because parameters are shared. This proves the expansion directly by the determinant formula.

Surjectivity can genuinely fail at a nonnegative index. Take three sources sending to each of \(q\) middle vertices, all middle vertices sending to a sink \(y\), and append enough further middle vertices receiving from the sources alone that \(|S|\ge 1+q^2\). This is a DAG. All middle vertices are active, but no active arrow enters them. The observations at \(h=1\) for \(y\) vanish. The obstruction survives even though the numerical bound holds at every column. Thus dropping the degree-one calculation changes the test.

### 5.2. A filtered return test

At each \(x\) read the dimension of the first possible positive birth in \({\cal W}_{xx}\) at \(g\), taking zero if absent. Retain
\[
 S=\{x:(A^g)_{xx}\ge g^q\}.
 \quad
 x\to_F z\ \Longleftrightarrow\
 z\in O(x)\cap S,\ x\in S,\quad
 (A_{D[O(x)\cap S]}^g)_{zz}>0.                                  \tag{22}
\]
Thus the second mask reads a positive return inside the one-step front at \(x\). It uses neither a homology quotient nor a choice of cyclic layers. Require \(S\ne\varnothing\) and each \(x\in S\) to have a \(g\)-return in \(F\). At scale \(l=1,\ldots,q\) let \(R_{xl}\) be the vector space on the length-\(lg\) histories returning at \(x\) in \(F\), zero for \(x\notin S\). Put \(r_{xl}=\dim R_{xl}\) and \(N_l=\sum_x r_{xl}\). These are *all* returns, allowing intervening visits. The threshold in (22) is the number of independent choices on a crossing lap through \(g\) layers of size \(g\), fixing its start.

For a fixed \(y,l\) form two time modules. Each summand below means a copy of the indicated space born at the given time and continued indefinitely.
\[
 \begin{split}
 U_{yl}&=(R_{yl}\otimes P_0)\ \oplus\
       \bigoplus_{x\in I(y)}\ \bigoplus_{j=1}^q R_{xl}\otimes P_j,\\
 V_{yl}&=\bigoplus_{x\in S}R_{xl}\otimes P_{\rho_D(x,y)} .
 \end{split}                                                       \tag{23}
\]
The second uses distances in the original graph. Deadlines in the first are shifted copies of incoming birth spaces, reindexed from the common action \(lg\).

**Certificate B.** Require a persistence monomorphism \(U_{yl}\hookrightarrow V_{yl}\) for every stop and scale. Require at least one scale at each \(y\notin S\) to leave an unused dimension in the entire history space \(\bigoplus_xR_{xl}\), counting also unreachable summands.

**Theorem 12 (filtered propagation and rigidity).** The least advance of the receiving module needed for each embedding is
\[
 \epsilon_{yl}=\max_i (b_i-a_i)_+,\qquad
 \sum_{\rho(x,y)\le t}r_{xl}\ \ge\
       r_{yl}+t\sum_{x\in I(y)}r_{xl}\quad(0\le t\le q,\ t\in\mathbb Z)
                                                                    \tag{24}
\]
where \(i\) runs over the demand generators, \(a_i\) are sorted demand births and \(b_i\) sorted receiving births, padding the latter by infinity as necessary. The inequalities on the right are equivalent to zero advance. The maximum over no demands is zero. Certificate B gives weighted and literal CH. At equality every embedding at every active stop uses the entire history space at time \(q\), every active start reaches every active target by then, and all normalized history vectors \(r_{\cdot l}/N_l\) coincide. Exactly, equality holds if and only if all active embeddings use the entire space at time \(q\) and the two conditions on \(b\) in (20) hold, now for (22).

*Proof.* Necessity of the sorted conditions follows by comparing dimensions at each time. Send the \(i\)-th generator to the \(i\)-th receiving line as soon as it is demanded. This is a filtered injection when the corresponding birth inequality holds. There are no new demands after \(q\), proving (24). Put
\[
 u_{yl}=N_l-r_{yl}-q\sum_{x\in I(y)}r_{xl}\ge0,\qquad
 p=\frac1q\sum_{l=1}^q r_{\cdot l}/N_l .
                                                                    \tag{25}
\]
At time \(q\) each unused count includes the histories too far away to have arrived. Each summand probability in the average is feasible, and the average has positive slack off \(S\). More precisely \(w(V)-\min Mw\ge\sum_{y,l}w_y u_{yl}/(qN_l)\). Lemma 1 gives the stated equivalence since a sum of nonnegative slacks vanishes exactly when they all vanish. At equality the transpose equations on \(S\) determine each scale's probability uniquely. Positivity of every active rank and exhaustion at time \(q\) give the reachability assertion. \(\square\)

The early inequalities are extra information. Take \(q\) disjoint copies of \(C_g[T_1,\ldots,T_1]\) and a new sink \(z\) receiving from every site of the first copy only. No return or one-step-front return through \(z\) is possible. The return calculation in §6 gives equal ranks on every core vertex. At \(z\) the total numerical capacity equals the final demand but at time two only the first copy can have arrived. One may use \(q+1\) copies to make even the final numerical inequality strict. This separates the transport condition from simply counting final dimensions.

### 5.3. Rigidity at every time, without a matrix inverse

The two propagation mechanisms have a common consequence stronger than final dimension counting. The reverse-chain inequality of [Pillar 34, §6](../astra_datg34_directed_incidence_hopf_algebras_and_chromatic_symmetric_allq/report.md) also bounds a centered round-trip sum, using disjoint rank-increasing chains with strictly positive multiplicities. Here the exact remainder consists of excess dimensions at the earlier deadlines. We allow zero-mass sites and require no decomposition into shortest chains. Indeed the examples of §6 with strict extra rows exclude any everywhere-positive feasible dual, hence also such a chain certificate. For A let \(p\) be uniform on its active set. For B take **any** single normalized scale, or their average. Write \(D'\) for \(D\), with the additional option \(D'=D[S]\) in A when testing active columns. Write \(\rho'\) for its distance. For \(y\in S\) define
\[
 \begin{split}
 i_y&=p(I(y)),\qquad s_y=1-p_y-qi_y,\\
 e_{yr}&=\sum_{x\in S:\rho'(x,y)\le r}p_x-p_y-r i_y
                                    \quad (0\le r\le q),\\
 d_{xy}&=\min(q,\rho'(x,y)).
 \end{split}                                                       \tag{25a}
\]
Here \(s_y\) is the column slack and \(e_{yr}\) is the capacity already present in excess of the demand at time \(r\).

**Theorem 12.1 (round trips and filtered equality).** All \(e_{yr}\) are nonnegative. For any ordering of the active sites,
\[
 \sum_{y\in S}p_y\sum_{r=0}^{q-1}e_{yr}
 +\sum_{x<y\text{ in }S}p_xp_y(d_{xy}+d_{yx}-g)
       =\frac{q-1}{2}\sum_{y\in S}p_y s_y.                        \tag{25b}
\]
Both sums on the left consist of nonnegative terms. At game equality, for every distinct pair of active sites and every active target,
\[
 \rho'(x,y)+\rho'(y,x)=g,\qquad
       p\{x:\rho'(x,y)=r\}=\frac{1-p_y}{q}\quad(1\le r\le q).
                                                                    \tag{25c}
\]
The maximizing law is \(p\) itself. In A the active subgraph is regular in both directions, and no route through the complement shortens any distance between active sites. In B every embedding at an active target is an isomorphism of filtered spaces, simultaneously at every scale.

In particular the following test for equality uses no inverse. In A require \(k_y=0\) at all active targets. In B require that every active target use the full history count \(N_l\) at time \(q\) at every scale. In either case require in addition just \(q\,p(O(x))\ge1\) at every omitted row, using the average in B. These conditions are necessary and sufficient.

*Proof.* For A the diagonal and the observations with \(0\le h<r\) give \(1+r|I(y)\cap S|\) independent forms. Their supports lie entirely in the reverse radius-\(r\) ball in \(D[S]\), by the path expansion. The dimension of that coordinate subspace proves the prefix bound for either choice of distance. For B it is (24) and linearity. For distinct sites, a round trip has length at least \(g\), and if one distance is truncated the other still contributes at least one. Thus the second sum is nonnegative. Summing the tail probabilities of the integer variable \(d_{xy}\) with \(x\) distributed according to \(p\) gives
\[
 \sum_x p_x d_{xy}
  =q(1-p_y)-\frac{q(q-1)}2 i_y-\sum_{r=0}^{q-1}e_{yr}
  =\frac g2(1-p_y)+\frac{q-1}2s_y-\sum_{r=0}^{q-1}e_{yr}.
                                                                    \tag{25d}
\]
Multiply by \(p_y\), sum and pair the two directions to obtain (25b).

At equality Lemma 1 forces active columns to bind for the average, hence at every individual scale by nonnegativity. In fact this binding alone suffices for the next argument. The time-\(q\) bound and \(s_y=0\) give full coverage within \(q\), with \(e_{yq}=0\). Positivity in (25b) forces all earlier excesses to vanish and every round trip to bind. Taking successive differences gives (25c). The distance-\(q\) sphere into \(y\) now coincides with its active **outgoing** neighbors, because the reverse distance is one. Hence \(M_{SS}p_S=\mathbf1\). For A the two distances in \(D\) are bounded above by the corresponding distances in \(D[S]\) and the sums agree, proving preservation separately. For B matching dimensions at every time make each injective map an isomorphism, and the active transpose equation uniquely determines the common scale law. In either case the only remaining row conditions for the candidate \(p\) are precisely the displayed omitted-row inequalities. This proves both directions. \(\square\)

## 6. A delayed exit on strong primes

### 6.1. Construction and the two certificates

Use \(g\) cyclic layers \(H_j=T_{d_j}\), \(0\le j\le q\). Let \(d_0=d\in\{1,2\}\) and \(d_j=1\) otherwise. Put \(m_j=qd_j+1\), \(a_j=0\) in local coordinates. The core \(C\) has all joins \(H_j\to H_{j+1}\) and no other crossings. Read layer subscripts modulo \(g\). Add \(t_1,\ldots,t_q\) using exactly the extra arcs in (26).
\[
 \begin{array}{ll}
 a_0\to t_1,\quad a_j\to t_j &(1\le j\le q),\\
 t_j\to t_{j+1},\quad t_j\to H_{j+1},\quad
                    t_j\to 1,2\text{ in }H_j &(1\le j<q),\\
 t_q\to H_0,\quad t_q\to H_1.&
 \end{array}                                                       \tag{26}
\]
An arrow to a layer means all its vertices. Denote the resulting graph by \(D_d\).

**Theorem 13.** For each cutoff both \(D_d\) are strong, prime, irregular in each degree sequence and nonnormal. Both pass B with equality. \(D_1\) passes A with equality. \(D_2\) has no feasible dual uniform on any nonempty subset and fails A. Both have unique optimal laws on both sides,
\[
                 p_x=w_x=1/(g m_j)\quad(x\in H_j),\qquad
                 p_{t_j}=w_{t_j}=0.                              \tag{27}
\]

*Proof of structure.* Strength follows from the core and the entrances and exits. Give \(t_j\) index \(j\). Apart from \(t_q\to H_1\) all advances are zero or one. A return of positive winding without this exception has length at least \(g\). A zero-winding return using \(t_j\) must go from \(a_j\) to \(t_j\) and through site 1 or 2 back to \(a_j\), costing at least \(2+g-2=g\). For a circuit using the exceptional exit, the remaining path from \(H_1\) to \(t_q\) needs at least \(q-1\) advances. If its length were at most \(q-1\), every step would advance. It could never enter the extra chain, since the only advancing core entrance is from \(H_0\), not reached in that time. This proves freeness.

A module is a set with constant incidence to each outside vertex in each direction. An interval \(I(m,b)\) with \(m\ge2b+1\) is prime. For a pair \(u,u+s\) in a module choose \(1\le s\le\lfloor m/2\rfloor\) by interchanging them. The vertex \(u-b\) hits \(u\) and misses \(u+s\), since \(b+s<m\). It is forced in. Then \(u-1\) equals it or distinguishes \(u\) from \(u-b\) by its outgoing arrows. Consecutive pairs force all preceding sites. Thus two members of one layer force that layer. A pair \(x\in H_i,y\in H_j\), \(j\ne i\), forces at least \(m_{i-1}-d_{i-1}\ge2\) members of \(H_{i-1}\), since all hit \(x\) and at most \(d_{i-1}\) hit \(y\) (count a member already inside as forced). A pair \(x\in H_i,t_j\) similarly forces at least \(m_{i-1}-1\) there. Two distinct extras are distinguished by \(a_j\) for one of their indices. Finally a full layer forces its uniquely distinguished extra target, \(t_1\) for layer zero and \(t_i\) for layer \(i>0\). The core-extra rule propagates around the layers and then includes all extras. This proves primality.

Each extra has indegree two, and each core vertex has indegree at least \(g+1\). Within a layer the tail \(a_i\) has one more exit than other core tails. The last extra has outdegree \(m_0+m_1>2\), so the diagonal entries of \(AA^\top\) and \(A^\top A\) differ there.

*Proof of the value.* With (27), every core row and column scores \((1+qd_j)/(gm_j)+q/g=1\). An extra column receives at most \(2q/g^2<1\). For \(j<q\) an extra row earns \(q/g+2q/g^2>1\), and the last earns \(2q/g>1\). This proves the value and both uniqueness assertions by Lemma 1. In particular for \(d=2\) no uniform subset dual can work.

*Proof for A.* Its active set is precisely \(C\). For \(d=1\) and \(y\in H_j\), take the \(q\) sites encountered going backwards from the immediate predecessor, and for each of the \(g\) incoming sites in \(H_{j-1}\) take the reverse chain through \(H_{j-1},\ldots,H_{j-q}\) at the same local site. These chains have \(q\) vertices apiece, are disjoint and omit \(y\). For an extra column the core entrances lie in different layers. In each take \(q\) successive sites backwards starting at its entrance. These leave unused sites. The specialization of Theorem 11 proves the assertion.

*Proof for B.* Every core vertex has at least \(g^q\) laps of length \(g\) by crossing only. We check carefully that extras are removed by (22). A \(g\)-lap is simple. For a given \(t_i\) at most one lap is stationary in index, via site 2. Without the exceptional exit, a nonstationary lap advances at each step. It must use \(a_0\to t_1\), follow the chain through \(t_k\) for some \(k\ge i\), and then return through the ordinary layers, giving at most \(g^{q-k}\) choices since \(a_0\) is fixed. With the exceptional exit a lap goes from \(H_1\) to \(t_q\) in \(q\) steps, with exactly one stationary step. It cannot reach \(H_0\) before entering the chain. It enters at \(a_j\to t_j\), \(j\le i\), and cannot exit before \(t_q\) because reentry would use a second stationary step. The \(j-1\) free earlier layers give \(g^{j-1}\) choices. Consequently
\[
 (A^g)_{t_i t_i}\le1+2\sum_{j=0}^{q-1}g^j
          =1+2(g^q-1)/(g-1)\le g^q.                              \tag{28}
\]
For strictness, the two sums actually run over \(k\ge i\) and \(j\le i\), respectively. They cannot both be full since \(q\ge2\). Thus (22) selects precisely \(C\).

Inside \(O(x)\cap C\) for \(x\in H_j\) the internal forward segment is acyclic and points into \(H_{j+1}\), which has a \(g\)-lap through every site by (12). There is no return to the segment. Thus \(F\) consists exactly of the crossing arcs. With \(P=\prod_j m_j\) we obtain
\[
                 r_{xl}=P^l/m_j\quad(x\in H_j),\qquad N_l=gP^l.   \tag{29}
\]
Indeed one lap has all layers except the initial one free, and each further lap adds one free choice in every layer.

For \(y\in H_j\) and \(1\le s\le q\) every site in the preceding \(s\) layers can reach \(y\) in at most \(s\) steps. In the same layer the \(s d_j\) preceding sites and \(y\) can do so. Thus in units of \(P^l\) the supply at time \(s\) is at least \(s+(1+s d_j)/m_j\), exactly the demand. Time zero binds as well. For an extra column each core entrance \(a_j\) can be reached within \(s-1\) steps by at least \(s\) sites of its own layer, including itself, and the two layers are disjoint. This meets all deadlines. The total unused count is positive by (27) and (29). This proves B. \(\square\)

**Independence and strictness.** Conversely \(T_3\) passes A and fails B for every cutoff. All its vertices are active for A. At \(y\) use the reverse chains \(y-b-3h\), \(b=1,2,3,\ 0\le h<q\). The first diagonal birth for B has multiplicity \(\binom{g+1}{2}<g^q\) by (12). For examples of strict value with A, use \(I(3q+2,3)\) and the same chains, leaving an unused coordinate. For strict B take two disjoint copies of the core with all \(d_j=1\). Each copy meets its deadlines as above and leaves the other copy unused. All these assertions concern fixed tests, with no optimization over supports.

**Proposition 13.1 (mutual separation within strong primes).** There is also a strong prime irregular nonnormal family passing A and failing B, with value one and the same failures of earlier tests as in Theorem 14.

*Proof.* In (26) use \(d_j=b=q+2\) at **all** layers, so \(m_j=m=g^2\), and replace local targets \(1,2\) by \(1,\ldots,b+1\). Call this graph \(D_*\). The shortest possible internal path from any of these sites to 0 has length at least \(q-1\), since \(m-(b+1)=(q-1)b\). The zero-winding argument therefore still excludes a short circuit. The advancing and exceptional cases, the proof of primality and the degree comparisons in Theorem 13 use only the unchanged entrances, adjacent joins and the interval inequalities. They apply verbatim. The masses in (27) give surplus on \(t_j\) for \(j<q\) since \(q(b+1)>m\). The last row and all extra columns retain strict slack in the appropriate direction. The optimal dual is again unique.

For A at an internal site \(y\) take the disjoint reverse lists \(y-s-hb\) in its layer for \(1\le s\le b,\ 0\le h<q\). These read all local sites but \(y\). Add the same-site chains across preceding layers as in Theorem 13. At an extra target take one reverse unit-step chain per core entrance as before. Thus A passes. But \(t_q\) has at least \(m^{q-1}=g^{2(q-1)}\ge g^q\) exceptional laps via arbitrary sites in \(H_1,\ldots,H_{q-1}\), then \(a_q\to t_q\). It survives the first mask of B. Any successful B certificate gives strictly positive dual weight to every survivor, impossible here. Finally the proof below uses only (27) with strict extra rows, full interval layers, the chain of entrances and the last exceptional exit. All these properties hold on \(D_*\). Together with \(D_2\) this proves the two directions within the stated class. \(\square\)

### 6.2. Failure of the earlier hypotheses

**Theorem 14.** Each of \(D_1,D_2,D_*\) fails Pillar 24, Theorem 4, including its fractional condition (12) with *any* library of proper strong regions satisfying the stated internal bounds. It fails Pillar 32, Theorem 7 at all stochastic ranks, including the optional ordered labels. It fails Pillar 62, Theorems 10 and 11, including the strengthened joint rank condition.

*Proof for critical regions.* For a set \(R\) use \(E(R)=O(R)\setminus R\), where \(O(R)\) is the union of successor sets. Write \(B_i(R)\) for the forward ball of radius \(i\). The fractional hypothesis gives a nonempty family of nonempty proper strong regions, each with internal value at most one. From each \(R\) one chooses a distribution in each slot \(0\le i<q\) over members \(H\subseteq B_i(R)\) such that
\[
           \sum_i\Pr[z\in E(H_i)]\le[z\notin R]\quad(z\in V).      \tag{30}
\]
Here \(H_i\) in the probability denotes a random region just in this formula. Slot zero must be \(R\), since any proper nonempty subset has an exit into \(R\) by strength. Slot one must have all its exits outside \(B_1(R)=R\cup E(R)\).

Maximize \(a=w(R)\) over the family using (27). For every region \(H\) an internal dual gives \(1\le w(H)+q w(E(H))\), by the full row bounds. Sum over slots from a maximizer and apply (30). The result is squeezed between \(q\) and \(q a+q(1-a)=q\). Thus every positively selected region is a maximizer, and every maximizer, by its own slot zero, satisfies
\[
                         a+q w(E(R))=1.                           \tag{31}
\]
If \(a=0\) each region is an extra singleton by acyclicity on the extras, contradicting its strict row score. If \(a=1\), \(R\) includes the core and \(B_1(R)=V\) by the entrances. Slot one would be a proper region without exits, impossible in a strong graph.

For \(0<a<1\) average the full rows on \(R\) by an internal dual. Equality in (31) implies that this dual gives extras zero mass, binds on every column of \(S_R=R\cap C\), and every tail in its support hits every point of \(E(R)\cap C\). The transpose equations on \(S_R\) and the congruence of Lemma 1 show that the support is all of \(S_R\). Each such tail has internal score \(a\). In particular the core exterior is nonempty, and is exactly the set of core exits of *each* core tail in \(R\).

A common exterior point in \(H_j\) confines \(S_R\) to \(H_{j-1}\cup H_j\). If both are met, tails in \(H_j\) hit \(H_{j+1}\) outside \(R\), impossible for tails in \(H_{j-1}\). Thus \(S_R\) is in one layer. If it has more than one site, each of its sites must have an internal successor there, since its own weight is less than \(a\). Consecutive cyclic gaps in this set are then at most the layer step bound \(d_j\) (renaming the layer \(j\)). A gap of size \(s>1\) leaves the first skipped site hit by the preceding member and missed by the next, since \(m_j-s+1>d_j\). This contradicts the exterior property. Hence \(S_R\) is a singleton or a full layer.

For a singleton \(x\in H_j\), the core part of \(B_1(R)\) is exactly \(\{x\}\cup O_C(x)\) by the exterior property. It consists of an initial segment in \(H_j\) and the entire next layer. A slot-one maximizer has a core member, and must contain every successor of that member within this ball. It therefore contains the entire next layer by strength there. This has mass \(1/g>a\). We have proved that every maximal core part is a full layer. From layer \(j\) the core exterior is precisely \(H_{j+1}\), and slot one must have that next layer as core part, since the previous one has exits to it.

Iterate slot one to start at a maximizer \(R_0\) on \(H_0\), then choose successive maximizers \(R_1,\ldots,R_q\) on the indicated layers. The vertex \(t_1\) cannot lie in \(R_0\) since it hits \(H_2\). It is in \(B_1(R_0)\) and receives from \(a_1\in R_1\), forcing \(t_1\in R_1\). If \(t_j\in R_j\) with \(j<q\), its next extra successor is in \(B_1(R_j)\) and receives from \(a_{j+1}\in R_{j+1}\). Hence \(t_q\in R_q\). But it hits \(H_1\), whereas the only permitted exterior core layer there is \(H_0\). This contradiction excludes (30), and hence also the terminal-component version, whose slot exits are confined to successive disjoint shells.

*Proof for flat positive transport.* Recall the required cyclic list of nonempty proper sets \(B_i\) with complete joins \(B_i\to B_{i+1}\) and feasible internal duals. For \(x\in B_i,y\in B_{i+1}\) an exit \(x\to z\) outside both sets is forbidden if its ordered label exceeds that of \(x\to y\), or ties it with \(y\) having a neutral exit and the new simplex image in the relative interior of the old one. Along a path of length 2 through \(q\) with a shortcut, the label and the strictly positive column-stochastic matrix of the shortcut equal the respective products. Thus such a shortcut beginning through \(y\) forces \(z\) into the two sets. Indeed suffix labels are weakly positive in a left ordered group, so equality makes each neutral. The positive suffix matrix takes the simplex into positive combinations of all columns of the first matrix. These lie in its relative interior, since a supporting linear functional maximized there must be maximized on every column. For a triangle, \(z\) cannot be in \(B_i\) by the digon with \(y\). Consequently the entire reachable set of \(y\) in \(O(x)\) belongs to \(B_{i+1}\).

We include the averaging argument to justify using the list even when sets overlap. Write \(E_i=E(B_i)\). The \(q\) successive exterior sets beginning at \(i\) miss \(B_i\) by the cutoff and complete joins. If \(z\in E_i\cap E_{i+j}\), \(1\le j<q\), follow joins from a witnessing tail in \(B_i\) to one in \(B_{i+j}\), then to \(z\). The shortcut forces \(z\in B_{i+1}\) since \(z\notin B_i\). This contradicts the exterior definition for \(j=1\) and closes a short walk for \(j>1\). Thus the exterior sets in each window are disjoint. Summing their indicators around the list shows that the average of the internal duals is feasible, since each contributes column loads bounded by \(\mathbf1_{B_i}+q\mathbf1_{E_i}\). By (27) every set must meet the core.

Take \(x\in B_i\cap H_j\) and a core \(y\in B_{i+1}\). It is either an internal successor or in \(H_{j+1}\). In either case it reaches all of \(H_{j+1}\) within \(O(x)\). Triangle forcing includes that full layer in \(B_{i+1}\). Iterating gives consecutive sets containing \(H_0,H_1\). Now \(a_0\to a_1\to t_1\) and \(a_0\to t_1\) force \(t_1\) into the second set, while the rest of \(H_0\) misses it. This violates completeness.

*Proof for coherent displacement and image ranks.* The first test requires a nonnegative top cycle positive on every top cell, with all vertices represented among cell tails. Evaluate its cochain inequality on this cycle. Coboundaries vanish, and the normalized average of tail counts gives a feasible dual positive everywhere. For the second test each contributing subspace \(U_x\) is nonzero. Extend a basis of each \(U_x\) in turn to a labeled basis of the sum, using vectors from the subspaces. For any such basis the number of labels from \(J\) is at most \(\dim\sum_{x\in J}U_x\). Count the incoming labels \(q-1\) times and the union with the diagonal once. Either rank inequality therefore makes each normalized basis law feasible. Averaging the bases started at the different \(x\) gives a positive dual. Such a dual is impossible by the strict extra rows in (27). \(\square\)

The comparisons are with the indicated sufficient conditions. In particular the arithmetic exclusion over all induced graphs in Pillar 24 is a separate question. These examples do not separate a sufficient test from a criterion equivalent to the game on its entire domain.


## 7. Blindness and the missing stop sign

### 7.1. One invisible direction

Use \(g\) cyclic pairs \(L_i=\{a_i,b_i\}\). Between successive pairs take every forward arrow except \(b_i\to b_{i+1}\), restoring that arrow for indices in a nonempty independent set \(R\) of the undirected \(g\)-cycle. Inside each pair take \(b_i\to a_i\), reversing this exactly on \(S\subseteq R\). Denote the graph by \(G_S\), suppressing \(R\). The pair for the main assertion uses \(R=\{0\}\), \(S=\varnothing\) or \(\{0\}\).

**Theorem 15 (joint blindness).** All \(G_S\) are strong prime cutoff graphs. For fixed \(R\) the following three collections agree.

1. The embedded unoriented metric complex and the abstract flag complex with its vertex labels, forgetting the order inside a flag.
2. The entire \(SS\), oriented \(CC\), and microstalk Betti profiles in every geometric chamber for the constant line on that metric complex.
3. The labeled positive diagonal arrival bars, the two arrival bars as an unordered multiset for each labeled unordered pair, and hence the complete multiset of arrival delays and their translation energies.

Yet \(v_q(G_S)=1\) exactly when \(S=\varnothing\). For \(R=\{0\}\) the two graphs are neither isomorphic nor opposite, and
\[
 v_q(G_{\{0\}})=\left(1+\frac{t}{g}\right)^{-1},\qquad
 \beta=1-\frac q{1-(-q)^g},\qquad t=\frac1{qg\beta}.               \tag{32}
\]

*Proof of structure and data.* Every crossing advances one and the stationary pairs are acyclic. The \(a\)-rim and the complete incidence with adjacent \(a\)'s give strength. A module meeting one layer twice forces another layer by the preceding missing \(b\)-crossing or the following missing one, at least one of which exists by independence of \(R\). If indices \(i,j\) are touched with \(j\notin\{i-1,i\}\), then \(a_{i-1}\) hits every point of \(L_i\) and misses \(L_j\), so is forced in. With exactly two touched layers one can choose such an \(i\), forcing a third. With three or more the rule forces all indices and all the \(a\)'s. Each remaining \(b_j\) has different incidence with \(a_{j-1}\) and \(a_{j+1}\), so is forced in. This proves primality.

An unordered clique is a flag precisely when its tournament has no directed triangle. Indeed a two-step chain then implies the shortcut and the order is transitive. At a reversed edge each common neighbor is a common predecessor or a common successor of its endpoints, so no triangle changes cyclicity. The metric embedding itself is identical. Theorem 2 proves item 2 in the same covector coordinates, without any relabeling of chambers. Theorem 4.1 gives the corresponding equality for the constant line on the filled complex as well. Even the nonconstant sheaf \(\bigoplus_y T_y\) of §4 has the same characteristic cycle across the family, since its vertex and edge stalks all have dimension one. Its singular support is more sensitive, as shown below.

Every site lies on a \(g\)-lap using \(a\)'s elsewhere. Across layers of cyclic advance \(j\ge2\) the distance is \(j\) via intermediate \(a\)'s. At advance one it is one except at a missing crossing, where \(b_i\to a_i\to b_{i+1}\) realizes two since \(i\notin R\). Within a pair the two distances are 1 and \(g\), since the reverse must leave and return. Thus item 3 holds by (11). The ordered kernel can distinguish the flipped pair. The statement leaves the other history multiplicities unrestricted.

*Proof of the split.* Denote the sink and source of each internal pair by \(s_i,u_i\). Every \(s_i\) hits the entire next pair by \(S\subseteq R\). The average of its rows on a probability \(w\) is \((q+\sum_i w_{s_i})/g\le1\). Equality requires all mass on the sinks, and writing \(l_i=w(L_i)\) forces \(l_i+q l_{i+1}=1\) for every \(i\). This invertible system gives \(l_i=1/g\). When \(S\) is empty each source sees both its own sink and the next one and scores \(2q/g>1\). At \(i\in S\) the preceding source \(b_{i-1}\) misses the new sink \(b_i\), so earns only \(q/g<1\). Compactness gives strict inequality. With the single restored crossing the unflipped graph has a vertex of degree pair (out,in) equal to \((3,1)\), namely \(b_0\). In the flipped graph only \(a_0\) has outdegree three, and it has indegree two. Both graphs have minimum outdegree two and a vertex of indegree one, excluding opposition.

*Exact strict value.* Minimize total mass subject to \(w\ge0,Mw\ge\mathbf1\). The reciprocal of the minimum is the game value by scaling. Let \(l_i=w(L_i)\), \(z_i=w_{u_i}\), and let \(h_i\ge0\) be sink surplus. With \((Pl)_i=l_{i+1}\),
\[
 C=(I+qP)^{-1}=\frac{\sum_{j=0}^{g-1}(-qP)^j}{1-(-q)^g},\quad
 l=g^{-1}\mathbf1+C(z+h),\qquad
 \sum_i l_i=1+\frac1g\sum_i(z_i+h_i).                            \tag{33}
\]
The problematic source \(b_{g-1}\) requires \(q l_{g-1}-(q-1)z_{g-1}+q z_0\ge1\). Therefore
\[
       \frac1{qg}\le(C(z+h))_{g-1}+z_0
                        \le\beta\sum_i(z_i+h_i).                  \tag{34}
\]
In fact \(|C_{ij}|\le q^{g-1}/(q^g-1)\le4/7\), and \(\beta\ge1-q/(q^g-1)\ge5/7\) is the coefficient of \(z_0\). Only that coordinate attains the maximum. Set \(z_0=t\) and all other \(z,h\) to zero. Then all \(l_i>0\) and \(l_0>t\), since \(|C_{00}|\le1/7\) and \(8t/7\le8/(5qg)<1/g\). The problematic source binds. Every other source hits its own sink and the entire positive part of the next layer, so dominates its sink's score. Thus (34) is tight, proving (32) and primal uniqueness after normalization.

There is a short independent dual witness. In unnormalized units put \(r=g-1\), \(p_{u_r}=t\), \(p_{s_i}=A_i=1/g-qt C_{ri}\), all other masses zero. Each \(A_i>0\) since \(qt=1/(g\beta)\) and \(|C_{ri}|<\beta\). The sink columns have load \(A_i+qA_{i-1}+qt[i=r]=1\) by (33). Relative to the corresponding sink, the source column changes the load by \(-A_i-(q-1)t[i=r]+qt[i=0]\), nonpositive since \(A_0=qt\). The mass is \(1+t/g\), using the row sum \(1/g\) of \(C\). This proves the matching upper bound. \(\square\)

### 7.2. Recovery and a sharp query statement

**Theorem 16 (signed stops).** With the labeled metric skeleton given, use the sheaf \(\mathcal T=\bigoplus_y T_y\) of §4. On each edge choose one endpoint by any fixed rule and retain just the bit recording absence of \(SS(\mathcal T)\) in the chamber with that ray alone negative. These bits recover the exact weighted value. No prescribed endpoint-pair coordinate can be universally dropped, even in the presence of all the unsigned data in Theorem 15. On the family with \(|R|=\lfloor g/2\rfloor\) and all other directions supplied, the worst-case number of individual internal sign queries for equality is exactly \(|R|\).

*Proof.* The single-ray restriction is the identity at a head and zero at a tail. Its fiber vanishes precisely at the head. Thus the bits orient every edge. For an entirely rational algorithm enumerate the vertices of the polytope \(w\in\Delta,\ 0\le c\le q,\ Mw\ge c\mathbf1\) and maximize \(c\). A linear maximum occurs at a vertex, since any maximizing point with a free tangent direction can move along that direction to a further active constraint while preserving the objective. Iteration terminates at full rank, where rational elimination applies. Conversely the single-flip pair differs in just one sign and may be relabeled onto any specified pair. For the last assertion alternate indices around the circle, leaving a final gap if necessary. On the empty-flip input an unqueried allowed bit could be reversed with no change in any observed answer, but Theorem 15 changes equality. Reading them all suffices. This minimality concerns individual stop signs and deterministic queries. It places no restriction on arbitrary encodings of a scalar. \(\square\)

## 8. Verification and scope

The [standalone verifier](verify_astra_datg72.py) uses integer arithmetic and rational linear algebra. Sections 1–7 carry the unbounded quantifiers. The following are finite checks, with all indicated parameter ranges inclusive.

| Computation | Range or number of checks |
|---|---|
| Interval histories by walk recurrence and bounded compositions | \(2\le q\le9,\ 1\le d\le5,\ 1\le m\le2g\) |
| Metric Morse fibers and filled flag conormal chambers | 2,307 fibers and 28,666 chambers, including signed differential squares and closed-simplex inversion |
| Translation maps over the two-element field | 225 ordered bar pairs, enumerating the two arrows and their composites |
| Window Serre pairing, braid action on classes, cyclic trace | \(2\le q\le6\), including 20 braid identities and 100 cover traces |
| \(D_1,D_2\) and \(D_*\) | \(2\le q\le6\) for the first two, \(2\le q\le4\) for the larger family |
| Observation specializations, filtered deadlines and round-trip identities | 380 ranks, 9,358 deadlines and 29 identities, including nonsaturated cases |
| Prime and region obstructions | 32,370 pair closures over both graph constructions and 653 pruned candidate regions |
| Unordered arrivals and exact strict flip values | 106 profiles and eight paired primal and dual evaluations, \(2\le q\le9\) |

For primality the code closes each pair under every outside vertex distinguishing a member from a fixed anchor. If no new vertex is forced the set is a module, so reaching the full set for every pair proves primality on that input. For the region obstruction the code allows even disconnected extra subsets on each possible maximal core part from Theorem 14. It repeatedly removes candidates without an equal-mass slot-one successor whose exits miss the whole ball. The relaxed lists empty. For observation ranks a successful specialization witnesses a nonzero generic minor. The filtered test recomputes both birth masks from the graph and counts returns at every required scale. For the strict split the code verifies both strategies against the original adjacency matrix. Negative controls check the difference between a numerical bound and propagation at the required times.

Run from the repository root with

```bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg72_directed_microlocal_sheaves_singular_support_fukaya_allq/verify_astra_datg72.py
```

The microlocal comparison uses a specific singular realization and specified sheaves. The obstruction in §4 is in the stopped square-zero gluing. The shift metric is the positive-time translation metric, and the blindness statement deliberately retains unordered arrival pairs. Keeping the ordered unit-time kernel already reveals the arcs. The two weighted criteria supply sufficient hypotheses for each cutoff and sharp equality laws on their domains. We have no proof that all cutoff graphs admit either certificate, or that all remaining graphs satisfy weighted CH.

