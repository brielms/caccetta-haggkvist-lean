# Directed horns, coherent composition and the weighted girth game

**Directed Algebraic & Topological Graph Theory · Pillar 62**  
**For every integer \(q\ge 2\)**

## Abstract

A transitive flag records an existing composition. An inner horn asks for one. Keeping the two separate gives a finite obstruction calculus and a generally infinite category of coherent paths. We compute the latter under arbitrary substitution by decorating the interior positions of a cubical path. At a compulsory intermediate stop the entire classifying space of the substituted graph occurs. For a cyclic tower this gives products of wedges of spheres of explicitly determined multiplicities. Truncating before completion can already create a sphere of dimension \(q-1\) inside one mapping space of an interval.

Two sufficient conditions for weighted Caccetta–Häggkvist use positive-dimensional mapping spaces. One uses cohomology classes with nonnegative representatives after displacement. The other uses the ranks of the images of local composition spaces in a common homology group. We determine the equality laws and exhibit strong prime families on which the uniform dual fails, positive ordered functors and prefix cancellation fail, and the recursive positive stochastic test fails in every rank. In one family even replacing the second homology calculation by the zeroth or first gives an incorrect proposed dual.

Finally, two strong graphs have equivalent coherent categories relative to all objects and identical total Segal defects in every degree. They have a mapping component with fundamental group \(\mathbb Z\), yet their values lie on different sides of the equality test. A coordinatewise minimal marking recovers the game.

## 1. The two nerves and the game

Write \(g=q+1\). All graphs are finite, simple, nonempty and have no positive closed directed walk of length at most \(q\). In particular there are no antiparallel pairs. We use weak graph maps, allowing an arc to become a wait. A walk without waits will be called strict, even when it revisits a vertex. Write \(A_{xy}=[x\to y]\), \(R=I+A\), \(O(x)=\{y:x\to y\}\), \(I(y)=\{x:x\to y\}\), and \(n=|V|\). Our conventions are
\[
 M=I+qA,\qquad
 v_q(D)=\max_{w\in\Delta_V}\min_x(Mw)_x
       =\min_{p\in\Delta_V}\max_y(M^\top p)_y .                 \tag{1}
\]
Here \(\Delta_V\) is the probability simplex. For the minimax equality, the convex hull of the columns of \(M\) misses the open orthant above its largest attainable minimum. A separating functional is nonnegative by unboundedness of that orthant and can be normalized to sum one. It gives the reverse inequality to weak duality. Thus a probability \(p\) with \(M^\top p\le\mathbf1\) proves the weighted bound for every law. The uniform column law then gives \(n\ge1+q\delta^+\), the literal bound.

Use the following presentations and their completions.
\[
 F(D)_k=\{(x_0,\ldots,x_k):R_{x_a x_b}=1\text{ for all }a<b\},
 \qquad F_q(D)=\operatorname{sk}_q F(D),\qquad
 N(D)=\mathcal J F(D),\quad N_q(D)=\mathcal J F_q(D).           \tag{2}
\]
Deletion and repetition define the simplicial operators. Repeated vertices form a contiguous run by orientation. Nondegenerate simplices are exactly ordered transitive cliques, with at most \(q+1\) vertices in \(F_q\). Every spine of such a truncated simplex has length at most \(q\) after compression. The full version is the flag nerve on the category of \(q\)-free graphs. We compute both, specifying when truncation affects a formula. The notation \(\mathcal J\) means categorical fibrant replacement, modeled explicitly in §3. We call \(F,F_q\) the raw nerves. In particular a count of failed horns refers to a presentation. All inner horns lift after completion.

The [Pillar 20 category, §1.2](../astra_datg20_directed_homotopy_dspaces_fundamental_cat_allq/report.md) imposes all parallel two-step relations and all shortcuts through length \(q\). Our homotopy category imposes the triangle relations. The two agree in some of the computations below. This distinction also fixes the comparison with [Pillar 32, §6](../astra_datg32_derived_directed_sheaves_and_categorified_allq/report.md). We use the operation of [Pillar 15, §1](../astra_datg15_operadic_substitution_and_grand_allq_unification/report.md), in which a base arc gives a complete join between its two fibers. A short return in a substitution either stays in one fiber or compresses to a short return in the base. This proves closure, including for the auxiliary graphs used below.

## 2. Horns before completion

Recall that \(\Delta^k\) represents an ordered \(k\)-simplex. The horn \(\Lambda^i_k\) is the union of its codimension-one faces except the one deleting vertex \(i\). A lifting square prescribes this partial simplex upstairs and a compatible whole simplex downstairs. A filler is a whole simplex upstairs over the prescribed one. For the map to a point this is the usual horn problem. Inner horns have \(0<i<k\). A quasicategory fills all inner horns. Left fibrations lift for \(0\le i<k\), right fibrations for \(0<i\le k\), and Kan fibrations for all indices. A simplicial set is \(m\)-coskeletal if for \(k>m\) every compatible specification of the faces through dimension \(m\) of \(\Delta^k\) extends uniquely. These conventions include all degenerate tests.

### Theorem 1. Lifting, including relative lifting

For \(f:D\to E\) put \(S_{ab}=R^E_{f(a)f(b)}\), with \(R=R^D\). On full flag nerves the numbers of unsolvable lifting squares in degree two, indexed by the missing face \(0,1,2\), are
\[
\begin{aligned}
 h_0(f)&=\sum_{abc}R_{ab}R_{ac} S_{bc}(1-R_{bc}),\\
 h_1(f)&=\sum_{abc}R_{ab}R_{bc} S_{ac}(1-R_{ac}),\\
 h_2(f)&=\sum_{abc}R_{ac}R_{bc} S_{ab}(1-R_{ab}).
\end{aligned}                                                     \tag{3}
\]
There are no higher failures. For \(F_q\) use the same formulas, and add in dimension \(q+1\), for **each** horn index, one failure per strict \((q+1)\)-simplex of \(F(D)\) whose image is degenerate. There are no others. Each solvable square in dimensions at least two has a unique solution.

For either presentation the inner fibration test is vanishing of all inner counts. The left fibration test adds \(h_0=0\) and surjectivity of each map of closed out-sets. The right test adds \(h_2=0\) and surjectivity on closed in-sets. The Kan test requires both. Equivalently for the left test, in addition to inner lifting require bijections on closed out-sets, and dually on the right.

**Proof.** A two-horn specifies the three vertices and two of the pair tests. The third test must hold downstairs, giving (3). In dimensions at least three every edge lies on an included face. Thus the ordered tuple is forced and gives a full flag. For the truncation a missing filler requires more than \(q+1\) distinct vertices. In dimension \(q+1\) this is exactly the configuration stated, since a simplex downstairs is required. In higher dimensions either every deletion still leaves too many distinct vertices, or there is a repetition and deleting either of two identical entries preserves the excess. At least one such face is included. This rules out the horn itself.

In degree one the left horns prescribe the source and the right horns the target. If two lifts from a source have the same target downstairs, the two orders in the zero-horn test force both directions between their endpoints upstairs. Orientation gives uniqueness. Conversely lift the missing edge starting at the first head, use inner lifting on the two-step walk and apply uniqueness from the original source. Reverse the arrows for the other assertion. The extra cutoff counts are independent of horn index. \(\square\)

For absolute tests set every \(S_{ab}=1\). Write \(t_2\) for the number of strict transitive triangles. At a source with \(u\) strict exits, the missing ordered pairs in the closed out-set number \((u+1)^2-(u+1)-u\) less the arrows among its strict exits. Summing and reversing gives
\[
 h_0=\sum_x |O(x)|^2-t_2,\qquad h_2=\sum_y |I(y)|^2-t_2,\qquad
 h_1=\sum_x |I(x)|\,|O(x)|-t_2 .                                 \tag{4}
\]
The last formula uses the absence of digons. Every arc contributes an outer failure by using the source twice or the target twice in the appropriate positions.

### Corollary 2. Strictness and coskeleta

The full nerve is a quasicategory exactly for transitive \(D\), then the ordinary nerve of the poset \(R\). For \(F_q\) also require that this poset have no chain of \(q+2\) vertices. In both statements this is equivalent to being a category nerve and to being an \(m\)-coskeletal quasicategory for any fixed \(m\ge1\). For \(m=0\) only the singleton qualifies. Either absolute left or right lifting, hence also the Kan property, is equivalent to having no arcs.

**Proof.** Apply (3) to the point. Comparability in both directions implies equality. A poset chain has unique composites, and its nerve is determined by its vertices and all edges. This is precisely \(1\)-coskeletality, hence also \(m\)-coskeletality for \(m\ge1\). A \(0\)-coskeleton has every ordered edge. The outer assertion follows from (4) or the repeated-vertex witnesses. \(\square\)

Even without inner lifting \(F\) is \(1\)-coskeletal. If truncation removed any simplex, \(F_q\) is \((q+1)\)-coskeletal by the deletion argument, and fails \(m\)-coskeletality for \(m\le q\) on the boundary data of a removed \((q+1)\)-simplex.

### Theorem 3. Exact Segal defects

Let \(T_j(x,y)\) count strict \(j\)-simplices with endpoints \(x,y\), taking \(T_0=I\). It is given for \(j>0\) by summing \(\prod_{a<b}A_{x_a x_b}\) over the interior entries. Set \(T_j=0\) above the cutoff when truncating. In degree \(k\ge1\) the endpoint matrices for missing strict and weak spines are respectively
\[
 D_k=A^k-T_k,\qquad
 \widehat D_k=R^k-\sum_{j=0}^k {k\choose j} T_j
             =\sum_{j=0}^k {k\choose j}D_j.                      \tag{5}
\]
In particular \(D_2(x,y)=(A^2)_{xy}(1-A_{xy})\). For a specified strict spine the missing long-edge tests are exactly the pairs \(a+1<b\) with \(A_{x_a x_b}=0\), plus the dimension test in the truncated case.

**Proof.** The discrete Segal map remembers successive edges. It is injective. A flag with \(j\) strict steps has \({k\choose j}\) paddings, and deleting waits recovers it. This gives both subtractions. For degree two there are no closed strict spines with coincident endpoints. \(\square\)

For a substitution \(X=B[H_i]\), the diagonal blocks of \(A_X\) are \(A_i\) and its other blocks are \(A^B_{ij}\mathbf1\mathbf1^\top\). For \(T_k^X(x,y)\), sum over every strict base flag \(i_0,\ldots,i_l\) between the endpoint blocks, including \(l=0\), and all \(a_0+\cdots+a_l=k-l\), \(a_j\ge0\). The summand for \(l>0\) is
\[
 (T^{i_0}_{a_0}\mathbf1)_x
 \prod_{0<j<l}(\mathbf1^\top T^{i_j}_{a_j}\mathbf1)
 (\mathbf1^\top T^{i_l}_{a_l})_y .                                \tag{6}
\]
For \(l=0\) use the internal entry. Indeed indices in a flag occur in consecutive blocks by orientation, and every such expansion is possible. Apply the cutoff to total dimension. Equations (3)–(6) are finite substitution laws, including all degrees of the Segal defect.


## 3. A cubical calculus for the completed categories

We specify the standard comparison results used here. Coherent realization followed by Kan replacement of the enriched Hom objects and coherent nerve presents categorical fibrant replacement. The realized Hom objects compute the derived mapping spaces. We use the coherent realization–nerve comparison of [Lurie, *Higher Topos Theory*, §§1.1–1.2 and 2.2](https://arxiv.org/abs/math/0608040), with the [necklace description](https://arxiv.org/abs/0910.0814) and [mapping-space comparison](https://arxiv.org/abs/0911.0469) of Dugger and Spivak. For the Segal model we use [Rezk, §§5–7](https://arxiv.org/abs/math/9811037) and [Joyal–Tierney](https://arxiv.org/abs/math/0607820). These are foundational comparison theorems. The concrete complexes, reductions and game arguments below are proved directly.

### Proposition 4. Coherent words

For \(K=F\) or \(F_q\) let \(\mathcal C_K(x,y)\) have a point for the identity if \(x=y\) and the following cells. Take a strict word \(x=x_0\to\cdots\to x_a=y\), mark the endpoints and any subset of internal positions, and require the closed segment between consecutive marks to be a simplex of \(K\). Attach a cube with one coordinate for every unmarked position. With marked weights equal to one, the faces are
\[
         t_j=0:\ \text{delete position }j,\qquad
         t_j=1:\ \text{mark position }j .                          \tag{7}
\]
Composition inserts a marked seam. This topological category computes the mapping spaces and their composition. The homotopy category is the path category modulo just \(xy\,yz=xz\) on triangles, for both cutoffs.

**Proof.** In coherent realization of a simplex the Hom from \(i\) to \(j>i\) is the nerve of subsets of \([i,j]\) containing both ends, ordered by inclusion. This is the standard triangulation of the cube on its internal positions. Composition is union and omitting a vertex inserts zero. Form the colimit over simplices in enriched categories. A composite is a string of simplex pieces, with the end of each piece identified with the start of the next. Its coordinates are precisely (7). Degenerate pieces reduce to their images by merging repeated positions by maximum, as follows from direct image of subsets. Thus nondegenerate pieces and the two indicated face identifications suffice. Conversely restriction to a face and splitting at a coordinate one are exactly the simplex inclusions and composition relations in this colimit. This proves the cell description, including its topology with the weak CW convention. Use compactly generated products throughout. Taking singular complexes gives Kan Hom objects and the comparison above applies. Zero-cells are words and one-cells change exactly a triangle in context. Higher cells do not change components. \(\square\)

No positive word is equivalent to an empty word. The identity is isolated. Hence the only equivalences are identities up to contractible choice. In particular the completion is an \(\infty\)-groupoid exactly for the edgeless graph. It is equivalent to an ordinary category precisely when every component of every complex (7) is weakly contractible. Indeed the component projection is then fully faithful and essentially surjective, and the converse follows from discreteness of ordinary Hom spaces. An explicit complete Segal model, up to Reedy fibrant replacement, is
\[
 \mathcal W_k=\coprod_{x_0,\ldots,x_k}
       \prod_{j=1}^k\operatorname{Sing}\mathcal C_K(x_{j-1},x_j). \tag{8}
\]
A Segal space is a Reedy fibrant simplicial space whose restriction to the string of \(k\) successive edges is a weak equivalence to the corresponding iterated homotopy fiber product of the arrow space over the object space. Completeness asks that the degeneracy from objects to the subspace of equivalences be a weak equivalence. In (8) the spine product is exact over the discrete object space. The equivalence subspace is precisely the identity copy, proving completeness after levelwise equivalent fibrant replacement. Thus all **derived** Segal defects vanish. Realizing (8) gives the classifying space \(B\mathcal C_K\simeq |K|\). Indeed groupoid completion of a simplicial presentation is its space realization, since mapping into every Kan complex inverts all edges and computes the ordinary derived mapping space of simplicial sets. Equivalently apply this universal property to the coherent realization comparison. The homology of \(\mathcal C_K(x,y)\) measures a different question from homology of this realization.

### Theorem 5. Decorated paths under substitution

Here is a formula that uses only data at the inputs of the operation. Work first without truncation and set \(L_i=|F(H_i)|\). The part without a crossing is the internal mapping complex when both endpoints are in the same fiber. For all other parts take (7) on the base, with at least one arc, and put a factor \(L_i\) at **every internal occurrence** of \(i\), marked or unmarked. The zero-face forgets that factor and the one-face keeps it. The resulting space is weakly equivalent to the external mapping space.

In particular its components are calculated by the following rule. Label the intermediate stops of a strict base walk by weak components of the respective fibers. Insert or remove any intermediate stop of a base triangle with any allowed label, retaining all other labels. Take the quotient by these moves. For composition at a new internal stop insert the weak component of the actual seam vertex. An internal path touching an external one has no further effect. This gives the external part of the homotopy category, including returns.

For a strict composition model, and for **either** cutoff, keep a finite word of nonempty fiber words over a strict base walk. In the expanded word mark and vary positions as in (7). Each segment between marks must compress to a base flag, and each of its block fragments must be an internal flag. For \(F_q\) impose in addition that the **sum of fragment vertex counts minus one** be at most \(q\) on each segment. Use deletion of a vanishing position and seam insertion as in (7). This is an isomorphism of cell presentations. Feeding it into (8) calculates the whole complete Segal object. The component rule above is unchanged for \(q\ge2\).

**Proof.** The assertion for the expanded word follows from (6), also when only a fragment of a block occurs between two marks. A positive crossing cannot disappear altogether since each segment is a base flag after compression. For the full flag model we prove the smaller formula.

Use positive weights on the retained positions with zeros understood by (7). On an internal block let \(s\) be the maximum weight. When \(s<1\) the entire block is one clique, and the weights divided by \(s\) give \(L_i\) in max-normalized barycentric coordinates. A block with \(s=1\) gives a space \(W_i\) of words with at least one mark, whose initial, intervening and final fragments cut at the marks are cliques. Its all-clique subspace is \(L_i\). The first and last blocks have the analogous spaces with the initial or final marked vertex fixed. Conditions between blocks now say exactly that the compressed base word with weights \(s\) is admissible. To see this, between consecutive marks in different blocks all intervening blocks are unmarked, and complete joins require exactly every forward base comparison in that segment. Marks within a single block require just the internal tests. As \(s\) rises to one the gluing is \(L_i\hookrightarrow W_i\), and as it drops to zero the block disappears. These descriptions agree on all cube faces, so give the same quotient topology, by the finite cell description at bounded word length.

We prove \(L_i\hookrightarrow W_i\) is a homotopy equivalence. Start with the clique subspace and attach the nonclique words in order of increasing number of positions. For a word \(u_1,\ldots,u_b\) its closed parameter set \(P\) in the unit cube requires maximum one, and for each pair \(a<c\) lacking a strict arrow \(u_a\to u_c\) requires a weight one strictly between them. This describes the union of legal closed cubes before deletion. In particular an adjacent forbidden pair gives no cells. Attach along \(Z\), the part of \(P\) with some zero. Those faces map to shorter words. At least one interior one is forced for a nonclique. Lowering the first coordinate to zero preserves all constraints and preserves \(Z\), retracting both \(P\) and \(Z\) to the same face. Thus \(Z\hookrightarrow P\) is a homotopy equivalence of subcomplexes. Its pushout adds no homotopy. The fixed-initial space contracts up to homotopy to the start by the identical filtration on **all** longer words, lowering the last coordinate since the first is fixed at one. Reverse this for the fixed-final space. Infinite unions follow by cellular approximation and compactness in CW complexes.

Finally filter the base construction by word length and then by number of variable coordinates. Each attachment is a cube times the product of its decorations, along its boundary times that product. Replacing \(W_i\) at marked positions by \(L_i\), and the endpoint factors by their pinned points, is an objectwise homotopy equivalence compatible with the boundary maps. Gluing along the indicated cofibrations and passing up the filtration proves the formula. Components follow by using paths inside each decoration and the base one-cells. For the composition rule, internal runs on either side of a crossing can be removed by triangles. Changing a representative along an internal edge at a stop uses the same triangles in reverse and then forward. This also proves the rule directly for the truncated case by Proposition 4. \(\square\)

The smaller space need not be strictly closed under concatenation of its clique decorations. The expanded rule supplies the coherent composition, including that of (8). All formulas respect reassociation because the expanded vertex and its marks are unchanged when a nested block is flattened.

**A chain formula.** Choose a vertex in each \(L_i\) and write its cellular chains as the sum of that point and the kernel \(K_i\) of augmentation. For a list \(\alpha=(i_1,\ldots,i_b)\) let \(P_\alpha\) have the external base cubes with a subsequence of interior positions spelling \(\alpha\) distinguished. Use cubical boundary, dropping the zero-face term when it would delete a distinguished position. Then the smaller external model has chain complex
\[
 \bigoplus_{\alpha} P_\alpha\otimes K_{i_1}\otimes\cdots\otimes K_{i_b}.
                                                                    \tag{9}
\]
This includes the empty list. Indeed forgetting a decoration applies augmentation, which kills the distinguished summand and evaluates to one on the point. All other faces preserve those factors. Orient products with the cube first and then the factors in occurrence order to get the tensor signs. This proves (9) and gives a homology algorithm by the field Künneth formula. Repeated visits are distinguished by position, even to the same fiber.

## 4. Intervals and towers

### Theorem 6. The interval and its first missing coherence

Let \(I(n,d)\) have steps \(1,\ldots,d\) modulo \(n=qd+1\), \(d\ge1\). Short returns are impossible by total advance. Use \(S\) for the forward shift matrix. For \(j>0\)
\[
 T_j=\sum_{a=1}^{d}{a-1\choose j-1} S^a,\qquad
 D_k=(S+\cdots+S^d)^k-T_k .                                      \tag{10}
\]
For the cutoff zero out \(T_j\) with \(j>q\). In particular the absolute inner two-horn count is \(nd(d+1)/2\). The full mapping space from \(x\) to \(y\) has one contractible component for each
\[
                  H\ge0,\qquad H\equiv y-x\pmod n .               \tag{11}
\]
Composition adds advances. The classifying space is a circle up to homotopy. For the cutoff retain the same components. In positive advance \(H\) take the subcomplex of \([0,1]^{H-1}\) with ends \(0,H\) marked at weight one in which consecutive ones have gap at most \(d\), and at most \(q-1\) positive interior weights between them. This computes all homotopy groups and homology by a finite cubical model per advance. When \(d\ge q+1\), advance \(q+1\) gives exactly \(S^{q-1}\), and every smaller positive advance is contractible.

**Proof.** A flag lifts into the interval of length \(d\) starting at its first vertex. Two of the lifted entries must occur in increasing order since \(2d<n\). This proves (10) by choosing intermediate positions, and gives the horn count by subtraction. A word lifts to integer sites by adding its steps. Triangle moves preserve the sum. Record absent sites by zero, seam sites by one and all others by the parameters in (7). The resulting charts are precisely the cubes just specified, with no positive-count bound in the full case. For a fixed \(H\) there are finitely many such charts and the face equivalences are exactly deletion and marking, giving a homeomorphism. Raising all coordinates linearly toward one contracts the full space, since old marked sites remain marked. At \(H=q+1\le d\) only the open \(q\)-cube is excluded by the cutoff. Below this no cube is excluded. The component assertion follows also by expanding each advance into units. The full category is equivalent to the free category of the directed \(n\)-cycle. Its flag realization retracts to the rim up to homotopy by sending a lifted simplex linearly into its integer interval and then following the rim. The composite back into the flag space is straight-homotopic to the identity in the simplex on all sites of the interval. Lifts on faces differ at most by a common period, so these homotopies agree. \(\square\)

Here and below \(d=0,n=1\) has only an identity and a point as realization. For an explicit homology computation in the truncated interval, order faces by the sets of sites with status \(0,*,1\), treating stars as positive between marks. Retain just the legal cells of Theorem 6. With stars in increasing order the differential is the alternating sum of setting each star to one minus setting it to zero. Thus in degree \(j\) the field Betti number equals the number of \(j\)-star cells less the ranks of the two adjacent boundary matrices. Over \(\mathbb Z\) take the image in an integral kernel basis. For the classifying space let \(f_j=n{d\choose j}\) for \(0\le j\le d\). Its \(q\)-skeleton retains \(H_0,H_1=\mathbb Z\), and when \(q<d\) has only the additional free homology in degree \(q\) of rank \(n{d-1\choose q}\). Indeed the lower differentials are unchanged, the new top group is a subgroup of a free group and the alternating partial sum gives this rank.

### Theorem 7. An arbitrary height of cyclic substitution

Set \(X_0=*\), \(X_k=C_g[X_{k-1},\ldots,X_{k-1}]\) and \(L_k=|F(X_k)|\). Write \(P_k(t)\) for its reduced integral Betti polynomial. Then \(L_k\) is a wedge of spheres and
\[
 \begin{split}
 L_k&\simeq S^1\ \vee\ \bigvee_g\Sigma L_{k-1}\
                   \vee\ \bigvee_g(L_{k-1}*L_{k-1}),\\
 P_0&=0,\qquad P_k=t+gtP_{k-1}+gtP_{k-1}^2 .                      \tag{12}
 \end{split}
\]
For endpoints in outer blocks \(i,j\), take the internal answer recursively if \(i=j\). In disjoint union with it, for each \(l>0\) congruent to \(j-i\bmod g\), the full mapping space has a single component
\[
 L_{k-1}^{\,l-1},\qquad
 \text{Betti polynomial }(1+P_{k-1})^{l-1},\qquad
 \pi_a=\prod_{l-1}\pi_a(L_{k-1})\quad(a\ge1).                    \tag{13}
\]
For \(k\ge2\) the fundamental group in (13) is \(\mathbb Z^{l-1}\). At height two these components are tori. At height three the factors are \(S^1\vee\bigvee_g S^2\vee\bigvee_g S^3\). In particular there is higher information even with no truncation.

**Proof.** The base has no transitive triangle. Each flag lies over a vertex or over one edge. Its realization is the cyclic diagram of \(g\) joins glued along their factors. This ordinary union computes the homotopy colimit, since the two endpoint factors include disjointly by subcomplex inclusions in each join. Equivalently one can insert mapping cylinders on the incidences and collapse the collars. Each incidence is nullhomotopic by coning to a point of the opposite factor. Homotoping the attaching maps in the cylinders therefore replaces them by constants, chosen at the same point of each join. Each intervening cylinder gives a suspension of its vertex space with poles attached at the two neighboring joins. Choose a base arc between its poles. The arcs form the base circle. For a connected based space \(Y\), the unreduced suspension with its two poles can be replaced relative to the poles up to homotopy by an interval with \(\Sigma Y\) wedged at one end. In fact collapsing the base arc is a homotopy equivalence to the reduced suspension, and a based inverse together with the arc gives the required map from the interval and wedge. This proves the first line by gluing. Reduced suspension of a smash computes the join here, proving the recurrence and the wedge assertion. This also recovers the cyclic instance of [Pillar 5, §5.1](../astra_datg5_dowker_nerve_equivariant_topology_allq/report.md).

All base stops are compulsory marks in Theorem 5, since no segment contains two base edges. There is one walk of the specified length. Connectedness of the decorations and the product formula prove (13). In particular the map to the homotopy category loses the factors, even though it keeps the integer \(l\). \(\square\)

Here are matrix recursions requiring no enumeration of flags. Put \(m=g^{k-1}\), let \(P\) shift the \(g\) blocks forward, and put \(T_{k,0}=I_{g^k}\) with \(T_{0,j}=0\) for \(j>0\). For \(j>0\)
\[
 \begin{split}
 A_k&=I_g\otimes A_{k-1}+P\otimes J_m,\\
 T_{k,j}&=I_g\otimes T_{k-1,j}
       +P\otimes\sum_{a+b=j-1}T_{k-1,a}J_m T_{k-1,b}.
 \end{split}                                                       \tag{14}
\]
Here \(J_m\) is all ones. This is (6) for a base edge. Equations (5) and (14) give every labeled defect. Row sums of \(A_k\) and column sums both equal \((g^k-1)/q\) by induction. Therefore the uniform laws give value one, as for (10).

For the truncated tower we give a filtration by finite complexes, allowing unbounded internal windings. Fix the external walk of length \(l\) and use the expanded rule of Theorem 5. Bound the total number of internal edges by \(b\), allowing only cubes whose full word respects that bound. This is a finite subcomplex \(Y_b\). Use (7) with the signs given after Theorem 6. The exact mapping component is \(\bigcup_bY_b\), with
\[
 H_a=\varinjlim_b H_a(Y_b),\qquad
 \pi_a=\varinjlim_b\pi_a(Y_b,*)\quad(a\ge1),                       \tag{15}
\]
starting after the chosen basepoint appears. This follows by compactness for spheres, homotopies and finite chains. If \(2^k-1\le q\) formula (13) already applies, since the largest flag doubles its number of vertices at each step. In general the inclusion \(F_q\to F\) attaches simplices of dimensions at least \(q+1\). On realized Hom objects it attaches cells of dimensions at least \(q\), by counting the unmarked positions of any offending segment in (7). Thus (13) still gives every \(\pi_a,H_a\) through \(q-2\), with surjectivity in degree \(q-1\). Formula (15) is a space and direct-limit description, with no assertion that the filtration stabilizes at a computable uniform bound. The analogous classifying-space calculation uses just the finite truncated flag complex and (14). All Betti numbers below \(q\) agree with (12), and the top rank follows from the alternating sum of \(\mathbf1^\top T_{k,j}\mathbf1\) through \(q\), subtracting the lower Euler contributions with sign \((-1)^q\). Top homology is free.

### The homotopy fiber of composition

There are two different choices one might ask to make. A composable string in (8) has a contractible space of coherent compositions with **variable** result, by the Segal equivalence. With a **prescribed** result, the relevant space for a given string is the path space in (7) from its composite to that result. It is empty across components. In a common component \(U\) choosing one comparison identifies it up to homotopy with \(\Omega U\), by concatenating with the reverse comparison. More generally a prescribed boundary of an \(a\)-parameter comparison, \(a\ge2\), extends precisely when its sphere is null in \(\pi_{a-1}(U)\). When it extends, the space of extensions has type \(\Omega^a U\). Indeed restriction from disk maps to boundary maps is a fibration by homotopy extension. Transport along a nullhomotopy reduces the fiber to the constant-boundary case, which is the based mapping space from the quotient sphere.

There is also an exact result with **variable inputs**. Fix a list of \(b\ge2\) positive crossing lengths \(l_1,\ldots,l_b\) and compatible actual seam vertices of \(X_k\). The homotopy fiber of composition from the product of those components over a specified point of the component of length \(\sum_j l_j\) has type
\[
                         (\Omega L_{k-1})^{b-1}.                  \tag{15a}
\]
In the small models of Theorem 5 the chosen endpoint factors are single vertices. Concatenation therefore inserts exactly the \(b-1\) corresponding point decorations among the other variable decorations. This is a product of identity maps and point inclusions, so taking homotopy fibers proves (15a). For \(k=2\) the result has contractible components indexed by \(\mathbb Z^{b-1}\). For the full interval each compatible choice of advances instead gives a contractible fiber. In the truncated interval at advance \(q+1\le d\), the identity boundary of the missing cube represents a generator of the sphere in Theorem 6 and admits no disk extension. These statements locate a coherence obstruction without assigning a spurious inner-horn failure to a fibrant object.

### Proposition 8. What is invisible jointly to two earlier constructions

For the full flag completion one cannot recover the pointed mapping spaces from the homotopy category, the Pillar 20 category and the abstract unoriented flag complex, even taking all three isomorphism types together.

**Proof.** Let \(W\) be the height-two poset with two minimal and three maximal elements, all six comparisons present. Let \(H\) have its strict arrows, a source \(a\) pointing to all of \(W\) and a sink \(b\) receiving from all of \(W\). Let \(H^+\) add \(a\to b\). In both graphs the category modulo triangles is the same thin poset category. Indeed the words \(a\to u\to b\) are connected under triangle moves along the connected comparability graph of \(W\). The other comparisons reduce directly. The same holds in Pillar 20. But for \(H\) the mapping space from \(a\) to \(b\) is the edge subdivision of \(K_{2,3}\). The short words give the five vertices and each three-step word has two possible single contractions and no simultaneous clique. For \(H^+\) it is contractible, by the ordinary nerve description. The first space has free fundamental group of rank two, since its connected graph has six edges and five vertices before subdivision.

Substitute \(H,H^+\) at positions \(0,2\) of \(C_{q+3}\) with singletons elsewhere, then interchange the two. Both graphs are strong. Reflection swapping these two positions identifies the unoriented flag complexes since a flag uses at most one external edge. Theorem 5 gives the same homotopy categories with positions fixed. In Pillar 20 an external word similarly sheds all internal runs by triangles, and all intermediate choices agree by diamonds. The number of crossings is invariant, since the outer cycle has length greater than \(q\) and the defining comparisons have length at most \(q\). This proves agreement there as well.

An isomorphism of the homotopy categories must preserve the indecomposable arrows. They form a cyclic chain of the two Hasse diagrams joined by single edges and the intervening singleton paths. Indeed only a terminal-to-initial external step is indecomposable, and a positive external return cannot be internal. The two sources \(a\) are the only vertices of outdegree two in this diagram. Distances forward to the other such source are \(3+2\) and \(3+(q+1)\), so their positions are forced, and the corresponding sinks are forced by the three-step internal paths. There are no distinct isomorphic objects. The other components at the first pair of endpoints are products of the realizations of the fibers by Theorem 5. These are simply connected since \(|F(H)|\) is the suspension of the connected \(|W|\), and \(|F(H^+)|\) is contractible. Thus no categorical equivalence matches the components. \(\square\)

This assertion specifies what data are forgotten. A labeled **directed** flag complex with its ordered edges determines the entire digraph. Nothing computed from that graph can be invisible to such complete input.

## 5. Maps, homotopy colimits and change of fiber

### Theorem 9. Two explicit fiber calculations

Use the same choice of presentation \(K\) on \(D,E\). For a weak map \(f:D\to E\), let \(P_E\) be the poset of nonempty nondegenerate faces of \(K(E)\) under inclusion of vertex sets. Define \(X_\sigma=|K(D[f^{-1}\sigma])|\), taking the empty realization for an empty preimage. Then
\[
 |K(D)|\simeq\operatorname{hocolim}_{\sigma\in P_E}X_\sigma
        \ \longrightarrow\ |NP_E|\cong |K(E)|                    \tag{16}
\]
represents \(Bf\). The Grothendieck construction has pairs \((\tau,\sigma)\) with \(f\tau\subseteq\sigma\), ordered coordinatewise. The comparison of every \(X_\sigma\) to the homotopy fiber at its barycenter is an equivalence **if and only if** all inclusion transitions are weak equivalences. Contractibility of all the \(X_\sigma\) suffices for \(Bf\) to be an equivalence. Without that hypothesis an unconditional fiber model at \(e\) is the homotopy colimit over \(\tau\in P_D\) of paths from the barycenter of \(f\tau\) to \(e\), with transport by prefixing the reversed barycentric edge along each inclusion, coherently over chains.

For the directed version let \(\mathcal A,\mathcal B\) be the realized categories (7), with induced enriched functor \(F_f\). At a vertex \(e\) the directed comma realization is
\[
 Q_e=\left|[r]\longmapsto
 \coprod_{x_0,\ldots,x_r}
 \mathcal A(x_0,x_1)\times\cdots\times\mathcal A(x_{r-1},x_r)
                \times\mathcal B(F_fx_r,e)\right|.                \tag{17}
\]
Faces compose, using \(F_f\) at the last face, or forget the first object. The enriched homotopy colimit of \(e\mapsto Q_e\) over \(\mathcal B\) is \(B\mathcal A\) over \(B\mathcal B\) up to homotopy. If every arrow acts by a weak equivalence, \(Q_e\simeq\operatorname{hofib}_e Bf\). Contractible comma realizations suffice for equivalence. Reverse the categories to obtain the other variance.

**Proof.** The order on every flag is unique, so barycentric subdivision gives the indicated face nerves. The face map takes a simplex to its image with repetitions suppressed. Its realization agrees up to straight homotopy with the subdivision of \(f\), since both images on a chain lie in the same largest image face. Each category of faces over the lower ideal of \(\sigma\) is exactly the face category of \(X_\sigma\). The [Thomason homotopy colimit theorem](https://doi.org/10.1017/S0305004100055535) gives the pair poset in (16). Explicitly its first projection has section \(\tau\mapsto(\tau,f\tau)\) whose composite in the other order is pointwise below the identity. This supplies a homotopy inverse and the same comparison to the base.

We use the homotopy fiber lemma for homotopy colimits, in its ordinary and simplicial-category forms [Moerdijk–Nuiten, Theorem 5.1 and §6](https://arxiv.org/abs/1804.01835). An action by weak equivalences gives the objectwise homotopy pullback over each object of the indexing category. For (16) the hypothesis is exactly the transition test. Conversely the canonical comparisons commute up to homotopy with transport along any base edge, which is invertible on homotopy fibers. Two-out-of-three forces the transition test. The contractible case follows also by replacing every value of the diagram by a point. For the unconditional formula pull back the endpoint path fibration with fixed terminal point \(e\) over the subdivision of the domain. On each simplex it trivializes up to homotopy by straight contraction, with the stated transports. Concatenations compare to direct edges by straight homotopies in the simplex. All higher comparisons are given by the same convex extension, or by retaining the path fibration itself. Gluing on the skeleta gives the displayed homotopy colimit, since the pullbacks on simplices are homotopy pullbacks and the face gluings compute the realization. In particular no ordinary fiber lemma without a transport hypothesis is being used.

For (17) take the two-sided bar first over \(\mathcal A\), then over \(\mathcal B\). In the opposite order of realization the second bar is a representable followed by the constant point and contracts by inserting the identity at \(F_fx_r\). The remaining bar is \(B\mathcal A\). Its map to \(B\mathcal B\) is homotopic to the projection from the double bar by the intervening arrow \(F_fx_r\to e\), concatenating the two strings with this seam and varying their barycentric masses. Identity inclusions are subcomplex inclusions, so the levelwise contractions give realization equivalences. The same fiber lemma applies after singular replacement, with exactly the stated action hypothesis. \(\square\)

**Examples.** For projection of a height-\(k\) tower to its outer cycle with \(k\ge2\), the full vertex fibers in (16) are \(L_{k-1}\) and edge fibers are \(L_{k-1}*L_{k-1}\). The transitions kill first homology. By the cylinder proof of (12) the projection is homotopic to collapse of all wedge summands except the first circle, since it has degree one there and the other summands are simply connected. Its homotopy fiber is the universal cyclic cover, a line with the remaining summands of (12) repeated at every integer. Contracting the line gives the corresponding countable wedge. By contrast the map \(C_{ag}\to C_g\), \(a\ge1\), reducing indices, is a covering. Each vertex has \(a\) lifts and each edge has \(a\) lifted intervals, so (16) gives \(a\) discrete points up to homotopy.

### Local systems and positive descent

A space-valued covariant diagram on the completion may be specified by a continuous enriched action after rectification. Concretely give spaces \(P_x\) and maps \(\mathcal C_K(x,y)\times P_x\to P_y\), with units and associative composition. On (7) this gives one homotopy for a triangle, a square for a four-vertex flag and the successive cubical coherences required by deletion and splitting. Contravariant diagrams use the opposite category. The bar with \(P_{x_0}\) appended to a composable string gives the realization of the corresponding Grothendieck construction. Under [straightening and unstraightening](https://arxiv.org/abs/math/0608040) these are models for left and right fibrations, respectively, and diagrams by equivalences give local systems. The fiber statement for local systems follows as in (17).

For the game a local system of **linear isomorphisms** with a parallel probability cannot by itself recover generating incidence. Here is an exact descent rule that also accommodates homotopies. Take finite positive measures on finitely many measured cells or frames over the objects or strings of such a diagram. A frame \(u\) has a prescribed probability \(\lambda_u\) on the original tails, for instance the average of the source evaluations of its distinguished factors. The incidence must be evaluated on **original** arcs. For nonnegative coefficients \(a_u\) of total one the pushforward \(p=\sum a_u\lambda_u\) is a simultaneous dual exactly when
\[
 \sum_u a_u\left(\lambda_u(y)+q\lambda_u(I(y))\right)\le1
                     \quad\text{for every }y .                    \tag{18}
\]
This follows by interchanging finite sums. Coherent transport alone supplies no such inequality. The next two theorems give structural sufficient tests before a law is chosen. In the first the admissible measures run through a cone of cycles. In the second they come from every basis adapted to a system of homology images. Both tests can use the same basic mapping-space construction.

**Parallel classes in a polyhedral cone.** The following descent test treats transport before applying (18). On either completed nerve take a local system of spaces \(P_x\) and, in one degree \(s\ge1\), finite-dimensional real \(H_s(P_x)\). Assume the transports identify pointed polyhedral cones and preserve functionals strictly positive away from zero on these cones. Require nonempty unit sections \(B_x\) of the cones, obtained by setting the functional equal to one. Take specified affine readouts \(E_x:B_x\to\Delta_V\) and fixed base probabilities \(\theta_x\). A normalized parallel homology class \(u\) has law \(\sum_x\theta_x E_x(u_x)\).

In each weak component choose a root and a spanning tree. Transport all unit sections to that root along the tree, using inverses on backward traversals. The remaining edge comparisons generate a permutation group on the vertices of the root polytope. For each orbit take its barycenter. For each simultaneous choice \(\nu\) of one orbit per component, transport its barycenters back along the trees and form the corresponding law \(p_\nu\). A normalized parallel class giving a CH dual exists exactly when
\[
            \text{for every }w\in\Delta_V,\qquad
                    \min_\nu p_\nu^\top Mw\le1 .                 \tag{18a}
\]
Every normalized parallel class gives a dual exactly when every \(p_\nu\) does. These are finite linear tests, since one may take the convex hull of the displayed laws or maximize the minimum of their finitely many linear payoffs.

**Proof.** Each unit section is compact, since an unbounded sequence would give by normalization a nonzero cone vector of functional zero. Transport on homology is unchanged by homotopy, so edge comparisons and their inverses suffice for parallelism. Tree propagation leaves precisely the common fixed-point equations at the roots. Every invertible affine transport of a polytope permutes its vertices. Its induced group of affine symmetries is finite because the vertex action is faithful. Average a vertex expansion of a fixed point over this group. This writes it as a mixture of orbit barycenters, and every such mixture is fixed. Taking products over components and applying the affine readout gives exactly the convex hull of the \(p_\nu\). Finite minimax on these rows proves (18a), and convexity proves the assertion for every class. This concerns a section of the homology system. Lifting a specified class to a section of the original spaces is a separate obstruction problem. \(\square\)

## 6. A source of finite mapping spaces

Given nonempty induced graphs \(B_1,\ldots,B_r\) of \(D\), take the directed path with \(r+2\) vertices, substitute these graphs at the internal sites, and leave singleton endpoints. Call this graph \(P(B_1,\ldots,B_r)\). It is \(q\)-free. Its endpoint mapping space for full flags is
\[
                 \prod_{j=1}^r |F(B_j)| .                        \tag{19}
\]
Here and below equality in a space formula can be taken in the homotopy category of spaces. Indeed there is a unique base walk, and Theorem 5 applies. The product of the clique subspaces in that proof is an actual finite model. This construction uses just substitution and the endpoint evaluation of composable arrows. It is natural for inclusions in each argument. In particular the classes used below live in mapping spaces of graphs in the same girth class, without demanding that \(D\) itself have universal source and sink vertices.

We record an arithmetic observation used for rigidity. For every integral adjacency matrix and integer \(q\ge2\),
\[
 \det M\equiv1\pmod q,\qquad
 \operatorname{adj}(M)\mathbf1\equiv
 \operatorname{adj}(M)^\top\mathbf1\equiv\mathbf1\pmod q.         \tag{20}
\]
Indeed reduce \(M\) modulo \(q\) before taking determinants and cofactors. Consequently \(b=M^{-1}\mathbf1\) has no zero coordinate, and likewise on the dual side. If \(p>0\) is any feasible dual, then
\[
 v_q=1\quad\Longleftrightarrow\quad
 M^\top p=\mathbf1\ \text{ and }\ b>0 .                            \tag{21}
\]
For equality any maximizing law must satisfy \(Mw\ge\mathbf1\), and pairing with \(p\) forces every row to bind. Thus \(w=b>0\) by (20) and every column binds as well. Conversely \(b^\top M^\top p=1\) proves normalization when both conditions hold. Both optimal laws are then unique. These arguments include potential equality laws with zeros and rule them out under the specified positivity of the dual.


## 7. Two certificates from higher composition

### 7.1. Displacing cochains on a space of composable arrows

In (19) take \(r\ge2\). Let \(X\) be a finite cubical subcomplex of the product of the one-skeleta of the factors, with its directed product orientations. Its \(r\)-cells \(c=(e_1,\ldots,e_r)\) have a list of tails \(x_j(c)\). Factors may overlap as subgraphs of \(D\). Use real cellular chains. Require that \(H_r(X)\) inject into \(H_r\) of (19) and that there be an \(r\)-cycle positive on every top cell, with every vertex of \(D\) occurring as a tail. The first requirement ensures that the measured classes survive all clique coherences. On top cells form the cochains
\[
 d_y(c)=\sum_j[x_j(c)=y],\qquad
 a_y(c)=\sum_j[x_j(c)\to y],\qquad \Omega(c)=r .                   \tag{22}
\]
Use the order on \(H^r(X;\mathbb R)\) given by the image of the cone of nonnegative cochains.

**Theorem 10 (cohomological displacement).** A sufficient test for weighted CH is the following. For every \(y\) find \(q\) top cochains \(a_{y,h}\) cohomologous to \(a_y\) such that
\[
                d_y+\sum_{h=0}^{q-1}a_{y,h}\le\Omega              \tag{23}
\]
cellwise. In particular one may use the pullbacks of \(a_y\) by \(q\) cellular maps acting identically on ambient homology and preserving \(X\). The maps may depend on the column. The hypothesis is equivalent to \([\Omega-d_y-q a_y]\ge0\) for every \(y\), and also to descent of **every** nonzero nonnegative top cycle by the tail average.

At equality (23) is an identity on every top cell for every successful displacement. The maps \(z\mapsto(\langle d_y,z\rangle)_y\) on the whole top homology have one-dimensional joint image. More precisely, given the certificate, \(v_q=1\) exactly when all residual cochains in (23) vanish and \(M^{-1}\mathbf1>0\). The only equality laws of nonzero mass are positive multiples of that vector. Every normalized nonnegative cycle induces the same unique dual.

**Proof.** For a top cycle \(z=\sum_c z_c c\ge0\) of positive mass \(Z=\sum z_c\), put
\[
 p_z(y)=\frac{\langle d_y,z\rangle}{rZ},\qquad
 1-(M^\top p_z)_y
  =\frac{\langle\Omega-d_y-\sum_h a_{y,h},z\rangle}{rZ}.           \tag{24}
\]
The first formula sums to one. The second is Stokes' identity since all coboundaries vanish on \(z\). This proves the implication. For the cellular maps, injectivity in the ambient group makes their restrictions act trivially on \(H_r(X)\). Over the reals evaluation on homology detects top cohomology, proving the pullback assertion.

Write \(B\) for top boundary. The cone of nonnegative cochains plus \(\operatorname{im}B^\top\) is finitely generated, using both signs of a basis of the latter space. It is closed, for one can reduce each nonnegative representation to linearly independent generators by eliminating a coefficient along a linear dependence and pass to a subsequence using one fixed independent set. A separating vector for a point outside this cone would have \(z\ge0,\ Bz=0\), and negative evaluation there. Thus evaluation on all nonnegative cycles detects this cone exactly. A single coboundary adjustment can be absorbed into the first of the \(q\) representatives. This proves both equivalences.

Apply (21) to a cycle positive on every cell. Its tail law has full support. At equality (24) and nonnegativity force vanishing on each cell. Conversely such vanishing and the sign condition give equality by (21). Every nonzero nonnegative cycle then yields the unique solution of the dual equations. A strictly positive cycle plus a small multiple of any signed top cycle is positive. Subtraction proves the joint-image assertion. \(\square\)

There is a useful test involving no cochain solve. Partition \(V\) into \(g\) labeled polygons \(L_i\) with a directed rim in each, of size \(m_i=qd_i+1\), \(d_i\ge1\). Suppose the rim classes survive in \(H_1(|F(D[L_i])|;\mathbb R)\). Use their product torus for \(X\). For \(y\in L_i\) translate factor \(i\) by \(hd_i\) units of the rim for \(0\le h<q\), keeping the others fixed. These are homotopic to the identity on \(X\), which is all the proof needs. Suppose all internal arcs have advances in \([1,d_i]\), and that for each \(y\) **at most one other polygon** has arrows into \(y\). No global ordering or map of the polygons is required. The \(q\) translates of the internal incoming interval are disjoint and miss \(y\), so together with its diagonal they cost at most one. The external contribution costs at most \(q\). This proves (23), and Künneth proves survival. More generally one can check (23) on a non-product subcomplex instead of a torus.

**Rigidity in the polygon test.** Equality is equivalent to complete cyclic substitution of the full intervals, up to permuting the polygons. Indeed one may vary each coordinate of a product cell independently. If an internal step into \(y\) is missing, choose that tail at translate zero. The missing contribution cannot be restored by any other translate. If an admissible external incidence is missing, choose its tail in the external factor. If there is no incoming polygon the external contribution vanishes outright. Each case gives strict slack on some cell. Therefore each \(y\) receives its full internal interval and receives from one entire external polygon.

Draw a quotient arrow \(i\to j\) if some member of \(L_j\) receives from all of \(L_i\), excluding \(i=j\). A quotient cycle lifts by choosing at each target a vertex receiving from its predecessor polygon. Thus the quotient is \(q\)-free. Every vertex has a predecessor, so it contains a cycle. On \(g\) vertices this must be a Hamiltonian directed cycle. An additional arrow would close a shorter cycle along it. Consequently each target polygon receives only from its unique predecessor and all those joins are complete. Conversely give each polygon mass \(1/g\), uniform inside, on both sides of (1). All scores equal one. Theorem 10 gives uniqueness.

### 7.2. Images in the homology of a common mapping space

For each \(x\) take the induced subgraph \(K_x\) on the union of the strong components of \(D[O(x)]\) containing a directed cycle. Require each such union to be nonempty. This keeps the cyclic parts and all the edges between them. The link is the strict part of the left slice at \(x\) before completion, since a flag follows \(x\) precisely when it is a flag in \(O(x)\). Define
\[
 Z_x=\operatorname{Map}_{N(P(K_x,K_x))}(\text{first},\text{last})
                \simeq |F(K_x)|\times |F(K_x)|.                   \tag{25}
\]
Use a finite diagram of such spaces mapping to a common space \(Z\), for example their disjoint union or a homotopy colimit along inclusions of shared subgraphs. Require degree \(s\ge2\) over a field. Put \(U_x=\operatorname{im}(H_s(Z_x)\to H_s(Z))\), and
\[
 \rho(J)=\dim\sum_{x\in J}U_x,\qquad R_*=\rho(V)>0 .              \tag{26}
\]
Assume each \(U_x\ne0\). All ranks are finite since the inputs have finite models. The unglued choice \(Z=\coprod Z_x\) is canonical and has no adjustable coefficients.

**Theorem 11 (homology images of the cyclic links).** A second sufficient test is
\[
                    q\rho(I(y))+\rho(\{y\})\le R_*
                      \qquad(y\in V).                            \tag{27}
\]
Every ordered choice of a basis from the subspaces, labeled by its sources, descends to a dual by counting labels and dividing by \(R_*\). Equality holds exactly under the following three conditions.

1. The subspaces \(U_x\) form a direct sum.
2. Every inequality (27) is an equality.
3. \(M^{-1}\mathbf1>0\).

The only nonzero equality laws are the positive multiples of \(M^{-1}\mathbf1\). The dual is unique and has coordinates \(\dim U_x/R_*\).

**Proof.** Extend independent lists successively from the subspaces until their sum is spanned. Any basis chosen in this way, or any independent spanning list of vectors labeled by subspaces containing them, uses at most \(\rho(J)\) labels in \(J\). This gives (18) by (27). For each vertex extend a basis of its subspace first. Averaging these choices gives a positive feasible dual. By (21), equality forces every basis law to be the same and all columns to bind. The basis starting with \(U_x\) has exactly \(\dim U_x\) labels \(x\). Hence the sum of these dimensions equals \(R_*\). This is precisely directness. Now binding is exactly tightness of (27), and (21) supplies the last condition and the converse. \(\square\)

There is an exact stronger version of (27) if the diagonal and incoming spans intersect. The maximum load over **all** labeled bases, before division by \(R_*\), is
\[
            (q-1)\rho(I(y))+\rho(I(y)\cup\{y\}).                  \tag{28}
\]
Count the incoming labels \(q-1\) times and all labels in the enlarged set once. Both bounds are attained by extending from the incoming spaces first, then \(U_y\), then the rest. The same equality theorem follows because the argument forcing directness is unchanged. Thus quotienting by identifications in a homotopy colimit is allowed, and the two capacities in (28) can be computed one column at a time. Theorem 10 used a positive cone and Stokes' identity. This proof works over finite fields as well and uses simultaneous independence in a shared homology group.

Both tests attain equality. For \(C_g[C_g]\) the torus test has full joins. Each \(K_x\) is the next cycle, since the internal successor reaches it and cannot be reached back within the link. Each (25) is a torus. The unglued second-homology test gives unit rank per vertex, and \(1+q(g+1)=g^2\). Thus all three conditions hold with the uniform law. The constructions below force unequal masses.

## 8. Strict separations on strong primes

A module is a vertex set seen uniformly in each direction by every outside vertex. Prime means that every proper nonempty module is a singleton. Normality means \(AA^\top=A^\top A\). Unequal indegree and outdegree at one vertex refute it by the diagonal.

### Lemma 12. A rank-independent obstruction

Suppose \(D\) is sinkless. For each \(x\), suppose every vertex of \(O(x)\) can reach within \(D[O(x)]\) a directed cycle \(C\) whose vertices have no common out-neighbor in \(D\). Then neither the prefix-cancellation nor the positive ordered functor test of Pillar 20 applies. There is no certificate of [Pillar 32, Theorem 7](../astra_datg32_derived_directed_sheaves_and_categorified_allq/report.md) of **any** stochastic rank, even with its optional weak ordered labels.

**Proof.** For \(u\) on such a cycle, the triangles from \(x\) show \(e=eC\) for \(e:x\to u\), with the lap based at \(u\). In the Pillar 20 category a positive word cannot equal an identity since all generating relations have positive words on both sides. Cancellation of the common prefix fails. Group cancellation forces the lap to be neutral, impossible for a product of strictly positive labels.

For clarity, the earlier recursive stochastic condition requires successive nonempty subsets \(U,V',W'\) with complete joins \(U\to V'\to W'\), in a cyclic list. Given \(x\in U,y\in V'\), it excludes an outside exit \(x\to z\) with label strictly larger than \(x\to y\), or equal label when \(y\) has a neutral exit and the image simplex of \(x\to z\) is in the relative interior of that of \(x\to y\). Every triangle \(x\to y\to z,\ x\to z\) forces \(z\in V'\). Indeed \(z\notin U\) by the digon with \(y\) that would result. Flatness makes the new label weakly larger, and a tie makes \(y\to z\) neutral. The stochastic matrix of the suffix has strictly positive entries, so its composition maps into strictly positive convex combinations of all columns of the first matrix. Such combinations lie in the relative interior, since a supporting functional attaining its maximum there attains it on all the columns. This proves the forcing in every rank, including a point image. Iteration forces the entire reachable cycle into \(V'\), contradicting any member of \(W'\). The sink base case is excluded. \(\square\)

### Theorem 13. Prime examples for displacement

Choose any \(d\ge13\). Take cyclic layers \(L_i=I(m_i,d_i)\) for \(i\in\mathbb Z/g\), where
\[
 d_0=8d,\quad d_i=d\ (i\ne0),\quad m_i=qd_i+1,\quad
 t=qd+1,\qquad R_0=\{0,3,7\}\subset\mathbb Z/t .                 \tag{29}
\]
Color the representatives \(0,\ldots,m_i-1\) by their residue modulo \(t\). Add \(x\to y\) from layer \(i\) to \(i+1\) exactly when \(c(y)-c(x)\notin R_0\). The resulting graphs are strong, prime, irregular and nonnormal. They pass Theorem 10 strictly, fail the uniform dual and satisfy Lemma 12.

**Proof.** A mixed return needs at least \(g\) crossings and each internal interval is free. Strength follows from internal rims and the presence of crossings at every layer. The rim survival follows from Theorem 6. Translate the factors as in §7.1. The positive cellular fundamental cycle of the product torus gives mass \(1/(gm_i)\) at each layer-\(i\) vertex. Each column misses at least one predecessor-layer tail and so has strict slack. A vertex in layer 1 receives at least \(m_0-24\) crossings, since each color occurs at most eight times. The uniform excess before normalization is at least
\[
 1+q(m_0-24)-(m_0+qt)=qd(7q-8)-24q>0 .                            \tag{30}
\]
Its outdegree is at most \(d+t\), smaller than that incoming bound, while each vertex in layer 0 has outdegree at least \(8d+t-3>d+t\). This proves the degree assertions.

For \(x\in L_i\) write \(K\) for its crossing heads. In the linear list of the next layer omitted residues are separated by at least three, since the cyclic gaps of \(R_0\) are \(3,4,t-7\). Across the wrap there are at most two successive omissions. Thus the surviving cyclic order is a directed cycle through \(K\). Every internal exit of \(x\) has a crossing into \(K\), since two rows exclude at most six colors between them. There is no common head of \(K\) in its own layer, since \(|K|>d_{i+1}\) (at most three omissions in a small layer and 24 in the large one). A head in the following layer of color \(a\) would require \(a-R_0\subseteq c(x)+R_0\), since all colors occur. Equality would make the three-point set invariant under reflection, impossible because its three cyclic gaps are distinct. Lemma 12 applies.

We give details of primality. An interval \(I(m,b)\) with \(m\ge2b+1,\ b\ge1\) is prime. For a pair \(u,u+a\) in a module take the shorter cyclic separation \(1\le a\le\lfloor m/2\rfloor\). Then \(u-b\) sees \(u\) but misses \(u+a\), so belongs to the module. Now \(u-1\) belongs as well, since it equals \(u-b\) or hits \(u\) but misses \(u-b\). Consecutive pairs force the preceding vertex repeatedly. Thus any module meeting a layer twice contains the whole layer. A pair in different layers forces a pair in one layer. If \(x\in L_i,y\in L_j,j\ne i,i+1\), an internal predecessor of \(x\) misses \(y\). For \(j=i+1\), at least \(m_i-24-d_i-1>0\) vertices other than \(x\) in the large layer hit \(y\) and miss \(x\). In a small layer use \(m_i-3-d_i-1>0\). Such a vertex must belong to the module. Once a layer is full, every vertex of its preceding layer distinguishes it, since the mask both omits and includes colors. Propagation finishes the proof. \(\square\)


### Theorem 14. Prime examples for the second homology test

There is a second strong prime family, with both degree sequences irregular and with nonnormal adjacency, passing the unglued test (27) in degree two with strict slack. The normalized laws obtained instead from the dimensions in degrees zero and one both violate (1). It satisfies Lemma 12.

**Construction.** Set \(L=7g\). Again use \(g\) cyclic layers. A layer consists of seven disjoint directed rims numbered \(0,\ldots,6\), each of length \(l_i\), where \(l_0=9L\) and all others have length \(L\). Number sites starting at zero. Between rims add one bridge between their zero sites for each edge of the undirected seven-cycle on the rim numbers, from the smaller to the larger number. A tail sends to every vertex in each of a specified set of rims of the next layer, and to no other external vertex. Use the same list for each rim of a layer.
* In a small layer, site \(j\) selects all rim numbers except \(j\bmod7\).
* In the large layer, the first \(9L-6\) sites select \(\{0,1\}\). The six remaining sites select successively \(\{1,2\},\{2,3\},\ldots,\{6,0\}\).

**Proof.** The bridge orientation is acyclic on rim numbers. An internal return must stay on a rim, and other returns use at least \(g\) crossings. Every rim reaches all rims in the next layer by choosing suitable sites, proving strength. Put \(s_0=2,\ s_i=6\) otherwise. The selected rims form a connected path in the undirected seven-cycle. For every \(x\) in layer \(i\), the induced graph \(K_x\) is precisely the selected set of rims. Indeed the internal heads consist of the single rim successor and possibly zero sites of other rims, inducing no cycle. There is no return from the next layer within the link. Every selected rim is cyclic.

No triangle lies within this selected subgraph, since bridges connect only zero sites along a path and rims have length at least four. Its realization is a connected graph of \(s_i\) circles joined by a tree of bridges, homotopy equivalent to a wedge of \(s_i\) circles by contracting the tree. Thus for the two successive occurrences in (25)
\[
       (b_0,b_1,b_2)(Z_x)=(1,2s_i,s_i^2),\qquad
       7l_i s_i^2=252L .                                         \tag{31}
\]
The second homology consists precisely of the products of one-cycles of the two stops. The unglued construction gives equal mass \(1/g\) to each layer and uniform mass within. Each column receives at most a layer of crossing mass and has internal indegree at most three. Thus
\[
           (M^\top p)_y\le q/g+(1+3q)/(7Lg)<1.                    \tag{32}
\]
This proves (27), since for disjoint union the ranks add.

A column in rim zero of layer 1 receives from a fraction \(1-5/(9L)\) of the large layer. The zeroth and first homology laws assign layer zero mass \(9/(9+q)\) and \(3/(3+q)\), respectively. Even the smaller contribution gives
\[
                 \frac{3q}{3+q}\left(1-\frac5{9L}\right)>1        \tag{33}
\]
since \(3q/(3+q)\ge6/5\) and \(L\ge21\). The same column receives \(7(9L-5)>6L+3\) arrows and has outdegree at most \(6L+3\). A column in rim three of that layer receives only two site choices per preceding rim, plus at most three internal arrows. A small-layer tail just before the large layer has at least \(54L\) exits. These comparisons prove both irregularities and nonnormality.

Successive site selections always intersect, including at the wrap. Bridge endpoints have identical selections. Hence each internal exit from \(x\) reaches a selected rim within \(O(x)\). Every vertex of a selected rim already lies on such a cycle. The intersection of all choices along any rim is empty. No internal vertex receives from the entire rim since internal indegree is at most three. This proves Lemma 12.

To prove primality, a module contained in one layer that meets a rim twice contains that rim by primality of a directed cycle. A pair in different rims forces a second vertex in one of them. Take the predecessor on the rim from which there is no bridge to the other rim. A whole rim is distinguished from outside the layer by the varying choices along it. Now suppose a module meets two or more layers. For \(x\) in layer \(i\), if a touched layer is outside \(\{i-1,i\}\), a crossing predecessor of \(x\) in \(i-1\) misses that layer and must belong to the module. If exactly two layers are touched, one can choose such an \(i\) since \(g\ge3\). This forces a third. With at least three, the rule propagates to every layer. Any remaining exterior vertex would miss an entire touched layer, hence could send no arc into the module by uniformity. This contradicts strength. \(\square\)

Both theorems separate from the specified **sufficient tests** on the original graphs. In fact every arc has a common head with its head in these examples, by the same link arguments, so a deterministic disjoint-head window beginning with an arc cannot work either. No separation from every previously formulated test is possible when an earlier test is itself equivalent to the game. Nor does primeness exclude containment in a larger graph with a substitution proof. The new assertions concern the displacement and homology criteria, their rigidity, and failure of the named functorial and stochastic hypotheses.

## 9. Blindness in every Segal degree

### Theorem 15. A pair with a noncontractible mapping component

There are strong \(q\)-free graphs \(D^+,D^-\) which are neither isomorphic nor opposite, with categorically equivalent full nerves relative to their common vertices. They have identical flag counts, total strict and weak Segal defects in **every** degree and identical absolute inner horn counts. All pointed mapping spaces agree up to weak equivalence. Yet \(v_q(D^+)=1>v_q(D^-)\).

**Construction.** Start with a directed rim \(0\to1\to\cdots\to q\to0\). Let \(H\) be a disjoint union of the fork \(u\to v,u\to w\) and the following six-vertex graph. Use a source \(s\), a sink \(t\) and the four vertices of the height-two poset \(P=K_{2,2}\) with all arrows from its two minima to both maxima. Add \(s\to P\to t\) completely, omitting \(s\to t\). Add all arcs \(0\to H\to1\), retaining the rim. This is the common graph \(D^0\). For \(D^+\) add all \(H\to2\). For \(D^-\) instead add all \(q\to H\).

**Proof of the structural assertions.** Strong connectivity follows from the rim and the two incident joins. Project \(H\) onto 1 in \(D^+\) and onto 0 in \(D^-\). Every step stays or advances by one, and the stationary subgraphs are acyclic. This proves freeness. We exhibit the categorical equivalences by an explicit sequence of horn attachments.

In \(D^+\) add the edges \(z\to2\) in reverse topological order of \(H\). Every new flag contains these endpoints in that order. No vertex can precede \(z\) in such a flag, since an earlier neighbor in \(H\) has not yet been processed and \(0\) misses 2. None can follow 2, since \(z\) has no further rim exit and 2 has no exit into \(H\). Its intermediate vertices form a flag of already processed out-neighbors, optionally followed by 1. Pair each flag without 1 with the flag inserting 1, in increasing size of that intermediate flag. All faces of the larger simplex except the paired one are already present, by deleting an endpoint or decreasing the intermediate size. This is an inner horn attachment. For \(D^-\) take the opposite construction with \(H^{op}\) and reflect the rim by \(i\mapsto1-i\). Thus both inclusions from \(F(D^0)\) are inner anodyne, giving equivalences fixing every object. This argument also works when \(g=3\), since the extra rim direction then points from 2 to 0. It is an assertion about **full** presentations.

In the common graph count occurrences of the rim edge \(1\to2\). No triangle contains it, so this is constant on each mapping component. A word of count zero from \(s\) to \(t\) cannot exit \(H\) and return. As in Proposition 8, the mapping space there is the edge subdivision of \(|P|\), a circle. This proves that the common bundle includes genuine higher mapping data.

For counting, \(D^-(H)\cong D^+(H^{op})^{op}\) by the same reflection. Reversing each maximal consecutive run in \(H\) bijects the strict walks in \(D^+(H)\) with those in \(D^+(H^{op})\), since external incidence is uniform. The same operation applies to weak walks and to flags, for which all comparisons inside a run reverse together. The full reversal then gives the desired total equalities, by (5). In particular every inner count agrees. The labeled endpoint matrices are not asserted equal. To see that the graphs are not opposite, compare the outdegree multiset of \(D^+(H)\) to that of \(D^+(H^{op})\). The rim entries agree and the six-vertex component is self-opposite. The fork entries after adding two are \(4,2,2\) versus \(2,3,3\). These cannot agree.

**Proof of the values.** On \(D^+\) both uniform rim laws work. Every outside row sees 1 and 2, and each outside column receives only from 0 on the rim. For \(D^-\) we compute exact strategies. On \(H\), give unnormalized column mass one at each fork leaf and at \(t\), and \(1/q\) at one middle vertex of \(P\). All rows score at least one. Give unnormalized row mass one at each fork leaf and at \(t\), and \(1/q\) at \(s\). Every column scores at most one. Thus the internal value is \(\lambda=(3+1/q)^{-1}\).

On slots \(H,1,\ldots,q\), numbered \(0,\ldots,q\) for this computation only, use a directed cycle game with diagonal \(\lambda,1,\ldots,1\) and forward coefficient \(q\). Put
\[
 c=1/g,\quad r=-1/q,\quad h=\frac{(1-\lambda)c}{q+\lambda r^q},
 \qquad x_0=c+r^qh,\quad x_i=c+r^{i-1}h\ (1\le i\le q).           \tag{34}
\]
All coordinates are positive since \(0<h<c\). Substitution gives \(\lambda x_0+qx_1=1\) and \(x_i+qx_{i+1}=1\) for all other slots cyclically. Reversing indices gives a row equalizer. Spread the masses in slot 0 by the respective optimal laws on \(H\), and give the original rim vertex 0 zero on both sides. Internal inequalities and complete joins give the desired bounds at all retained vertices. The omitted row earns \(q(x_0+x_1)\ge1\) and its column receives just the \(q\)-multiple of the row mass at slot \(q\), at most one by the slot-zero dual equation. Both laws have total \(1+h\sum_{j=0}^q r^j>1\), so
\[
                v_q(D^-)=\left(1+h\sum_{j=0}^q r^j\right)^{-1}<1.
                                                                    \tag{35}
\]
This also excludes isomorphism. \(\square\)

### A second pair that survives every cutoff

There is also a pair whose raw simplices all have dimension at most two after removing degeneracies, and whose Segal deficits even agree **per starting vertex**. Take \(a_i,b_i\), indices modulo \(g\), with
\[
 a_i\to a_{i+1},b_i,\qquad b_i\to a_{i+1},a_{i+2}.                \tag{36}
\]
Replace only \(b_0\to a_2\) by \(b_0\to b_1\) for the second graph. Both are strong, and the map \(a_i\mapsto i,\ b_i\mapsto i+1\) has stationary or unit advances and acyclic stationary part. Both are therefore free. Relative to their common deletion each adds just one edge and its triangle with middle \(a_1\). Indeed the tail has only the other exit \(a_1\), its only predecessor \(a_0\) misses both candidate heads, and neither head sends to \(a_1\). Since every outdegree is two there is no larger flag. Thus both inclusions are inner anodyne for **both** presentations. There are \(2^k\) strict walks per start, and the added flags start at the same vertex in each graph. This proves the claim by (5). The first graph has indegrees three and one, the second also has indegree two, and the first opposite is not out-regular.

The uniform law on the \(a_i\) is dual for both graphs and primal for the first. In the second graph equality would force the column support onto those vertices, because all \(b_i\) columns have load \(q/g\). The rim rows would then all bind by averaging. Invertibility in (20) forces the uniform rim law, giving only \(q/g\) at \(b_0\). This proves the strict split even for \(N_q\).

### Theorem 16. Recovery and its precise minimality

Retain the objects and homotopy category of either completion in (2). Every indecomposable nonidentity is an original arc. Mark additionally just the ordered pairs with a **decomposable original arc**. This data recovers \(v_q\) exactly. No fixed ordered-pair coordinate can be deleted in general from this incidence marking, even with the full unmarked categorical equivalence type supplied relative to the objects.

**Proof.** A word of length at least two factors into positive words, neither of which can become identity. A one-letter word admits a first move only by expanding a triangle on that arrow. Thus the indecomposables are exactly the arcs which are not long sides of triangles. Take the union of their endpoint pairs with the marking to recover \(A\), hence (1). Even if the Hom set contains many composites, their identities need not be marked.

For sharpness use the directed cycle on \(2q+1\) vertices with any subset of the forward two-steps added. Adding one such step attaches precisely its triangle along the inner two-horn. Indeed a flag lies in a lifted interval of length two. This works for either cutoff. All these graphs are strong and categorically equivalent under the cycle. The full graph \(I(2q+1,2)\) has value one. After deleting any one two-step, its uniform full-graph dual is still feasible. Equality would imply all full-graph rows bind, since they dominate the deleted-graph scores and average to one. By (20) the full law must be uniform, which loses strictly on the deleted row. Thus the deletion changes the value and changes only that marking coordinate. Relabel to position this coordinate at any requested distinct ordered pair. This necessity concerns individual coordinates of the specified marking. An arbitrary encoding of a scalar is outside the claim. \(\square\)

There is a useful stronger recovery option when a labeled horn matrix is already known. From \(D_2\) one knows **all strict two-step counts on nonedges** but the zeros conflate absent spines with filled ones. It suffices to supply the endpoint support of filled strict inner two-horns together with the indecomposables. Indeed this support is precisely the marking of Theorem 16. In contrast an aggregate count at every degree is insufficient by Theorem 15.

## 10. Reproducibility and scope

The proofs above quantify over arbitrary integers \(q\ge2\). The independent [finite verifier](verify_astra_datg62.py) uses integer bit sets, combinatorial counts and rational elimination with `fractions.Fraction`. It imports only the Python standard library. From the workspace root run

```bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg62_directed_infinity_categories_quasicategories_segal_allq/verify_astra_datg62.py
```

| Calculation | Finite range and comparison |
|---|---|
| Relative horns | All 7,311 weak maps between oriented graphs on three labeled vertices, including waits in all tests. Both closed-star characterizations are checked. |
| Intervals | \(2\le q\le8,\ 1\le d\le5\). Direct flag enumeration, rational simplicial homology, horn counts and each individual deletion for \(d=2\). |
| Cubical cells | Full advances 1 through 7 at step bounds 1 through 4. For \(2\le q\le6\), the two advances on either side of the first missing open cube. |
| Towers | Heights 1 and 2 for \(2\le q\le7\), plus height 3 for the smallest cutoff. Enumeration versus (14), both uniform strategies and height-two boundary ranks. At height two deleting the \(g^3\) tetrahedra adds \(g^3-g\) independent two-cycles when the cutoff removes them, giving total second rank \(g^3\). |
| Mapping spaces | Enumerated short and long words and their elementary contractions for the two middle posets \(K_{2,2},K_{2,3}\). Their suspension and cone calculations use separate flag boundary matrices. |
| Blindness | \(2\le q\le15\). Inner collapses to the common core, both saddle laws in (34)–(35), and the cutoff-stable variant (36). Strict and weak walk totals are compared through \(2n-1\). For the sampled graphs this suffices for all lengths by Cayley–Hamilton on the direct sum of the two \(n\)-dimensional operators. |
| Displacement | \(q\in\{2,3,5,8,11\}\), \(d\in\{13,17\}\). Ten graphs, maximum order 3,565. The rotation identity is checked on every relative position, avoiding enumeration of a product torus. |
| Cyclic links | \(q\in\{2,3,5,7\}\). Four graphs, maximum order 6,272. The code checks link connectivity, absence of triangles and cycle rank by edges minus vertices plus one, then uses the product formula and tests all three proposed laws. |

For both prime families the verifier computes strong connectivity, checks all arcs against the layer decomposition, tests short internal returns by breadth-first search, and verifies irregularity, failure of normality on the diagonal, strict dual slack and failure of uniform mass. It verifies rotational symmetry of the internal rows before reducing a search to one starting site. On the crossing heads it finds the strong components, checks a covering directed cycle in each and intersects the out-sets of that cycle. It also checks access to these sets from every internal exit.

The module test is independent of the family proofs. For a module containing vertex zero and \(x\), every vertex distinguishing them in either direction is forced. Put an implication from \(x\) to each such distinguisher other than zero. Strong connectivity on the nonzero vertices excludes every proper nonsingleton module containing zero. To deal with a module avoiding zero, start with all other vertices and split a block by the incoming and outgoing profiles on its exterior. A module contained in the block must remain inside one part. Refinement to singletons excludes the remaining possibilities. These checks certify the sampled graphs without enumerating exponentially many subsets.

The recorded run exited with status zero in **8.50 seconds** of wall time with **37,036 KiB** peak resident memory, zero warnings and no `__pycache__` or `.pyc` under this directory. Timing and memory are observations of that run. The script checks finite instances and does not mechanically certify the universal proofs.

### Open problem

The two sufficient conditions constrain very different parts of coherent composition. In Theorem 10 one needs a surviving positive class and simultaneous cohomological upper bounds. In Theorem 11 the obstruction is visible already in ranks of spans of images. Neither existence statement has been proved for arbitrary \(q\)-free graphs. The blindness results also preclude deciding equality from the unmarked equivalence type alone. **Unrestricted weighted and literal all-\(q\) Caccetta–Häggkvist remain open here.**
