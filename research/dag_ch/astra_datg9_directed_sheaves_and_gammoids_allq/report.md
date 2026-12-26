# Directed cellular sheaves, return flows and bounded linkages

**Directed Algebraic and Topological Graph Theory · Pillar 9 · Every integer \(q\ge2\)**

## Abstract

Two uses of positivity connect sheaf cohomology with short directed cycles. A unitary line with a parallel section and small positive angular increments gives a weighted Caccetta–Häggkvist inequality. The allowable integral cohomology classes have an exact test on the signed circuits of the graphic matroid. The criterion admits perturbations, recursive phase partitions and a rigid equality case. On the pairs with identical real path Hodge spectra in Pillar 1, a discounted sheaf separates the second moments and a unitary sheaf separates the fourth moments.

A different sheaf records a single vertex measure and one capacitated return flow at each root. A nonzero nonnegative harmonic section proves the **weighted backward-ball inequality simultaneously at every radius through \(q\)**. Its existence has equivalent cut, transversal-matroid and separation tests, and an exact composition law. A strong bipartite family separates this certificate from the inequality.

For fixed targets we distinguish unrestricted paths, paths disjoint in space and time, and paths disjoint on the original graph with a separate deadline for each path. We compute the three ranks for both neighborhood targets on the tight intervals and their tight cycle modules. We classify the exceptional source pairs for arbitrary two targets on the degree-two interval. At the minimum return length two gammoids intersect on any intermediate layer. One extra step permits failure of augmentation even between the two neighborhoods of a single root.

Finally, two partition matroids on a double cover give a weighted CH theorem allowing odd cycles of maximal incoming traces. The key is a lower bound for every integral double cover. Failure of fractional packing forces a primitive positive dependence with last coefficient at least three. We compute examples in which the first failing multiplicity is arbitrarily large at fixed \(q\).

**Scope.** These are paper proofs and a [finite exact replay](verify_astra_datg9.py). The sufficient conditions do not establish unrestricted CH or unrestricted power-ball growth. We make no claim of historical priority or new Lean verification.

## 1. Conventions and implications

Let \(D=(V,E)\) be a finite nonempty simple digraph, with \(n=|V|\), \(m=|E|\), tail-row adjacency \(A\), successors \(O(x)\), predecessors \(I(x)\), and \(d=\min_x |O(x)|\). Unless stated otherwise assume `QFree(q)`, meaning no directed cycle of length at most \(q\). Equivalently there is no positive closed walk that short, by taking a shortest closed subwalk. In particular the graph is oriented. Put \(g=q+1\). Write \(B_k^+(x)\) and \(B_k^-(x)\) for vertices reached from \(x\), respectively reaching \(x\), in **positive** lengths at most \(k\). For \(1\le k\le q\) neither contains \(x\). Let \(R_k\) be the indicator matrix of forward reach in these lengths.

For every \(w\ge0\), put \(W=w(V)\). The assertions on a fixed graph are
\[
\begin{array}{ll}
 {\rm PB}(k) & \exists x\quad k\, w(O(x))\le w(B_k^-(x)),\\
 {\rm CH}_w(q) & \exists x\quad w_x+q\,w(O(x))\le W,\\
 {\rm CH}(q) & n\ge qd+1.
\end{array}                                                       \tag{1}
\]
The first line uses [the repository's weighted convention](../../../LeanCH/DATG/PerronMetricSnellAndShannonSub.lean#L3421). Vertices witnessing different inequalities can differ. At \(k=q\) the first implies the second. Unit weights in the second give the third. A sink settles both weighted questions.

For a probability column \(p\), the respective dual inequalities are
\[
             k A^\top p\le R_k p,\qquad (I+qA^\top)p\le\mathbf1.   \tag{2}
\]
For example the \(y\)-th coordinate on the first right side is \(p(B_k^+(y))\). Pair with \(w\) and average the corresponding scores over \(p\). Conversely the convex hull of the score rows of \(kA-R_k^\top\), or of \(I+qA-J\) with \(J=\mathbf1\mathbf1^\top\), must meet the nonpositive orthant. Otherwise strict separation gives a nonnegative \(w\) with every score positive. Thus (2) is exact for the respective universal weight quantifiers.

Write \(I(n,t)=C_n^{1,\ldots,t}\) for the forward interval on \(\mathbb Z/n\), and \(C_n=I(n,1)\). Our two tight models are
\[
 I(qd+1,d),\qquad D_{q,t}=I(qt+1,t)[C_g],\quad
 h=g,\quad K=th,\quad R=K+1,\quad N=(qt+1)h=qR+1                 \tag{3}
\]
with \(d,t\ge1\). Brackets denote substitution by nonempty graphs with complete directed joins along base arcs. Any short closed walk crossing blocks projects, after removal of internal steps, to a short positive closed walk in the base. Thus substitution preserves the hypothesis. On either model the degree is constant in both directions and the order is one plus \(q\) times that degree.

The starting point is [Pillar 1, §§7–8](../astra_datg1_glmy_path_homology_and_directed_hodge_allq/report.md#7-the-harmonic-cone-and-a-spectral-sufficient-condition). Its shortcut proof uses positivity on actual arcs. Its isometry can negate a reversed arc. We will distinguish changing an incidence convention from changing the restrictions attached to an actual arrow.

## 2. Graph sheaves and direction

### 2.1. Linear and ordered sections

Use the cellular convention of [Curry](https://arxiv.org/abs/1303.3255) and the Hilbert structures of [Hansen and Ghrist](https://arxiv.org/abs/1808.01513). The degree-zero and degree-one spaces are the direct sums of the vertex and arc stalks. At \(e=u\to v\) the differential is the head restriction minus the tail restriction. In dimension one
\[
 H^0=\ker\delta=\ker L_0,\quad H^1=C^1/\operatorname{im}\delta
 \simeq\ker L_1,\qquad L_0=\delta^*\delta,\quad L_1=\delta\delta^*.
\]
The positive spectra coincide with multiplicity by the singular value decomposition. A choice of signs for the cellular orientations alone leaves \(L_0\) unchanged.

Take scalar stalks, gains \(a_e\ne0\) and conductances \(c_e>0\), with
\[
 (\delta f)_e=\sqrt{c_e}(f_v-a_e f_u),\quad
 (L_0)_{uu}=\sum_{u\to v}c_e|a_e|^2+\sum_{v\to u}c_e,\quad
 (L_0)_{uv}=-c_e\overline{a_e}\quad(u\to v).                       \tag{4}
\]
The remaining off-diagonal entries follow by Hermitian symmetry or are zero. Set \(c_e=1\) unless indicated. A constant \(a_e=\alpha\in(0,1)\) discounts a tail value. Choosing \(c_{uv}=P_{uv}\) for a Markov kernel positive precisely on the arcs gives
\(L_0=\operatorname{diag}(P^\top\mathbf1)+|\alpha|^2 I-\bar\alpha P-\alpha P^\top\).
One can also use stationary edge masses when positive. Harmonicity requires every edge equation individually. An averaging equation \(Pf=f\) has a different kernel in general.

**Proposition 2.1 (holonomy).** A weak component contributes one dimension to \(H^0\) exactly when every signed circuit has gain product one, using inverse gains on backward traversals. If \(b\) components qualify then
\[
                      \dim H^0=b,\qquad \dim H^1=m-n+b.           \tag{5}
\]
Indeed propagate a root value along a spanning tree. The remaining equations are precisely the fundamental circuit tests. Rank-nullity gives (5), including isolated vertices. For invertible matrix gains the root value must lie in the common fixed space of the holonomies. For constant primitive \(\ell\)-th root gain, a qualifying component has a label in \(\mathbb Z/\ell\) advancing by one on every arc, and conversely. This identifies the cyclic grading in [U6, Theorem 1](../astra_u6_sovereign_datg_field_and_full_ch_synthesis/report.md#1-the-all-q-theorem). U6 handles even \(\ell\le q\) by an additional argument. The small-turn proof below uses a different hypothesis.

Ordered restrictions for positive real gains preserve the nonnegative cones. There is also an inequality version. For \(0<\alpha<1\) and seed \(b\in[0,1]^V\), take the monotone inflationary map
\[
       F_b(x)_v=\max\bigl(b_v,x_v,\max_{u\to v}\alpha x_u\bigr)
\]
with empty maximum zero. Its fixed points satisfy \(x\ge b,\ x_v\ge\alpha x_u\). Starting from \(b\), the least fixed point is
\[
                 x_v=\max_u b_u\alpha^{\operatorname{dist}(u,v)},
                 \qquad\alpha^\infty=0 .
\]
Iteration includes one further path length each time, and removing cycles never lowers a contribution, so \(n-1\) iterations suffice. The unit seeds recover all directed distances, hence the arrows. The section object here is an ordered set. We reserve linear cokernels for linear differentials. For the lattice sheaf theory with adjoint pairs see [Ghrist and Riess](https://arxiv.org/abs/2007.04099).

The same inequalities, before imposing a seed and unit upper bounds, have an honest linear sheaf with distinguished cones. Enlarge the stalk at \(u\) to \(\mathbb R\oplus\mathbb R^{O(u)}\) with coordinates \(x_u,s_{uv}\). On \(u\to v\) use tail restriction \(\alpha x_u+s_{uv}\) and head restriction \(x_v\). Both preserve orthants. Projection to \(x\) identifies the nonnegative sections bijectively with \(x\ge0,\ x_v\ge\alpha x_u\), since each slack is forced. In Euclidean coordinates the differential is \([\delta_\alpha\mid-I_m]\). Thus \(H^0\simeq\mathbb R^n,\ H^1=0\), and \(L_1=I_m+\delta_\alpha\delta_\alpha^*\). The vertex Laplacian has the same positive list and \(n\) zeros. In particular (8)–(10) below give the entire spectrum of this enlarged sheaf as well. Its linear Betti numbers depend only on order, while the seeded cone sections recover direction.

### 2.2. Two moment tests on the Hodge collision

**Theorem 2.2.** Put \(b_0=qt+1,\ h=\max(4,q+1),\ G=I(b_0,t)\). Compare \(G[C_h]\) with \(G[H']\), where one arc of the inner directed cycle is reversed in every block. Write \(\Delta\) for the second value minus the first. These are the [Pillar 1, Theorem 8.1 pair](../astra_datg1_glmy_path_homology_and_directed_hodge_allq/report.md#8-what-the-unlabelled-invariants-forget). For real constant gain \(\alpha>0\),
\[
               \Delta\operatorname{tr}L_0^2=2b_0(\alpha^2-1)^2.    \tag{6}
\]
For constant \(z=e^{i\theta}\) of modulus one the first three moments agree and
\[
 \Delta\operatorname{tr}L_0^4
 = b_0\left(64th\sin^2\theta+
        8[\,h=4\,](\cos 2\theta-\cos 4\theta)\right).              \tag{7}
\]
Every nonreal unit gain separates them, including \(e^{2\pi i/g}\).

*Proof.* Their minima are \(th+1,th\). For real gain the off-diagonal squared moduli are unchanged. In each block two equal diagonals change by opposite amounts \(\alpha^2-1\), proving (6). In the unitary case write
\[
 L_0=2(th+1)I-K_0,\qquad K_0=I_{b_0}\otimes B+C\otimes J_h ,
\]
where \(B,C\) are \(\bar z A+z A^\top\) for fiber and base. The traces of \(B,B^2,B^3\) agree on the two fibers, by absence of triangles and equality of edge counts. Also \(\operatorname{tr}C=0\) and \(\mathbf1^\top B\mathbf1=2h\cos\theta\) is unchanged. Expanding in cyclic words shows all terms through degree three agree. In degree four only
\[
             b_0\operatorname{tr} B^4+
             4\operatorname{tr}(C^2)\operatorname{tr}(B^2J_h^2)
\]
can change. The alternating word uses only \((\mathbf1^\top B\mathbf1)^2\). A length-four closed walk in the fiber has cancelling traversals except for the tours when \(h=4\), whose total changes by \(8(\cos2\theta-\cos4\theta)\). Further, \(\operatorname{tr}(C^2)=2b_0t\) and \(\operatorname{tr}(B^2J_h^2)=h\|B\mathbf1\|^2\) increases by \(8h\sin^2\theta\) from the new source and sink. This gives (7), positive for nonreal \(z\) since \(|\sin 3\theta|\le3|\sin\theta|\). \(\square\)

Both degree-zero kernels vanish for \(z\ne1\) because an internal arc and an external head form a transitive triangle. The orientation information here is in positive eigenvalues. No claim of complete reconstruction from an unlabelled spectrum is needed.

## 3. Exact cohomology and spectra

**Theorem 3.1 (intervals).** Give every step \(s\) gain \(a_s\ne0\) and conductance \(c_s>0\). With \(\omega=e^{2\pi i/n}\) the complete degree-zero list on \(I(n,d)\), \(n>2d,\ d\ge1\), is
\[
       \lambda_j=\sum_{s=1}^d c_s|\omega^{js}-a_s|^2,
                       \qquad 0\le j<n.                          \tag{8}
\]
Apply (4) to the orthogonal characters, or take their edge energies. There is one zero precisely when \(a_1^n=1,\ a_s=a_1^s\) for every \(s\). Denote its multiplicity by \(b\). The graph \(H^1\) has dimension \(n(d-1)+b\), and the edge Laplacian has this many zeros and all positive entries of (8). For \(n=qd+1\), constant primitive \(g\)-th gain works in the kernel just for \(d=1\). A strict discount always gives \(b=0\).

**Theorem 3.2 (arbitrary substitutions).** Allow arbitrary internal line sheaves as in (4), and one common nonzero gain \(a_{ij}\) on a complete join \(i\to j\) with unit conductance. Write \(n_i=|H_i|\), \(L_i\) for the inner Laplacian, and \(U\) for the matrix of block indicators. Put
\[
 \beta_i=\sum_{i\to j}n_j|a_{ij}|^2+\sum_{j\to i}n_j,\qquad
 K_{ij}=\bar a_{ij}\ (i\to j),\quad K_{ji}=a_{ij}
\]
with zeros elsewhere. Then
\[
\begin{aligned}
 L_0&=\bigoplus_i(L_i+\beta_i I)-UKU^*,\\
 T_i(x)&=(x-\beta_i)I-L_i,\quad s_i(x)=\mathbf1^*T_i(x)^{-1}\mathbf1,\\
 \det(xI-L_0)&=\prod_i\det T_i(x)\cdot
                   \det\bigl(I+K\,\operatorname{diag}(s_i(x))\bigr).
\end{aligned}\tag{9}
\]
This specifies all eigenvalues with multiplicity even for unequal nonregular fibers. It is a polynomial identity after cancellation, so roots at apparent poles must be retained according to the final polynomial. The first line follows edge by edge and the last by \(\det(I+XY)=\det(I+YX)\) over the rational function field.

On each nonisolated base component a section is constant within each block, since the join equations compare all its vertices to a common neighbor. Hence the component contributes one dimension precisely when its base holonomies are trivial and **every** internal gain there is one. An isolated base vertex contributes its full inner kernel. Use (5) with \(m=\sum_i |E(H_i)|+\sum_{i\to j}n_i n_j\) to complete the calculation.

For \(I(b_0,t)[C_h]\) with constant gain \(a\), put \(\xi=e^{2\pi i/b_0}\), \(\eta=e^{2\pi i/h}\). The list simplifies to
\[
\begin{array}{ll}
 |1-a|^2+h\sum_{s=1}^t|\xi^{js}-a|^2 & 0\le j<b_0,\\
 th(1+|a|^2)+|\eta^l-a|^2 & 1\le l<h,\quad b_0\text{ copies}.
\end{array}                                                       \tag{10}
\]
Indeed constants and zero-sum vectors are invariant in each inner cycle, and the joins kill the contrasts off their home blocks. Thus on (3) the Betti pair is \(([a=1],N(R-1)+[a=1])\).

### 3.1. Filling the shortcuts changes the answer

A graph connection has transport on the free path groupoid. Extending it over a filled face requires trivial boundary holonomy. Attach a two-cell for each path \(P=(e_1,\ldots,e_j)\), \(2\le j\le q\), with shortcut \(e\). Require \(a_e=\prod_i a_{e_i}\). In unweighted coordinates the next coboundary is
\[
        (D_1 b)_P=\sum_{i=1}^j\left(\prod_{k>i}a_{e_k}\right)b_{e_i}-b_e .
\]
Telescoping gives \(D_1\delta=0\), and the gain identity is necessary by testing a tail value. A transitive triangle therefore prevents extension of a constant gain other than one. A diamond can be filled by subtracting two path formulas when their transports agree.

On \(I(qd+1,d)\) with \(a_s=z^s\), all shortcut sums of steps agree as integers since the total is at most \(qd\). A cocycle on the filled complex is freely determined by its \(n\) step-one values. Faces \(1+(s-1)=s\) force the transported sums for longer steps, and concatenation satisfies every remaining equation. Projection onto step one identifies the degree-zero image with that for the twisted cycle. Thus **both** \(H^0,H^1\) have dimension \([z^n=1]\) after filling. With \(f_2\) such faces, \(\dim H^2=f_2-n(d-1)\) when no higher cells are attached. Formula (8) for \(L_0\) is unchanged. The degree-one operator now also includes \(D_1^*D_1\).

## 4. Positive turns, signed circuits and equality

A gain written \(e^{2\pi i t}\) has turn \(t\bmod 1\). A unit parallel section with all edge turns in \((0,1/q]\) gives a map \(\phi:V\to\mathbb R/\mathbb Z\) with
\[
               0<\theta_{uv}=(\phi_v-\phi_u)\bmod 1\le 1/q.       \tag{11}
\]
A nowhere-zero parallel section can be normalized on components. The endpoint \(1/q\) is included. The graph hypothesis still matters there.

**Theorem 4.1 (integral classes and an exact margin).** Let \(a\in\mathbb Z^E\) represent an integral graph cohomology class, and write \((df)_{uv}=f_v-f_u\). Fix \(0<\epsilon\le1/q\). There exists a lift \(\theta=a+df\) with \(\epsilon\le\theta_e\le1/q\) if and only if every signed simple circuit \(C\) of the underlying graph, in both senses of traversal, satisfies
\[
           \langle a,C\rangle\le F(C)/q-\epsilon B(C),             \tag{12}
\]
where \(F,B\) count forward and backward traversals. For (11) alone set \(\epsilon=0\) on the right and require strictness whenever \(B(C)>0\). Every phase solution arises from some such class.

*Proof.* The signed circuit vectors are the circuits of the oriented graphic matroid. Gradients are orthogonal to them, giving necessity. For sufficiency impose the difference constraints with cost \(1/q-a_e\) from \(u\) to \(v\) and \(a_e-\epsilon\) in reverse. A negative closed walk contains a negative simple circuit or a negative immediate backtrack. The former violates (12), and the latter has cost \(1/q-\epsilon\). Shortest distances from an added zero-cost source now give \(f\). Finitely many strict margins permit a common positive \(\epsilon\). Conversely lift the vertex phases arbitrarily to real numbers and subtract their gradient from \(\theta\). The remainder is integral. \(\square\)

For a fixed class the largest lower margin is the minimum of \(1/q\) and the ratios \((F(C)/q-\langle a,C\rangle)/B(C)\) for \(B(C)>0\), subject to the forward-only tests and positivity. A rational Hodge test is useful as well. Let \(P\) be orthogonal projection onto \(\ker d^\top\). For desired turns \(t\) put \(h=P(t-a)\). If \(t_e-1/q\le h_e<t_e\) on all arcs then \(t-h=a+df\) passes (11). This follows since \(I-P\) projects onto gradients. The stronger bound
\[
    \sqrt{P_{ee}}\|h\|_2<\min(t_e,1/q-t_e)
\]
suffices by Cauchy–Schwarz. The exact uniform distance from \(t\) to the class \(a+\operatorname{im}d\) is
\(\max_C|\langle t-a,C\rangle|/|C|\), zero on a forest. Apply the same difference-constraint proof with bounds \(t_e\pm\rho\). The projection and the circuit test use a **marked class**, information absent from an eigenvalue list.

**Theorem 4.2 (weighted CH and rigidity).** If (11) holds on a \(q\)-free graph then \({\rm CH}_w(q)\) holds. For \(n>1\), if some \(w>0\) has every score at least \(W\), the graph is \(I(qd+1,d)\) and \(w\) is constant. In its cyclic order the possible turns are exactly the sums of consecutive positive gaps \(b_i\) with
\[
                      \sum_i b_i=1,\qquad
                      \sum_{s=0}^{d-1} b_{i+s}\le1/q \quad(\forall i).   \tag{13}
\]

*Proof.* A sink settles the inequality and precludes positive equality for \(n>1\). Otherwise fix one maximizing successor \(s(x)\) of largest turn at every vertex. From each root follow \(s\) for \(q\) steps. On the lifted line, the outgoing heads at the \(i\)-th tail fall in the half-open interval from its position, excluded, to the next position, included. The intervals are disjoint and span at most one turn. Their heads miss the root by girth. This is also the positive shortcut argument of Pillar 1, since a path of at most \(q\) arcs with a shortcut has total at most one and a nonzero residue, hence exactly the shortcut turn.

Let \(T_{rx}\) count the first \(q\) tails from \(r\). Then \(T\mathbf1=q\mathbf1\) and \(TA\le J-I\). At a maximum-weight root the sum of the \(q\) scores is at most \(q\max w+q(W-\max w)\). This proves the inequality.

For rigidity choose a stationary probability \(p^\top T=q p^\top\) by averaging iterates. Then \(p^\top(I+qA)\le\mathbf1^\top\), and pairing with the positive law forces equality in every column. Since \(I+qA\equiv I\bmod q\), its determinant and every coordinate of \(\mathbf1^\top\operatorname{adj}(I+qA)\) are \(1\bmod q\). Thus \(p>0\). It follows that \(TA=J-I\), so \(T,A\) are invertible. Applying the identity to \(\mathbf1\) gives constant outdegree \((n-1)/q\). All scores equal \(W\), and invertibility of \(I+qA\) makes \(w\) constant.

Here is a detail needed when phases coincide. The partition of \(V-\{r\}\) forces any other vertex of phase \(\phi_r\) to occur at the right endpoint of a full turn. In that case each chosen step has size \(1/q\). To rule out such ties we use the following short version of [Pillar 3, Theorem 7](../astra_datg3_quiver_path_algebra_nullstellensatz_modq_allq/report.md#51-an-unordered-criterion-with-rigid-equality). Subtract the partitions from \(x\) and \(s(x)\) to obtain
\[
            A_{s^q(x),*}=A_{x,*}+e_x^\top-e_{s(x)}^\top .          \tag{14}
\]
A periodic orbit \(C\) of \(s\) gives \(\mathbf1_C^\top(I+qA)=|C|\mathbf1^\top\) by summing the partitions. Reduction modulo \(q\) implies \(C=V\). Label \(s^j(x)\) by \(jd\bmod n\), possible since \(n=qd+1\). The interval rows obey (14) as \(qd\equiv-1\bmod n\). The difference is invariant under the transitive permutation \(s^q\) and zero in each diagonal coordinate. Thus the graph is the interval.

In that labelling, all steps of size \(s\le d\) have turns equal to sums of \(s\) consecutive step-one turns, by repeatedly using length-two shortcuts. Their total around the step-one cycle is a positive integer \(L\). Summing the step-\(d\) bounds gives \(dL\le n/q=d+1/q\), forcing \(L=1\). This proves distinctness, the unique winding class and (13). Conversely (13) supplies the phases by integration. \(\square\)

### 4.1. A frustrated sheaf can still certify the inequality

**Corollary 4.3.** On a weakly connected graph with edges prescribe turns \(0<t_e<1/q\), put \(\beta=\min_e\min(t_e,1/q-t_e)\), and let \(\Delta\) be the underlying diameter. Set \(\lambda=\lambda_{\min}(L_0)\) for these unit gains and unit conductances. A sufficient condition is
\[
 r=n^{-1/2}-\sqrt{\Delta\lambda}>0,\qquad
                 \sqrt\lambda<2r\sin(\pi\beta).                    \tag{15}
\]
One may replace \(\lambda\) by the energy of any unit test vector.

*Proof.* For a unit ground vector \(f\), some modulus is at least \(n^{-1/2}\). The reverse triangle inequality and Cauchy–Schwarz along shortest undirected paths give \(|f_x|\ge r\). An edge phase error of absolute circular size \(b\le1/2\) costs
\[
 (|f_u|-|f_v|)^2+4|f_u||f_v|\sin^2(\pi b).
\]
Thus (15) forces \(b<\beta\) on every edge. The normalized phases of \(f\) satisfy (11). \(\square\)

For example on \(C_m\), \(m=4qk+1\), take all \(t_e=1/(4q)\). The holonomy is nontrivial. The normalized character of frequency \(k\) has energy \(4\sin^2(\pi/(4qm))\). Since \(\Delta\le m/2\), the radius in (15) is at least \((1-\pi/(2\sqrt2 q))/\sqrt m\). The test therefore succeeds for all sufficiently large \(k\) at every fixed \(q\).

### 4.2. Recursive phases and equality in a substitution

At a nonsingleton node of a partition tree, assign a nonconstant phase constant on each child, distinct across children. Require each arc crossing children to advance in \((0,1/q]\). In the quotient put an arrow whenever any such arc occurs. Exclude a quotient \(q\)-cycle entirely of \(1/q\) advances. Shorter quotient returns cannot occur, and a \(q\)-return would use exactly these advances. This last check is essential because projection can create cycles. Continue to singletons.

**Corollary 4.4.** Every such graph satisfies weighted CH. At a strictly positive law attaining equality the graph is an iterated **complete** substitution of tight intervals. The law is obtained by dividing a node's mass equally among its children. Conversely all these substitutions pass the criterion and attain equality with that law.

*Proof.* Apply Theorem 4.2 to the quotient with child masses. Use an internal minimizing row in the selected child and bound its external contribution by the complete join. At positive equality each quotient score must be at least \(W\), by the same argument in each child. The quotient is therefore a tight interval with equal child masses. All internal rows must now score at least the child mass, so induction makes every internal row exact. Missing any external head would make that row strictly deficient. The converse follows by the same score identity. \(\square\)

This uses the substitution principle from [Pillar 1, §7.2](../astra_datg1_glmy_path_homology_and_directed_hodge_allq/report.md#72-an-obstruction-to-positive-forms-that-survives-at-equality). On the modules (3) a single positive closed shortcut cochain is impossible. Cone the internal cycle to an external head and sum the triangle equations to obtain zero total on the rim. Recursive phases permit zero internal turns at the outer scale.

### 4.3. What oriented orthogonality detects

Let \(\partial\) be head-minus-tail incidence and \(B\) have the signed columns \(\mathbf1_P-e_{\rm shortcut}\) of all shortcuts through length \(q\), optionally adding the equal-endpoint diamond differences. Use any matrix \(Q\) with row space \(\ker B^\top\). The vector space of dependencies of its columns is \(\operatorname{im}B\subseteq\ker\partial\). A strictly positive covector of this represented oriented matroid exists exactly when there is no positive circuit, equivalently
\[
                      \operatorname{im}B\cap\mathbb R_{\ge0}^E=\{0\}. \tag{16}
\]
Indeed separate the subspace from the probability simplex. A support-minimal nonzero nonnegative dependence is a circuit, since an independent second relation on its support allows perturbation to a smaller nonnegative support. Every strictly positive covector gives a positive shortcut cochain and the same greedy bound. In contrast, the ordinary graphic covectors are gradients, which cannot be positive on a directed cycle. Moving to the quotient is indispensable. The cone alternative and its signed-filling interpretation are developed in [Pillar 6, §2](../astra_datg6_first_return_cohomology_and_positive_cocycles_allq/report.md#2-two-precedence-digraphs-and-three-alternatives). Condition (12) retains the additional integral period and the quantitative box constraints.

## 5. Three linking problems

Paths may have length zero. Disjointness includes both ends. For \(X,Y\subseteq V\), let \(\Lambda(X,Y)\) be the maximum number of vertex-disjoint paths from distinct members of \(X\) to distinct members of \(Y\). With targets \(B\) fixed this is the rank of the strict gammoid \(M(D,B)\) on \(V\). Distinguish
\[
 \Lambda_{\rm phys}^{\le l}(X,Y)\le
 \Lambda_{\rm time}^{l}(X,Y)\le \min(|X|,|Y|).
\]
The first imposes at most \(l\) arcs on **each** physically disjoint path. The second uses vertices \((v,i)\), \(0\le i\le l\), and transitions \((u,i)\to(v,i+1)\) for \(u=v\) or \(u\to v\). Sources are at zero, targets at \(l\). Waiting is allowed, and capacity is one per space-time vertex. A physical linkage lifts by waiting after arrival. The time problem is a strict gammoid restricted to layer zero. Physical rank is also bounded by \(\Lambda\). Neither unrestricted nor time rank dominates the other in general, as the examples below and a single path longer than the deadline show.

### 5.1. Resolvents, linking systems and the actual dual

Give each arc an independent variable in a matrix \(Z\), zero elsewhere. Over the rational function field of **any** ground field put \(F=(I-Z)^{-1}\), defined since the denominator has constant term one. Then
\[
                         \Lambda(X,Y)=\operatorname{rank} F[X,Y]. \tag{17}
\]
For equal-sized selected ends \(U,W\), Jacobi gives the inverse minor up to sign as
\(\det(I-Z)[V-W,V-U]/\det(I-Z)\). A nonzero permutation term assigns each row a self-pair or an arc. The latter decompose into disjoint paths \(U-W\to W-U\) and cycles, with \(U\cap W\) used trivially. Conversely a linkage gives a term, using self-pairs on unused vertices. Different terms have different arc monomials, since the leftover diagonal assignments are forced. No cancellation occurs even in characteristic two. Taking the largest minor proves (17). A single specialization preserving every nonzero minor exists over any sufficiently large field by avoiding the zeros of the product of the denominator and all nonzero numerator polynomials, using the elementary polynomial root bound. Arbitrary numerical substitution need not preserve rank.

This proves the fixed-target representation by the **rows** of \(F[:,B]\). It also gives [Schrijver's linking-system](https://doi.org/10.1016/0095-8956(79)90011-X) inequality
\[
 \Lambda(X,Y)+\Lambda(X',Y')\ge
 \Lambda(X\cap X',Y\cup Y')+\Lambda(X\cup X',Y\cap Y').
\]
Apply column-rank submodularity to the \(X\)-columns of \(F^\top\) together with the \(V-Y\) identity columns, whose rank is \(n-|Y|+\Lambda(X,Y)\). The same proof works for time rank by taking the analogous resolvent on the layered graph. For a fixed target this gives a polymatroid, with singleton ranks at most one. The [repository Jacobi theorem](../../../LeanCH/DATG/StrongConnThresholdAndFourRegAllQ.lean#L1429) concerns the specific augmented neighborhood minor and rooted connectivity at equal degrees. The full statement (17) here is a paper argument. See also [Pillar 3, Proposition 2](../astra_datg3_quiver_path_algebra_nullstellensatz_modq_allq/report.md#22-exterior-powers-retain-disjoint-paths) for the minor expansion.

For a basis \(U\) of size \(|B|\), the same permutation test says \(V-U\) is matched bijectively to the sets
\[
                         \{v\}\cup O(v),\qquad v\notin B.          \tag{18}
\]
Thus \(M(D,B)^*\) is the transversal matroid presented by (18), in agreement with [Ardila's duality proof](https://doi.org/10.37236/1007). Reversal exchanges the ends of a linkage. It does **not** implement complementation of bases. On \(a\to b\to c\), \(B=\{c\}\), the strict gammoid is \(U_{1,3}\), whose dual is \(U_{2,3}\). In the reversed graph \(\{b,c\}\) cannot both reach distinct targets in \(\{a,b\}\) disjointly.

### 5.2. The deadline at which exchange breaks

**Theorem 5.1 (universal boundary).** On unrestricted digraphs the physical source systems at deadlines zero and one are matroids for every fixed target set. For each \(q\ge2\) there is a strongly connected \(q\)-free digraph with physical augmentation failure at deadline \(q\), even on \(O(r)\) with targets \(I(r)\).

*Proof.* At zero, vertices outside \(B\) are loops and \(B\) is free. At one, match each source in \(B\) only to itself and each other source to its outgoing neighbors in \(B\). Shortening any path starting in \(B\) to length zero is safe, so this is exactly a transversal presentation.

For the counterexample take \(r\to a,b,c\) and \(x,y\to r\), add \(a\to b\), and use private interiors for
\[
        b\xrightarrow{q-1}x,\qquad c\xrightarrow{q-1}x,\qquad
        b\xrightarrow{q}y .
\]
There are no other arcs. Deleting \(r\) leaves a DAG, every vertex belongs to a return through \(r\), and the shortest returns have length \(q+1\). Within \(q\) steps \(a\) must use \(b\) and end at \(x\). Thus \(\{a\}\) and \(\{b,c\}\) are feasible but neither extension of \(\{a\}\) is. The ranks of \(\{a,b\},\{a,c\}\) sum to two, and the intersection and union ranks sum to three. Unbounded paths can send \(a\) to \(y\) while \(c\) uses \(x\). In time layers \(a,b\) can both travel, visiting \(b\) at times one and zero. Removing \(r\) gives a DAG counterexample with the same start and target sets. \(\square\)

For a particular graph, fixed targets and deadline, an exact finite test is submodularity of the physical maximum-cardinality function, equivalently all the two-element diminishing-return inequalities. Indeed the independent sets form a hereditary family. If augmentation fails for \(S,T\) with \(|S|<|T|\), adding each \(t\in T-S\) singly leaves \(r(S)\) unchanged. Submodularity would then give \(r(S\cup T)=r(S)\), impossible. This is a test, with no efficiency claim. Sections 6 and 7 give structural classifications.

**Lemma 5.2 (time expansion).** Suppose \(|N^+[S]|\ge\min(n,|S|+\kappa)\) for every nonempty \(S\), using closed out-neighborhoods. If \(n\le R+l\kappa\), then any \(R\)-set links to any \(R\)-set in \(l\) time steps with waits. The time matroid for those targets is \(U_{R,n}\).

*Proof.* Delete at most \(R-1\) vertices in the layered graph, \(c_i\) in layer \(i\). Starting with \(R\) sources, the reachable counts satisfy
\[
 m_0\ge R-c_0,\qquad m_i\ge\min(n,m_{i-1}+\kappa)-c_i
      \ge\min(n,R+i\kappa)-\sum_{j\le i}c_j .
\]
These bounds stay positive. At the last layer more than \(n-R\) remain reachable, so a target survives and is reached. Unit vertex splitting and max-flow/min-cut give the linkage. A smaller source set extends to size \(R\). \(\square\)

Strong connectivity after deletion of fewer than \(\kappa\) vertices suffices for the expansion assumption, by deleting the exterior boundary if the closed neighborhood is proper.

## 6. Exact ranks on the tight families

**Theorem 6.1.** For either \(B=O(v)\) or \(B=I(v)\), both unrestricted and physical deadline-\(q\) ranks have the following values.

* On \(I(qd+1,d)\) they equal \(\min(d,|X|)\), even for any consecutive \(d\) targets.
* On \(D_{q,t}\) use block zero for \(v\). For \(B=O(v)\) let \(P\) be block \(t\). For \(B=I(v)\) let \(P\) be block zero. Then the common rank is
\[
                       \min\bigl(|X|,R,K+[X\cap P\ne\varnothing]\bigr). \tag{19}
\]
* Time rank at deadline \(q\) is uniform in both families, even for **arbitrary** targets of cardinality \(d\) and \(R\), respectively.

*Proof of the time assertion.* Removing fewer than \(d\) interval vertices leaves consecutive surviving vertices at forward gaps at most \(d\). On the module removing fewer than \(th\) vertices cannot empty \(t\) consecutive blocks. Complete joins around the surviving blocks give strong connectivity, including motion within a block by going around. Apply Lemma 5.2 with \(\kappa=d,K\), respectively. In the module \(N=qK+h\le qK+R\).

*Physical routing to full blocks.* Unwrap the base into integer blocks
\([-(q-1)t,t]\), with full target blocks \(1,\ldots,t\) and \(h\) vertices per block. The interval itself is the case \(h=1,t=d\). Construct \(K=th\) disjoint tracks, \(h\) per residue modulo \(t\), assigning one vertex per track at every block of its residue and following jumps of \(t\) to the last block. A track containing any selected start is occupied. Send only its **last** start along the remaining suffix. Inject the remaining starts into distinct unoccupied tracks, possible whenever there are at most \(K\) starts. Such a remaining start is at a block \(p\le0\). It jumps to the first slot on its assigned track strictly after \(p\), at distance \(1,\ldots,t\), and follows the suffix. No suffix passes through an earlier start. All paths have length at most \(\lceil(\text{last block}-p)/t\rceil\le q\). This proves the interval result and handles up to \(K\) starts in the module.

*The upper bound for modules.* In the same lift \(B\) consists of the full target blocks and one additional target \(b\) in a block \(A_0\). For incoming targets rotate labels so that \(A_0=t+1\bmod(qt+1)\) is the earliest block of the lift and \(P=A_0\). For outgoing targets \(A_0=0,\ P=t\). The \(t\) blocks immediately preceding \(P\) contain all targets outside \(P\) and intercept any path entering \(P\) from elsewhere. Thus starts missing \(P\) have rank at most \(K\) even with unlimited time.

*The last unit for incoming targets.* Let \(|X|=K+1\) and \(X\cap P\ne\varnothing\). In \(A_0\) choose the selected point nearest to \(b\) going forward around the inner cycle, allowing \(b\) itself. Run to \(b\) in at most \(h-1=q\) steps. This path avoids the other starts. The full-block construction on the remaining starts never enters the earliest block, so there is no conflict.

*The last unit for outgoing targets.* Fix \(y\in X\cap P\) as a trivial path. Write \(a=|X\cap A_0|\), \(c=|X\cap P|\), with \(A_0=0\) and \(P=t\).

1. If \(a+c\le h\), truncate the track ending at \(y\) so it ends at \(b\) in block zero. Match each selected vertex of block zero other than \(b\) to a distinct unselected endpoint of \(P\) on its own track. There are \(h-c\ge a\) available. Fill the remaining track labels arbitrarily. For the \(K\) remaining starts, every start from block zero onward is last on its track. Any displaced start lies strictly before zero and can therefore enter **any** free track, including the truncated one. Use the suffix construction.
2. If \(a+c\ge h+1\), run the nearest selected \(x\in A_0\) to \(b\) internally as above. For the \(K-1\) other starts besides \(x,y\), retain all full tracks of residues \(1,\ldots,t-1\), and take \(h-1\) short tracks pairing \(A_0-\{x\}\) with \(P-\{y\}\). Choose the bijection so every short track has a selected endpoint. Indeed \(a-1+c-1\ge h-1\), so unselected ends on either side can be paired with selected ones opposite. Every free track is full. Keep the last selected start on each occupied track. Remaining starts, including any off-track earlier vertices and duplicates in block zero, can jump to any free full track. No path enters block zero, and a selected point there other than \(x\) is outside the internal path. This includes \(t=1\), when all short tracks are occupied and no extra start remains.

All external path lengths satisfy the same span estimate. Larger sets meeting \(P\) contain a qualifying \(R\)-subset. This proves (19). \(\square\)

**Circuits and polynomials.** Put \(u=x-1,\ v'=y-1\). For the uniform cases of rank \(r\) on \(n\) points the circuits are all \((r+1)\)-sets and
\[
 T_{U_{r,n}}(x,y)=\sum_{s=0}^n\binom ns u^{(r-s)_+}(v')^{(s-r)_+}.
\]
For (19) the circuits are all \(R\)-sets missing \(P\) and all \((R+1)\)-sets meeting \(P\) in at least two points. The rank-generating formula gives
\[
 T_M=T_{U_{R,N}}+(uv'-1)\sum_{s=R}^{N-h}\binom{N-h}{s}(v')^{s-R},
 \qquad \chi_M(\lambda)=(-1)^R T_M(1-\lambda,0).                 \tag{20}
\]
Indeed just the sets of size at least \(R\) missing \(P\) lose one rank. In particular the two neighborhood matroids are isomorphic despite different positions of \(P\). Their common rank on \(O(v)\) when targeting \(I(v)\) is \(R\) because the internal successor lies in block zero.

### 6.1. Arbitrary two targets on the tight interval

**Theorem 6.2 (exact star of failures).** On \(I(2q+1,2)\) normalize any two targets by rotation to \(\{2a,2q\}\), \(0\le a\le q-1\), using the unique odd gap \(2a+1\) from the latter to the former. All singletons link within \(q\). The only physically dependent pairs are
\[
                           \{0,2i\},\qquad 1\le i\le a .           \tag{21}
\]
The physical system is matroidal exactly for \(a\le1\). With one exceptional pair its elements are parallel. With two or more, any two leaves form an independent pair, neither of which can be adjoined to the central singleton.

*Proof.* A forward span through \(2q\) takes at most \(q\) steps. If the two source-to-target intervals can be taken disjoint, shortest monotone paths work. This includes alternating endpoints in cyclic order and a common endpoint when the other route avoids it. The remaining cyclic order after temporary rotation is starts \(0,x\), targets \(y,z\), with \(0<x\le y<z\le2q\). Equality \(x=y\) allows a shared endpoint. Two common endpoints are trivial.

Go from \(0\) to \(x-1\) by shortest jumps. From \(x-1,x\) follow the two parity tracks by twos to \(y-1,y\). Extend the track at \(y-1\) to \(z\) by a shortest path starting with a jump of two to skip \(y\). For opposite parity of \(x,y\) the lengths are \(\lceil y/2\rceil,\lceil(z-x)/2\rceil\). For equal parity they are
\[
 \frac{y-x}{2},\qquad
 \left\lceil\frac{x-1}{2}\right\rceil+\frac{y-x}{2}
                   +\left\lceil\frac{z-y+1}{2}\right\rceil .
\]
Only \(z=2q\) and \(x,y\) both even can exceed the deadline.

In that case \(0\to z\) requires all twos, through \(x\). In the other pairing \(x=y\) is immediately impossible. For \(x<y\) the path from zero to \(y\) must bypass \(x\) via \(x-1,x+1\). The path from \(x\) to \(z\) must therefore take \(x+2\), forcing the first path to \(x+3\) if it continues, and so on. The second path is forced through \(y\). Neither path can wrap, since total progress is at most \(2q\). Thus the exceptional rotation starts immediately after the target preceding the odd gap, exactly the normalization in (21). \(\square\)

This gives exchange failure inside a tight vertex-transitive family whenever \(a\ge2\). It also shows why consecutive targets in Theorem 6.1 carry mathematical content.

## 7. The shortest returns are synchronized

Fix \(r\) and let
\[
 S_i=\{x:\operatorname{dist}(r,x)=i,\ \operatorname{dist}(x,r)=g-i\},
                         \qquad 1\le i\le q .
\]
Every return of length \(g\) visits \(S_i\) at step \(i\), since shortening either side would violate girth. Conversely paths through consecutive layers from \(S_1\) to \(S_q\) close at \(r\). The layers are pairwise disjoint. Equivalently, two such returns meeting at different positive interior times would splice to a shorter one.

**Theorem 7.1 (intersection at any layer).** In the graph on these layers retaining only consecutive forward arcs, fix a layer \(S_j\). On it take the backward gammoid to \(S_1\) in the reversed prefix and the forward gammoid to \(S_q\) in the suffix. Write \(r_-,r_+\) for their ranks. The largest number \(\nu_g(r)\) of length-\(g\) cycles through \(r\) otherwise disjoint is
\[
\begin{aligned}
 \nu_g(r)&=\min_{X\subseteq S_j}\bigl(r_-(X)+r_+(S_j-X)\bigr)\\
         &=\Lambda_{\rm phys}^{\le q-1}(O(r),I(r))
           =\Lambda_{\rm time}^{q-1}(O(r),I(r)).
\end{aligned}\tag{22}
\]
Any internal visit to \(r\), any waiting or any path shorter than \(q-1\) would give a forbidden return. Common independent sets concatenate at their distinct middle vertices, because the two open halves use disjoint layers. Conversely each packing gives a common independent set. This proves (22) by [Edmonds' matroid intersection theorem](https://doi.org/10.1016/S0167-5060(08)70817-3). Equivalently maximize \(\mathbf1^\top z\) on \(z\ge0\) with \(z(X)\le r_\pm(X)\) for all \(X\). The intersection polytope is integral. This special case also follows by prescribing the middle throughputs of an integral split-vertex flow network and projecting. A minimizing partition gives a sharp upper bound on the packing. To see the projection directly, a feasible middle vector must route separately in each half. With demands \(z_x\) on the middle vertices, max-flow/min-cut in either half requires \(z(X)\le r_\pm(X)\) for every \(X\), by minimizing the cut after deciding which demand arcs to cut. The two flows glue at the prescribed throughputs. Projecting the integral flow polytope therefore yields the stated polytope.

Each packed cycle contributes \(k\) distinct vertices to **each** of \(B_k^\pm(r)\) for \(1\le k\le q\). Thus full intersection rank \(|O(r)|\) proves the unweighted PB inequalities at that root. If this holds at every root then \(|I(r)|\ge |O(r)|\) everywhere, with equality by summation. Consequently \(|B_k^+(r)|\ge k|I(r)|\) everywhere and uniform \(p\) passes (2) for every \(k\). For prescribed vertex costs \(w\), replace each layer vertex by \(w_x\) parallel copies for integral \(w\). The same argument yields weighted PB at \(r\) if the capacitated value is at least \(w(O(r))\). Scaling and continuity of the finite minimum of cut costs suffice for real \(w\).

At \(n=qd+1\), \(|O(r)|=d\), full rank forces every \(|S_i|=d\). With these sizes full rank is equivalent to perfect matchings at every consecutive pair. The number of unordered packings of size \(d\) is the product of their adjacency permanents, since the packing recovers each matching.

**Corollary 7.2 (multiplicity beyond rank).** Through a fixed root the counts on (3) are respectively
\[
                              1,\qquad (h!)^{t(q-1)}.             \tag{23}
\]
On the interval, layer \(i\) consists of offsets \((i-1)d+a,\ 1\le a\le d\). The return distance follows by taking ceilings of the forward and remaining spans divided by \(d\). Between consecutive layers the condition is \(b\le a\), forcing the diagonal matching. In the module a length-\(g\) cycle either stays in the root block or projects to a length-\(g\) cycle without internal steps. Thus \(S_i\) consists of the \(i\)-th inner successor and the \(t\) full blocks at offsets \((i-1)t+a\). No consecutive-layer edge can mix the two kinds, since it would extend to a mixed shortest return. The inner edge is forced, while the triangular block pattern permits precisely one arbitrary bijection per equal block label at each transition. This proves (23). Both middle matroids are free in both examples.

The extra step from \(q-1\) to \(q\) is exactly where Theorem 5.1 breaks this synchronization. Conversely, if the girth exceeds \(g\), (22) is zero even when the unrestricted return rank is full, as on a longer directed cycle.

## 8. A sheaf of simultaneous return flows

The last construction uses one root. The issue for a **single dual law** is how to tie the choices at different roots together. We do this by sharing one vertex measure while allowing the flows to depend on the root.

### 8.1. Stalks and the cone alternative

On each arc \(e\) put \(\mathbb R^V\), with coordinates \(f_e^r\) indexed by the root. The stalk at \(x\) is the linear subspace with coordinates \(p_x\), incident copies of the arc variables and slacks \(s_x^r\) for \(r\ne x\), subject to
\[
\begin{array}{rl}
 \displaystyle\sum_{e\ {\rm into}\ x}f_e^r
   =\sum_{e\ {\rm out\ of}\ x} f_e^r &(\text{all }r),\\
 \displaystyle\sum_{e\ {\rm into}\ x}f_e^r+s_x^r=p_x &(r\ne x),\\
                         f_{x\to r}^r=p_x &(x\to r).
\end{array}                                                       \tag{24}
\]
Use the inherited Euclidean metrics, coordinate projections as restrictions and the intersections with the nonnegative orthants as cones. Both restrictions preserve cones. A section identifies the incident copies exactly. In the nonnegative cone, zero \(p\) forces the zero section. We may thus normalize a nonzero cone section by \(p(V)=1\). No constraint sums capacities over \(r\). Each column in (2) needs its own inequality against the **same** measure.

Let \(c_p(r)\) be the maximum mass of returns through \(r\), with each interior vertex \(x\) charged at most \(p_x\) in aggregate. Equivalently link \(O(r)\) into \(I(r)\) in \(D-r\) with vertex capacities \(p\) including the endpoints. Write \(\mathcal C_r\) for all vertex separators of those sets there, allowing endpoints. It includes \(O(r)\) and \(I(r)\).

**Theorem 8.1 (common measure).** The following are equivalent.

1. The sheaf (24) has a nonzero nonnegative harmonic section.
2. Some probability \(p\) has \(c_p(r)=p(I(r))\) for every \(r\).
3. Some probability \(p\) satisfies \(p(C)\ge p(I(r))\) for every vertex \(r\) and every \(C\in\mathcal C_r\).
4. There is a nonzero nonnegative integer multiplicity vector \(a\) such that for every \(r\), in the independent-copy expansion of \(D-r\) by \(a\), all copies of \(I(r)\) are independent in the **reverse** gammoid to the copies of \(O(r)\).
5. There is no nonnegative combination of the row vectors
\[
                         \mathbf1_C-\mathbf1_{I(r)}
                       \quad (r\in V,\ C\in\mathcal C_r)            \tag{25}
\]
that is strictly negative in every coordinate.

Under any of these conditions, (2) holds for a common \(p\) for **every** \(1\le k\le q\). In particular weighted PB, weighted CH and ordinary CH follow.

*Proof.* In (24) the flow into \(r\) is \(p(I(r))\). Decompose a nonnegative circulation into simple directed cycles by repeatedly subtracting the minimum on a positive cycle. Discard cycles missing \(r\). This gives the claimed packing. Conversely saturation of the total incoming capacity saturates each incoming arc in that channel, since its tail has capacity \(p_x\). Put the cycles back into (24) and supply the slacks. Harmonicity is exactly membership in \(\ker\delta\).

By splitting every vertex in \(D-r\) with capacity \(p_x\) and giving the other arcs capacity greater than \(p(V)\), max-flow/min-cut gives \(c_p(r)=\min_{C\in\mathcal C_r}p(C)\). This is the one-root [Pillar 4 return flow](../astra_datg4_beyond_hamidoune_submodular_isoperimetry_allq/report.md#3-rooted-cuts-and-capacitated-returns). The simultaneous inequalities are rational, hence feasible over the rationals whenever feasible. Clear denominators, use integral flow, and assign distinct copies to the visits. The reverse implication follows by projection and normalization. By (18), independence in part 4 can equally be tested by a full matching in the dual presentation after excluding the prescribed independent set from the available transversal elements. Finally, if the convex hull of (25) meets the open strictly negative orthant then no such \(p\) exists. Otherwise separation gives a nonzero nonnegative normal with all row pairings nonnegative. Normalize it. This is the represented sign alternative with the coordinate inequalities included.

For each \(r\), count the first \(k\) interior vertices on each return, then separately the last \(k\). They exist because the length is at least \(q+1\), and in each count the capacity bound gives
\[
           k\,p(I(r))\le p(B_k^+(r)),\qquad
           k\,p(I(r))\le p(B_k^-(r)).                             \tag{26}
\]
The first of these is precisely the PB dual in (2). \(\square\)

A useful exact loss formula for an optimal saturated family of cycles of masses \(a_\gamma\) is
\[
 1-p_r-q p(I(r))
 =\sum_{x\ne r}\left(p_x-\sum_{\gamma\ni x}a_\gamma\right)
     +\sum_\gamma a_\gamma(|E(\gamma)|-q-1).                       \tag{27}
\]
Thus a tight column uses only shortest returns and consumes all positive exterior capacity. For strictly positive \(w\) attaining equality, every column is tight by pairing. On that face the common-measure problem reduces to the synchronized intersections of §7 with a single multiplicity vector.

### 8.2. Composition, an explicit family, and a strict limitation

**Proposition 8.2 (exact substitution rule).** In \(G=H[G_i]\) put \(a_i=p(V_i)\). At \(x\in V_i\),
\[
 c_p^G(x)=c_{p|V_i}^{G_i}(x)+c_a^H(i),\qquad
 p(I_G(x))=p(I_{G_i}(x))+a(I_H(i)).                               \tag{28}
\]
Consequently a law is feasible exactly when its block masses are feasible on the base and the conditional laws are feasible in each positive-mass block. Zero-mass blocks impose no inner condition.

*Proof.* For an upper bound, separate internal cycles from those leaving \(V_i\). In an external cycle retain the excursion from its first exit to its first reentry, compress repeated blocks and erase loops away from \(i\). It charges each retained exterior block at most its total original charge. For the lower bound, lift a base packing to \(x\) using complete joins, distributing each visit to a positive-mass block according to its conditional law, independently along the path. Add an inner packing. The two use disjoint interior resources. The second identity is immediate, and the two deficits on the right are nonnegative separately. This also proves the zero-cost case of the additive value in [Pillar 4, §3.2](../astra_datg4_beyond_hamidoune_submodular_isoperimetry_allq/report.md#32-substitution-is-additive-for-rooted-minimum-cuts). \(\square\)

Uniform measures on both models (3) work by (23). Products of the uniform node laws work on arbitrary iterated tight substitutions, even with unequal block sizes. At every node each child receives equal total mass, so (28) gives (24) at the leaves and all columns of the CH dual are tight. These certificates allow nonconstant vertex masses and unbalanced degrees.

**A support on a cycle.** Let \(C\) be a simple directed cycle. For every \(y\), mark the positions of \(I(y)\cap C\). Whenever there are marks require that each open cyclic gap between consecutive marks contains \(y\) itself or a vertex of \(O(y)\). With one mark take the full open circuit back to it. Then uniform mass on \(C\), zero off it, passes Theorem 8.1. Indeed, for each gap begin at an out-neighbor of \(y\) there and follow the rim to the ending mark. If the selected position is \(y\), begin with its next rim vertex. In this case the next vertex cannot be the ending mark by orientation. When \(y\) is on the rim choose \(y\) in its own gap, so no path passes through the root. The paths are disjoint and cover all demanded marks. For instance retain a bare \(g\)-cycle and add arbitrarily many private detours \(x_i\to z\to x_{i+1}\) with arbitrary multiplicities by edge. This gives strong irregular examples. More arcs among the added vertices are allowed provided the girth hypothesis persists.

**Theorem 8.3 (a strict separation).** For every \(q\) there is a strong bipartite \(q\)-free graph passing (2) for every \(k\le q\) with a common law, while (24) has only the zero nonnegative section.

*Proof.* Put \(m_0=2q+1\). With indices modulo \(m_0\) take
\[
                a_i\to b_i,b_{i+1},\qquad b_i\to a_{i+1}.
\]
The \(+1\) two-step moves give strong connectivity. Each pair of steps advances by one or two indices, excluding short returns. Give all \(b_i\) equal mass and the \(a_i\) zero mass. Only the columns \(a_i\) have positive demand, one unit before normalization. At length \(2s+1\) from \(a_i\) the reachable \(b\)-indices have offsets \(s,\ldots,2s+1\). Their union through length \(k\) has at least \(k\) distinct elements. This proves (2).

Any putative (24) requires \(p(I(y))\le p(O(y))\) at every root. Summing over the \(b_i\) gives \(2\sum_i p_{a_i}\le\sum_i p_{a_i}\). Hence \(p\) is supported on the independent \(b\)-side. A return to \(a_i\) cannot use only \(b\)-vertices internally, since there are no digons or same-side arcs. Thus \(p(I(a_i))=0\) for every \(i\), impossible. \(\square\)

## 9. Matroid intersection for fractional row packing

The return sheaf charges the vertices **on a path**. A second application of intersection charges **every head of a selected row**. Throughout this section assume no sink. At a root \(r\) put
\[
    C_r=\{r\}\cup B_{q-1}^+(r),\quad H_r=B_q^+(r),\quad
    T_y=I(y)\cap C_r\quad(y\in H_r).
\]
All heads of centers in \(C_r\) belong to \(H_r\). Discard empty traces and retain one representative of each distinct inclusion-maximal trace. Write \(\mathcal T_r\) for this family. The rooted packing value is
\[
 \nu_r=\max_{\ell\ge0}\{\ell(C_r):\ell(T)\le1,\ T\in\mathcal T_r\}
     =\min_{a\ge0}\left\{\sum_T a_T:
                    \sum_{T\ni x}a_T\ge1,\ x\in C_r\right\}.        \tag{29}
\]
Finite linear programming duality gives equality. Moving price from a smaller trace to a containing maximal one preserves feasibility. Every center is covered by some trace.

As in [Pillar 4, Theorems 4–5](../astra_datg4_beyond_hamidoune_submodular_isoperimetry_allq/report.md#4-packing-outgoing-rows-in-balls), \(\nu_r\ge q\) implies \(|H_r|\ge qd\) by counting head loads. If all roots pass, take a maximum-weight root and a packing of mass exactly \(q\). Its weighted sum of row scores is bounded by \(q w_r+q w(H_r)\le qW\), proving weighted CH. Stronger still, stack the mass-\(q\) rows in \(L\) and take \(p^\top L=q p^\top\) for a stationary probability. Then \(LA\le R_q\) implies \(q p^\top A\le p^\top R_q\), a **forward** ball conclusion. For backward PB one can use uniform \(p\) if \(|H_r|\ge q|I(r)|\) at every root, in particular on doubly regular graphs passing (29).

### 9.1. A bound on the second integral cover

For a positive integer \(b\), let \(\tau_b(r)\) be the minimum of \(\sum a_T\) over nonnegative integer covers with demand \(b\) at every center. Then \(\nu_r=\inf_{b\ge1}\tau_b(r)/b\), attained by clearing an optimal rational denominator. The usual transversal-walk proof gives \(\tau_1\ge q\). After choosing a hitting set, take \(q\) successive steps into it. A repetition would be forbidden.

**Lemma 9.1.** At every root of every sinkless \(q\)-free digraph,
\[
                              \tau_2(r)\ge2q .                    \tag{30}
\]

*Proof.* We use the repository's [degree-two pointwise growth theorem](../../../LeanCH/DATG/ParabolicAndPKER.lean#L2277), also given with a [paper proof](../neon_closure_gate3_allq_pb_gbar/report.md#11-theorem-g3-1-all-k-delta-ge-2-pointwise-ball-growth-theorem). It states that minimum outdegree at least two in a \(k\)-free digraph gives at least \(2k\) distinct positive-length forward endpoints through radius \(k\) from **each** root. The pointwise quantifier is important.

Give the representative target \(y\) of trace \(T\) precisely \(a_T\) independent copies. Keep a single root \(r\), which is outside \(H_r\), and lift the induced arcs by complete joins between copies. Any vertex reached in fewer than \(q\) steps, including the root, projects to a center. Its outdegree in this graph is at least two by the demand constraints. Where the degree is smaller, add two outgoing arcs into the first layer of a disjoint directed cycle of \(q+1\) independent pairs with full forward joins. No arc comes back from this auxiliary graph. The resulting graph is \(q\)-free by projection and has minimum outdegree two. No new vertex can be reached from \(r\) within the deadline. The pointwise theorem therefore gives \(2q\le\sum a_T\). \(\square\)

The same proof works for any integral demand \(b\) **provided** the corresponding pointwise \(bq\) growth theorem holds. Section 9.3 shows why arbitrary \(b\) cannot be inserted here.

### 9.2. Odd cycles of traces and primitive circuits

**Theorem 9.2 (two maximal traces per center).** Suppose each center of \(C_r\) belongs to at most two members of \(\mathcal T_r\). Then \(\nu_r\ge q\). If this condition holds at every root, weighted CH follows, and on doubly regular graphs weighted \({\rm PB}(k)\) follows for every \(k\le q\).

*Proof.* Form a multigraph with the maximal traces as vertices. For each center \(x\) insert an edge between its two traces. If it has one, make the other end a private dummy. Create left and right copies of the vertices and insert both orientations of each edge from left to right. A matching is common independence for the two partition matroids by left and right endpoints. If its maximum size is \(m_*\), then
\[
                  m_*=\min_{S\subseteq E'}\bigl(
                   |\operatorname{left}(S)|+
                   |\operatorname{right}(E'-S)|\bigr)=2\nu_r.      \tag{31}
\]
Here \(E'\) is the set of oriented copies. The minimum is the vertex-cover number, by assigning every edge to a covering endpoint. Equality with the maximum is bipartite matching duality or Edmonds' theorem. To see the last equality, duplicate any fractional row packing in both orientations. The dummy constraints hold since each row belongs to an actual trace. The resulting fractional matching has twice the value and the bipartite matching polytope is integral by unit flow. Conversely project any matching by assigning half a unit per chosen orientation to its center. At most two copies of any trace are used.

A vertex cover of the double graph gives an integral double cover in (29). Map both copies of a trace to that trace and each dummy to the real trace of its edge. Each center's two oriented edges have disjoint endpoint copies, so covering both supplies at least two units counting multiplicity. Lemma 9.1 forces \(m_*\ge2q\). Choosing just \(2q\) edges gives a half-integral certificate of mass \(q\). For smaller radii, restriction to the smaller center set can only remove or identify maximal traces through a given center. Indeed every smaller maximal trace lifts to the restriction of a larger maximal one. Apply the argument with \(k\) in place of \(q\) and use the uniform backward dual above, with radius one immediate by regularity. \(\square\)

**Beyond the bipartite and nested tests.** Take \(q+1\) cyclic layers, each with three nonempty independent cells. Join each cell to the two differently labelled cells in the next layer, completely. Arbitrary cell sizes are allowed. The graph is strong and \(q\)-free. A closed ball of radius \(q-1\) contains its root, two cells on the next layer and all cells at distances \(2,\ldots,q-1\). Traces from different layers are disjoint. On each full layer the three two-cell unions form a triangle of maximal traces. There can be no first elimination point in such a layer at which the incident traces are nested. Thus for \(q\ge3\) both earlier trace tests of Pillar 4 fail. The fractional optimum is
\[
                        2+\tfrac32(q-2),
\]
one on each of the first two layers and \(3/2\) on each full layer by adding the three pair bounds and taking half per cell. This separates hypotheses. The example itself also admits an integral packing of \(q\) rows.

**Theorem 9.3 (a necessary dependence for failure).** If \(\nu_r<q\), there exists a nonsingular square submatrix \(H\) of the center-by-maximal-trace incidence matrix such that
\[
 t=H^{-1}\mathbf1>0,\qquad \mathbf1^\top t<q,\qquad
 b=\min\{j\ge1:jt\in\mathbb Z^{\dim H}\}\ge3,\quad b\mid|\det H|. \tag{32}
\]
At least one row of \(H\) has at least three ones. The columns of \([H\mid-\mathbf1]\) give a positive circuit with primitive integral coefficients \((bt,b)\). In particular weighted CH holds if every root has all nonsingular square trace minors of absolute value at most two. It suffices to check those with positive \(H^{-1}\mathbf1\).

*Proof.* Take an optimal vertex of the covering LP. On its positive support the tight center equations have full column rank, since otherwise a sufficiently small perturbation in either direction preserves feasibility. Select a square independent subfamily. Clearing denominators gives an integral cover on **all** centers because this vector came from the full LP. A denominator one or two contradicts (30) after multiplying the prices to demand two. Cramer's rule gives divisibility. If each row has at most two ones, all equations read \(t_i=1\) or \(t_i+t_j=1\). Propagate a value and its complement along each component. Uniqueness requires a pinned value or an odd cycle forcing \(1/2\). This contradicts (32). Invertibility and strict positivity give a one-dimensional dependence with every coefficient nonzero, hence a circuit. Its primitive vector cannot split into two nonzero integral feasible multicovers on that support. Each summand would have to satisfy equality in all chosen rows and hence be proportional to the same vector. \(\square\)

Signs detect the positive circuit. The denominator and total price require the actual representation. An arbitrary low-price submatrix without feasibility on the omitted centers is insufficient to disprove the packing.

There is also a support constraint. Keep \(r\) and the positive-price representatives of a failing optimum, with their induced arcs. In this graph some distance layer among \(1,\ldots,q\) has price below one. Every vertex of the preceding closed ball has an outgoing head in the same closed ball, since its positive-price heads together cost at least one. Thus the support contains a directed cycle of length at least \(q+1\), avoiding \(r\). If the support has just \(q+1\) vertices they form a chordless cycle. Every cycle vertex in that ball then forces its sole priced successor to cost at least one, impossible. Consequently at least \(q+2\) positive columns are needed.

### 9.3. The first bad denominator can be arbitrarily late

**Theorem 9.4.** For any \(L\ge q+1\) there is a strong \(q\)-free graph with a root satisfying
\[
                  \tau_b(r)=qb-\lfloor b/L\rfloor\quad(b\ge1),
                   \qquad \nu_r=q-1/L.                            \tag{33}
\]
The graph itself satisfies weighted CH.

*Proof.* Take a chain \(r=v_0\to\cdots\to v_{q-2}=z\), possibly with \(r=z\). Send \(z\) to every point of a directed \(L\)-cycle \(Y\). Each cycle point also sends to a common vertex \(u\). Return from \(u\) to \(r\) by a private chain of \(q\) arcs. Every cycle either is the rim or uses the long return. The centers at \(r\) are the prefix chain and \(Y\). All constraints below are actual trace constraints.

The \(q-2\) prefix heads cost at least \(b\) each. If \(u\) has price \(c\), we may assume \(0\le c\le b\). The price on \(Y\) must total at least \(b\), and each coordinate must be at least \(b-c\). Thus the remaining minimum cost is
\[
                 \min_{0\le c\le b,\ c\in\mathbb Z}
                          \{c+\max(b,L(b-c))\}
                       =2b-\lfloor b/L\rfloor .
\]
Indeed set \(j=b-c\). For \(j\le b/L\) the cost decreases with \(j\), and above it the cost increases, with the next integer costing at least as much as \(\lfloor b/L\rfloor\). The floor choice is attained by distributing \(b\) units over the rim with each coordinate at least that floor. Fractionally at demand one the optimum is \(1/L\) per rim point and \(1-1/L\) on \(u\). After a permutation the nontrivial tight block is
\(\left(\begin{smallmatrix}\mathbf1^\top&0\\I&\mathbf1\end{smallmatrix}\right)\)
of absolute determinant \(L\).

Finally the \(q+1\) tails consisting of \(u\), all \(q-1\) private return interiors and \(r\) have disjoint outgoing sets. The uniform law on these tails gives \((I+qA^\top)p\le\mathbf1\), as each column receives at most one head contribution and one diagonal contribution. This proves the last assertion. \(\square\)

Thus bounds on any fixed finite list of multiplicities cannot replace the full covering LP, even at fixed \(q\). The example is a failure at a root. The global dual can ignore that root's packing problem.

## 10. What a minimal obstruction would have to satisfy

Here the quantifier is over **all graphs at a fixed \(q\)**. Universal ordinary and weighted CH are equivalent. Indeed, perturb a strict weighted failure to a positive rational one and clear denominators to obtain positive integers \(a_i\) with \((I+qA)a>\mathbf1\sum a_i\). Substitute into \(i\) the interval of size \(qLa_i+1\) and outdegree \(La_i\). Every new outdegree in block \(i\) is at least \(L((I+qA)a)_i\), while the order is \(qL\sum a_i+n\). Taking \(qL>n\) violates ordinary CH. This is the [Pillar 3 scaling argument](../astra_datg3_quiver_path_algebra_nullstellensatz_modq_allq/report.md#1-the-two-targets-and-the-equality-face). It does not identify the two assertions on a single graph.

**Proposition 10.1 (two directions of obstruction).** Suppose weighted CH fails, and take a failing graph of smallest order at this cutoff. Write \(M=I+qA\). Then the graph is strong and has no proper module of size at least two. There are positive probability vectors \(w,p\) and \(v>1\) with
\[
          Mw=v\mathbf1,\qquad M^\top p=v\mathbf1.                  \tag{34}
\]
In the forward direction every root \(r\) with \(w_r>\max w-(v-1)\) satisfies
\[
                \nu_r\le q\,\frac{1-w_r}{v-\max w}<q.              \tag{35}
\]
Consequently at every such root there must be a circuit as in (32) with at least \(q+2\) priced trace columns. Their representatives contain a directed cycle. The reverse direction obeys the same requirements with \(p\) in place of \(w\). Each direction also requires a nonnegative combination of (25) strictly negative in every coordinate and a failure of (12) for every integral class and positive margin.

*Proof.* A proper terminal strong component would inherit a strict failure by restriction of the weights. A module can be collapsed to a single vertex, with the quotient realized by deleting all but one of its members. The smaller quotient and the module both pass by minimality, contradicting the two-stage score calculation of Corollary 4.4, which uses only the two weighted inequalities.

By finite minimax take maximizing column and minimizing row probabilities in the game with payoff \(M\). Its value \(v\) exceeds one. Every maximizing law has full support, since its restriction to a proper support would still fail. Hence every column has expected score \(v\) against \(p\). Inverting \(M^\top\) shows \(p>0\) by the same cofactor congruence as in Theorem 4.2. This forces equality in every row too. In particular the reversed graph fails strictly at law \(p\). This equalizer argument is consistent with [Pillar 3, §1](../astra_datg3_quiver_path_algebra_nullstellensatz_modq_allq/report.md#1-the-two-targets-and-the-equality-face).

For a root \(r\), price each target \(y\in H_r\) at \(q w_y/(v-\max w)\). Each center \(x\) sees total price \((v-w_x)/(v-\max w)\ge1\). The total price is at most the first bound in (35), since \(r\notin H_r\). Apply Theorem 9.3 and the support argument following it. Apply the same reasoning to \(D^{\rm rev}\), using (34). The last alternatives follow from Theorems 8.1 and 4.2. \(\square\)

These conditions explain a remaining difficulty. The two equalizers tie together the forward and reverse price obstructions, but a low-price circuit at one root need not control another root. The examples (33) have such circuits without a global failure. The return-flow cone can also be empty in a graph with a common PB law. A proof that the joint requirements of Proposition 10.1 are incompatible with girth would prove CH. No such incompatibility is proved here. Weighted \({\rm PB}(q)\) would in addition require charging only the actual backward ball at the chosen vertex.

## 11. Finite verification and reproducibility

Run from the repository root.

```bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg9_directed_sheaves_and_gammoids_allq/verify_astra_datg9.py
```

The script uses only the Python standard library. It works over integers, rational fractions, integer Laurent coefficients and rational cyclotomic quotients. It builds its own graphs, enumerates paths with vertex masks, splits vertices for integral flow, and uses an independent bipartite augmenting-path routine. It writes no files. The supplied command exited with status 0 and no warnings. A separate run of the same script and flags under GNU time measured **21,680 KiB** peak resident size. The memory figure is specific to this run.

| Check | Finite scope |
|---|---|
| Direction and cohomology | Ten Hodge-collision pairs, \(2\le q\le6,\ t=1,2\). Real second moments, Laurent coefficients of \(\operatorname{tr}K_0^4\), kernel ranks, generating shortcut triangles and three determinant evaluations per cycle module. The unequal nonregular Schur example uses \(N+1\) arguments. |
| Interval spectra | Twelve full characteristic polynomials at gain \(2/3\), \(2\le q\le5,\ 1\le d\le3\). At \(n+1\) distinct arguments, the character product modulo the cyclotomic polynomial agrees with exact elimination. |
| Ordered and signed sections | 378 roots for the discount iteration and extremal windows. All four-vertex orientations with missing edges, two integral representatives and three cutoffs give 4,374 comparisons of circuit feasibility with difference constraints, 2,705 feasible and 1,669 infeasible. This last test concerns (12) itself and includes graphs outside the girth hypothesis. |
| Strict duality | 51,030 comparisons over all \(3^6\) labelled oriented graphs on four vertices, all targets and all candidate bases. |
| Model ranks | 49,124 source-set tests counting both targets and repeated samples. Parameter pairs \((q,t)=(2,1),(2,2),(3,1),(4,1),(5,2),(7,1)\). All source sets through target size for order at most 16, larger ranks there by deletion, plus circuits and three Tutte evaluations. Deterministic samples on larger graphs. Physical enumeration only for order at most 20. Layered flows are sampled separately. Middle-layer partitions and matching permanents are checked for degree at most eight. |
| Deadline failures | 12,815 source pairs over all rotationally normalized two-target cases on \(I(2q+1,2)\) for \(2\le q\le12\), and eleven strong neighborhood examples. |
| Returns | 382 roots on rim detours and unequal substitutions, with separate zero-cost additivity checks. Seven bipartite examples check the PB dual, the summed cut coefficients and vanishing return capacity on the indicated support. |
| Trace intersection | 380 roots of unequal three-cell layer examples. Sixteen families of multicover optima use dynamic programming through demand \(2L\) and exact determinants of the tight matrices. |

The polynomial tests certify their specified finite instances. The quantifiers over \(q\), dimensions, weights and arbitrary digraphs in the theorems rest on the proofs. No numerical eigensolver, solver tolerance, loop over a few cutoffs or isolated Lean declaration is used to infer a universal conclusion.
