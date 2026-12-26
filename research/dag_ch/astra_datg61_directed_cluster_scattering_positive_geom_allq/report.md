# Cluster walls, directed flows and the canonical form of a score game

**Directed Algebraic & Topological Graph Theory · Pillar 61**  
**All integer cutoffs \(q\ge2\)**

## Abstract

A quiver without a directed closed walk of length at most \(q\) has a particularly simple quantum wall product through total degree \(q\). Its coefficients forget every orientation. In the next degree each shortest possible cycle contributes a universal subtraction. Individual walls retain much more information. For a squarefree normal of degree at most \(q\) the classical logarithmic multiplicity is the number of vertices of a directed flow polytope. We compute opposite-chamber theta coefficients, including the first cycle correction, and identify a reciprocity with cluster variables from acyclic sweeps.

For lexicographic substitution we describe links by tropical evaluation, characterize reddening by one contiguous word per child, and bound the number of crossings that a green path must spend between children. On a directed \(m\)-cycle restricting every crossing to a singleton normal changes the shortest reddening length from \(2m-2\) to \(3m-4\). A binomial formula gives an infinite green path on every tight interval of step bound at least two and in every nontrivial cycle tower of height at least two.

The projective polytope of simultaneous lower bounds on scores has first positive diagonal pole at the minimax value. Its order measures the dimension of the optimal dual face. At a fully supported saddle the leading coefficient contains the absolute score determinant. We give two sufficient conditions for weighted Caccetta–Häggkvist, one by tropical evaluation on trees of walks and one by comparison of canonical coefficients. Both have exact equality tests and both apply to strong prime irregular nonnormal families outside the companion, finite-mutation, short-reddening and nonwild classes. Finally, for each \(k\ge q\) a pair with different equality status agrees on every induced seed deck through \(k\), on a labeled determinant pencil and on the labeled quantum coefficient array through \(q+1\). The decks first differ at \(k+1\).

## 1. Objects, conventions and scope

Let \(D=(V,E)\) be finite, simple, nonempty and loopless, \(n=|V|\), and \(q\) an integer at least two. Write \(g=q+1\). Throughout, \(\mathrm{QFree}(q)\) excludes positive closed directed walks of length at most \(q\). An innermost repetition cuts out a directed cycle, so this says precisely that directed girth is at least \(g\), with infinity allowed. In particular there are no digons. We use tail rows \(A_{ij}=[i\to j]\), the skew exchange matrix \(B=A-A^\top\), \(M=I+qA\), and the probability simplex \(\Delta_V\). For a vector, signs and inequalities are coordinatewise. The game is
\[
 v_q(D)=\max_{w\in\Delta_V}\min_i(Mw)_i
       =\min_{p\in\Delta_V}\max_j(M^\top p)_j .                   \tag{1.1}
\]
Indeed the convex hull of the columns is disjoint from the open orthant strictly above the first optimum. A separating normal pointing into the orthant is nonnegative by unboundedness and normalizes to a row law attaining the reverse inequality. The other inequality follows by averaging. All optima exist by compactness. We have \(v_q(D)\ge1/n\). The weighted assertion is \(v_q(D)\le1\), equivalently \(\min_i(Mw)_i\le\sum_i w_i\) for all nonnegative weights. The uniform column law then gives the literal assertion on this graph,
\[
                 n\ge q\delta^+(D)+1.                              \tag{1.2}
\]
We use the name \(\mathrm{LiteralAllQCH}(q)\) for the universal quantification of (1.2) at the given cutoff.

In \(R[H_1,\ldots,H_m]\) take disjoint nonempty children, their internal arrows and all arrows from child \(i\) to child \(j\) when \(i\to j\) in \(R\). A cyclic walk meeting several children projects, on erasing internal steps, to a positive closed walk in \(R\). Every base cycle lifts on representatives, and every child embeds. Thus the girth is the minimum of the constituent girths. The first node distinguishing two leaves determines their incidence, which proves associativity up to relabeling. These are the operations of [Pillar 15, §1](../astra_datg15_operadic_substitution_and_grand_allq_unification/report.md). Write \(C_m\) for a directed cycle, \(m\ge g\), and \(I(n,d)\) for steps \(1,\ldots,d\) on \(\mathbb Z/n\). At \(n=qd+1,\ d\ge1\) a walk of at most \(q\) steps cannot wrap and \(q\) full steps followed by one unit step give a \(g\)-cycle. We call these intervals tight. All graph assertions concern the indicated initial graphs. Intermediate exchange matrices and auxiliary subsets used in proofs need not themselves describe strong graphs.

### 1.1. Relation to previous results

* [Pillar 43, §§6–8](../astra_datg43_total_positivity_talaska_immanants_quiver_mutation_allq/report.md) gives the mutation dichotomy of tight intervals, the first cyclic sweep of pivot columns, and the unconstrained shortest cycle word. We use those as reference points. The new length question in §3 fixes the allowed normals. The all-word formulas of §2 and the special paths of §3 distinguish the full coefficient pattern from the exchange matrix alone.
* [Pillar 36](../astra_datg36_directed_representation_theory_quivers_king_stability_allq/report.md) treats modules over the path algebra truncated at path length \(g\). The grading of §§4–5 is by **total dimension**. The two truncations agree on the representation counts needed through degree \(q\). We calculate the next correction directly, without assuming that an arbitrary cyclic stability diagram agrees with the cluster diagram.
* [Pillar 19](../astra_datg19_polyhedral_tropical_ehrhart_lorentzian_allq/report.md) analyzes packing and covering sections. The packing body appears here as a dual section of a projective polytope. Its canonical form on the primal side gives a rational function in all score coordinates. The derivative tests in §8 and the transfer of the whole function in §7 use this additional structure.
* The general cluster foundations used below are stated with sources where applied. In particular the fan and the surface model are standard theorems. We prove the graph-specific formulas and bounds. The finite scattering calculation is given directly, including the signs of multiplication and the stability convention. The last section records which finite instances have been checked independently.

The route to the first certificate is (3.2), (5.9), (8.2) and the exact load identity (8.5). The second follows from (6.3), (8.6) and positive association. Neither route assumes the weighted inequality on smaller graphs.

## 2. The cluster complex under substitution

### 2.1. Conventions and general words

Write \(B=A-A^\top\), so \(b_{ij}>0\) means \(i\to j\). Only initial quivers are subject to the graph hypotheses. Mutation acts on integral matrices and can leave that class. We use the principal extension \(\begin{pmatrix}B\\I\end{pmatrix}\), initial mutable variables \(x\), coefficient variables \(y\), and initial matrices \(C=G=I\). The columns of \(C\) are the bottom columns of the current extension. A green pivot has a nonnegative column, a red pivot a nonpositive one. A reddening word ends with all columns red. It is maximal green if each pivot was green.

Here are the standard cluster results used in these two sections. We use [Fomin–Zelevinsky's separation formula](https://arxiv.org/pdf/math/0602259), [sign coherence, positivity and the cluster fan of Gross–Hacking–Keel–Kontsevich](https://arxiv.org/pdf/1411.1394), and [Nakanishi–Zelevinsky tropical duality](https://arxiv.org/abs/1101.3736). For a skew-symmetric exchange matrix every \(c\)-column has one weak sign and is nonzero, \(G=C^{-\top}\), the cones on subsets of the columns of common \(G\)-matrices form a fan realizing the cluster complex, and the variable at slot \(j\) is
\[
 X_j=x^{g_j}F_j(\widehat y),\qquad
 \widehat y_a=y_a x^{B_{\bullet a}},\qquad
 h_j(u)=\max_{m\in\operatorname{supp} F_j}\langle u,m\rangle .
 \tag{2.1}
\]
Here \(g_j=G_{\bullet j}\), \(F_j=X_j|_{x=1}\) is a polynomial with nonnegative integer coefficients and constant term one, and \(h_j\) is its max-plus tropicalization. The denominator vector records negatives of the minimum exponents of the initial \(x\)'s, so initially \(d_j=-e_j\). Independence of the coefficient monomials in (2.1) gives
\[
 (d_j)_a=-G_{aj}+h_j(B_{\bullet a}).
 \tag{2.2}
\]
The initial mutation at \(k\) has \(F'_k=1+y_k\), \(g'_k=-e_k+\sum_{k\to j}e_j\), \(d'_k=e_k\), \(c'_k=-e_k\) and \(c'_j=e_j+[b_{kj}]_+e_k\) for \(j\ne k\). Thus the labeled first \(g\)-rays already see every arrow. Sign coherence holds far beyond the girth range.

For an arbitrary word let \(b\) denote the current mutable matrix, \(c_k=C_{\bullet k}\), \(\epsilon=\operatorname{sign}(c_k)\), \(p=\epsilon c_k\). With \(E\) the identity except that \(E_{kk}=-1\) and \(E_{ki}=[\epsilon b_{ki}]_+\) for \(i\ne k\), the updates are
\[
 \begin{aligned}
 C'&=CE,\qquad G'=GE^\top,\qquad b=C^\top B C,\\
 F'_k F_k&=\prod_i F_i^{[\epsilon b_{ki}]_+}
       + y^p\prod_i F_i^{[-\epsilon b_{ki}]_+},\\
 h'_k(u)+h_k(u)&=\max\left\{
 \sum_i[\epsilon b_{ki}]_+h_i(u),\ 
 \langle p,u\rangle+\sum_i[-\epsilon b_{ki}]_+h_i(u)\right\}.
 \end{aligned}\tag{2.3}
\]
Other \(F,h\) are unchanged. Indeed rectangular mutation negates the pivot row and column and adds \([b_{ik}]_+[b_{kj}]_+-[-b_{ik}]_+[-b_{kj}]_+\) elsewhere, with the same rule for coefficient rows. Sign coherence gives the displayed update of \(C\), expansion gives \(b'=E^\top bE\), and \(E^2=I\) gives the dual update. The binomial is exchange at \(x=1\). Taking maximal weights proves the last equality by positivity.

For a substitution \(D=R[H_1,\ldots,H_m]\) write \(z_i\) for a vector's restriction to block \(i\), and \(\bar z_i=\mathbf1^\top z_i\). To compute any current entry between columns \(z,z'\) of \(C\), use
\[
 z^\top B z'=\bar z^\top B_R\bar z'+
        \sum_i z_i^\top B_{H_i}z'_i .
 \tag{2.4}
\]
This follows by expanding each complete rectangle of arrows. It iterates down any substitution tree. Equations (2.2)–(2.4), initialized by \(h=0\), give a word test even for interleaving across children. They specify all cones by taking the images of coordinate faces under the successive \(G\)'s. For an edgeless quotient one obtains the join of child complexes and direct product of fans, since words on different blocks commute and update disjoint data. As soon as there is a quotient edge the first mutation formula rules out this coordinate product, and the link on an adjacent pair has the pentagon of type \(A_2\) instead of a square.

For clarity we record a finite sum version for general words, following the product and expansion method of [Lin, Musiker and Nakanishi](https://arxiv.org/abs/2112.11839). For pivots \(k_1,\ldots,k_l\) use subscripts \(t\) for the data **before** step \(t\). Put
\[
 m_{s,i}^{(r)}=(e_{k_s}^\top E_{s+1}^\top\cdots E_r^\top)_i,\qquad
 a_{ts}=-\epsilon_t\sum_i (b_t)_{k_t i}m_{s,i}^{(t-1)}\quad(s<t). \tag{2.4a}
\]
With \(H=h_j(\mathbf1)\) at the endpoint one has
\[
 F_j=\sum_{\substack{v\in\mathbb N^l\\\sum_s v_s|p_s|_1\le H}}
 y^{\sum_s v_s p_s}
 \prod_{s=1}^l\binom{m_{s,j}^{(l)}+\sum_{t>s}a_{ts}v_t}{v_s}.
 \tag{2.5}
\]
Use falling-factorial binomials, including for negative upper entries. In the formal power series ring set \(T_t=1+y^{p_t}\prod_{s<t}T_s^{a_{ts}}\). Factoring the first product in (2.3) shows inductively that after step \(r\), \(F_i=\prod_{s\le r}T_s^{m_{s,i}^{(r)}}\). Expand in decreasing \(s\). Each choice of \(v_t\) raises the earlier exponents by \(a_{ts}v_t\). Since \(|p_t|_1\ge1\), every bounded degree uses a finite sum and all higher total degrees disappear by the definition of \(H\). This proves (2.5). Signed summands can cancel, so tropicalization directly on the summands would be unsafe.

For an expression depending only on the initial arrows and the word, even the degree cutoff in (2.5) can be removed as an input. Let \(L_s=2^{2^s-1}\). Every entry of the extended matrix after \(s\) moves has absolute value at most \(L_s\), since \(L_0=1\) and the rectangular rule gives at most \(L_s+L_s^2\le L_{s+1}\). A uniform cutoff in (2.5) is
\[
                  \prod_{s=0}^{l-1}(1+nL_s).                         \tag{2.5a}
\]
In fact if \(H_s\) is the largest total degree after \(s\) moves, (2.3) gives \(1+H_{s+1}\le(1+nL_s)(1+H_s)\). For a simultaneous finite sum take all choices of pivot signs and all candidate nonnegative off-diagonal pivot-row entries of \(E_t\) through \(L_{t-1}\). Form the prefix products \(C_t=E_1\cdots E_{t-1}\) and retain exactly those choices satisfying the sign and row tests of (2.3) with \(b_t=C_t^\top B C_t\). Induction on the first differing row shows that exactly one choice survives. Thus the signed sums, matrix products, and (2.1)–(2.2) give finite expressions even for a mixed word on a tower. For a tower the entry of \(B\) on two distinct leaves is the signed cycle adjacency at their first distinct coordinates. On \(I(qd+1,d)\) it is the difference of the two cyclic step indicators. The much smaller formulas in §3 avoid this general expansion on particular paths.

### 2.2. Links and a criterion for a block order

**Theorem 2.1 (tropical lift of the link).** Let \(S\subseteq V\), \(T=V\setminus S\). Take any word on \(S\) only. Use subscript \(S\) for its data computed inside the induced quiver, and set \(H_{xj}=h^S_j(B_{Sx})\) for \(x\in T,j\in S\). Then
\[
 G=\begin{pmatrix}G_S&0\\H&I\end{pmatrix},\qquad
 C=\begin{pmatrix}C_S&-C_S H^\top\\0&I\end{pmatrix},\qquad
 F_j=F^S_j,\quad d_j=(d^S_j,0)\quad(j\in S).
 \tag{2.6}
\]
These cones exhaust the star of the initial face on \(T\) at the level of maximal cones. Modulo the span of that face its link is exactly the cluster fan on \(S\). If \(S\) is one child, \(H_{xj}=[S\to x]\deg F^S_j\) with total degree. For any union of children the direction in each support function is constant on each included child.

**Proof.** Rectangular mutation on \(S\) preserves the zero lower left and identity lower right blocks of \(C\) and computes the internal \(C_S,b_S\) independently. Hence the top of \(G\) is as stated. The external \(F\)'s stay one, so (2.3) yields the internal \(F\)'s. This part also occurs in [Mészáros et al., Proposition 5.11](https://arxiv.org/pdf/2408.11156). For \(x\in T\), every variable on \(S\) retains minimum \(x_x\)-exponent zero. In each exchange at least one summand omits the unchanged variable \(x_x\), and both summands have nonnegative order by induction. Positivity prevents cancellation. Equation (2.2) now gives \(H\), the internal denominator formula follows from (2.1), and inverse transpose gives the remaining block of \(C\). The link claim follows from [Cao–Li, Theorem 6.2](https://arxiv.org/pdf/1803.05281), which connects all clusters retaining specified variables by flips retaining them. Distinct internal rays stay distinct on projection, and equal internal variables have the same lift by (2.6). Finally \(h^S_j(-\mathbf1)=h^S_j(0)=0\) by the constant term. This proves the module formula. \(\square\)

**Theorem 2.2 (one contiguous word per child).** Fix an order of the children of a substitution. Concatenating one word on each gives a reddening word exactly when every word reddens its own child and each arrow of the quotient goes from a later to an earlier child. The same equivalence holds for maximal green words.

**Proof.** We use the coframed endpoint theorem, [Keller, Proposition 2.4](https://arxiv.org/pdf/1904.09247), which gives \(C=G=-P\) for a permutation matrix at any reddening endpoint. Apply (2.6) to the first child. Its \(G\)-columns never change again. Their invertible internal block forces them to be a negative permutation there and forces \(H=0\). No variable of that internal negative permutation has \(F=1\). Otherwise (2.1) would give \(x_i^{-1}\), which in the seed mutating \(i\) once is the new variable divided by the two-term exchange numerator. The numerator is a nonunit in the Laurent ring with independent principal coefficients. This violates the Laurent phenomenon. Thus all those degrees are positive, and the child is a sink of the quotient.

Conversely at a sink the entire block word has \(H=0\) at every prefix, irrespective of red pivots. On reddening, its diagonal \(C\)-block becomes a negative permutation. Conjugation in (2.3) reverses exactly the incident rectangles, up to the internal relabeling. At each subsequent block the same argument applies with previously processed children pointing into it whenever adjacent, provided the child is a sink among the remaining ones. More explicitly, at block boundaries \(C\) is block diagonal with negative permutations on processed children and identities elsewhere. During the next block, computation starting from the current exchange matrix and a fresh identity bottom block gives exactly the actual relative transformation on the right of this \(C\), since the pivot columns are supported in the new block. The earlier factors leave their signs unchanged. This proves the induction in both directions and also the green assertion. \(\square\)

The theorem concerns contiguity. It gives no obstruction to a word that returns to an earlier child. For arbitrary words we next bound the cost of interleaving.

## 3. Closed forms on intervals and cycle towers

### 3.1. Acyclic sweeps

**Theorem 3.1.** Take any induced acyclic set \(S\), in topological order, and mutate each vertex once in that order. Write \(U=A_{S,S}\), \(P=(I-U)^{-1}\), \(p_j=P_{\bullet j}\). The pivots are green with columns \(p_j\). At the endpoint,
\[
 D_S=P,\qquad C_S=-P(I-U^\top),\qquad
 G_S=-(I-U^\top)P,
 \tag{3.1}
\]
where \(D_S\) collects denominator vectors. Form the tree of paths ending at \(j\), rooted at the trivial path. The children of a path prepend one arrow. Label each node by its first vertex. If \(K\) ranges over node sets containing all descendants of every chosen node, write \(m(K)\) for the vector counting labels in \(K\). Then
\[
 F_j=\sum_K y^{m(K)},\qquad h_j(u)=\max_K\langle m(K),u\rangle,\qquad
 \deg F_j=\mathbf1^\top p_j .
 \tag{3.2}
\]
The full ambient matrices are given by (2.6). In particular every ordered induced acyclic sweep on at most \(q\) vertices is covered, and every set of that size admits such an order.

**Proof.** In the induced quiver each pivot is a source, so there are only reversals. Earlier predecessors add their columns to the next pivot, giving \(p_j=e_j+\sum_{i\to j}p_i\). The final column is \(-p_j+\sum_{j\to l}p_l\). This proves the \(C\)-formula and duality gives \(G\). Exchange reads \(F_j=y^{p_j}+\prod_{i\to j}F_i\) using the original arrows. The root is either selected, forcing the whole tree, or omitted, leaving independent trees at the predecessors. This proves (3.2). In the denominator recurrence the new vector is the negative of the old vector plus the coordinatewise maximum of the incoming and outgoing sums of current denominator vectors, with multiplicities. This follows by taking minima in exchange. At the source one sum vanishes, the other has contributions \(p_i\) from earlier predecessors and \(-e_l\) from later successors on disjoint coordinates. Thus the new denominator is \(p_j\). Girth excludes a cycle on at most \(q\) vertices. \(\square\)

For \(I(n,d)\), \(n=qd+1\), with arcs of forward lengths \(1,\ldots,d\), take any consecutive list of length at most \(n-d\). No edge wraps inside the list, and
\[
 P_{ij}=[z^{j-i}]\frac{1}{1-z-\cdots-z^d}\quad(i\le j),\qquad
 P_{ij}=0\quad(i>j).
 \tag{3.3}
\]
Indeed paths are compositions. Formula (3.2) uses the finite tree of such compositions, with one node for each ordered partial sum read backwards from \(j\). This extends the pivot counts of Pillar 43 to polynomials, denominators, and ambient cones. It applies separately at each prefix.

### 3.2. Every cycle variable and two shortest reddening problems

Let \(m\ge q+1\). This includes \(I(q+1,1)\), of type \(D_{q+1}\) with \(D_3=A_3\) in the tagged polygon model. On \(C_m\) use cyclic indices and write \(J=(a,\ldots,a+r-1)\) for a nonempty proper interval. In addition to the initial variables, there is exactly one variable per \(J\), with
\[
 d_J=\mathbf1_J,\qquad
 F_J=\sum_{k=0}^{r}\prod_{i=0}^{k-1} y_{a+i},\qquad
 g_J=-e_a+[r<m-1]e_{a+r}.
 \tag{3.4}
\]
Its tropicalization is the largest prefix sum including zero. In any cluster take the indicated \(G\)-columns. Each \(C\)-column is the corresponding cofactor column of \(G\) divided by \(\det G\). Equivalently, realize \(e_b\) as the incidence vector of a directed edge from an extra root to \(b\), \(-e_b\) as its reverse, and differences as directed edges from the negative to the positive index, with the root row omitted. The columns form a tree. Deleting edge \(j\) gives \(c_j\) equal to the indicator of the component away from the root, with positive sign if the edge points into that component and negative otherwise.

To prove this, sweep \(J\) and use its last variable. The internal formulas are (3.1)–(3.2). Only an exterior successor can yield positive prefix weight in (2.6), and when \(r=m-1\) that successor is also the predecessor of \(a\), so the maximum drops to zero. In the [Fomin–Shapiro–Thurston tagged polygon model](https://arxiv.org/pdf/math/0608367) the initial variables are the plain radii of a once-punctured \(m\)-gon. Flipping consecutive radii successively cuts off the boundary chain through the flipped vertices. At each step the new peripheral edge joins the boundary neighbors of this chain, as seen in the quadrilateral of the next radius. With two radii left the next flip produces the notched copy of the remaining radius. Thus for \(r\le m-2\) one obtains all peripheral arcs cutting off an unpunctured region with interior boundary vertices \(J\), and for \(r=m-1\) all notched radii. These exhaust the tagged arcs, with clusters the maximal compatible sets. For the tree rule, a cycle would make the reduced incidence columns dependent. An acyclic graph on \(m+1\) vertices with \(m\) edges is a tree. The signed cut vectors pair to the identity with the columns, proving the rule.

**Theorem 3.2 (cost of restricting the normals).** The shortest reddening length on \(C_m\) is \(2m-2\), attained by a maximal green word. Among reddening words whose pivot columns all have singleton support the sharp minimum is
\[
                         3m-4 .                                  \tag{3.5}
\]

**Proof.** By (3.4) and the coframed endpoint theorem the terminal variables are the notched radii. At the first appearance of a notched radius, at most one plain radius can coexist with it, since opposite tags are compatible only at the same boundary vertex. Thus at least \(m-2\) flips precede that appearance, and \(m\) flips must insert the final radii. For attainment, as in [Pillar 43, §7](../astra_datg43_total_positivity_talaska_immanants_quiver_mutation_allq/report.md), use \(0,1,\ldots,m-1,m-3,\ldots,0\). To see the green signs directly, the first \(m-1\) flips have prefix sum columns by (3.1) on successive lists. They leave a notched radius at \(m-1\), its plain mate, and peripheral arcs for the prefixes ending at \(0,\ldots,m-3\). The flip of the mate yields a second notched radius. Unwinding the peripheral arcs in decreasing prefix order inserts the remaining notched radii. In detail, the longest peripheral arc cuts off the chain from \(m-1\) to \(m-2\) through \(0,\ldots,m-3\), so the second notched radius is at \(m-2\). Each exposed peripheral edge is then flanked by two notched radii and a boundary triangle with the next shorter prefix edge, or two boundary sides at the last step. Its flip inserts the radius to the next boundary vertex. For the mate the old column of \(G\) is \(e_{m-1}\), and for a removed prefix ending at \(j\) it is \(-e_0+e_{j+1}\). The other \(G\)-columns have zero coordinate \(m-1\) at the mate flip, and zero coordinate \(j+1\) at the corresponding prefix flip, by (3.4). The dual pivot columns are therefore positive units.

For a word with singleton normals, every pivot is \(\pm e_j\) at its own label \(j\). Indeed the diagonal of \(C\) starts at one, and if all diagonal entries have magnitude one a singleton pivot can only use its own coordinate. Mutation toggles that diagonal sign and preserves the others. Consequently every label occurs an odd number of times at a red endpoint. Just after the first notch appears, at least \(m-2\) labels carry peripheral arcs. Each of those labels must have been mutated and must be mutated again. Odd parity costs at least three occurrences per such label and at least one for every other label. This gives (3.5).

For attainment put \(s=m-2\) and list the other vertices as \(R=(r_1,\ldots,r_s)\) so the orientation is \(1\to2\to r_s\to\cdots\to r_1\to1\). A word of length (3.5) is
\[
                        R,\ 2,\ R^{\rm rev},\ 1,\ R .              \tag{3.6}
\]
Here is a column verification. In the first pass each pivot is \(e_{r_i}\), adding only to column 1. Before it, column 1 equals \(e_1+\sum_{l<i}e_{r_l}\) and earlier list columns are negative units. Pivot 2 is now a positive unit with no additions. In the reverse pass just before \(r_i\) the two special columns are \(e_1+\sum_{l\le i}e_{r_l}\) and \(-e_2-\sum_{l>i}e_{r_l}\). The pivot is \(-e_{r_i}\), adding to both, with list columns positive for \(l>i\) and negative otherwise. Pivot 1 then has no additions. In the final pass before \(r_i\) the special columns are \(-e_1\) and \(-e_2-\sum_{l\ge i}e_{r_l}\). Each positive pivot adds only to the second. In all three passes the entries just asserted follow by pairing the pivot with the displayed columns using \(e_{r_i}^\top B z=z_{r_{i-1}}-z_{r_{i+1}}\), where \(r_0=1,r_{s+1}=2\). At the two isolated pivots the two neighbors cancel in the special opposite column. This proves the induction and gives \(C=-I\). \(\square\)

### 3.3. Transversal restrictions

Use the restriction theorem of [Muller, §§3–5](https://arxiv.org/pdf/1503.04675) and [Keller, corrected Remark 4.3](https://arxiv.org/pdf/1904.09247). For a maximal green path retain exactly the crossings with normal supported in an induced subset. This gives a maximal green path there. For a reddening path the same projection gives a reddening path of at most the retained length, using only retained normals. Indeed reduction kills monomials with a deleted variable and pulls back the smaller diagram. A generic projection goes from the positive to the negative chamber, retaining the corresponding walls, and redundant backtracks can be erased. If the opposite convention for arrows is used, apply the result to the opposite quiver.

**Theorem 3.3.** For \(R[H_1,\ldots,H_m]\) put \(n_i=|H_i|\), and let \(L_i\) and \(L_R\) denote shortest maximal green lengths for the children and quotient. If the whole quiver admits a maximal green word these lengths exist and, for \(m\ge2\), the word has length at least
\[
              \sum_i L_i+(L_R-m)\min_{i<j} n_i n_j .               \tag{3.7}
\]
More precisely, sum \(\prod_{i\in J} n_i^{-1}\) over crossings whose support uses one vertex in each block in \(J\), no others, with \(|J|\ge2\). This sum is at least \(L_R-m\). For the height \(h\) tower of \(C_m\), where height one is the cycle and each successive height substitutes the preceding tower into every slot, the bound is
\[
              m^h+(m-2)m^{h-1}\frac{m^h-1}{m-1}.                  \tag{3.8}
\]
For arbitrary reddening on a cycle quotient with equal block size \(t\), let \(U\) count singleton crossings in excess of one per vertex, and \(W\) count crossings with support on at least two blocks and at most one vertex per block. Then
\[
                  U/t+(m-1)W/t^2\ \ge\ 2(m-2).
 \tag{3.9}
\]

**Proof.** Choose a uniformly random transversal, independently over blocks. Restriction to rank one shows each vertex supplies exactly one singleton crossing on a maximal green path. Each transversal needs at least \(L_R-m\) other crossings. A crossing survives precisely with the probability in the assertion or with probability zero if its support repeats a block. Taking expectations proves the weighted bound. Internal crossings provide at least \(\sum_i L_i\) separately. This proves (3.7). For a tower apply it recursively, starting with \(2m-2\) and adding \((m-2)m^{2h-2}\) to \(m\) times the preceding bound. Summation gives (3.8). These are conditional length bounds, with no assertion of existence for all towers.

For a reddening word each vertex supplies at least one singleton crossing. On any transversal let \(u\) be the excess singleton count and \(w\) the number of other retained crossings. If \(w=0\), (3.5) gives \(u\ge2(m-2)\). If \(w\ge1\), then \(u+w\ge m-2\) by the unrestricted bound, so \(u+(m-1)w\ge2(m-2)\) again. Take expectations and use \(\mathbb E w\le W/t^2\). \(\square\)

### 3.4. An infinite green path with binomial coefficients

**Theorem 3.4.** Suppose an induced triple has arrows \(0\to1\to2\) and \(0\to2\). Mutate 1, then alternate \(0,2,0,2,\ldots\). Every pivot is green. Write \(t\ge1\) for the alternating step, and \(k_t\) for its label. The pivot column, new denominator, and new internal \(g\)-vector are
\[
 p_t=(t,t-1,t-1)^\top,\qquad
 d_t=(t,t,t-1)^\top,\qquad g_t=(-t,0,t+1)^\top .
 \tag{3.10}
\]
The three internal \(C\)-columns after that step are \(-p_t\) at \(k_t\), \(p_{t+1}\) at the other endpoint, and \(-e_1\) at 1. Put \(a=y_0(1+y_1)\), \(r=y_0y_1y_2\). The new polynomial and its tropicalization are
\[
 \begin{aligned}
 F_t&=1+\sum_{k=1}^t\sum_{l=0}^{t-k}
       \binom{t-l}{k}\binom{k+l-1}{l}a^k r^l,\\
 h_t(u)&=\max\{0,t\alpha,\alpha+(t-1)\rho\},\qquad
 \alpha=u_0+[u_1]_+,\quad \rho=u_0+u_1+u_2 .
 \end{aligned}\tag{3.11}
\]
In the whole graph extend denominators by zeros and \(g_t\) by \(h_t(B_{Sx})\) at each exterior vertex, where \(S\) is the triple. Equation (2.6) gives every exterior \(C\)-column. In particular the limiting direction of these rays, normalized by \(t\), has internal part \((-1,0,1)\) and external entries \(\max(0,\alpha,\rho)\) in the same directions.

**Proof.** The first move makes a cyclic triangle with doubled edge \(0\to2\), middle variable \(F=1+y_1\), and \(C\)-columns \(e_0,-e_1,e_1+e_2\). Each alternating pivot sends a double arrow to the other endpoint and receives one arrow from the middle. Mutation interchanges the roles of the endpoints, since the two shortcuts cancel one reverse arrow. Thus the first two alternating pivots have columns \(p_1,p_2\) as stated and thereafter \(p_{t+1}=2p_t-p_{t-1}\). For \(g\) one subtracts the old column from twice the other endpoint's column, starting at \(e_0,e_2\). For denominators the two exchange contributions are \(e_1\) and twice the other endpoint's denominator. The first step takes their maximum against \(-2e_2\), giving \(d_1=e_0+e_1\) after subtracting the old denominator. Thereafter the doubled term dominates, giving (3.10).

With \(F_{-1}=F_0=1\), exchange gives \(F_tF_{t-2}-F_{t-1}^2=a r^{t-1}\). Equivalently the solution is the sequence with \(F_1=1+a\) and \(F_t=(1+a+r)F_{t-1}-r F_{t-2}\) for \(t\ge2\). Indeed this linear recurrence multiplies the displayed two-by-two determinant by \(r\) each step, including the step from 1 to 2. Its series is
\[
 \sum_{t\ge0}F_t z^t
 =\frac{1-rz}{(1-z)(1-rz)-az}
 =\sum_{k\ge0}\frac{a^k z^k}{(1-z)^{k+1}(1-rz)^k}.
 \tag{3.12}
\]
Taking coefficients proves (3.11), since the possible \((k,l)\) are the origin and the integer points of \(k\ge1,l\ge0,k+l\le t\). The maximum of \(k\alpha+l\rho\) occurs at a vertex. The lift and limit follow. \(\square\)

For every tight interval with \(d\ge2\) take \(0,1,2\). At every cycle tower node with a nonsingleton cycle child, take an edge inside the child and any vertex of the successor child. This realizes (3.10)–(3.12) in every tower of height at least two. In a whole child containing the triple, an exterior successor of that child contributes \(3t-1\) to the new \(g\)-vector. Every transversal cycle also carries the complete list (3.4), lifted by maximum prefix sums. Thus one obtains both finite cycle links and infinitely many distinct rays of one green path in the very same tower. The formulas on these distinguished paths complement the arbitrary-word formula (2.5). They do not assert a finite classification of infinite exchange graphs.

## 4. The quantum wall product and its first cycle correction

We use total degree in the principal coefficient variables. Write \(g=q+1\). We will compute one order past the required truncation. The distinction between a total series and the multiplication in its ambient algebra will matter.

### 4.1. Conventions and finite factorization

For the duration of §§4–5 write \(B=A-A^\top\), \(a\cdot b=a^\top b\), and \(|a|=\sum_i a_i\) for \(a\ge0\). Use the indeterminate \(t\), put \(Q=t^2\), and work over \(\mathbb Q(t)\). At cutoff \(h\) the quantum torus in positive degrees and its normalized Lie basis are
\[
 X^a X^b=t^{-a^\top B b}X^{a+b},\qquad
 L_a=\frac{X^a}{t-t^{-1}},\qquad
 [L_a,L_b]=[-a^\top B b]_t L_{a+b},\qquad
 [k]_t=\frac{t^k-t^{-k}}{t-t^{-1}}.                         \tag{4.1}
\]
Here \(X^0=1\), \(a,b\in\mathbb N^V\), \(L_a\) requires \(a\ne0\), and terms of degree \(>h\) vanish. Associativity follows from bilinearity. The positive ideal \(J\) satisfies \(J^{h+1}=0\). Products in \(1+J\) are read in chronological order and act on the right by conjugation \(Z\mapsto P^{-1}ZP\). Our wall convention has \(p^*(a)=Ba\), with principal lift \((Ba,a)\). The commuting specialization is taken in the **normalized Lie basis**, with bracket coefficient \(-a^\top B b\). Substituting \(t=1\) in the unnormalized series would give poles.

The initial positive-to-negative crossing on \(\theta_i=0\) is
\[
 E(X^{e_i}),\qquad E(x)=\sum_{k\ge0}c_k x^k,\qquad
 c_k=\frac{t^k}{\prod_{j=1}^k(Q^j-1)},\qquad
 \log E(x)=\sum_{k\ge1}\frac{(-1)^{k-1}x^k}{k(t^k-t^{-k})}. \tag{4.2}
\]
Indeed \(E(Qx)=(1+tx)E(x)\) by comparing coefficients, and taking logarithms gives the last formula. The classical logarithm has coefficients \((-1)^{k-1}/k^2\) on \(L_{ke_i}\).

For clarity we give the finite version of the scattering construction. Its classical conventions correspond to [Gross–Hacking–Keel–Kontsevich, Definitions 1.10–1.11 and Theorems 1.12, 1.17](https://arxiv.org/pdf/1411.1394). We use the filtration of representations underlying [Bridgeland's stability diagrams](https://arxiv.org/pdf/1603.00416), with the subobject sign specified below. No general equality between a stability diagram and a cluster diagram for a cyclic quiver will be assumed.

For \(\theta\in\mathbb R^V\) and \(P\in1+J\) write
\[
             P=P_-(\theta)P_0(\theta)P_+(\theta).             \tag{4.3}
\]
The three nonconstant supports have \(\theta\cdot a<0,=0,>0\), respectively. This factorization exists uniquely. At degree \(d\) subtract products of already computed lower degrees and distribute the residual by sign. Each of the three sign classes is closed under addition. At a generic point of a wall \(a^\perp\), all zero-weight monomials are multiples of one primitive normal. Attach \(P_0(\theta)\) there for crossing from positive to negative and its inverse in reverse. Work on the finite hyperplane arrangement of all degrees through \(h\), discarding identity pieces. Nearby, the strict signs in (4.3) persist. The middle factor joins the left factor on the negative side and the right one on the positive side. Thus the product along any generic path from \(u\) to \(v\) telescopes to \(P_-(u)^{-1}P_-(v)\). In particular \(P\) is the product between the two opposite open orthants.

The cluster prescription is (4.2) on the coordinate hyperplanes and no mixed incoming walls. In precise local terms the coefficient of \(X^a\) in \(\log P_0\) for a mixed \(a\) must vanish generically on \(a^\perp\) near \(Ba\). For a pure \(a\) use (4.2). These data determine at most one total product, since a change first made in degree \(d\) is central to that order and changes the degree-\(d\) logarithmic coefficient by the same amount everywhere on its hyperplane. The construction below proves existence through \(g\). To see directly why this covers any consistent diagram in these conventions, take a straight path through a generic wall point with all coordinates decreasing, starting in the positive and ending in the negative orthant. Earlier crossings have negative sign at the given point, later ones positive. Small generic perturbations away from the point preserve these signs. Consistency and uniqueness of (4.3) identify the middle factor. In each degree the normalized logarithms are regular at \(t=1\). Indeed the initial logarithms are regular by (4.2). Given lower regular degrees of \(\log P\), the factorization of its logarithm uses the finite Baker–Campbell–Hausdorff formula with brackets (4.1). The unknown coefficient enters the logarithm of the middle factor additively on its own hyperplane. Solving there by the incoming prescription preserves regularity, proving the assertion by induction.

### Theorem 4.1. The total product and the obstruction in degree \(q+1\)

Let \(\mathcal C_g\) be the set of directed \(g\)-cycles up to rotation, with indicators \(a_C\). For each multi-index define
\[
 H_a=t^{\sum_{i\to j}a_i a_j}\prod_i c_{a_i},\qquad H=\sum_a H_a X^a. \tag{4.3a}
\]
Then the cluster product from the positive to the negative orthant is
\[
 P=H\left(1-\frac{Q}{Q-1}\sum_{C\in\mathcal C_g}X^{a_C}\right)
                              \pmod {J^{g+1}}.                 \tag{4.4}
\]
In particular through degree \(q\), the entire coefficient array of this quantum wall product depends only on the underlying undirected graph. The correction in the normalized classical logarithm is \(-\sum_C L_{a_C}\). The equality \(P=H\) persists through degree \(g\) exactly when there is no \(g\)-cycle. The product is the wall-crossing part of the transformation often called cluster DT. No permutation, monomial inversion, potential or existence of a reddening word is implicit here.

**Proof.** For the moment let \(Q\) be any prime power and \(t=\sqrt Q>0\), an algebraic specialization. Use unrestricted representations of the quiver over \(\mathbb F_Q\). With \(\chi(a,b)=a\cdot b-\sum_{i\to j}a_i b_j\), their weighted count at dimension vector \(a\) is
\[
 \frac{t^{\chi(a,a)}Q^{\sum_{i\to j}a_i a_j}}{\prod_i|\mathrm{GL}_{a_i}(\mathbb F_Q)|}
       =H_a.                                                  \tag{4.5}
\]
The identity follows by counting ordered bases, giving \(t^{k^2}/|\mathrm{GL}_k|=c_k\). The numerator counts matrices on all arrows with a common weight. In degrees at most \(q\) every support is acyclic, hence even the length-\((q+1)\) path relations are automatic.

Consider a subobject of dimension \(a\) with quotient dimension \(b\), specifying any isomorphism-invariant classes for both. Count subspaces at each vertex and use bases adapted to them. The subspace count contributes \(\prod_i|\mathrm{GL}_{a_i+b_i}|/(|\mathrm{GL}_{a_i}||\mathrm{GL}_{b_i}|Q^{a_i b_i})\), and the free off-diagonal arrow blocks contribute \(Q^{\sum_{i\to j} b_i a_j}\). Relative to the product of the two weighted counts the twist is
\[
        t^{\chi(a,b)+\chi(b,a)} Q^{-\chi(b,a)}
           = t^{-a^\top B b}.                                \tag{4.6}
\]
Thus ordered products count flags, beginning with the bottom subobject.

Take slope \(\theta\cdot a/|a|\), and require subobjects of a semistable object to have slope at least its own. Each object has a unique flag with semistable successive quotients of strictly increasing slopes. Indeed take a nonzero subobject of least slope and largest dimension among the minimizers. Sums of minimizers are minimizers by the intersection exact sequence and minimality, so this subobject contains all minimizers. It is semistable. The quotient has strictly larger minimum slope, by pulling back subobjects. Continue by induction. Conversely, intersect any subobject with such a flag. Each nonzero piece has slope at least that of its corresponding factor, so the first flag member is exactly the largest minimum-slope subobject. This proves uniqueness. Applying (4.6) and grouping the slopes by sign yields (4.3) for \(H\). Its middle factor counts precisely the slope-zero semistables and the zero object. These identities determine the rational functions by their values at infinitely many prime powers.

On a coordinate hyperplane the generic middle factor is (4.2). For mixed \(a\) with acyclic support containing an edge, some sink \(i\) of that support has an incoming edge. Hence \((Ba)_i<0\). A one-dimensional subspace at \(i\) gives a subobject of negative weight even at nearby \(\theta\). No slope-zero semistable of dimension \(a\) or a positive integral multiple of its primitive direction can occur there. On edgeless mixed supports a generic weight of total zero has some negative coordinate and the same conclusion holds. This proves the required vanishing.

A cyclic support through degree \(g\) must be exactly a shortest directed cycle, with every nonzero entry one. Any extra edge would shorten it. For a generic weight of sum zero on this cycle all nonzero arrow assignments are stable, since there is no proper nonempty successor-closed set. Two or more zero arrows disconnect the nonzero support and make semistability impossible, since some component has negative weight. Exactly one placement of a single zero arrow works. Indeed begin the resulting directed path just after the cut. All nonempty proper suffixes must have positive sum. Equivalently the cut follows the maximum of the cyclic partial sums in any fixed linear listing, with the duplicate end omitted. This maximum is unique by genericity. Thus the middle coefficient is
\[
        \frac{(Q-1)^g+(Q-1)^{g-1}}{(Q-1)^g}=\frac{Q}{Q-1}.       \tag{4.7}
\]
Here \(\chi(a_C,a_C)=0\), and the normal is primitive. The coefficient persists over the whole generic hyperplane, including arbitrarily near \(Ba_C\), whose restriction to the cycle is zero. It must be removed. Centrality in degree \(g\) makes the displayed correction simultaneous for all cycles and leaves every lower factor intact. Finally \((t-t^{-1})Q/(Q-1)=t\), giving the classical claim. \(\square\)

For any \(a\) of acyclic support, restriction to that support identifies \(H\) there with the ordered product of the \(E(X^{e_i})\) in reverse topological order. In fact each arrow contributes exactly \(t^{a_i a_j}\) by (4.1). Restriction discards an ideal, so this argument works coefficient by coefficient even when no global order exists. In rank two with \(i\to j\), for example, the degree-two mixed wall has normal \(e_i+e_j\) and occupies \(\theta_i<0<\theta_j\) on its hyperplane. Its leading logarithm is \(L_{e_i+e_j}\), as follows by switching \(E(X^{e_j})E(X^{e_i})\) to the opposite order in (4.1). Reversing the arrow reverses the half-hyperplane.

### Proposition 4.2. Sharp nested commutators

Let \(2\le r\le q\), and bracket \(L_{e_{i_1}},\ldots,L_{e_{i_r}}\) from the left. With \(s_k=\sum_{\ell\le k}e_{i_\ell}\) the result is
\[
       \left(\prod_{k=2}^r[-s_{k-1}^{\top} B e_{i_k}]_t\right)L_{s_r}.
                                                               \tag{4.8}
\]
Its classical coefficient has absolute value at most \((r-1)!\). Equality holds exactly when every added vertex is new and sends to all previous vertices or receives from all of them. The normalized quantum coefficient is then \(\pm\prod_{j=1}^{r-1}[j]_t\).

**Proof.** Apply (4.1) at every step. Each sum has \(k-1\) summands in \(\{0,\pm1\}\), attaining the absolute bound exactly when all have the same nonzero sign. A repeated vertex supplies a zero. The extremizers are built by inserting a source or a sink in a transitive tournament. They occur even in strong free graphs, by replacing one vertex of \(C_g\) by such an acyclic block. Thus girth gives neither cancellation nor an improvement to this sharp universal bound. \(\square\)

## 5. Flow vertices, chamber functions and substitution of walls

### Theorem 5.1. Thin walls count vertices of a flow polytope

Call a normal thin if it is \(\mathbf1_S\) for a nonempty vertex set \(S\). Assume \(r=|S|\le q\), put \(E_S=E(D[S])\), \(e=|E_S|\), and take generic \(\theta\) with \(\theta(S)=0\). Genericity on \(S\) excludes zero sums on proper nonempty subsets. Define the flow polytope
\[
 \mathcal F_S(\theta)=\left\{f\in\mathbb R_{\ge0}^{E_S}:
                 \sum_{i\to j\in E_S}f_{ij}(e_j-e_i)=\theta|_S\right\}.       \tag{5.1}
\]
The coefficient of \(L_{\mathbf1_S}\) in the classical wall logarithm equals the number of vertices of (5.1), taken as zero when empty. Its support, closed within the hyperplane, is the entire cone generated by those incidence columns times free outside coordinates if \(D[S]\) is weakly connected, and empty otherwise.

**Proof.** A thin representation is specified for stability purposes by the set \(F\subseteq E_S\) of nonzero arrows. Its subobjects are precisely the subsets closed under successors in \(F\). Call \(F\) acceptable when every proper nonempty such subset has positive weight. On a generic wall only multiples of its primitive normal occur. Since the thin normal is primitive, taking the logarithm does not change its middle coefficient. Equations (4.3)–(4.6) give
\[
 [X^{\mathbf1_S}]\log P_0(\theta)=
       \frac{t^{r-e}}{(Q-1)^r}\sum_{F\ {\rm acceptable}}(Q-1)^{|F|}.          \tag{5.2}
\]
An acceptable \(F\) is connected, since every component is closed and their weights sum to zero. Multiplication by \(t-t^{-1}=(Q-1)/t\) followed by specialization leaves exactly the acceptable spanning trees.

A tree has a unique real flow with the given divergence, by leaf elimination. At an edge \(i\to j\) the flow is the sum of \(\theta\) on the component containing \(j\) after deleting that edge. This component is successor-closed, so an acceptable tree gives a positive flow. Conversely a positive tree flow makes each proper nonempty successor-closed sum positive by summing the incoming flux. A point of (5.1) is extreme exactly when its positive columns are independent. A dependence allows perturbations of either sign, and independence forces both points of a midpoint decomposition to agree on the support and to vanish off it. Incidence columns are independent exactly on forests, by signed summation around cycles and leaf elimination. Genericity forces connectivity. This proves the vertex formula, including singletons.

Acyclicity gives boundedness by pairing (5.1) with strictly increasing topological labels. Nonempty bounded polytopes here have vertices, also seen by perturbing along dependencies until support decreases. In a connected graph the columns span the sum-zero hyperplane by the tree argument, so generic feasible weights are dense in the cone. A disconnected graph has no acceptable \(F\). This gives the asserted support. \(\square\)

Let \(K_D(x)\) count distinct thin normals by degree through \(q\). In the next formulas a connected set means connected in the underlying graph. With \(D=R[H_i]\), \(n_i=|H_i|\), and \(I=I(qd+1,d)\),
\[
 \begin{aligned}
 K_D(x)&=\sum_i K_{H_i}(x)+
 \sum_{\substack{U\subseteq V(R)\ {\rm connected}\\|U|\ge2}}
                   \prod_{i\in U}\big((1+x)^{n_i}-1\big)
                                    \pmod{x^{q+1}},\\
 [x^r]K_I(x)&=(qd+1)d^{r-1}\qquad(1\le r\le q).                              \tag{5.3}
 \end{aligned}
\]
Indeed a set meeting more than one child is connected exactly when its projection is. In the interval a selected \(r\)-set must have a clockwise gap greater than \(d\), since \(rd<qd+1\). Two such gaps disconnect it, while one gives a spanning path. Choose the vertex immediately after the unique long gap and then \(r-1\) arbitrary gaps in \([1,d]\). The remaining gap is automatically long. This includes the singleton convention. In a tower with each parent \(C_g\) and identical children of size \(N\), the second term in the first line becomes \(g\sum_{r=2}^{q}((1+x)^N-1)^r\) modulo \(x^{q+1}\). The sharp universal bound on thin normals of degree \(r\le q\) is \(\binom{|V|}{r}\), attained exactly when all \(r\)-sets are connected, simultaneously attainable by a transitive tournament.

### Theorem 5.2. Theta coefficients through the first cycle layer

Use principal monomials \(Z_{m,b}\) with classical meaning \(z^{m+Bb}y^b\), \(m\in\mathbb Z^V\), \(b\in\mathbb N^V\), and \(X^a=Z_{0,a}\). Their multiplication is
\[
 Z_{m,b}Z_{n,a}=t^{-b^\top B a-b\cdot n+m\cdot a}Z_{m+n,b+a}.                \tag{5.4}
\]
For \(m\ge0\) the chamber theta function at a generic point \(u\) is \(P_-(u)^{-1}Z_{m,0}P_-(u)\). In the negative orthant denote its coefficient at \(Z_{m,b}\) by \(F_m(b)\). Write \({h\brack k}_t\) for the coefficient of \(x^k\) in \(\prod_{j=1}^h(1+t^{h+1-2j}x)\). For \(|b|\le g\),
\[
 F_m(b)=
 \begin{cases}
 \displaystyle\prod_i {m_i+(Ab)_i\brack b_i}_t,
                      &D[\operatorname{supp} b]\text{ acyclic},\\
 \displaystyle\prod_{i\in C}[m_i+1]_t-\left[1+\sum_{i\in C}m_i\right]_t,
                      & b=a_C,\ C\in\mathcal C_g .
 \end{cases}                                                               \tag{5.5}
\]
At \(t=1\) these are ordinary binomials and integers. In particular the cycle coefficient vanishes classically exactly when at most one cycle vertex is marked by positive \(m_i\). For a thin acyclic support and \(m=e_s\) the classical coefficient counts spanning trees directed toward \(s\) within the support if \(s\) belongs to it, and is zero for a nonempty support omitting \(s\).

**Proof of the broken-line interpretation.** We spell out the transport definition to identify it with the finite broken-line sum, in the sense of [GHKK, §3](https://arxiv.org/pdf/1411.1394). Start at infinity with \(Z_{m,0}\). Travel with velocity \(-v_b=-(m+Bb)\) on a segment marked \(Z_{m,b}\). At a crossing choose a term of the conjugated monomial with its scalar multiplier, using the inverse for the reverse direction. A change \(b\mapsto b+ka\) at a wall of primitive normal \(a\) preserves \(a\cdot v_b\), so the crossing remains transverse. Only finitely many changes occur through the cutoff. Use generic endpoints avoiding singular crossings. For each finite choice of bends, a visit to a codimension-two joint gives a set of endpoints of dimension at most \(|V|-1\), since subsequent transverse bends have uniquely determined times and only the last segment length is free. Tangencies are excluded in the same way by restricting the preceding bend to a joint or the endpoint to a wall. There are finitely many wall and bend choices at fixed degree.

A nonconstant term in the transport from the positive chamber has \(m\cdot b>0\). Indeed if \(m\cdot b=0\), the monomials supported in \(\operatorname{supp} b\) all commute with \(Z_{m,0}\), and all other terms can be discarded by the support ideal. The same observation at the first bend rules out such a broken-line contribution. For \(m\cdot b>0\), follow the final segment backwards along \(u+s v_b\). Its coefficient in the chamber expression vanishes for large \(s\), since \((u+s v_b)\cdot b=u\cdot b+s m\cdot b>0\) whereas every nonconstant degree in the conjugation by \(P_-(u+s v_b)\) has negative weight there. Moving back toward \(u\), the jump of that coefficient is exactly the sum of the terms from smaller degrees at a final bend, by (4.3)–(5.4). The predecessor velocity has the same normal component, so the smaller-degree contribution is evaluated on the correct side, by approaching the bend along its predecessor segment. Induction on degree, starting with the straight constant-coefficient term, reconstructs all broken lines with their products of multipliers. Set the theta function for \(m=0\) equal to one. This proves the asserted interpretation without a convergence hypothesis.

**Proof of the acyclic formula.** Restrict to the support of \(b\) and apply the dilogarithms in reverse topological order as in §4. When crossing \(E(X^{e_i})\) on a current term \(Z_{m,b'}\), put \(h_i=m_i+(Bb')_i\). From (5.4) the conjugate is
\[
 Z_{m,b'} E(Q^{-h_i}X^{e_i})^{-1}E(X^{e_i}). \tag{5.5a}
\]
At the turn of \(i\) only its successors among incident vertices have contributed. Thus \(h_i=m_i+(Ab)_i\ge0\). The functional equation of (4.2) expands the ratio as \(\prod_{j=1}^{h_i}(1+t^{1-2j}X^{e_i})\). Multiplication by the leading monomial adds \(t^{h_i k}\) at power \(k\), giving (5.5). For the tree interpretation, each chosen vertex except a marked sink must choose one outgoing edge. Acyclicity forces a sink. A nonzero product requires that the only sink be \(s\), and then each such choice terminates there. This is exactly a directed tree toward \(s\).

**Proof of the cycle formula.** Restrict to \(C\), write \(d_C=\mathbf1_C\), \(M_C=\sum_{i\in C}m_i\), and order its indices cyclically. First conjugate by \(H\), writing the coefficients as \(F_m^H(b)\). The equation \(H\sum_b F_m^H(b) Z_{m,b}=Z_{m,0}H\) at degree \(d_C\), divided by \(t^{-M_C}H_{d_C}\), is
\[
 \sum_{b\in\{0,1\}^C}
 t^{-2|b|+\sum_i b_i b_{i+1}+m\cdot b}
 \left(\frac{Q-1}{t}\right)^{|b|} F_m^H(b)
     = Q^{M_C}.                                                           \tag{5.6}
\]
Here \(B d_C=0\) in the restriction, and the edge count of the complement decreases by \(2|b|-\sum b_i b_{i+1}\). Every proper support already has the first formula in (5.5). Provisionally use it also at \(d_C\). Each index with \(b_i=1\) then contributes
\(Q^{m_i+b_{i+1}-1}-Q^{-1}\), and the other indices contribute one. The left side becomes the trace of the cyclic product
\[
 \prod_{i\in C}
 \begin{pmatrix}1&1\\ (Q^{m_i}-1)/Q&Q^{m_i}-Q^{-1}\end{pmatrix}. \tag{5.6a}
\]
The common eigenvector \((1,-Q^{-1})^\top\) has eigenvalue \(1-Q^{-1}\), with other diagonal entry \(Q^{m_i}\) after triangularization. The trace is \(Q^{M_C}+(1-Q^{-1})^g\). The multiplier at the full support in (5.6) is \(t^{M_C}(1-Q^{-1})^g\), so the provisional value must decrease by \(t^{-M_C}\). Passing from \(H\) to \(P\) in (4.4) subtracts another \(Q(t^{M_C}-t^{-M_C})/(Q-1)=t[M_C]_t\) by (5.4). These subtractions total \([M_C+1]_t\). At \(t=1\) the remaining product counts precisely the terms of order at least two in the expansion of \(\prod_{i\in C}(1+m_i)\), proving the vanishing criterion. \(\square\)

### 5.3. Exact substitution of all wall factors

For \(D=R[H_i]\) write \(a^{(i)}\) for the child restrictions and \(\bar a_i=|a^{(i)}|\). The complete transfer data through degree \(g\) are
\[
 \begin{aligned}
 a^\top B_D b
   &=\bar a^\top B_R\bar b+\sum_i(a^{(i)})^\top B_{H_i}b^{(i)},\\
 H^D_a&=t^{\sum_{i\to_R j}\bar a_i\bar a_j}\prod_i H^{H_i}_{a^{(i)}},\\
 \sum_{C\in\mathcal C_g(D)} X^{a_C}
   &=\sum_i\sum_{C\in\mathcal C_g(H_i)}X^{a_C}
      +\sum_{C\in\mathcal C_g(R)}
          \sum_{(u_i)\in\prod_{i\in C}V(H_i)}X^{\sum_{i\in C} e_{u_i}} .
 \end{aligned}                                                            \tag{5.7}
\]
The first two identities split the arrow sums. A mixed \(g\)-cycle projects, on deleting internal steps, to a nonempty closed base walk of length at most \(g\). Freeness forces exactly \(g\) base steps and a simple base cycle. This proves the last identity. Apply (4.3) to (5.7) with the full linear weight \(\sum_i\theta^{(i)}\cdot a^{(i)}\). This computes every chamber and every wall, including the ones not parallel to any lifted base or child wall. For instance, if one endpoint of a base edge is replaced by two isolated vertices, the two new edge walls already have distinct normals, each using only one of the two child coordinates. The preimage of a base hyperplane under summation of child weights cannot produce these. The transport laws respect iteration since the arrow splits and the projection of every shortest cycle respect regrouping.

In (5.5) through order \(q\) each child uses its own formula with the shifted marking
\[
        m^{(i)}+\left(\sum_{i\to_R j}\bar b_j\right)\mathbf1_{H_i}.           \tag{5.8}
\]
Multiply the resulting child coefficients. At degree \(g\) use the same rule except for mixed cycle supports, on which the second line of (5.5) applies to the selected marks. Similarly (5.1) decomposes into child flows and nonnegative matrices on the complete joins. For fixed join matrices subtract their incoming column sums and add their outgoing row sums to the prescribed child divergences, then impose the child equations. Conversely one may specify nonnegative margins of equal total on both ends of each join. A matrix with these margins exists by taking their outer product divided by their total, or the zero matrix at total zero. This gives an exact feasibility test for every thin mixed wall and, by (5.2), the vertex multiplicities retain the actual individual edges.

### Corollary 5.3. Reciprocity with the acyclic sweep

Let \(S\) be an induced acyclic set and use the internal data of (3.1)–(3.2). Write \(F_j^{\rm sw}\) for that sweep polynomial. On the induced seed, strip off the \(z\)-marks from the opposite-chamber theta function. Then
\[
 \sum_{b\ge0} F_{e_j}(b)\big|_{t=1}\,y^b
                  = y^{p_j} F_j^{\rm sw}(y^{-1}).                           \tag{5.9}
\]
This holds in all degrees on the acyclic seed. For \(C_g\), through degree \(g\) the left side is exactly \(1+\sum_{r=1}^{g-1} y_j y_{j-1}\cdots y_{j-r+1}\), with indices cyclic.

**Proof.** Acyclicity permits every truncation in §§4–5, since the forbidden length can be taken arbitrarily large. Complement the selected nodes in (3.2). The complementary subset is closed under taking ancestors. Process labels in reverse topological order. Given its counts \(b\), the number of nodes of label \(i\) available for inclusion is exactly \([i=j]+\sum_{i\to k}b_k\), namely the possible root and the children of already included nodes. Choose \(b_i\) among these, independently conditional on the earlier choices. Their product of binomial counts is (5.5). This proves (5.9). On \(C_g\) any proper nonempty support contributing to (5.5) must have its only sink at \(j\). It is therefore an interval ending at \(j\), with every entry one by induction backwards from that sink. The only remaining candidate through degree \(g\) is the full cycle, whose coefficient vanishes by the second line of (5.5). \(\square\)

## 6. A projective score polytope

The optimal level and a determinant formula can be read at the **same pole** when both optimal laws have full support. Retain every coordinatewise lower bound on a score. Homogenization keeps the negative coordinate rays as vertices at infinity. We use the residue normalization of [Arkani-Hamed, Bai and Lam](https://arxiv.org/abs/1703.04541) and prove the polyhedral formulas needed here.

Let \(c_j=M_{\bullet j}\). In coordinates \(Z=(z_0,z)\) put
\[
 \mathcal K_D=\operatorname{cone}\{(1,c_j),(0,-e_i):i,j\in V\},
 \quad Y_D=\{p\ge0:M^\top p\le\mathbf1\},\qquad
 H_D(p)=\max_j c_j^\top p.                                      \tag{6.1}
\]
The positive projectivization of the cone is our polytope \(P_D\). Indeed the form \(z_0-\epsilon\mathbf1^\top z\) is positive on every generator for small enough \(\epsilon>0\), so cutting at value one gives a compact polytope. In \(z_0=1\) it is exactly the set of \(z\le Mw\) for some \(w\in\Delta\). It contains zero in its interior, by the uniform law. The dual cone consists of \((s,-p)\) with \(p\ge0,\ s\ge H_D(p)\). Its section \(s=1\) is \(Y_D\) with spatial signs reversed. Since \(H_D(p)\ge\max_i p_i\) on the orthant, the section meets every nonzero ray.

### Theorem 6.1. Canonical form, adjoint and order of contact

Write \(W=\operatorname{vert}Y_D\), \(l_u(Z)=z_0-u^\top z\), and let \(\mathcal T\) be a triangulation of \(Y_D\) with its own vertices. Put \(\Delta_\sigma=|\det((1,u))_{u\in\sigma}|\), using the indicated columns. With orientation fixed by positivity of the affine coefficient, the projective canonical form is
\[
 \begin{aligned}
 \Omega_D&=\mathcal R_D(Z)\langle Z\,d^n Z\rangle,\qquad
 \mathcal R_D(Z)=\sum_{\sigma\in\mathcal T}
                \frac{\Delta_\sigma}{\prod_{u\in\sigma}l_u(Z)},\\
 \operatorname{Adj}_D(Z)&=\Big(\prod_{u\in W}l_u(Z)\Big)\mathcal R_D(Z)
     =\sum_{\sigma\in\mathcal T}\Delta_\sigma
                   \prod_{u\in W\setminus\sigma} l_u(Z).
 \end{aligned}                                                      \tag{6.2}
\]
Here the bracket contracts \(dz_0\wedge\cdots\wedge dz_n\) with the radial vector. No factor indexed by \(W\) cancels in the full form. Write \(R_D(z)=\mathcal R_D(1,z)\). Inside the affine polytope,
\[
 R_D(z)=n!\int_{Y_D}\frac{dp}{(1-z^\top p)^{n+1}}
       =\int_{\mathbb R_+^n}\exp(z^\top p-H_D(p))\,dp.             \tag{6.3}
\]
The first positive pole of the **coefficient** \(R_D(t\mathbf1)\) is \(v=v_q(D)\), of order
\[
           1+\dim F,\qquad F=\{p\in Y_D:\mathbf1^\top p=1/v\}.
                                                                     \tag{6.4}
\]
Thus the slack is one minus that pole position. Pulling an \(n\)-form back to a line would instead give zero for \(n>1\).

**Proof.** Integrate \(\exp(-sz_0+p^\top z)\) on the dual cone in coordinates \(ds\,dp\). Subdivide by coning the simplices. On each cone integration in nonnegative edge coordinates gives the corresponding summand of (6.2) by the linear Jacobian. Setting \(z_0=1\), substituting \(p=su\) and integrating in \(s\) gives the first integral in (6.3). Integrating \(s\) first at fixed \(p\) gives the second. Strict positivity on the compact dual section gives convergence.

Here is the residue verification. The ray \(L=(1,-u)\) cuts out a facet, since an extreme defining inequality is irredundant. Use \(l_u\) as first coordinate and complete it to a linear coordinate system. Only cones containing \(L\) contribute to the residue. Expanding the determinant in these coordinates along its column for \(L\) leaves the absolute determinant of the other generators projected modulo \(L\). The coordinate Jacobian is compensated by that of the volume form. The projected cones subdivide the dual of the facet. Indeed restrictions to \(\ker L\) of the remaining inequalities generate the dual there. Any lift of a projected point in the original dual cone, translated sufficiently far along \(L\), lies in a cone containing \(L\), by finiteness and closedness. Two overlapping projected interiors would similarly lift after translation to overlapping interiors. Hence the residue is the same formula in one lower dimension with induced orientation, terminating at a point of weight one. In particular it is nonzero. There are only simple facet poles and no other poles by (6.2), including in other charts by homogeneity. Uniqueness follows since a difference with zero residues has no poles, and a polynomial coefficient of negative homogeneous degree vanishes.

At \(z=t\mathbf1\) the inequalities give \(t\max_{p\in Y_D}|p|_1\le1\), equivalent to feasibility of level \(t\). The maximum is \(1/v\). All summands are positive before this first contact. A simplex has at most \(1+\dim F\) vertices on the maximizing face, with equality for some simplex since the induced triangulation covers \(F\). Taking the leading terms proves (6.4) without cancellation. \(\square\)

### Corollary 6.2. Extracting a determinant at an optimal level

If \(x=M^{-1}\mathbf1>0,\ y=M^{-\top}\mathbf1>0\), then \(v=1/|x|_1\), and
\[
 \lim_{t\uparrow v}(1-t/v)R_D(t\mathbf1)
                 =\frac{1}{|\det M|\,v^n\prod_i x_i}.              \tag{6.5}
\]

**Proof.** The totals agree by transposition. Normalizing gives a saddle, and equality in \(x^\top M^\top p\le |x|_1\) forces \(p=y\). At this vertex the orthant bounds are slack. The tangent cone is \(p=y-M^{-\top}u,\ u\ge0\). With \(b=1-t/v\) substitute \(u=b r\) in (6.3). Multiplication by \(b\) leaves
\[
 \frac{n!}{|\det M|}\int_{\{r\ge0:\ y-bM^{-\top}r\ge0\}}
             (1+t x^\top r)^{-n-1}\,dr . \tag{6.5a}
\]
The domains exhaust the orthant and \(t\ge v/2\) gives an integrable majorant. Successive integrations on the orthant give \(1/(n!v^n\prod_i x_i)\) at the limit. \(\square\)

### 6.1. Tight intervals and explicit charts

For \(I(n,d)\) with \(n=qd+1\), indices are cyclic and \(c_j=e_j+q\sum_{r=1}^d e_{j-r}\). The polynomial \(f(X)=1+q\sum_{r=1}^d X^r\) gives
\[
 v=1,\quad \det M=\prod_{\zeta^n=1} f(\zeta),\qquad
 R_D(t\mathbf1)=\frac{n^n}{|\prod_{\zeta^n=1}f(\zeta)|}\frac1{1-t}
                     +O(1)\quad(t\uparrow1).                       \tag{6.6}
\]
Indeed the Fourier columns \((\zeta^i)_i\) diagonalize \(M\), and \(x=y=\mathbf1/n\) by regularity. For \(d=1\) the determinant is \(1-(-q)^n\). For a regular cycle tower of order \(N\) on \(C_{q+1}\), both degrees equal \((N-1)/q\) by induction, so the residue formula becomes \(N^N/|\det M|\). Its determinant is obtained by (7.4) below.

The following finite sums specify **every coefficient** of the interval adjoint and form, including off the diagonal. Make a set \(W_{q,d}\) from the origin and the following list with repetitions discarded. For each \(S,T\subseteq\mathbb Z/n\) of the same positive size take
\[
 L_{ji}=[i=j]+q[1\le (j-i)\bmod n\le d]\quad(j\in T,i\in S),
 \qquad u_S=L^{-1}\mathbf1,\quad u_{\bar S}=0.                     \tag{6.7}
\]
Skip singular matrices. Include the candidate exactly when \(u_S>0\) and \(u_j+q\sum_{r=1}^d u_{j-r}\le1\) for all \(j\). In (6.2) use this \(W_{q,d}\) and the following recursion. Start with vertices in lexicographic order. In a face of dimension \(a>0\) take each distinct intersection of dimension \(a-1\) with an equality of the cap inequalities or \(u_i=0\), excluding intersections containing the first vertex of the face. Adjoin that first vertex to every simplex of the recursive list of the intersection. A point contributes itself. These sums use only subsets, determinants and comparisons in \(q,d\). Indeed the positive support of a vertex needs a full-rank family of binding columns, or a two-sided perturbation would be possible. Conversely full rank fixes the point in every convex decomposition. Each facet of a face is cut out by an original inequality, by taking the equalities at its relative interior. Coning from the first vertex covers by tracing rays, with disjoint interiors and compatible restrictions by the same order on every face.

For example, on \(C_{q+1}\) the only column caps are \(p_{i+1}+q p_i\le1\). At \(p_i=0\) this cap is strict since \(p_{i+1}\le1/q\). Thus at a vertex one must choose one equation per \(i\), either \(p_i=0\) or \(p_i=(1-p_{i+1})/q\). All choices work, by backward recursion between zeros and the constant solution for all caps. Each free coordinate is positive and at most \(1/q\). Partial choices have exactly their indicated equalities on averaging over completions. This is a combinatorial cube. If \(u_S\) uses caps at \(S\), the simplices in (6.2) can be taken to be all chains of successive additions from \(\varnothing\) to \(V\), by the recursion with inclusion-refining order.

### 6.2. A plabic realization with marked linear projection

For each simplex **in the primal polytope**, normalize its \(n+1\) vertex lifts \(Z_i\) by the same compact chart used after (6.1). Place \(n+1\) boundary vertices on a disk in that order, with a single source 0, one white internal vertex of indegree one and the remaining boundary vertices sinks. Give the source edge weight one and the \(i\)-th exit weight \(r_i>0\). One may subdivide the fan into a plane binary splitting tree with new internal edges of weight one. The [Postnikov network](https://arxiv.org/abs/math/0609764) has boundary measurement \([1:r_1:\cdots:r_n]\) in \(\mathrm{Gr}_{>0}(1,n+1)\), since every path is unique and there is no intervening source. Project by
\[
 [1:r_1:\cdots:r_n]\longmapsto [Z_0+\textstyle\sum_{i=1}^n r_i Z_i],
 \qquad \Omega_\sigma=\pm\bigwedge_{i=1}^n d\log r_i .              \tag{6.8}
\]
The pushforward is the simplex form. In barycentric coordinates \(a_i=r_i/(1+\sum r_j)\), \(a_0=1-\sum a_i\), its coefficient is \(1/\prod_{i=0}^n a_i\) by expanding the wedge. Its facet residues are the lower-dimensional simplex forms. Summing over an oriented primal triangulation cancels paired internal facets, hence gives (6.2) by uniqueness. Equivalently start with the same one-source star on **all** extremal generators of (6.1) and use its coordinate faces indexed by the primal triangulation. The unmarked rank-one cell alone records only its size. The lifts and projection are indispensable. No planarity of \(D\) or total positivity of \(M\) is required.

## 7. Substitution before taking the diagonal

For a graph \(H\) let \(\nu_H^z\) denote the pushforward of \(e^{z^\top p}dp\) on \(p\ge0\) by \(p\mapsto (|p|_1,H_H(p))\), using the support function in (6.1). These locally finite measures include singular parts. For instance a singleton gives \(e^{zs}ds\) on \(h=s\). They have a rational integral representation. Divide the orthant into cones where each column attains the maximum. Discard cones of smaller dimension and subdivide the full ones into simplicial cones with generators \(u_1,\ldots,u_a\) in dimension \(a=|H|\). On a cone with maximizing column \(c_j\) the contribution to the Laplace transform with parameters \((b,c)\) is
\[
 \int_{\text{cone}}\!\exp(z^\top p-b|p|_1-cH_H(p))\,dp
       =\frac{|\det(u_1,\ldots,u_a)|}
              {\prod_{\ell=1}^a(b|u_\ell|_1+c\,c_j^\top u_\ell-z^\top u_\ell)}.
                                                                     \tag{7.1}
\]
This follows by integrating in nonnegative edge coordinates where the denominators are positive. Distinct columns cannot tie on an open set. Sectioning the cones by \(|p|_1=1\) and applying the same face recursion as in §6 constructs the subdivisions.

**Theorem 7.1.** For \(X=R[H_i]\) the measure \(\nu_X^z\) is the image of \(\prod_i\nu_{H_i}^{z_i}\) under
\[
 s=\sum_i s_i,\qquad h=\max_j\left(h_j+q\sum_{i\to j\text{ in }R}s_i\right).
                                                                    \tag{7.2}
\]
Consequently the full canonical coefficient is
\[
 R_X(z)=\int\exp\!\left[-\max_j\left(h_j+q\sum_{i\to j}s_i\right)\right]
                      \prod_i d\nu_{H_i}^{z_i}(s_i,h_i).            \tag{7.3}
\]
This is also a finite rational substitution law. On the product of any choice of child cones insert the inequalities specifying the maximizing parent term in (7.2), subdivide as in (7.1) and apply (7.1) at \((b,c)=(0,1)\) with the parent linear functional. Retaining full-dimensional pieces suffices. To obtain the adjoint use (6.2) with vertices computed as in (6.7), replacing the equality at \((j,b)\) by
\((M_{H_j}^\top p_j)_b+q\sum_{i\to j}|p_i|_1=1\).
The resulting rational identities extend from a neighborhood of zero.

**Proof.** A column in block \(j\) has precisely those external contributions, independent of its internal label. Taking its maximum and adding masses proves (7.2). Lebesgue measure and the exponential density both factor over children. Formula (6.3) proves (7.3). The subdivisions used in (7.1) integrate each linearity region exactly. All identities iterate because a given column receives contributions at exactly the nodes where its block separates from other leaves. \(\square\)

For use with (6.5) we give the scalar determinant calculation as well. With \(a_i=\mathbf1^\top M_{H_i}^{-1}\mathbf1\),
\[
 \det M_X=\left(\prod_i\det M_{H_i}\right)
                    \det(I+q A_R\operatorname{diag}(a_i)).          \tag{7.4}
\]
Indeed the off-block part is \(q U A_R U^\top\), where \(U\) has block indicators for columns. Factor the block diagonal and interchange the factors in \(\det(I+KL)=\det(I+LK)\), obtained by eliminating either identity block of a two-by-two block matrix with off-diagonals \(K,-L\). This last identity and the scalar minimax law below locate the extra data used by (7.2). The scalar laws already occur in [Pillar 15](../astra_datg15_operadic_substitution_and_grand_allq_unification/report.md). For column masses \(\alpha\) fixed, the best minimum in block \(i\) is \(\alpha_i v_q(H_i)+q(A_R\alpha)_i\), independently over blocks, including at zero mass. Maximizing their minimum gives the pole position alone.

## 8. Two tests for weighted Caccetta–Häggkvist

The first test uses tropical evaluations at a prescribed list of weights. It stabilizes in at most \(n\) steps whenever it can succeed. The second begins with the constant coefficient of a canonical form and extends to its derivatives. It can discard most of the incidence data. Neither test asks for a feasible probability as input.

Write \(I_j=\{i:i\to j\}\), \(O_i=\{j:i\to j\}\), \(k_j=|I_j|\). We will use the following exact equality condition.
\[
 \mathcal E:\quad 1+qk_j=n\ \text{for every }j,\qquad
         (\det M)\,(\operatorname{adj}(M)\mathbf1)_i>0
                                      \ \text{for every }i.         \tag{8.1}
\]
The second condition consists of integer sign tests. Under the first, \(x=M^{-1}\mathbf1\) has total one. If both hold, \(x,\mathbf1/n\) are an optimal column and row law of value one. They are unique by pairing and invertibility. Conversely if a **positive** row law has loads at most one and \(v=1\), every optimal column law satisfies \(Mw=\mathbf1\). Since \(M\equiv I\bmod q\), its determinant and every adjugate row or column sum are one modulo \(q\). Thus \(w>0\) and every load must bind. In particular a positive dual with even one strict load proves \(v<1\). This argument will also give necessity of (8.1) inside both classes.

### 8.1. Tropical evaluation on trees of incoming walks

Put
\[
       a_j=\frac{1+q k_j-n}{q-1},\qquad r=\frac q{q-1}. \tag{8.1a}
\]
For \(s\ge1\) form at \(j\) the finite tree of incoming walks of length \(<s\), rooted at the trivial walk. A child prepends one arrow and points toward its parent. Distinct walks are distinct vertices. This oriented tree is acyclic even if the same label occurs along one branch. Mark a node at depth \(b\) with label \(i\) by \(r^b a_i\). Let \(\lambda_j^{(s)}\) be the maximum weight of a monomial in the **classical** theta polynomial with marking one at the root, in the opposite chamber of this tree. Equivalently it is the support function of the reversed sweep polynomial (5.9). With \(\lambda^{(0)}=0\) these quantities are exactly
\[
        \lambda_j^{(s+1)}
           =\left[a_j+r\sum_{i\to j}\lambda_i^{(s)}\right]_+ .       \tag{8.2}
\]
Indeed the root can be omitted with all descendants, or included with an independent ancestor-closed choice in each branch. This proves the formula by (3.2) and (5.9), including all multiplicities of walks. Only \(n\) numbers per round are needed.

**Theorem 8.1 (tropical test).** Compute \(\lambda=\lambda^{(n)}\). The following conditions suffice for \(v_q(D)\le1\).
\[
    \lambda^{(n+1)}=\lambda,\qquad
    D_i:=\sum_{j\in O_i}\frac{\lambda_j}{k_j}<1
                                              \quad(i\in V).        \tag{8.3}
\]
Every denominator in the sum is positive. Equality in the game occurs exactly under (8.1), with the unique laws specified there. In particular every successful test using a nonzero tropical weight gives strict slack.

The stability condition in (8.3) is equivalent to boundedness of (8.2) over all depths. If bounded, its positive support \(S\) is acyclic. On this set the answer has the closed form
\[
 \lambda_S=(I-r A_{SS}^{\top})^{-1} a_S
           =\sum_{h=0}^{|S|-1} r^h (A_{SS}^\top)^h a_S .           \tag{8.4}
\]
The matrix multiplying the marks in (8.4) records the length-graded path counts of the green columns (3.1). One can also test (8.3) by providing an induced DAG \(S\), using (8.4), checking positivity there and checking the nonpositive arguments in (8.2) off \(S\). This variant has the same scope.

**Proof.** The iterates increase weakly from zero. Suppose a directed cycle ever becomes entirely positive. At the last activation time of its vertices one of them has a strictly positive increment. Starting at that time every subsequent increment at the next vertex is at least \(r\) times the preceding increment at this one, since the positive part is already on its linear branch there and all other increments are nonnegative. Iterating around the cycle gives unbounded growth. Otherwise the union of the positive supports is acyclic. The recursion computes the final values there in topological order in at most \(|S|\) rounds, with the remaining coordinates zero. This proves the dichotomy and (8.4). Any nonnegative fixed point bounds the iterates by monotonicity. With an acyclic positive support the given fixed point and the stabilized iterates agree by the same triangular recursion, proving the alternative test.

For a transfer at \(j\) take one unit equally from its incoming neighbors and place it at \(j\). The use of a full incoming set is also described by the first \(g\)-ray of the opposite seed, \(g_j^*=-e_j+\mathbf1_{I_j}\). The transfer vector is \(e_j-(e_j+g_j^*)/k_j\). At a vertex with \(k_j=0\) the recursion gives zero, since \(a_j\le0\). Starting with one unit per vertex, make simultaneous transfers of sizes \(\lambda_j\). The resulting vector \(h_i=1+\lambda_i-D_i\) is positive and has total \(n\). Its load has the exact decomposition
\[
 (M^\top h)_j-n=
   (q-1)\left(a_j+r\sum_{i\to j}\lambda_i-\lambda_j\right)
       -D_j-q\left(\sum_{i\to j}D_i-\lambda_j\right).               \tag{8.5}
\]
The first bracket is nonpositive by (8.2). The last is nonnegative, because each of the \(k_j\) predecessors contributed \(\lambda_j/k_j\) to \(D_i\) when \(k_j>0\), and the claim is immediate otherwise. Thus \(h/n\) works. A positive transfer produces \(D_i>0\) somewhere, hence a strict load. If there were no transfers the law is uniform, so equality is exactly (8.1) by the initial argument. Conversely (8.1) gives zero iterates and passes. \(\square\)

The factor \(r\) here is forced by the accounting. A unit at \(j\) costs \(q\) at each successor and saves \(q-1\) at its own column after withdrawal. Dropping the last two savings in (8.5) is deliberate. It permits a monotone tree polynomial, at the cost of losing some graphs, as §9 will demonstrate.

**Unbounded depth within the successful class.** For every \(b\ge1\) take \(k=(b+2)2^b,\ n=qk\), and start with the directed \(n\)-cycle. Add every arrow from the last \(k-1\) vertices to the first \(b\) vertices, and the arrow \(n-k\to0\), without duplication. The graph is strong and free. After a jump back, one must traverse the interval from at least the last marked head \(b-1\) to the first possible jumping tail \(n-k\) before jumping back again, and \(n-k-b+2>q\). More precisely every segment between successive jumps has length at least \(n-k-(b-1)\), counting \(n-1\to0\) among the jumps.

The first \(b\) indegrees equal \(k\), all others one. The vector
\[
       \lambda_j=r^{j+1}-1\quad(0\le j<b),\qquad
       \lambda_j=0\quad(j\ge b)                                   \tag{8.5a}
\]
is fixed. Indeed \(r-1=1/(q-1)\) and the only possible propagation beyond the marked chain is to \(b\), where \(1+q-n+q(r^b-1)=1-n+q r^b<0\). Its positive support is acyclic and every debit is at most \(b(2^b-1)/k<1\). The value at \(b-1\) after \(s\le b\) rounds is \(r^s-1\), by the same recursion up the chain. Thus stabilization needs exactly \(b\) rounds. In particular truncation to a depth depending only on the girth cutoff cannot compute all successful tropical evaluations.

### 8.2. Canonical coefficients of clipped polytopes

For a full-dimensional bounded polytope \(Y\) in the nonnegative orthant write \(C(Y)\) for the constant coefficient at \(z=0\) of the form of the projective dual to the cone on \((1,-Y)\). The proof of (6.2)–(6.3) gives \(C(Y)=n!\operatorname{vol}Y\). This includes axis-aligned clipping. We will compare such coefficients using smaller polytopes, without finding the optimizing face of \(Y_D\).

Choose a rational \(0<t\le n\). In the unit cube with coordinates \(u_i\) the load caps are \(u_j+q\sum_{i\to j}u_i\le t\), so the clipped body is \(tY_D\cap[0,1]^n\). Use any partition \(\mathcal B\) of the column labels. Define
\[
 \begin{aligned}
 L_b(t)&=\frac1{b!}\sum_{a=0}^b(-1)^a\binom ba (t-a)_+^b,\\
 G_k(t)&=\frac1{q^k(k+1)!}\sum_{a=0}^k(-1)^a\binom ka
       \big((t-qa)_+^{k+1}-(t-qa-1)_+^{k+1}\big),\\
 U_B&=\bigcup_{j\in B}(\{j\}\cup I_j),\qquad
 \mathcal V_B(t)=
 \begin{cases}
 G_{k_j}(t)& B=\{j\},\\
 L_{|U_B|}(t/q)& |B|\ge2 .
 \end{cases}
 \end{aligned}                                                       \tag{8.6}
\]
Here \(L_b\) is used for \(b\ge1\). These are constant coefficients divided by the corresponding factorial. Indeed \(L_b(t)\) is the volume of the cube cut by \(\sum u_i\le t\). Start with the orthant simplex of volume \(t^b/b!\) and translate by one in every coordinate violating its upper cap, using inclusion-exclusion. For \(G_k\) change the \(k\) incoming variables to \(q u_i\) and apply the same argument, with one cap of size one and \(k\) of size \(q\). Thus \(G_k\) gives the exact single-column volume. For a group of columns, the single inequality \(\sum_{i\in U_B}u_i\le t/q\) implies all the caps in that group. Its volume uses only the size of their union. In particular no volume in (8.6) needs a general polytope computation.

**Theorem 8.2 (canonical volume test).** The scalar inequality
\[
                    \prod_{B\in\mathcal B} \mathcal V_B(t)\ \ge\ L_n(t)       \tag{8.7}
\]
implies \(v_q(D)\le1\). For \(n>1\) and \(t<n\) it gives **strict** slack, even at equality in (8.7). Among graphs passing for some \(t,\mathcal B\), game equality holds exactly under (8.1), again with unique optimal laws. With \(\beta=1/v_q(D)\) a quantitative version is
\[
       L_n(t\beta)\ \ge\
          \frac{C(tY_D\cap[0,1]^n)}{n!}\ \ge\
                       \prod_{B\in\mathcal B} \mathcal V_B(t).               \tag{8.8}
\]

**Proof.** The right inequality is positive association for coordinatewise decreasing events. In one variable the covariance of two such functions equals half the integral over two independent arguments of the product of their differences, hence is nonnegative. Condition on one coordinate and apply induction to the rest. The conditional expectations are still decreasing in that coordinate, so the one-variable result completes the induction. Iterate for the intersections of the group events. The left inequality follows from the maximum total \(\beta\) on \(Y_D\) proved in §6. The cube volume \(L_n\) is strictly increasing on \([0,n]\), since any intervening open slab contains an interior cube point and a small ball about it. This proves sufficiency.

Suppose \(t<n\) and \(\beta=1\). The clipped body is contained in the cube cut by \(\sum u_i\le t\), and (8.7) gives equal volume. These compact full-dimensional convex sets must coincide, since a point outside a closed subset would give a positive-volume difference by moving slightly to the interior. The cut plane contains a relatively open facet within the open cube, around \((t/n)\mathbf1\). It must agree with some load plane, since finitely many proper affine subspaces cannot cover a relative open set. The coefficient of \(u_j\) there is one and all other coefficients belong to \(\{0,q\}\), impossible for \(n>1\). At \(t=n\) the product must be one, hence every cap holds on the whole cube by continuity. This is precisely feasibility of the uniform dual. The equality argument at (8.1) applies. Conversely (8.1) passes with singleton groups at \(t=n\). A singleton graph always has value one and satisfies (8.1). \(\square\)

For \(t=q<n\), the grouped factors are \(1/|U_B|!\), and \(G_k(q)=(q^{k+1}-(q-1)^{k+1})/(q^k(k+1)!)\). This gives a particularly simple test with no fitted continuous parameter. The canonical comparison uses a lower bound on the volume of a full-dimensional set of simultaneous load solutions. Neither the best total nor a list of its extremizers enters (8.7).

### 8.3. Higher derivatives can change the verdict

There is a version of Theorem 8.2 using any one prescribed Taylor coefficient of each dual form. For an integer multi-index \(\alpha\ge0\) use the product density \(\prod_i(\alpha_i+1)u_i^{\alpha_i}\) on the unit cube. For a clipped region \(Y\) the resulting probability is
\[
 \mathbb P_\alpha(Y)
    =\frac{\prod_i(\alpha_i+1)}{(n+|\alpha|)!}
                       \partial^\alpha R_Y(0),                     \tag{8.9}
\]
where \(R_Y\) denotes the affine canonical coefficient of the projective dual used to define \(C(Y)\). This is differentiation of (6.3) on a compact set. For a cap \(\sum b_i u_i\le t\) on \(p\) coordinates with \(b_i>0\) put \(b(J)=\sum_{i\in J}b_i\). In those coordinates its probability is
\[
 \frac{\prod_i(\alpha_i+1)}{\prod_i b_i^{1+\alpha_i}}
 \sum_{J\subseteq[p]}(-1)^{|J|}
 \sum_{\substack{0\le\gamma\le\alpha\\ \gamma_{J^c}=\alpha_{J^c}}}
 \left(\prod_{i\in J}\binom{\alpha_i}{\gamma_i}b_i^{\alpha_i-\gamma_i}\right)
 \frac{\prod_i\gamma_i!}{(p+|\gamma|)!}
              (t-b(J))_+^{p+|\gamma|}.                            \tag{8.10}
\]
Indeed put \(x_i=b_i u_i\), use inclusion-exclusion, and translate \(x_i\) by \(b_i\) on the violating coordinates. Expand the shifted powers. The resulting monomial integral on the simplex of total at most \(s\) is \(s^{p+|\gamma|}\prod_i\gamma_i!/(p+|\gamma|)!\), by successive integration using \(\int_0^1 x^a(1-x)^b\,dx=a!b!/(a+b+1)!\), itself obtained by integration by parts.

**Theorem 8.3.** In (8.7) replace every cap volume, including the total cap on the right, by (8.10) with the same exponents on shared coordinates. All conclusions of Theorem 8.2 hold, with the middle term of (8.8) given by the weighted probability (8.9). For the very same cut and grouping, the zeroth derivative can fail while a higher derivative passes on a strong graph for every \(q\).

**Proof.** The covariance argument uses only independence, and the new density is positive throughout the open cube. The strict-inclusion and facet arguments therefore still apply.

Take \(C_n,\ n=16q,\ t=9/32\) with singleton groups. Give every variable exponent \(M_0-1\), \(M_0\ge1\). No translation term with \(J\ne\varnothing\) contributes in (8.10). The ratio of the two sides of the test is
\[
 \left(\frac tq\right)^{nM_0}
 \frac{(M_0!)^n(nM_0)!}{((2M_0)!)^n}.                              \tag{8.11}
\]
At \(M_0=1\) it is \(n!(9/(4n))^n<1\). Indeed \(\log(n!)\le\int_1^n\log x\,dx+\log n\), so the ratio is at most \(en(9/(4e))^n<3n(27/32)^n\), using \(8/3<e<3\) from its series. The last bound is below one at 32 by integer arithmetic and decreases thereafter. In fact the least constant integer \(M_0\) giving success uniformly in this example is **three**. The bounds
\[
      (b/e)^b\le b!\le eb(b/e)^b \tag{8.11a}
\]
follow by bounding the sum of logarithms on either side by integrals. For \(M_0=2\) the ratio is at most \(2en((9/e)^2/12)^n\), tending to zero since \(e>8/3\). For \(M_0=3\) it is at least \(\big((27/(2e))^3/120\big)^n>1\). Indeed \(e<30/11\) by summing through \(1/4!\) and bounding the remaining tail by \((1/120)/(1-1/6)\), and \((99/20)^3>120\). This is a strict improvement at a fixed cut. The cycle also admits other elementary certificates. \(\square\)

## 9. Strong prime separations

Here prime means that no proper set of at least two vertices has the same incidence in both directions with every outside vertex. Nonnormality refers to \(AA^\top\ne A^\top A\). The diagonal entries alone detect it at a vertex whose two degrees differ.

### 9.1. The common obstructions

We record the arguments used on both families. A chordless directed rim with an exterior vertex \(h\) receiving from the entire rim precludes an admissible quasi-Cartan signing. Such a signing requires odd parity of positive signs on precisely the directed chordless cycles. Each consecutive rim pair with \(h\) is a transitive triangle, of even parity. Add these equations modulo two. The spokes cancel and the rim would have even parity. This also exhibits a cycle in a reverse ball of radius one.

Two disjoint induced \(C_g\)'s force every reddening word to have length at least \(n+2(g-2)>n+q-1\). Reserve a singleton crossing per vertex by rank-one restriction. By §3.3 and Theorem 3.2 each rim needs \(2g-2\) crossings supported on it, hence at least \(g-2\) beyond the reserved ones, with no sharing. The two cycles also exhaust more than one unit of the first budget of [Pillar 43, Theorem 4](../astra_datg43_total_positivity_talaska_immanants_quiver_mutation_allq/report.md), since each contributes \((q/(g-1))^g=1\). Its unique-short-cycle tests do not apply.

We use one local mutation calculation. Suppose there are \(z\to x\to y\), no \(y\to z\), and all three send to \(h\). Mutate \(y\), then \(x\). The first move doubles \(x\to h\), leaves \(z\to x\) and retains at least one \(z\to h\). The second produces at least three \(z\to h\), and the triple \(z,h,x\) is cyclic with a double \(h\to x\) and \(x\to z\) of multiplicity one. On cyclic triples with sorted weights \(a\le b\le c,\ b\ge2,\ c\ge3\), mutating opposite the smallest replaces it by \(bc-a>c\), retaining cyclicity. For \(b=2\) we have \(c>2\ge a\), and for \(b>2\) we have \((b-1)c>c\ge a\). Iteration is unbounded. Internal mutation on an induced triple uses only its own entries. This excludes finite mutation type.

Finally five distinct incoming neighbors at \(h\) suffice for **wildness** of the path algebra killed at paths of length \(q+1\). Over a field take a space \(W\) with two arbitrary operators \(X,Y\). Put \(W^2\) at \(h\), one \(W\) at each of the five tails, and zero elsewhere. Use the inclusions
\[
        u\longmapsto (u,0),\ (0,u),\ (u,u),\ (u,Xu),\ (u,Yu)       \tag{9.1}
\]
on the five arrows and zero on every other arrow. All paths of length two act as zero. The first three inclusions force a morphism at the center to be \(\operatorname{diag}(f,f)\), the last two require simultaneous intertwining, and all five tail maps equal \(f\). This exact fully faithful functor is given by finite free matrices over the free algebra on two generators, hence is a representation embedding witnessing wildness. The path \(z\to x\to h\), shortcut \(z\to h\), with a further predecessor at \(x\) when available, also violates the bypass condition of [Pillar 36, Theorem 6](../astra_datg36_directed_representation_theory_quivers_king_stability_allq/report.md). Below we specify that predecessor. These are direct obstructions to the named hypotheses. Primality also excludes generation by a complete substitution with at least two blocks and a nonsingleton child, since each child would be a module. This last observation does not exclude certificates obtained by completing missing joins. No separation from every earlier sufficient condition is asserted.

### Theorem 9.1. A dense family certified by the tropical test

Fix \(d\ge12\), \(l=qd+1\). Take \(g=q+1\) cyclically indexed cells, of sizes \(s_0=l+2\) and \(s_i=l\) otherwise. Inside cell \(i\) put \(I(s_i,d)\) with labels starting at zero. Join each cell to its successor as follows. A head labeled \(b\) omits just the five tails
\[
              b,b+1,\ldots,b+4\pmod {s_i}
                   \quad\text{in its preceding cell }i .           \tag{9.2}
\]
The head \(h=(1,0)\) instead receives the entire preceding cell. There are no other arcs.

These graphs are strong, prime, nonnormal, irregular and \(q\)-free. They pass (8.3) with \(v_q<1\) and fail all the common tests of §9.1. They have **no \(q\) disjoint open rows anywhere**, so in particular the exterior certificate of [Pillar 3, Theorem 7](../astra_datg3_quiver_path_algebra_nullstellensatz_modq_allq/report.md) fails.

**Proof.** A closed walk using joins needs at least \(g\) of them. Internally a positive step sum from at most \(q\) steps is at most \(qd<s_i\). Unit steps and nonempty joins give strength. The order is \(n=gl+2=1+q(l+d)+2\). The special head has \(k_h=l+d+2\), and every other \(k_j\le l+d-3\). Thus the uniform dual fails. In (8.2), \(a_h=2\), and for \(j\ne h\) even \(a_j+2r\le(-3q-2+2q)/(q-1)<0\). The stable vector is \(2e_h\), with \(D_i\le2/k_h<1\). This proves strict slack. The outdegree of \(h\) is at most \(l+d\), so normality fails. Outdegrees in cell zero cannot be constant because the total number of omitted joins there is \(5(l-1)=5(l+2)-15\), indivisible by \(l+2>15\).

Each internal interval is prime. Indeed in a nonsingleton module let \(s\) be the least clockwise gap between successive members, from \(a\) to \(a+s\). If \(s>1\), the outsider \(a+1\) receives from \(a\) and misses \(a+s\), since \(s\le s_i/2\) and \(s_i>2d\). A consecutive pair \(a,a+1\) forces \(a+d+1\) into the module because it receives from only the latter. Every intermediate vertex after \(a+1\) then belongs as it receives from \(a\) and sends to \(a+d+1\). Iteration fills the cell. No whole cell is a module, by a partially joined head. If a module meets several but not all cells, take a met cell immediately following a missed one. An entering edge from that missed cell cannot reach another met cell. If all cells are met, every exterior vertex would miss at least one met cell in its outgoing direction since \(g\ge3\). It could then send no edge to the module, contradicting strength for a proper module. This proves primality.

The first cell contains a \(g\)-cycle with steps \(d,\ldots,d,3\) and each other cell one with steps \(d,\ldots,d,1\). These cycles are chordless, since either direction of a chord would give a shorter directed cycle. The first rim sends to \(h\). Take \(z,x,y\) at labels \(1,2,3\) in cell zero and the extra predecessor \(0\to2\). This proves every obstruction of §9.1.

Each tail misses at most ten vertices of the next cell, because each of five residue classes has at most two representatives. Two rows in one cell consequently share a successor in the next cell, of size at least 25. Two rows in consecutive cells intersect there too, since the later row has \(d>10\) internal successors. Thus disjoint rows occupy nonconsecutive distinct cells, at most \(\lfloor g/2\rfloor<q\). \(\square\)

### Theorem 9.2. A volume certificate when the tropical test fails

For any \(l\ge6q\) put \(n=(2q+1)l,\ k=3l,\ a=n-k,\ T=\{a,\ldots,n-1\}\). Start with the directed \(n\)-cycle, and make every tail in \(T\) point to both 0 and 1, counting a preexisting arrow just once. For each \(b\in\{a,a+g+1\}\) add \(b+g-1\to b\). Thus two disjoint consecutive segments in \(T\) become \(g\)-cycles.

These graphs are strong, prime, nonnormal, irregular and \(q\)-free. They fail all the common tests of §9.1 and the tropical test, but pass (8.7) strictly at \(t=q\) with just one nonsingleton group, \(\{0,1\}\).

**Proof.** The Hamilton cycle gives strength. A return using a jump from \(T\) to 0 or 1 must travel from 0 or 1 back to \(T\), needing at least \(a-1\) steps, and \(a>q\). A cycle remaining in \(T\) must traverse a whole closed segment, as the two backward arcs are internal to disjoint segments. This proves freeness. The two rims send to 0. There are at least four unused consecutive tails after the second rim since \(k\ge 18q\). Take \(z,x,y\) successive there for the two mutations. The path \((a+g-1)\to a\to0\) has the shortcut to 0 and extra predecessor \(a-1\to a\). This gives the common obstructions. Vertex 0 has outdegree one and indegree \(k\), whereas \(k_1=k+1\) and the tail degrees vary. In particular the graph is nonnormal and irregular.

If \(U\) were a proper nonsingleton module, an entering edge by strength gives \(U\subseteq O_x\) for some \(x\notin U\). Thus \(x\in T,\ |U|\le4,\ U\subseteq\{0,1\}\cup T\). It cannot contain 1, because 2 has just that predecessor. It cannot contain 0 with a tail \(u\), since some tail outside \(U\) misses \(u\) and hits 0, using \(k-|U|>2\) and \(k_u\le2\). Finally two targets in \(T\) of the same \(x\) must be a segment start \(b\) and the vertex \(b+g\) immediately after that segment. The outsider \(b-1\) hits just the former of the two. This proves primality.

For the tropical test \(a_0=(qk-n+1)/(q-1)>l\), where subscripts on \(a_j\) refer to (8.2). Any stable answer has \(\lambda_0>l\) and \(\lambda_1\ge a_1+r\lambda_0>2l+1\). Every tail then has \(D_i>l/(3l)+(2l+1)/(3l+1)>1\). Thus (8.3) cannot hold.

For (8.7) the group uses \(u=3l+2\) coordinates. The two segment starts have indegree two, the remaining singletons indegree one. We have \(G_1(q)=1-1/(2q)\ge3/4\) and \(G_2(q)\ge1/8\) by requiring the two incoming variables to sum to at most \(1/2\). It suffices to show
\[
       \frac{(3/4)^{n-4}}{64\,u!}>\frac{q^n}{n!}\ \ge L_n(q).     \tag{9.3}
\]
Indeed \(n!/u!\ge(16q)^{n-u}\) since \(3l\ge18q\). Use \(4/3<2^{1/2}\) and \(q\le 2^{q-1}\), the latter by induction. Then
\[
   4(n-u)-n/2-(q-1)u=(4q-11/2)l-2q-6>6 \tag{9.4}
\]
by \(q\ge2,\ l\ge6q\). This gives \(16^{n-u}>64(4/3)^n q^u\), proving (9.3). Theorem 8.2 gives strict slack. \(\square\)

In both families the five leaves in (9.1) may be selected at the common head. The same examples also violate the entry and proper-subgraph form tests of Pillar 36. Three or more paths of length at most two join \(z\) to \(h\) in Theorem 9.1 by internal successors. In Theorem 9.2 use a segment end with its two successors in \(T\) and the direct arrow to 0. Even the maximum-column excess bound (21a) there fails. For \(C=\sum_{j=0}^q A^j\), the first family has \(C_{ih}\ge d+1\) at every tail in cell zero. In the second family the two segment ends each contribute at least one to \(\sum_i[C_{i0}+C_{0i}-2]_+\), and each of the \(k-2\) tails up to label \(n-3\) admits paths to 0 of lengths one, two and three by advancing on the backbone. For \(q\ge3\) the latter give excess at least \(k-2\), and for all \(q\ge2\) the two segment ends alone give at least two. The first family thus has excess at least \((l+2)(d-1)\). For the second use \(k-2\) when \(q\ge3\) and two at the lower endpoint. In each case the excess exceeds \(q(q-1)/(2(q+1))\). On a proper subset consisting of five leaves and the center the hereditary form \(\sum u_i^2-\sum_{i\to j}u_i u_j\) at center weight two and leaf weights one is at most \(4+5-10<0\).

## 10. How much of the initial seed must stay marked?

The information lost here is the identification of vertices **between** small induced seeds. Even very rich data on each seed then have a sharp limitation. Assemble in column \(i\) of \(R\) the new \(g\)-vector obtained by mutating the initial seed once at \(i\), independently for every \(i\). Homogeneity of the summand without \(y_i\) in the principal exchange relation gives
\[
 R_{\cdot i}=-e_i+\sum_j[-b_{ji}]_+e_j,
 \qquad R=A^\top-I.                                               \tag{10.1}
\]
The columns come from different seeds. In general they do not constitute a cluster.

For each \(s\le k\), take the multiset of all matrices \(R[S,S]\) on \(s\)-element subsets, each up to simultaneous row and column permutation. Call their collection the **deck of order \(k\)**. By (10.1) it is exactly the induced directed subgraph deck through that order. Equivalently one may decorate every card by the entire principal-coefficient pattern of that induced seed, including its \(F\)-polynomials at every word, and its scattering diagram up to equivalence, with the initial basis retained within the card. Such decorations are determined by the card. This also gives every multiset of support restrictions of the scattering data of §§4–5, including the quantum wall factors and opposite-chamber theta coefficients, through total degree \(k\), with coordinates restricted to the support. Indeed killing all positive degrees involving an outside index is a Lie quotient since degrees add. No common identification of the supports is asserted.

[Pillar 44, §7.1](../astra_datg44_directed_additive_combinatorics_plunnecke_bsg_gowers_allq/report.md) already separates equality from slack with matching bounded directed patterns and even matching labeled degrees. The issue here is the **exact first separating order** together with a global polynomial in independent labeled variables. In our construction a higher moment of the degrees detects that order.

### Theorem 10.1. A strict threshold at any prescribed support size

For every \(k\ge q\ge2\) there exist two strong \(q\)-free digraphs on
\((q+1)(3+3\cdot 2^{k-2})\) vertices, neither isomorphic nor opposite, with the following simultaneous properties.

1. Their decks agree through \(k\) and differ at \(k+1\).
2. Under one global identification their undirected graphs agree and so do the polynomials
   \[
   \det\big(\operatorname{diag}(X_i)+uA+vA^\top+w\mathbf1\mathbf1^\top\big)     \tag{10.2}
   \]
   in *independent* diagonal variables and three scalar indeterminates. In particular all labeled principal minors of \(R\) and of \(B\) agree. Even the inventories by cycle type of partial cycle covers on every labeled subset agree.
3. The full **labeled coefficient array** of the quantum product (4.4) agrees through degree \(q+1\), including its first cycle correction. Here the multiplication table is forgotten.
4. Their game values, in some order, are
   \[
                        1,\qquad \frac{q+1/2}{q+1}.                 \tag{10.3}
   \]

**Proof.** In a word \(W=(a_1,\ldots,a_t)\) of positive integers replace each letter by an independent layer of that size. Put every arrow from an earlier layer to a later layer. Write \(H(W)\) for this graph and \(D(W)=C_{q+1}[H(W),\ldots,H(W)]\). The layers are acyclic. A closed walk crossing slots must make at least \(q+1\) crossings. Complete joins also give paths between every two vertices, including a return to a different vertex of the same slot.

Write \(m=q+1\), \(s=\sum_i a_i\), \(h=a_t\). In each slot give mass \(1/m\) uniformly to its last layer. As a column law this gives external score \(q/m\) and internal scores \(1/(mh)\) on the last layer and \(q/m\) elsewhere. As a row law the external load is \(q/m\) and the internal load is at most \(1/(mh)\), since those last vertices have no internal successors. Therefore
\[
                  v_q(D(W))=\frac{q+1/h}{m}.                       \tag{10.4}
\]

Take \(r=k-1\) and use the two words \(3U_r,3V_r\), where juxtaposition denotes concatenation and
\[
 U_1=12,\quad V_1=21,\qquad U_{j+1}=U_j V_j,\quad V_{j+1}=V_j U_j. \tag{10.5}
\]
They contain the same numbers of each letter and end with different letters, proving (10.3) and the order formula. Minimum outdegree is \(s\), attained \(mh\) times. Minimum indegree is \(s\), attained \(3m\) times. These multiplicities rule out both isomorphism and opposition.

To count the cards of one slot, take noncommuting letters \(z_i\) of weight \(i\), and form
\[
 P(W)=\prod_{a\text{ in order in } W}
              \left(1+\sum_{i=1}^a {a\choose i}z_i\right).
                                                                    \tag{10.6}
\]
A monomial records the ordered nonempty layers of a chosen subset. Its coefficient counts the subsets, including the binomial choices of vertices. Let \(\Delta_j=P(U_j)-P(V_j)\) and \(c_j=3^{j-1}2^{(j-1)(j-2)/2}\). The lowest nonzero homogeneous part of \(\Delta_j\) is
\[
          (-1)^{j-1}c_j\operatorname{ad}_{z_1}^{j}(z_2)
              \quad\text{in weight }j+2,                          \tag{10.7}
\]
where \(\operatorname{ad}_a(b)=ab-ba\). In fact \(\Delta_1=z_1z_2-z_2z_1\). The recurrence gives
\(\Delta_{j+1}=[\Delta_j,P(V_j)]\).
The constant term commutes, and the linear term of \(P(V_j)\) is \(3\cdot2^{j-1}z_1\). This proves (10.7) by induction, since the coefficient of \(z_2 z_1^j\) in the displayed part is \(-c_j\). The common prefix multiplies on the left by a series of constant term one and does not alter that part.

Through weight \(k\) the slot counts consequently coincide. Multiplying the counts independently over the ordered cycle slots gives equal decks, even if different choices of slot occupancies give isomorphic graphs. At weight \(k+1\), every contribution meeting at least two slots is still the same. For an explicit distinguishing statistic use
\[
          T_k(D)=\sum_x {\#\{j:R_{jx}>0\}\choose k}.              \tag{10.8}
\]
This counts a center with \(k\) distinct out-neighbors, forgetting edges among the latter. On the monomials of (10.7) the induced graph has one such center exactly when its first layer is a singleton. The sum of all coefficients in (10.7) is zero, by commutation upon evaluation at one. The sole monomial starting in \(z_2\) has coefficient \(-c_r\). Thus
\(T_k(D(3U_r))-T_k(D(3V_r))=m c_r\).
This proves the sharp deck threshold by a single moment of the positive supports of the first \(g\)-vectors.

Identify layers of equal size in each slot, leaving their vertices fixed while changing the order of layers. This preserves the underlying graph. In the expansion of (10.2) in the \(X_i\), each coefficient is a principal determinant of \(uA+vA^\top+w\mathbf1\mathbf1^\top\). If two selected vertices lie in one layer their rows coincide. Otherwise, sorting the selected vertices in each slot by the current order gives the same matrix in both cases, by simultaneous row and column permutation. This proves (10.2).

For the cycle inventory keep any prescribed set of unused vertices fixed. In each directed cycle decompose the remaining vertices into cyclically maximal runs within individual slots. These runs are well defined because a slot is acyclic. In a run all layers are distinct and increasing. Sort that run in the new layer order. The crossing arcs still exist, the internal arcs hold by construction, and sorting back is inverse. This bijection preserves cycle lengths separately.

Every directed \(m\)-cycle in this construction makes exactly one full round of crossings and uses no internal edge. Thus even its arrows are unchanged. Formula (4.4) now proves the assertion about the global quantum array. The distinction about multiplication is essential since the multiplication of singletons in (4.1) already detects direction. \(\square\)

### Theorem 10.2. Recovery with and without an underlying graph

On the entire family \(D(W)\), the multiplicity of minimum outdegree is a coarsest sufficient directed statistic at fixed \(q\). On the pair of Theorem 10.1 exactly one bit beyond the common bundle suffices and is necessary. On unrestricted strong \(q\)-free graphs the following worst-case bounds hold for the number of marked columns of (10.1) when the retained set is arbitrary.

* With the labeled undirected graph given, or even with the entire labeled array (4.4) through degree \(q+1\), any \(n-1\) columns suffice. A set of \(n-2\) can miss equality even when only one edge direction is undecided.
* Without the undirected graph all \(n\) columns suffice, and \(n-1\) can miss equality.

**Proof.** The multiplicity is \(mh\), so (10.4) gives a bijection between its possible values and the game values. Consequently every statistic sufficient for the value determines this multiplicity. On the pair one may simply record whether it is \(m\). The lower bound is (10.3). With a skeleton, each available column orients every incident edge since digons are excluded. Thus a vertex cover suffices, in particular any \(n-1\) vertices. The coefficient of \(X^{e_i+e_j}\) in (4.4) is \(c_1^2\) or \(t c_1^2\) according as that pair is absent or present, where \(c_1\) is as in (4.2). Hence the array supplies the skeleton. Without a skeleton (10.1) recovers all arcs from the full list.

For sharpness let one slot of \(C_m\) be a three-vertex graph, with all other slots singletons. Use the chain \(a\to b\to c\) as the common comparison graph. For the first bound reverse \(b\to c\), retaining every column except \(b,c\). This reversal preserves the skeleton and all shortest cycles, hence also (4.4) through degree \(q+1\). For the second add \(a\to c\), retaining every column except \(a\). All graphs are strong and free by the same projection argument. Both changes give a universal sink in the slot, hence internal value one by the two point masses there. Uniform slot masses concentrated on internal sinks now give value one globally.

In the chain the internal value is \(q/(q+1)\), certified by column and row laws \((0,1,q)/(q+1)\) and \((1,0,q)/(q+1)\). Write \(t_i\) for the respective internal values, so exactly one is below one. If a global column law with slot masses \(b_i\) gave every score at least one, then
\[
               1\le t_i b_i+q b_{i+1}\le b_i+q b_{i+1}
                         \quad(i\bmod m).                           \tag{10.9}
\]
Upon summing, both inequalities must be tight everywhere. The last equality forces \(b_i=1/m\), since each successive deviation from \(1/m\) is \(-1/q\) times the preceding one. This contradicts tightness at the chain. Compactness gives strict slack, as required. \(\square\)

The two thresholds refer to different observation rules. The deck permits independent relabeling on every subset. The column bounds keep one coordinate system throughout and concern worst-case erasures, with no assertion that a given graph needs that many queries.

## 11. Exact checks and the remaining question

The arguments above apply to arbitrary integers in their stated ranges. The accompanying [standalone verifier](verify_astra_datg61.py) checks finite specializations independently of the universal proofs. Its matrix operations use integers and rational numbers. In particular \(t\) in the quantum torus is tested by exact rational evaluations, with no numerical approximation to the classical limit.

| Subject | Finite checks |
|---|---|
| Mutation and coefficients | Rectangular exchange on all rotated cycle prefixes for \(3\le m\le10\), both reddening constructions, a breadth-first search with singleton pivots through \(m=6\), four acyclic interval sweeps, orders of cyclic blocks, mixed-word binomial expansions and twelve alternating steps on each of three triples. |
| Scattering | Series at \(t=2,3/2\), factorization by weight, thin stability versus independent flow elimination, the shortest-cycle correction and chamber coefficients for \(2\le q\le6\), repeated degrees through five on a DAG, and connected-set counts on intervals of steps one and two. |
| Positive geometry | Vertex enumeration and two pulling orders for the forms on three cycles, \(I(5,2)\) and two small games. Tests of the cleared adjoint, pole order, regular residue, the rank-one network Jacobian, the determinant on a substitution and maxima on a product grid. Independent clipped-volume computations by simplex determinants. |
| Certificates | Ancestor-closed subsets on small trees of walks, successful chains of depths one, three, four and six, the equality branch on cycles, translated simplex moments and (8.11) for \(2\le q\le12\). |
| Prime families | Theorem 9.1 at \(d=12,\ q=2,3,5\) and Theorem 9.2 at \(l=6q,\ q=2,3,5,7\). Tests include shortest-return exclusion, both reachability directions, degree imbalance, modular refinement, signing parity, growth under mutation, disjoint rims, star and bypass witnesses, column excess and the two inequalities. |
| Blindness | Word series through \(k=8\), paired graphs at \(k=q\le6\), direct deck enumeration for orders up to 40, two labeled determinant specializations and selected cycle inventories at \(k=q\le4\), and the column-erasure constructions through \(q=9\). |

The primality check uses an additional elementary observation. In a strong graph any proper nonempty module is contained in some outgoing row, by an entering edge. Within each row split a block whenever an exterior vertex distinguishes its members in either direction. A module contained in the block stays in one piece. A nonsingleton block which cannot be split would itself be a module. Thus refinement to singletons in every row verifies primality without enumerating every subset.

From the workspace root the check is

~~~sh
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg61_directed_cluster_scattering_positive_geom_allq/verify_astra_datg61.py
~~~

The finite checks do not replace a proof over all \(q\). The conditional bounds on green lengths do not decide the existence of maximal green sequences on arbitrary towers. The chamber coefficient array in §10 omits the multiplication law, and no blindness is asserted for a fully labeled seed. The two score criteria are sufficient conditions. In particular an unbounded tropical recurrence or a failed volume comparison supplies no violation. **The unrestricted weighted and literal all-\(q\) Caccetta–Häggkvist assertions remain open here.**
