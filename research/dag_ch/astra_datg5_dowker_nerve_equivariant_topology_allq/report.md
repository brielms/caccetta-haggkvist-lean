# Directed neighborhoods, shortest cycles and the weighted CH simplex

**DATG · Pillar 5**  
*Dowker duality, circular nerves, equivariant Hom complexes and the geometry of a minimal obstruction*

## Abstract

Two nerves occur naturally in this problem. One records which vertices can use the same successor. The other records which linear inequalities on vertex weights can hold together. They answer different questions.

For the first nerve we prove a weighted Caccetta–Häggkvist theorem with an equality classification. Suppose the common-successor complex of a sinkless \(q\)-free digraph is representable as the nerve of circular arcs. Then
\[
                 \sum_i(1-qw(O(i)))_+\ \ge 1                         \tag{1}
\]
for every probability law. In particular some \(w_i+qw(O(i))\le1\). If the minimum is one at a strictly positive law, the law is uniform and the graph is a tight interval circulant. The proof passes through a random translate of a regular polygon, a negative Lehman pair, and equality in cyclic interval growth. We also give homological and Leray criteria without a circular representation.

On the tight circulants all ball nerves admit an exact sphere or wedge calculation. The directed flag complex is a circle up to homotopy. The shortest-cycle Hom complex is equivariantly a free orbit at outdegree one, and equivariantly a circle at every larger outdegree. We give substitution formulas for all three constructions and a relative index bound on order involving both endpoint degrees of a directed path.

For the second nerve we prove that adjoining the coordinate facets turns coverage into a single homology test. We describe the precise KKM quantifiers, a balanced-family criterion on a finite enlargement of the label set, and the inverse matrix and boundary contacts of a smallest hypothetical hole. A universal source and a nested tight example exhibit two different losses of information.

**Scope.** The proofs are uniform for all integers \(q\ge2\). The unrestricted weighted and ordinary conjectures remain unresolved here. The [standalone verifier](verify_astra_datg5.py) checks finite instances with exact arithmetic. Its output is separate from the proofs. The chapter makes no priority claim for the general tools it uses.

| Question | Main conclusion | Section |
|---|---|---|
| Which directed relation is being realized? | Duality on face posets and a precise disjointness statement | 1 |
| Which ball scales have higher homology? | An integer quotient and remainder determine the answer | 2 |
| Can topology imply CH? | Colorful homology, 1-Lerayness and circular representability give sufficient conditions | 3–4 |
| What happens under substitution? | Link and common-witness formulas | 5 |
| What does cyclic symmetry detect? | Exact tight Hom type, index, cell counts and a path bound | 6–7 |
| What would failure look like? | A spherical augmented nerve and, at minimal order, an explicit simplex of failing laws | 8–9 |
| What is checked computationally? | Oriented boundary ranks, rational bases, intersections, shifts and controls | 10 |

## 1. Relations and conventions

Let \(D=(V,E)\) be finite, loopless and nonempty, \(n=|V|\), \(A_{ij}=[i\to j]\), \(O(i)=\{j:i\to j\}\), \(I(i)=\{j:j\to i\}\), and \(\delta=\min_i |O(i)|\). Write \(m=q+1\). The condition \(\mathrm{QFree}(q)\) means that every directed cycle has length greater than \(q\). It is equivalent to the absence of positive closed walks of length at most \(q\), by cutting at repeated vertices. In particular \(D\) is oriented. A sink proves the desired inequality immediately. Normalize nonzero nonnegative weights to the simplex \(\Delta_V\), and write \(w(S)=\sum_{j\in S}w_j\).

Use \(M=I_n+qA\) and let \(W_q(D)\) mean
\[
              \forall w\in\Delta_V,\qquad \min_i(Mw)_i\le 1.         \tag{2}
\]
The uniform law gives \(n\ge q\delta+1\). Conversely, the **universal** unweighted assertion for the same \(q\) implies the weighted one. A strict failure persists at rational weights. Restrict to their support and clear denominators to obtain integers \(a_i>0\) with \(a_i+q a(O(i))>L=\sum a_i\). Replace \(i\) by the circulant on \(qt a_i+1\) vertices with steps \(1,\ldots,t a_i\), and put all arcs between blocks prescribed by \(D\). Each block is \(q\)-free by summing steps. Any short cycle leaving a block would project, after removing stays, to a forbidden closed walk. Writing \(V\) for the remaining support, the order is \(qtL+|V|\), and the degree at block \(i\) is \(t(a_i+q a(O(i)))+|O(i)|\). Large integer \(t\) contradicts the unweighted assertion. No equivalence on a single fixed graph is used.

### 1.1. Two Dowker complexes

For a relation \(R\subseteq P\times C\), let \(D^+(R)\) consist of the subsets of a row neighborhood, and \(D^-(R)=D^+(R^\top)\). Thus the plus complex lives on targets, the minus complex on sources. The empty face is always present. Labels in no singleton face are ghosts. Use \(\Delta(S)\) for a simplex and \(\{\varnothing\}\) for the complex having just the empty face, with empty realization and reduced homology \(\mathbb Z\) in degree \(-1\). It is the unit for simplicial joins.

**Duality.** On nonempty faces take all common witnesses on the other side. These two order-reversing maps are mutually inverse up to homotopy on order complexes, since each composite contains the original face and hence is homotopic to the identity by the order homotopy lemma. Order complexes here are barycentric subdivisions. Under an inclusion of relations the two choices of witnesses are nested, giving naturality up to homotopy. This is the finite Dowker argument. See [Chowdhury and Mémoli, finite functorial Dowker theorem](https://arxiv.org/abs/1608.05432) and [Dochtermann and Singh, Theorem 4.3](https://arxiv.org/abs/2108.10948) for the directed-edge Hom model.

For \(1\le k\le q\) use the strict relation \(1\le d_D(u,v)\le k\) or its closed version \(d_D(u,v)\le k\). Write \(B_k^+(v), B_k^-(v)\) for **closed** balls and \(U_k^\pm(v)=B_k^\pm(v)\setminus\{v\}\). For \(a+b\le q\),
\[
                        B_a^+(v)\cap U_b^-(v)=\varnothing.            \tag{3}
\]
Indeed two witnessing walks concatenate to a prohibited return. When \(a+b+1\le q\) there is also no edge from \(U_a^+(v)\) to \(U_b^-(v)\). These are rooted statements. They do not supply a rotation on a nerve. Even a directed path has (3), and its closed first plus complex is an interval, which cannot admit a free action of a nontrivial finite cyclic group.

The directed flag complex \(\mathrm{dFl}(D)\) consists of ordered vertex sets with every forward edge. In an oriented graph a face has a unique order, so we can use the underlying abstract simplicial complex. For a tournament the requirement is transitivity. The ordinary clique complex of the underlying graph can contain many additional faces.

## 2. The exact ball and flag spectrum of tight circulants

Write \(T(q,d)=C_{qd+1}^{1,\ldots,d}\) for \(d\ge1\), with labels modulo \(n=qd+1\). Let \(N(n,s)\) be generated by every interval \([i,i+s]\) in the positive cyclic order, including both endpoints. The parameter \(s\) is the span, one less than the size.

**Theorem 2.1.** The two strict \(k\)-ball complexes of \(T(q,d)\) are both \(N(n,kd-1)\). The two closed complexes are both \(N(n,kd)\). Its directed flag complex is \(N(n,d)\simeq S^1\).

In each case, \(s=n-1\) gives a simplex. Otherwise put \(t=n-s\) and write \(s=\ell t+r\), \(0\le r<t\). The homotopy type, reduced integral homology and connectivity are given by

| Condition | Type | Only nonzero reduced group | Connectivity | Euler characteristic |
|---|---|---|---|---|
| \(s=n-1\) | point | none | \(\infty\) | \(1\) |
| \(r=0\) | \(\bigvee^{t-1} S^{2\ell}\) | \(\mathbb Z^{t-1}\) in degree \(2\ell\) | \(2\ell-1\) | \(t\) |
| \(r>0\) | \(S^{2\ell+1}\) | \(\mathbb Z\) in degree \(2\ell+1\) | \(2\ell\) | \(0\) |

Add one copy of \(\mathbb Z\) in degree zero to pass to ordinary homology. Strict radius one at \(d=1\) gives \(n\) isolated points. At \(d\ge2\) it gives a circle. Strict radius \(q\) always gives \(\partial\Delta_V=S^{n-2}\), whereas closed radius \(q\) fills it.

**Proof.** Positive displacements up to \(kd\) are obtainable in at most \(k\) steps, by taking steps of size \(d\) and a final remainder if needed. There is no wrap back to the start. Reversal just moves the starts of the generating intervals. A transitive face has a first vertex \(i\), so lies in \([i,i+d]\). The entire interval is transitive since \(2d<n\).

For the topological calculation we use [Adamaszek, Adams, Frick, Peterson and Previte-Johnson, Proposition 3.5 and Theorem 3.6](https://arxiv.org/pdf/1410.4336#page=4). Their double suspension for \(n/2\le s<n\) replaces \((n,s)\) by \((s,2s-n)\). It fixes \(t\) and subtracts \(t\) from \(s\). This gives exactly \(\ell\) double suspensions. At span zero there are \(t\) points. For \(0<r<(t+r)/2\), closed arcs of length \(r\) on the circle of circumference \(t+r\), starting at the integers, cover the circle and have connected contractible nonempty intersections. Their nerve is \(N(t+r,r)\), since an intersection contains an integer endpoint. This proves the table and explains why treating all radii as good arc covers would fail. In the odd-sphere range there is also a geometric model inside \(N(n,s)\), the boundary of the cyclic polytope of dimension \(2\ell+2\) on these labels, by [their Theorem 5.9](https://arxiv.org/pdf/1410.4336#page=8). \(\square\)

For example, \(T(5,1)\) at closed radius three has \(s=3,t=3\), hence two 2-spheres wedged at a point. For \(T(5,2)\) strict radius three is still a circle and strict radius five is a 9-sphere.

## 3. From the topology of common successors to CH

Assume there is no sink. In this section
\[
 K=D^-(E)=\{\sigma\subseteq V:\exists j,\ \sigma\subseteq I(j)\},
 \qquad r(S)=\max_j|I(j)\cap S|.
\]
Thus \(K\) is the nerve of the sets \(O(i)\) **with their rows retained**. An induced complex \(K[S]\) still allows witnesses outside \(S\). Replacing it by the nerve of \(D[S]\) would change the argument.

### 3.1. Witnesses and the sharp extra unit

Let \(\theta(K)\) be the fewest faces covering all row labels. This equals the minimum number of targets meeting every \(O(i)\), by choosing one target per face. Such a target set \(T\) induces a subgraph with no sink and hence contains a cycle. Consequently
\[
        \theta(K)\ge q+1,\qquad
        |S|>q r(S)\quad\Longrightarrow\quad W_q(D).                  \tag{4}
\]
For the implication sum the scores over \(S\). Their sum is at most \(w(S)+q r(S)\le1+q r(S)\le |S|\). This also proves weighted CH whenever the face cover number rounds up exactly from \(\max_{S\ne\varnothing}|S|/r(S)\).

If \(q\) rows have disjoint out-neighborhoods then \(n\ge q\delta+1\). Otherwise equality in the packing estimate would force their union to be \(V\). Each chosen vertex would have a predecessor among the chosen vertices, giving a forbidden cycle. For \(q+1\) disjoint rows (4) gives the weighted conclusion.

**Theorem 3.1 (Leray criterion).** If \(K\) is 1-Leray over any field then \(W_q(D)\) and \(n\ge(q+1)\delta\). The same holds if the out-neighborhoods have the Helly property (every pairwise intersecting subfamily meets) and the one-skeleton of \(K\) is perfect. Deleting at most one row label to achieve either condition still proves \(n\ge q\delta+1\).

**Proof.** A 1-Leray complex has vanishing reduced homology in degrees at least one on every induced subcomplex. A minimal nonface of size at least three would give an induced simplex boundary. Thus \(K\) is flag, exactly the Helly property above. Its one-skeleton is chordal, since an induced chordless cycle of length at least four would contribute first homology. In a chordal graph successively select a simplicial vertex and discard its closed neighborhood, using the simplicial vertex theorem for chordal graphs. These neighborhoods partition the vertices into cliques and the selected vertices form an independent set of the same size. More generally the same equality of clique cover number and independence number holds for perfect graphs by the perfect graph theorem. The cliques are faces. Now apply (4) and the two packing arguments. Deleting one label lowers the face cover number by at most one. \(\square\)

### 3.2. A homology obstruction on induced nerves

Fix a field and set \(\eta(L)=\min\{j+1:\widetilde H_j(L)\ne0\}\), taking \(\infty\) for an acyclic complex. In particular \(\eta(\{\varnothing\})=0\).

**Theorem 3.2 (colorful obstruction).** Every sinkless \(q\)-free digraph has a nonempty set \(S\) with
\[
                              q\eta(K[S])<|S|.                       \tag{5}
\]
Consequently it satisfies weighted CH if \(q\eta(K[S])\ge |S|\) whenever \(|S|\le q r(S)\). For ordinary CH it suffices that \(\eta(K[S])\ge\min(\delta,r(S))\) for all nonempty \(S\).

**Proof.** Form the join of \(q\) copies of \(K\) and color each copy of label \(i\) by \(i\). A face meeting every color would cover \(V\) by \(q\) faces of \(K\). This contradicts (4). On colors \(S\) the join has first reduced homology in degree \(q\eta(K[S])-1\) by the field Künneth formula, with the acyclic convention.

For completeness, the homological colorful Hall argument of Meshulam works as follows. If (5) fails for every \(S\), recursively send the oriented simplex on \(S\) to a chain of its dimension carried by the join on colors \(S\). Preserve augmentation in dimension zero. The already defined boundary image is a cycle in degree \(|S|-2\), where reduced homology vanishes, so can be filled. Projection to the colors, killing degenerate simplices, sends the resulting chain back to the original simplex. This follows by induction since its boundary is right and the top chain group of a simplex has one generator with nonzero boundary in positive dimension. The chain for \(V\) therefore requires a face of all colors. See also [Different versions of the nerve theorem and rainbow simplices](https://arxiv.org/abs/1807.01005).

Under the first sufficient hypothesis the witness to (5) has \(|S|>q r(S)\). Under the second it gives either that inequality or \(|S|>q\delta\). Apply (4) or \(n\ge |S|\), respectively. \(\square\)

The point of (5) is the location of the obstruction. Even among disconnected restrictions one must know their sizes and ranks. A single Betti vector of \(K\) forgets this information.

## 4. A circular nerve theorem with equality classification

Call \(K\) circularly representable if it is the nerve of circular arcs. Equivalently its facets admit a cyclic order in which those containing any given vertex are consecutive. Indeed, choose a common point per maximal face in an arc representation. Its membership set is exactly that face. Conversely place the facets on a circle and join consecutive positions of each vertex's run, taking the whole circle for a full run. An intersection in the interior of a gap persists at its endpoints. Empty runs are allowed for ghosts. In particular a common cyclic column order making every \(O(i)\) an interval suffices. No relation between \(i\) and the start of its interval is assumed.

**Theorem 4.1.** For a sinkless \(q\)-free graph with circularly representable \(K\), (1) holds. Hence \(W_q(D)\) holds. If \(w>0\) and \(\min_i(Mw)_i=1\), then \(n=qd+1\), \(D\cong T(q,d)\) and \(w\) is uniform. Conversely each such graph and law realizes equality.

### 4.1. Translating a regular polygon

Map each target \(j\) to a facet containing \(I(j)\), even if \(I(j)\) is empty. Push the weight of \(j\) to this position. A facet itself has a witnessing target, so no \(q\) positions cover all rows. Give consecutive half-open intervals of the unit circle to the positions, in order, with lengths their pushed masses. Row \(i\) now sees an arc of length \(a_i\ge w(O(i))\).

Translate the points \(0,1/q,\ldots,(q-1)/q\) by a uniform shift modulo \(1/q\). Any arc of length \(a\) is missed with probability \((1-qa)_+\), by projection onto that shift circle. Every shift away from the finitely many endpoints misses at least one row. Taking expectations gives
\[
                  1\le\sum_i(1-qa_i)_+\le\sum_i(1-qw(O(i)))_+ .
\]
Under strict failure of (2), each final summand is at most \(w_i\), strictly so for positive coordinates. This contradicts the displayed inequality. The argument works with zero weights. It also explains the diagonal term in (2), which pays exactly one unit of total missed-row probability.

### 4.2. From equality to a regular matrix

Assume now \(w>0\) and all scores are at least one. Every inequality in the expectation argument must be an equality term by term. Thus
\[
                   1-qa_i=w_i>0,\qquad a_i=w(O(i)),\qquad Mw=\mathbf1.
\]
No positive column could have acquired any new row in the push to a facet. We can therefore lay out the original labels, grouping those sent to each facet, to make the actual rows consecutive. Almost every shift misses exactly one row. Each row \(i\) is missed on a set of measure \(w_i>0\) for normalized shift measure. Pick one such generic shift per row and let \(B_{ji}\) count the sampled points with label \(j\) when \(i\) is the unique missed row. Each row arc has length strictly below \(1/q\), hence
\[
                              AB=J-I_n,                              \tag{6}
\]
where \(J\) is all ones. Here \(n>1\). In particular \(A\) is invertible, has no zero column, and every label belongs to a short row arc. Thus the entries of \(B\) are zero or one.

This is the classical regularity setting of a negative Lehman pair \((A,B^\top)\), see [Mayhew et al., §1](https://arxiv.org/pdf/1805.07576#page=2). The short argument is useful. Set \(u=A^{-1}\mathbf1\), \(c=A^\top\mathbf1\). Then \(BA=u c^\top-I_n\). Each summand \(A_{ij}B_{ji}\) is zero by (6), so \(BA\) also has zero diagonal. Hence \(u_i c_i=1\). Every ratio \(c_j/c_i\) and its reciprocal are positive integers, forcing \(c=d\mathbf1\), \(A\mathbf1=d\mathbf1\). Summing \(Mw=\mathbf1\) yields \(n=qd+1\). Since \(\det(I_n+qA)\equiv1\pmod q\), the uniform law is the unique solution. Invertibility of \(A\) implies all intervals of length \(d\) occur once. Write their starts as a permutation \(p\), so \(O(i)=[p(i),p(i)+d-1]\).

### 4.3. Recovering the direction from the intervals

For \(d=1\) the permutation is a union of cycles, each of length at least \(q+1=n\). Suppose \(d\ge2\). If \(q\ge3\), fix any root \(v\) and put \(S_j=B_j^+(v)\) for \(0\le j\le q\). For \(j<q\), \(v\notin O(S_j)=\bigcup_{x\in S_j}O(x)\). Hence
\[
 |S_{j+1}|=1+|p(S_j)+[0,d-1]|\ge |S_j|+d .
\]
Indeed cyclic thickening adds the sum of \(\min(g,d-1)\) over the positive gap lengths \(g\) of the complement. Since the thickening misses \(v\), at least one gap has length \(>d-1\). Equality is forced at all steps by \(n=1+qd\). At step \(j=1\) the gap calculation gives just one positive gap. Thus for every start \(s\), the set
\[
                         \{s\}\cup p([s,s+d-1])
\]
is consecutive of size \(d+1\). In particular \(p(x)\in[s-d,s+d]\) for all \(s\in[x-d+1,x]\). Since \(n\ge3d+1\) these intervals can be intersected on one lift about \(x\), giving \([x-d,x+1]\). Looplessness excludes \([x-d+1,x]\).

At the endpoint \(q=2\) the same two choices follow directly. The two labels \(s-1,s+d\) meet every length-\(d\) interval except the one starting at \(s\), since the two intervening gaps have sizes \(d\) and \(d-1\). The row missed by these labels must be one of them, or the pair would induce a sinkless graph. Thus again \(p(x)\in\{x-d,x+1\}\).

An \(x\) with start \(x+1\) followed by an \(x+1\) with start \(x+1-d\) would make a digon. Around the circle both choices cannot occur. The two constant choices give the claimed graph up to reversal of the cyclic order. The converse follows by summing step sizes and evaluating the uniform score. \(\square\)

**Consequences.** If the actual rows have the circular-ones property, deleting labels preserves it. For a law of support \(S\) of size greater than one, equality in (2) is then equivalent to a uniform law on a tight induced \(T(q,d)\) and at least \(d+1\) targets in \(S\) from every outside vertex. For a singleton, every outside row must hit that vertex. Also, the abstract nerve \(K\cong N(qd+1,d-1)\) on all the row labels already forces \(D\cong T(q,d)\). Its \(n\) distinct facets must use the \(n\) columns exactly once each, so each row belongs to exactly \(d\) columns. The uniform law and Theorem 4.1 apply.

### 4.4. What the deficit inequality costs

Finite minimax gives an intrinsic expression for the best constant on the left of (1),
\[
 \min_{w\in\Delta_V}\sum_i(1-qw(O(i)))_+
    =\max_{s\in[0,1]^V}\left(\sum_i s_i-q\max_{\sigma\in K}s(\sigma)\right). \tag{7}
\]
Expand each positive part as a maximum against \(s_i\in[0,1]\), exchange the extrema, and put all column mass on a largest incoming sum. Thus (1) is a statement about the abstract row nerve. Its validity is strictly stronger than weighted CH.

For every \(q\) replace vertex zero of the directed \(m\)-cycle by another directed \(m\)-cycle and keep all other vertices single. This graph is \(q\)-free. The law \(y\) with mass \(1/m^2\) on inner vertices and \(1/m\) on each singleton satisfies \(My=M^\top y=\mathbf1\), proving weighted CH and sharpness by averaging. Now give mass \(1/(qm)\) to each inner vertex, \(1/m\) to singleton one, \(1/(qm)\) to singleton two and \(1/q\) to each remaining singleton. Only row one contributes to (1), and it contributes \(q/m<1\). This obstruction survives at every cutoff. It rules out a proof of unrestricted CH by the scalar deficit bound alone.

## 5. Three substitution laws

Let \(D=G[H_i:i\in V(G)]\), where the nonempty blocks have disjoint vertex sets \(V_i\). Keep each internal digraph and include every arc from \(V_i\) to \(V_j\) exactly when \(i\to j\) in \(G\). Assume the base and fibers are \(q\)-free. Projection of walks as in §1 proves \(q\)-freeness of \(D\). Weighted CH also composes. Apply (2) on the base to the block masses and then within the selected block, using homogeneity even when that block has mass zero.

All wedges below are taken in the corresponding components, using a chosen representative in each nonempty fiber complex. For a term involving several base vertices these representatives belong to the same component, since in (8) they span a face and in (10) each selected diagonal row contains every selected representative. A term attached at a vertex is identified there, even if the term itself has other components. We use unreduced suspension with \(\Sigma\{\varnothing\}=S^0\). Joins involving the empty-face complex are interpreted simplicially. We use the gluing lemma for finite subcomplexes. In particular a union along a nonempty contractible subcomplex is homotopy equivalent to a wedge at any point of that subcomplex. Two cones meeting only in the empty face give two components.

### 5.1. Directed flags

**Theorem 5.1.** Write \(L=\mathrm{dFl}(G)\), \(F_i=\mathrm{dFl}(H_i)\). There is an equality of complexes and a homotopy decomposition
\[
 \mathrm{dFl}(D)=\bigcup_{\sigma\in L}\ \mathop{*}_{i\in\sigma}F_i
 \ \simeq\
 L\ \vee\!
 \bigvee_{\varnothing\ne\sigma\in L}
          \left(\operatorname{lk}_L\sigma * \mathop{*}_{i\in\sigma}F_i\right). \tag{8}
\]
The link consists of faces disjoint from \(\sigma\) whose union with it is a face.

**Proof.** The vertices of a block in a transitive face occur consecutively, since an intervening external vertex would see two opposite block directions. The projected order is transitive and every inner face can be chosen independently. This proves the first equality. Replace one fiber by a chosen point \(r_i\). The full complex is the union of that replacement and \(F_i*L_i\), where \(L_i\) is the still substituted link. They intersect in the cone \(r_i*L_i\). Split there and continue in a fixed order on both the replacement and the links. Each increasing sequence of selected vertices is a face, with final link \(\operatorname{lk}_L\sigma\). In a join with a nonempty complex \(F\), splitting a wedge is justified by the common cone \(F*\{\text{attachment point}\}\). This proves (8), including links with only the empty face. For the underlying polyhedral join method see [Agarwal et al., §6.2](https://eprints.whiterose.ac.uk/id/eprint/227240/1/steenrod-polyhedral-products-accepted.pdf#page=16). \(\square\)

For \(G=T(q,d)\), (8) reduces to the explicit expression
\[
 S^1\ \vee\!
 \bigvee_{a\in\mathbb Z_n}
 \left[
    \Sigma\!\left(\mathop{*}_{j=0}^{d-1} F_{a+j}\right)
    \ \vee\ \left(\mathop{*}_{j=0}^{d}F_{a+j}\right)
 \right].                                                           \tag{9}
\]
Indeed a face has a unique shortest containing interval \([a,b]\) of span \(c\le d\), since \(2d<n\) (use span zero for a singleton). An omitted interior vertex is a cone point of the link. For a full interval let \(h=d-c\). The link is generated by the windows of \(h\) consecutive vertices in the list of the \(h\) available positions to the left followed by the \(h\) to the right. These are the possible extensions to length \(d+1\). For \(h=0\) the link is the join unit, for \(h=1\) it is \(S^0\), and for \(h\ge2\) the windows attach in order along nonempty simplices.

### 5.2. A common-witness formula for every ball radius

Use one of the two ball conventions throughout. Write \(R\) for the **strict** external \(k\)-step relation on the base, even when computing closed balls. Let \(K_i\) be the plus complex of the chosen \(k\)-ball relation inside \(H_i\), and put
\[
 A_0=\{i:K_i\ne\{\varnothing\}\},\qquad E_0=R\cup\{(i,i):i\in A_0\}.
\]
For a nonempty \(S\subseteq A_0\) whose distinct members are mutually related in both directions by \(R\), put
\[
 P_S=\{h:\forall i\in S,\ hRi\},\quad
 C_S=\{j:\forall i\in S,\ iRj\},\quad J_S=\mathop{*}_{i\in S}K_i .
\]
Neither \(P_S\) nor \(C_S\) contains a member of \(S\).

**Theorem 5.2.** The plus ball complex \(X\) of \(D\) has the following model and splitting, valid also when \(2k>q\),
\[
 \begin{split}
 X&=\bigcup_i K_i*\Delta\left(\bigcup_{iRj}V_j\right),\\
 X&\simeq D^+(E_0)\ \vee\!\bigvee_S W_S,\\
 W_S&=
 \begin{cases}
  \Sigma^{|S|}\!\left(J_S*D^+(E_0|_{P_S\times C_S})\right)
      & P_S,C_S\ne\varnothing,\\
  \Sigma^{|S|-1}J_S &P_S=C_S=\varnothing,\\
  \text{point}&\text{otherwise}.
 \end{cases}                                                       \tag{10}
 \end{split}
\]
An empty relation on nonempty row and column sets gives the join unit. For the minus formula reverse every graph. When \(2k\le q\), only singletons \(S\) can occur.

**Proof.** A walk between different blocks projects after suppressing stays, and every projected walk lifts with arbitrary endpoints. A walk of length at most \(q\) starting and ending in one block cannot leave it. Taking the union of its row simplices gives the model.

Here are details of the splitting, since replacing a whole block by a single point too early can destroy homology. Permit any restricted sets of base rows \(P\) and columns \(C\) in the model. Omit \(K_h\) from a row join when \(h\notin C\), using the join unit. Select \(i\in A_0\cap P\cap C\). Let \(X_0\) be the complex with column block \(i\) deleted, \(L=\Delta(\bigcup_{j\in C,\ iRj}V_j)\), and \(B\) the model restricted to rows \(h\in P\) with \(hRi\) and columns \(C\setminus\{i\}\). If there are no such rows, omit all terms involving \(B\) entirely. Then
\[
                  X=X_0\cup (\Delta(V_i)*B)\cup(K_i*L).
\]
When present, replace \(\Delta(V_i)\) in the middle term by the cone \(p*K_i\) with a fresh vertex \(p\). A map of the cone into the simplex extending the identity on \(K_i\) is a homotopy equivalence because both are contractible. After joining with \(B\), its intersection with the other pieces is unchanged, namely \(B\cup(K_i*(B\cap L))\). Gluing gives a homotopy equivalence. Write \(Y=X_0\cup(p*B)\) and \(Z=L\cup(p*B)\), with the same omission convention. The new union is \(Y\cup(K_i*Z)\).

Choose \(r_i\in K_i\). Split off \(K_i*Z\) from \(Y\cup(r_i*Z)\) along the contractible \(r_i*Z\). The latter union folds \(p\) onto \(r_i\) when \(p\) is present, since every face containing \(p\) can be enlarged by \(r_i\). This is precisely the model with both \(V_i\) and \(K_i\) reduced to the same point. If the incoming row set and outgoing column set are both nonempty, \(Z\) is the union of two contractible complexes and is equivalent to \(\Sigma(B\cap L)\). The intersection is the model restricted to those incoming rows and outgoing columns. If only one set is nonempty, \(Z\) is contractible. If neither exists, \(Z=\{\varnothing\}\), leaving \(K_i\) at its representative.

Process indices in fixed order. The first branch replaces the current block by its point. The correction branch restricts both index sets. An index available in a correction must be mutually related to each earlier selected index, so the correction paths select exactly the sets \(S\) in (10), once each. Every proper prefix admitting a further selection has both restricted sets nonempty and contributes one suspension. The last selection gives the three cases displayed. Residual columns appearing only as whole simplices fold to points, by retaining one vertex in each, and surviving diagonal points occur exactly at active indices. This gives \(E_0\) on the remaining rows and columns. As in (8), joins distribute over the successive attachments along cones. At the top level all identifications can be made at the chosen representatives in the base section. \(\square\)

### 5.3. Reading the answer on a tight base

Every residual complex in (10) for \(T(q,d)\) is generated by circular intervals on its surviving column order. Indeed the rows before restriction have spans \(kd-1\) or \(kd\), with the optional point immediately preceding the strict row. Intersecting with the surviving order preserves consecutiveness. The following finite reduction therefore evaluates (10) for **arbitrary** fibers and all radii.

Remove ghosts and redundant generators. If every facet containing a vertex \(x\) contains \(y\ne x\), fold \(x\) to \(y\). The replacement is contiguous to the identity, and deletion preserves the interval property. Empty realization, a point and a full simplex are immediate. Otherwise in a reduced complex every remaining position starts a maximal interval, since absence of a start would allow folding onto the predecessor. Each position starts at most one facet. Their sizes cannot drop from one start to its successor, as the shorter would then be contained in the preceding interval. Thus all sizes agree and Theorem 2.1's table applies to the resulting \(N(n',s')\). This is the circular reduction of [Adamaszek et al., §9](https://arxiv.org/pdf/1410.4336#page=14).

Two endpoint checks are instructive.

* When \(2k\le q\) and \(s=kd\ge2\), the common-witness residual for a singleton \(i\) is the simplex on \(i+1,\ldots,i+s-1\), witnessed by \(i-1\). No earlier incoming row reaches farther among those forward columns since \(2s<n\). Thus all corrections vanish. With all diagonals active the result is \(N(n,s)\). For \(s=1\) the residual is the join unit and the correction is \(\Sigma K_i\) for each active \(i\).
* At \(k=q\) the model has every external block in each row except its own. It is equivalent to \(\Sigma^{n-1}(*_i K_i)\). Separate the first row term from all the rest. They are \(K_1*\Delta(\bigcup_{j\ne1}V_j)\) and \(\Delta(V_1)*X_{\rm rest}\), two contractible complexes intersecting in \(K_1*X_{\rm rest}\). Induction gives the assertion, including inactive blocks.

For field coefficients write \(P_L(z)=\sum_{j\ge-1}\widetilde\beta_j(L)z^{j+1}\). The formulas use addition for wedges, multiplication for joins and multiplication by \(z\) for suspension. Over \(\mathbb Z\) use the reduced join Künneth sequence, with tensor indices \(a+b=j-1\) and Tor indices \(a+b=j-2\) for degree \(j\). It splits noncanonically. For spheres and wedges of spheres these instructions give integral groups and the precise first nonzero dimension, hence connectivity for a wedge of spheres. With arbitrary fibers the displayed spaces themselves describe the homotopy type. Inferring simple connectivity from vanishing first homology for arbitrary complexes would be unjustified.

## 6. The shortest-cycle Hom complex

Put \(\Gamma=\mathbb Z/m\). Use the polyhedral model
\[
 X_D=\operatorname{Hom}(\vec C_m,D)=
 \bigcup_{S_i\times S_{i+1}\subseteq E}\ \prod_{i\in\Gamma}\Delta(S_i),
 \qquad S_i\ne\varnothing .
\]
The action shifts coordinate \(i+1\) into position \(i\). A vertex of a Hom complex is a closed walk, so all lengths \(2,\ldots,q\) give empty complexes. At length \(m\), any two different coordinate sets are disjoint. Choosing a repeated label would split a walk into shorter closed walks. The rotation action is therefore free on points and on cells, even when \(m\) is composite. In particular any nonempty such finite complex has \(\chi\) divisible by \(m\).

### 6.1. A lifted order complex of configurations

**Theorem 6.1.** For \(T=T(q,d)\) write \(r=d-1\). Equivariantly,
\[
 X_T\simeq_\Gamma
 \begin{cases}
 \Gamma & d=1,\\
 \mathbb R/\mathbb Z\ \text{with generator acting by }-1/m&d>1 .
 \end{cases}
 \qquad
 \sum_{j\ge0} f_j z^j=n\binom{r+m-1}{m-1}(1+z)^r.                 \tag{11}
\]
Here \(f_j\) counts product cells before subdivision. In the first case the connectivity is \(-1\), \(H_0=\mathbb Z^m\), all higher groups vanish and \(\chi=m\). In the second the connectivity is zero, \(H_0=H_1=\mathbb Z\), higher groups vanish and \(\chi=0\). The quotient is respectively a point or a homotopy circle.

**Proof.** Lift a vertex to integers \(x_i\) with successive steps in \([1,d]\). The sum is a positive multiple of \(n\) less than \(2n\), so \(x_{i+m}=x_i+n\). Put \(y_i=id-x_i\). A lifted cell is precisely a collection of finite nonempty sets \(Y_i\subset\mathbb Z\) with
\[
             \max Y_i\le\min Y_{i+1},\qquad Y_{i+m}=Y_i+r .          \tag{12}
\]
The adjacent differences in the \(y\)'s then lie in \([0,r]\), giving allowed steps in the \(x\)'s.

To check lifting for a product cell, first fix a vertex. Lift each alternative label by its step from the fixed preceding label. The one-coordinate replacement still winds once, so also respects the fixed following lift. Each displacement of a coordinate has magnitude at most \(r\). With both endpoints changed, a lifted step is in \([1-r,d+r]\) by first changing just one endpoint. It is congruent to an allowed step, and this interval meets no translate of \([1,d]\) by a nonzero multiple of \(n\), since \(n\ge2d+1\). Thus all simultaneous choices work. Choices are unique up to a common \(n\)-translation, including on faces. This identifies the downstairs complex with the quotient by that translation. The lifted cells have bounded width and the complex is locally finite, so the translation acts as a covering action.

When \(r=0\) all \(y_i\) are the same integer, giving \(n=m\) points downstairs in one orbit. For \(r\ge1\), restrict the first \(m\) coordinates to any finite slab \([L,U]\). Starting at \(t=L\), raise occurrences of \(t\) to \(t+1\) one coordinate at a time in the order \(m-1,\ldots,0\), then increase \(t\) up to \(U-1\). At each step every cell and its image lie in a common product cell. The next coordinate has already been raised, and at the wrap \(y_0+r\ge t+1\). Raising a minimum cannot hurt the inequality with its predecessor. Linear interpolation in the corresponding simplex therefore contracts the slab to the constant \(U\). Every compact image lies in such a slab. The lift is contractible by the CW Whitehead theorem.

The shift lifts to \(T(y)_i=y_{i+1}-d\) with \(T^m y=y-n\). Take the average of the \(m\) coordinate expectations of \(y_i\), divide by \(n\), and reduce modulo one. This continuous map transforms by \((r/m-d)/n=-1/m\). A common translation by \(n\) adds one before reduction. It therefore induces an isomorphism of fundamental groups, and is a homotopy equivalence since both spaces have contractible universal covers. The equivariant Whitehead theorem applies after subdivision, as the actions are free and nontrivial subgroup fixed sets are empty.

Finally choose \(\min Y_0\) modulo \(n\). In one period the widths \(\max Y_i-\min Y_i\) and following gaps \(\min Y_{i+1}-\max Y_i\) sum to \(r\). For width \(w>0\) the two endpoints are required and intermediate entries optional, giving \(z(1+z)^{w-1}\) by cell dimension. Width zero contributes one. With \(u\) recording width plus gap, the one-position series is
\[
           \frac{1+zu/(1-(1+z)u)}{1-u}=\frac{1}{1-(1+z)u}.
\]
Take the coefficient of \(u^r\) in the \(m\)-th power and multiply by \(n\). \(\square\)

### 6.2. The cohomological index and the role of the action

For a field \(k\), write
\[
 \operatorname{Index}_{\Gamma,k} X
 =\ker\!\left[H^*(B\Gamma;k)\longrightarrow H^*(E\Gamma\times_\Gamma X;k)\right].
\]
For a free action the map is induced by the classifying map of the quotient covering. Thus for (11) the ideal is \(H^{\ge1}(B\Gamma;k)\) when \(d=1\), and \(H^{\ge2}(B\Gamma;k)\) otherwise. In the circle case the quotient has no higher cohomology and its fundamental group maps onto \(\Gamma\), so degree one injects. If the characteristic is prime to \(m\), positive group cohomology is zero, giving no obstruction. No prime-order assumption on \(m\) enters (11).

For the flag and ball complexes a spatial rotation is a separate choice. The rotation subgroup of order \(m\) exists exactly when \(m\mid n\), equivalently \(d\equiv1\bmod m\). For this action on \(N(n,s)\), let \(p_0\) be the least prime divisor of \(m\). It is free precisely when \(s<n-n/p_0\). A fixed point for a prime-order subgroup has support containing a full equally spaced orbit, whose shortest containing span for order \(p\) is \(n-n/p\). Conversely the orbit barycenter is fixed when the orbit is a face. A nontrivial stabilizer always contains a prime-order subgroup.

**Theorem 6.2 (spatial rotation index).** For this specified rotation, let the field have characteristic \(p\mid m\) and let \(p^a\) be the exact power of \(p\) dividing \(m\). Put \(s_p=n-n/p\). For a nonsimplex let \(h\) be the dimension of the spheres in §2. The index in \(H^*(B\Gamma;k)\) is
\[
 \begin{cases}
 H^{\ge h+1} & s<s_p,\\
 \displaystyle\bigoplus_{\substack{j\ge h+1\\j\ {\rm odd}}} H^j
       &s=s_p,\ a>1,\\
 0 & s>s_p\ \text{or}\ (s=s_p,\ a=1).
 \end{cases}
\]
For a simplex it is zero by a fixed point, and in the remaining characteristics it is zero by vanishing of positive group cohomology. The threshold case for a nonsimplex has \(h=2p-2\).

**Proof.** Work with the cyclic Sylow subgroup \(P\) of order \(p^a\). Restriction on base cohomology is an isomorphism since the complementary cyclic factor has order prime to \(p\). On Borel cohomology restriction is injective by transfer along the covering of degree \([\Gamma:P]\). It therefore suffices to compute the kernel for \(P\).

We record the periodicity argument used twice below. For \(h>0\) the Borel spectral sequence has just rows \(0,h\), allowing a twisted module \(H^h(X;k)\) on top. The only possible differential is \(d_{h+1}\). Bottom degrees at most \(h\) survive. Multiplication by the periodicity class \(u\) of degree two is an isomorphism in positive degrees and surjects from degree zero for any coefficient module. This follows from the [cyclic periodic resolution](https://www.math.ucla.edu/~sharifi/notes/groupcoh-ch01.html) alternating \(g-1\) and \(1+g+\cdots+g^{|P|-1}\), with degree zero invariants projecting onto invariants modulo norms. Thus if all sufficiently high bottom degrees of one parity die, every bottom class \(\alpha\) of that parity in degree \(j\ge h+1\) dies. Indeed \(u^N\alpha=d_{h+1}(u^N\beta)\) for large \(N\), by surjectivity on the source of the differential. Cancel \(u^N\) on the bottom row.

Below \(s_p\) the \(P\)-action is free. Its quotient has finite dimension, so both parities die eventually. The case \(h=0\) here follows directly from a discrete quotient.

At \(s=s_p\) the fixed set of the subgroup of order \(p\) consists precisely of the barycenters of its orbits. Each orbit requires the full allowed span, and no other orbit fits with it. For \(a=1\) there is a \(P\)-fixed point. For \(a>1\) these points have stabilizer of order \(p\), and the complement has trivial stabilizers in \(P\). After barycentric subdivision the relative Borel cohomology of the space modulo this fixed subcomplex vanishes above the dimension of the space, by filtering by the free cell orbits. Thus in high degrees the map from the base is detected on copies of \(BC_p\). Restriction to \(C_p\) kills degree one, since every homomorphism from \(P\) to the additive field kills its order-\(p\) subgroup. It preserves the degree-two generator, the mod-\(p\) first Chern class of a faithful character, whose restriction is still faithful. Indeed the integral class corresponds to the character by the exponential sequence, and reduction gives a generator by the periodic resolution. Its powers generate the even groups and its products with degree one generate the odd groups. All even classes therefore survive, while the high odd ones die. Periodicity gives the asserted cutoff.

Above \(s_p\), consecutive order-\(p\) orbit barycenters can be joined by straight segments, since the union of two consecutive orbits fits in span \(s_p+1\). For \(a>1\) take a path in that fixed set from one such point to its translate by a generator of \(P\), and extend by translates around a circle of \(p^{a-1}\) sectors. This makes a \(P\)-map from the unit circle of the weight-\(p\) character to \(X\). The associated complex line over \(BP\) has Euler class \(pu=0\) over \(k\). The Gysin sequence of its unit circle bundle gives injection from base cohomology. By naturality the index of \(X\) vanishes too. For \(a=1\) the fixed point again suffices. \(\square\)

### 6.3. Shortest Hom under substitution

**Theorem 6.3.** For the substitution of §5 there is an equivariant equivalence
\[
                        X_D\simeq_\Gamma X_G\ \sqcup\ \coprod_i X_{H_i}. \tag{13}
\]
A closed walk of length \(m\) projects after suppressing stays either to length zero or to length \(m\). One-coordinate changes cannot pass between the two types since \(m\ge3\) and an external tuple uses distinct blocks throughout. All vertices of each product cell are connected by such changes. Thus internal cells lie in one fiber, while the sets of block labels of an external cell form a cell of \(X_G\). Select a representative in each block. Push each coordinate distribution to those representatives along the fibers and interpolate linearly. The union of old and new supports still satisfies every external adjacency. This is an equivariant deformation retraction of the external part. \(\square\)

In particular the index ideal of a disjoint union is the intersection of the ideals of its nonempty parts. Equal independent blowups of any fixed \(D\) preserve the equivariant type while multiplying both \(n\) and \(\delta\) by the blowup factor.

## 7. An equivariant lower bound and its limits

Use the numerical index \(t(D)\) equal to the smallest \(t\ge0\) for which a \(\Gamma\)-map \(X_D\to\Gamma^{*(t+1)}\) exists. Set \(t=-1\) for empty \(X_D\). The join is free of dimension \(t\). Barycentric subdivision and labeling each cell orbit by a group coordinate in the factor indexed by its dimension give \(t(D)\le\dim X_D\) in the nonempty case. [Dold's theorem, in the cyclic form of Theorem 5.13](https://arxiv.org/pdf/0710.0050#page=15), gives \(t(D)\ge\operatorname{conn}(X_D)+1\). On (11) the values are 0 and 1. This numerical index and the ideal in §6.2 are distinct invariants.

**Theorem 7.1 (relative index).** For any \(W\subseteq V\), writing \(t(W)=t(D[W])\),
\[
                    n\ge |W|+t(D)-t(W).                             \tag{14}
\]
If \(D[W]\) has no \(m\)-cycle this gives \(n\ge |W|+t(D)+1\).

**Proof.** Write a Hom point as \((\mu_i)_{i\in\Gamma}\) and put \(b=\min_i\mu_i(W)\). If \(b>0\), normalize the restrictions to \(W\) in each coordinate and use an index map for \(X_{D[W]}\), with total join weight \(b\). If \(b<1\), assign to each outside vertex \(x\) its unique coordinate of positive mass, when present, and weight \(\sum_i\mu_i(x)\). Use the negative of that coordinate as its group label to match the chosen shift. Normalize these outside weights to sum \(1-b\). They define a point in a join of \(|V\setminus W|\) copies of \(\Gamma\). Labels can change only through weight zero. At either endpoint the unused part has zero total weight, so the map to the joined target is continuous. An empty target part is simply omitted. Counting factors gives (14). \(\square\)

**Corollary 7.2 (degree and path).** For \(q\ge3\), \(\delta>0\), choose \(v_0\) of indegree at least \(\delta\), and follow any path to \(v_{q-3}\) in \(q-3\) steps. Put \(A_-=I(v_0)\), \(A_+=O(v_{q-3})\). Then
\[
       n\ge 2\delta+q-2+t(D)-\max(t(A_-),t(A_+)).                    \tag{15}
\]
For every \(q\ge2\) a path on \(q-1\) vertices followed by \(B=O(\text{last})\) similarly gives
\[
                        n\ge\delta+q-1+t(D)-t(B).                    \tag{16}
\]

Indeed the successive blocks \(A_-,\{v_0\},\ldots,\{v_{q-3}\},A_+\) are disjoint with no backward edge across blocks. A repetition or a backward edge closes a walk of length at most \(q\). All \(m\)-cycles in their union lie in one endpoint block, and by the one-coordinate argument of (13) its Hom complex is the disjoint union of the two local ones. The numerical index of a disjoint invariant union is the maximum. Apply (14). The one-sided chain works identically.

For example, if both endpoint blocks in (15) have no \(m\)-cycle, then \(t(D)\ge(q-2)(\delta-1)\) suffices for ordinary CH. In (16) a sufficient condition is \(t(D)-t(B)\ge(q-1)(\delta-1)+1\). These are actual sufficient conditions with local topology in the estimate. There is no proof here that the required index differences hold in general. On tight graphs with large \(d\) the global index stays at one. Even knowing that the action is free and that the ordinary Euler characteristic vanishes cannot give the growing index required by these inequalities.

### 7.1. No uniform upper bound on the numerical index

There is a complementary family in every cutoff. Let \(Y=\Gamma^{*s}\), \(s\ge2\), in nonnegative \(\ell^1\)-unit coordinates indexed by \(s\) blocks of \(m\) labels, at most one positive entry per block. The generator \(g\) shifts the labels, so \(\|x-g^j x\|_1=2\) for \(0<j<m\). Choose an integer \(N>2qs\). On the finite grid \(Y\cap(N^{-1}\mathbb Z)^{sm}\) put
\[
                        u\to v\quad\Longleftrightarrow\quad
                        \|v-gu\|_1<4s/N .
\]
The triangle inequality around any closed walk of length \(j\le q\) would give \(2=\|u-g^j u\|_1<4js/N<2\), impossible. Every \(x\in Y\) is within \(2s/N\) strictly of a grid point, by rounding the positive coordinates down and placing the remaining mass in one active coordinate. Normalize the weights \((2s/N-\|x-u\|_1)_+\) on grid points to a law \(f(x)\). The map
\[
                   x\longmapsto(f(x),f(gx),\ldots,f(g^{m-1}x))
\]
is equivariant into \(X_D\), since adjacent supports are completely joined. As \(Y\) is \((s-2)\)-connected, Dold gives \(t(D)\ge s-1\). This is an index lower bound via a map **into** \(X_D\). It makes no assertion that the Hom complex itself is \((s-2)\)-connected.

### 7.2. Why a direct test-map argument stalls

For a prime \(m\), a common test space is the unit sphere of the reduced regular representation, consisting of mean-zero vectors. A common value of \(m\) real scores is the zero of their centered vector. If a free source is sufficiently connected, Dold can force such a zero. A strict CH failure says every row score is **above** one, which permits all of them to agree. In fact §9 forces agreement at an optimum of a minimal failure. Centering discards the scalar that must be controlled. For composite \(m\) the sphere itself has nontrivial stabilizers, from nonconstant vectors constant on cosets of a proper nontrivial subgroup. The free-target argument then also loses its hypothesis. The deleted join in (14) avoids that issue.

There are further concrete limitations.

* Adding a new universal source makes each strict plus ball complex, at every positive radius, the full simplex on the old vertices. All strict minus complexes are then contractible by duality, the closed plus complexes are full, and the flag complex is a cone. The graph stays \(q\)-free and its minimum outdegree is unchanged. Weighted CH holds on the enlarged graph exactly when it holds on the original. For one direction restrict and renormalize the old weights. For the other extend a strict failure by zero, so the new score is \(q>1\). The same construction leaves \(X_D\) unchanged. Thus an all-graph theorem based solely on this simultaneous contractibility would already solve the whole problem.
* Every finite complex with vertices occurs as a strict plus complex of a two-layer DAG, with one source per facet pointing to its members in the target layer. This is the elementary universality construction of [Dochtermann and Singh, Proposition 4.7](https://arxiv.org/abs/2108.10948). Arbitrary homology can coexist with a sink. Conversely a directed cycle longer than \(m\), with independent block blowups of any size, has positive arbitrarily large minimum degree and empty \(X_D\).

The data that survive in §§3–4 are induced complexes, simultaneous witnesses and a cyclic order of facets. Contractibility alone specifies none of them.

## 8. The weighted simplex, its nerves and balanced families

Let \(F_i=\{w\in\Delta_V:(Mw)_i\le1\}\), \(U=\bigcup_iF_i\), \(H_j=\{w\in\Delta_V:w_j=0\}\), and \(\mathcal P=\Delta_V\setminus U\). The failure set is convex and open **relative to the simplex**. It can meet its boundary. If nonempty, it contains a point in the relative interior of \(\Delta_V\), by perturbation toward the uniform law. Its closure is then precisely \(\{w\in\Delta_V:Mw\ge\mathbf1\}\), by mixing with a strictly feasible point. When it is empty, weak feasibility can still occur. In particular the closed polytope of weak inequalities cannot replace the strict test.

The next three tests distinguish global coverage, facewise coverage and intersection. They apply to any finite loopless digraph, without the girth assumption.

### 8.1. A nerve that detects global coverage on the given graph

**Theorem 8.1.** For \(n\ge2\), let \(\mathcal L\) be the nerve on two disjoint sets of labels for the \(F_i\)'s and the \(H_j\)'s. Then
\[
     \mathcal L\simeq
     \begin{cases}
       \mathrm{point}&W_q(D),\\
       S^{n-2}&\text{otherwise}.
     \end{cases}                                                     \tag{17}
\]
In the latter case the subnerve of the coordinate facets induces an isomorphism in reduced degree \(n-2\). Thus vanishing in this single degree, over any field, is an exact criterion.

**Proof.** A simultaneous triangulation by the bounding hyperplanes puts all members in a finite complex as subcomplexes. Nonempty intersections are convex. The nerve theorem identifies the nerve with \(U\cup\partial\Delta_V\), naturally for the subcover by coordinate facets. In case of failure choose a strictly failing interior point \(z\). Project out from \(z\) along rays to \(\partial\Delta_V\). Once a ray reaches \(F_i\), the affine score which started above one stays at most one for the remainder of that ray. Interpolation to the projected point therefore gives a strong deformation retraction of the union onto its boundary subspace. In case of coverage the union is already the whole simplex. \(\square\)

The incidence test for row labels \(R\) and coordinate labels \(J_0\) is exactly
\[
          \exists w\in\Delta_{V\setminus J_0},\quad M_{R,V\setminus J_0}w\le\mathbf1_R.
                                                                    \tag{18}
\]
The empty simplex here has no probability vector. Thus every face of \(\mathcal L\) is decidable by rational linear algebra. For \(R\ne\varnothing\) and \(T=V\setminus J_0\ne\varnothing\), minimax expresses (18) as
\[
                \max_{p\in\Delta_R}\min_{j\in T}\sum_{i\in R}p_i M_{ij}\le1 .
\]
This formula also tests arbitrary subfamilies of the original row caps by taking \(J_0=\varnothing\).

There is a [Sarkaria tensor formulation](https://kssarkaria.org/docs/Tverberg.pdf) of (18). For \(a=|R|\) take \(v_i=e_i-\mathbf1/a\) in the sum-zero subspace of \(\mathbb R^R\), and take the vertices \(P_i\) of the clipped simplex \(F_i\cap\Delta_T\). Then (18) is equivalent to
\[
                 0\in\operatorname{conv}\{v_i\otimes x:i\in R,\ x\in P_i\}.
\]
Indeed grouping any zero combination by row gives identical vector sums in all groups. Their coordinate sums must each be \(1/a\). Normalizing recovers a common point, and a common point gives the reverse combination. At most \((a-1)|T|+1\) tensors suffice by Carathéodory. This is a finite intersection certificate. Using it on the row labels alone would miss the coordinate-facet information in (17).

### 8.2. The exact KKM quantifier

Write \(\Delta_T\) for the probability face of \(T\ne\varnothing\). The following are equivalent.

1. Every induced \(D[T]\) satisfies \(W_q\).
2. The caps form a KKM cover, meaning \(\Delta_T\subseteq\bigcup_{i\in T} F_i\) for every \(T\).
3. For every \(T\), the set \(\Delta_T\cap\bigcap_{i\in T}F_i\) is nonempty.
4. On every \(T\), with \(A_S=\Delta_T\cap\bigcap_{i\in S}F_i\) for nonempty \(S\subseteq T\), some balanced family \(\mathcal B\subseteq 2^T\setminus\{\varnothing\}\) has \(\bigcap_{S\in\mathcal B}A_S\ne\varnothing\).

Balanced means there are positive numbers \(\lambda_S\) with \(\sum_{S\ni j}\lambda_S=1\) for every \(j\in T\). Zero coefficients can always be dropped. In condition 4, “some” can equally be replaced by “every”.

**Proof.** Scores on a supported face for its own labels are exactly the induced scores, proving the first equivalence. Apply KKM on each face to get 3. Equivalently the coalition caps form a KKMS cover there because the singleton labels suffice on every subface. Shapley's conclusion gives 4, see [Frick and Zerbib, §2](https://arxiv.org/pdf/1710.07722#page=3). Every balanced family uses every label, hence its intersection in 4 is exactly the intersection in 3. This observation explains why allowing arbitrary coalitions of simultaneous row inequalities provides no additional freedom.

For the converse suppose some induced graph fails and take a smallest failing \(T\), with strict witness \(w\). Necessarily \(w>0\) on \(T\). If 3 holds, take \(x\) in the indicated intersection and put \(\lambda=\min_{x_i>0}w_i/x_i\). Then \(w-\lambda x\) is nonnegative with a zero, and
\[
                 M_{T,T}(w-\lambda x)>(1-\lambda)\mathbf1 .
\]
Here \(\lambda<1\), since equality of the two probability laws is impossible. Normalize and restrict to the remaining support, contradicting minimality. \(\square\)

For a \(q\)-free graph every acyclic induced face satisfies both the coverage and intersection conclusions. A sink covers the entire face with its own cap, while mass one at a source lies in all its internal caps. This includes every face with at most \(q\) labels. A terminal strong component satisfying weighted CH also suffices for face coverage by restricting weights to it. Theorem 4.1 gives all induced faces when the rows themselves have the circular-ones property. For a hereditary class, proving the full KKM hypothesis is precisely proving the weighted conjecture on that class. Small-face coverage alone leaves the high-dimensional condition open.

### 8.3. A fixed-graph balanced certificate

For the given graph alone, finite minimax gives
\[
 \begin{split}
 \gamma(D)&=\max_{w\in\Delta_V}\min_i(Mw)_i
            =\min_{y\in\Delta_V}\max_j(M^\top y)_j,\\
 W_q(D)&\iff\exists y\in\Delta_V,\quad M^\top y\le\mathbf1
          \iff \bigcap_j F_j(D^{\rm rev})\ne\varnothing .             \tag{19}
 \end{split}
\]
The inequality is equivalently the meeting of the row convex hull of \(M-J\) with the nonpositive orthant. A strict separator can be chosen nonnegative because that orthant is unbounded in every negative coordinate direction. Normalizing it gives the strict failure vector. This is the relevant alternative of convex separation.

There is an exact ordinary balanced-family test that retains the diagonal and does not quantify over induced graphs. Take the ground set \((V\sqcup\{\star\})\times[q]\). Allow singleton edges for all copies of real labels, and the following principal edges for \(i\in V,\ h\in[q]\),
\[
          E_{i,h}=\{(\star,h),(i,h)\}\ \cup\ (O(i)\times[q]).
\]
**Proposition 8.2.** Some subfamily of these edges is balanced if and only if \(W_q(D)\).

**Proof.** Give \(E_{i,h}\) weight \(y_i\) for every \(h\). Each star copy receives one unit. Each \((j,h)\) receives \(y_j+q y(I(j))\), so singleton slack completes the balance precisely under (19). Conversely, in a balance let \(y_i\) be the total principal weight for \(i\) divided by \(q\). The star equations give \(\sum_i y_i=1\). Summing the equations for the \(q\) copies of \(j\) and dropping singleton slack gives (19). The principal labels are distinguishable even as sets, since the tail has one copy and targets have \(q\). \(\square\)

Equivalently the uniform point belongs to the convex hull of the allowed edge barycenters. Rescale each edge weight by edge size divided by ground-set size. A balance can thus be supported on at most \(q(n+1)\) edges. The incidence criterion still leaves the construction of a balance to be proved for a general graph.

### 8.4. Why the ordinary nerve cannot stand in for coverage

For every cutoff, use the directed \(q\)-cycle as a control **outside** the \(q\)-free class. Its uniform law has every score \(1+1/q\). Summing scores excludes a common point of the row caps. Add a universal source instead. The old uniform law extended by zero still fails, but mass one on the source belongs to every cap. Reversing this enlarged graph gives a universal sink, hence coverage, and an empty total cap intersection by (19). A tight circulant has both coverage and intersection. In particular a full ordinary row nerve occurs on both sides of coverage, and an isolated added vertex can ensure global coverage while leaving a failing proper face untouched. These are controls of the logical implications, with no claim of counterexamples to CH.

## 9. The geometry of a smallest hypothetical failure

Assume for this section that \(W_q\) fails and choose an induced graph of least order among the failures in the graph under consideration. Relabel it \(D\). Theorem 9.1 uses only minimality under induced restriction. Thus it applies in particular to a smallest hypothetical \(q\)-free counterexample. The support argument and game equalization have antecedents in this repository's [reversal and equalization record](../../../checkpoints/GOAL.md#L1120). We develop the geometry of the entire strict region.

**Theorem 9.1.** Put \(\gamma=\gamma(D)>1\), \(\rho=\gamma-1\), \(C=M-J\). Then the game has unique optimal laws \(x,y>0\) with
\[
        Mx=\gamma\mathbf1,\qquad M^\top y=\gamma\mathbf1.
\]
The matrix \(C\) is invertible. Its inverse \(B\) is entrywise nonnegative and strictly positive **off** the diagonal. Let \(b_j=B e_j\), \(c_j=\mathbf1^\top b_j=y_j/\rho\), \(z_j=b_j/c_j\). Then
\[
 \begin{split}
             \overline{\mathcal P}&=\operatorname{conv}\{z_j:j\in V\},\\
             \mathcal P&=\operatorname{relint}\overline{\mathcal P},\\
             (Mz_j)_i&=1+[i=j]/c_j,\qquad
             \frac{\operatorname{vol}_{n-1}(\overline{\mathcal P})}
                  {\operatorname{vol}_{n-1}(\Delta_V)}
                  =\frac{|\det B|}{\prod_j c_j}.                    \tag{20}
 \end{split}
\]
The only possible contact of the closure with \(H_j\) is the single point \(z_j\), and this occurs precisely if \(B_{jj}=0\). The unaugmented cap nerve is the entire boundary of an \((n-1)\)-simplex.

**Proof.**

*Equalization.* Any strict witness has full support by minimality. In particular every optimal column law \(x\) is positive. For any optimal row law \(y\), averaging \(M^\top y\le\gamma\mathbf1\) against \(x\) forces equality at all columns. Every principal submatrix \(M_{S,S}\) is the identity modulo \(q\). Its determinant is \(1\bmod q\), and every entry of \(\operatorname{adj}(M_{S,S})\mathbf1\) and its transposed analogue is \(1\bmod q\). Thus \(y=\gamma M^{-\top}\mathbf1\) has no zero entries. Complementary slackness now gives equality also for \(x\), fixing both laws uniquely. The determinant lemma gives
\[
                   \det C=\det M\,(1-1/\gamma)\ne0.
\]
In particular \(C x=\rho\mathbf1\), \(y^\top C=\rho\mathbf1^\top\), proving the stated column sums of \(B\).

*The full region.* Each \(z_j\) has coordinate sum one and \(Cz_j=e_j/c_j\). If it had a negative coordinate, the segment from \(x\) to \(z_j\) would first hit the boundary of \(\Delta_V\) before reaching \(z_j\), with every score still strictly above one. This contradicts minimality. Therefore \(B\ge0\). For \(w\in\Delta_V\) with \(Cw\ge0\), the expansion
\[
                         w=\sum_j c_j(Cw)_j\, z_j
\]
is a convex combination with unique coefficients since the columns are independent. Strict failure is equivalent to every coefficient being positive. The determinant of the column matrix of the \(z_j\)'s gives the volume ratio, because it preserves the sum functional and hence acts by one on the quotient by the sum-zero hyperplane.

*Boundary contacts.* Let \(z_j\) have proper support \(S\). On \(S\), \(M_{S,S}z_{j,S}\ge\mathbf1\). A dual law \(p\) for \(D[S]\) exists with \(M_{S,S}^\top p\le\mathbf1\) by minimality and (19). By averaging and positivity on the support, the latter inequalities are equalities. The adjugate argument forces \(p>0\), hence \(M_{S,S}z_{j,S}=\mathbf1\). Thus \(j\notin S\). Every coordinate of \(z_{j,S}=M_{S,S}^{-1}\mathbf1\) has denominator dividing an integer congruent to one modulo \(q\). At any outside row \(i\) its score is \(q\) times a sum of these rationals. It cannot equal one, as clearing the common determinant would make it divisible by \(q\). The only strict row of \(z_j\) is \(j\), so \(V\setminus S=\{j\}\). This proves strict off-diagonal positivity and the contact assertion for the entire hull.

*The nerve.* Each \(z_j\) belongs to all caps except \(F_j\). No law belongs to them all, since \(y^\top Mw=\gamma>1\). This is precisely the boundary nerve. \(\square\)

### 9.1. Further necessary conditions

The reversed graph has the same equalizer value and is also induced-minimal bad. Indeed the proper induced graphs have the facewise property in §8.2, whose common-point condition gives their reversed weighted inequalities via (19). Transposition therefore exchanges the two simplices described by (20). In a minimal failure the entire simplex boundary is covered by the appropriate face labels, and the cap union alone retracts onto that boundary by the radial argument in §8.1.

**For the remaining conclusions assume again that the graph is \(q\)-free.** No two closed first out-balls can be nested. If \(B_1^+(i)\subseteq B_1^+(j)\) with \(i\ne j\), then \(j\to i\), \(i\nrightarrow j\), and every successor of \(i\) is also a successor of \(j\). Row \(j\) of \(M\) strictly dominates row \(i\) on positive laws, contradicting equalization. The same holds for the incoming balls. In particular both closed first Dowker complexes have all \(n\) generating facets distinct and maximal, and no dominated vertices. A dominated target would give containment of its closed incoming set in another. A fold on the whole graph alone does not justify induction. Requiring such a fold on every nonsingleton induced subgraph would already exclude all directed cycles, as a shortest directed cycle is induced and its closed balls are incomparable.

A smallest failure is strongly connected, since a terminal component inherits strict failure after normalization. It has no nontrivial proper module with uniform external incidences. The quotient on representatives and the induced module are smaller, and their weighted inequalities compose by §5. In view of §§3–4 it must also violate (1), have a row nerve with no circular representation, and admit some \(S\) with \(q\eta(K[S])<|S|\le q r(S)\) over each field. The set may depend on the field.

**Corollary 9.2 (combined criterion).** Weighted CH holds if each strongly connected induced subgraph of order greater than one without a nontrivial proper module satisfies at least one of the following conditions.

* Two distinct closed first balls in the same direction are comparable by inclusion.
* Its common-successor nerve is 1-Leray over some field or is circularly representable.
* Its common-successor nerve satisfies the weighted homology hypothesis of Theorem 3.2 over some field.

Indeed none of these alternatives can hold on an induced-minimal failure. Unlike requiring a fold everywhere, this criterion admits all directed cycles longer than the cutoff, whose common-successor nerves are discrete. The test is on the actual induced graph at each step. Within the third alternative, the restrictions of that graph's nerve retain its full witness set.

**Open step.** Exclude the simultaneous occurrence of the simplex in (20) and the short-return exclusions of a \(q\)-free graph. Equivalently at the universal level it would suffice to show that no \(q\)-free graph has invertible \(M-J\) with nonnegative inverse. Necessity for a smallest failure is (20). Conversely any such inverse maps \(\mathbf1\) to a strictly positive vector whose normalization fails (2). This restatement supplies testable sign conditions, with no claim that girth already enforces them.

## 10. Exact verification and research boundary

Run from the repository root with the standard library only.

    OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg5_dowker_nerve_equivariant_topology_allq/verify_astra_datg5.py

The [verifier](verify_astra_datg5.py) uses integer incidence, rational Gaussian elimination with Python's Fraction type, and sparse prime-field elimination. It has no random seeds, network requests or numerical optimizer. It rejects disabled assertions. A timed execution of the command above exited **0**, with **0 warnings**, **19,128 KiB** peak resident memory and **12.79 s** elapsed on this machine. The command disables bytecode writes.

| Finite experiment | Independent calculation and result |
|---|---|
| All \(2\le q\le10,\ d\ge1,\ qd\le10,\ 1\le k\le q\) | 154 strict or closed ball tests. Reachability, reversal, generated faces, flags and the suspension prediction agree. |
| Tight Hom, \(2\le q\le9,\ 1\le d\le\min(5,\lfloor14/q\rfloor)\) | 7,570 product cells generated from walks by legal single-label extensions. Cell counts, disjointness, free rotation and homology agree with (11). Shorter lengths are empty. |
| Eight substitutions | Direct flags and Hom agree in homology with (8) and (13). All 92 ball comparisons with (10) pass, including isolated blocks, mixed diagonals, and radii past half the cutoff. |
| Field dependence | A two-layer realization of the six-vertex triangulation of \(\mathbb{RP}^2\) has positive reduced Betti numbers in degrees 1 and 2 over \(\mathbb F_2\) only among the fields tested. Both Dowker sides agree. The script also locates witnesses to (5) on small tight graphs. |
| Spatial action | 394 positive-degree base classes tested for \(N(n,s)\), all \(0\le s<n\), through degree \(n+2\), for \((n,m,p)=(3,3,3),(4,4,2),(6,6,2),(6,6,3),(8,4,2),(8,8,2),(9,9,3)\). At \(n=m=9,p=3,s=6\) precisely degrees \(5,7,9,11\) in the tested range belong to the kernel. |
| Weight polytopes | 19 cases. In the order (coverage, full unaugmented nerve), the counts for (yes, yes), (no, no), (no, yes), (yes, no) are \(7,4,4,4\). Every augmented nerve agrees with (17). Dual balances and KKM tests on all nonempty faces pass. |
| Interval rigidity and limits | 144 exact nonuniform shift integrations and 36 uniform companion constructions. For every \(d\ge2,\ qd\le8\) only the two cyclic directions survive the interval-start permutation test. Nine nested substitutions exhibit the deficit \(q/(q+1)\). |
| Minimal failure controls | For the directed \(q\)-cycles at their excluded cutoff, \(2\le q\le11\), all inverse columns satisfy (20)'s score and positivity identities. Only the digon has coordinate contacts in this sample. |

### 10.1. How the comparisons are made

The simplicial boundary deletes sorted vertices with alternating signs. A product cell has the extra sign from the total dimension of the preceding factors. The program checks \(\partial^2=0\) over the integers and computes ranks over \(\mathbb Q,\mathbb F_2,\mathbb F_3,\mathbb F_5\). The field-sensitive control guards against replacing all ranks by rational ranks. These checks alone would neither identify homotopy type nor exclude torsion at untested primes.

For the spatial calculation the program totalizes the cyclic resolution with the oriented simplicial cochains. The horizontal arrows alternate \(g-1\) and the norm. The vertical arrow in resolution degree \(a\) is \((-1)^a\) times coboundary. A positive-degree base generator pulls back to the constant zero-dimensional cochain in the corresponding resolution column. Membership in the image of the preceding total differential is tested by adjoining that vector as a column and comparing ranks modulo \(p\). This uses the chain model of Borel cohomology independently of the fixed-point proof in §6.2.

For the game value, on support size \(r\) choose \(r\) active scores, solve equal-score and normalization equations, and check the candidate against all rows. At an optimal vertex one can choose that many independent binding scores after fixing the zero coordinates, even in the degenerate case. For the augmented nerve enumerate vertices cut out by normalization and \(n-1\) independent bounding hyperplanes. Record all satisfied inequalities at each vertex and close downward. Every nonempty compact intersection has a vertex, so this recovers the whole nerve. The shift computation subdivides one period at the projected cumulative-mass endpoints and integrates the constant hit counts on each open interval with rational lengths.

### 10.2. What remains

The circular representation theorem controls every law and classifies positive equality. The counterexample to its stronger deficit estimate lies within the \(q\)-free class, even though weighted CH holds there. The Hom index sees a contrast between tight circulants and the high-index construction, but gives no uniform degree-sized index difference. The augmented nerve detects the precise obstruction on any given graph. The unresolved part is to exclude its sphere case uniformly under directed girth, or equivalently to exclude the inverse sign pattern of §9 on a minimal obstruction. None of the finite tests or the abstract KKM theorem supplies that final implication.

