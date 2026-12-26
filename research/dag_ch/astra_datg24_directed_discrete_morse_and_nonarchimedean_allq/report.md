# Critical cells, directed returns and local arithmetic of the marked adjacency matrix

**Directed Algebraic and Topological Graph Theory · Pillar 24**

## Abstract

A shortest return can contribute a critical cell of a discrete gradient. It can also give a first nonzero digit in a diagonal resolvent entry. The first calculation involves signed incidence relations, the second counts walks. We compute both and exhibit graphs where even their combined summaries lose information about the weighted game.

On a tight interval circulant the directed flag complex reduces to a polygon. At each root the first return complex has one critical vertex and \(\binom{d-1}{q}\) critical top cells. We give integral cycles for these cells and compute the kernel of the first Asao differential **restricted to their sum over the roots**. The formula counts free cyclic orbits even in characteristics dividing the order of the graph. A matching construction with links gives componentwise optima under substitution whenever the factors and links attain the Betti bounds over a common field.

For weighted Caccetta–Häggkvist we use the possible critical vertices of directed forests on successive induced balls. The criterion allows overlapping strongly connected regions. At positive equality their maximum-mass members partition the graph, the joins are complete or empty and the quotient is a tight interval. Strong prime examples separate this test from several earlier ones.

We compute the Newton polygons of the adjacency and marked operators, including the ramified modes of tight intervals. We give exact distances on the \(p\)-adic power orbits, a finite obstruction using simultaneous row and column residues, and examples of blindness at arbitrary precision. **Unrestricted CH remains open here.** These are mathematical proofs with a [finite exact verifier](verify_astra_datg24.py). We claim neither a Lean formalization nor literature-wide priority.

## 1. Conventions and dependencies

Let \(q\ge2\) be an integer, \(g=q+1\), and \(D\) a finite nonempty simple loopless digraph. Write \(A_{ij}=[i\to j]\), \(O(i)\) for the successors, \(\rho\) for directed distance (possibly infinite), \(n=|V|\), and \(\mathbf1\) for a column of ones. A **\(q\)-free** graph has no positive closed walk of length at most \(q\), equivalently no such simple cycle. In particular there are no digons. Put
\[
 M=I+qA,\qquad G=M^{-1},\qquad x=G\mathbf1,\quad y=G^\top\mathbf1,\quad
 Z=Z_D(-q)=\mathbf1^\top G\mathbf1 .
\]
Indeed \(\det M\equiv1\bmod q\). For \(w\ge0\) write \(W=w(V)\), \(c(w)=\min_i(Mw)_i\). Finite minimax gives
\[
 v_q(D)=\max_{w\ge0,\,W=1}c(w)
       =\min_{\pi\ge0,\,\sum\pi_i=1}\max_j(M^\top\pi)_j .
 \tag{1}
\]
The weighted assertion is \(c(w)\le W\) for all nonnegative weights. Unit weights give \(n\ge1+q\delta^+\), the contrapositive form of [LiteralAllQCH](../../../LeanCH/DATG/Core.lean#L318). We use the graph convention in the question. The [Lean declaration WeightedAllQCH](../../../LeanCH/DATG/Core.lean#L401) uses soft kernels and traces. On oriented support its score bound follows from the graph bound by entrywise domination and division by \(q\).

Write \(I(n,d)\) for the cyclic group of order \(n\) with steps \(1,\ldots,d\), \(T_d=I(qd+1,d)\) for \(d\ge1\), and \(C_m=I(m,1)\). In \(B[H_i]\) replace each vertex by a nonempty child and each base arrow by a complete directed join. A cycle changing children projects, after erasing stationary steps, to a positive closed walk. Freeness is therefore equivalent to freeness of base and children.

The references below use the actual directory names in this workspace.

* [Pillar 1, §§1, 2, 4, 9](../astra_datg1_glmy_path_homology_and_directed_hodge_allq/report.md) supplies the regular path equations, interval path homology, the shortest-return order and its shelling.
* [Pillar 3, §§2, 3, 5](../astra_datg3_quiver_path_algebra_nullstellensatz_modq_allq/report.md) gives marked minor expansions, marginal denominator restrictions and integral packing rigidity. [Pillar 4, §§3–4](../astra_datg4_beyond_hamidoune_submodular_isoperimetry_allq/report.md) treats sinks and fractional row packings in balls.
* [Pillar 5, §§2–5](../astra_datg5_dowker_nerve_equivariant_topology_allq/report.md) gives flag homotopy and nerve results. We use the independent distance-slot rigidity theorem of [Pillar 6, Theorem 5.2](../astra_datg6_first_return_cohomology_and_positive_cocycles_allq/report.md).
* [Pillar 13, §§1–5 and 6.4](../astra_datg13_directed_persistance_magnitude_homology_and_spectral_sequences_allq/report.md) gives the magnitude comparison and interval spectral sequence over \(\mathbb Q\). [Pillar 14, Theorems 8–9 and (29)–(30)](../astra_datg14_graph_cstar_algebras_kms_and_free_prob_allq/report.md) provides the comparison with cyclic projections and the complex absolute determinant. We use the game composition law of [Pillar 15, §1](../astra_datg15_operadic_substitution_and_grand_allq_unification/report.md).

### 1.1. Three chain models and one cancellation rule

A directed flag is a word of distinct vertices with each earlier vertex pointing to every later one. Its order is forced by its support. The resulting simplicial complex is \(\mathrm{dFl}(D)\). Use alternating deletion signs in word order. We distinguish ordinary chains from augmentation by the empty face.

On regular words use normalized deletion, killing adjacent repeats. Let \(A_k^{\rm w}\) be the free group on arc walks of \(k\) steps and
\[
 \Omega_k=A_k^{\rm w}\cap\partial^{-1}A_{k-1}^{\rm w},\qquad
 \Omega_0=\mathbb Z^V,\qquad \partial_0=0 .
\]
Over a field one can instead take the kernel over that field. With \(U_k\) a basis matrix of the kernel of the forbidden rows of deletion and \(T_k'\) the allowed rows, use the **actual** boundary \(U_{k-1}D_k=T_k'U_k\) of Pillar 1. In a chordless diamond \(a\to b,c\to e\) the two walks from \(a\) to \(e\) enter in their difference. Neither walk alone belongs to \(\Omega_2\).

For a root \(o\), the ordinary degree \(j\) chains of \(\mathcal R_o(L)\) are regular words of \(j+1\) letters different from \(o\) whose distance sum, including the jumps from and to \(o\), is at most \(L\). Delete interior letters with their own alternating signs and give a singleton zero boundary. Distances are ambient. At the shortest positive return length \(g_o\) this is the order complex of vertices on shortest returns, ranked by distance from \(o\), with comparison by geodesic extension. At later levels repeated letters can occur. Use the normalized boundary matrix there.

For any of these based complexes direct every nonzero boundary incidence downwards. Match disjoint incidences with unit coefficients and reverse their arrows. The matching is acyclic if the new graph has no directed cycle. For simplices this is [Forman's discrete gradient](https://www.mat.univie.ac.at/~slc/wpapers/s48forman.html). For a general based complex use [algebraic Morse theory](https://arxiv.org/abs/1311.5803). Clear the row and column of a pivot \(u\) and discard the resulting two-term summand. The remaining block changes from \(D'\) to \(D'-cu^{-1}r\) for the column and row outside the pivot. The basis change isolates the pair in adjacent differentials too, by \(\partial^2=0\). Each new incidence follows an old directed path with reversed weight \(-u^{-1}\) on the matched step. A path changing another matched pivot would close a directed cycle with its reversal. Thus the remaining pivots persist and iteration gives the differential on critical generators. Equivalently sum the products along alternating paths. In the unbounded path complex work degreewise, since paths contributing to a boundary alternate within two finite consecutive degrees. For filtered cancellation require equal filtration at both ends of a pair. Relative matchings within successive levels then combine since directed paths cannot increase filtration.

With a vertex order fixed one can use lexicographic word order, a Hermite basis of the integral kernel lattice or a reduced echelon basis over a field, and scan incidences by degree and lexicographic order, accepting free unit pairs that preserve acyclicity. The explicit matchings below supersede this deterministic greedy rule. A transitive graph with more than one vertex admits no automorphism-invariant choice of a single critical vertex.

Over a field the number \(c_j\) of critical generators is \(\beta_j+r_j+r_{j+1}\) where \(r_j\) is the rank of the reduced differential out of degree \(j\). With arbitrary changes of basis over a field one can split cycles into boundaries and homology representatives and take lifts of boundary bases. This gives algebraic perfection, including \((1,1,0,\ldots)\) over \(\mathbb Q\) for \(\Omega_*(T_d)\) by Pillar 1. It says nothing about perfection in a prescribed basis. Integral unit matchings must meet the Betti bounds over **every** field after base change of the integral complex.


## 2. Optimal geometric matchings

### Theorem 1. The rim and the links of a substitution

The componentwise minimum ordinary critical vector of \(\mathrm{dFl}(T_d)\) is \((1,1,0,\ldots)\). More generally write \(K=\mathrm{dFl}(B)\), \(F_i=\mathrm{dFl}(H_i)\), and count **augmented** critical faces by size, including size zero. Choose matchings on \(F_i\) pairing \(\varnothing\) with a vertex \(b_i\), and augmented matchings on all links in \(K\), including \(K\) itself. Denote their polynomials by \(m\) with the relevant subscript. There is an augmented matching on the substitution with polynomial
\[
 m_{K[F]}(t)=\sum_{S\in K}m_{\operatorname{lk}_K S}(t)
                                  \prod_{i\in S}m_{F_i}(t).
 \tag{2}
\]
If the factors and links attain the reduced Betti bounds over a common field, this is componentwise optimal. For \(K=\mathrm{dFl}(T_d)\) we can take
\[
 t^2+\sum_{a\bmod n}\left(t\prod_{j=0}^{d-1}m_{F_{a+j}}
                         +\prod_{j=0}^{d}m_{F_{a+j}}\right).
 \tag{3}
\]
A link consisting of just the empty face contributes \(1\). Unpair the empty face to get the ordinary polynomial \(1+m(t)/t\) whenever it was matched.

**Proof.** By the interval description of Pillar 5 every nonsingleton flag has unique extreme endpoints \(a,a+s\) on a forward span \(s\le d\). For \(s\ge2\) toggle \(a+1\) keeping the endpoints fixed. Deletion cannot increase the span, and a path keeping that span fixes both endpoints. A toggle within this class cannot be undone by a down arrow. What remains is the rim. Pair each vertex other than a chosen root with its edge toward the root in a spanning path of the rim. The remaining edge and vertex attain the Betti bounds of the circle. The first stage is also a collapse relative to the entire rim, by processing larger spans first and within a span larger pairs first.

A flag of a substitution is a family of faces whose nonempty support belongs to \(K\). Filter by the set \(S\) of indices using at least one vertex other than \(b_i\). Deletions can only shrink \(S\). For fixed \(S\) the poset is the product of the face posets of \(F_i\) with \(\varnothing,\{b_i\}\) removed for \(i\in S\), and the augmented face poset of the link, represented by the remaining basepoints. Match in the first factor whose face participates in its matching, using the link last. A cycle would project in the first coordinate to a closed walk in its reversed incidence graph, or be constant there. With that coordinate fixed the next one either has only down moves or uses its own matching. Induction rules out cycles. Unmatched tuples are precisely products of critical faces.

For sharpness, in size grading split the augmented chains of each \(F_i\) into the pair \(b_i\mapsto\varnothing\) and the subcomplex generated by \(v-b_i\) in size one and all larger faces. Order the blocks once for the tensor signs, changing orientations as needed. The support restriction is unchanged by this basis change. The tensor summand with second subcomplex used on \(S\) is its tensor product with the augmented link chains. This proves (2) for reduced Betti polynomials by the field Künneth formula.

For the interval, a missing interior vertex cones the link. For a full span \(s\) (singleton span zero), put \(r=d-s\). The link allows left and right extensions whose maximum depths sum to at most \(r\), absent sides of depth zero. For \(r=0\) only the empty face remains. For \(r=1\) there are two points. For \(r\ge2\) remove each depth greater than one by toggling the nearest point on the same side on faces containing that depth, successively from farthest in. The remaining two nearest points form an edge. These are acyclic collapses, followed by an augmented cone matching. Only spans \(d-1,d\) contribute besides the empty support, proving (3). \(\square\)

The construction specifies actual pairs and accommodates disconnected fibers. It makes no multiplicativity assumption on arbitrary minimal Morse numbers.

### Theorem 2. First returns with unequal fibers

At every root of \(T_d\) the exact minimum **ordinary** critical polynomial, by dimension, is
\[
                1+\binom{d-1}{q}t^{q-1}.
 \tag{4}
\]
Both (4) and the rim matching are perfect integrally, with zero Morse differential. In \(T_d[H_i]\) at a root in block \(a\), let \(h_{j,s}=|H_{a+jd-s}|\). The external part of the first level \(g\) has polynomial \(1+Ct^{q-1}\) where
\[
 C=\sum_{0=s_0\le s_1\le\cdots\le s_q<d}
                \prod_{j=1}^q\left(h_{j,s_j}-[s_j=s_{j-1}]\right).
 \tag{5}
\]
Add the ordinary critical polynomial of the internal return at \(g\), zero for an empty level. Optimality is componentwise whenever the internal polynomial is optimal. For a general \(q\)-free base the external matching is obtained from (2) on the base return order with discrete fibers, subject to the same common-field criterion.

**Proof.** A return changing children already needs \(g\) external arrows, so it has no internal steps and no interior visit to the root block. Every first-level face extends to a shortest return. Internal and external complexes are therefore disjoint, and external faces are precisely colored base faces. For the interval, use Pillar 1, Theorem 9.1. A facet has ranks \(j=1,\ldots,q\), positions \(a+jd-s_j\) and colors \(0\le b_j<h_{j,s_j}\). In lexicographic order of the pairs \((s_j,b_j)\), the faces first introduced by this facet are the interval from
\[
 J=\{j:s_j>s_{j-1}\ \text{or}\ b_j>0\}
\]
to the full facet. This description still holds with unequal sizes. At an omitted jump one may lower the value and use color zero, and at an omitted positive color one may lower the color. Conversely the first decrease to an earlier facet must change a rank in \(J\).

For \(J\ne[q]\) toggle the least rank outside \(J\) in that interval. On the first simplex omit the pair involving the empty face. The index of the introducing facet cannot increase along a reversed-incidence path. Within an interval the toggle precludes a cycle. Only one vertex and the facets with \(J=[q]\) remain. Counting the color choices gives (5). For singleton fibers the successive \(s_j\) must increase strictly and (4) follows. The Morse boundary vanishes by degree except possibly for a map from degree one to zero. With one critical vertex and nonempty ordinary \(H_0\) that map too is zero. This proves integral perfection and freeness. For a general base, discreteness of the colors gives exactly the face substitution used in (2). If there is no external return at this level the ordinary external contribution is zero. \(\square\)

For constant color count \(h\), (5) reduces to the rank of Pillar 1,
\(\sum_j\binom qj\binom{d-1}j h^j(h-1)^{q-j}\).
The ordinary Euler characteristics on \(T_d\) are \(0\) for flags and \(1+(-1)^{q-1}\binom{d-1}q\) for returns. The number of return **facets** is instead \(\binom{d+q-1}q\), by weak compositions of \(d-1\) into \(g\) deficits. This last number enters §6.

### 2.1. An integral gradient on the regular path complex

**Proposition 2.1.** For \(I(n,d)\), \(n>qd\), there is an explicit unit matching on \(\Omega_*\) in the integral basis dual to the normal words of Pillar 1. Its critical vector is \((1,1,0,\ldots)\), and the Morse differential is zero. The matching also works over every field in the corresponding normal basis.

**Proof.** Use step sequences and keep the starting vertex. Recall the normal form from Pillar 1, Theorem 2.1. In arbitrary word contexts the forbidden relations on dual letters reduce by
\[
                   x_d x_j\ \longmapsto
              -\sum_{a=j}^{d-1}x_a x_{d+j-a}\qquad(1\le j\le d).
\]
The proof there uses monic reductions and an integral overlap identity, so applies over \(\mathbb Z\) and after any change of coefficients. The normal words \(w\) have all letters before the last strictly below \(d\). Write \(C_w\) for the chain whose coordinate on a step word \(u\) is the coefficient of \(w\) in the normal form of \(u\), at the fixed start. Equivalently it is the pullback of a dual basis vector under reduction to the free quotient by the forbidden rows. Hence these chains are a basis of their annihilator \(\Omega_k\). The coefficient on a normal word \(u\) is \([u=w]\). Every term in \(C_w\) has total integer advance \(\sum w_i\).

For each nonempty normal word ending in \(s\ge2\) match
\[
                         C_{w\,s}\ \longleftrightarrow\ C_{w\,(s-1)\,1}
\]
at the same start, allowing the prefix \(w\) to be empty. Normal words of length at least two ending in one occur exactly once on the upper side. At fixed advance only internal merges contribute to a boundary. To read the coefficient of a normal basis element it suffices to read its normal-word coordinate. A nonnormal term contains an early \(d\). A merge involving this letter is forbidden since \(2d<n\), and every other merge leaves an early \(d\). Thus only the original normal word can contribute a normal coordinate at fixed advance. In an upper word ending in one, the sole merge giving a last letter at least two is the last merge. It gives precisely the matched lower word, with coefficient a unit.

Endpoint deletion strictly decreases advance. Consequently any cycle using these pairs would stay at fixed advance and would need another down arrow to a lower word ending in \(s\ge2\). There is none. Pair the unit-step edges with their tails along the directed rim, omitting one edge and its tail. Cycles involving vertex pairs would be confined to this broken rim, since any cycle alternates in two consecutive degrees. This proves acyclicity. A single vertex and a single edge remain, with zero differential since the graph is connected. This obtains integral perfection using the actual allowed combinations, with no change to a homology-adapted basis. \(\square\)

### 2.2. Where rational perfection fails

Here is an integral obstruction with exact critical numbers. Take the complex \(P\) with facets
\[
 123,\ 126,\ 135,\ 145,\ 146,\ 234,\ 245,\ 256,\ 346,\ 356 .
\]
Every edge occurs twice and each vertex link is a pentagon, so this is a connected closed surface of Euler characteristic one, the projective plane by surface classification. Orient its nonempty face poset by strict inclusion, taking all comparable pairs. This DAG is \(q\)-free for every cutoff and its flags form the barycentric subdivision of \(P\). A spanning tree pairs all vertices but one with edges. The dual edges across unused primal edges are connected, since otherwise the mod-two boundary of a proper nonempty set of triangles would be a nonzero cycle supported on a tree. Use a dual spanning tree to pair all triangles but one with those edges. Cycles of matched incidences must alternate between two consecutive dimensions and either tree prevents them. The critical vector is \((1,1,1)\), optimal over \(\mathbb F_2\), whereas the rational Betti vector is \((1,0,0)\). The nonzero integral Morse map is multiplication by \(\pm2\), since \(H_1=\mathbb Z/2\).

For a return realization take any \(r\ge3\) with \(r\ge q\). Append \(r-3\) ranks of two unrelated points each by ordinal sum to the three ranks of the same poset. Use only consecutive covers, add a root pointing to all minima and make every maximum point to the root. All cycles use the root and have length \(r+1\). The first order complex is \(\mathrm{sd}\,P*(S^0)^{*(r-3)}\), interpreting zero extra factors as the join unit. Augmented product matching on the join shifts the reduced critical vector by \(r-3\), giving ordinary polynomial \(1+t^{r-2}+t^{r-1}\), optimal by mod-two homology. Thus torsion occurs uniformly at length \(\max(q,3)+1\), at the first permitted length whenever there are at least three ranks. With only two ranks the order complex is a graph and a spanning forest is perfect. For the interval first levels Theorem 2 rules out this obstruction.

## 3. Which top cells cancel under the first Asao differential?

Use homological degree first and length second. Filter normalized reachability words by their distance sum. On page zero only length-preserving internal deletions survive, \(E^1_{k,\ell}=MH_{k,\ell}\), and \(d^s\) has bidegree \((-1,-s)\). The diagonal \(E^1_{k,k}\) is \(\Omega_k\). By Pillar 13, Theorem 5.1,
\[
 MH_{k,\ell}(o,o)\simeq
 H_{k-2}(\mathcal R_o(\ell),\mathcal R_o(\ell-1))
 \quad(0<\ell<2g_o,\ k\ge2).
 \tag{6}
\]
The length restriction matters. At \(2g_o\) two successive returns can have an interior \(o\). They require the additional pieces of that theorem. At \(g\) in a \(q\)-free graph, (6) is the ordinary first-level complex shifted by two, with the empty level allowed. We assign the empty level ordinary critical polynomial zero. The chain identification here is integral, adjoining endpoints and correcting the deletion sign by \((-1)^{k-2}\).

### Theorem 3. The closed part of \(d^1\)

Let \(D=T_d\), \(n=qd+1\). Over any field the restriction of \(d^1_{g,g}\) to
\(U=\bigoplus_o MH_{g,g}(o,o)\) has domain dimension \(n\binom{d-1}{q}\) and kernel dimension
\[
 \boxed{\quad \dim\ker(d^1|_U)=
   \begin{cases}
   0 & d\le g,\\
   \dfrac n g\binom{d-2}{g-1} & d>g .
   \end{cases} \quad}
 \tag{7}
\]
The map is injective on each single-root summand. Its integral kernel has the free orbit basis constructed below. The critical vertex at each root gives a class in \(MH_{2,g}\) surviving to a nonzero \(d^q\) over \(\mathbb Q\). Together these vertex classes span a single line on page \(q\).

**Proof.** At a strict-jump critical facet write \([j,s]\) for the point of rank \(j\) and deficit sum \(s\). In increasing join order the chain
\[
       \prod_{j=1}^{q}\big([j,s_j]-[j,s_{j-1}]\big)
 \tag{8}
\]
is well-defined since every choice is weakly increasing. Each rank deletion cancels in pairs. The all-upper choice is the given critical facet, and at the first lowered rank strictness fails. These cycles form an integral basis. Indeed they split projection to the critical coordinates and the remaining kernel has rank zero by Theorem 2 and is torsion free.

Encode a walk by its initial vertex \(o\) and deficits \(a_i=d-\text{step}_i\) summing to \(d-1\), as the monomial \(z^a\) in \(g\) variables. Lowering rank \(i\) in (8) transfers the original \(a_i\) units from position \(i\) to \(i+1\). Thus (8) gives \(\prod_{i<g}(z_i^{a_i}-z_{i+1}^{a_i})z_g^{a_g}\), with \(a_i>0\) for \(i<g\). Equivalently the whole cycle space is
\[
 P\,k[z_1,\ldots,z_g]_{d-g},\qquad P=\prod_{i<g}(z_i-z_{i+1}),
 \tag{9}
\]
where a negative degree space is zero. Indeed deletion of rank \(i\) sums coefficients at fixed merged deficit, exactly substitution \(z_i=z_{i+1}\). The vanishing conditions impose the distinct linear factors in (9). This also works over \(\mathbb Z\).

Internal deletions cancel, so \(d^1\) on these cycles retains the first and last deletions with signs \(+\) and \((-1)^g\). In the target there are no incoming length-preserving boundaries above the diagonal. For one root the two kinds of outputs are disjoint since a proper segment cannot return, and each kind determines the original walk. Globally each output from a closed walk has precisely the two completions obtained by moving the missing closing edge. Consequently coefficients satisfy
\[
 C(o;a)=\epsilon C(o+d-a_1;\,a_2,\ldots,a_g,a_1),\qquad
 \epsilon=(-1)^{g+1}.
 \tag{10}
\]
With \(k\) the coefficient field or \(\mathbb Z\), in \(R=k[t]/(t^n-1)\) put \(F=\sum C(o;a)t^{-o}z^a\) and
\(SF=F(z_2,\ldots,z_g,t^{-1}z_1)\), with \(t\) fixed. Equation (10) reads \(F=\epsilon t^d SF\). By (9) and this rotation, \(F\) is divisible also by \(z_g-t^{-1}z_1\). Modulo that factor \(P\) remains a non-zero-divisor, since \(g\ge3\) and each factor is monic up to a unit in some variable. Thus
\[
 F=\Delta H,\quad \Delta=P(z_g-t^{-1}z_1),\quad
 S\Delta=t^{-1}\Delta,\quad H=\epsilon t^{d-1}SH.
\]
The last cancellation is valid over \(R\) even when \(t^n-1\) has repeated roots. Now \(H\) has degree \(h=d-1-g\). For \(h\ge0\) the unsigned operation on \(t^jz^b\) rotates the exponents and shifts \(j\) by \(d-1-b_g\). Its \(g\)-th power shifts by \(g(d-1)-h=n\). If the exponent vector has least rotational period \(l\), then \(l\) steps shift by \(ln/g\), of order \(g/l\) modulo \(n\). Every orbit therefore has size \(g\). Since \(\epsilon^g=1\), take one signed orbit sum per orbit and multiply by \(\Delta\). This proves (7), including integrality. Over \(\mathbb Q\) the kernel classes are hit by incoming \(d^1\), since the positive diagonal above degree one vanishes on page two by Pillar 13.

For the vertex class use the fan of Pillar 13, (31), on a shortest cycle from the root. Its last triangle represents the unique component, and its boundary is the arc cycle at length one. The cochain assigning to an arc its positive step annihilates all differences of parallel walks through length \(q\), since their advances are at most \(qd<n\). Its pairing with the cycle is \(n\). Thus the page-\(q\) target is nonzero by Pillar 13, (30). The source on that page has dimension one by its Theorem 3.1. This proves the last assertion and distinguishes the two differentials seen by the two types of critical cells. \(\square\)


## 4. Directed gradients and weighted CH

### 4.1. Critical vertices in induced domains

We use the unnormalized covering convention
\[
 \operatorname{dcat}_q(D)=\min\{s: V=U_1\cup\cdots\cup U_s,\quad
                       D[U_i]\text{ acyclic for every }i\}.
\]
On this domain it is the dichromatic number, since overlaps can be assigned to any one part. The subscript records the domain. It depends on the orientation even when the flag realization is contractible. It equals one on a DAG and two on \(T_d\). Indeed cut the latter into consecutive pieces of lengths \(d\) and \(n-d\). Neither piece has a wrap arrow in its own order, and the original rim cycles. Even a cone over a directed cycle obtained by adding a universal source has collapsible flags and category two.

In an induced domain \(U\), pair a vertex with an outgoing edge, using at most one such pair per vertex and no higher pairs. A reversed-incidence path now follows the chosen successor. Thus acyclicity is exactly the forest condition that iteration reaches a critical vertex. Among these outgoing matchings, the minimum possible number of critical vertices is the number of terminal strongly connected components of \(D[U]\). Each requires one, and any one vertex per terminal component can be prescribed. Choose outgoing edges decreasing distance within \(U\) to the prescribed set. This also proves that the possible locations of these minima, grouped by terminal component, are intrinsic. One can recover the grouping by allowing all minimum forests, since within each component the choices are interchangeable. For a DAG these components are singleton sinks.

Write \(B_i(R)=\{v:\rho(R,v)\le i\}\), \(\rho(R,v)=\min_{u\in R}\rho(u,v)\), and
\[
                 E(H)=\bigcup_{u\in H}O(u)\ \setminus H
\]
for the exterior targets of a region, with the difference applied to the entire union. A terminal component \(H\) of \(D[B_i(R)]\) has
\[
                   E(H)\subseteq B_{i+1}(R)\setminus B_i(R).
 \tag{11}
\]
This localization of the **whole set of possible critical vertices** is what the covering number alone omits.

### Theorem 4. Critical regions in successive balls

Let \(\mathcal F\) be a nonempty family of nonempty proper vertex sets inducing strongly connected graphs (singletons allowed). Suppose each induced graph on a member satisfies weighted CH. These smaller inputs may themselves be certified recursively, with singletons as leaves. Either of the following hypotheses suffices for weighted and literal CH on \(D\).

1. For every \(R\in\mathcal F\) and every \(0\le i<q\), some terminal component of \(D[B_i(R)]\) belongs to \(\mathcal F\).
2. More generally for each such \(R,i\) there is a probability \(p_{Ri}\) on members \(H\subseteq B_i(R)\) such that
\[
        \sum_{i=0}^{q-1}\sum_H p_{Ri}(H)[v\in E(H)]\le [v\notin R]
                           \qquad(v\in V).
 \tag{12}
\]

Under either hypothesis, if \(w>0\) and \(c(w)\ge W\), the distinct maximum-mass members of \(\mathcal F\) partition \(V\). In that partition
\[
                 D=T_b[D[H_1],\ldots,D[H_{qb+1}]],\qquad b\ge1 .
 \tag{13}
\]
Every child carries a positive tight law, the block masses are equal, and the choices from a maximum member in (12) are deterministic on successive step-\(b\) blocks. Conversely in (13) equal block masses with positive tight conditional laws give positive equality. With singleton regions this recovers exactly \(T_b\). At literal equality the children are themselves degree tight and have equal sizes. At every internal node of a recursive certificate the same description holds for positive equality.

**Proof of the bound.** Condition 1 gives 2 by (11). Put \(a_H=w(H)\), \(a=\max a_H\), and choose \(R\) maximizing the mass. Internal CH gives
\[
          c(w)\le a_H+q\,w(E(H)).
\]
Average in each slot, then sum. In fact the following slack bound holds for this \(R\), writing \(L_R(v)\) for the left side of (12).
\[
 W-c(w)\ \ge
 \frac1q\sum_{i,H}p_{Ri}(H)(a-a_H)
       +\sum_v w_v\big([v\notin R]-L_R(v)\big)\ \ge0.
 \tag{14}
\]
No positivity, disjointness of regions or assumption on the quotient is used.

**Proof of rigidity.** Normalize \(W=1\). Under positive equality \(0<a<1\). Apply (14) to **every** maximum member. Only maximum members are selected, (12) is saturated, and each selected region has
\(a_H+q w(E(H))=1\). Slot zero has to select the root itself since a proper subset has smaller mass. Thus these statements apply to all maximum members.

We use the following consequence of (1), also in Pillar 15. In a graph satisfying weighted CH, a positive law of total one with all scores at least one forces the minimizing probability \(\pi\) to satisfy \(M^\top\pi=\mathbf1\), by pairing with that law. It has no zero coordinate because every numerator over \(\det M\) is \(1\bmod q\). Hence every row binds. The same pairing shows the normalized positive tight law is unique by invertibility.

For each maximum \(H\) all internal scores are at least \(1-qw(E(H))=a\), so its normalized internal law is tight. The preceding equalization forces every vertex of \(H\) to hit **all** of \(E(H)\), since missing any positive weight would lower the full score below one. Two distinct maximum members cannot overlap. They have equal mass and neither contains the other. Strong connectivity would give an edge from their intersection into each difference. Its head is then hit by all of the opposite member, producing a digon between the two heads.

List the disjoint maximum members, and let \(P\) have their indicator rows, \(F\) their exterior indicator rows, \(T_{RH}=\sum_i p_{Ri}(H)\) on these members. Saturation reads
\[
                      TF=J-P,\qquad T\mathbf1=q\mathbf1.
 \tag{15}
\]
Take any stationary probability \(\lambda^\top T=q\lambda^\top\), which exists by averaging powers of \(T/q\). Mix the internal minimizing laws with masses \(\lambda_H\), extending by zero. The resulting probability has column scores \(\lambda^\top(P+qF)=\mathbf1^\top\) by (15) and completeness of exterior incidence. The mod-\(q\) argument forces it to be positive. Thus every vertex belongs to a maximum member.

There are \(m\ge2\) such members. Taking one column per member on the right of (15) gives \(J_m-I_m\), of rank \(m\) over \(\mathbb Q\). Thus \(T\) is invertible, and \(F\) is constant on the columns of each block. Together with completeness at the tails this proves that every cross join is complete or empty. The quotient \(Q\) is \(q\)-free, being induced on representatives. In the quotient \(TA_Q=J_m-I_m\), and membership in \(B_i(R)\) projects to distance at most \(i\). The quotient has a positive equalizing law given by the common block masses, since \(a+q w(E(H))=1\). These are exactly (8)–(9) of Pillar 6, Theorem 5.2, which forces the interval and the asserted deterministic slots. For integral choices Pillar 3, Theorem 7 suffices. The converse follows by adding the external score to the internal scores. For unit weights the block masses give equal sizes and row equality gives the internal degree formula. \(\square\)


### 4.2. A structural alternative and a finite gradient test

**Corollary 4.1.** Fix a library of proper strongly connected induced subgraphs known to satisfy weighted CH. Repeatedly remove any \(R\) for which some \(D[B_i(R)]\), \(i<q\), has no terminal component left in the library. The final collection is independent of order and is the largest subfamily satisfying condition 1. If nonempty it certifies the graph. In particular it suffices to use all singletons and all induced directed cycles without chords. In this last test, positive equality forces an interval of singletons and directed \(g\)-cycles, with each type allowed independently. A directed cycle of length \(l\ge g\) has value \(g/l\) by uniform strategies.

Indeed every feasible subfamily survives each removal. The final set itself satisfies the condition by termination. The equality assertion follows from (13) and the cycle values. After choosing the library, the procedure only needs the critical vertices of minimum directed forests on the indicated domains and their terminal components. Ordinary critical counts without their locations do not specify the test.

There is a converse obstruction for a **vertex-minimal strict failure** with a strictly failing law. It is strong and the law has full support, by restricting to a terminal component or to the support. From every proper strongly connected \(R\), some \(B_i(R)\), \(1\le i<q\), has **all** its terminal components of mass greater than \(w(R)\). Otherwise selecting one of mass at most \(w(R)\) at each stage gives \(q c(w)\le q w(R)+q(W-w(R))\) by (11) and internal minimality. If a ball is all of \(V\), its sole terminal component already has greater mass. Consequently from any singleton there is a sequence of strictly increasing masses of strongly connected regions ending in \(V\), each next region terminal in a ball of radius less than \(q\) about the previous one. The first step cannot reach \(V\), since a predecessor of the singleton is at distance at least \(q\). The regions need not be nested. This is a necessary condition, with no claim that mass growth cannot occur.

### Proposition 4.2. Prime examples separating the tests

For every \(q\) there is a strong primitive \(q\)-free graph with no nontrivial proper module and \(v_q=1\) certified by the terminal-component test. It fails the circular-nerve deficit inequality of Pillar 5, its 1-Leray and strict packing tests, and the cyclic-layer and representative hypotheses of Pillar 14, Theorems 8–9.

**Construction.** Start with \(C_g[H_i]\), indices modulo \(g\), where \(H_i=T_{d_i}\), \(d_0=3\) and every other \(d_i=2\). Choose \(a_i=0,\ b_i=1\) in local coordinates. Add one vertex \(t_i\) per block with sole incoming arc \(a_i\to t_i\) and with successors
\[
                    \{b_i\}\cup H_{i+1}\cup H_{i+2}.
\]
There are no other changes.

**Proof.** The graph is strong. The core has cycles of lengths \(g\) and \(g+1\) by inserting one internal step on a lap, so the period is one. Give \(t_i\) index \(i\). Each step of advance two requires its own preceding step of advance zero. Thus a cycle of positive total advance has length at least \(g\). A cycle of zero advance using \(t_i\) needs the two new arrows and a path from \(b_i\) to \(a_i\) of length at least \(q\). The internal graphs are \(q\)-free as well.

For \(0\le j<q\), \(B_j(H_i)\) consists of blocks \(i\) through \(i+j\) and extra vertices \(t_i,\ldots,t_{i+j-1}\). This follows by induction using the sole entrances. Its last full block is terminal. Theorem 4 applies with the original blocks as regions. They can even be supplemented by two overlapping chordless \(g\)-cycles in \(H_0\), on local labels \(\{s+3j\bmod(3q+1):0\le j\le q\}\) for \(s=0,3\). Their successive gaps are threes and one, with any two consecutive gaps summing to more than three. Starting at either cycle, choose itself at radius zero and the same last blocks at positive radii, since the entire next block is reached in one step.

Give each \(H_i\) mass \(1/g\) uniformly and each \(t_i\) zero. The core scores and core dual scores are one. Extra rows score at least \(2q/g>1\) and extra columns receive \(q/(g|H_i|)<1\). Thus this law on both sides witnesses \(v_q=1\). It has zero coordinates as required by the rigidity theorem.

To see primality, a module means that every outside vertex has constant incidence in both directions to the set. First \(T_d\) for \(d\ge2\) is prime. In a module with at least two points take a shortest cyclic gap \(u,u+s\), \(s\le n/2\). If \(s>1\), the outside point \(u+1\) distinguishes the two tails. For consecutive members \(u,u+1\), their target \(u+d+1\) is forced in, and then \(u+2\) distinguishes \(u+1,u+d+1\) and is forced in. Iterate. Hence a module meeting \(H_i\) twice contains it all. It must contain \(t_i\) by its unique entrance. All of \(H_{i+2}\) distinguishes \(t_i\) from \(H_i\), then \(H_{i+1}\) is forced in by its arrows into \(H_{i+2}\) and none into \(H_i\). Iteration gives the graph. If at most one point \(u\) is used in each \(H_i\), it cannot coexist with a point outside \(H_i\cup\{t_i\}\), since that point hits all or none of \(H_i\) while \(u\) hits a nonempty proper subset of \(H_i-\{u\}\). It cannot coexist with \(t_i\), which hits at most one of those points. Distinct extra vertices are distinguished by their entrances. This proves primality.

For the comparisons, the core indegrees \(d_i+|H_{i-1}|\) are unequal. Move a sufficiently small positive mass \(\epsilon\) between core vertices from smaller to larger core indegree. At the original law every core deficit \(1-qw(O(v))\) equals \(w_v>0\) and every extra deficit is negative. Keeping those signs, the sum of positive parts falls from one by \(q\epsilon\) times the indegree difference. This contradicts the necessary deficit inequality of Pillar 5, Theorem 4.1. Also no set of rows \(S\) has \(|S|>q\max_z|S\cap I^-(z)|\), with \(I^-(z)\) the predecessors. Such a set would give a uniform dual on \(S\) of value at most one. Pairing with the displayed primal excludes every extra row from \(S\) and forces equality in every core column. Invertibility on the core gives its unique, nonuniform block dual, impossible. This excludes the 1-Leray and Helly-perfect hypotheses and the sufficient weighted test of Pillar 5, Theorem 3.2, all of which yield such a set.

The period excludes any nontrivial cyclic grading. For every arc the two endpoint rows share a head. For internal arcs use the next block, and for a complete join use an internal successor of its head. For the entrance and the exit to \(b_i\) use the next block, and for either other exit use an internal successor. In the representative theorem of Pillar 14, representatives in consecutive phases have disjoint target sets. Thus a representative cannot hit a representative in the next phase. Since there are no sinks, every phase needs path allowance at least one. With \(h\) phases this forces \(h+\sum b_i\ge2h>q\) under the other bound \(q\le2h-1\), a contradiction. \(\square\)

This comparison concerns the stated sufficient tests. The example also admits a direct dual proof, as it should. Its prime structure rules out treating the displayed regions as a lexicographic decomposition of the full graph.

## 5. Newton polygons at all primes

For an integral operator \(T\) write \(f_T(z)=\det(I-zT)\). The lower hull of \((j,v_p([z^j]f_T))\), omitting zero coefficients, has slopes equal to the valuations of the nonzero eigenvalues with multiplicities. Indeed in \(\prod(1-\lambda_i z)\) the coefficient valuation is at least the sum of the \(j\) smallest valuations, with equality at the end of each group of ties by uniqueness of the least term. Record missing degree as eigenvalues of valuation \(+\infty\). We normalize \(v_p(p)=1\).

A nonzero scalar such as \(\det M\) has a valuation. Its polygon as a constant polynomial is a single point. We give both \(f_A,f_M\) by slopes and \(v_p(\det M)\) by their sum for \(M\). If the intended pencil is \(\det(I+qzA)\), simply add \(v_p(q)\) to every finite slope for \(A\). For composite \(q\) the completion is \(\prod_{p\mid q}\mathbb Z_p\) by the Chinese remainder theorem. The order \(\min_{p\mid q}\lfloor v_p(\cdot)/v_p(q)\rfloor\) measures congruences, but need not be additive on products. We retain the individual polygons.

### Theorem 5. Interval and cycle slopes

Put \(n=qd+1=mp^h\), \(p\nmid m\), \(b=v_p(q-1)\), \(S_j(X)=1+\cdots+X^{j-1}\), \(F=S_q-q\), and
\[
       \phi_a=(p-1)p^{a-1},\qquad e_a=1/\phi_a\quad(a\ge1).
\]
For \(T_d\) the slopes for \(A\) are \(n-1\) zeros and \(v_p(d)\). For \(M\) start with one slope \(h\) and complete the list as follows, filling all unused positions by zeros.

* If \(p\mid q\), every slope is zero.
* If \(b>0\), put \(u=\gcd(m,q-1)\). Add \(u-1\) copies of \(b\). For \(1\le a\le h\) with \(a\le b\) add \(u\phi_a\) copies of \(b\). For \(b<a\le h\) add \((u-1)\phi_a\) copies of \(e_{a-b}\) and \(\phi_a\) copies of \(e_{a-b}-e_a\).
* If \(p\nmid q(q-1)\), form the positive \(p\)-orders \(c_1,\ldots,c_l\) of the Smith factors of multiplication by \(S_m\) on \(\mathbb Z[X]/F\). Add them, and for each \(1\le a\le h\) add \((l+1)\phi_a\) copies of \(e_a\). This is an integer formula of size \(q-1\), or size \(m-1\) using multiplication by \(F\) modulo \(S_m\). Concretely the Smith orders are successive differences of the valuations of the gcds of minors of orders \(0,1,\ldots\), starting with gcd one.

In each case the sum of the marked list is exactly \(v_p(\det M)\). This determines the local factors of the absolute determinant of Pillar 14, (30), without evaluating its complex roots.

**Proof.** Parametrize the Fourier modes by \(\xi^n=1\), with the one-step shift acting by \(\xi^{-q}\). Its \(d\)-th power acts by \(\xi\). The constant mode gives \(d,n\). For \(\xi\ne1\) the two eigenvalues are
\[
                      -1/S_q(\xi),\qquad F(\xi)/S_q(\xi).
 \tag{16}
\]
The product of \(S_q(\xi)\) over nontrivial modes is one by permutation under the \(q\)-th power. Each is an algebraic integer, hence a unit at every prime. This proves the adjacency assertion and handles \(p\mid q\).

Work in an algebraic closure of \(\mathbb Q_p\). Write \(\xi=\tau\zeta\) with \(\tau^m=1\) and \(\zeta\) of order \(p^a\), \(0\le a\le h\). The tame roots reduce distinctly, since \(X^m-1\) is separable modulo \(p\). A nontrivial wild root reduces to one, and \(v_p(1-\zeta)=e_a\). Indeed the primitive powers have equal order of difference from one by the geometric sum, and the product of their differences at one is \(\Phi_{p^a}(1)=p\).

If \(b>0\), use
\[
 (\xi-1)F(\xi)=\xi(\xi^{q-1}-1)-(q-1)(\xi-1).
 \tag{17}
\]
Only \(\tau^{q-1}=1\) can contribute, by reduction and distinctness. There are \(u\) such roots. For \(a\le b\) and \(\xi\ne1\) we have \(F(\xi)=1-q\). For \(a>b\) the first term on the right has valuation \(e_{a-b}\), the second \(b+[\tau=1]e_a\). The first is smaller except for a possible tie with \(p=2,b=1,a=2,\tau\ne1\). Then \(\xi^{q-1}=-1\), and the numerator is \(-(q+1)\xi+(q-1)\) of valuation one. Subtracting \(v_p(\xi-1)\) gives the asserted slopes.

In the remaining case \(p\) is odd. All roots of \(F\) in the tame residue set are simple. At one the derivative is \(\binom q2\), a unit. Elsewhere a repeated root would also annihilate the derivative of \(X^q-1-q(X-1)\), forcing \(X^{q-1}=1\) and then \(X=1\). For a tame root whose residue is a zero of \(F\), \(F(\tau)\) has valuation at least one or is zero. Indeed a nonzero polynomial value with integral coefficients on these roots lies in an unramified extension, obtained by lifting the distinct roots of \(X^m-1\) from a finite residue field. For \(a\ge1\) Taylor expansion therefore gives exactly \(e_a<1\) at \(\tau\zeta\). All other residue classes give units.

For tame \(\tau\ne1\), multiplication by \(F\) modulo \(S_m\) diagonalizes integrally after unramified extension, since the Vandermonde determinant is a unit. Its positive elementary divisor orders are exactly the positive \(v_p(F(\tau))\). None is infinite by (16) and invertibility of \(M\). The two stated presentations have the same cokernel \(\mathbb Z[X]/(F,S_m)\), so discarding units gives the same positive orders. There is one additional wild family above \(\tau=1\). This proves the list. \(\square\)

**Cycle form.** On \(C_g\) the adjacency slopes are all zero. The marked determinant is \(1-(-q)^g\). If \(p\nmid g\), there are \(g-1\) zeros and \(v_p(1-(-q)^g)\), because distinct reduced roots allow at most one nonunit \(1+q\xi\). If \(h=v_p(g)>0\), take \(h\) once, then \(\phi_a\) copies of \(e_a\) for each \(1\le a\le h\), filling with zeros. The only replacement is \(p=2,\ a=h=1\), where that one copy becomes \(v_2(q-1)\). Indeed only lifts of residue one matter and \(1+q\zeta=g+q(\zeta-1)\). The unique tie uses \(\zeta=-1\).


### 5.1. Computing every slope after substitution

For either operator \(T=A,M\), put \(c=1,q\) respectively and
\[
 f_i=\det(I-zT_i),\qquad h_i=\mathbf1^\top\operatorname{adj}(I-zT_i)\mathbf1,
 \qquad U=\operatorname{diag}(f_i)-cz\,\operatorname{diag}(h_i)A_B .
\]
For the substituted graph the two data passed to the next level are exactly
\[
 f=\det U,\qquad h=\mathbf1^\top\operatorname{adj}(U)(h_i)_i .
 \tag{18}
\]
In particular for every \(p\) use the coefficient orders of
\[
 f=\sum_{S\subseteq V(B)}(-cz)^{|S|}\det A_B[S]\,
                   \prod_{i\in S}h_i\prod_{i\notin S}f_i.
 \tag{19}
\]
Starting at \((0,0)\), from a hull point \((a,b')\) take the minimum of
\((v_p([z^j]f)-b')/(j-a)\) over \(j>a\) with nonzero coefficient, repeated up to the farthest minimizing \(j\). Continue there, recording missing degree as before. Equations (18)–(19) and this rule are a finite all-prime slope formula for arbitrary irregular children. The sums are taken **before** valuations.

Indeed the off-block perturbation factors through block totals. Applying the determinant lemma over \(\mathbb Q(z)\) gives \(\prod f_i\) times \(\det(I-cz\operatorname{diag}(h_i/f_i)A_B)\). For the resolvent applied to ones the block totals \(b_i\) satisfy \(Ub=(h_i)_i\). Cramer's rule gives (18), and polynomial identity removes all apparent poles. Row expansion gives (19). Child polygons alone would lose required data. For instance a two-vertex empty graph and a single directed edge both have \(f_A=1\), but \(h_A=2,2+z\) respectively. Inserting either at one vertex of \(C_g\) with singleton others gives \(1-z^g h_A\), even of different degree.

If child \(i\) has constant outdegree \(r_i\) and size \(s_i\), take the union of child lists deleting one \(r_i\) eigenvalue each and append the slopes of
\[
              Q=\operatorname{diag}(r_i)+A_B\operatorname{diag}(s_i).
\]
For the marked operation delete \(1+qr_i\) instead and use \(I+qQ\). This follows from the invariant space of block constants, since on the quotient all cross terms vanish. For equal degrees and \(s_i=s=1+qr_i\) the marked quotient is \(sM_B\). Add \(v_p(s)\) to each marked base slope and keep the indicated child remainders. In particular the marked determinant is \(\det M_B\prod_i\det M_i\) in this case. This law iterates without assuming diagonalizability.

## 6. Digits, trees and power orbits

### 6.1. The resolvent at every precision

Let \(p\mid q\), \(c=v_p(q)\), and \(\nu(u)\) denote the minimum coordinate valuation, also for matrices, with \(\nu(0)=+\infty\). Both \(M\) and \(G\) are isometries of the sup norm since they and their inverses preserve the integral lattice. In particular their operator norms are one. For \(k\ge1\),
\[
 S^{(k)}=\sum_{j=0}^{k-1}(-q)^j A^j,\qquad
 G=S^{(k)}+(-q)^k A^k G,\qquad \nu(G-S^{(k)})=kc+\nu(A^k).
 \tag{20}
\]
Right multiplication by \(G\) is an isometry on rows as well. The infinite series converges unconditionally. Over the reals it terminates for a DAG, whereas a cycle supplies nonzero powers at arbitrarily large lengths and prevents convergence. At another prime \(p\nmid q\) the matrix series converges precisely when \(A\bmod p\) is nilpotent. Necessity follows by reducing the terms, and sufficiency by powering a matrix divisible by \(p\).

Here is a single digit algorithm for entries, both marginals and the partition sum. In the four cases use \(a_j\) from the corresponding row of the table.

| Quantity \(u\) | \(a_j\) | \(a_0\) |
|---|---|---|
| \(G_{iv}\) | \((A^j)_{iv}\) | \([i=v]\) |
| \(x_i\) | \((A^j\mathbf1)_i\) | \(1\) |
| \(y_i\) | \(((A^\top)^j\mathbf1)_i\) | \(1\) |
| \(Z\) | \(\mathbf1^\top A^j\mathbf1\) | \(n\) |

For every \(k\), \(u\equiv\sum_{j<k}(-q)^j a_j\bmod q^k\), in the localization at denominators coprime to \(q\). Starting at \(b_0=0\), set
\[
 d_j=(b_j+(-1)^j a_j)\bmod q\ \in[0,q-1],\qquad
 b_{j+1}=(b_j+(-1)^j a_j-d_j)/q .
 \tag{21}
\]
Telescoping gives the actual base-\(q\) digits \(d_j\). For \(p\mid q\) and any integral comparison \(u_0\), the exact \(p\)-order of \(u-u_0\) is the first order of a truncated difference strictly below \(kc\), increasing \(k\) until this happens. If needed decide zero and terminate by the numerator over \(\det M\). Equivalently, if the first nonzero term after subtraction is \((-q)^r a_r\) with \(v_p(a_r)<c\), the order is \(rc+v_p(a_r)\). Without that inequality one must allow carries. For example in the independent blowup of \(C_g\) by \(s\) points the diagonal defect is
\[
        G_{ii}-1=\frac{(-q)^g s^{g-1}}{1-(-qs)^g},
\]
because each lap of \(j\) steps returning to the given vertex has \(s^{j-1}\) lifts when \(g\mid j\). Its valuation can exceed \(gc\) arbitrarily.

In particular \(x_i,y_i\) are units, \(Z\equiv n\bmod q\), and the first corrections are \(-q\) times outdegree, indegree and arc count respectively, modulo \(q^2\). For a reachable distinct pair at distance \(r\), \(G_{iv}\equiv(-q)^r(A^r)_{iv}\bmod q^{r+1}\). With \(g_i\) the shortest return through \(i\),
\[
 G_{ii}\equiv 1\pmod{q^{q+1}},\qquad
 G_{ii}-1\equiv(-q)^{g_i}\#\{\text{facets of }\mathcal R_i(g_i)\}
                          \pmod{q^{g_i+1}}.
 \tag{22}
\]
Use exact equality \(G_{ii}=1\) if there is no return. These follow from (20) and the first-level order. On \(T_d\) the count in (22) is \(\binom{d+q-1}q\), while \(x=y=\mathbf1/n,\ Z=1\). On \(C_g\) the diagonal defect has exactly order \(gc\). Thus the universal exponent in (22) is sharp. A return's contribution to this walk inverse differs from its Euler contribution to the inverse **distance** matrix of Pillar 13.

### 6.2. What the tree represents

The rooted out-walk tree of a \(d\)-outregular graph has \(d\) children per node. It unfolds outgoing paths, without an incoming local bijection in general. For two distinct rays define distance \(p^{-cL}\) where \(L\) is their common prefix length. The common-prefix inequality proves ultrametricity. If \(d\ge2\), equip cylinders of depth \(L\) with mass \(d^{-L}\). The Hausdorff dimension is
\[
                           \frac{\log d}{c\log p}.
\]
The depth-\(L\) cover proves the upper bound. Every positive-diameter set lies in a cylinder of that same diameter by its maximal common prefix, so any cover has sum of diameter powers at that exponent at least one. Singletons have mass zero. For \(d=1\) the boundary is one ray.

One sector starting at \(\mathbb Z_p\) of the Bruhat–Tits tree of \(\mathrm{PGL}_2(\mathbb Q_p)\) consists of balls \(a+p^j\mathbb Z_p\) with edges to immediate subballs. Indeed take the lattice generated by \((p^j,0),(a,1)\). The index-\(p\) sublattices correspond to lines modulo \(p\). The \(p\) lifts with second coordinate a unit give the children \(a+bp^j\) at depth \(j+1\), and the remaining line gives the parent up to homothety (the outward edge at the root). Thus one can encode each step by a block of \(c\) digits without collisions exactly when \(d\le p^c\). This preserves the tree after sampling depths divisible by \(c\). The ray metric on the image lies between \(p^{-(c-1)}\) and one times the prefix metric, since the first unequal blocks may agree on up to \(c-1\) digits. For larger \(d\) use longer blocks with the corresponding change of scale. There is no distinguished digit labelling supplied by \(D\).

For integral vertex data \(f\), summing \((-q)^{|\gamma|} f(\mathrm{end}\,\gamma)\) over all finite nodes at a root \(i\) gives \((Gf)_i\) by (20). Any change confined to depths at least \(L\) changes this sum by at most \(p^{-cL}\), independently of branching, and a single unit change at depth \(L\) attains the bound for arbitrary node data. The iteration \(u\mapsto f-qAu\) is a contraction with this same per-level factor. The powers of \(M\) itself have different dynamics.

### Theorem 6. Exact orbit distances

The map \(s\mapsto M^s\) extends from integers to a continuous action of the additive group \(\mathbb Z_p\), by the convergent binomial series. For \(s\ne t\) put \(r=v_p(s-t)\). For every vector \(v\in\mathbb Q_p^n\),
\[
 \nu(M^s v-M^t v)=
 \begin{cases}
 \nu(qAv)+r & p\ne2\ \text{or }c\ge2,\\
 \nu(qAv) & p=2,\ c=1,\ r=0,\\
 \nu((M^2-I)v)+r-1 & p=2,\ c=1,\ r\ge1.
 \end{cases}
 \tag{23}
\]
The same holds for the matrix difference by taking all basis vectors. Thus (23) gives exact return periods modulo every prime power for integral vectors, by taking the smallest positive integer difference for which the right side reaches the requested exponent.

**Proof.** Binomial coefficients are continuous integral-valued functions on \(\mathbb Z_p\) by density of nonnegative integers. Uniform convergence and density give the group law and preserve isometry. For \(T=qA\), \(m=s-t\), factor
\[
 ((I+T)^m-I)v
     =m\left(I+\sum_{j\ge2}\binom{m-1}{j-1}\frac{T^{j-1}}{j}\right)Tv.
\]
When \((j-1)c>v_p(j)\) for every \(j\ge2\), the bracket is the identity modulo \(p\). This holds throughout the first line. For \(p=2,c=1\) and odd \(m\), factor \(Tv\) in the original expansion, leaving \(mI\) plus an even matrix. For even \(m\), \(M^2-I=2qA+q^2A^2\) is divisible by four, so use the first calculation with \(M^2\) and \(m/2\). \(\square\)

**A genuine extra dyadic delay.** When \(v_2(q)=1\) and there is an arc, \(\nu_2(M-I)=1\) and \(\nu_2(M^2-I)>2\) exactly when \(A^2=A\bmod2\). Take \(m>q\) and the group of order \(2^m-1\) with additive steps \(2^j,\ 0\le j<m\). Doubling permutes steps, proving idempotence in characteristic two. A sum of fewer than \(m\) steps cannot be zero modulo \(2^m-1\). Combine equal powers in pairs, carrying cyclically until a nonempty proper subset remains, whose ordinary sum is strictly between zero and \(2^m-1\). A sum of two distinct powers has exactly two ordered representations and is not a step. At that displacement the square defect has valuation three, giving the exact matrix order. This family shows why squaring must be retained in (23).


## 7. A simultaneous residue test for the weighted game

Pillar 3, Theorems 4–5 use vector denominators and positive representatives. Here we retain each entry and use a common modulus for an entire nonnegative matrix. This makes the finite relaxation decidable by sums alone and gives a precision at which it is exact.

### Theorem 7. Row and column constraints at finite precision

Perform the following test on a nonempty induced subgraph, using its own \(A,M\). Choose a positive integer \(L\) clearing the denominators of \(G\), for example \(|\det M|\) or its largest Smith factor. Set
\[
 R=LG,\qquad X=R\mathbf1,\quad Y=R^\top\mathbf1,\qquad
 r=L-\mathbf1^\top X,\qquad B=M-J.
\]
For a candidate to pass require \(X,Y>0\) and \(r>0\). These vector data can be found by the two systems \(MX=M^\top Y=L\mathbf1\), independently of the rest of the inverse. For \(k\ge1\), let \(P_k=rq^k\) and let \(C^{(k)}\) consist of least **nonnegative** representatives
\[
 C^{(k)}_{ij}=\big[X_iY_j+rL S^{(k)}_{ij}\big]_{P_k}.
 \tag{24}
\]
Require every entry of both vectors
\[
        LX-C^{(k)}\mathbf1,\qquad LY-(C^{(k)})^\top\mathbf1
 \tag{25}
\]
to be a nonnegative multiple of \(P_k\).

1. If every nonempty induced subgraph fails this test at some precision, weighted CH holds on the original graph. It suffices to check strongly connected induced subgraphs. A vertex-minimal strict failure passes at **all** precisions.
2. Subject to the vector requirements, (25) is equivalent to existence of a nonnegative integral matrix with residues (24) and margins \(LX,LY\). The feasible classes are nested in increasing precision.
3. As soon as
\[
        r q^k>L\max\{q\max_jY_j,\ r+\max_jY_j\},
 \tag{26}
\]
passing is equivalent to \(B\) invertible with \(B^{-1}\ge0\), and proves a strict violation on the tested graph. The transpose version of (26) also works. In particular \(q^k>qL^2\) suffices. Consequently all induced subgraphs satisfy weighted CH exactly when all of them fail the arithmetic test at this precision, with a separate choice of \(L,k\) per induced graph.

**Proof.** A strict failure has \(Bw>0\). In a vertex-minimal such graph \(B^{-1}\) exists and is entrywise nonnegative by the inverse sign lemma used in Pillar 3, §3.2 (the first, vertex-minimal step). Its hypotheses hold since deleting a zero coordinate preserves strictness on the remaining support. Equivalently a negative coordinate of a vector \(z\) with \(Bz\ge0\) would let \(w+t z\) reach that forbidden boundary. With \(H=B^{-1}\), \(\lambda=\mathbf1^\top H\mathbf1\), the rank-one inverse identity gives \(x=H\mathbf1/(1+\lambda)\), \(y=H^\top\mathbf1/(1+\lambda)\), \(Z=\lambda/(1+\lambda)\). Thus the required signs hold. Conversely if \(B^{-1}\ge0\), applying it to ones gives a positive strict witness. A minimal failure is strong by restriction to a terminal component.

For \(r>0\) the determinant lemma and rank-one inversion give
\[
          N:=rR+XY^\top=Lr B^{-1},\qquad
          N\mathbf1=LX,\quad N^\top\mathbf1=LY .
 \tag{27}
\]
In fact \(R-LS^{(k)}=(-q)^k A^kR\) is integrally divisible by \(q^k\). Thus \(N\) has exactly the prescribed residues. Nonnegativity implies (25). Conversely the two residual vectors divided by \(P_k\) have equal sums. Fill an integral matrix with these margins by putting the lesser remaining amount in the current row and column, advancing whenever a margin becomes zero. Add \(P_k\) times this matrix to \(C^{(k)}\). This constructs a nonnegative lift \(N'\). Higher precision imposes the previous congruences as well.

For any such lift,
\[
          MN'\equiv LrI+L\mathbf1 Y^\top\pmod{P_k}
\]
by (27). An entry in column \(j\) on the left lies between zero and \(qLY_j\), since \(M_{iu}\le q\). The right side lies between zero and \(L(r+Y_j)\). Under (26) equality follows entry by entry. Invertibility of \(M\) now gives \(N'=N\). For the transpose version use \(N'M\) and the row margins. The uniform threshold follows from \(1\le r<L\), \(\max Y_j\le L-r\). \(\square\)

This argument also supplies a purely digit-based implementation. For \(q^k>qL^2\), the only possible positive margin numerators below \(L\) are the least positive residues of \(LS^{(k)}\mathbf1\) and its transpose analogue modulo \(q^k\). Reject if their sums differ or reach \(L\). The required equations then follow from congruence since every resulting score lies between zero and \(qL<q^k\). The additional entry test remains necessary. For example on the bidirected complete graph of order \(s>2\), both equalizers are positive and \(Z=s/(1+q(s-1))<1\), yet \(B^{-1}=(J/(s-1)-I)/(q-1)\) has negative diagonal. This is an algebraic control **outside** the freeness hypothesis.

For a root \(i\), at every \(k\le g_i\) the diagonal test uses \(X_iY_i+rL\) in (24). At \(k=g_i+1\) it adds \(rL(-q)^{g_i}\) times the facet count from (22). Thus the first permitted return has an explicit role in a two-sided positivity obstruction. The test can be exponential in the order when all induced graphs are included. A passing subgraph at high precision proves failure there, which need not extend to extra rows of a larger graph. No size-independent precision bound for summaries follows.

## 8. Joint blindness and a refinement

### Theorem 8. Fixed real gaps at arbitrary precision

Fix \(q\) and any integer \(K\ge1\). There are pairs of strong \(q\)-free graphs of the same order having all of the following agreements.

* The optimal flag critical polynomials and the optimal ordinary first-return polynomials at **every** root agree. The complexes at the first permitted level are nonempty.
* Both equalizer vectors are strictly positive. They, \(Z\), every inverse diagonal, and \(\det M\) agree modulo \(q^K\). Even the first \(K\) coefficients of \(f_A\) and the rooted closed-walk counts through length \(K\) agree modulo \(q^K\).
* Their game values differ by at least \(q/[g(2g+1)]\), independently of \(K\).

A second pair has all these arithmetic agreements, the same optimal flag vector, and game values one and less than \(3/5\). In the second pair the first-return matching **does** distinguish the graphs. Neither statement can hold with the full labelled inverse in place of the summaries at precision \(q^2\).

**Proof.** Set \(T=q^{2K}\). First consider the two step sets \(1,\ldots,d\) with \(d=2T,T\) on \(n=2bT+1\), where \(b\ge q\). For \(1\le j\le K\) a closed walk has positive total advance \(tn\), \(1\le t<j\). Inclusion-exclusion for its \(j\) steps in \([1,d]\) gives a sum of terms
\[
           (-1)^a\binom ja \binom{tn-ad-1}{j-1}
 \tag{28}
\]
over \(a\) with \(tn-ad\ge j\). The upper argument is congruent to \(t-1\) modulo \(T\), where \(0\le t-1<j-1\). Thus the falling factorial numerator has a factor divisible by \(T\). For each \(p\mid q\) the closed count has valuation at least \(v_p(T)-v_p((j-1)!)\). The empty range at \(j=1\) gives zero. For the coefficients \(f_j\) use
\[
              j f_j=-\sum_{a=1}^j f_{j-a}\operatorname{tr}A^a .
\]
Since the coefficients are integers this gives \(v_p(f_j)\ge v_p(T)-v_p(j!)\). These bounds are at least \(Kv_p(q)\), using \(v_p(K!)=\sum_{l\ge1}\lfloor K/p^l\rfloor<K\). Evaluation at \(-q\) and (20) give the claims for \(\det M\) and the diagonal. For a regular graph of common in- and outdegree \(D\),
\[
        x=y=\mathbf1/(1+qD),\quad Z=n/(1+qD),\quad
        v_q=(1+qD)/n
 \tag{29}
\]
by uniform strategies. The degree difference \(T\) suffices for the congruences.

For the second pair take \(b=q\). The first graph is \(T_{2T}\), the other has girth \(2q+1\). Their game values are one and \((1+qT)/(1+2qT)<3/5\) since \(qT>2\). Both flags reduce to the rim by the span matching, valid whenever \(n>2d\). The return at \(g\) is nonempty only in the first.

For the first pair take \(b=g\) and form the directed Cartesian products
\[
                     C_g\ \square\ I(2gT+1,d).
 \tag{30}
\]
An arrow changes exactly one coordinate. The two kinds of steps commute as matrices, so by binomial expansion the rooted moments are convolutions of the factor moments with binomial weights. Terms making no interval step agree exactly, and all others in degree \(j\le K\) have the same divisibility bound as above for \((j-1)!\). The trace identity applied to the difference of the two coefficient sequences gives the \(j!\) bound as well. Explicitly subtract the two recurrences, using induction for the lower coefficient differences and the moment bound for the remaining terms. Degrees are \(1+d\) on \(gn\) vertices, giving the gap \(qT/(gn)\ge q/[g(2g+1)]\).

Both products are strong. A closed walk projects to closed walks in the two factors after erasing stationary steps. The interval girth exceeds \(g\), so every length-\(g\) return is the unique vertical lap and every first complex is a simplex. In a flag containing three vertices all edges change the same coordinate, since neighbors of one vertex changing different coordinates are nonadjacent. Collapse each horizontal slice onto its rim relative to vertices. The vertical slices already are polygons. The remaining connected graph has \(gn\) vertices and \(2gn\) edges, giving the exact polynomial \(1+(gn+1)t\) by a spanning tree. This proves all simultaneous assertions. Finally \(G\equiv I-qA\bmod q^2\) recovers every binary adjacency entry. \(\square\)

### 8.1. A second mechanism with a fixed base

The preceding proof grows the degrees of intervals. A different operation preserves the base game **exactly** while making entire blocks of the inverse agree to high precision. Replace every vertex of a base \(B\) by the transitive tournament \(U_s\) on \(s=q^K\) ordered points. Put \(N=I+qA_{U_s}\), \(u=N^{-1}\mathbf1,\ v=N^{-\top}\mathbf1\) and \(z=\mathbf1^\top u\). Back substitution gives
\[
 u_i=(1-q)^{s-i}\quad(1\le i\le s),\qquad
 v_i=u_{s+1-i},\qquad z=(1-(1-q)^s)/q\equiv0\pmod{q^K}.
\]
For the last step use \((1+q^a b)^q\equiv1\bmod q^{a+1}\) for \(a\ge1\) repeatedly. Direct multiplication gives
\[
 G_{B[U_s]}=I\otimes N^{-1}
       -q(I+qzA_B)^{-1}A_B\otimes uv^\top .
 \tag{31}
\]
The determinant is \(\det(I+qzA_B)\) by the determinant lemma. For any two loopless bases of equal order, all corresponding diagonal **blocks** agree modulo \(q^{K+2}\), since \(A_B\) has zero diagonal. The two marginals agree modulo \(q^{K+1}\) by summing (31), and the same holds for \(Z\) and the determinant. Their actual signs need not be positive. The sink in a transitive tournament gives value one, since its own row bounds the minimum and its point mass attains one. Pillar 15 then gives \(v_q(B[U_s])=v_q(B)\). Every flag fiber is a simplex, so the matching construction (2) leaves only the base contribution. Taking \(B=T_2,C_{2q+1}\) keeps the optimal flag polynomial \(1+t\) and the game gap \(q/(2q+1)\).

In particular real equality can be lost at every prescribed finite precision of the indicated summaries. The first pair of Theorem 8 also rules out repair by adding all the optimal first-level critical vectors. Full rational values with positive bilateral equalizers do determine the game, since the normalized strategies \(x/Z,y/Z\) give \(v_q=1/Z\). These different information requirements explain the compatibility with Theorem 7.

### 8.2. Even the entire polynomial can agree at fixed precision

For a comparison retaining all degrees of \(f_A\), take \(s=q^K\). Use independent sets of size \((g+1)s\) on a directed \(g\)-cycle and size \(gs\) on a directed \((g+1)\)-cycle. Both graphs have order \(g(g+1)s\) and are strong and \(q\)-free. For cycle length \(l\) and fiber size \(a\), the adjacency kills the within-fiber zero sums and induces \(aA_{C_l}\) on constants. Thus \(f_A=1-(az)^l\) and
\[
                  f_M=(1-z)^n-(qa z)^l(1-z)^{n-l}.
\]
Both polynomials agree coefficientwise across the pair modulo \(q^K\). So do the two marginals and \(Z\) by (29), and all diagonal inverses by the blowup calculation of §6.1. The game gap is exactly \(q/[g(g+1)]\). This variant exchanges the matching agreements of (30) for full polynomial congruence.

## 9. Verification and scope

The [standalone verifier](verify_astra_datg24.py) uses integer counting, modular arithmetic, fraction-free elimination and exact rational arithmetic. Run from the repository root with

~~~bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg24_directed_discrete_morse_and_nonarchimedean_allq/verify_astra_datg24.py
~~~

| Calculation | Independent finite checks |
|---|---|
| Discrete gradients | Topological sorts of reversed incidence graphs on 30 interval flags, 10 substitutions, 16 first returns and the subdivided projective plane. The mixed fibers include both disconnected and contractible cases. |
| Regular paths | On 20 intervals through degree five, expand the integral normal basis in actual walks and reconstruct every projected boundary, checking forbidden faces and unit pivots. |
| Closed \(d^1\) | Expand (8) and eliminate integer columns without using rotation orbits. For \(q=2,\ldots,5\) and \(d=q+1,q+2,q+3\) the nullities in successive rows are \((0,3,11),(0,4,19),(0,5,29),(0,6,41)\). |
| Weighted certificates | Six prime examples and six unequal-fiber tight substitutions, with additional overlapping regions. Check the balls, terminal components, primal and dual laws, module closures for the prime examples and the deficit perturbations. |
| Local polygons | Compute traces by cyclic convolution and Newton identities for 891 interval-prime pairs. Compare both lower hulls to the lists, including the dyadic tie. Compare 30 full substitution polynomial pairs with direct powers and with the regular quotient where applicable. |
| Resolvent and powers | On 18 graphs check (20)–(23) against rational inverses and integral powers. Four cyclic step sets exhibit the extra dyadic delay. |
| Residue lifting | Bidirected matrix controls at seven cutoffs give seven nonnegative inverses and 21 negative-diagonal exclusions. All 21 pass at a coarser precision. These controls exercise both outcomes outside the \(q\)-free class. |
| Blindness | Fourteen product matchings and all-root return counts, 26 pairs of regular graphs via cyclic walk recurrences, 24 inclusion-exclusion sweeps, ten direct block inverses and six independent blowups. |

The recorded Linux run exited with code zero in 6.38 seconds and reported 45,668 KiB peak RSS. It emitted no warnings and left no bytecode cache in the deliverable directory.

These computations check instances and implementation details. The proofs carry the unbounded quantifiers. The critical-region theorem needs a surviving family, and the arithmetic theorem needs exclusions on induced subgraphs. Neither provides these inputs on every \(q\)-free graph. The examples distinguish game **values** within that class, without exhibiting a violation of CH.

