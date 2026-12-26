# Directed representation stability and the weighted girth problem

**Directed Algebraic and Topological Graph Theory · Pillar 58 · All integer cutoffs \(q\ge 2\)**

## Abstract

Independent cloning gives an exact character polynomial from the first positive size. Its degree \(a\) gives the sharp stable range \(2a\) for padded irreducibles, while the generation degree can be \(a+1\). A finite rectangle of subset differentials determines every syzygy in several clone sizes. On the growing interval \(I(qd+1,d)\), an ordered injection acts on \(q\) consecutive blocks at once. The path chains are free through length \(q\). At length \(q+1\) their \(i\)-th syzygies first reach degree \(q+3+i\), and every later length has infinite projective dimension.

Three sufficient conditions for weighted Caccetta–Häggkvist use different information. One reads the leading homology characters of common-target skeletons. One retains the root and head incidences of ordered paths. The third compresses a score representation by paying the average of the \(q\) largest diagonal losses. Strong prime examples separate the first two tests in both directions. Reversal preserves even the full unmarked multicolour topological functors on a pair with values \(1\) and \(q/(q+1)\).

The proofs below are uniform in \(q\). The last section describes independent finite calculations and the remaining open questions.

## 0. Conventions and sources

A digraph \(D\) is finite, simple and loopless. Write \(V=[n]\) up to relabelling, \(O(i)\) for successors, \(I(j)\) for predecessors and \(A_{ij}=[j\in O(i)]\). Assume \(n>0\) for games. Membership in \(\mathrm{QFree}(q)\) means there is no directed cycle of length at most \(q\). A shortest nonempty closed subwalk of any closed walk is a cycle, so there are no closed walks of those lengths either. In particular all graphs here are oriented. Set
\[
 M=1_V+qA,\qquad \Delta=\{w\ge0:\textstyle\sum w_i=1\},\qquad
 v_q(D)=\max_{w\in\Delta}\min_i(Mw)_i,\qquad
 P_D=\{p\ge0:M^\top p\le{\bf1}\},                                      \tag{1}
\]
where \(1_V\) is the identity matrix. A vector \(p\in L P_D\) of mass \(h>0\) gives \(v_q\le L/h\) by averaging the rows. A maximizing law exists by compactness. At equality its scores bind on the positive rows of \(p\), and it vanishes on columns of load less than \(L\). Every principal score matrix is invertible since its determinant is \(1\bmod q\). Every coordinate of its inverse applied to \({\bf1}\) is nonzero by the same argument on Cramer's numerators.

Testing the bound \(v_q\le1\) at the uniform law gives \(n\ge q\delta^++1\), the contrapositive of [LiteralAllQCH](../../../LeanCH/DATG/Core.lean#L318). The similarly named [soft-kernel predicate](../../../LeanCH/DATG/Core.lean#L401) has a different domain. The universal converse at each cutoff also holds. Given strict failure, approximate the law by positive rational masses \(m_i/N\) and scale until \(m_i+q\sum_{i\to j}m_j>N+q\) for every \(i\). Replace \(i\) by a circle of \(m_i\) vertices with steps \(1,\ldots,\lfloor(m_i-1)/q\rfloor\) and replace each base arc by a complete directed join. No short closed walk stays inside a child, by the step sum. One crossing children would project after erasing stays to a short closed walk. Yet every new outdegree exceeds \(N/q\). This proves the converse for the universal statements.

Write \(B[H_i]\) for this substitution with arbitrary nonempty children. Projection and restriction prove closure and reflection of \(q\)-freeness. Nested substitutions flatten because the first distinct child on a pair of branches decides its arc. These are the operations \(\mathcal O_q\). Put \(E_m\) for \(m\) independent vertices and \(D[\mathbf m]=D[E_{m_i}]\). For one common size the diagonal group permutes clone labels simultaneously. The product group acts separately in each cell.

We work over \(K=\mathbb Q\), equivalently here after scalar extension to a characteristic-zero field. We use the language of [Church, Ellenberg and Farb](https://arxiv.org/abs/1204.4533), [Sam and Snowden](https://arxiv.org/abs/1409.1670) and the shift sequence of [Gan](https://arxiv.org/abs/1602.08873). The path complex is that of [Grigor'yan, Lin, Muranov and Yau](https://arxiv.org/abs/1207.2834). Earlier inputs include the interval and marked-run calculations of [Pillar 1, §§2–5](../astra_datg1_glmy_path_homology_and_directed_hodge_allq/report.md), the interval magnitude groups of [Pillar 13, §2](../astra_datg13_directed_persistance_magnitude_homology_and_spectral_sequences_allq/report.md), [Pillar 15, §2](../astra_datg15_operadic_substitution_and_grand_allq_unification/report.md) on substitution and [Pillar 49, §§3–4](../astra_datg49_discrete_convex_analysis_murota_submodular_flows_allq/report.md) on integer score packings. We give the arguments needed here. In particular the uncoloured interval Betti calculation already appears in [Tang and Yau](https://arxiv.org/abs/2602.04140). The refinements concern the actions, transition maps, syzygies and weighted tests.

## 1. Configurations, marks and exact characters

### 1.1. Three configuration spaces

For a set of \(k\) particle labels, injections into \(V\) form the discrete ordered configuration space. Requiring the induced graph to be \(q\)-free changes nothing. Requiring acyclicity in every length gives a hereditary subspace. Both admit restriction along injections of particle labels, hence are co-FI spaces with an \(S_k\)-action. The two conditions agree through \(k=q\) and can differ first at \(q+1\), on the directed rim of that size. A walk of \(k\) edges is a word \(x_0\ldots x_k\) with every consecutive arc present. A simple path requires distinct letters, automatic through \(k=q\). Deleting a middle entry may destroy a walk. Ordered paths alone have no general restriction along all ordered injections. Flags, requiring all forward arcs, do.

Realize each arc by an interval directed from zero to one. Define \(\mathrm{Conf}^{\rm dir}_k(D)\subset |D|^k\) by pairwise unequal coordinates, with directed paths the collision-free motions whose coordinates follow the directed intervals, allowing waits and concatenation. Particle permutations and forgetting coordinates preserve these motions. A finite cubical subspace \(C_k(D)\) consists of products of vertices and open edges with pairwise disjoint closures, together with their faces. It has the product boundary, with signs determined by the preceding edge factors. We use ordinary homology of the underlying spaces for Betti numbers. No equivalence between these two models on an unsubdivided graph is assumed.

**FI** has finite sets and injections, **OI** finite linearly ordered sets and increasing injections. A module is a covariant functor to vector spaces. In the clone variables all spaces above are covariant for injections. For instance a fixed discrete word pattern with \(b_i\) distinct vertices over \(i\) has character \(\prod_i(X_{i,1})_{\underline{b_i}}\) when its distinct positions are distinguished. Here \(X_{i,l}\) counts \(l\)-cycles in cell \(i\), and the underline denotes falling factorials. Sum over base words and equality patterns if repetitions are allowed. For cubical chains use the same rule for all endpoint positions with the required distinctness. With particle labels fixed, a clone permutation fixes a cell precisely by fixing those positions. A particle permutation additionally contributes the sign for permuting its edge factors. These descriptions give finite direct sums of injection modules for fixed word lengths and for each chain group of \(C_k\). They extend to OI by restriction.

### 1.2. The three homologies

Directed flag chains have the flags as basis and alternating deletion as boundary. In an orientation each flag support has a unique order. For GLMY take the regular word space modulo adjacent repetitions, use alternating deletion and set \(\partial_0=0\). The two faces of an adjacent repeat cancel modulo repeats, so the quotient differential squares to zero. With \(A_p\) the span of allowed \(p\)-edge walks, put
\[
 \Omega_p=A_p\cap\partial^{-1}A_{p-1}
          =\ker(\partial_{\rm bad}:A_p\longrightarrow
                    \text{span of forbidden regular faces}).              \tag{2}
\]
Use \(\Omega_0=A_0\). A single deletion in an allowed word cannot create a stutter, since this would require opposite arcs. The strict Dowker nerve has nonempty faces the sets of tails with a common successor. We use ordinary homology unless a tilde is present. An empty realization has zero ordinary homology. The complex with just the empty face has reduced homology \(K\) in degree \(-1\).

For flags or paths mark any subword of a base word, keeping its order and repetitions. For each fixed marked word \(u\) form the vector space on these decorations, deleting only unmarked letters with their original signs. For paths impose (2) using the decorated forbidden faces. Denote the resulting complex by \(B_u\). For flags all faces are legal. Marks are compulsory, so a word of one marked letter has zero differential. The empty mark gives the ordinary base complex. Define
\[
 b_{p,u}=\dim H_p(B_u),\qquad c_{p,u}=\dim (B_u)_p,\qquad
 U_i=\ker(K^{m_i}\xrightarrow{\sum} K),\qquad
 a_i(u)=\#\{\text{occurrences of }i\text{ in }u\}.                        \tag{3}
\]
All coefficients use base sizes only, through word length \(p+2\) for \(b\) and \(p+1\) for \(c\).

### Theorem 1. A character formula for substitution

At every positive size, for flags and paths the homology and chain characters respectively are
\[
 \chi_p(\boldsymbol\sigma)=
  \sum_u b_{p,u}\prod_i(X_{i,1}-1)^{a_i(u)},\qquad
 \chi^{\rm ch}_p(\boldsymbol\sigma)=
  \sum_u c_{p,u}\prod_i(X_{i,1}-1)^{a_i(u)}.                             \tag{4}
\]
The corresponding modules at that size are sums of \(\bigotimes_i U_i^{\otimes a_i(u)}\) with the indicated multiplicities. For flags a nonempty face \(u\) contributes \(b_{p,u}=\widetilde\beta_{p-|u|}(\operatorname{lk}u)\). Strict Dowker homology is the trivial clone representation on the base homology.

For general substitution and a product of child automorphism groups, keep the degree variable \(z\) in edge grading. In the series in (4) replace **each occurrence** of \(X_{i,1}-1\) by
\[
 R_i(z)=\sum_{j\ge0} z^j\,\mathrm{tr}(g_i\mid H_j(H_i))-1                \tag{5}
\]
using the corresponding homology, or the chain series for chains. For the Dowker nerve of a general substitution take a face precisely when some nonempty child \(j\) receives from every other occupied index and its own slice is empty or a face of its internal strict nerve. The alternating boundary of this list gives the complete character by the trace rule below.

**Proof.** Split each singleton colour space into the uniform mass-one line and its augmentation kernel. A deletion contracts the colour by sum. Thus contrasts cannot be erased. In the target split all surviving colours the same way. A forbidden face has a definite surviving marked word, and its equations are exactly those of the corresponding \(B_u\), independently for each contrast tensor coordinate. For flags the remaining differential is the augmented link differential shifted by \(|u|\), after moving the marked positions to the front with the permutation sign. This gives (4). For the nerve, projection takes a face to its set of indices, and any section is simplicial. The union of a face and its projected section is a face with the same witness cell. The two maps are contiguous, hence homotopic by affine interpolation on each simplex. Projection commutes with clone maps.

For (5), split a word into maximal runs in each child. For flags the index word is a flag, since returning to an index would force opposite arcs. For paths it is a walk. A forbidden face internal to a run arises only by an internal deletion. Erasing an intervening singleton between equal indices would require a digon. Thus the internal equations impose the child chain conditions separately, with other positions held fixed. Split singleton runs as before. The marked run complex has the augmentation kernel in singleton degree and all positive child degrees. Its homology is the reduced child homology, by splitting off the uniform line. An illegal external transition can arise only on erasing an unmarked singleton. Its row fixes all surviving runs and the place of the illegal transition, giving exactly the external forbidden equation. Endpoint deletions in a longer run preserve the external transitions, and a two-letter boundary is in the augmentation kernel.

Consequently the decorated base differential and the internal differentials are tensor differentials. Explicitly give a run of \(j+1\) letters one base degree and \(j\) additional degrees, and commute each additional degree past subsequent base letters with sign \(-1\) per crossing. This changes the original deletion signs into the tensor signs, with the common shift from vertex to edge grading understood. Equivalently one can leave the runs in place and use the number of preceding letters for each sign. The extra degree of a mark is \(j\). Splitting each finite-dimensional chain group into boundaries, homology representatives and a complement mapping isomorphically onto boundaries proves the tensor homology rule. Splittings can be averaged over the finite acting groups. Only finitely many terms occur at each degree. This proves (5) and also shows why multiplying ordinary Betti series of the children without the decorated base would lose information.

A Dowker witness in cell \(j\) requires exactly the stated incidences. For a commuting automorphism the homology trace is chain trace minus the two adjacent boundary-image traces, by additivity on invariant subspaces. For (2) this can also be computed directly as
\[
 \mathrm{tr}\,H_p=\mathrm{tr}\,A_p-\mathrm{tr}\,\mathrm{im}\partial_p
 -\mathrm{tr}\,\mathrm{im}\partial_{p+1}
 +\mathrm{tr}\,\mathrm{im}\partial_{{\rm bad},p+1},                       \tag{6}
\]
where full boundaries act on allowed words. Indeed projecting the full image onto bad rows has kernel the image of \(\Omega\). This gives a finite trace formula even without a splitting. \(\square\)

The uniform lines in this proof are equivariant at a fixed size. They are generally incompatible with injections. Also \(\operatorname{Hom}_K(\Omega_p,K)\) with pullbacks is canonically **co-FI**. Its character is the same since permutations are conjugate to their inverses. The covariant module obtained by dualizing again is \(\Omega_p\). If covariant maps on the dual spaces themselves are desired, transport the chain maps by the restricted word dot products, nondegenerate over \(\mathbb Q\). This choice has the chain degrees below. It does not turn pullback into a covariant operation.


## 2. Irreducibles, stability and minimal presentations

For a partition \(\nu\) write \(p_\nu=\prod p_{\nu_j}\), \(z_\nu=\prod_l l^{X_l}X_l!\). Use one alphabet per cell. The exact Frobenius characteristic and the multiplicity of \(\boxtimes_i[\lambda_i]\) are respectively
\[
 \sum_{\nu_i\vdash m_i} \chi(\boldsymbol\nu)
                 \prod_i \frac{p_{\nu_i}^{(i)}}{z_{\nu_i}},
 \qquad
 \sum_{\nu_i\vdash m_i} \chi(\boldsymbol\nu)
                 \prod_i \frac{\chi^{\lambda_i}(\nu_i)}{z_{\nu_i}}.       \tag{7}
\]
For the diagonal use one partition and set all cycle variables equal. These sums, with (3)–(6), compute all multiplicities, including unstable sizes.

Here are elementary details of the character calculus used in the proof. Counting cyclic arrangements gives \(m!/z_\nu\) permutations of type \(\nu\). Averaging the action on linear maps between two representations projects onto intertwining maps, giving the character inner product. Averaging complements gives semisimplicity over \(\mathbb C\), and an endomorphism of an irreducible is scalar by taking an eigenspace. For a partition \(\lambda\) of length at most \(l\), pad by zeros, put \(\rho=(l-1,\ldots,0)\) and \(\Delta(x)=\det(x_i^{l-j})\). Then
\[
 \chi^\lambda(\nu)=[x^{\lambda+\rho}]\Delta(x)\prod_{r\in\nu}\sum_i x_i^r .
                                                                            \tag{8}
\]
Indeed each coefficient before multiplication by the determinant counts fixed colourings with specified class sizes, so (8) is a virtual character. The inner product of two such formulas extracts the corresponding alternant coefficients of
\(\Delta(x)\Delta(y)\prod_{i,j}(1-x_i y_j)^{-1}\), by expanding the exponential \(\exp(\sum_{r\ge1}p_r(x)p_r(y)/r)\). This product equals \(\det((1-x_i y_j)^{-1})\). To see this, clear denominators. The numerator alternates in both alphabets and has degree at most \(l-1\) in each individual variable. The constant times the two Vandermondes is fixed by the lowest alternating term, from the distinct powers \(0,\ldots,l-1\) in the geometric expansions. Expanding the same determinant by distinct powers gives one pair of alternants per partition. The virtual characters therefore have identity Gram matrix. At the identity the coefficient is positive, since multiplying an alternant by \(p_1\) adds one box in all possible ways, with equal exponents cancelling. Thus these are irreducible characters, and counting conjugacy classes shows completeness. This also proves the single-box rule used below. All the character identities are rational.

The subgroup version of substitution must specify which group acts. If \(b\) identical packs of \(h\) labels may be permuted, let \(W\) be an outer \(S_b\)-module and \(U\) an inner \(S_h\)-module. For \(W\otimes U^{\otimes b}\) with place permutations, induction from \(S_h\wr S_b\) to \(S_{hb}\) gives
\[
 \mathrm{ch}\,\mathrm{Ind}(W\otimes U^{\otimes b})
                         =\mathrm{ch}(W)[\mathrm{ch}(U)].                 \tag{9}
\]
An outer \(l\)-cycle takes the trace of the product of its inner permutations on \(U\), by contracting tensor basis indices along the cycle. Its label cycles have lengths \(lj\) for product cycles of length \(j\). The product is uniform under independent uniform inner permutations. Averaging \(\chi(g)p_{\mathrm{type}(g)}\) over the subgroup computes the induced characteristic, since the induced trace sums over fixed cosets. This gives the replacement \(p_l\mapsto \mathrm{ch}(U)(p_l,p_{2l},\ldots)\). A homogeneous inner degree \(e\) contributes \(z^{le}(-1)^{(l-1)e}\) for graded place permutations. For example the \(0,1\) occupations of \(E_b[E_h]\) with a unit cap use the subset module inside and the trivial outer character. For general directed substitutions only actual automorphisms of the decorated base permute packs. Formula (5) is the product-group law, and (9) is the wreath law wherever those symmetries exist. Restricting to the diagonal on equal sizes multiplies traces on one permutation, the internal tensor product of characters.

### Theorem 2. Two onsets and an exact finite rectangle

Take any of the three homology functors, or flag chains or \(\Omega_k\), in degree \(k\). For positive sizes write \(a=\max |u|\), \(a_i=\max a_i(u)\) over nonzero coefficients in (4). Give a nonzero constant degree zero and treat the zero functor separately. These are exactly the diagonal and individual character degrees. The polynomial is valid from size one. Stability of **all padded irreducible multiplicities**, requiring every eventual label \((m-|\lambda|,\lambda)\) to exist, begins exactly at
\[
 m_0=\max(1,2a),\qquad m_{0,i}=\max(1,2a_i).                              \tag{10}
\]
For the product this is the least positive rectangle. The degrees are at most \(k+1\) in total, at most one per cell for flags and at most \(1+\lfloor k/(q+1)\rfloor\) per cell for paths. For \(\Omega_k\) a walk of length \(k\) suffices for total degree \(k+1\). A rim of length \(q+1\) realizes the individual walk bound. A transitive flag on \(k+1\) independent cells realizes the total bound even for both homologies, by the all-marked word and absence of longer walks.

Use the actual induced graph when cells are empty. For a module \(F\), order the disjoint union of the label sets and define
\[
 K_j(F)_{\mathbf m}=\bigoplus_{|S|=j} F(\mathbf m\setminus S)\otimes\det K^S,
 \qquad d=\sum_{x\in S}(-1)^{\operatorname{pos}_S(x)-1}
                   F(\text{restore }x),\quad Q_j=H_j(K).                 \tag{11}
\]
Positions start at one and the determinant basis omits the restored point. Put \(t_j=\max\{|\mathbf m|:Q_j(\mathbf m)\ne0\}\) with empty maximum \(-\infty\). Generation, relation and presentation degrees are \(t_0,t_1,\max(t_0,t_1)\). We use \(\mathrm{reg}=\sup_{j\ge0}(t_j-j)\), including generators. If regularity excludes \(j=0\), use the same formula with only \(j>0\).

For the diagonal put \(b=a\). For the product take \(b_i\) the maximum individual degree with cell \(i\) present over all induced subgraphs on subsets of cells containing \(i\), with zero used for vanishing terms. Alternatively use the stated upper bounds. Let
\[
 B=\prod_i[0,b_i+1]_{\mathbb Z},\qquad
 c_i=\min(m_i,b_i+1),\qquad e=|\mathbf m|-|\mathbf c|.
 \quad Q_j(\mathbf m)\simeq Q_{j-e}(\mathbf c)                            \tag{12}
\]
as spaces, where negative homology vanishes. Thus the exact answer, involving only finite base-dependent matrices, is
\[
 \begin{split}
 t_j&=\max_{\substack{\mathbf c\in B,\ 0\le l\le j,\ Q_l(\mathbf c)\ne0\\
              l=j\ \text{or some }c_i=b_i+1}}
                      (|\mathbf c|+j-l),\\
 \mathrm{reg}&=\max_{\mathbf c\in B,\ Q_l(\mathbf c)\ne0}(|\mathbf c|-l).
 \end{split}                                                             \tag{13}
\]
Each nonvanishing test subtracts the ranks of the adjacent differentials in (11) from its term dimension. In one variable \(\mathrm{reg}=t_0\le a+1,\ t_1\le t_0+1\), and \(t_j=t_1+j-1\) for \(j\ge1\), with the usual convention for an absent tail. The formulas apply unchanged on restriction to OI or \(\mathrm{OI}^r\). Empty-cell choices matter to these numbers.

**Proof.** The highest monomials of each total degree in (4) have positive leading coefficients at the maximum. With the other sizes sufficiently large there is no cancellation at the individual maximum either. A repeated cell costs at least \(q+1\) steps between occurrences. Marking every letter kills the entire differential out of that decorated chain. This proves the degree assertions.

Expand a polynomial in \(X_1\) in falling factorials. The \(s\)-th one is the character on injections of \(s\) ordered points, with characteristic \(h_{m-s}p_1^s\) for \(m\ge s\). Here \(h_t\) denotes the one-row character, and the product follows by induction on disjoint labels, equivalently by counting invariant subsets. The single-box rule gives all ways to add \(s\) boxes starting with a row of size \(m-s\). For \(m\ge2a\) the padding row initially has room for every possible lower diagram. All counts are independent of \(m\). The label \((m-a,a)\) occurs with the positive leading coefficient, since it needs all \(a\) additions below the first row. This proves sharpness and the product assertion by applying the argument one coordinate at a time. Character polynomials are unique since arbitrary bounded lists of cycle counts can be realized with the remaining size filled by a long cycle.

For clarity, (11) computes minimal generator and syzygy degrees directly. In degree zero it quotients by all proper images. A free injection module on a specified finite set has a basis of injections into the target. For each final injection the complex (11) is the augmented subset complex on its unused labels, in degrees given by subset size. Inserting a fixed unused label contracts it if there is one. This proves higher acyclicity, also for summands, products and ordered injections. Lifting bases of \(Q_0\), equivariantly by finite averaging for FI, gives a surjection from the corresponding induced projectives by induction on size. Its kernel has \(Q_0\) equal to \(Q_1\) of the original module by the homology sequence. Iterating proves the interpretation of all \(Q_j\). Exact sequences of complexes here give the usual connecting map by lifting a cycle and taking its boundary, with exactness by subtracting lifts. The OI restriction has precisely the same subset matrices.

Add a distinguished label in cell \(i\), obtaining \(\Sigma_i F\). It is induced in that coordinate. In fact use the new label as the mass-one vector there. The contrasts now have basis \(e_x-e_*\), transported by arbitrary injections of the old labels. Each tensor power decomposes by equality pattern into injection modules. The decorated calculation can be performed in this cell alone, leaving all other colours intact. Equivalently, collapsing individual old labels to the new one gives commuting idempotents. Their joint eigenspaces split by the subset of labels on which collapse acts by zero. The space for a subset is transported from that smaller set, since collapsing everything else retracts onto it. These collapses are valid maps on the complexes, as different adjacent cells stay different. On the diagonal add the same new label in every cell and perform each old-label collapse simultaneously in all cells. For the strict nerve projection gives the same conclusion. By (4) no subset of size \(>b_i\) occurs, since a nonzero such summand would contribute at least its binomial dimension growth. This works with the other cells fixed at any sizes.

Split (11) according as the distinguished point is kept or deleted. The kept subcomplex is \(K(\Sigma_i F)_{\mathbf n}\), the quotient \(K(F)_{\mathbf n}\) shifted up one, for total size vector \(\mathbf n+\mathbf e_i\). If \(n_i>b_i\) the kept complex is acyclic by the preceding induction calculation in coordinate \(i\). One may filter by the number deleted elsewhere and successively remove cycles at the highest remaining filtration using the coordinate contraction. This proves (12), then (13). In one variable the kept complex has no positive homology at any size, so \(Q_j(n+1)\cong Q_{j-1}(n)\) for \(j\ge2\) and \(Q_1(n+1)\hookrightarrow Q_0(n)\). The claimed simplifications follow. For diagonal FI the maps at positive sizes have retractions by collapsing extra labels. Generation also gives spanning by the next symmetric group from \(m\ge t_0-1\). Thus neither map condition delays (10). \(\square\)

**A sharp presentation calculation.** Write \(P=K^m\), \(C^+=K\) on positive sets and zero at zero. For the \(g=q+1\) rim, flag homology \(F=H_1\) fits into
\[
 0\longrightarrow F\longrightarrow (P^{\otimes2})^g
 \longrightarrow P^g\longrightarrow C^+\longrightarrow0.
                                                                            \tag{14}
\]
The underlying blowup is connected for \(m>0\) and has no transitive triangle. The middle terms are induced, \(P^{\otimes2}\) splitting by equal and distinct labels. In (11) for \(C^+\) only the last subset is missing from a full simplex, so \(Q_j\) is one-dimensional at \(m=j+1\) only. The two kernel sequences give one dimension for \(Q_j(F)\) at \(j+3\) only for \(j>0\). At \(j=0\) the dimensions at \(1,2,3\) are \(1,2g-1,1\), by alternating dimensions in (11) from \(\dim F_m=gm(m-1)+1\) for positive \(m\). Thus \(t_0,t_1,\mathrm{reg}\) are \(3,4,3\) and the stable decomposition is
\[
 (g+1)[m]+2g[m-1,1]+g[m-2,2]+g[m-2,1,1]\qquad(m\ge4).                   \tag{15}
\]
For comparison, \(U\boxtimes U\) for the two cells of one arc is flag \(H_1\), and has degrees \(4,5,4\) by tensoring the subset complexes of \(U=\ker(P\to C^+)\). On the diagonal \(U^{\otimes2}\) has degrees \(3,4,3\), from the sequence with middle maps \(P^{\otimes2}\to P\oplus P\to C^+\) given by the two marginals and difference of totals. Equal-total marginals can be filled using any chosen row and column, proving exactness.


### A finite character calculation for moving particles

There is a useful extension to both particle spaces in §1.1. It gives a stability calculation even when merging two clone labels could create a collision. Fix \(k\ge1\). For either model and any homological degree, the following procedure computes the \(S_k\times S_m\) character, its eventual polynomial and both least positive onsets. In several clone variables it computes the full product character and tests any proposed stable rectangle by finitely many evaluations.

For the continuous model triangulate each product of closed edges by ordering the varying interval parameters. This agrees on shared faces. Collision is a subcomplex. On the same edge equality is a parameter equality, and on different edges a collision requires a shared endpoint. This also covers fixed vertex factors. In the barycentric subdivision keep the full subcomplex on faces not contained in the collision set. In each subdivided simplex discard the barycentric coordinates on forbidden faces and renormalize the rest, interpolating linearly from the original point. The denominator is positive off the collision set. This is a deformation retraction there, natural for injections and particle permutations. It computes ordinary homology of the complement. For the cubical model use the product chains directly.

Every chain basis element uses at most \(b=2k\) graph vertices and therefore at most \(b\) distinct clone labels. In the triangulation use the largest face of a flag and the minimal product cell containing it. Every pattern on a minimal set of clone labels transports to every injection, with its finite symmetry and orientation action. Thus chains are sums of induced modules on supports of size at most \(b\). For any label and particle permutations the finite answer is the alternating image-trace rule of (6) with the bad term omitted. Equation (7) applies also to the particle factor.

For the stable calculation mark \(s\le b\) clone labels and take coinvariants under permutations of the other \(m-s\). This amounts to identifying translates, with their orientation signs. It is exact because averaging identifies coinvariants with invariants. For \(m\ge b+s\) the resulting chain complex is constant as an \(S_s\times S_k\)-complex. Every used pattern of unmarked labels fits, and equalities of patterns, stabilizer signs and boundary identifications no longer change. An unused-label permutation acts trivially on a fixed cell. Hence the coinvariant homology is constant there.

Every constituent has at most \(b\) boxes below its first row by the ordered injection calculation. At \(m\ge2b\), its multiplicities are recovered successively by increasing \(s\). Indeed the multiplicity of \([\mu]\), \(\mu\vdash s\), in the coinvariants is the inner product against the induction of \([\mu]\boxtimes [m-s]\), by averaging over the subgroup. By the interlacing rule proved in §5 it sums contributions with lower diagram contained in \(\mu\), including \(\mu\) itself once and no other of size \(s\). Subtract the already known smaller sizes, retaining the particle representations throughout. The resulting triangular change of basis is invertible. The induced character used at step \(s\) has polynomial
\[
 \sum_{\nu\vdash s}\chi^\mu(\nu)\prod_{l\ge1}
                       \binom{X_l}{X_l(\nu)} .                            \tag{15a}
\]
This follows by choosing the invariant \(s\)-set of cycles. Inverting the same triangular matrix expresses the answer in these polynomials. Its exact degree follows by collecting coefficients. For the least positive polynomial onset take one plus the largest mismatch below \(2b\), using zero for the empty maximum. For the padded onset compare the actual lower diagrams and multiplicities there, counting a missing required diagram as a mismatch. In a product one may stabilize any subset of coordinates while holding all the others fixed. It suffices to compare the finite cells where each size is either in \(1,\ldots,2b-1\) or in its stable range, comparing polynomial coefficients in the latter coordinates. These bounds are for fixed particle number, with no assertion of stabilization in the number of particles.

The generation and relation degrees and regularity for these chain homologies can also be computed by the finite procedure at the end of §4. On restriction to ordered injections a choice of increasing order on a minimal support makes each chain summand free. Present cycles by kernel elimination and include the boundary generators in their relations. For several ordered variables use concatenated gap vectors, componentwise unions of images, and in the dual subset calculation all multidegrees of total \(r\). The proofs there apply verbatim since the unused sets are disjoint unions. By (11) the FI and OI homological degrees agree.


## 3. The interval tower

Write \(T_d=I(qd+1,d)\), with vertex \(*=0\) and blocks \((a,i)=ad+i\) for \(0\le a<q,\ 1\le i\le d\). Allow \(T_0=\{*\}\). From now on \(d\ge1\) unless zero is specified, and \(n=qd+1\) in interval formulas. Positive step sums prove freeness. All row and column sums of \(M\) are \(n\), so the uniform saddle gives value one. Averaging and invertibility in (1) prove uniqueness on each side.

### Theorem 3. Interval characters, ordered maps and the path ideal

Each increasing injection on the \(i\)'s, fixing \(*\), induces an isometric directed embedding. In the clone variables put \(u_i=X_{i,1}-1\), now indexed by cyclic vertices. Then
\[
 \begin{split}
 \chi H_k^{\rm flag}(T_d[\mathbf m])&=[k=0]+[k=1]+[k=d]
    \sum_{i\bmod n}\left(\prod_{j=0}^{d-1}u_{i+j}
                          +\prod_{j=0}^{d}u_{i+j}\right),\\
 \chi H_k^{\rm GLMY}(T_d[\mathbf m])&=[k=0]+[k=1],\\
 \chi H_k^{\rm Dowker}(T_d[\mathbf m])&=
    \begin{cases}n[k=0]&d=1,\\ [k=0]+[k=1]&d\ge2.\end{cases}
 \end{split}                                                              \tag{16}
\]
The extra diagonal flag term is \(nX_1(X_1-1)^d\). The diagonal path chain characters are
\[
 \chi\Omega_0=nX_1,\qquad
 \chi\Omega_k=ndX_1^2(dX_1-1)^{k-1}\quad(k\ge1).                          \tag{17}
\]
As OI modules in \(d\) without clones, flags and GLMY have constant \(H_0\), \(H_1\) constant from \(d=1\) and zero earlier, and no higher groups. Strict Dowker has \(H_0=K^{q+1}\) at \(d=1\) mapping by sum to the constant line from \(d=2\). Its \(H_1\) is a line from \(d=2\). It has zero ordinary homology at \(d=0\).

For \(k\ge1\) let \(J_k\) be the monomial ideal generated by the squarefree supports of simple \(k\)-edge paths. Its OI ideal generation degree in the index \(d\) is \(k+1\). The squarefree part of its quotient is a free OI module of exact degree \((q-1)k\). In ordinary total degree \(t\) the quotient is free of exact OI degree \(\min(t,(q-1)k)\). The entire squarefree part of the ideal has exponential dimension and is not finitely generated as a vector-space functor.

**Proof of the embeddings and homology.** The star points to the first block, the last points to the star. Arcs increase inside a block. From block \(a\) to the next ordinary block they require \(j\le i\), and across the seam \(j<i\). These rules also apply when there are only two blocks. Distance is the ceiling of positive clockwise displacement divided by \(d\), with zero at equality. For ordinary forward block differences add one if \(j>i\), and for a wrap add one to the cyclic block difference if \(j\ge i\), because of the star. Distances from and to the star are \(a+1,q-a\). This proves isometry.

A flag is precisely a subset of a consecutive window of \(d+1\) vertices, ordered from its first vertex. Indeed all letters follow its source within \(d\) steps and \(2d<n\). The strict nerve consists of windows of \(d\) vertices and their subsets. For any window length \(s+1\) with \(1\le s\le d\), lift to the integer line with spans at most \(s\). Every nonempty simplex lifts uniquely up to translations by \(n\), since the containing short arc has unique occupied extremes. The lift has only \(H_0=K\). On any finite subinterval move the leftmost vertex one to the right. The union of each face with its image is a face, so iteration contracts every finite cycle in positive degrees. The quotient chain complex is the cokernel of translation by \(n\) minus identity on finite chains, an injective map. On \(H_0\) its induced map is zero, giving one line in degrees zero and one downstairs. A polygon of unit steps generates \(H_1\) since its lift joins a point to its translate, giving a nonzero connecting class. For \(s=0\) there are just isolated vertices.

The same lift works for (2), because a merged jump is at most \(2d<n\) and a forbidden row lifts uniquely once its start is fixed. The leftmost fold \(f\) on a finite interval is a graph map allowing collapsed arcs. For the identity and this fold the prism
\[
 P[x_0\ldots x_k]=\sum_{j=0}^k(-1)^j
       [x_0,\ldots,x_j,f x_j,\ldots,f x_k]                               \tag{18}
\]
satisfies \(\partial P+P\partial=f_*-1\) by cancellation of successive faces. It takes allowed chains to allowed chains modulo repeats, and the identity shows it preserves (2). The same translation argument gives the GLMY lines. Under the ordered injections the polygon traverses one turn, with short arcs replaceable by unit strings using triangles. For the strict nerve when \(d\ge2\) the images of unit edges also have span at most \(e-1\) in \(T_e\). Within a block this follows from distinct image indices, across a block boundary from the last image index exceeding the first, and at the star from having at least two indices. This proves the transition assertions.

For the exact ordered degrees, a constant line born at \(d=b>0\) has \(t_i=b+i\) and regularity \(b\). In (11) the full subset differential is truncated at subset size \(d-b\), with its only homology there of dimension \(\binom{d-1}{d-b}\) by the alternating binomial sum. The constant line from zero is free on the empty set. Strict nerve \(H_0\) splits into a line born at one and \(q\) copies of the module supported only at one, by choosing a section of the sum map. Each latter copy has \(Q_i\) only at size \(i+1\), of dimension \(i+1\), directly from (11). Thus strict nerve \(H_0,H_1\) have regularities one and two respectively.

In a nonempty marked flag any missing vertex between the extremes is a cone point in the link. For consecutive marks of size \(l\) the link is the union of simplices on the \(d+1-l\) extra places, apportioned between left and right. At \(l=d+1\) only the empty face remains, at \(l=d\) there are two points. For \(l<d\) attach the windows in order. Each intersects the earlier union in its codimension-one intersection with its predecessor, a nonempty simplex, so the union has zero reduced homology. This proves the flag and nerve assertions of (16).

In a marked path fix the first mark. The free prefix before it, including the empty prefix, is an augmented complex with fixed right anchor, deleting only free letters. No bad row can come from deleting a mark. A bad transition identifies the gap between consecutive marks or an outer gap, so the kernel equations factor across these gaps as in Theorem 1. Lift the prefix ending at zero. Append \(-1\) before zero, with sign \((-1)^r\) on \(r\) free letters, and kill adjacent repeats. This preserves allowed prefixes by shortening their last step, and \(dP+Pd=1\) on augmented normalized prefixes by cancellation, so it preserves the kernel conditions. Every nonempty mark word therefore contributes zero homology. This proves (16).

**Chain enumeration.** At a fixed start, the path-chain dual is the quotient on words of steps \(x_1,\ldots,x_d\) by all contextual relations
\[
 R_j=\sum_{a=j}^d x_a x_{d+j-a},\qquad 1\le j\le d.                       \tag{19}
\]
Each is exactly one forbidden merge. Replace \(x_d x_j\) by the negative remaining sum, decreasing lexicographic order. Disjoint replacements commute. At the sole overlap \(x_dx_dx_j\) the left reduction gives zero. Reducing at the right and then at the left gives \(\sum_{a=j}^{d-1}x_a R_{d+j-a}\), which reduces to zero on the right. Induction down the finite order gives unique normal forms. They annihilate the relations and fix the normal words, so the latter form a basis. The first \(k-1\) steps are strictly less than \(d\), the last arbitrary. The one-start series is \(A(z)=(1+z)/(1-(d-1)z)\).

For clarity, grade free letters and marks by one vertex each. An outer gap at a fixed anchor has series \(A\), by fixing one endpoint. Summing the inner gap series over the next anchor gives \((A-1)/z\), since its two anchors give one extra step. The equations in each case involve exactly the interior merges of (19). There are \(n\) choices for the first anchor and each diagonal mark has series \(R=z(X_1-1)\). Hence \(z\sum_k\chi\Omega_k z^k=nzA+nA^2R/(1-(A-1)R/z)\). Simplification proves (17).

**Proof for ordered ideals.** A basis object determined by its induced labelled pattern reduces uniquely to its used indices, retaining the star. Each pattern using all \(s\) indices gives one free module \(P_s(d)=K[\mathrm{OI}([s],[d])]\), with dimension \(\binom ds\) and series \(z^s/(1-z)^{s+1}\). This covers fixed walks, simple paths, flags, acyclic tuples and fixed cubical chain groups. A \(k\)-edge path or flag uses at most \(k+1\) indices, attained inside the first block. Distinct minimal path monomials all have the same ordinary degree, so the ideal statement follows.

A nonempty set avoiding such a path with no cyclic gap longer than \(d\) has size at most \(k\), by following its circular order. With \(h\ge1\) longer gaps, no arc crosses such a gap and each remaining run has at most \(k\) vertices. Since \(h(d+1)\le qd+1\) and \(q>1\), \(h\le q-1\). The upper bound \((q-1)k\) is attained at \(d=(q-1)k\) by taking indices \(ak+1,\ldots,(a+1)k\) in blocks \(a=0,\ldots,q-2\). These runs have no cross arcs and all indices are distinct. Taking subsets and assigning positive exponents gives the fixed-degree assertion. If \(b_{s,j}\) counts avoiding \(j\)-sets using all \(s\) indices in \(T_s\), the two series are
\[
 \sum_{s,j} b_{s,j}\frac{z^s}{(1-z)^{s+1}}u^j,\qquad
 \sum_{s,j} b_{s,j}\frac{z^s}{(1-z)^{s+1}}
                         \left(\frac{u}{1-u}\right)^j.                   \tag{20}
\]
The squarefree ideal has dimension \(2^{qd+1}\) minus the first polynomial count. A finite sum of free OI modules grows polynomially. More generally for variable \(k(d)\) the avoiding count is polynomially bounded exactly when the cutoffs are bounded. Otherwise every fixed power is exceeded along a subsequence by subsets of the first block of an arbitrarily large fixed size. A linear lower bound on \(k(d)\) gives exponential growth by all subsets of a fixed positive fraction of that block. This last assertion is numerical and does not require functoriality for varying cutoffs. \(\square\)

Two limits of the construction are useful. A fixed ordered substitution tree with interval leaves inherits the induced embeddings leafwise, so the same finite pattern count applies to every fixed tuple predicate on its induced subgraph. In contrast, fixed positive step bound \(d\) and strictly growing circumference admit no injective arc map between the corresponding regular circles. Every image vertex would have all \(d\) successors in the image, contrary to strong connectivity. Polynomial dimensions alone cannot provide the missing maps.


## 4. Where ordered path chains cease to be free

We use a small resolution repeatedly. An embedding of \(s\) indices has \(s+1\) gaps, including the ends. In \(P_s\) kill embeddings having an extra point in any of \(f\) prescribed gaps. This quotient has a minimal resolution with
\[
 \text{term }i:\quad P_{s+i}^{\,\binom{f+i-1}{i}}                         \tag{21}
\]
where \(f=0\) gives only \(P_s\). Mark \(i\) extra points in the prescribed gaps. Their distribution gives the displayed weak compositions. The differential forgets one mark with alternating signs. At a fixed embedding the complex is the subset complex on all extra points in the prescribed gaps. It contracts whenever any such point exists, while otherwise its augmentation onto the quotient is an isomorphism. Each differential image is generated from strictly smaller sizes and hence vanishes in the generator quotient, proving minimality. In particular the submodule requiring a specified gap to be nonempty has \(t_i=s+1+i\).

### Theorem 4. The first winding relation and all later lengths

For the OI module \(F_k(d)=\Omega_k(T_d)\), \(1\le k\le q\) gives a free module of exact generation degree \(k+1\). Its free multiplicity at \(s\) is the \(s\)-th forward difference at zero of \((qd+1)d(d-1)^{k-1}\). At \(k=q+1\),
\[
             t_i(F_k)=k+2+i\quad(i\ge0),\qquad \mathrm{reg}(F_k)=k+2.     \tag{22}
\]
For every \(k>q\) the module has infinite projective dimension and \(t_0\ge k+1+\lfloor(k-1)/q\rfloor\). It is still OI-Noetherian with polynomial dimensions.

**Proof.** Fix positive total distance \(k\). Let \(C_j\) consist of words with \(j\) positive jumps of total distance \(k\). Retain only internal deletions preserving that distance. This is the associated graded differential of the length filtration, since triangle inequalities prevent increases. Each \(C_j\) is a free OI module generated through \(j+1\) by isometry. At the top the kernel is precisely (2), since an illegal merge of two arcs has distance two.

Expand a jump of distance \(b\) and displacement \((b-1)d+c\) to \(b-1\) copies of \(d\) followed by \(c\in[1,d]\). At a fixed start order the resulting \(k\)-letter words lexicographically with \(d\) first. A retained merge replaces two blocks by the first possible expansion of the same displacement, so never increases that order. In a fixed associated quotient the cuts after non-\(d\) letters are forced and the cuts after \(d\)'s are optional, among the \(k-1\) internal positions. Indeed a block of at most \(q\) letters of this form is exactly a positive residue of that distance. When \(k\le q\), deleting optional cuts gives the subset differential up to the fixed signs from forced cuts. Inserting the first optional cut contracts if there is one. Without any optional cut only degree \(k\) remains. Removing successive highest terms of a cycle proves exactness below \(k\). Splitting the surjections from the bottom up, starting at \(C_1\), gives projectivity of \(F_k\). A projective OI module is free here. Take the free cover on minimal generators, split it, and observe that the kernel has zero generator quotient, so is zero by induction on size. The dimension in (17) at \(X_1=1\) gives the multiplicities by binomial inversion and has degree \(k+1\).

For \(k=q+1\), a forced cut still keeps all blocks admissible. Without a forced cut the expansion is \(d^q c\) and one must retain at least one cut. The nonempty subset complex has one homology class in degree two, as follows by restoring the missing empty subset to contract it. There are at most \(nd\) such classes overall. To see they all survive, fix a start \(x\) and \(1\le c\le d\). The two jumps \(d,(q-1)d+c\) give a cycle. Summing coefficients on two-jump words of this start and lifted displacement \(qd+c\) kills all boundaries. Indeed for a three-jump word with this total each pair merges without wrap, since the pair costs at most \(q\). Any shortening would bound the total displacement by \(qd\), so both merges occur and cancel. No other total contributes. These functionals separate the cycles. This proves the asserted homology and exactness in all intermediate degrees. At \(d=0\) all positive-length terms are zero.

The extra module \(W=H_2(C)\) has basis the endpoints \((x,z)\) with clockwise displacement in \([0,d-1]\), recording one additional lap. Increasing maps preserve cyclic order, the star and the number of wraps. They act literally on these endpoint pairs by the functionals just constructed. There are \(qP_1\) for identical nonstar endpoints and \((2q-1)P_2\) for within-block increases and strict drops to the next ordinary block. Four other patterns each require one nonempty gap.
* The pair \((*,*)\) requires \(d>0\).
* From the star to first-block \(j\) one needs \(j<d\), and from last-block \(i\) to the star one needs \(i>1\).
* From last-block \(i\) to first-block \(j\) one needs \(j<i-1\).

Thus \(t_i(W)=3+i\) by (21). The exact sequence
\[
    0\longrightarrow F_k\longrightarrow C_k\longrightarrow\cdots
      \longrightarrow C_2\longrightarrow W\longrightarrow0                \tag{23}
\]
shifts positive \(Q_i\) by \(k-1\). At degree zero \(Q_{k-1}(W)\) injects into \(Q_0(F_k)\) with quotient contained in \(Q_0(C_k)\), supported through \(k+1\). This proves (22).

For arbitrary \(k>q\) write \(k-1=qh+a,\ 0\le a<q\). In the kernel equations split by start block, end block and number of wraps, all preserved by ordered maps and by forbidden merges because \(2d<n\). Select the direct summand starting at \((q-1,i)\), ending at \((a,j)\), with \(h+1\) wraps, summing over \(i,j\). Its displacement is \(kd+h+1+j-i\). The reductions (19) preserve total displacement. The first \(k-1\) deficits from \(d\) are positive, the last nonnegative, and their sum is \(i-j-h-1\). The upper bounds are automatic. Consequently its dimension is
\[
 \sum_{i,j=1}^d \binom{i-j-h-1}{k-1}
     =\begin{cases}\binom{d-h}{k+1}&d\ge h,\\0&d<h,\end{cases}            \tag{24}
\]
with impossible binomials in the sum zero, by summing twice. This summand is born at \(k+1+h\). Its eventual polynomial takes a nonzero value at zero since \(h>0\), while the module there vanishes. A finite resolution by finitely generated free modules would give a polynomial at **all** sizes, by alternating their binomial dimensions.

Here are details justifying finite generation and the last obstruction. In a finite sum of free ordered modules order basis elements first by summand and then lexicographically by image within a summand. Leading terms are preserved by injections. A term divides another under injections precisely when they are in the same summand and the gap counts are componentwise ordered. Every infinite sequence in \(\mathbb N^r\) has a componentwise nondecreasing subsequence, by repeatedly taking an infinite constant or strictly increasing subsequence in one coordinate. Thus the leading terms of a submodule have finitely many minimal elements. Lift them and subtract translated leading terms until zero, a terminating procedure at each finite target. This proves Noetherianity, also for quotients. It applies to \(F_k\subset C_k\) and each subsequent kernel. A finite projective dimension would truncate its minimal free resolution, and likewise that of its direct summand by (11), contradicting (24). \(\square\)

**Finite degree calculations beyond the transition.** We record a general exact option for these OI kernels. It also explains how to compute regularity when a free pattern count no longer suffices.

1. Given a map of finite free OI modules, compute leading generators of its graph, ordering output terms above input terms. Start with the images of the domain generators in the graph. For each pair whose leading terms can coincide, form their normalized differences on all common targets covered by the two source images. There are only finitely many such order patterns per pair, of size at most the sum of the source sizes. Reduce by the current list and adjoin nonzero remainders until all such differences reduce to zero. This stops by the ascending chain condition just proved. For correctness choose a representation of a vector by translated generators minimizing its largest term and then the number tying there. If the largest terms cancel, their cancelling combination is a sum of pair differences, each factoring through the union of its two images. Their reductions lower the largest term or its multiplicity, a contradiction. The generators with leading term in the input therefore generate the kernel. The same argument without elimination handles arbitrary finite lists of relations.
2. Present the kernel by these generators and their relations, using the same elimination once more. In a free summand \(P_s\) of the presentation let \(\gamma^1,\ldots,\gamma^l\) be the minimal gap vectors of the leading relation terms. Take \(R\) to be the maximum over summands of \(s+\sum_j\max_b\gamma^b_j\), using zero for missing bounds. Then all \(Q_i\) vanish when \(d-i>R\). Indeed filter (11) by the final embedded generator term in \([d]\), using the basis of unreduced terms outside the leading submodule. A restored term either stays the same or reduces strictly lower. The associated complexes are those of the monomial quotient. An upward gap condition \(\ge\gamma\) has regularity at most \(s+|\gamma|\). At a fixed final embedding with gap lengths \(l_j\), deletions in gap \(j\) are allowed through size \(l_j-\gamma_j\). These truncated subset complexes are exact below their top degree by the full subset contraction, or zero if the bound is negative. Tensor them. Intersections take coordinatewise maxima, and the union is resolved by the alternating complex of all nonempty intersections, exact termwise by the simplex on the conditions a term satisfies. Successive exact sequences, then passage to the quotient, give the stated upper bound. Exactness above the bound passes back through the finite filtration.
3. For each \(0\le r\le R\) dualize (11) at \(d-i=r\) and tensor by the orientation of \([d]\). Replacing the deleted set by its complement identifies the terms with \(P_r\otimes F([r])^*\). The maps delete one kept point with alternating sign and apply the dual of its restoration map, up to a common degree sign. This follows by moving kept points before deleted points in the orientation. Thus they are OI maps between finite free modules. Test whether the kernel equals the preceding image by the reductions of step 1. The largest \(r\) with nonzero homology is exactly regularity. For \(t_0,t_1\) one can simply use (11) through \(R+1\). This is a terminating rank and polynomial algorithm in \(q,k\), independent of any eventual-range guess.


## 5. Score representations and a second ordered transition

The packing score cone is \(\{(L,z):L\ge0,\ z\in LP_D\}\), dual up to coordinate signs to homogenized coordinatewise score lower bounds. Indeed pairing \((L,-z)\) with the generators \((1,M_{\bullet j})\) and \((0,-e_i)\) gives precisely these inequalities. Its semigroup algebra has basis its integral points, with capacity \(L\) and total mass \(h=|z|\) as gradings. We keep the mass in each cell when useful. This convention fixes which Hilbert series is meant. For a permutation \(g\) of a graph \(H\) preserving its arcs let \(F_H(g;L,h)\) count the fixed integral points at that bidegree, zero for \(L<0\). It is the character of the corresponding monomial space.

### Theorem 5. Score substitution, support and growing intervals

For a product of child actions the recursion below, with \(y\) the vector of cell masses, gives the entire equivariant Hilbert series by multiplying by \(s^L t^h\) and summing over \(L,h\ge0\).
\[
 \begin{split}
 F_{B[H_i]}(\mathbf g;L,h)
 &=\sum_{\substack{y\ge0\ {\rm integral}\\ |y|=h}}
          \prod_i F_{H_i}\left(g_i;L-q\sum_{j\to i}y_j,y_i\right),\\
 F_{E_m}(g;c,b)
 &=[u^b]\prod_{l\ge1}(1+u^l+\cdots+u^{lc})^{X_l(g)}\qquad(c\ge0).
 \end{split}                                                             \tag{25}
\]
In particular for \(T_d[\mathbf m]\) the sum in the capacity is \(y_{i-1}+\cdots+y_{i-d}\), cyclically. Equations (7) and (25) give the exact Frobenius series. For an ordinary rational expression at any fixed permutation, intersect the defining cone with the equalities on its cycles, subdivide into simplicial cones and use inclusion-exclusion on their faces. For rays \(r_i\) primitive in the fixed lattice a simplicial term is
\[
 \frac{\sum_{u\in\mathbb Z^{1+|V|}\cap\{\sum_i a_i r_i:\ 0\le a_i<1\}}
              s^{L(u)} t^{|z(u)|}}
      {\prod_i(1-s^{L(r_i)}t^{|z(r_i)|})}.                                \tag{26}
\]
The section \(L=1\) is bounded by the diagonal constraints. Its vertices come from full-rank tight systems and are rational. Triangulate each face inductively by coning its already triangulated boundary to its vertex average, starting at vertices. Coning the resulting simplices at zero gives the subdivision. Uniqueness of integer and fractional parts of ray coefficients proves (26).

In fixed bidegree for independent clones, the exact multidegrees of the character polynomial are the maxima of the individual positive support sizes \(s_i\), and the total degree is \(\max\sum_i s_i\), over feasible exponent patterns. For the diagonal the degree is the same total maximum. One can enumerate the patterns by taking at most \(h\) positive entries per cell. Generation and regularity equal the total maximum, with no positive syzygies, for the extension that retains each empty cell's external capacity constraint. The analogous individual assertion holds in each coordinate. The padded onset is twice the respective maximum, with minimum positive size one. An infeasible bidegree gives the zero module, with all homological degrees and regularity \(-\infty\) and vacuous onset one.

For a different tower, fix integral mass \(t\ge1\), required lower score \(b=q(r-1)+j,\ 1\le j\le q,\ r\ge1\). Let \(G_d\) be the vector space with basis integral \(x\ge0,\ |x|=t,\ M_{T_d}x\ge b{\bf1}\). Map by zero extension, killing an image if it fails. The eventual dimension has the exact alternatives
\[
 \begin{array}{c|c}
 t<qr\ \text{or }(t=qr,\ j>1)&0\text{ for }d>t\\
 t=qr,\ j=1&\text{polynomial of degree }r\\
 t>qr&\text{polynomial of degree }t .
 \end{array}                                                              \tag{27}
\]
Compress to patterns \(P\) on \(T_s,\ s\le t\), with every index occupied, allowing star mass. Retain the good patterns. A gap is free if inserting one blank index there preserves all scores. For \(g(P)\) free gaps and \(f(P)=s+1-g(P)\) one has
\[
 \sum_{d\ge0}\dim G_d\,z^d=\sum_P\frac{z^s}{(1-z)^{g(P)}},\quad
 t_0=\mathrm{reg}=\max_P s,\quad
 t_i=i+\max_{P:\, f(P)>0}s\quad(i>0).                                    \tag{28}
\]

**Proof.** In child \(i\) all columns receive the same external pressure. Subtraction leaves exactly the child problem. Each fixed exponent is constant on a permutation cycle, which proves (25). For a cell without clones retain the inequality \(q\sum_{j\to i}y_j\le L\) to ensure maps adding the first clone preserve feasibility. The necessity of specifying this extension follows from the new column created there. At all positive sizes this convention agrees with the actual cone.

A positive support pattern in each cell induces from a finite permutation representation on its used labels, with the symmetric groups of unused labels acting trivially. On a diagonal group use the union of the supports in the common label set. Disjoint supports attain the largest possible union. This proves the generation and regularity assertions by (11). For characters, choose cycles of the used support of each length in \(\binom{X_l}{a_l}\) ways and count invariant fillings there. This gives weighted degree at most the support, giving \(X_l\) weight \(l\). At the identity the largest binomial terms have positive coefficients. To see the sharp padded range, a pattern on \(s\) labels is a summand of copies of the ordered injection representation, so no weight larger than \(s\) occurs. More explicitly its character is a linear combination of \(\prod_l\binom{X_l}{a_l}\) of weight at most \(s\). At size \(m\) this term is induction of the class indicator of type \((l^{a_l})_l\) times the trivial unused factor. The padded multiplicity stabilizes by \(2s\). Indeed multiplying an alternant of shape \(\mu\vdash j\le s\) by \(h_{m-j}\) gives the shapes \(\lambda\) interlacing \(\lambda_i\ge\mu_i\ge\lambda_{i+1}\), each once. To verify it, expand the determinant and \(h_{m-j}=\sum_{|\alpha|=m-j}x^\alpha\). The coefficient of \(x^{\lambda+\rho}\) is the determinant of \([\lambda_i+\rho_i\ge\mu_l+\rho_l]_{i,l}\). Its nested rows have determinant one exactly under interlacing and zero otherwise. For \(m\ge2s\) the first-row inequality is automatic. Every nonempty permutation representation on a maximal used support contains a trivial line. This gives the label \((m-s,s)\), proving sharpness.

On the interval tower old rows keep their scores upon zero extension. Failure therefore persists, giving the asserted quotient maps. New rows depend only on the order of their gap relative to occupied indices, even after other blank insertions. Thus a pattern contributes precisely the quotient (21) forbidding nonfree gaps. Counting gap lengths proves (28).

For (27), if any index \(i\) is blank, the \(q\) windows of length \(d\) after its \(q\) vertices are disjoint and cover everything except the first blank vertex \((0,i)\). Each needs at least \(r\) units. Thus \(t\ge qr\). At equality rotate the circle to make this first blank the star. Each new block has mass \(r\). Let \(l\) be the first occupied index and \(a_u\) its mass in block \(u\). The last block tail there sees \(r-a_{q-1}\) units, since the wrap includes the blank star and indices strictly below \(l\). Hence \((q-1)a_{q-1}\le q-j\). For \(j>1\) this forces zero, and the same backward argument forces the entire index blank, a contradiction. This proves the vanishing range since \(d>t\) guarantees a blank.

At equality insert one blank in each free gap. For two successive inserted indices, subtract the equal window masses \(r\) at the two blank tails in each ordinary block transition. The segment between blanks has equal mass in every block, since the mass lost in one block equals the gain in the next. Each of the \(g-1\) intervening segments contains an occupied index and costs at least \(q\) units. Hence \(g-1\le r\). At \(j=1\) take \(r\) full indices with unit mass in every block, star empty. Every ordinary window sees \(r\), and a last-block window sees \(r\) less its own entry. All \(r+1\) gaps are free.

Finally let \(h=qr+1\le t\), take \(d\ge t\) a multiple of \(h\), and place units at \(1+lqd/h,\ 0\le l<h\). They have distinct indices since \(\gcd(q,h)=1\). Every unit sees at least \(r\) others within \(d\), since \(rqd/h+1\le d\), allowing the extra step at the seam. Add \(t-h\) units on fresh indices. Compression and arbitrary blank insertions preserve the relevant arcs. Any tail between consecutive original units sees at least the \(r\) successors of the preceding original unit, since none has yet passed. Thus all \(t+1\) gaps are free. The coefficients of (28) are sums of nonnegative binomial counts of eventual degrees \(g-1\) for \(g>0\), proving sharpness. \(\square\)


## 6. A weighted test from leading homology characters

Fix \(a\ge1\), put \(N=qa+1\), and let \(\mathcal H\) consist of all \((a+1)\)-sets of distinct tails having a common target. For \(1\le j\le a+1\) take the downward closure of \(\mathcal H\) truncated to cardinality \(j\), denoted \(K_j\). Replace its vertices by independent choices of clones, allowing at most one per base vertex. This **transversal** complex differs from the ordinary Dowker complex of a blowup, which allows several clones in a face. Let
\[
 L_j=[X_1^j]\ \chi\widetilde H_{j-1}(K_j[\mathbf m])
       \big|_{\rm diagonal},\qquad
 B_j=n-\left\lfloor\frac{L_j-\binom aj}{\binom a{j-1}}\right\rfloor .       \tag{29}
\]
Set the bound to \(n\) if \(\mathcal H\) is empty. A binomial outside the range of its lower index is zero.

### Theorem 6. Shadow bounds and strictness

If some \(B_j\ge N\), then \(v_q(D)\le1\). Under this hypothesis equality holds **exactly** when \(n=N\), every indegree is \(a\), and \(M^{-1}{\bf1}>0\). In that case this vector is the unique maximizing law. The test can equivalently use the stable multiplicity of the two-row label \((m-j,j)\) in place of \(L_j\).

**Proof.** The marked-link calculation of Theorem 1 works for every simplicial complex with a fixed order of base vertices. Each \(j\)-face of \(K_j\) gives precisely one top coefficient through its empty link. Thus \(L_j\) counts the distinct \(j\)-subsets of the forbidden sets. The multiplicity assertion follows from the single-box computation in Theorem 2.

Choose a largest subset \(R\) containing no forbidden set. Each outsider \(x\) has a witness \(\{x\}\cup A_x\in\mathcal H\) with \(A_x\subset R\) of size \(a\). If there is any outsider, counting \(j\)-sets with just that outsider and then those inside one \(A_x\) gives
\[
 L_j\ \ge\ (n-|R|)\binom a{j-1}+\binom aj .                               \tag{30}
\]
Thus \(|R|\ge B_j\). If \(R\) is the unique largest subset and has an outsider, every outsider must have at least two distinct witnesses. Otherwise inserting it and removing any one of its sole witness partners gives another largest subset. A second \(A'_x\) has an element outside \(A_x\). Counting the additional subsets containing this element, once for each outsider and once inside \(R\), strengthens (30) to
\[
 L_j\ \ge\ (n-|R|)\left(\binom a{j-1}+\binom{a-1}{j-2}\right)
                 +\binom aj+\binom{a-1}{j-1}.                              \tag{31}
\]

Any good \(N\)-subset \(S\) gives a uniform row law with column loads at most \((qa+[i\in S])/N\). At equality every maximizing \(w\) is supported in \(S\) and \(M[S]w_S={\bf1}\). Cramer's argument in §0 makes every coordinate on \(S\) positive. Thus two distinct good \(N\)-sets force strictness. If equality holds, \(|R|=N\) and \(R\) is unique. For \(n>N\) the improvement in (31) is at least \(\binom a{j-1}\) by Pascal's rule, contradicting \(B_j\ge N\). If there is no forbidden set the same uniqueness already gives \(n=N\). All columns must now bind, giving indegree \(a\) everywhere. Conversely these column sums force \({\bf1}^{\top}M^{-1}{\bf1}=1\), and positivity supplies the claimed law. \(\square\)

**The first and last shadows can disagree.** A graph is prime if every nonempty proper set with uniform incidence in both directions to every outsider is a singleton. In a strong graph any proper module lies in an entering out-neighbourhood and has a common external successor.

* On the rim of size \(qa+3\), \(a\ge2\), add arcs to zero from the last \(a+2\) tails, suppressing the duplicate rim edge. The shortest return has length at least \((q-1)a+2>q\). Only the last \(a+2\) tails create forbidden sets. Thus \(L_1=L_{a+1}=a+2\), giving \(B_1=N>B_{a+1}\). The only possible nonsingleton module is a branching pair \(\{0,i+1\}\), distinguished by vertex \(1\) since \(i+1>1\). The uniform row test fails at zero.
* On the rim of size \(q+3\), add \(0\to2,\ 2\to4\). A simple cycle saves at most two steps. At \(a=1\) there are two disjoint forbidden pairs, so \(B_2=q+1>B_1=q\). A possible module is a branching pair \(\{i+1,i+2\}\) with \(i=0,2\), distinguished by the exit to \(i+3\) modulo the order.

Both graphs are strong and irregular and the conclusions are strict. In the first example \(n>N\) despite the failed uniform estimate. Knowledge of just the number of forbidden sets can conceal their concentration on a small shadow.

## 7. Ordered paths with head incidences

For each root \(r\) take a rational probability law on walks \(P=(r=x_0,\ldots,x_{q-1})\) of \(q\) **vertices**. They are simple. Its multicolour clone character with base positions distinguished, up to the common denominator of the law, is
\[
 C_r(\mathbf X)=\mathbb E_r\prod_{x\in P} X_{x,1},\qquad
 b_{ri}=\partial_{X_{i,1}}C_r({\bf1}),\qquad
 c_{rj}=\sum_{i\to j} b_{ri}.                                               \tag{32}
\]
Thus \(b\) records inclusion probabilities. The numbers \(c_{rj}\) are also the dimensions at one clone of the representation with a marked path position and an exit to the prescribed head \(j\), divided by that denominator. They count **incidences**, retaining multiplicities even if two positions see the same head. This construction can use any subfamily selected before lifting. Filtering the positions by initial segments gives the individual position contributions by successive differences of their marked sums. It requires no deletion map on middle positions.

### Theorem 7. Propagation of equality

Suppose the marked characters satisfy \(c_{rj}\le1\) for all \(r,j\). Then \(v_q(D)\le1\). Form a relation \(r\Rightarrow i\) when \(b_{ri}>0\). For any attaining law at value one the maximum set is forward closed under this relation. At any maximum root \(r\), every \(j\ne r\) with \(c_{rj}<1\) has weight zero.

Suppose in addition that the relation has a unique terminal strongly connected component \(B\), and each \(j\notin B\) has \(c_{rj}<1\) for some \(r\in B\). Then equality is equivalent to the existence of an integer \(d\) satisfying
\[
 |B|=qd+1,\qquad |O(i)\cap B|=d\ (i\in B),\qquad
                         |O(i)\cap B|\ge d+1\ (i\notin B).                \tag{33}
\]
The unique maximizing law in the equality case is uniform on \(B\).

**Proof.** Each \(c_{rr}=0\) by freeness, since an exit back to the root would close a walk within \(q\) steps. At a maximum coordinate \(r\) of \(w\), the exact slack identity is
\[
 1-\frac1q\sum_i b_{ri}(Mw)_i
 =\frac1q\sum_i b_{ri}(w_r-w_i)+\sum_{j\ne r}(1-c_{rj})w_j .              \tag{34}
\]
Both terms are nonnegative and \(\sum_i b_{ri}=q\). This proves the inequality and the two support assertions. A nonempty forward closed set in a finite relation contains a terminal component, by following the acyclic condensation. Therefore all of \(B\) is maximal and all outside mass is zero. Each \(r\in B\) occurs in its own path, hence its score binds. Substitution of the uniform law on \(B\) gives precisely (33), with the outside inequality rounded up. Conversely (33) makes that law attain one. \(\square\)

A single path with disjoint open exits at each root suffices. For a distribution, (34) uses only the average number of incidences at each head. In particular a collision away from the root can be offset by omissions on other paths.

**Path success with all shadow bounds failing.** Take \(B=T_2\) of size \(m=2q+1\) and add \(z\) with \(-1\to z,\ z\to1,2\), reading base labels modulo \(m\). Folding \(z\) onto zero preserves every arc, proving freeness. The base is strong and prime. A branching pair \(\{i+1,i+2\}\) is distinguished by the exit to \(i+4\). The intersection of a module with the base is a base module. The whole base is distinguished by \(z\), and a pair containing \(z\) and one base vertex is distinguished by one of the latter's two base predecessors since only \(-1\) enters \(z\). The enlargement is strong, prime and irregular.

For each old root take \(r,r+2,\ldots,r+2(q-1)\). The base exits partition \(B\setminus\{r\}\), and only \(-1\) can add \(z\). From \(z\) take \(z,2,\ldots,2(q-1)\). The step-two permutation on \(B\) is a single cycle and the path from zero omits \(z\) among its exits. Thus (33) would require \(z\) to hit three old points, impossible. In fact the same terminal component works using all paths with disjoint exits, since \(-1\) and \(z\) both hit \(1\). The conclusion is strict. At \(a=1\) all vertices occur in bad pairs and there are at least \(m\) such pairs from the base. At \(a=2\) the only bad triples are \(\{-1,0,z\},\{0,1,z\}\). Their shadows \(4,5,2\) all give \(B_j=m-1\). Higher \(a\) exceed the available order. The uniform row estimate fails at indegree three.

**Shadow success with no path law.** Start with the rim \(u_0,\ldots,u_q\), add \(u_0\to s_1\to\cdots\to s_q\to x\), the arc \(s_q\to u_1\), and all \(x\to u_i\). A cycle entering the added chain must traverse it from \(u_0\) through \(s_q\). This gives freeness and strength. Any proper nonsingleton module lies in the rim or in one of \(\{u_1,s_1\},\{x,u_1\}\). The rim alone is prime by its singleton out-rows and its whole set is distinguished by the exit to \(s_1\). The pairs are distinguished by \(x,u_0\), respectively. At \(a=2\) there is just the bad triple \(\{x,u_0,s_q\}\), so \(B_3=2q+1\) and Theorem 6 gives strictness. Uniform rows fail at indegree three. From \(x\) every second position is \(u_i\) for some \(i\), and it hits \(u_{i+1}\) already hit by \(x\). A positive probability of any such step overloads its head, precluding (32) even with averaging.


## 8. Symmetric powers and the price of merging clones

Use the natural permutation action on the monomial basis of a symmetric power of the clone vertex space. Retain its score subspace (25). For an exponent vector \(x\) write \(y_i=\sum_\alpha x_{i\alpha}\), \(p_i=\max_\alpha x_{i\alpha}\), \(d_i=y_i-p_i\). Decorate its monomial by \(\prod_i v_i^{y_i}u_i^{d_i}\). This grading is invariant under the product group, and at fixed capacity and degree is preserved by injections. It can be calculated entirely from (25). For a prescribed maximum \(p_i\) take the difference of the inner trace at caps \(\min(c_i,p_i)\) and \(\min(c_i,p_i-1)\), interpreting negative caps as zero, where \(c_i=L-q\sum_{j\to i}y_j\).

### Theorem 8. Compression by the largest \(q\) losses

Let \(D\) be sinkless. If a decorated coefficient at capacity \(L\) and positive mass \(h\) has positive trivial multiplicity, arrange the losses decreasingly as \(d_{(1)}\ge\cdots\ge d_{(n)}\). Put
\[
 \delta_q=\frac1q\sum_{i=1}^q d_{(i)}.
 \quad h\ge L+\delta_q\quad\Longrightarrow\quad v_q(D)\le1.              \tag{35}
\]
The inequality is strict if \(h>L+\delta_q\) or if \(d_{(q)}>d_{(q+1)}\) at the boundary. More precisely the proof constructs a row law and specifies a necessary and sufficient linear feasibility test for equality. Sinklessness ensures \(n\ge q+1\) by following arcs. A sink already gives the weighted inequality from its own row.

On **exactly \(q\) clones per cell**, one may instead use only a positive trace coefficient of multidegree \((qz_i)_i\) on a full \(q\)-cycle in each cell. Then the criterion reads
\[
 q\sum_i z_i\ \ge\ L+\frac{q-1}{q}\sum_{i=1}^q z_{(i)} .                 \tag{36}
\]
The charge is sharp for the strict-surplus conclusion, even on directed rims. On strong irregular primes the average in (35) can succeed strictly where replacing it by the maximum fails for the same coefficient.

**Proof.** A trivial multiplicity counts orbits by summing the monomials on each orbit. Thus a positive coefficient supplies the indicated data and
\[
 q\sum_{i\to j}y_i+p_j\le L,\qquad
 \ell_j=(M^\top y)_j\le L+d_j,\qquad y_i\le L/q.                         \tag{37}
\]
The last inequality uses an exit. The mass lost to merging clones can be corrected by decreasing **predecessor** entries. Fix \(\tau\ge0\). For each head \(j\) with \(\ell_j>L+\tau\), let
\[
 \theta_j=\frac{\ell_j-L-\tau}{q\sum_{i\to j}y_i},\qquad
 p'_i=y_i\bigl(1-\max_{i\to j}\theta_j\bigr),                              \tag{38}
\]
taking \(\theta_j=0\) at the remaining heads. The positive ratios are well defined and less than one by \(y_j\le L/q<L\), since \(h>0\) forces \(L>0\). For every overloaded head the predecessor reduction alone removes at least its excess. All other loads decrease weakly. The support is unchanged and
\[
 M^\top p'\le(L+\tau){\bf1},\qquad
 |p'|\ge h-\frac1q\sum_j(\ell_j-L-\tau)_+
          \ge h-\frac1q\sum_j(d_j-\tau)_+.                              \tag{39}
\]
Indeed a maximum of nonnegative fractions is bounded by their sum. For any \(\tau\in[d_{(q+1)},d_{(q)}]\),
\[
 \tau+\frac1q\sum_j(d_j-\tau)_+=\delta_q,
                                                                            \tag{40}
\]
and outside this interval the left side cannot decrease, by counting the entries exceeding \(\tau\). Equations (39)–(40) prove (35) by averaging, with strictness for strict surplus.

For exact rigidity at the boundary, compute (38) at any minimizing \(\tau\). Equality requires \(|p'|=L+\tau\). With \(S=\{i:y_i>0\}\) and \(J=\{j:(M^\top p')_j=L+\tau\}\), it then holds exactly if
\[
 w_J\ge0,\quad {\bf1}^\top w_J=1,\quad M_{S,J}w_J={\bf1},\quad
                              M_{V\setminus S,J}w_J\ge{\bf1}             \tag{41}
\]
is feasible. This is necessity by averaging and sufficiency by extending by zero. If the two ordered losses straddle a strict gap, take \(\tau\) strictly between them. By (37) at most \(q\) columns can bind. A law of minimum score one supported on at most \(q\) vertices is impossible. Its induced graph is acyclic, so a sink there must have weight one. That vertex has an exit in the full graph, whose reverse arc is forbidden, leaving the exit vertex with score zero.

For full cycles the only fixed monomials have constant exponent \(z_i\) on each cell, so \(d_i=(q-1)z_i\). This proves (36) by a single trace of (25). On the \(q+1\) rim take all \(z_i=1\), \(L=q^2+1\). Then \(h-L=q-1=\delta_q\) and the value is one. Thus a strict surplus cannot be inferred at the boundary. For a numerical sharpness statement on the correction itself, at any smaller charge the claimed positive surplus in (39)–(40) would imply strictness on this rim. \(\square\)

**An irregular prime family.** On a directed rim of size \(q+2\) keep every arc and insert an additional two-edge path \(0\to x\to1\). The graph is strong and has no shorter cycle. The only possible proper nonsingleton module is \(\{x,1\}\), distinguished by \(2\). Put \(b=2q+1,\ u=(q-1)b+2\). Give the full-cycle exponent \(u+b\) to vertex zero, \(u\) to all other rim vertices and zero to \(x\). At head \(1\) the necessary capacity is \(L=q^2(u+b)+u\), which dominates every other load, including \(q^2u+u+b\) at zero. Thus the indicated trace coefficient is one. Direct subtraction gives
\[
 h-L-\delta_q=1+1/q,\qquad h-L= (q-1)u+2q < (q-1)(u+b).                \tag{42}
\]
The last inequality is \((q-1)(2q+1)>2q\). This separates the charges on the prescribed orbit. It does not separate their existential graph classes. Indeed unit exponents on the rim and zero at the extra vertex also pass the maximum test. The proof of (35) does not require guessing a feasible unblown row law. The marked trace supplies a generally infeasible one, and (38) corrects it.

## 9. Exactly what unmarked homology forgets

### Theorem 9. Reversal at every clone size

For each \(q\ge2\) there are strong prime irregular digraphs \(D,D^{\rm op}\in\mathrm{QFree}(q)\) with
\[
                    v_q(D)=1,\qquad v_q(D^{\rm op})=\frac q{q+1}.         \tag{43}
\]
Their flag and GLMY homology, path chain and strict Dowker homology functors are naturally isomorphic in **all** independent clone sizes, even allowing empty cells. The path duals agree contravariantly. In particular their diagonal character polynomials, every finite Frobenius characteristic, minimal generator and relation degrees and regularities agree. The ordered acyclic configurations and the underlying continuous and cubical particle configurations have identical equivariant Betti data for every particle number. No refinement into more clone colours of these unmarked functors suffices. A single marked star suffices, even a binary orientation measurement on one specified edge.

**Proof.** First work on an arbitrary orientation. Reverse a word of edge degree \(k\) with sign \((-1)^{k(k+1)/2}\). Deleting position \(j\) becomes deleting \(k-j\). The ratio of consecutive signs is \((-1)^k\), so reversal commutes with the boundary. It preserves flags, sends allowed and forbidden faces to their opposite counterparts and commutes with clone injections. This proves the chain assertions.

For the strict nerve use the double complex on nonempty pairs \((S,T)\) with \(S\times T\) contained in the arc relation, in bidegree \((|S|-1,|T|-1)\). Use alternating faces and the tensor sign on the second differential. Augmenting in the second direction gives the common-successor complex. Over each fixed first face the augmented vertical column is the simplex on its nonempty common-successor set and contracts by adding a fixed witness. Filtering by first-face size proves that the augmentation induces an isomorphism, by successively cancelling highest components. Interchanging directions gives the common-predecessor complex. Both augmentations are natural, even though individual choices of witnesses need not be. This is the relation-level mechanism of [functorial Dowker duality](https://samirchowdhury.github.io/assets/2018-dowker.pdf).

Acyclicity is reversal invariant. Identify geometric arcs by reversing their parameters. This gives the same collision inequalities and the same disjoint closures, equivariantly for both clone and particle labels. On cubes the chain sign is \((-1)^{\dim}\). Directed motions correspond after reversing time. This gives the asserted Betti comparison without asserting a forward directed equivalence. Simple ordered paths correspond by reversing the word, with first and last marks exchanged.

For the example let \(g=q+1\) and read subscripts modulo \(g\). Use two types with
\[
 O(c_i)=\{c_{i+1},a_{i+1}\},\qquad O(a_i)=\{c_i,c_{i+1}\}.                 \tag{44}
\]
For irregularity on both sides simultaneously add \(b_i\) with \(O(b_i)=\{c_i,c_{i+1}\}\), and add \(b_{i+1}\) to both displayed rows. The construction is related to the three-type reversal of [Pillar 52, Theorem 9](../astra_datg52_directed_quantum_info_nonlocal_games_npa_allq/report.md), with a different incidence rule and value. In each family the centre rim reaches and is reachable from every vertex. Arcs advance one phase or go from a noncentre to its centre. A cycle thus needs at least \(g\) advances. In the enlarged family the outdegrees are \(3,3,2\) and indegrees \(5,1,2\).

For primeness consider subsets of an entering row. Consecutive centres have disjoint exits and cannot both be in a proper module. In (44), \(a_i\) distinguishes \(c_{i+1}\) from \(a_{i+1}\). In the enlarged family \(b_i\) distinguishes any centre from the noncentres in either branching row at phase \(i\), and \(a_i\) distinguishes \(a_{i+1}\) from \(b_{i+1}\). These witnesses are outside the indicated subsets. Reversal preserves primeness.

Uniform centres in the column role give scores \(1\) on centres and \(2q/g\) elsewhere in the forward graph. Uniform centre rows give loads \(1\) on centres and at most \(q/g\) elsewhere. On reversal uniform centre columns give scores \(1\) on centres and at least \(q/g\) elsewhere, with equality at the \(a\)'s. Uniform \(a\)-rows there have load \(q/g\) on centres, \(1/g\) on the \(a\)'s and zero on the optional \(b\)'s. This proves (43).

Finally, arcs with prescribed base tail \(a_0\) have diagonal character \(2X_1^2\) in (44), \(3X_1^2\) in the extension, and \(X_1^2\) for either opposite. Fixing an actual tail clone removes one factor. Even the bit \([c_0\to c_1]\) separates the two alternatives. Zero extra bits cannot distinguish identical data. This minimality concerns this pair. It does not assert a universal one-bit recognition theorem. The full directed score representation was deliberately kept separate from the unmarked homologies. \(\square\)


**A score coefficient on the same pair.** Set \(A_0=\{a_i\}\), \(C_0=\{c_i\}\). For \(z={\bf1}_{A_0}\) in (36), a full-cycle fixed monomial exists at \(L=q^2\) on the opposite. Each centre receives from just one active tail and the active vertices receive from none. On the forward graph the same coefficient vanishes there, because each centre receives from two active tails. The surplus on the opposite is \(q(q+1)-q^2-(q-1)=1\). On the forward graph \(z={\bf1}_{C_0}\) works at \(L=q^2+1\) with zero surplus. Thus a specific score character detects strictness where the entire unmarked Betti and character data agree.

More generally a good set \(S\) of size \(qa+1\) from Theorem 6 gives \(z={\bf1}_S,\ L=q^2a+1\) in (36), at zero surplus. Theorem 6 derives existence from homology and obtains a stricter equality test. The examples in §7 separate the hypotheses of Theorems 6 and 7. They make no claim of mutual independence of all three criteria.

## 10. Finite verification and open questions

The [standalone verifier](verify_astra_datg58.py) uses integers and rational numbers throughout. To compute an image trace it first forms a basis of boundary columns, transports each by the signed permutation, then extracts the diagonal coefficient by exact elimination. This calculation uses the actual boundary matrices independently of the marked expansion. The Young calculation recursively removes a cycle power from a Vandermonde exponent, sorts the exponents with their sign, and checks the inverse character expansion on every conjugacy class inspected. The following are finite checks of the proved formulas.

| Object | Finite calculation |
|---|---|
| Equivariant chains | 172 comparisons through homological degree two. These include \(T_1,T_2\) at cutoffs \(2,3,5\), nonuniform sizes, diagonal and separate permutations, a diamond, a fork and a transitive flag. |
| Irreducibles and particles | Flag and path polynomials for \(d=1,2,3\) at cutoffs \(2,5,9\), all partitions through the corresponding onset plus two, up to \(S_{10}\). The two-particle diagonal complement of a circle is triangulated at cutoffs \(2,4,6\) and checked for both particle permutations. Independent-set particle characters are checked through seven labels. |
| Substitution and support | Non-independent children with a leaf swap over three rims. Direct wreath averages for pack sizes \((2,2),(2,3),(3,2)\). Capped symmetric powers through mass four, including the last unstable sizes. |
| Homological degrees | 48 one-variable and 25 two-variable subset homology tables, including actual rim cycles, both tensor conventions and the truncated constant. Ordered magnitude ranks for \(2\le q\le4,\ d=1,2,\ 1\le k\le q+1\) and winding endpoint syzygies through size \(q+3\). Later normal-word counts for \(2\le q\le6,\ q+1\le k\le2q+3\). |
| Ordered intervals | All ordered injections through target size five for \(2\le q\le6\). All subsets for orders at most fourteen in this range and path cutoffs one through three. Direct mass enumeration, gap counts and resolution Euler sums on small score sections, with sharp witnesses through \(r=3\). |
| Score characters | 540 bidegree and permutation comparisons against direct monomial enumeration, plus fixed full-cycle traces. Exact predecessor reductions at both minimizer endpoints and the midpoint, with sharp rims and ten irregular prime examples. |
| Weighted inequalities | All 2,078 nonempty uniform forbidden families of ranks two through five on five vertices, actual top boundary differences for shadow characters, 35 strict rational dual witnesses and seven tight intervals. Prime and girth checks use complete successor sets. |
| Reversal | 22 prime pairs, both type counts for \(q=2,\ldots,11,23\). Direct saddle inequalities and distinguishing full-cycle coefficients for every pair. Six further comparisons of Dowker closures, two-particle cubical boundaries, doubled path words including forbidden faces, and marked stars. |

The strict dual witnesses in the table are checked by their inequalities. One way to obtain them is to average two feasible indicators of size \(N\), choose \(h\) in the first set \(R\) but outside the second, solve \(M[R]^\top u=e_h\), and extend by zero. The sum of \(u\) is nonzero by §0. Choose its sign to increase mass, and take a small rational step. On \(R\) only column \(h\) changes, with initial slack at least \(1/2\) when the second indicator has slack there. Outside \(R\) the first indicator has slack in the applications. The program checks nonnegativity, all column loads and strict mass gain directly. These calculations provide examples, and neither the infinite range of the identities nor the conclusions for arbitrary \(q\) follow from enumeration.

**Reproduction.** From the repository root run

```bash
/usr/bin/time -v env OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg58_directed_rep_stability_fi_modules_config_spaces_allq/verify_astra_datg58.py
```

The recorded run completed with exit status **0**, **0 warnings**, elapsed wall time **7.27 seconds** and maximum resident set size **20,916 KiB**. A directory scan found zero `__pycache__` directories and zero `.pyc` files in this chapter. These measurements describe that run.

### Open questions

1. **Late winding.** For \(k>q+1\), is the lower bound \(k+1+\lfloor(k-1)/q\rfloor\) from (24) always the regularity? Determine the whole ordered Betti table in terms of the possible winding numbers. The finite calculation after (24) gives individual answers without settling this formula.
2. **Directed motion.** Which finite collection of endpoint-labelled spaces of directed motions, with initial and final configurations distinguished, detects the equality locus on strong primes? Theorem 9 excludes any collection using only the ordinary unmarked homologies there, even if all clone colours are retained.
3. **Equality propagation.** Determine which strong primes with no admissible law at a particular root can still be certified by replacing the path distribution in (32) with a combination of ordered subpaths and common-target skeletons. The last example of §7 shows that the single-path-law hypothesis cannot hold universally.
4. **Score compression.** Identify structural hypotheses guaranteeing a full-cycle coefficient satisfying (36) before solving the original game. A useful strengthening would certify the necessary overlap of the predecessor reductions in (38) from fewer marked characters. The rim prevents reducing the charge uniformly while retaining the strict-surplus conclusion.

None of the three sufficient criteria has been proved to cover every \(q\)-free graph. **Unrestricted weighted all-\(q\) Caccetta–Häggkvist and the universal assertion \(\mathrm{LiteralAllQCH}(q)\) remain open here.**
