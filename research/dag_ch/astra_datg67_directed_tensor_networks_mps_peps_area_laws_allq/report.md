# Directed walk tensors and the first allowed return

**DATG 67 · Matrix product states, oriented entanglement, local Hamiltonians and the weighted Caccetta–Häggkvist game**

## Abstract

A walk has two different cuts. Cutting time exposes the vertex where two legal words meet. Cutting the vertex set exposes two rectangular incidence matrices. We give the minimal realizations for the first cut and a character construction for the second. At the first allowed return a local resampling Hamiltonian renormalizes by a weighted quotient and a family of sectors with energy at least one. On the interval of step width two its gap is exactly \(1-\cos(2\pi/((q+1)(2q+1)))\). The gap persists through arbitrarily deep homogeneous substitution.

Two sufficient conditions for weighted Caccetta–Häggkvist use, respectively, an operator inequality for a polar decomposition of an arc matrix and the norm left by a single sweep of local projections. Their equality conditions involve exact transport of matrices and exact erasure of fluctuations. We exhibit prime graphs passing both tests beyond specified earlier criteria. Finally two prime graphs, inequivalent even after reversal, have matching transfer spectra, every periodic time-cut spectrum and every vertex-cut spectrum of a return-resolved state. Their game values are \(1\) and \(q/(q+1)\). Two adjacent vertex readings restore the value.

## 1. Objects and conventions

Fix any integer \(q\ge2\), and write \(g=q+1\). The graph \(D=(V,E)\) is finite, nonempty and simple, with no directed closed walk of lengths \(1,\ldots,q\). This is \(\mathrm{QFree}(q)\). A repeated vertex cuts out a closed subwalk, so it suffices to exclude simple cycles in this range. In particular the graph is oriented. Use \(n=|V|\), tail-row adjacency \(A\), successor and predecessor sets \(O_i,I_i\), and the probability simplex \(\Delta\). With \(\mathbf1\) the all-ones vector, set
\[
 M=I+qA,\qquad
 v=\max_{w\in\Delta}\min_i(Mw)_i
  =\min_{p\in\Delta}\max_j(M^\top p)_j,\qquad
 (M^\top p)_j=p_j+q p(I_j).                                      \tag{1.1}
\]
Indeed, at any height above the first optimum, separate the compact convex hull of the columns from the closed upper orthant at that height. The normal pointing into the orthant is nonnegative and can be normalized to a probability. Take a limit down to the optimum. The reverse inequality follows by pairing the laws. Uniform input gives \(v\ge(1+q\delta^+)/n\). Thus every bound \(v\le1\) below gives the literal conclusion \(n\ge q\delta^++1\) on the same class.

A module is a set seen uniformly in both directions by each exterior vertex. A graph is prime if it has no proper module of size at least two. Strong means strongly connected. Nonnormality refers to the adjacency matrix in the vertex basis. Substitution \(B[H_i]\) retains the nonempty children and replaces each base arrow by a complete join. A closed walk using a join projects, after deletion of stays, to a positive closed base walk. Conversely base cycles lift by representatives. This proves closure under substitution and the minimum rule for girth. An interval \(I(N,d)\) has increments \(1,\ldots,d\) modulo \(N>qd\), with \(d\ge1\). Summing increments proves freeness. At \(N=qd+1\) the two uniform laws give equality. A prime tower below is an iterated substitution with prime factors. A composite tower generally has modules.

**Conventions on prior work.** The basic language is that of [Pérez-García, Verstraete, Wolf and Cirac on matrix product states](https://arxiv.org/abs/quant-ph/0608197), [Hein, Eisert and Briegel on graph states](https://arxiv.org/abs/quant-ph/0307130) and [Nakata and collaborators on reduced transitions](https://arxiv.org/abs/2005.13801). We derive the finite formulas used here. In particular the general graph-state cut-rank principle and the minimal open tensor-train principle are background. The matrix-unit quantum relation occurs in [Pillar 17](../astra_datg17_quantum_digraphs_noncommutative_allq/report.md), and the scalar substitution game in [Pillar 15](../astra_datg15_operadic_substitution_and_grand_allq_unification/report.md). We keep the physical letters, both boundaries, the ordering of updates and the distinction between return and nonreturn arcs. Sections 7–9 give the precise comparison with prior CH criteria. All logarithms are natural except where a base is shown.

## 2. Minimal walk tensors

For a nonnegative matrix \(W\) use one physical letter for each positive entry, or pad to all \(n^2\) letters with zeros. The translation-invariant tensor, its completely positive transfer and its time-\(k\) products are
\[
 T^{ij}=\sqrt{W_{ij}}E_{ij},\qquad
 \mathcal E(X)=\sum_{ij}T^{ij}X(T^{ij})^*
   =\operatorname{Diag}(W\operatorname{diag}X),\qquad
 T^{i_0i_1}\cdots T^{i_{k-1}i_k}
   =\sqrt{\prod_{a<k} W_{i_ai_{a+1}}}\ E_{i_0i_k}.                  \tag{2.1}
\]
Mismatches vanish. The open matrix product state (MPS) contracts with nonnegative boundary amplitudes \(a^\top,b\). The ring takes the trace. With \(W=A\) its squared norm on a ring of length \(k\) is \(\operatorname{tr}A^k\). Every individual short ring amplitude vanishes. With \(W=M\), stays carry amplitude one and each move carries \(\sqrt q\). The transfer spectrum is that of \(W\) with \(n^2-n\) additional zeros, by the direct splitting into diagonal and off-diagonal matrices.

**Theorem 2.1 (three minimal dimensions).** For a fixed open word length \(L\), put \(u_i=a_i^2,\ t_i=b_i^2\). At \(0<k<L\) the minimal bond is the number of positive entries of
\[
 z_x=(u^\top W^k)_x (W^{L-k}t)_x.
 \quad\text{On a ring use}\quad z_{xy}=(W^k)_{xy}(W^{L-k})_{yx}.      \tag{2.2}
\]
For either state the positive squared Schmidt coefficients are \(z/\sum z\), with multiplicity. On the ring the number of positive entries gives the Schmidt rank across the two bonds. The minimal *common periodic matrix size for all positive lengths* is the number of vertices lying on positive cycles of \(W\). With all boundary labels exposed, the minimal common open size is \(n\) when length zero is included. These statements use rank zero for the zero tensor, which has no normalized spectrum.

**Proof.** Group open words by the meeting vertex, periodic words by the ordered pair of meeting vertices. The two half-words have disjoint supports across different groups on each side, and each group factors. Summation of squared amplitudes gives (2.2). Every open bond factors the corresponding flattening. Conversely choose orthonormal bases for all prefix column spaces of these flattenings. At the next step the new space lies in the previous one tensored with the next letter space, by taking slices. The inclusion coefficients give a simultaneous realization of all the minimal bonds.

For the periodic upper bound discard all vertices outside cycles. For each retained \(x\), choose one positive closed word based there, divided by its scalar weight in (2.1). The sum of these normalized products is the identity on the retained vertices. In another realization of the same positive-length traces the corresponding sum \(Z\) has \(\operatorname{tr}Z^h=b_0\) for every \(h\ge1\), by expansion, where \(b_0\) is the retained count. The formal identity \(\det(I-tZ)=(1-t)^{b_0}\) follows by expanding the logarithm over eigenvalues. Thus the size is at least \(b_0\). The empty exposed-boundary coefficient is \(I_n\), giving the last lower bound. \(\square\)

The fixed-length open entropy is \(-\sum_x (z_x/\sum z)\log(z_x/\sum z)\), at most \(\log n\), and on the ring it is at most \(2\log n\). These are time laws at fixed alphabet. On a strong support with at least one arc take positive left and right Perron vectors \(l,r\) of \(W\) at \(\lambda\), with \(l^\top r=1\). The choice \(u=l,t=r\) makes every interior spectrum \((l_xr_x)_x\). Equivalently conjugate the matrices by \(\operatorname{Diag}(\sqrt r)^{-1}\) on the left, its inverse on the right, and divide by \(\sqrt\lambda\). This gives a unital transfer, with invariant dual density \(\operatorname{Diag}(l_xr_x)\). The adjoint is a trace-preserving channel. A positive stationary realization can also be read as the coherent edge process with
\[
 P_{xy}=W_{xy}r_y/(\lambda r_x),\quad \pi_x=l_xr_x,\qquad
 \pi_x(P^k)_{xy}=l_x(W^k)_{xy}r_y/\lambda^k.                        \tag{2.3}
\]
For a positive-length window with endpoint registers copied into the environments the last table is the spectrum of the window, by the same disjoint-support argument. Perron theory here only needs the finite irreducible case. A positive perturbation has a positive eigenvector by normalizing the action on the simplex and taking a fixed point. Pass to a limit and propagate any zero along paths to exclude it. A maximum ratio comparison gives the spectral radius and uniqueness of the positive ray. Apply the argument also to the transpose.

**Theorem 2.2 (length and gauge).** The injectivity length of (2.1), meaning the first positive block length whose products span \(M_n(\mathbb C)\), and the primitivity index, meaning the first power taking all nonzero positive semidefinite inputs to positive definite outputs, coincide. Both are
\[
 \gamma(W)=\min\{k\ge1:W^k>0\text{ entrywise}\},\qquad
 \gamma(A)\ge g,\qquad
 \gamma(A_{I(qd+1,d)})=
 \begin{cases}\infty&d=1,\\ \lceil qd/(d-1)\rceil&d>1.\end{cases}  \tag{2.4}
\]
The empty minimum is infinite. For \(M\) on a strong graph the index is the maximum of one and the directed diameter. Else it is infinite.

**Proof.** The products span precisely the matrix units in the support of \(W^k\). Testing on \(E_{jj}\) gives necessity for primitivity, and every nonzero positive input has a nonzero nonnegative diagonal. For \(A\) the short powers have zero diagonal. On an interval all sums from \(k\) to \(kd\) occur, so positivity needs \(k(d-1)+1\ge qd+1\). Thus the lower bound is attained for \(d\ge q+1\). For \(M\) paths may be padded with stays. \(\square\)

For clarity, exact gauge statements concern amplitudes with fixed physical labels. On a minimal open chain any two bases of each prefix space differ by an invertible matrix, giving \(T_i^s\mapsto G_{i-1}^{-1}T_i^sG_i\), with compensating boundary changes. Orthonormal bases leave unitary freedom, and ordered Schmidt bases leave rotations inside equal positive Schmidt spaces. For a common translation-invariant open realization at all lengths, quotient the span of reachable columns \(T^w b\) by columns annihilated by all \(a^\top T^u\). Its dimension is the rank of the word Hankel matrix \((a^\top T^{uw}b)_{u,w}\). Concatenation preserves the null space. Two minimal realizations are intertwined by sending each reachable column to the column with the same word, since the relations are exactly the Hankel relations. This proves uniqueness up to one similarity. For the strong edge model with positive boundaries the span and testing spaces are full by individual edge letters, or by the empty word for a singleton.

On a strong cyclic support the same similarity conclusion holds from all periodic amplitudes at minimal size \(n\). Products of positive length span all matrix units by paths. The trace pairing of two such words has rank \(n^2\), so the second realization spans the full matrix algebra too. Matching words preserves linear relations by the nondegenerate trace pairing, and preserves multiplication. An automorphism is inner here. For the images \(F_{ij}\) of matrix units take \(0\ne v=F_{11}v\). The vectors \(F_{i1}v\) form a basis by the matrix-unit relations. In unital gauge any intertwiner has scalar positive square up to the choice of direction, since fixed matrices of the original unital transfer are diagonal harmonic functions, hence scalar by the maximum principle. The remaining similarity is unitary. For a reducible periodic tensor invisible upper triangular blocks can remain. No uniqueness for arbitrary such blocks is implied. Similarity acts on the doubled transfer by similarity through \(X\mapsto GXG^*\), and cancels at every contracted bond.

### 2.1. Operators and forbidden rings

On a chain of vertex registers use the diagonal matrix product operator (MPO)
\[
 \mathcal W_L(W)|x_1\cdots x_L\rangle=
  \prod_{i<L}W_{x_i x_{i+1}}\,|x_1\cdots x_L\rangle,\qquad
 R^x=e_x W_{x,*}.                                                   \tag{2.5}
\]
The first row boundary is \(\mathbf1^\top\), the last tensor is \(e_x\), and tracing the homogeneous bulk adds the closing bond. For \(A\) this is the commuting product of legal-pair projections. Applied to a product of uniform vertex states it gives the equal-amplitude walk state up to normalization. Its short periodic versions vanish. On any chain or lattice with oriented constraint edges, copy each vertex variable to its incident bonds and multiply these factors. A bond factorization of \(A\) gives a projected entangled pair state (PEPS) with bond \(\operatorname{rank}_{\mathbb C}A\). Every directed short circuit of constraint edges kills the contraction. The same bond is necessary on a single isolated constraint by matrix rank.

The exact open operator Schmidt rank at cut \(k\) is the rank of \(W\) restricted to rows admitting a positive prefix ending there of length \(k-1\) edges and columns admitting a positive suffix of length \(L-k-1\) edges. In fact the flattening factors through this submatrix with nonzero disjoint-support columns and rows on the two sides. For \(W=M\) every rank is \(n\), since \(\det M\equiv1\bmod q\). The shift thus removes even singular adjacency bottlenecks. Products of \(k\) bulk letters have outside factors \(e_i W_{j,*}\) for paths of length \(k-1\). For invertible \(W=M\) these form a basis exactly at full reachability. The bulk transfer first outputs \(\operatorname{Diag}(\operatorname{diag}(WXW^*))\), then evolves by the entrywise square of \(W\). Every nonnegative diagonal is attainable at the first step by invertibility. Hence both indices are the least \(k\ge1\) with \(M^{k-1}>0\), including \(k=1\) on one vertex. This differs by one site from the edge convention on a nonsingleton strong graph.

## 3. Transfer under substitution

Let \(J_0\) have the child indicators as columns, \(D_0=\bigoplus_i A_{H_i}\) and \(B\) also denote base adjacency. Formal power series suffice throughout. For \(W=\alpha I+\beta A\) put
\[
 R=\bigoplus_i (I-z(\alpha I+\beta A_{H_i}))^{-1},\quad
 F=J_0^\top R J_0,\quad C=z\beta B .                                  \tag{3.0}
\]
**Theorem 3.1 (boundary contraction).** The entire endpoint transfer and determinant are
\[
 \begin{split}
 (I-zW)^{-1}&=R+RJ_0(I-CF)^{-1}C J_0^\top R,\\
 \det(I-zW)&=\det(R^{-1})\det(I-CF).                              \tag{3.1}
 \end{split}
\]
In the first formula the two outer \(R\)'s retain the endpoints. Replacing a completely traversed child by \(F_{ii}\) is exact. The rule is associative even for unequal children and selected boundary vectors.

**Proof.** The adjacency is \(D_0+J_0BJ_0^\top\). Expand in the number of joins, with an arbitrary internal run before, between and after them. A fully traversed child has both ends summed. This gives the geometric series in (3.1). For the determinant factor out \(R^{-1}\) and use \(\det(I-XY)=\det(I-YX)\), obtained by eliminating either diagonal identity block of a two-by-two block matrix with off-diagonals \(X,Y\). Nested contractions group the same walks by their successive maximal runs. Multiplication by external vectors commutes with this grouping. \(\square\)

Take \((\alpha,\beta)=(0,1),(1,q),(1,q^2)\) for the walk, the shifted walk and the squared-weight bulk of (2.5). Coefficient extraction computes every rank and spectrum in (2.2). For injectivity one may use Boolean coefficients. This is also a finite decision rule for infinity, since a repeated support of a power forces the subsequent supports to repeat by Boolean multiplication.

For regular children with both degrees \(e_i\) and orders \(h_i\), \(F_{ii}=h_i/(1-z(\alpha+\beta e_i))\). On child constants the adjacency is \(\operatorname{Diag}(e_i)+B\operatorname{Diag}(h_i)\). Each child contrast space of sum zero carries its internal adjacency alone. This follows by applying the joins to a constant and a contrast. In a homogeneous tower of interval factors of sizes \(n_1,\ldots,n_s\), from root to leaf, write \(h_j=\prod_{a>j}n_a\), \(e_j=(h_j-1)/q\) when all factors are tight. The constant eigenvalue is \((\prod n_a-1)/q\). The other eigenvalues are
\[
 e_j+h_j\sum_{b=1}^{d_j}\zeta^{b},\quad
 \zeta^{n_j}=1,\quad \zeta\ne1,\qquad
 \text{each listed }\prod_{a<j}n_a\text{ times}.                    \tag{3.2}
\]
Indeed Fourier characters diagonalize the cyclic shifts, and the constant degree recursion is \(e+d h\). Shifting sends each scalar \(\lambda\) to \(1+q\lambda\). In a homogeneous tight tower of depth at least two the unshifted index is exactly \(g\). For different root slots choose a base path of length at most \(q\), and for identical slots choose a \(g\)-cycle through the slot (one step one and \(q\) steps \(d_1\)). Pad the first path to length \(g\) by internal moves at the start, possible since each child is sinkless. The last join can choose the requested endpoint. Equation (2.4) gives sharpness. The diameter is \(q\) by induction on the children and the base, using two different slots at distance \(q\).

## 4. Spatial entanglement and orientation

Two binary registers \(x_i,y_i\) live at each vertex. For a binary arc matrix \(B\) define a normalized character state and its opposite transition by
\[
 |B\rangle=2^{-n}\sum_{x,y\in\mathbb F_2^V}(-1)^{x^\top B y}|x,y\rangle,
 \quad R=|B\rangle,\quad L=|B^\top\rangle,\quad
 \rho_S^{LR}=\frac{\operatorname{Tr}_{T}|R\rangle\langle L|}{\langle L|R\rangle},
 \quad T=V\setminus S.                                             \tag{4.1}
\]
We write the right and left vectors as \(|R\rangle,|L\rangle\) in contractions. The single layer uses \(B=A\). The **return-resolved** state uses independent registers for the two layers
\[
 B_0(i,j)=A_{ij}[(A^q)_{ji}>0],\qquad B_1=A-B_0.                    \tag{4.2}
\]
Thus \(B_0\) records membership in a first allowed cycle. Transposition commutes with the split. Each arrow uses the factor \((-1)^{x_i y_j}\), a rank-two bond obtained by copying \(x_i\) and evaluating the sign at the head. Each edge uses only its own layer. Local projections identify all copies of a bit. This gives a PEPS of uniform bond two, minimal for a graph with any edge since some single-vertex cut is entangled. For an edgeless graph bond one suffices. Products of layers multiply spectra and ranks.

**Theorem 4.1 (cut formulas).** In this section ranks of binary coefficient matrices are over \(\mathbb F_2\). Write \(s=|S|\), \(D=B+B^\top,\ r=\operatorname{rank}D\), and
\[
 b_S=\operatorname{rank}B_{ST}+\operatorname{rank}B_{TS},\qquad
 K_S=\{(x,y):B_{ST}^\top x=0,\ B_{TS}y=0\}.                         \tag{4.2a}
\]
The Hermitian reduced density \(\rho_S^{RR}\), with \(a=(x,y),a'=(x',y')\) on \(S\), is
\[
 2^{-2s}(-1)^{x^\top B_{SS}y+x'^\top B_{SS}y'}[a+a'\in K_S].
                                                                    \tag{4.3}
\]
Its rank is \(2^{b_S}\) with flat positive spectrum, so every Rényi entropy including Shannon's is \(b_S\log2\). For \(H=D_{TT}\), \(d_T=\operatorname{rank}H\), set
\(u=B_{TS}y+B_{ST}^\top y'\), \(v=B_{ST}^\top x+B_{TS}x'\).
The transition entry vanishes unless \(u,v\in\operatorname{im}H\). Otherwise, with any \(Hz=u\), it is
\[
 \rho_S^{LR}(a,a')=
 2^{r-2s-d_T}(-1)^{x^\top B_{SS}y+x'^\top B_{SS}^\top y'+v^\top z}.
                                                                    \tag{4.4}
\]
For \(k\ge1\) let \(P_k\) shift replica indices cyclically at sites in \(S\), fixing those in \(T\). Then
\[
 \operatorname{tr}((\rho_S^{LR})^k)=
 2^{kr-\operatorname{rank}\left(I_k\otimes B+
           P_k^\top(I_k\otimes B^\top)P_k\right)}.                    \tag{4.5}
\]
These integers or dyadic rationals determine the whole eigenvalue multiset. A second Hermitian convention, the normalized square \(\rho\rho^*/\operatorname{tr}(\rho\rho^*)\) for \(\rho=\rho_S^{LR}\), also has flat positive spectrum. Its rank is \((\operatorname{tr}(\rho\rho^*))^2/\operatorname{tr}((\rho\rho^*)^2)\).

**Proof.** Summing a binary character gives the full cardinality for the zero character and zero otherwise, by translation by any vector on which a nonzero character is negative. In particular \(\langle L|R\rangle=2^{-r}\). For equal layers the exterior sums impose exactly the two kernel conditions in (4.3). Conjugating away the internal signs leaves a constant block on each coset, proving the rank and spectrum. For opposite layers the exterior exponent, apart from the two internal terms, is \(X^\top HY+X^\top u+v^\top Y\). First sum over \(X\), then over the affine solution space of \(HY=u\). Its direction is \(\ker H\), with orthogonal complement \(\operatorname{im}H\) since \(H\) is symmetric. This gives (4.4), including independence of the solution. Sewing \(k\) copies by the trace identifies the left labels with the shifted right labels. The combined exponent has exactly the matrix in (4.5). The same character sum and the \(k\) overlap denominators give the formula. If \(p_k\) denotes this trace, start at \(e_0=1\) and compute \(j e_j=\sum_{k=1}^j(-1)^{k-1}e_{j-k}p_k\) through \(j=4^s\) by logarithmic differentiation of \(\det(I+t\rho)\). The coefficients determine the spectrum even for defective matrices.

For the last assertion choose a linear inverse on \(\operatorname{im}H\) in (4.4). The resulting matrix has constant modulus on a linear subspace of row-column pairs and a quadratic sign. Two nonempty row fibers in this subspace are cosets of the same column subspace, hence disjoint or identical. On identical fibers the sign quotient is a constant times a character of that column subspace. The rows therefore are orthogonal or proportional and have equal norms. The differences giving proportionality form a fixed subspace of row differences, since both identical support and vanishing of the linear part of the sign quotient are linear conditions on the difference. All nonempty proportionality classes have equal size. Their Gram blocks have one equal positive eigenvalue each. This proves flatness and the trace formula. \(\square\)

**Regional injectivity of the PEPS.** In the copy-at-tail convention fix each crossing bond to a virtual bit and contract the region \(S\). The resulting map from all free crossing bits into its physical space is injective precisely when, in each layer, no vertex in \(S\) emits two crossing arrows or receives two crossing arrows. Indeed two emitted copies of the same bit allow an inconsistent assignment mapping to zero. Two received signs at the same target see only their parity, giving repeated columns. Conversely all emitted constraints now fix different \(x\)'s and all received signs are distinct characters on free \(y\)'s. Remove the internal signs by a physical diagonal unitary. The columns are then nonzero and orthogonal by disjoint support or character orthogonality. Applying the same argument to \(T\) describes exactly when the Schmidt rank saturates the product of all crossing bond dimensions. A regional injectivity statement depends on the chosen region. There is no intrinsic one-dimensional blocking length for an unordered PEPS. Invertible changes on individual virtual edges cancel against their inverses at the other ends and preserve these ranks.

### 4.1. Geometry of cuts

For a contiguous interval cut of smaller side \(s\) in \(I(qd+1,d)\) the single layer satisfies
\[
 b_S=2\min(s,d).                                                     \tag{4.6}
\]
The last \(\min(s,d)\) rows of the smaller arc have a triangular minor with diagonal ones. Label the smaller side \(0,\ldots,s-1\). If \(s<d\), take columns \(d,\ldots,d+s-1\). If \(s\ge d\), take columns \(s,\ldots,s+d-1\). Other rows cannot reach across when \(s>d\). Reflection gives the other direction. Every step \(a\le d\) belongs to a \(g\)-cycle because \(qd+1-a\) is a sum of \(q\) steps between one and \(d\). Thus (4.6) holds also with (4.2). For fixed \(q\) a balanced cut scales linearly with \(n\). For bounded interaction range \(d\) the cost stays bounded by the two boundary strips. The same proof works for \(N>qd\) in the single layer. The word “area” refers to the stated geometry.

Across a substitution, complete child unions have exactly the cut ranks of the base, because repeated rows and columns do not affect rank. For arbitrary split children the crossing matrix is the direct sum of their internal rectangular cuts plus \(J_S B J_T^\top\), where the two \(J\)'s are the restricted indicator matrices and \(B\) here is the base adjacency. At the amplitude level the join exponent uses only the parities \(\sum_{x\in H_i}x_x,\sum_{x\in H_i}y_x\) of each child. Keeping these two bits at every node is an associative spatial contraction. For the resolved layers color a join by its base color and an internal arc by its child color. Indeed any mixed \(g\)-cycle has exactly \(g\) changes and no stays. On tight interval towers all edges are therefore in layer zero.

For a fixed list of repeated tight factors, take a balanced consecutive union of whole top children. Its entropy is the constant given by (4.6) at the root. Take instead one point in each of \(m\) bottom intervals of the same fixed order \(h\). The outgoing cut has rank \(m\). Subtract the column of an internal nonsuccessor different from the chosen point from that of an internal successor. All other rows cancel and the chosen row gives one. Likewise for the incoming cut. Such choices exist since \(h-1\ge2d\). The entropy is exactly \(2m\log2=(2\log2/h)n\). This gives a bounded law and a volume law in the same tower. A contiguous prefix in the hierarchical order splits at most one child per level. Applying the rectangular sum bound at every level bounds \(b_S\) by twice the sum of the arities along that branch, logarithmic in \(n\) for bounded arities. These comparisons specify both the cut and the growth parameter.

### 4.2. A defective transition with extensive Hermitian entropy

**Theorem 4.2.** On the directed cycle \(C_{3m}\), \(3m>q\), keep vertices \(3j,3j+1\) and trace out \(3j+2\). Put \(h=4^m,\ c=2^{m-\gcd(m,2)}\). The Hermitian density has \(h\) positive eigenvalues \(1/h\). The transition has one eigenvalue one and all other eigenvalues zero, with \(h-1\) nilpotent blocks of size two. Its \(h\) nonzero singular values are all \(c\).

**Proof.** The two crossing matrices are partial permutations of rank \(m\). The binary radical of \(A+A^\top\) consists of period-two vectors and has dimension \(\gcd(m,2)\). Group the retained bits as \(u_j=(x_{3j},y_{3j+1})\), \(v_j=(x_{3j+1},y_{3j})\). Let \(\phi(u)=2^{-m}(-1)^{\sum_j u_{j1}u_{j2}}\) and \((Uu)_j=(u_{j+1,1},u_{j-1,2})\). The traced vertices form an independent set. Formula (4.4) gives
\[
 \rho(u,v;u',v')=c\,\phi(u)[v=Uu']\phi(v').                         \tag{4.7}
\]
It has \(h\) disjoint rank-one blocks between orthogonal spaces with norm \(c\). Its square has entries \(c^2\phi(u)\phi(U^{-1}v)\phi(Uu')\phi(v')\), hence rank one. The trace is one. This forces a single nonzero eigenvalue one, and all zero blocks have size at most two. Counting rank proves the assertion. The cycle is strong and prime since an exterior predecessor of a proper module has just one successor. \(\square\)

Thus all positive integer power traces are one, although the usual entropy is \(2m\log2\) and the trace norm is \(hc\). In a reversible comparison with \(B=B^\top\) the two vectors coincide, and a transition is positive semidefinite with no nilpotent block. This comparison concerns the symmetrized tensor, not a new admissible graph with digons. The example also works in (4.2) because the entire cycle has a single color.

### 4.3. The score itself as a spatial MPO

There is also an operator on one qubit per vertex whose one-particle action is literally \(M\). Write \(|i\rangle\) for the occupation string with its only one at \(i\) and extend by zero off the one-particle sector. Give both its input and output bits at a vertex to the same side of the cut. Set
\[
 \widehat M=\sum_{i,j}M_{ij}|i\rangle\langle j|,\qquad
 Z=n+q^2|E|,\qquad R=\operatorname{vec}\widehat M,\quad
 L=\operatorname{vec}\widehat{M^\top}.                               \tag{4.8}
\]
On each nontrivial cut its minimal open operator bond in that ordering, at that cut, is
\[
 2+\operatorname{rank}_{\mathbb C}A_{ST}
      +\operatorname{rank}_{\mathbb C}A_{TS}.                        \tag{4.9}
\]
The Hermitian cut probabilities are the two numbers \(\|M_{SS}\|_F^2,\|M_{TT}\|_F^2\) and the positive squared singular values of \(qA_{ST},qA_{TS}\), all divided by \(Z\). On the retained side, in the sectors with both occupations, neither, output only and input only, the opposite transition is
\[
 \rho_S^{LR}=\frac1n\left(
 |\operatorname{vec}(M_{SS})\rangle\langle\operatorname{vec}(M_{SS}^\top)|
 \ \oplus\ |T|\ \oplus\ q^2 A_{ST}A_{TS}
 \ \oplus\ q^2 (A_{ST}A_{TS})^\top\right),                            \tag{4.10}
\]
extended by zero. The bra in the first block vectorizes the transposed matrix. In particular for \(1\le 2k\le q\),
\[
 \operatorname{tr}((\rho_S^{LR})^k)=(|S|/n)^k+(|T|/n)^k.               \tag{4.11}
\]

**Proof.** For \(i,j\in S\) the right vector on \(T\) is vacuum and the retained vector is the indicated vectorization. For \(i,j\in T\) the roles reverse. Crossing terms have one excitation on each side with complementary input and output labels. These four summands have mutually orthogonal supports on both sides, giving the singular list and (4.9). The prefix factorization in §2 applied after vectorization constructs the MPO simultaneously at these bonds. Equivalently, its individual matrix units use \(|0\rangle\langle0|\) at every unmarked site and the indicated input and output bits at marked sites. For opposite layers the overlap is \(\operatorname{tr}M^2=n\) by freeness, and likewise on each diagonal block. Contracting the crossing terms gives the two products in (4.10). The traces of their \(k\)-th powers count alternating closed walks of length \(2k\), proving (4.11). The first possible nonzero correction at any order is exactly \(2q^{2k}\operatorname{tr}((A_{ST}A_{TS})^k)/n^k\). It is positive precisely when there is such an alternating closed walk. \(\square\)

The triangular interval minors and the private-column subtraction in §4.1 work over \(\mathbb C\) too. Thus (4.9) gives \(2+2\min(s,d)\) on consecutive tight-interval cuts and \(2+2m\) on the dispersed tower cuts. In this encoding the entropy is at most logarithmic in the order, since the vector carries only two occupation marks. The extensive entropy in §4.1 uses the many-body character state. The collision theorem below specifies exactly which spatial data it retains.

## 5. A parent Hamiltonian at the first allowed return

Use \(L\ge3\) vertex sites on a ring. Write \(Q_k\) for the diagonal penalty for a forbidden pair at \(k,k+1\). For neighbors \(a,b\) of site \(k\) put \(F(a,b)=O_a\cap I_b\). On that middle space let \(P_k\) average over the legal letters and let \(h_k=I-P_k\). Extend \(h_k\) by zero on illegal middles, so \(P_k=I-h_k\) is identity there. These are three-site orthogonal projections controlled by the neighbor labels. Define
\[
 H_L=\sum_k(Q_k+h_k),\qquad
 \mathscr C_L=\{(x_0,\ldots,x_{L-1}):x_i\to x_{i+1\bmod L}\}.         \tag{5.1}
\]
The same constraints on an open path, omitting terms with absent neighbors, give an open parent. The diagonal part alone has exactly the legal word basis at zero. One may use edge letters instead, imposing the commuting pair penalties for a mismatch of consecutive endpoints. On the matching sector the vertex change is a replacement of two adjacent edges with fixed outside endpoints.

**Theorem 5.1 (degeneracy and energy).** Join legal rooted words that differ at one site. On a nonempty legal sector the kernel of \(H_L\) has one normalized uniform vector per connected component of this graph. The periodic vertex state of (2.5) belongs to the kernel. Write \(\lambda_L\) for the least positive eigenvalue on the legal sector, taking \(\infty\) if absent. For \(L=g\) and \(\mathscr C_g\ne\varnothing\) the full gap is
\[
 \min(\lambda_g,\eta),\qquad
 \eta=\begin{cases}
 1&\mathbf1^\top A^{g-1}\mathbf1>\operatorname{tr}A^g,\\
 2&\text{otherwise}.
 \end{cases}                                                       \tag{5.2}
\]
Each active word at \(g\) is a rooted simple chordless \(g\)-cycle. A nonvacuum zero mode exists at this length exactly when the girth is \(g\).

**Proof.** All terms are positive projections. The pair constraints give legality and \(h_k f=0\) gives constancy on each legal replacement fiber. This proves the kernel statement and frustration freeness whenever a legal word exists. Each term preserves the entire pattern of violations, since a nontrivial change requires two legal adjacent bonds and keeps them legal. The uniform vector on a fixed nonempty pattern is killed by every \(h_k\). Hence the minimum energy there is its number of violations. One violation is possible exactly when an open \((g-1)\)-edge path fails to close. Replacing a letter of a legal \(g\)-word by the previous letter produces a loop and a forbidden shortcut, since a shortcut would close in \(g-1\) steps. Thus two violations are always attainable. Repetition or a chord would give a short return. This proves (5.2). On any nonsingleton component take a varying coordinate function centered there and extend by zero. Every term except its own update kills it, so \(\lambda_L\le1\) whenever finite. \(\square\)

If no such ring exists, the active ring has no zero vector other than zero. For an always frustration-free model add one vacuum symbol, allow only vacuum-vacuum and old legal bonds, keeping the same rule. This adds exactly one all-vacuum ground vector. The open case has the identical component proof, fixing the endpoints when their updates are omitted and using the one-neighbor fibers when they are included. These qualifications avoid normalizing a vanishing MPS.

**Theorem 5.2 (gap under arbitrary substitution).** Use \(L=g\), child sizes \(h_i\) and write \(c(Y)\) for the number of legal replacement components in \(Y\). On the legal base words use weight \(\prod_k h_{i_k}\) and conditional resampling proportional to \(h_i\) on the available middle labels. Write \(\lambda_B(h)\) for the least positive eigenvalue of this weighted sum of update penalties. Then
\[
 \begin{split}
 |\mathscr C_g(D)|&=\sum_i\operatorname{tr}A_{H_i}^{g}
             +\sum_{w\in\mathscr C_g(B)}\prod_k h_{w_k},\\
 c(D)&=\sum_i c(H_i)+c(B),\\
 \lambda_g(D)&=\min\big(\{\lambda_g(H_i)\}_i,\lambda_B(h),\epsilon\big),
 \quad
 \epsilon=\begin{cases}1&\text{some base word visits a child of size }>1,\\
 \infty&\text{otherwise}.\end{cases}                                \tag{5.3}
 \end{split}
\]
The minimum is over the displayed collection, with absent positive spectra valued at infinity.

**Proof.** An internal word cannot acquire one external letter, which would need a base digon. Every other legal word is transversal, with \(g\) different base vertices by freeness. Each base word gives a full product of child choices. Any base update lifts, and individual letters within their fibers can be chosen freely. This proves both counts.

Identify vectors with functions with counting inner product. Functions constant within each product fiber carry exactly the weighted operator in the statement, by counting legal microletters. In each fiber split the local function space at each site into constants and their orthogonal complement. Group the resulting spaces by the set of sites carrying a mean-zero factor. At such a site resampling kills the factor and the penalty acts as identity. At all other sites the update preserves this decomposition since legal macro choices depend only on macro neighbors and all microletters in a chosen child are available. In particular the mean-zero positions and their labels there stay fixed. The sector with \(a>0\) such positions has energy at least \(a\). If a nonsingleton child occurs, a mean-zero function of its letter at one site, extended by zero when that site has a different child, has energy exactly one. All other penalties kill it. Internal sectors are unchanged, proving (5.3). \(\square\)

### 5.1. The interval solution

In \(I(n,d)\), \(n=qd+1\), a legal \(g\)-word advances exactly \(n\), since \(gd<2n\). Its steps are \(d-s_k\) with \(s_k\ge0,\ \sum s_k=d-1\). In particular
\[
 |\mathscr C_g|=n\binom{d+g-2}{g-1},\quad
 c=\begin{cases}n&d=1,\\1&d\ge2,\end{cases}
 \qquad
 \lambda_g\big(I(2q+1,2)\big)=1-\cos\frac{2\pi}{g(2q+1)}.           \tag{5.4}
\]
For the count choose a starting letter and a weak composition. Updating a middle redistributes the adjacent two deficiencies uniformly with fixed sum. Their step sum is determined as an integer since \(2d<n\), and every redistribution is allowed. With starting letter fixed one can collect all units at the first site of the deficiency path and redistribute them. If a unit exists, pass it once around the circular list. Each switch increases the intervening vertex by one, including the starting vertex once, and leaves the final composition unchanged. This proves connectivity. At \(d=1\) all words are isolated. At \(d=2\) one token travels in a cycle of exactly \(gn\) states by the preceding translation. The two possible moves each contribute half the difference to the neighboring value. Thus the operator is \(I-(S+S^*)/2\) for cyclic shift \(S\). The characters of that shift give (5.4).

For any homogeneous tower with every factor \(I(2q+1,2)\), all sibling sizes agree at each node. The weighted base update agrees with the original one. Equations (5.2)–(5.4) give the same gap at all depths and \(\sum_{j=0}^{s-1}(2q+1)^j\) ground states at depth \(s\). For other widths (5.3) is an exact finite spectral recursion. Explicitly a base eigenvalue calculation uses rows indexed by the above compositions and starting labels, adding \(I\) minus the conditional averaging matrix for each adjacent pair, including the change to the starting label at the seam. Taking the smallest positive root of its characteristic polynomial needs no mixing approximation.

### 5.2. Dissipative parents

On the invariant legal space take the jumps, written locally on a triple, and all on-site dephasing projections
\[
 J_{abvu}=|a\rangle\langle a|\otimes |v\rangle\langle u|
             \otimes |b\rangle\langle b|/\sqrt{|F(a,b)|},
 \quad u,v\in F(a,b),\ u\ne v,\qquad
 \mathcal L(X)=\sum_J\big(JXJ^*-\tfrac12(J^*JX+XJ^*J)\big).           \tag{5.5}
\]
Sum over sites. The switch jumps omit self-transitions, since those projections would introduce additional dephasing. A singleton fiber contributes no switch. This is a trace-preserving Lindblad generator. On populations it acts as minus the legal Hamiltonian, by summing the arrival and departure terms. It is unital by pairing opposite jumps. Off-diagonal matrix units span an invariant subspace since each jump is a scaled partial injection on legal words. Dephasing there costs the Hamming distance, at least one. For any unital set of jumps the real Hilbert–Schmidt form is \(-\tfrac12\sum_J\|[J^*,X]\|_2^2\), by expansion and \(\sum JJ^*=\sum J^*J\). Hence the stationary operators are precisely the diagonal component sums, and the decay gap (least positive negative real part) is \(\lambda_L\) whenever that number is finite. Each component's uniform diagonal state is stationary separately for each local resampling generator. On the bare \(g\)-cycle only dephasing acts on distinct rooted words, at rate \(g\) since they disagree everywhere.

For a termwise frustration-free, non-self-adjoint generator one can add the local terms \(-\mathrm i[D_k,X]\) with real diagonal one-site \(D_k\). Each of them annihilates every stationary component density. Their Hilbert–Schmidt real part vanishes, so the population gap and the preceding decay bound persist. The switch generator is self-adjoint by adjoint pairing. The added skew-adjoint part is nonzero whenever the summed diagonal distinguishes two legal words, as can be arranged by a single site projector. This gives a non-self-adjoint parent with the same stationary space.

For the width-two interval replace the nontrivial switches by jumps with rates \(p,1-p\) in the two token directions, \(0<p<1,\ p\ne1/2\), using square roots as amplitudes. These are still local since the two deficiencies are read from the triple. Keep dephasing. Every word has equal total incoming and outgoing rate one, so the generator remains unital. Its population eigenvalues, up to ordering, are
\[
 p e^{i\theta}+(1-p)e^{-i\theta}-1,\qquad
 \theta=2\pi j/(gn),\quad 0\le j<gn.                               \tag{5.6}
\]
The shift diagonalization proves this formula. There are nonreal eigenvalues, a unique stationary density and the same real gap as in (5.4) by the off-diagonal bound. The biased generator is globally stationary on the uniform population. Separate stationarity of each directed switch is not required.

## 6. Two local tests for the weighted game

Here \(U\) is a nonempty induced vertex set. All columns of the original graph are tested. We first isolate a rigidity principle. If a row law \(p\) is positive exactly on \(U\), is feasible at one and has strictly slack columns outside \(U\), then
\[
 v=1\ \Longleftrightarrow\
 M_U^\top p_U=\mathbf1,\quad w_U=M_U^{-1}\mathbf1>0,\quad
 M_{V\setminus U,U}w_U\ge\mathbf1.                                  \tag{6.1}
\]
At equality the primal is unique, and so is the dual among laws supported on \(U\). Indeed an attaining input is supported on \(U\) by strict slack, and all rows in \(U\) bind by positivity of \(p\). No coordinate of \(M_U^{-1}\mathbf1\) vanishes since \(\operatorname{adj}(M_U)\mathbf1\equiv\mathbf1\bmod q\). Now all columns of \(U\) bind by pairing. Conversely the column identity normalizes \(w_U\), giving an attaining input. Strict inequality in every exterior row forces every optimal dual onto \(U\), hence full uniqueness. One should not infer the latter from exterior column slack alone.

### 6.1. A polar transfer and its equality algebra

Choose a nonzero zero-one submask \(C\le A_U\) whose complex row and column spaces coincide, with no zero coordinate on that common space. This is discrete data. Let \(V_0:\mathbb C^r\to\mathbb C^U\) be an orthonormal frame for the space. Let \(Q\) be the unitary polar factor of \(V_0^*C^\top V_0\), invertible since its kernel on the common space is zero. Use the following MPS and compressed score observables
\[
 \begin{split}
 f_i&=V_0^*e_i,\quad F_i=f_i f_i^*,\quad \ell_i=\|f_i\|^2,\qquad
 K_i=QF_i/\sqrt{\ell_i},\qquad \Phi(X)=\sum_{i\in U}K_i^* X K_i,\\
 G_j&=\sum_{i\in U}(M_{ij}-1) F_i,\qquad j\in V .                   \tag{6.2}
 \end{split}
\]
Since \(F_i^2=\ell_iF_i\), this normalization gives \(K_i^*K_i=F_i\) and \(K_iK_i^*=QF_iQ^*\). Both Kraus sums are identity by \(\sum F_i=I\). The maximally mixed bond is stationary and the emitted law is \(\ell_i/r\). The frame changes all matrices by the same unitary similarity. No positive law is supplied to the test.

**Theorem 6.2 (exponential transfer certificate).** For each \(j\) require a Hermitian matrix \(H_j\) with
\[
 \Phi(2^{H_j+G_j})\preceq 2^{H_j}.                                   \tag{6.3}
\]
For \(j\notin U\) require a nonzero difference. Then \(v\le1\). Equality holds precisely when the last two input conditions in (6.1) hold and
\[
 (H_j+G_j)K_i=K_i H_j\qquad (j,i\in U).                             \tag{6.4}
\]
In particular, if the graph on the frame vectors joining nonorthogonal pairs is connected and some internal \(G_j\ne0\), passage implies strict inequality.

**Proof.** We give the compression argument including strictness. Stack the \(K_i\)'s to an isometry \(J\), so \(\Phi(Y)=J^*(\bigoplus Y)J\). For a positive definite operator \(Z\) and \(t>0\), the upper block of \((Z+tI)^{-1}\) in the splitting at \(\operatorname{im}J\) is the inverse Schur complement \((A-BD^{-1}B^*)^{-1}\) for blocks \(A,B,D\) of \(Z+tI\). This dominates \(A^{-1}\) and agrees only when \(B=0\), by positivity of \(D\). Integrating the scalar identity
\(\log x=\int_0^\infty ((1+t)^{-1}-(x+t)^{-1})\,dt\)
gives \(\Phi(\log Y)\preceq\log\Phi(Y)\), with equality exactly when the stacked range reduces \(\bigoplus Y\). The same integral and inverse order prove monotonicity of log. Equality of logs forces equality of the original matrices by exponentiation.

Apply these two inequalities to (6.3) and take traces. Trace preservation gives \(\operatorname{tr}G_j\le0\), strictly if the difference in (6.3) is nonzero, since a nonzero positive difference of logs has positive trace. Thus \(p_i=\ell_i/r\) on \(U\), zero elsewhere, works. At trace equality both positive errors vanish. Reduction of the stacked range and equality of the compression give (6.4) by taking the logarithm on that range. Conversely (6.4) implies equality of the compression by exponentiating the intertwiner and implies trace equality. Apply (6.1).

In (6.4) the right covector of the rank-one \(K_i\) forces \(f_i\) to be an eigenvector of \(H_j\) and \(Qf_i\) to be an eigenvector of \(H_j+G_j\) of the same eigenvalue. Nonorthogonal vectors of a Hermitian matrix with this property have the same eigenvalue. Connectivity and spanning make both matrices the same scalar, proving the final assertion. \(\square\)

**Theorem 6.2a (complete rigidity of a saturated mask).** If (6.3) passes and \(v=1\), then the mask \(C\) itself is a cyclic list of independent cells with precisely all joins to the next cell. The cells can be recovered as the equal rows of \(C\). In particular their number is \(r\ge g\). The induced graph on \(U\) may have additional arcs, even inside those cells.

Conversely, for any such cyclic mask let \(s_j(a)\) be the average of \(M_{ij}\) over tails in cell \(a\), and \(\mu_j=r^{-1}\sum_a s_j(a)\). Then there exist potentials passing the test exactly when \(\mu_j\le1\) for every \(j\), strictly outside \(U\). In this case \(v=1\) exactly when every internal \(\mu_j=1\) and the input conditions of (6.1) hold.

**Proof.** At equality all internal columns bind. By (6.4) every \(H_j\), for \(j\in U\), has the spanning vectors \(f_i\) as eigenvectors, and
\[
 H_j+G_j=QH_jQ^*,\qquad [H_j,F_i]=0 .                               \tag{6.4a}
\]
The \(H_j\)'s commute because they have a common spanning eigenfamily. Their conjugates commute too. Expanding the latter commutators and using the second identity shows that all internal \(G_j\)'s commute. Since \(I+G_j=\sum_i M_{ij} F_i\) and \(M_U\) is invertible, all \(F_i\)'s commute. Two commuting positive rank-one matrices have equal or orthogonal ranges, by invariance of each other's range. This partitions the vertices into \(r\) classes of parallel frame vectors.

Two coordinates in one class are proportional on the entire common space. Some column of the binary mask is nonzero at the first coordinate, so proportionality forces the factor to be one. Thus the common space is precisely the class constants by dimension, and \(C\) is constant on every class rectangle because the row and column spaces coincide. Diagonal rectangles are zero by looplessness. In the normalized indicator basis every \(H_j\) is diagonal. The \(G_j\)'s span the traceless diagonal subspace. Indeed they are traceless, and together with \(I\) they span every \(F_i\), hence every diagonal matrix. By (6.4a) the map \(H\mapsto QHQ^*-H\) on diagonal matrices therefore has rank at least \(r-1\). It kills \(I\), so the \(H_j\)'s together with \(I\) span the whole diagonal space. Consequently \(Q\) normalizes that space, permuting its rank-one coordinate projections. Its permutation has only one orbit, since the kernel on diagonals has dimension one.

It remains to exclude additional mask entries. Let \(R=V_0^*C^\top V_0\) in the indicator basis and write \(Qe_a=\xi_a e_{\sigma(a)}\). Each entry \(R_{ba}\) is either zero or \(\sqrt{h_bh_a}\), with \(h_a\) the class size. The strictly positive diagonal of \(Q^*R\) forces \(R_{\sigma(a),a}>0\) and \(\xi_a=1\). If \(Q^*R\) had a nonzero off-diagonal pair at \(a,b\), their product would be
\(\sqrt{h_{\sigma(a)}h_bh_{\sigma(b)}h_a}\), precisely the product of the two diagonal entries. This contradicts positive definiteness of the principal two-by-two minor. Thus the polar permutation accounts for every rectangle. Distinct classes have distinct successor classes, and an actual cycle of length \(r\) lifts, giving \(r\ge g\).

For the converse the polar factor is the cyclic permutation. The emitted law is uniform on cells and uniform conditionally, proving necessity by the trace inequality including strict exterior slack. Solve \(H_j(a)-H_j(\sigma(a))=s_j(\sigma(a))-\mu_j\) by summing along the cycle. The right side has zero sum. These diagonal potentials make the left side of (6.3) equal to \(2^{\mu_j-1}2^{H_j}\). This proves sufficiency and (6.1) gives the equality criterion. \(\square\)

**Why the matrix inequality matters.** On \(I(qd+1,d)\) with \(d>1\) take \(C=A\). Its Fourier polynomial \(\sum_{s=1}^d z^s\) has no zero on the \((qd+1)\)-st roots since \(\gcd(d,qd+1)=1\). The frame can be the identity and the trace test is tight. But all rows are distinct and have more than one entry, so Theorem 6.2a rules out (6.3). Changing to the unit-step mask gives a cyclic permutation with exactly the same emitted law and a passing test. Thus the polar transfer can distinguish tensors even when every scalar column average agrees.

### 6.2. A one-sweep certificate from a ground vector

Choose \(L\ge g\) and a connected component of legal rooted \(L\)-words in \(D[U]\) under the updates of §5, using every vertex of \(U\) somewhere. Let \(\Omega\) be its normalized uniform ground vector, \(P_k\) the conditional projections there, and \(\mathcal T=P_{L-1}\cdots P_0\). Use the diagonal MPO
\[
 X_j(w)=\frac1L\sum_{k=0}^{L-1}M_{w_kj},\qquad
 m_j=\langle\Omega,X_j\Omega\rangle,\qquad
 b_j=\|\mathcal T X_j\Omega\|^2 .                                  \tag{6.5}
\]
The score MPO has bond at most two by multiplying upper unitriangular two-by-two matrices with upper entry \(M_{w_kj}/L\) and reading the upper right corner. The squared norm is the contraction of a sweep and its reflected copy. All entries of the conditional averages are rational.

**Theorem 6.3 (projection certificate).** Suppose
\[
 b_j\le m_j\quad(j\in V),\qquad
 b_j<m_j\ \text{or}\ m_j=0\quad(j\notin U).                          \tag{6.6}
\]
Then \(v\le1\). Equality holds precisely when \(\mathcal T X_j\Omega=\Omega\) for all \(j\in U\) and the last two input conditions in (6.1) hold. More quantitatively,
\[
 b_j=m_j^2+\|\mathcal T(X_j-m_j I)\Omega\|^2,\qquad
 v\le\max_j\sqrt{b_j}.                                               \tag{6.7}
\]

**Proof.** The occupation law \(p_i=L^{-1}\sum_k\Pr_\Omega(w_k=i)\) is positive exactly on \(U\), and \(m_j=(M^\top p)_j\). Both \(\mathcal T\) and its adjoint fix \(\Omega\). Resolving the swept vector along \(\Omega\) and its orthogonal complement gives (6.7). The hypothesis gives \(m_j^2\le m_j\), with exterior strict slack. A tight column forces the entire orthogonal part to vanish. Conversely the claimed swept vector has inner product one with \(\Omega\). Apply (6.1). \(\square\)

This criterion tests an ordered finite product of generally noncommuting projections. Replacing it by the infinite-time projection would lose the fluctuation term. Neither an unconstrained choice of a probability nor a limit of increasingly many sweeps is part of the hypothesis. In §7 the initial fluctuation is strictly positive in a binding column, yet a single sweep erases it.

**A strict distinction from testing the mean.** On the whole width-two interval, use the unique component at \(L=g\). By translation \(m_j=1\) for every column. Take a word whose unit step starts at site zero with value \(j\). Its vertex set is \(j+\{0,1,3,\ldots,2q-1\}\) modulo \(2q+1\). Evaluate \(g(X_j-1)\) on this word and the words obtained by moving its token one place backward and forward. The three values are \(0,q-1,0\), respectively. Indeed the start of the unit step changes by \(-2\) or \(+2\), and only in the backward word is \(j\) absent with both predecessors present. Update zero averages the original and backward words. Update one then averages the original with the forward word, which update zero left alone. No later update changes the value at the original word, since its other adjacent step pairs have zero total deficiency. The final value there is \((q-1)/4\), so (6.7) gives \(b_j>1\). This provides an obstruction at fixed sweep even though the marginal is optimal.

## 7. Prime separations at every cutoff

Let \(d,e\ge2,\ t\ge1,\ h=qe+1\), and choose one of the orders
\[
 N=qd+1\quad\text{or}\quad N=(q+1)d+1.                              \tag{7.1}
\]
In \(I(N,d)\) replace slot zero by \(W=I(h,e)[E_t,\ldots,E_t]\), where \(E_t\) is an independent set of order \(t\). Keep the other slots single. Call the resulting core \(U\), and its slots \(U_a\). For **each** individual \(x\in W\) add a private vertex \(z_x\) with exactly
\[
 x\longrightarrow z_x,\qquad z_x\longrightarrow 1,2,\ldots,d+1 .     \tag{7.2}
\]
Call this graph \(D(N,d,e,t)\). The whole matching in (7.2) lets \(t\) grow without leaving twin modules.

**Theorem 7.1.** The graphs (7.1)–(7.2) are strong, prime, nonnormal and irregular in both degrees. They pass Theorems 6.2 and 6.3. At the first order in (7.1) equality holds exactly for \(t=1\). At the second order \(v\le(1+qd)/N<1\). In the equality case the unique pair of optimal laws is identical on both sides, with mass \(1/N\) per slot, uniform inside it, and zero on the private vertices.

**Proof of the graph assertions.** The core is strong, and every new vertex lies on a passage out of it and back. Assign the new vertices slot zero. Each step advances at most \(d\) except possibly one of size \(d+1\), always paired on a closed walk with its own zero entrance. Thus positive total advance is at least \(N\) and at most \(d\) times the length. Zero advance leaves an internal walk, free by substitution. Slot 1 has large indegree, each \(z_x\) has indegree one and outdegree \(d+1\), and slot 1 has outdegree \(d\). Unequal degrees at a vertex distinguish the diagonals of \(A^\top A\) and \(AA^\top\).

For any \(N>2d\) the base interval is prime. In a proper nonempty module take \(i\) inside followed by \(i+1\) outside. All members must be in the \(d\) positions ending at \(i\), since they all send to \(i+1\). Lift this arc to a line, and let \(a\) be its earliest member. The exterior point \(a-d\) hits just \(a\) among the members, since \(N>2d\). Hence the module is a singleton. A module intersected with \(U\) is a core module. If that intersection meets multiple slots, its projection is a base module and meets every slot. No point of \(W\) can then be omitted, since it sends to slot 1 and misses the last slot. Thus it contains \(U\), forcing all private vertices. If the intersection contains at least two points only in \(W\), a private vertex of one is forced, and slot \(d+1\) distinguishes it from those points. If the core intersection is a singleton, a predecessor in a different nonzero slot exists since \(d\ge2\). It misses every private vertex and excludes a mixed module. Private pairs alone are split by their entrances. This proves primality.

**Proof for the polar transfer.** Take the submask \(C\) consisting of all joins of step \(d\) and nothing else. Its row and column spaces are the slot constants. In normalized indicators its transposed matrix is a weighted cyclic permutation, and the polar factor \(Q\) sends \(a\) to \(a+d\). This is one cycle by \(\gcd(N,d)=1\). The \(F_i\)'s are the slot coordinate projections divided by slot size. The transfer sends a diagonal function \(f\) to \(a\mapsto f(a+d)\). For column \(j\) let \(s_j(a)\) denote the average of \(M_{ij}\) in \(U_a\) and \(\mu_j=N^{-1}\sum_a s_j(a)\). Counting gives
\[
 \mu_j=\begin{cases}
 (qd+1)/N&j\in U\setminus W,\\
 \big(qd+(1+qet)/(ht)\big)/N& j\in W,\\
 q/(Nht)&j=z_x .
 \end{cases}                                                       \tag{7.3}
\]
Indeed the inner predecessor residues have \(et\) members, and a private column has just one core predecessor. Put \(G_j(a)=s_j(a)-1\). Define diagonal \(H_j\) by
\[
 H_j(a)-H_j(a+d)=G_j(a+d)-(\mu_j-1).                                \tag{7.4}
\]
The sum of the right sides vanishes, so one starting value determines a solution around the cycle. The left side of (6.3) is exactly \(2^{\mu_j-1}2^{H_j}\). This verifies the nonlinear test, with strict exterior slack. The emitted law is uniform per slot.

**Proof for the ground vector.** Use \(L=N\) on \(U\), with macro word advancing by \(d\) at every step. It visits each slot once. A legal update has two advances in \([0,d]\) adding to \(2d\bmod N\). Since \(2d<N\), both must equal \(d\). Every microletter in the intervening slot is available. The component is precisely the product of those slot sets. The single sweep is the projection onto its constant vector, giving \(b_j=\mu_j^2,\ m_j=\mu_j\). In a column \(j\in W\) the variable part is the score of a uniform letter of \(W\), divided by \(N\), with possible scores \(0,1,q\). At \(t=1\) and \(N=qd+1\) it has positive variance despite a binding mean. Without resampling, the squared norm would exceed one.

At \(N=qd+1,\ t=1\) the same slot law as input binds all core rows by the corresponding outdegree counts. The exterior rows score \(q(d+1)/N>1\). Apply (6.1) for uniqueness. When \(t>1\) the middle line of (7.3) is strictly below one, ruling out equality by (6.1). The other order follows from (7.3). \(\square\)

The two mechanisms have different dependencies. For instance delete all joins of step one in a tight outer interval while keeping step \(d\) and the private incidences. The step-\(d\) component and its sweep remain unchanged as a space and a projection, and the same mask still works with the smaller loads. In contrast the full interval mask in §6.1 fails at equality. The tests are sufficient and depend on their specified tensor data.

### 7.1. Precisely which earlier criteria fail

We compare predicates, since an exact minimax formulation cannot be beaten on a fixed graph. The following exclusions apply simultaneously to both new tests.

* **[Pillar 17, Theorem 4](../astra_datg17_quantum_digraphs_noncommutative_allq/report.md).** A doubly stochastic matrix pinned between two vertices and commuting with \(A,A^\top\) transports both degree vectors. Its pinned row is a point mass, forcing equality of the two degrees separately at the two roots. All-root transport, including its channel version by diagonal compression, fails here. The uniform dual also fails throughout the tight-order family. Slot 1 receives from all of \(W\), its private vertices and \(d-1\) other slots. Its unnormalized load is \(1+q(2ht+d-1)\), exceeding the order \(N-1+2ht\) by \((q-1)(2ht-1)\) at tight order. At the second order the excess is smaller by \(d\).
* **[Pillar 25, Theorem 7 and (25)](../astra_datg25_directed_hypergraphs_tensors_and_higher_spectral_allq/report.md).** One representative of each inner residue induces \(I(h,e)\) with a spanning unit-step cycle, hence its uniform law belongs to the cycle hull. The girth is \(g\). The probability of an ordered walk on \(k\) independent samples is \((e/h)^{k-1}>g^{1-k}\) for every \(k\ge2\). This defeats even the cycle-hull path bound and therefore the indicated upper relaxations of the path maximum. At \(N=(q+1)d+1\) every \(g\)-return is internal to \(W\), by the advance bound. Any mixture of their uniform laws charges slot 1 with load \(q>1\). Thus the first-return packing of Theorem 8 there also fails on this subfamily.
* **[Pillar 45, Theorem 6](../astra_datg45_directed_statistical_mechanics_cluster_leeyang_lll_allq/report.md).** The representative interval is pair-covered by its spanning cycle. A \(g\)-cycle of activity one intersects the spanning cycle of positive activity \((q/(h-1))^h\). Their two-vertex avoidance polynomial at negative activities is strictly negative. Even the sunflower grouping on this restriction fails. The spanning support cannot share a bag with any proper subset since each would need a disjoint nonempty petal. The two bags therefore still conflict and one has activity one. At tight order and \(t=1\), the positive acyclic-conditioning law of Theorem 7 there fails for every retention parameter strictly between zero and one. It has full support since the empty retained graph has positive probability, whereas our only optimal law vanishes on all private vertices.
* **[Pillar 52, Theorems 3, 5 and 7](../astra_datg52_directed_quantum_info_nonlocal_games_npa_allq/report.md).** No perfect level-one homomorphism to the directed \(C_g\) exists at either order. On an arc the synchronous vectors at matching shifted labels are identical. Indeed the joint table has zero entries off the permitted shift, so the matching inner product equals both squared norms by the common sum vector. A direct step two and its two unit steps between the same base representatives would force a row invariant by a one-place shift, impossible for orthogonal answers summing to a unit vector. At tight order and \(t=1\), (15)–(16) there require a law of full support since their \(c_i>0\), impossible by uniqueness. Even their unrestricted fractional array (26) fails, as shown next.

In that array \(\lambda_{bi}\ge0\) vanishes if \(b\in O_i\), has \(\sum_b\lambda_{bi}=q p_i\) and satisfies \(\sum_{i:j\in O_i}\lambda_{bi}\le p_b\) for each \(b,j\). Summing at a fixed \(j\) excludes \(b=j\) and gives a feasible dual. Hence \(p\) is forced to be the law in Theorem 7.1 in the equality case. The \(d\) slots preceding \(W\) see all of \(W\), so can use only \(b\notin W\). At every \(j\in W\) they demand \(qd/N=1-p(W)\), exhausting all such capacity. Every tail in \(W\) has an internal successor, and must therefore use only \(b\in W\). All these tails see slot 1, where they need \(qp(W)>p(W)\). This contradiction also excludes any sufficient construction of that array. We next separate from the optimized coherent condition itself in every block dimension at least two.

## 8. A coherent comparison with arbitrarily large multiplicities

**Theorem 8.1.** At \(N=qd+1\), for every \(d\ge2,\ t\ge1\) and
\(e\ge q\,2^{10000q+20}\), both certificates of §6 pass while the coherent threshold of [Pillar 52, (25)](../astra_datg52_directed_quantum_info_nonlocal_games_npa_allq/report.md) fails in every block dimension \(a\ge2\). This includes equality and strict scalar slack.

We use the four-coordinate obstruction of [Pillar 60, §3](../astra_datg60_grand_50pillar_synthesis_and_allq_strike3/report.md). Here the outer interval can have any width. We establish the cancellation on the core and then lift the strict inequalities through simultaneous replication and the matching of private exits. We include the estimates to specify the separation completely.

**Proof.** Write \(Z_K(S)=\operatorname{tr}\exp K[S]\), compressing first to the coordinates at \(S\). The predicate in question is \(\inf_K\max_i Z_K(V-i)/Z_K(O_i)\ge q\). It suffices to make every surplus \(qZ_K(O_i)-Z_K(V-i)\) positive.

First work on the unsplit core \(t=1\). Let \(k=10000q,\ c=11/10,\ b=\sqrt{(k^2-1)/2}\), and define
\[
 K=\begin{pmatrix}1&b&b&-12b/(k+1)\\
 b&0&-1&6\\ b&-1&0&6\\-12b/(k+1)&6&6&0\end{pmatrix},\qquad
 F(T)=\operatorname{tr}c^{K[T]}.                                    \tag{8.1}
\]
Use concatenated labels for sets. The eigenvalues on \(24,34\) are \(6,-6\), and on \(234\) they are \(1,8,-9\), by splitting off the difference of labels 2 and 3 and diagonalizing the two remaining coordinates. Thus
\[
 F(24)+F(34)-F(234)-1
 =2(c^6+c^{-6})-c-c^8-c^{-9}-1>1/250 .                              \tag{8.2}
\]
On \(123\) the symmetric block has diagonal \(1,-1\) and off-diagonal \(\sqrt2 b\), giving \(k,-k\). The top eigenvector has entries proportional to \(1,b/(k+1),b/(k+1)\), orthogonal to the coupling to 4. The difference vector is also orthogonal. The remaining coupling has squared norm \(144k/(k+1)\) by summing squares. The remaining eigenvalues are \(\rho,-k-\rho\) with \(\rho(k+\rho)=144k/(k+1)\), so \(0<\rho<144/(k+1)<1\). Convexity on \([0,1]\) gives \(c^\rho\le1+\rho/10\), and hence \(F(1234)-F(123)<1+144/(10(k+1))\). It follows that
\[
 G=F(24)+F(34)+(q-2)F(4)-F(234)
         -(q-1)(F(1234)-F(123))>1/250-1/600.                        \tag{8.3}
\]

Give marks 2 and 3 to residues \(e,2e\) of \(W\), mark 4 to slot 1, and include mark 1 only when *all* remaining \(h-2\) residues are present. Ignore other slots for now. Use the set function \(F\) of the retained marks. Average the surpluses with respect to the core equilibrium \(p\) in Theorem 7.1 and multiply by \(N\). The outside contributions are
\(qF(123)+q(d-1)F(1234)-F(123)-(qd-1)F(1234)\).
Indeed the slot \(-d\) sees exactly the marked block \(W\), the next \(d-1\) slots see it and slot 1, and no other outside slot sees marked coordinates. Deletion keeps all marks except when deleting slot 1. This cancels the dependence on \(d\). Inside \(W\) the two marked residues have disjoint predecessor intervals of size \(e\), and no row sees all the unmarked residues. The total is therefore
\[
 (q-1)(F(123)-F(1234))+
 \frac{qe}{h}(F(24)+F(34))+q(1-2e/h)F(4)
 -\frac{(h-2)F(234)+F(134)+F(124)}h.                               \tag{8.4}
\]
Since \(qe=h-1\) and \(F(T)\le4\cdot2^k\) by the maximal Rayleigh quotient, this is at least \(G-16\cdot2^k/h>0\).

Here is the finite-dimensional limiting argument used to implement the marks. For a fixed Hermitian \(Y\) and an orthogonal projection \(P\), compress \(Y-L(I-P)\) to any coordinate subspace \(S\) as \(L\to\infty\). The trace exponential tends to that of \(Y\) compressed to \(S\cap\operatorname{im}P\). Indeed on the orthogonal complement there in \(S\), the penalty is bounded below by a positive constant times \(L\), by compactness of the unit sphere. The cross term of \(Y\) is at most \(\delta\) times the squared norm on the intersection plus \(\|Y\|^2/\delta\) times the squared norm on the complement. Eigenvalue monotonicity by the min-max principle bounds the upper limit by the retained trace times \(e^\delta\). The lower bound follows by taking an eigenbasis of the retained compression and applying scalar Jensen to the spectral expansion of each expectation of the exponential. Let \(\delta\downarrow0\). Empty spaces give zero. Only finitely many subsets occur for each graph.

Embed \((\log c)K\) on the normalized constant of the \(h-2\) unmarked residues and the three marked unit vectors. Penalize the orthogonal complement as above. This realizes (8.4) in the limit, so some finite first-coordinate Hamiltonian has surplus vector \(s\) with \(\alpha=p^\top s>0\). Put \(u=M_U^{-1}(\alpha\mathbf1-s)\). Since \(M_U^\top p=\mathbf1\), its coordinate sum is zero. On a second coordinate take diagonal entries \(\log(u_i+R p_i)\) with \(R\) large. Its surplus is \((M_U-\mathbf1\mathbf1^\top)(u+Rp)=\alpha\mathbf1-s\). Thus the total surplus is \(\alpha\) in every core row. Each future private row, with its own coordinate initially suppressed, gains slope \(q(d+1)/N-1>0\) in \(R\). Choose \(R\) large for all of them.

Finally embed both coordinates of each inner vertex on the constants of its \(t\) copies. Suppress the orthogonal contrasts, all private coordinates and any extra dimensions by the same penalty limit. A set missing even one copy loses that residue in the limiting compression. Old successor sets retain whole other fibers, and deleting one vertex has exactly the intended old deletion effect. Private successors are unchanged. All limiting surpluses are strictly positive, so a finite penalty suffices. This proves failure of the optimized inequality, without making a claim about the one-coordinate threshold. \(\square\)

## 9. Blindness with both space and time cuts

The following collision uses the cut families of (2.2)–(2.3) and (4.2). In particular a vertex cut may be an arbitrary labeled subset. We retain the two return colors. Fusing their physical bits into one character layer is a different observation.

Use the \(8\times8\) binary matrix \(X\) with row supports, in order starting at zero,
\[
 235,\quad012,\quad234,\quad345,\quad146,\quad567,\quad067,\quad017. \tag{9.1}
\]
Digits denote individual indices. Rows and columns are distinct of size three. This matrix is inequivalent to its transpose even with independent row and column permutations. Count for each row the other rows meeting it in exactly two places. The sorted lists for rows and columns respectively are
\[
 (0,1,1,2,2,2,2,2),\qquad(1,1,1,1,1,2,2,3).                         \tag{9.2}
\]
For direct verification the columns are \(167,147,012,023,234,035,456,567\), so these are eight-set intersection counts, independent of \(q\).

Use phases \(i\bmod g\), each with center \(c_i\) and leaves \(a_i\) for \(0\le a<8\). In both graphs put the same arcs from phase \(i\) to phase \(i+1\). The center sends to the whole next phase. Each leaf sends to its next center and the next leaves in its row of \(X\). In \(D_+\) put \(a_i\to c_i\) within phases, and in \(D_-\) put \(c_i\to a_i\). There are no other arcs.

**Theorem 9.1 (joint collision).** These strong prime graphs are neither isomorphic nor opposite up to isomorphism, and
\[
 v(D_+)=1,\qquad v(D_-)=q/(q+1).                                   \tag{9.3}
\]
They agree on the following data.

1. They have identical adjacency characteristic polynomials and identical transfer spectra for both (2.1) and (2.5), including the Perron-normalized walk channels. Their common minimal periodic edge size is \(9g\).
2. All nonzero periodic edge states have identical Schmidt spectra across every contiguous time cut, for both \(A\) and \(M\). The Perron open chains agree at every interior cut, and the stationary window spectra agree for every length.
3. On every labeled vertex cut the return-resolved PEPS have identical Schmidt ranks and spectra, opposite-transition eigenvalues with Jordan structure, and singular spectra. In particular every fixed vertex ordering has the same minimal open MPS bonds for these spatial states.

**Proof.** A closed walk with positive advance takes a multiple of \(g\) forward steps. The internal stars are acyclic. Center cycles and the complete center exits and leaf entrances give strength. To prove primality first consider \(D_+\). If a module touches multiple phases, then the preceding phase of each touched phase must be touched, since otherwise that preceding center hits exactly one touched phase. Thus all phases occur. An outside center sees the next phase and misses the previous one, so every center belongs. An outside leaf then sees the next center and misses the preceding one. This forces the whole graph. Within one phase the leaf rows distinguish leaf pairs from outside, and a preceding leaf missing a specified leaf distinguishes it from the center. The same reasoning applies to \(D_+(X^\top)\). Its opposite, after reflecting the phases, is \(D_-(X)\), and reversal preserves modules.

The outdegree lists by type are \((9,5)\) and \((17,4)\), proving nonisomorphism. The indegrees are respectively \((17,4)\) and \((9,5)\), so both graphs are irregular and nonnormal. An isomorphism between \(D_+(X)\) and \(D_+(X^\top)\) would identify the center cycles up to shift and match the leaves of corresponding phases, as seen by the center exits. The leaf relation at any one step would contradict (9.2). This excludes opposites.

For \(D_+\) the uniform center law works on both sides. Center rows and columns bind, leaf rows score \(2q/g\) and leaf columns \(q/g\). For \(D_-\) use uniform centers as input and uniform leaves as dual. Leaf rows score \(q/g\), center rows one. Center columns cost \(q/g\), leaf columns \((1+3q)/(8g)\le q/g\). These computations prove (9.3).

For time cuts decompose the leaf space in each phase into constants and contrasts. The two subspaces formed by centers with leaf constants, and by all leaf contrasts, reduce both matrices by the constant row and column sums of \(X\). On contrasts the matrices agree. In the orthonormal basis of centers and normalized leaf constants, at a Fourier mode \(z^g=1\) the two matrices are
\[
 \begin{pmatrix}z&\sqrt8 z\\ \sqrt8(1+z)&3z\end{pmatrix},
 \qquad
 \begin{pmatrix}z&\sqrt8(1+z)\\ \sqrt8 z&3z\end{pmatrix}.              \tag{9.4}
\]
They are transposes mode by mode. Consequently all polynomial transforms have matching characteristic polynomials. The transfer of (2.5) on diagonal matrices is the entrywise square of \(W\), namely \(I+q^2A\) for \(W=M\) and \(A\) for \(W=A\), with image in the diagonal subspace and zeros on the remaining quotient. This proves the spectral assertions using (2.1), (2.3) and the cycle-size theorem.

More is true. On ordered pairs \((x,y)\) keep the two phases fixed. For different endpoint types exchange the types and move the leaf index with the leaf. Leave same-type pairs alone. This permutation \(\sigma\) commutes with reversal of pairs. For every polynomial \(f\),
\[
 f(A_+)_{xy}= f(A_-)_{\sigma(x,y)}.                                \tag{9.5}
\]
Indeed the same-type blocks agree even before inverse Fourier transformation, and the mixed constant blocks interchange with the same factor \(1/\sqrt8\) when read at a leaf. The phase offset stays fixed. Thus the pair products in (2.2) match simultaneously at all lengths, and empty sectors agree as well.

The positive Perron vectors are phase-constant and constant on leaf labels, by the positive eigenvectors at \(z=1\) lifted from (9.4). Transposition exchanges left and right in these orthonormal coordinates, hence also in vertex coordinates. Choose the normalizations correspondingly. Then \(l_xr_y\) matches under the same permutation, since equal types have equal coordinates within each type. In particular the one-vertex products match pointwise. This proves the open and stationary claims including shifted weights.

Every interphase edge belongs to a \(g\)-cycle. Travel back through centers for the remaining \(g-1\ge2\) steps, ending at the original tail. No internal edge can occur on such a cycle. Thus the first layer of (4.2) agrees and the second layer is transposed. Swapping the two registers at every vertex in just that layer sends both right and left vectors of \(D_+\) to those of \(D_-\). This physical unitary factors across **every** vertex cut. It conjugates the reduced transitions, preserving even their Jordan structure, and intertwines the Hermitian reductions. The prefix-space argument of Theorem 2.1 proves the final bond claim. \(\square\)

### 9.1. What local information suffices?

**Theorem 9.2 (sharp order with specified probes).** In the stationary walk retain only the departure register of each physical edge letter. With the data of Theorem 9.1, all one-register reduced states still fail to determine \(v\). A single table of adjacent departure probabilities determines \(v\) on every strong nonsingleton support. On arbitrary graphs the same order suffices with a positive-boundary shifted chain or with the pinned spatial amplitudes below.

**Proof.** Each site is split as \(|x\rangle|y\rangle\). With stationary diagonal environments from (2.3), tracing the arrival and the environment kills any off-diagonal departure entry, since \(\operatorname{tr}(\operatorname{Diag}(l)E_{xy}\operatorname{Diag}(r)E_{yx'})=0\) for \(x\ne x'\). The reduced density is \(\operatorname{Diag}(\pi)\), identical on the pair. At two successive sites,
\[
 \Pr(X_0=x,X_1=y)=l_x A_{xy}r_y/\lambda.                            \tag{9.6}
\]
Its support is exactly the arc set. For arbitrary graphs take two edge letters with \(W=M\) and all-one boundary amplitudes. The same joint probability is proportional to \(M_{xy}\sum_z M_{yz}\). The row factor is positive and the off-diagonal support recovers \(A\). The stationary lower-bound example also applies to shifted Perron boundaries. These are physical measurements, invariant under every internal bond gauge.

There is a boundary-independent spatial version. In one resolved layer pin all bits except \(x_i,y_j\) at any fixed background. With \(\psi_{ab}\) the four amplitudes at these bits, the multiplicative second difference is
\[
 \frac{\psi_{11}\psi_{00}}{\psi_{10}\psi_{01}}=(-1)^{B_{ij}}.         \tag{9.7}
\]
All constant and linear terms cancel, proving the formula even under independent nonzero diagonal rescalings of physical legs. Read both colors to recover the adjacency. At the all-zero background every single-vertex variation has constant amplitude by absence of loops. Thus order two is minimal also among these zero-background pinned probes, even given all the collision data. This is an amplitude ratio with other labels fixed. It does not assert that arbitrary two-vertex partial traces determine a graph. An entire labeled edge already exposes both endpoints in one site, so the count of registers matters. With \(A\) recovered, (1.1) determines the exact rational value, for example by intersecting independent active constraints at vertices of the bounded feasible polytope \(w\in\Delta,\ 0\le t\le q,\ Mw\ge t\mathbf1\) and maximizing \(t\). \(\square\)

## 10. Exact finite verification and scope

The proofs above quantify over all integers \(q\ge2\). In particular (9.2) is an explicit fixed incidence computation, and (8.2) is a fixed rational inequality. Neither requires extrapolation in \(q\). The accompanying [standalone verifier](verify_astra_datg67.py) tests instances to detect errors in the formulas and conventions.

| Calculation | Independent finite check |
|---|---|
| Edge tensors and operators | Enumerate weighted open and periodic words against power products. Compute Boolean powers, rational determinants, binary cut ranks and all entries of selected one-particle transitions. |
| Substitution | Compare the full inverse and determinant with the boundary contraction for three choices of transfer weights on heterogeneous children. Check aligned and dispersed ranks on two-level towers. |
| Opposite transitions | Contract amplitudes directly by integer sign sums, then compare five replica traces on six cuts. For \(m=1,2\) check every entry of (4.7) and of its square. |
| Local parents | Enumerate rooted rings for \(2\le q\le5,\ 1\le d\le3\), construct update components, follow the width-two orbit, check lifted conditional weights and cancellation of mean-zero fibers. Test switch rates and dephasing on selected rings. |
| The two tests | Check the failed width-two sweep and the polar minor obstruction. Enumerate symmetric candidate polar factors with prescribed step-two permutation on two width-three intervals. Check every column and all legal one-site changes of the designated component for 24 graphs of §7, with \(q\in\{2,3,5,7\}\), three choices of \((d,e,t)\) and both outer orders. |
| Coherent comparison | Remove the square root in (8.1) by diagonal similarity, check characteristic polynomials by five distinct rational evaluations, count the coefficients of the compression marks and verify the rational error bounds. The large graphs of §8 are handled by proof, without constructing their full Hamiltonians. |
| Joint collision | For \(q\in\{2,3,5,7\}\) verify primality by closing each pair under external distinguishers, both saddle pairs, the endpoint permutation through power nine, Perron factors in the ring \(\mathbb Z[\lambda]/(\lambda^2-4\lambda-13)\), return colors and selected cut ranks. The all-length and all-subset assertions follow from (9.4)–(9.5) and the register swap. |

The closure check starts with two vertices and adjoins every outside vertex distinguishing a member from the first vertex in either direction. Every module containing the initial pair must contain every addition. At termination all remaining vertices see the set uniformly, so the closure itself is a module. This justifies the finite primality test. The Perron polynomial used in the last row is the characteristic polynomial of the constant mode of (9.4).

Run from the repository root with assertions enabled.

```bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg67_directed_tensor_networks_mps_peps_area_laws_allq/verify_astra_datg67.py
```

Only exact integers and rational numbers enter the checks. A comparison of diagonal powers of two in (7.4) is made on their rational exponents. The check of (5.4) verifies the unfolded cyclic shift, whose eigenvalues were computed algebraically. No floating-point gap estimates, numerical optimization or third-party packages are used.

## 11. Scope of the conclusions

The tests give new sufficient conditions with explicit restrictions. The first has only a cyclic complete-join mask at saturation. The second can fail on an optimal occupation law when one sweep leaves a fluctuation. The prime comparisons are failures of the named hypotheses on the displayed families. They do not establish a universal ordering of these methods. The collision concerns the specified time cuts and the return-resolved vertex state, with the recovery order measured in departure registers or pinned vertex probes.

**Unrestricted weighted all-\(q\) Caccetta–Häggkvist remains open here.** We have not proved that every free digraph admits either certificate. The literal conclusion follows on each certified graph by (1.1), and the unrestricted literal conjecture is also unresolved by these results.
