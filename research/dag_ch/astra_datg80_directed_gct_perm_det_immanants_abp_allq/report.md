# Directed cycle covers, character obstructions and branching programs

**Pure DATG 80 · Weighted Caccetta–Häggkvist at every integer \(q\ge2\)**

## Abstract

Cycle lengths determine the ordinary character weight of a cover. Ordered entrances and exits control how it can cross a substitution. We compute the former by a determinant in a square-zero algebra and the latter by boundary matrices. The longest hook of a partition decides whether its immanant can see any moving term on the free class. A different test decides whether it detects freeness. We classify Pólya signability for tight intervals and heterogeneous substitutions.

We give orbit-closure obstructions for score forms, multiplicities for adjacency operators and width formulas for ordered branching programs. Two complementary permanent tests for the weighted game admit opposite strong prime separations. A third test uses exterior powers. Finally, reversing selected children preserves even the labeled cycle index. The degree needed to recover the game by additional invariant polynomials can grow without bound.

These are structural results and sufficient conditions. Unrestricted CH, general permanent versus determinant complexity and general efficient determination of Kronecker and plethysm support are outside the conclusions.

## 1. Objects and scope

Use a nonempty finite simple loopless digraph \(D\), tail-row adjacency \(A\), \(n=|V|\), and \(g=q+1\). Write \(\mathrm{QFree}(q)\) when no directed simple cycle has length below \(g\). The same exclusion holds for positive closed walks, by cutting at repetitions. Write \(X=\operatorname{diag}(x_i)\), \(Z=\operatorname{diag}(z_i)\), \(M=I+qA\). On the probability simplex \(\Delta\) set
\[
 v_q(D)=\max_{w\in\Delta}\min_i(Mw)_i
       =\min_{p\in\Delta}\max_j(M^\top p)_j. \tag{1}
\]
The first quantity is at most the second by pairing. Above the first value, the convex hull of the columns and the closed upper orthant at that height are disjoint. A closest pair exists by compactness of the hull and restriction to a bounded part of the orthant. The displacement from the first point to the second separates the sets by differentiating squared distance along segments. It is nonnegative since the orthant is unbounded in positive directions. Normalize its sum and take a convergent subsequence as the height decreases. This proves (1). A dual law with loads at most one proves weighted CH. Uniform input then gives \(1+q\delta^+\le n\). The integer determinant of \(M\) is one modulo \(q\), so \(M\) is invertible.

Strong means strongly connected. A module is a set whose members have identical incoming and outgoing incidences with each exterior vertex. Prime excludes proper modules of size at least two. Normality means \(AA^\top=A^\top A\), whose diagonals are the outdegrees and indegrees.

Substitution \(G[H_i]\) retains nonempty children and replaces base arrows by complete joins. A cycle crossing blocks projects after contraction of runs to a positive closed walk. Base cycles lift by representatives. Thus girth is the minimum of the girths of the base and children. For block masses \(m_i\), optimizing inside each block independently gives
\[
 v_q(G[H_i])=\max_{m\in\Delta}\min_i
       \left(v_q(H_i)m_i+q\sum_{i\to j}m_j\right), \tag{2}
\]
since the external summand is common to its rows. The tight interval \(I(qd+1,d)\), \(d\ge1\), has increments \(1,\ldots,d\) modulo \(qd+1\). At most \(q\) steps cannot wrap, and \(q\) steps of size \(d\) and one of size one close. Both uniform laws give value one. Write \(C_g^{\circ m}\) for the lexicographic power of the directed cycle, with a singleton at height zero. Equation (2) gives value one at every height.

**Interfaces.** We follow [15](../astra_datg15_operadic_substitution_and_grand_allq_unification/report.md) on substitution, [25](../astra_datg25_directed_hypergraphs_tensors_and_higher_spectral_allq/report.md) and [40](../astra_datg40_directed_algebraic_geometry_nullstellensatz_slice_rank_allq/report.md) on tensor conventions, and [43](../astra_datg43_total_positivity_talaska_immanants_quiver_mutation_allq/report.md) on the unmarked inventory. Characters here act on the permutation of a cover, distinct from configuration relabeling in [58](../astra_datg58_directed_rep_stability_fi_modules_config_spaces_allq/report.md). We use commuting markers without a chamber or quantum ordering as in [61](../astra_datg61_directed_cluster_scattering_positive_geom_allq/report.md). The open tensor cut also occurs in [67](../astra_datg67_directed_tensor_networks_mps_peps_area_laws_allq/report.md). We include the arguments needed here. Comparisons specify the actual tests or loss of information. We make no claim of bibliographic priority.

## 2. The character quotient of a free support

A partition \(\mu\vdash n\) lists cycle lengths, including ones. Write \(m_a=m_a(\mu)\), \(z_\mu=\prod_a a^{m_a}m_a!\), \(p_\mu=\prod_a p_a^{m_a}\) for formal power sums. The class has \(n!/z_\mu\) members by listing cycles and removing rotations and permutations of equal cycles. For class functions \(\phi\) define
\[
 J_\phi(B)=\sum_{\sigma\in S_n}\phi(\sigma)\prod_i B_{i,\sigma(i)},
 \quad {\cal F}_D(X,t)=\sum_\sigma p_{\operatorname{type}(\sigma)}
                          \prod_i(X+tA)_{i,\sigma(i)}. \tag{3}
\]
The trivial and alternating characters give the permanent and determinant. Put \(f^\lambda=\chi^\lambda(1^n)\), \(J_\lambda=J_{\chi^\lambda}\). A normalized immanant divides by \(f^\lambda\).

### Lemma 2.1. An integer character calculus

Take \(b\ge\ell(\lambda)\), \(\delta=(b-1,\ldots,0)\), and pad by zeros. Then
\[
 \chi^\lambda(\mu)=[y^{\lambda+\delta}]
   \prod_{i<j}(y_i-y_j)\prod_{a\in\mu}\sum_i y_i^a,\qquad
 f^\lambda=n!\frac{\prod_{i<j}(\beta_i-\beta_j)}{\prod_i\beta_i!},
 \quad \beta=\lambda+\delta. \tag{4}
\]
These are exactly the irreducibles, and with \(s_\lambda=\sum_\mu\chi^\lambda(\mu)p_\mu/z_\mu\) one has
\({\cal F}_D=\sum_\lambda J_\lambda(X+tA)s_\lambda\).

**Proof.** Expanding the alternant gives a signed sum of permutation characters on ordered decompositions into sets of sizes \(\lambda_i-i+\pi(i)\), interpreting negative sizes as zero contribution. Each cycle must be allocated whole to an invariant box. Thus the coefficients are virtual characters. Adding a zero part leaves them unchanged by extracting the last variable to power zero. Substitution of \(1^n\) yields \(n!\det(1/(\beta_i-b+j)!)\), taking negative factorial reciprocals as zero. Multiplying each row by \(\beta_i!\) gives monic falling factorial columns of decreasing degrees, hence the Vandermonde and the positive dimension in (4).

To verify orthogonality take \(b=n\). Summing the two power-sum products over all types with weights \(1/z_\mu\), in all degrees, gives \(\prod_{i,j}(1-y_i u_j)^{-1}\) by the exponential series. Multiplying by both alternants gives
\[
 \det((1-y_i u_j)^{-1})_{i,j}
 =\sum_{a_1>\cdots>a_b\ge0}\det(y_i^{a_j})\det(u_i^{a_j}). \tag{5}
\]
For the first identification clear denominators. The numerator is alternating in each alphabet with individual degrees at most \(b-1\), hence a constant times both Vandermondes. The series follows by expanding the determinant and grouping distinct exponents, and its lowest term fixes the constant to one. Extraction of two decreasing exponent lists proves orthonormality.

Averaging a positive Hermitian product gives invariant complements, hence decomposition into irreducibles. Averaging on \(\operatorname{Hom}(U,W)\) by \(T\mapsto \rho_W(s)T\rho_U(s)^{-1}\) projects onto intertwiners. Its trace is the character inner product. Between irreducibles a nonzero intertwiner is invertible by kernel and image, and any commuting endomorphism is scalar by taking an eigenspace over \(\mathbb C\). Thus a norm-one virtual character of positive dimension is irreducible. There are as many in (4) as conjugacy classes, so they exhaust the possibilities and inversion gives the asserted expansion. \(\square\)

### Theorem 2.2. Exact collapse and detection

Let \({\cal L}_{n,g}\) consist of partitions with every part one or at least \(g\). Let \(N_D(S,\nu)\) count collections of vertex-disjoint directed cycles covering exactly \(S\) with lengths \(\nu\), all at least two. Include the empty collection. Then
\[
 J_\phi(X+tA)=\sum_{S,\nu} N_D(S,\nu)\phi(\nu,1^{n-|S|})
                   t^{|S|}x_{V\setminus S},\qquad x_U=\prod_{i\in U}x_i.
 \tag{6}
\]
For \(I-ZA\) replace \(t^{|S|}x_{V\setminus S}\) by \((-1)^{|S|}z_S\). Taking \(t=q\) gives the score. These facts follow by reading the moved points.

* Two class functions give identical polynomials on **all** free graphs of order \(n\) precisely when their restrictions to \({\cal L}_{n,g}\) agree. The universal kernel has dimension \(p(n)-|{\cal L}_{n,g}|\), where \(p(n)\) counts partitions. The same answer holds with \(X=I\) and formal \(t\).
* No irreducible immanant vanishes identically with independent diagonal variables. It reduces to \(f^\lambda x_V\) on the entire free class precisely when
\[
                         H=\lambda_1+\ell(\lambda)-1<g. \tag{7}
\]
* For \(2\le a\le n\) put
\[
 L_a(\lambda)= (n-a)!\sum_{i:\,\beta_i\ge a}
 \frac{\prod_{j<k}(\gamma_j^{(i)}-\gamma_k^{(i)})}
      {\prod_j\gamma_j^{(i)}!},
 \qquad \gamma^{(i)}=\beta-ae_i,\quad b=\ell(\lambda). \tag{8}
\]
At order \(g\) the response on free inputs is precisely \(L_g\) times the marked cycle count, zero by convention for \(g>n\). A single immanant detects freeness by absence of degrees \(1,\ldots,q\) in the moving parameter on arbitrary loopless inputs iff \(L_a\ne0\) for all \(2\le a\le\min(n,q)\). For a list of tests, each such length must be seen by at least one member.

**Proof.** Sufficiency of restriction follows from (6). For necessity take disjoint bare cycles of the desired lengths plus isolates and read the largest moving degree. This also proves the kernel dimension by (4). Each leading diagonal coefficient is positive. In (4) an assigned part longer than \(\beta_1=H\) cannot fit. At length \(H\) only the first exponent can pay for that part. Lowering it to zero leaves all exponents distinct, since the others are positive. The falling factorial computation with this possibly unsorted list gives a nonzero signed Vandermonde. This proves (7) and by the same extraction (8) equals \(\chi^\lambda(a,1^{n-a})\). At the shortest length only a single cycle occurs and each contribution has the same character. A missed length is witnessed by one bare cycle with isolates. \(\square\)

### Explicit shapes, signs and positivity

At any type the hook and two-row characters are
\[
 \chi^{(n-r,1^r)}(\mu)=[u^r]\frac{\prod_{a\in\mu}(1-(-u)^a)}{1+u},
 \qquad
 \chi^{(n-r,r)}(\mu)=[u^r]\,(1-u)\prod_{a\in\mu}(1+u^a)
       \quad(2r\le n). \tag{9}
\]
For the second formula take \(b=2\) in (4). For the first, the signed action on oriented \(r\)-subsets has trace \([u^r]\prod(1-(-u)^a)\), since a fixed subset is a union of cycles. To identify the shape, use multiplication of class functions given by summing over invariant ordered splits. Formula (4) is the determinant with entries the trivial characters \(h_{\lambda_i-i+j}\), with \(h_0=1\), \(h_{<0}=0\). Expand the hook determinant along its first row. The unit subdiagonal forces the first \(j-1\) columns of the minor when column \(j\) is removed. What remains is the column-shape determinant \(e_{r+1-j}\). Thus \(e_0=1,\ e_k=\sum_{h=1}^k(-1)^{h-1}h_h e_{k-h}\) by the same expansion. Sign characters satisfy it as well, since the alternating signed sum over all unions of cycles factors as a product of \(1-1\) for a nonempty permutation. Thus the column is sign. The hook is the alternating sum of signed-subset characters of sizes \(r,r-1,\ldots,0\), proving division by \(1+u\).

For \(a<n\) the one-cycle hook response is
\(\binom{n-a-1}r-(-1)^a\binom{n-a-1}{r-a}\), with out-of-range entries zero. For \(a=n\) it is \((-1)^r\). The two-row response is the first difference at \(r\) of \(\binom{n-a}r+\binom{n-a}{r-a}\). Every hook sees a moving term somewhere if \(n\ge g\). A two-row shape with \(r>0\) loses all moving terms precisely when \(n-r+1<g\).

| Polynomial | Empty term at \(X=I\) | Multiplier per shortest \(a\)-cycle at degree \(a\) |
|---|---:|---:|
| permanent of \(I+tA\) | \(1\) | \(1\) |
| determinant of \(I+tA\) | \(1\) | \((-1)^{a-1}\) |
| determinant of \(I-zA\) | \(1\) | \(-1\) |
| standard immanant of \(I+tA\) | \(n-1\) | \(n-a-1\) |
| normalized immanant | \(1\) | \(L_a/f^\lambda\) |

The first possible unsigned gap between permanent and determinant is the least **even** integer \(\ge g\) when order permits, attained on a bare cycle. On an individual graph it is the shortest even cycle, since a negative permutation contains an even cycle. Independent diagonal marks do not change this statement.

**Collapse onto the extremal characters.** If \(n\ge g\), only the row and column can have \(|L_g|=f^\lambda\). In a unitary representation equality in the trace bound forces the given cycle \(c\) to act by a scalar, since its eigenvalues have modulus one and the same argument. Its commutator with the transposition \((i,c(i))\), for a moved point \(i\), is a 3-cycle and acts trivially. Conjugation puts every 3-cycle in the kernel. Products of pairs of transpositions generate the even permutations, and each such pair is trivial, a 3-cycle or a product of two 3-cycles, by inserting a repeated transposition linking the disjoint pairs. The representation therefore factors through the group of order two. Its irreducibles are one-dimensional by diagonalizing the generator. This proves the assertion and also strictness for all other shapes. Thus a normalized irreducible equals the permanent universally only for the row, with the column joining it exactly if \(n=g\) is odd. Interchange row and column for equality to the determinant. For \(n<g\) every normalized row agrees.

For every nonempty moved support with a cover, the Schur expansion of its coefficient in \({\cal F}\) has both signs. Its trivial coefficient is positive and the dimension-weighted sum of all coefficients is zero by column orthogonality with \(1^n\). At nonnegative weights \(|J_\lambda|\le f^\lambda\operatorname{per}\) by unitarity. At \(X=I\), \(\operatorname{per}(I+tA)\le2\), \(t\ge0\), suffices for Schur nonnegativity by subtracting the empty term before this estimate. The exact test is the restricted character matrix (4) times the type vector in (6), entrywise nonnegative. On every principal restriction at \(t=q\) this holds simultaneously iff \(D\) is acyclic. Indeed a shortest cycle induces a bare cycle since every extra arc closes a shorter one. Its standard immanant is \(a-1-q^a<0\). For an acyclic graph only the empty term survives.

### Kronecker and plethysm constituents

For two shapes of \(n\), set
\[
 k_{\lambda\eta}^{\rho}=\sum_{\mu\vdash n}
          \chi^\lambda(\mu)\chi^\eta(\mu)\chi^\rho(\mu)/z_\mu.
 \tag{10}
\]
These are nonnegative integers by the tensor-product trace and the projection proof of Lemma 2.1. For \(\alpha\vdash a\), \(\beta\vdash b\), the coefficient of \(\rho\vdash ab\) in \(s_\alpha[s_\beta]\) is
\[
 \sum_{\tau\vdash a}\frac{\chi^\alpha(\tau)}{z_\tau}
 \sum_{(\nu_c\vdash b)_{c\in\tau}}
       \chi^\rho\!\left(\bigsqcup_{c\in\tau} c\nu_c\right)
              \prod_{c\in\tau}\frac{\chi^\beta(\nu_c)}{z_{\nu_c}} . \tag{11}
\]
Equal parts are separate occurrences and \(c\nu\) multiplies all lengths by \(c\). Indeed plethysm substitutes \(p_j\mapsto p_{cj}\) in the inner function for each outer \(p_c\). To prove positivity, let the block-permuting group \(S_b^a\rtimes S_a\) act on the tensor product of \(a\) inner modules and the outer module. A block cycle contributes the trace of its internal product by contracting the repeated matrix indices, and on letters yields precisely \(c\nu_c\). Averaging over independent internal permutations makes each product independently uniform. The resulting inner product against the restricted \(\rho\)-module is (11), hence a nonnegative integer.

For either operation keep exactly the shapes with a positive sum in (10) or (11). Among them (7) selects the invisible shapes, (8) the ones seeing girth or detecting freeness. For the entire reducible character use the multiplicity-weighted row before testing, since signs can cancel. In the Kronecker case the row is just the pointwise product. Thus these are finite partition-only classifications, including cancellations between different removals.

## 3. One determinant for all marked lengths

Work over the rationals in the commutative algebra \(R=\mathbb Q[z_i:i\in V]/(z_i^2)\), extending scalars for other marks. Use \(u\) for an auxiliary length variable. All logarithms, exponentials and geometric sums on the ideal of positive \(z\)-degree truncate at \(n\). Let \({\cal L}_p\) replace \(u^a\) linearly by \(t^a p_a\) for \(a>0\), annihilating constants. Apply it **before** exponentiating.

### Theorem 3.1. Boundary data and composition

Define
\[
 d_D(u)=\det(I-uZA),\qquad b_D(u)=\mathbf1^\top(I-uZA)^{-1}Z\mathbf1.
\]
Then
\[
 {\cal F}_D(X,t)=[z_V]\prod_i(1+p_1x_i z_i)
     \exp\!\left(\mathcal L_p(-\log d_D(u))\right). \tag{12}
\]
For \(D=G[H_i]\) write \(B=\operatorname{diag}(b_{H_i})\), \(P=A_G\). One has
\[
 d_D=\prod_i d_{H_i}\det(I-uBP),\qquad
 b_D=\mathbf1^\top(I-uBP)^{-1}B\mathbf1. \tag{13}
\]
Consequently (12)–(13), followed by (4), (9), (10) or (11), are exact heterogeneous laws for all immanants and their constituent supports. They decide Schur nonnegativity after any numerical specialization by the row tests of §2. For the permanent set all \(p_a=1\), for the determinant set \(p_a=(-1)^{a-1}\). The formulas retain independent diagonal marks, hence all moved sets.

**Proof.** Differentiating the determinant in its columns and using the inverse gives
\[
 -\log d_D(u)=\sum_{a=1}^n \frac{u^a}a\operatorname{tr}((ZA)^a). \tag{14}
\]
Indeed the derivative of the right side is the inverse geometric series traced against \(ZA\), and both constants vanish. Square-zero kills repetitions and division removes the choice of starting vertex. Exponentiation forms unordered disjoint collections since the factorial cancels their orderings. The remaining vertices must be fixed, proving (12). In particular the **labeled multivariate determinant alone** already determines the entire inventory. Independent arc variables can also be retained.

Let \(U\) have columns the child indicators and \(T\) be block diagonal with blocks \(I-uZ_i A_{H_i}\). The full matrix is \(T-uZUPU^\top\), and \(U^\top T^{-1}ZU=B\). Factoring \(T\) and using \(\det(I-CD)=\det(I-DC)\) gives (13). The identity follows by eliminating either diagonal block of the block matrix with identity diagonal and off-diagonals \(C,D\). To obtain the second formula solve the full system against \(Z\mathbf1\), compress the solution by \(U^\top\), and obtain \(s=B\mathbf1+uBPs\). All inverses have unit constant matrix. The proof works also in ordinary formal power series. Iterating in any grouping yields the same data because both quantities are actual functions of the expanded graph. \(\square\)

Passing just the Schur coefficients of children would lose information. An independent pair and a single directed edge on two vertices have identical cover data, but substitution into one cycle slot creates an additional cycle through both vertices exactly in the edge case.

### 3.2. Closed interval and tower formulas

For \(I(n,d)\), \(n=qd+1\), use \(s_j=a_1+\cdots+a_j,\ s_0=0\). The following explicit polynomial may replace \(-\log d\) in (12).
\[
 \sum_{l=g}^n \frac{u^l}{l}\sum_{i\bmod n}
 \sum_{\substack{a\in[1,d]^l\\ s_l\equiv0\bmod n}}
                 \prod_{j=0}^{l-1}z_{i+s_j\bmod n}. \tag{15}
\]
This is (14) by increments. For the ordinary scalar determinant use
\[
 \det(xI+tA)=\prod_{\omega^n=1}(x+t\sum_{a=1}^d\omega^a). \tag{16}
\]
The vectors \((\omega^i)_i\) are eigenvectors and independent by Vandermonde. A shortest cycle winds once, since \(gd<2n\). The deficits \(d-a_j\) sum to \(d-1\), so the number through any given vertex is
\(\binom{d+g-2}{g-1}\) by inserting \(g-1\) dividers among \(d-1\) units. Each order-\(g\) support carries one cycle because a shortest cycle is chordless. The total is \(n/g\) times the rooted number.

For the tower use the full \(g\)-ary tree with leaves the vertices. For a node \(v\) define \(b_v\) directly as the sum over ordered lists of distinct descendant leaves \(i_1,\ldots,i_l\), \(l\ge1\), of \(u^{l-1}\prod_j z_{i_j}\), requiring each successive pair to advance one modulo \(g\) at the **first** coordinate where their words differ. This is a closed finite sum with no matrix inversion. Then
\[
 d_D=\prod_{v\ {\rm internal}}\left(1-u^g\prod_{w\ {\rm child\ of}\ v} b_w\right),
\quad
 -\log d_D=\sum_{v\ {\rm internal}}\sum_{a=1}^{\lfloor |v|/g\rfloor}
        \frac{u^{ga}}a\prod_{w\ {\rm child\ of}\ v} b_w^a . \tag{17}
\]
Here \(|v|\) counts leaves. Expanding the inverse defining \(b\) proves the list formula. Equation (13) proves the product because at a directed cycle quotient the only moving permutation is the whole cycle. Equations (12), (15), (17) and (4) are closed coefficient formulas for every shape and every height or width. Setting the \(z_i\) equal before removing repeated vertices would count extra walks.

A node of height \(h\) contributes \((g^{h-1})^{g-1}\) crossing \(g\)-cycles through a specified descendant, by choosing one vertex per other child. Sum this over \(h=1,\ldots,m\) for the rooted count. For the scalar determinant put \(d_h=(g^h-1)/(g-1)\). Then
\[
 \det(xI+tA)=(x+td_m)
 \prod_{h=1}^m\prod_{\omega^g=1,\ \omega\ne1}
    \left(x+t(d_{h-1}+g^{h-1}\omega)\right)^{g^{m-h}}. \tag{18}
\]
Indeed on each node take functions constant on children with the \(g-1\) nonconstant Fourier patterns, extended by zero. Their sum on the node vanishes so they contribute zero outside. The internal degree of a child is \(d_{h-1}\) by summing the sizes of successive sibling blocks. This gives the displayed eigenvalues. These subspaces and the global constants are orthogonal by their zero sums and have total dimension \(1+\sum_h(g-1)g^{m-h}=g^m\).

**A separate numerical check for cyclic quotients.** Let \(R_i(a)\) sum the permanents of all square submatrices of \(X_i+tA_{H_i}\) of order \(|H_i|-a\), including the empty permanent one. Then
\[
 \operatorname{per}(X+tA_{C_L[H_i]})
     =\sum_{a=0}^{\min_i |H_i|}\prod_i a!\,t^a R_i(a). \tag{19}
\]
Indeed the number of unused rows and columns in one child after its internal matching is the same. The forward joins force that number to be the same in every child, and each interface has \(a!\) bijections. This special case of the transfer in Pillar 43 provides an independent check of the marked inventory calculations.

## 3A. Pólya signings and their behavior under substitution

Take the support of \(X+tA_D\), including every diagonal entry. A Pólya signing assigns signs to the supported entries so that the signed determinant equals the original permanent. Equivalently one can orient the bipartite support graph for a Pfaffian computation. Indeed, order rows before columns and take the skew matrix with upper right block the signed matrix \(B\), lower left block \(-B^T\), and zero diagonal blocks. Every matched pairing is specified by a permutation \(\sigma\). Interleaving the row and column lists costs \(\binom n2\) transpositions and permuting the columns contributes \(\operatorname{sgn}\sigma\). Thus the Pfaffian, defined by the signed matching sum, is \((-1)^{\binom n2}\det B\). A global sign can be adjusted by flipping one row.

### Theorem S.1. Cycle parity and winding

Normalize the diagonal signs to \(+1\). An arc \(e\) receives sign \((-1)^{1+y_e}\) with \(y_e\in\mathbb F_2\). The complete test is
\[
 \sum_{e\in C} y_e=1\quad\text{for every directed simple cycle }C.
 \tag{S1}
\]
Failure is equivalent to the existence of an odd family of at most \(|E(D)|+1\) distinct simple cycles covering each arc an even number of times. If a solution exists, the number of normalized solutions is \(2^{n-c+b}\), where \(c\) counts strong components and \(b\) counts arcs between them.

If \(D\) contains a directed Hamiltonian cycle, index vertices in that cyclic order. Let \(s(e)\in\{1,\ldots,n-1\}\) be the positive forward displacement. Signability is then equivalent to
\[
 w(C)=\frac{1}{n}\sum_{e\in C}s(e)\quad\text{odd for every simple cycle } C .
 \tag{S2}
\]

**Proof.** At strictly positive diagonal and arc weights, equality with the permanent forces every supported permutation to have positive signed contribution, since taking absolute values termwise already gives the permanent. In particular the diagonal signs multiply to \(+1\), so row flips normalize them without changing the determinant. A single cycle of length \(l\) with all other vertices fixed has signed factor \((-1)^{l-1+l+\sum_C y_e}\). This proves necessity. Disjoint cycle multiplication proves sufficiency even with independent weights. The same signing works on specializing the weights to \(I-ZA_D\). Conversely if equality there is polynomial, specialize all row parameters to \(-1\) to obtain a positive supported matrix.

For inconsistency, choose a basis of the cycle incidence rows over \(\mathbb F_2\). Their independent equations can be met by pivot elimination. If an additional equation disagrees, its row is a sum of an even number of basis rows, giving the stated odd family. Conversely summing such a family gives \(0=1\). Differences of solutions sum to zero on closed walks, by cutting at repeated vertices. Within a strong component the sum along a path from a fixed root to a vertex is therefore independent of the path, by appending a common return path. Arc differences are precisely sums of endpoint potentials. Fixing one root potential per component leaves \(n-c\) free bits, and arcs between components are unconstrained.

On the chosen Hamiltonian cycle the unit steps must sum to one. For every extra arc compare that cycle with the simple cycle consisting of this arc followed by the remaining unit steps back to its tail. Subtracting forces the arc label to equal the sum of the skipped unit labels. This comparison works even if only one return step remains. Around any \(C\) the unit segments concatenate into \(w(C)\) full turns. Conversely assign one unit label one, all others zero, and extend by these segment sums. This proves (S2). \(\square\)

**Corollary S.2.** For every \(q\ge2\), the tight interval \(I(qd+1,d)\) is signable exactly for \(d=1\). The unsigned determinant equals the permanent exactly for \(d=1\) and odd \(g=q+1\).

**Proof.** For \(d=1\) there is just one cycle. For \(d\ge2\) and odd \(n=qd+1\), step two gives a Hamiltonian cycle winding twice. For even \(n\) one has \(d\ge3\) and a winding-two Hamiltonian cycle
\[
 0,1,3,5,\ldots,n-1,2,4,\ldots,n-2,0.
 \tag{S3}
\]
Its two exceptional steps are one and three. Apply (S2). In general the unsigned case has every \(y_e=1\), so (S1) requires precisely that all simple cycles be odd. \(\square\)

### Theorem S.3. A local substitution test

Replace a vertex \(v\) of \(B\) by a nonempty digraph \(H\), keeping all incoming and outgoing incidences complete across the boundary. Call the result \(B[v\leftarrow H]\). A singleton changes nothing. If \(v\) is on no directed cycle, the result is signable precisely when both \(B\) and \(H\) are signable.

Suppose \(v\) is cyclic and \(|H|\ge2\). An **excursion** is a directed simple cycle based at \(v\), with the vertices other than \(v\) called its interior. Form a bipartite graph \(J_v\) with a left port for each first neighbor and a right port for each last neighbor occurring in excursions. Join two ports if some excursion uses them as its first and last neighbors. Equivalently the first can reach the last in \(B-v\), allowing a path of length zero. Assign each excursion to the connected component of its port pair. Then the substituted digraph is signable if and only if all three conditions hold.

1. \(B\) is signable and \(H\) is acyclic.
2. Within any one component of \(J_v\), every pair of excursions has intersecting interiors.
3. Either \(J_v\) is connected, or it has exactly two components and \(H\) consists of two independent vertices.

These tests, iterated in any order at the original quotient vertices, decide signability for every heterogeneous substitution \(G[H_1,\ldots,H_m]\). Only the initial quotient needs the general parity test when all its vertices are cyclic.

**Proof.** Choosing one representative recovers \(B\) as an induced subgraph. A cycle straddling the boundary projects, on contracting each visit to the block, to a closed walk through \(v\). Such a walk contains a simple cycle through \(v\) by shortening repetitions away from \(v\). This proves the noncyclic case and allows us to assume that \(J_v\) is nonempty.

Fix a representative \(o\in H\). In any solution compare the labels on boundary arcs at \(x\in H\) with those at \(o\). For each excursion the changes at its two ports agree, by subtracting the two single-visit equations (S1). Hence they have one common value \(z_c(x)\) for every port in a component \(c\), with \(z_c(o)=0\). Replacing the representative visit by a single internal arc \(x\to y\) gives, for every component,
\[
 y_{xy}=z_c(x)+z_c(y).
 \tag{S4}
\]
Thus an internal cycle would have sum zero. For excursions in components \(c,d\) with disjoint interiors, use the first to go from \(x\) to \(y\) and the second from \(y\) back to \(x\), with \(x\ne y\). The two reference sums cancel, forcing
\[
 (z_c+z_d)(x)+(z_c+z_d)(y)=1.
 \tag{S5}
\]
This forbids \(c=d\). Excursions in distinct components always have disjoint interiors, since a common vertex would allow splicing a prefix to the other suffix and erasing repetitions to connect the ports. With two or more components, (S5) requires a binary function to distinguish every pair of vertices of \(H\), so \(|H|=2\), and (S4) forbids any internal arc. Three components would require three pairwise distinct bits at the nonrepresentative vertex.

Conversely start with a solution on \(B\). Copy boundary labels unchanged in the connected case, with all internal labels zero. In the two-component case flip the boundary labels at the nonrepresentative vertex on exactly one component. Inactive ports need no change. Every simple cycle meeting the block and its exterior decomposes into excursions separated by internal paths, possibly trivial. Their interiors are pairwise disjoint, so there is at most one excursion per component. A single excursion has sum one, since the internal path contributes zero and either the boundary labels are unchanged or the two changes agree. Two excursions can occur only with the independent pair, and (S5) gives sum one. This proves sufficiency. Successive replacements indeed give the claimed full substitution, since every quotient arc is expanded completely on each of its two ends. \(\square\)

**Sharp boundaries.** On a directed \(g\)-cycle quotient, a nontrivial block must be acyclic by (S4). If every block has at least two vertices, first collapse a chosen block to one vertex and apply Theorem S.3 there. The two parallel choices around the cycle outside that block give two disjoint excursion interiors in the same component. Indeed, selecting arbitrary initial and terminal neighbors is possible through the intervening blocks, so the port graph is complete bipartite. With a singleton block every straddling simple cycle makes just one turn. Label one quotient interface one and all other arcs zero. Thus
\[
 C_g[H_1,\ldots,H_g]\text{ is signable }
 \iff \text{all }H_i\text{ are acyclic and }\min_i |H_i|=1.
 \tag{S6}
\]
In particular \(C_g^{\circ m}\) is signable precisely at \(m=1\) for positive height. To see that the exceptional two-component alternative occurs, take two directed \(g\)-cycles meeting just at \(v\). Each contributes a separate port pair and can be labeled independently. Replacing \(v\) by an independent pair works, while adding an internal arc, adding a third copy, or starting with three such petals fails. All these examples remain \(q\)-free, since a straddling cycle projects to a closed walk with at least \(g\) boundary steps.

## 4. Branching, determinantal complexity and tensor ranks

Use complex scalars and a separate slot of variables \(y_{s,i}\) for every time \(s\). For a tensor \(T\) the form is \(F_T=\sum T_{i_1\ldots i_k}\prod_s y_{s,i_s}\). Our tensors are
\[
 P_k(i_1,\ldots,i_k)=\prod_{s<k}A_{i_s i_{s+1}},\qquad
 C_k(i_1,\ldots,i_k)=P_k(i_1,\ldots,i_k)A_{i_k i_1}. \tag{W1}
\]
The injective version discards repeated vertices. For \(k\le g\) every open word is already injective, and the first possible nonzero closed tensor is \(C_g\). For larger \(k\) we specify walks unless injectivity is stated. A rooted closed word retains its first slot.

### Theorem W1. Ordered widths and heterogeneous substitution

An ordered linear algebraic branching program (ABP) is a product \(L_1(y_1)\cdots L_k(y_k)\) of matrices of homogeneous linear forms with exterior dimensions one. Interior dimensions are the widths. This is also a specialization of iterated matrix multiplication (IMM). Use maximum width as IMM width and \(\sum_s r_{s-1}r_s\) as its dense entry cost, with \(r_0=r_k=1\). For a nonzero tensor the simultaneous minimum interior dimensions \(r_s\) are the ranks of the consecutive prefix flattenings. Use zero interior ranks for the zero tensor.

Indeed a cut factors through the intermediate index. Conversely let \(E_s\) be the column space of the flattening, consisting of prefix tensors. Slicing its last letter shows \(E_s\subset E_{s-1}\otimes\mathbb C^n\). Choose bases, starting with \(1\) and ending with the tensor itself. The successive inclusion coefficients are exactly the matrices of linear forms, proving simultaneous minimality and the dense cost formula.

Here are explicit width laws. For walks take \(R_s\) the ends of valid \(s\)-letter prefixes and \(S_{k-s}\) the starts of valid suffixes. For closed words let \(T_l\) be the ordered endpoint pairs of \(l\)-letter walks, allowing equal ends. Then
\[
 r_s(P_k)=\operatorname{rank} A[R_s,S_{k-s}],\qquad
 r_s(C_k)=\operatorname{rank}
       (A_{bc}A_{da})_{(a,b)\in T_s,\,(c,d)\in T_{k-s}} . \tag{W2}
\]
Delete invalid words and identify repeated rows or columns with identical boundary data. This proves both equalities. For injective versions use only injective pieces, retain their vertex sets on both sides and multiply each entry by the indicator of disjoint sets. For a strong graph of order at least two the open rank is always \(\operatorname{rank}A\). The closed width is at most \((\operatorname{rank} A)^2\) by restriction of a tensor product. In particular at a directed \(g\)-cycle all these open and first-return widths equal \(g\), since each starting vertex determines the word and each side distinguishes all starts.

For arbitrary \(G[H_i]\) compute endpoint tables **inside the children** for lengths up to \(k\). For each composition \(l_1+\cdots+l_a=l\) and base walk \(i_1,\ldots,i_a\), choose one record in \(T_{l_b}(H_{i_b})\) for each run. Keep its first and last exterior endpoints and take the union over choices. For injective records require disjoint sets and retain their union. This gives the exact new tables because every word cuts uniquely into maximal runs, and all joins are complete. Use the child entries for coincident blocks in (W2) and the base entry otherwise. This is a finite operadic rank formula even for singular children. The corresponding polynomial is obtained by summing products of the child word forms in the indicated consecutive slots, with the two boundary joins in (W2) imposed for closure.

In the unrestricted open formula there is also a small matrix correction. Write the restricted adjacency as \(B+UPV^\top\), with \(B\) the direct sum of child rectangles, \(P=A_G\), and \(U,V\) the restricted block indicators. Then
\[
 r_s=\operatorname{rank}
 \begin{pmatrix}B&UP\\-V^\top&I_m\end{pmatrix}-m . \tag{W3}
\]
Eliminate the identity block. When all children are square invertible, eliminating \(B\) instead gives
\(n-m+\operatorname{rank}(I_m+\operatorname{diag}(\mathbf1^\top B_i^{-1}\mathbf1)P)\).
This formula uses the actual boundary sums as well as the child ranks.

### Theorem W2. Cover ABPs and determinants

To distinguish words of a cover first allow independent variables on the supported entries of \(I+A\), in a fixed row order. Each row is one slot. Call the minimum ordered width for \(J_\chi\) in this model its cover width. At cut \(s\) let \(T\) run over \(s\)-sets of columns. Let \(L_T\) be the supported injections of the first \(s\) rows onto \(T\), and \(R_T\) those of the remaining rows onto \(T^c\). Then
\[
 r_s(J_\chi)=\sum_{|T|=s}\operatorname{rank}
               (\chi(\alpha\cup\beta))_{\alpha\in L_T,\ \beta\in R_T}.
 \tag{W4}
\]
Invalid choices give zero rows or columns, and the rest form these disjoint blocks. For both determinant and permanent each nonempty block has rank one, since the permutation sign factors into a fixed shuffle and the two local signs. Thus the widths agree **even without a signing**. For any character of dimension \(f\) each block has rank at most \(f^2\), by expressing the permutation as a fixed shuffle times two permutations of disjoint row intervals and expanding the trace of the product of two matrices.

Under substitution the lists in (W4) have the following exact composition rule. Split the selected rows and available columns by children. In each child choose any supported partial injection between them. Partition the remaining rows by destination child along base arrows, requiring the incoming counts to equal the unused column counts there. Choose arbitrary bijections to those columns. Apply the same rule to the complementary rectangle, then use (W4). These choices are unique on restriction of a given injection to its internal and external edges. In particular with rows grouped by child this constructs the widths from child partial matchings and the base, preserving the endpoint pairing needed by the character. One may minimize the maximum over row orders if desired. On specializing the diagonal and arc weights, these programs give upper bounds since identifications can reduce ranks.

Let \(\operatorname{dc}(F)\) denote minimum size of an affine-linear determinantal representation. An ordered ABP with \(N\) vertices, including source and sink, gives
\[
                 \deg F\le\operatorname{dc}(F)\le N-1 . \tag{W5}
\]
The degree bound is the determinant expansion. In topological order let \(B\) be the strictly upper triangular matrix of edge labels. The source-sink entry of \((I-B)^{-1}\) sums path products, and \(\det(I-B)=1\). The cofactor formula, proved by expansion along a row and the vanishing for a repeated row, gives the bound after a possible row sign flip. Thus \(\operatorname{dc}(\det(X+tA))=n\), and on every signable support \(\operatorname{dc}(\operatorname{per}(X+tA))=n\) by the leading diagonal monomial. Otherwise (W4)–(W5) still give a finite bound, at most \(2^n-1\) for the permanent by summing binomial widths. A failure of signing alone gives no general lower bound above \(n\).

**An exponential order effect at minimum determinantal size.** Replace one slot of a directed \(g\)-cycle by the increasing transitive tournament on \(1,\ldots,2m\), \(m\ge1\), and leave the other \(q\) slots singleton. This strong free graph of order \(N=2m+q\) is signable by (S6), hence its score permanent has determinantal size \(N\). Yet for both permanent and determinant with independent supported entries,
\[
 \max_s r_s\le 1+\lfloor N^2/4\rfloor\quad\text{in cyclic row order},\qquad
 r_m\ge 2^m\quad\text{with odd tournament rows first}. \tag{W5a}
\]
Indeed every nonidentity cover makes exactly one turn through all singleton slots and an increasing nonempty subset of tournament vertices. Thus at a cyclic prefix cut either its image set is unchanged or one column is replaced by one from the suffix. There are at most \(1+s(N-s)\) choices. For the other order visit every odd vertex and an arbitrary subset of even vertices. The column \(2j\) belongs to the first \(m\) images exactly when visited, since its immediate predecessor is then \(2j-1\). The distinct column sets give the lower bound by (W4). This example distinguishes a fixed variable order from an optimized order even when a signing exists.

### Theorem W3. Slice, partition, subrank and Waring comparisons

Slice rank is the least number of products splitting a single slot from all others. Partition rank allows any nonempty proper split. Subrank \(Q\) is the largest order of a diagonal tensor \(\sum_{i=1}^r e_i^{\otimes k}\) obtainable by independent slot maps. For any tensor \(T\) of order \(k\ge2\),
\[
 Q(T)\le\operatorname{pr}(T)\le\operatorname{sr}(T)
 \le\min_i\operatorname{rank}\operatorname{Flat}_{\{i\}}(T),\qquad
 Q(T)\le\min_s r_s. \tag{W6}
\]
Here is an elementary proof of the diagonal lower bound and the full-rank assertion needed below, avoiding algebraic dimension theorems. Work first over a field of \(p\) elements for prime \(p\). For a tensor of partition rank \(l\), the probability that independent uniform vectors in the first \(k-1\) slots leave the last contraction identically zero is at least \(p^{-l}\). For every product choose its factor avoiding the last slot and make it vanish. Group the chosen factors by their largest slot. Revealing vectors successively imposes at most the group size in homogeneous linear equations at each step. Multiplying the conditional lower bounds proves the claim.

If \(A\) is invertible over this field, the contraction of \(P_k\) is computed from \(w_0=\mathbf1^\top\) by \(w_j=(w_{j-1}\odot y_j)A\) for \(j<k\), where \(\odot\) denotes coordinatewise product. Conditional on the preceding vector with support size \(a\), the next vector is uniform on an \(a\)-dimensional space. Confinement to a specified support of size \(b\) therefore costs probability at most \(p^{b-a}\). From size \(n\) to zero, summing over intermediate supports gives an upper bound \(2^{n(k-2)}p^{-n}\). The diagonal tensor is the case \(A=I\).

For clarity this comparison transfers to complex decompositions as follows. For any proposed finite decomposition collect its coefficients and the inverse of the nonzero determinant in a finitely generated subring of \(\mathbb C\), along with the entries of \(A\). It admits reductions into finite fields of arbitrarily large characteristic. To see this, choose a maximal algebraically independent subset \(t\) of the generators over \(\mathbb Q\). Each remaining generator is algebraic over \(\mathbb Q(t)\). Clear denominators in its monic equation by inverting one common nonzero integer polynomial \(h(t)\). Over \(R=\mathbb Z[t,1/h]\) the enlarged ring is a finite module, spanned by bounded powers using those monic relations. Choose integer values of \(t\) with \(h\ne0\) by successive univariate root bounds and reduce modulo any prime avoiding that value. The resulting maximal ideal \(\mathfrak m\) of \(R\) cannot generate the entire enlarged ring. Otherwise each member of a finite module generating list is a linear combination of that list with coefficients in \(\mathfrak m\), so the determinant of identity minus the coefficient matrix annihilates the ring by adjugation. It is one modulo \(\mathfrak m\), a contradiction. The resulting nonzero finite algebra has a field quotient by a maximal proper ideal, obtained by finiteness. All the probability arguments work with the field size in place of \(p\). Thus \(l\ge n\) by taking unbounded sizes. The same proof for a diagonal tensor, monotonicity under slot maps and ordinary matrix factorization prove (W6).

Consequently invertible adjacency forces **both** ordered path ranks \(\operatorname{pr},\operatorname{sr}\) to be \(n\) in every order. It also gives \(Q(P_3)=n\) by undoing the two invertible endpoint matrices. On a tight interval invertibility follows from \(Ax=0\) by differencing consecutive rows, giving \(x_j=x_{j+d}\), then constancy by coprimality and finally zero. In any order select starting positions \(0,d,\ldots,(q-1)d\), shifting the selected list by one at each next slot. Distinct starts have circular gaps at least \(d\), so only matching labels are adjacent between successive lists. This proves \(Q(P_k)\ge q\). Restricting to a shortest cycle, which is induced, gives the stronger bound \(g\) for both \(P_k\) and \(C_g\) by permuting slots' bases independently. On a bare \(g\)-cycle all these bounds meet at \(g\).

For the ordinary commuting form \(F_T\), Waring rank is the least number of scalar multiples of \(k\)th powers of linear forms. Let \(D_a\) be the span of order-\(a\) partial derivatives. Then
\[
 \dim D_a=\sum_{|S|=a}\operatorname{rank}\operatorname{Flat}_S(T)
       \le \operatorname{Wr}(F_T)\le 2^{k-1}|\operatorname{supp}T| . \tag{W7}
\]
Indeed repeated differentiation in one slot kills the term, different slot sets have different remaining multidegrees, and derivatives of one power span at most one dimension at each order. For the upper bound sum \((y_1+\sum_{i=2}^k\epsilon_i y_i)^k\) over independent signs with multiplier \(\prod_{i=2}^k\epsilon_i\). Only the squarefree term survives with coefficient \(2^{k-1}k!\). This also proves the stated bound for the injective versions. Shifted partials of degree \(b\) are the span of products of these derivatives by monomials of degree \(b\). Their dimensions are ranks of explicit coefficient matrices, bounded by \(\binom{nk+b-1}b\operatorname{Wr}(F_T)\) by the same argument. These inequalities and (W2) concern specified tensorizations. They do not identify unrestricted arithmetic circuit size.

### Theorem W4. A sharp apolar lower bound on cycle words

In fact, if \(T\ne0\) and \(r=\operatorname{rank}\operatorname{Flat}_{\{1\}}T\), then
\[
 \operatorname{Wr}(F_T)\ \ge\ r-1+
    \sum_{S\subseteq\{2,\ldots,k\}}\operatorname{rank}\operatorname{Flat}_S T .
 \tag{W8}
\]
On a bare \(g\)-cycle this gives **exactly** \(g2^{k-1}\) for the open walk form of every order \(k\ge2\), and \(g2^{g-1}\) for the first closed form.

**Proof.** Write a Waring decomposition and let \(R\) be the polynomial ring in differentiation operators. Let \(U\subset R_1\) be the first-slot operators. Keep only projective coefficient points of the powers where some member of \(U\) is nonzero, merging duplicate points. Let \(J\) be their homogeneous vanishing ideal, and \(K\) the ideal of operators annihilating *all* first-slot derivatives of \(F_T\). Then \(J\subseteq K\). Indeed those derivatives are sums of powers supported on the retained points, and acting by a homogeneous operator on a power evaluates its symbol at the coefficient point times a falling factorial and a lower power, or gives zero above the degree. Also \(U\subseteq K\) by multilinearity.

Choose \(L\in U\) nonzero at every retained point, possible since a product of finitely many nonzero linear polynomials is nonzero over the infinite field. Multiplication by \(L\) is injective modulo \(J\) by evaluation. In each degree the dimension modulo \(J+(L)\) is therefore the difference of consecutive dimensions modulo \(J\), starting from zero in degree minus one. The latter dimensions stabilize at the number of retained points. To see this, for each point multiply linear forms vanishing at the others individually but nonzero there, and multiply further by powers of \(L\) as needed. These products interpolate every list of values on fixed representatives. Summing the differences shows that the number of points equals \(\dim R/(J+(L))\).

The quotient by \(K\) measures the span of simultaneous derivatives of the vector of first-slot partials. For each set \(S\) of other differentiated slots its contribution is exactly the flattening rank at \(S\), with the first slot recorded by the vector index. Distinct sets have distinct remaining multidegrees and repeated slots give zero. This gives the sum in (W8). In degree one the map from \(R/(J+(L))\) onto \(R/K\) loses at least \(r-1\) further dimensions. In fact any member of \(J\cap U\) vanishes also on the discarded points and hence kills \(F_T\), so the image of \(U\) modulo \(J\) has dimension at least \(r\). Modding out by \(L\) loses at most one. This proves (W8). For the stated cycle forms the empty cut has rank one and every nonempty proper cut rank \(g\), by the distinct starting labels detected by any one slot. The upper bound of (W7) now coincides. \(\square\)

## 5. Orbit closures and actual multiplicities

We work over \(\mathbb C\) with Zariski closure, the common zero set of all polynomial equations on the orbit. Distinguish the actions. Relabeling is simultaneous permutation. On the score polynomial \(\mathrm{GL}_n\) acts by invertible substitution of the \(x_i\), fixing \(t\). On adjacency \(A\in V\otimes V^*\) it acts by conjugation. On ordered path tensors one may even allow independent changes in the different slots. The last action preserves every flattening rank on the orbit, and permits only decreases on its closure, by the vanishing of minors. The same applies to derivative and shifted derivative dimensions by the chain rule and invertibility of the coordinate change. For \(S_n\) every orbit is already closed, being a finite union of points.

### Theorem G1. A score obstruction unaffected by changing the linear factors

Let \(F_D=\operatorname{per}(X+tA)\), or take the determinant, with the same choice for the target. Suppose the hypergraph \({\cal H}_D\) of \(g\)-cycle supports is nonempty and regular, meaning each vertex belongs to the same number of edges. If \(F_E\) lies in the \(\mathrm{GL}_n\)-orbit closure of \(F_D\) for two free inputs, their \(g\)-cycle hypergraphs are isomorphic. The same holds for a normalized immanant with \(L_g\ne0\).

**Proof.** We construct explicit rational tests defined at both displayed forms. Write \(P=F(x,0)\), \(Q=[t^g]F\), \(e=\mathbf1\). On the orbit \(P=\prod_i l_i\) is a product of independent linear forms. Where \(P(e)\ne0\), put \(a_i=l_i/l_i(e)\), and let \(v_i\) be the dual columns, so \(a_j(v_i)=\delta_{ji}\). Define
\[
 c_S=[\prod_{i\notin S}y_i]\ Q\!\left(\sum_i v_i y_i\right)/P(e),
 \qquad |S|=g . \tag{G1}
\]
We need only polynomials in the \(c_S\) invariant under permuting the ordered factors. They are rational in the original coefficients, with denominators nonzero at the displayed score forms. Here are the details. The Taylor series of \(\log(P(e+x)/P(e))\) at zero has homogeneous part \((-1)^{j-1}\sum_i a_i(x)^j/j\) in degree \(j\). Hence we recover every sum of a monomial of the coordinates of \(a_i\) over \(i\), by coefficient extraction. Every polynomial symmetric in the list of rows is a linear combination of sums over distinct row indices of products of such monomials. Expand unrestricted products of sums and subtract all coincidence patterns by induction on the number of rows involved. This recovers every such symmetric polynomial. Inverting the row matrix of the \(a_i\) introduces only powers of its determinant in the denominator. Clear by a sufficiently high **even** power, itself symmetric, to recover the invariant numerator as well. The denominator is nonzero at \(P=x_V\). Consequently identities on this chart extend to its intersection with the orbit closure by clearing denominators. More explicitly, multiplying the cleared equation by the chart denominator makes it vanish also on orbit points outside the chart.

On the orbit, up to simultaneous reordering, \(c_S=\kappa\,1_{S\in{\cal H}_D}\prod_{i\in S}l_i(e)^{-1}\), with \(\kappa=1,(-1)^{g-1}\) or \(L_g/f^\lambda\), respectively. Put \(m=|{\cal H}_D|\) and let \(r\) be its common incidence degree. Every product of \(m+1\) distinct coordinates is zero. This restriction survives in invariant form by taking all elementary symmetric functions of the list of those products. Vanishing of all these functions implies every list member vanishes, by the monic polynomial with those roots. Also
\[
 P(e)^r\sum_{\pi\in S_n}\prod_{S\in{\cal H}_D} c_{\pi S}
             =|\operatorname{Aut}{\cal H}_D|\kappa^m . \tag{G2}
\]
Indeed precisely the automorphisms contribute in the original ordering, and regularity cancels the scalings. The target therefore has at most \(m\) nonzero coordinates and contains a permuted copy of every edge simultaneously. By (6) and chordlessness these nonzero coordinates are exactly its \(g\)-supports. This proves the claim. \(\square\)

The same proof with the product over a spanning regular *subcollection* and the corresponding finite list of all permuted products gives a useful variant. If the source has nonnegative support coefficients with one common nonzero value, the left side of (G2) for that collection is its nonzero embedding count times the indicated power. Thus no target can lose all copies of that collection.

### Theorem G2. Equal orders, different obstructions

Put \(n=g^2\), \(d=g+1\), and compare
\[
 I=I(n,d),\qquad T=C_g[C_g,\ldots,C_g],\qquad
 J=C_n+\{0\to2\}. \tag{G3}
\]
These are strong and free. The graph \(J\) has girth \(n-1>g\) and is prime. Indeed for a proper module of size at least two take a cycle edge entering it from outside. Its tail must hit all members, hence must be 0 and the module must be \(\{1,2\}\). Vertex 3 distinguishes the two. The two possible circuits give the asserted girth.

Both \(I,T\) have regular \(g\)-supports by rotations, including independent rotations in the children. Their hypergraphs are different even after relabeling. In \(T\) a within-child pair is together once, a cross pair \(g^{g-2}\) times. In \(I\) write the forward displacement as \((r-1)d+b\), \(1\le b\le d\), \(1\le r\le q\). In a shortest cycle the first arc segment must have \(r\) steps and the other \(g-r\) by the two ceiling bounds whose sum is \(g\). Counting deficits separately gives pair incidence
\[
 \binom{d-b+r-1}{r-1}\binom{b-1+g-r-1}{g-r-1}. \tag{G4}
\]
This equals one exactly at displacements \(1,n-1\). Indeed the first factor requires \(b=d\) or \(r=1\), and the second \(b=1\) or \(r=g-1\). The graph of pairs of incidence one is therefore a single cycle versus \(g\) disjoint cliques. Theorem G1 obstructs both directions. It also obstructs degeneration of either to \(J\), while the vanishing degree-\(g\) coefficient of \(J\) obstructs the reverse. Thus these three score forms are pairwise incomparable even with arbitrary changes of the \(x\)-basis.

There is a separate **relabeling multiplicity** obstruction. In degree one on the finite orbit, the multiplicity of the standard \(S_n\)-module contributed by the coefficient vector on \(k\)-subsets is one if its vertex-incidence sums are nonconstant, zero otherwise, for \(1\le k<n\). Indeed a map from the permutation space on vertices into the subset space is determined by the image of one basis vector fixed by its point stabilizer. There are just two orbits, containing and avoiding that point. Thus after removing constants one copy remains, realized by centered incidences. The standard space is irreducible since subtracting a transposed nonconstant vector gives a multiple of a coordinate difference and its translates span. Orthogonal projection onto this copy is nonzero precisely for nonconstant incidence sums. Linear functions on the orbit are dual to its linear span by restriction, giving the stated multiplicity. On \(I,T\) this copy is absent in every layer by transitivity. For \(J\) the unique \((n-1)\)-cycle misses vertex 1 and gives one copy in that layer for permanent and determinant. This argument also works for the adjacency row-sum and column-sum maps, where transitive graphs have constant sums and \(J\) does not.

### Theorem G3. A conjugation multiplicity and a Jacobian rank

For a diagonalizable \(n\times n\) matrix \(A\) with \(s\) distinct eigenvalues, \(n\ge2\), the multiplicity of the traceless conjugation module \(\mathfrak{sl}_n\) in polynomial functions on the orbit closure is exactly \(s-1\), where multiplicity means the dimension of the intertwiner space. In polynomial degree **at most** \(k\) this dimension is at least \(\min(k,s-1)\). For arbitrary \(A\) the same lower bound holds with \(s\) replaced by the degree of its least monic annihilating polynomial.

**Proof.** The trace pairing on traceless matrices is nondegenerate, by testing off-diagonal units and diagonal differences. The module is irreducible. Conjugating by diagonal matrices separates every off-diagonal entry through distinct Laurent monomials, so a stable space with any such entry contains a matrix unit. To justify extraction, linear functionals vanishing on the space kill all coefficients of the Laurent polynomial. Permutations then give all units off the diagonal and conjugating by \(I+tE_{ji}\) gives their diagonal differences. A nonzero traceless diagonal element produces an off-diagonal entry by a shear. This proves irreducibility.

Via the trace pairing, intertwiners correspond to equivariant polynomial maps to the traceless matrices. Evaluation at \(A\) is injective on these maps since an equivariant map vanishing there vanishes on the orbit and hence its closure. Its image must commute with the stabilizer. For diagonalizable \(A\) this forces scalar matrices separately on the eigenspaces, by independent block scalings and all changes of basis within blocks. The trace constraint leaves \(s-1\). Conversely the maps
\[
 B\longmapsto B^j-\operatorname{tr}(B^j)I/n,\qquad 1\le j<s \tag{G5}
\]
are independent at \(A\) by the least annihilating degree, equal to \(s\) for diagonalizable \(A\) by polynomial evaluation. This proves all the assertions. In particular a minor of these vectorized maps vanishing for rank reasons throughout a source orbit must vanish on its closure. A target requiring a larger rank is excluded. The differential of conjugation at identity is \(X\mapsto XA-AX\) by multiplying out to first order. Its rank for diagonalizable \(A\) is \(n^2-\sum m_i^2\), since the kernel consists of arbitrary endomorphisms of the eigenspaces of dimensions \(m_i\). \(\square\)

For an interval put \(h=\gcd(n,d+1)\). The only repeated eigenvalue possible in (16) is \(-1\), from \(h-1\) nonidentity roots with \(\omega^{d+1}=1\). Indeed \(f(\omega)=\sum_{j=1}^d\omega^j\ne0\) by coprimality and \(f(\omega)/\overline{f(\omega)}=\omega^{d+1}\). The identity mode is separated by equality in the triangle inequality for \(d\ge2\), and directly when \(d=1\). For fixed \(\omega^{d+1}=c\) the expression \((\omega-c)/(1-\omega)\) is injective unless \(c=1\). Thus \(s_I=n-\max(0,h-2)\). For towers (18) gives \(s_T=1+m(g-1)\). The modes at height \(a\) have modulus between \(g^{a-1}-d_{a-1}\) and \(d_a\). The next lower bound \(g^a-d_a>d_a\) separates levels since \(g\ge3\), and the top constant is distinct by the eigenvalue formula. For (G3), \(h=\gcd(g^2,g+2)\le4\), so \(s_I\ge g^2-2>2g-1=s_T\). This is a strict multiplicity obstruction from the tower to the interval. The chord graph has least annihilating degree \(n\), since the rows \(e_1^\top A^j\), \(0\le j<n\), follow the forced chain through 0 without yet leaving 0. Its trace of \(A^g\) vanishes, unlike the other two. Polynomial conjugation invariants are constant on each orbit closure, so the trace alone separates that graph in both directions.

## 6. Two marked immanant tests and an exterior-power test

### Pointing a cover in two ways

Let \(M=I+qA\), \(g=q+1\), and \(\mathbf1\) be the all-ones vector. For a column \(j\) put
\[
 \delta_j(b)=b_j+q\sum_{i\to j} b_i-\sum_i b_i.
 \tag{C1}
\]
We use two first derivatives of a single character polynomial. Take any nonzero complex character \(\chi\) of \(S_n\), with the trivial character giving the permanent. Write
\[
 Z(X,Y)=\operatorname{imm}_{\chi\bar\chi}
      (\operatorname{diag}X+\operatorname{diag}(Y)A),\qquad
 Z_0=Z(\mathbf1,\mathbf1).
 \tag{C2}
\]
Indeed \(\chi\bar\chi\) is the character of the tensor product with the conjugate representation, by multiplying the two traces. Each allowed permutation has nonnegative weight \(|\chi(\sigma)|^2\), and the identity has positive weight. At the all-ones point put
\[
 f_i=\frac{\partial_{X_i}Z}{Z_0},\qquad
 u_i=\frac{\partial_{Y_i}Z}{Z_0},\qquad f_i+u_i=1.
 \tag{C3}
\]
These are the probabilities of fixing and moving the distinguished point. In the permanent case \(Z_0 f_i=\operatorname{per}(I+A_{V\setminus\{i\}})\). Also \(Z_0\sum f_i\) is the immanant with character the permutation trace, or the sum of the permanent and first nontrivial hook immanant for \(n\ge2\). This follows by splitting the permutation space into constants and the coordinate-sum-zero space. The individual marked derivatives retain which column receives each contribution.

**Theorem C1 (two tests).** Use either row of the table. Require its inequalities for every \(j\), with the same character throughout that test.

| Test | Vector \(b\) | Required inequalities |
|---|---|---|
| Fixed points | \(f\) | \(\delta_j(\mathbf1)+s\delta_j(f)\le0\) for \(s=1,2\) |
| Moved points | \(u\) | \(\delta_j(\mathbf1)+s\delta_j(u)\le0\) for \(s=1,2\) |

Either test gives \(v_q(D)\le1\). More precisely, writing \(B=\sum_i b_i\),
\[
 v_q(D)\le 1+\min_{1\le s\le2}
    \frac{\max_j\{\delta_j(\mathbf1)+s\delta_j(b)\}}{n+sB}.
 \tag{C4}
\]
For the same character, simultaneous passage forces the uniform dual to pass. If either test passes, then \(v_q=1\) exactly when \(M^{-1}\mathbf1\) is nonnegative of sum one. In fact no coordinate of this vector can vanish. Its Cramer numerator is one modulo \(q\), by replacing a column of the identity by ones modulo \(q\). **Positive equality**, meaning a strictly positive probability law with every score at least one, occurs exactly under the following three conditions.

1. All indegrees equal \((n-1)/q\).
2. The marked fixed-point derivatives are constant over the vertices.
3. Every determinant obtained from \(M\) by replacing one column by \(\mathbf1\) has the same nonzero sign as \(\det M\).

In that case both tests pass and the positive law is unique. Every tight interval passes sharply for every character, as does every vertex-transitive graph of degree \((n-1)/q\).

**Proof.** In addition to an ordinary pointed cover allow \(s\) extra colors for the point if it has the specified status. For integer \(s\) this counts the pointed covers with weights from (C2). The relative point weights are \(p_i=1+s b_i\). For all real \(s\in[1,2]\), averaging the scores of a probability law \(w\) with these weights gives
\[
 \min_i(Mw)_i\le \frac{p^\top M w}{n+sB}
 =1+\frac{\sum_j w_j(\delta_j(\mathbf1)+s\delta_j(b))}{n+sB}.
 \tag{C5}
\]
This proves (C4). The tested expressions are affine in \(s\), so the endpoints certify the entire interval. Adding the two tests at any common \(s\) gives \((2+s)\delta_j(\mathbf1)\le0\). Thus the common baseline and two point colors also give a precise incompatibility on uniform failures.

The simplex is compact and the score minimum continuous. At equality every row binds by strict positivity of \(p\). The integer determinant \(\det M\equiv1\pmod q\) is nonzero, so the only possible law is the one stated, which conversely suffices. If the law is positive, (C5) forces every column to bind at both endpoints. Subtracting gives \(M^\top b=B\mathbf1\), then \(M^\top\mathbf1=n\mathbf1\), proving the first condition and \(b=(B/n)\mathbf1\) by invertibility. This proves the second for either test. The third follows by multilinearly expanding each replaced column in the columns of \(M\), which gives the corresponding entry of \(M^{-1}\mathbf1\) times \(\det M\). Conversely the first two conditions give equalities in both tests. The third makes \(M^{-1}\mathbf1\) positive, and multiplication by \(\mathbf1^\top M=n\mathbf1^\top\) gives sum one. Under transitivity relabeling preserves the class weights and is transitive on the marks, and the uniform law has score one at the stated degree. \(\square\)

These are sufficient tests from specified immanant derivatives. They do not require optimizing over arbitrary row laws. The two colors are used for rigidity. The same proof works with any two distinct positive endpoints. The next examples use precisely the table, first with the trivial character and then with a character containing the first nontrivial hook.

### Opposite strict separations on prime graphs

**Theorem C2.** For every \(q\ge2\) and \(m\ge16\) there are two strong prime, two-sided irregular, nonnormal \(\mathrm{QFree}(q)\) graphs of order \(n=qm\), both of girth \(g\), with the following behavior.

| Test or statistic | Early returns | Late returns |
|---|---:|---:|
| Fixed points | strict pass | fail |
| Moved points | fail | strict pass |
| Uniform dual | fail | fail |
| Pillar 25 path thresholds and first-return packing | fail | fail |
| Pillar 40 ordered walk partition and slice ranks, all orders \(k\ge2\) | \(n\) | \(n\) |
| Pillar 43 cycle budgets | fail | fail |
| Pillar 43 two-port test for \(q>2\) | fail | fail |

Here a strict pass gives \(v_q<1\). Rank equality describes information loss, since those ranks alone do not constitute a CH test.

**Construction and proof.** On \(0,\ldots,n-1\) take the forward chain, edges \(k\to0\) for \(k\in K=\{k_1<\cdots<k_m\}\), and the extra edges
\[
 q-1\longrightarrow q+1,\qquad 0,1\longrightarrow x=q+2.
 \tag{C6}
\]
Take \(k_1=q,\ k_2=q+1,\ k_m=n-1\). For \(3\le s<m\) take
\[
 k_s=2q+s\quad\text{(early)},\qquad
 k_s=n-m+s-1\quad\text{(late)}.
 \tag{C7}
\]
Both lists are strictly increasing with \(k_3\ge2q+3\). The Hamiltonian cycle gives strong connectivity. Vertex zero has indegree \(m\) and outdegree two, implying nonnormality from the diagonal of \(A^\top A-AA^\top\). The other indegrees are at most three and the last vertex has outdegree one.

For primeness let a module contain at least two vertices. If it contains zero it must contain 1, since 1 has only one in-neighbor. Successive unique in-neighbors force the chain through \(q\). The vertex \(q+1\) sees \(q\) as an in-neighbor and zero as a non-in-neighbor, so it too belongs. Likewise \(x\) receives from zero and misses \(q\), and now the entire suffix is forced. Otherwise the predecessor of the least member sends to every member, bounding the size by three. The module cannot contain \(x\), since that would force the whole suffix by unique in-neighbors. Among forward edges with target different from \(x\), the only branching is at \(q-1\), leaving only the pair \(\{q,q+1\}\). Vertex \(x\) distinguishes this pair. Hence the graph is prime.

All cycles pass through zero, since deleting it leaves strictly increasing edges. They consist of forward paths to \(k_s\) and the return. The first two endpoints give the ordinary path to \(q\), the ordinary path to \(q+1\) and the path bypassing \(q\) to \(q+1\), with lengths after return \(g,g+1,g\). For every later endpoint \(k=k_s\) the complete list is as follows.

| Route to \(k\) | Cycle size | Number of vertices in \(K\) |
|---|---:|---:|
| Chain | \(k+1\) | \(s\) |
| Bypass \(q\) | \(k\) | \(s-1\) |
| Jump \(0\to x\) | \(k-q\) | \(s-2\) |
| Jump \(1\to x\) | \(k-q+1\) | \(s-2\) |

Thus all later cycles have size at least \(q+3\). In particular the claimed girth holds. There is no disjoint pair, so the identity and the individual cycles exhaust the \(N=4(m-1)\) permanent terms. At column zero the uniform excess is \(1+qm-n=1\). A cycle \(C\) contributes \(1+q|K\cap C|-|C|\) to \(N\delta_0(u)\). The three short contributions sum to \(q-1\), giving
\[
 \begin{aligned}
 N\delta_0(u)
  &=q-1+\sum_{s=3}^m(4(qs-k_s)-3q+2)\\
  &=\begin{cases}
 [(m-3)(2m-7)-2]\,(q-1)+3-9(m-3)&\text{early},\\
 (q-1)[1-2(m-2)(m-3)]+(6-3q)(m-2)&\text{late}.
 \end{cases}
 \end{aligned}
 \tag{C8}
\]
Indeed the final endpoint has \(qs-k_s=1\), and the others give \((q-1)s-2q\) or \(1-(q-1)(m-s)\), respectively. The early expression is at least \(1+(m-3)(2m-16)>2N\), and the late one at most \(1-2(m-2)(m-3)<-N\), using \(m\ge16\). Since \(\delta_0(f)=1-\delta_0(u)\), this proves the strict decisions at zero. At every other column the load for either vector \(\mathbf1+s b\) is at most \(3(1+3q)<n\), below its total. This proves both strict separations.

**Stability under a nontrivial character.** For \(m\ge32\) the decisions persist under *every* reweighting of the covers by numbers in \([1,4]\). In particular take \(\chi\) equal to \(n\) copies of the trivial representation together with the permutation representation. Its squared trace, divided by the harmless constant \(n^2\), is \((1+\#\mathrm{Fix}/n)^2\) and contains the first hook through the permutation summand.

Indeed the new denominator is at most \(4N\). For \(3\le s\le m\) the individual contributions to the numerator of \(\delta_0(u)\) before reweighting are
\[
 t,\quad t-q+1,\quad t-q+1,\quad t-q,\qquad t=qs-k_s .
\]
In the early family each is at least \((q-1)(s-6)\) for \(s<m\) and at least \(-(q-1)\) at \(s=m\). The short contributions are nonnegative. Summing the positive lower bounds with weight one and the negative ones with weight four gives at least
\((q-1)[2(m-6)(m-7)-112]>8N\).
In the late family each is at most \(1-(q-1)(m-s)\), nonpositive for \(s<m\). Including the short cycles and the last endpoint gives at most
\(4(q-1)+16+4\sum_{s=3}^{m-1}[1-(q-1)(m-s)]\le(q-1)[20-2(m-3)(m-4)]<-4N\).
The two numerical comparisons hold at \(m=32\) and their margins increase with \(m\) by subtraction at consecutive integers. Other columns still satisfy the same load bound.

For the rank assertion \(\det A=\pm1\). In any contributing permutation the last vertex must use column zero and every earlier vertex must then move strictly forward, forcing the successor at every step by descending induction. Apply Theorem W3. In particular the indicated ranks are identical on the two examples despite opposite decisions. The bare \(C_n\) has the same ranks and passes the uniform dual, giving another comparison.

### What the older tests see in these examples

We give the numerical comparisons explicitly so that the failed hypotheses can be located independently of the other pillars. The induced graph on \(U=\{0,\ldots,q+1\}\) is a directed \(g\)-cycle with one slot replaced by the edge \(q\to q+1\). It has all joins between successive slots. Its two \(g\)-cycles are the only ones in the full graph.

**Pillar 25.** Take \(\pi\) equal to the average of the two uniform \(g\)-cycle laws. Every slot has mass \(1/g\). In the order-\(k\) walk polynomial \(P_k\) evaluated at \(\pi\), the words that advance a slot at every step already contribute \(g^{1-k}\), by summing independently within slots. Additional words using the internal edge have positive weight for every \(k\ge2\). This beats the threshold \(((1-1/g)/q)^{k-1}=g^{1-k}\) even on the convex hull of cycle laws. For all \(p\ge1\) we have \(\|\pi\|_p^p\le g^{1-p}\), so normalizing \(\pi\) beats the corresponding norm threshold \(g^{k(1-1/p)}g^{1-k}\) as well.

For the short-order shadow comparison, each \(k\)-set with \(2\le k\le q\) supports at most one path. Two different orders would reverse some pair and give a cycle in the induced graph, impossible on at most \(q\) vertices. Among laws maximizing the polynomial choose one with least support. Two support vertices never appearing together could be merged toward the larger linear coefficient at no loss. Thus the support is a clique in the pair shadow. If its clique number is \(c\), the polynomial is bounded above by the elementary symmetric sum on \(c\) letters, hence by \(\binom ck/c^k\). Indeed averaging any two coordinates increases or preserves that sum by the product term, and among maximizers one of least sum of squares must be uniform. Consequently the shadow upper test also fails.

For the rooted \(H\)-radius write \(F_i(y)\) for the sum over walks from \(i\) of the products of the next \(h=k-1\) coordinates. Its positive eigenvalue exceeds the threshold one. Here is a direct existence and comparison proof. Minimize \(\max_i F_i(y)/y_i^h\) over positive \(y\) normalized by \(\min y_i=1\). A finite upper bound \(L\) for the objective implies \(y_{i+1}\le L y_i^h\) around the Hamiltonian cycle, since any first step extends and all factors are at least one. This bounds the sublevel set starting from a minimum coordinate and gives a minimizer by compactness. Choose one with fewest maximizing rows. If some row is slack, decrease all slack coordinates slightly. Their rows stay slack, all maximizing rows weakly decrease in ratio and at least one strictly decreases by an edge to the slack set. Rescaling preserves ratios, contradicting the choice. Thus all ratios agree. A common value at most one forces every successor of a minimum coordinate to be minimal, and every such root to have just one walk, impossible by strong connectivity and branching. The positive eigenvalue therefore exceeds one, as does the radius. Finally any probability on the two shortest returns charges column \(x\) at least \(2q/g>1\) through the common vertices \(0,1\). This defeats the first-return dual packing too.

**Pillar 43.** The shortest coefficient, whether counting single cycles or all covers, is two. It alone contributes \(2(q/(g-1))^g=2\) to the unconditioned budget. Both refinements requiring a unique shortest cycle are inapplicable.

For clarity we also check the full two-port inequality. On the induced set \(U\) use the positive law \(w=\pi|_U\), and put \(Z=\operatorname{diag}(qw_i/(1-w_i))\) locally. Its factors are one on common vertices and \(r=q/(2q+1)\) on the split slot. Direct expansion over the three cycles gives
\[
 \det(I-ZA_U)=1-2r-r^2<0\qquad(q>2).
 \tag{C9}
\]
Every proper restriction is acyclic or a single cycle with some vertices removed from the split slot, and any surviving cycle has product \(r<1\). In particular the complementary block of any two ports is acyclic. For any pair of ports \(P=\{i,j\}\), with \(T=U\setminus P\), form
\[
 K'=A_{PP}+A_{PT}(I-Z_T A_{TT})^{-1}Z_T A_{TP},\quad
 a=w_i,\quad b=w_j,\quad s=a+b,\quad
 e_l=1-s-qsK'_{ll}.
\]
Eliminating \(T\) by block row subtraction leaves \(I-Z_P K'\), and the eliminated determinant is one. Multiplying the resulting two-row determinant by \((1-a)(1-b)\) and expanding gives
\[
 0>(1-a)(1-b)\det(I-ZA_U)
   =\frac{ae_i+be_j}{s}+ab\det(I_2+qK').
 \tag{C10}
\]
If either endpoint \(e_l\) is negative this pair fails already. Otherwise
\(s(e_i/b+e_j/a)\ge(\sqrt{e_i}+\sqrt{e_j})^2\), by the square of the difference of \(\sqrt{ae_i/b}\) and \(\sqrt{be_j/a}\). Dividing (C10) by \(ab\) proves that
\(s^2\det(I_2+qK')+(\sqrt{e_i}+\sqrt{e_j})^2<0\).
No pair passes. Even the endpoint qualification causes no issue. Merging onto a proper support leaves a DAG or a bare \(g\)-cycle. On a cycle with positive weights of sum one the product of the odds factors is at most one, since \(1-w_i=\sum_{j\ne i}w_j\ge q(\prod_{j\ne i}w_j)^{1/q}\) and multiplication cancels all weights. The arithmetic mean bound follows by maximizing the product at fixed sum, where averaging unequal positive entries strictly increases it and a zero gives no maximum. A weighted cycle has spectral radius the geometric mean of its edge factors, by taking its \(g\)th power.

The restriction \(q>2\) in this comparison has a structural reason. At \(q=2\), for any oriented graph and positive probability law with each entry below one, every eigenvector of \(ZA\) gives, on taking absolute values \(y\) and eigenvalue modulus \(\rho\),
\[
 \rho\sum_i (1-w_i)y_i^2/w_i
 \le 2y^\top Ay\le(\sum_i y_i)^2-\sum_i y_i^2
 \le\sum_i(1-w_i)y_i^2/w_i .
\]
The last inequality is weighted Cauchy–Schwarz. Thus a strict spectral violation is impossible there. This finishes the comparisons and Theorem C2. \(\square\)

### Theorem C3. An exterior-power test with no fitted weights

Let \(U\) be the vertices outside every \(g\)-cycle, read from the first allowed coefficient in (12). Take \(B=A[:,U]\), using \(B=A\) if \(U\) is empty. Let \(r=\operatorname{rank}B>0\) and \(I_j=\{i:i\to j\}\). The following test uses only ranks of restrictions of the first open walk matrix.
\[
              1+q\operatorname{rank}B[I_j,:]\le r
                         \qquad(j\in V). \tag{C11}
\]
It implies \(v_q(D)\le1\). Within the passing class a positive law attaining one exists exactly when \(r=n\), all indegrees equal \((n-1)/q\), and \(M^{-1}\mathbf1>0\). It is then unique.

**Proof.** Choose a basis of the columns, forming \(L\) of size \(n\times r\). The generating polynomial of the squared maximal minors is
\[
 \det(L^\top \operatorname{diag}(z)L)=
       \sum_{|S|=r}\det(L[S,:])^2 z_S. \tag{C12}
\]
Expand in columns, discard repeated row indices by alternation and group remaining orders to get the second determinant. This is the squared coordinate measure of the top exterior product. Normalize by its positive sum at one, and let \(h_i\) be the probability of containing \(i\). Every selected set is independent, so \(h(I_j)\le\operatorname{rank}B[I_j,:]\) and \(h_i\le1\). Also \(\sum h_i=r\). Thus \(h/r\) is a dual law by (C11). A positive attaining column law forces all loads to bind, hence every \(h_j=1\), so \(r=n\). The dual is uniform and strictly positive, forcing every row to bind and giving the conditions stated. Conversely the indegree condition gives sum one for the indicated positive solution and proves optimality. The test is sharp on all tight intervals by the invertibility in Theorem W3. \(\square\)

**A family where both marked-cover tests fail.** Take a directed \(g\)-cycle with one slot replaced by a transitive tournament \(a_1,\ldots,a_m\) in increasing order, \(m\ge 6q\), and call this core \(H\). Write \(1,\ldots,q\) for the singleton slots in order after the tournament. Add a path \(u_0\to\cdots\to u_{2q-1}\), arcs from every core vertex to \(u_0\), and arcs from the last path vertex to all odd-indexed \(a_i\). This graph is strong. Any circuit using the path has length at least \(2q+1>g\). The \(g\)-cycles consist of the singleton slots and one tournament vertex. Hence \(U\) is exactly the path. In \(B\) the core rows coincide, the first \(2q-1\) path rows are the remaining unit vectors and the final row is zero. The rank is \(2q\), and on each incoming set the rank is at most one, since it uses only core rows and possibly the last row, or a single path row. Thus (C11) gives \(v_q\le(q+1)/(2q)<1\).

At column \(u_0\) the uniform dual fails since \(1+q(m+q)>m+3q\). For either pointed-cover law at \(s=1\), every row weight is between one and two. Its excess at \(u_0\) is at least \((q-1)(m+q)-2(2q-1)>0\), by canceling the weight at \(u_0\) itself. Thus the two tests fail for **every** character here. Both degrees vary, and \(u_0\) has different indegree and outdegree.

For primeness, a nontrivial module confined to the path is impossible by the predecessor of its earliest vertex, using a core predecessor at index zero. A module meeting the path and core must contain \(u_0\) by following predecessors to the left, which otherwise distinguish its earliest path member from every core member. Then it contains the entire path by successive outgoing edges, since core members hit no later path vertex. Every remaining core vertex sends to \(u_0\) and misses \(u_1\), so the module is full. For a module inside the core meeting several slots, its projection is a module in the directed cycle by complete joins. A directed cycle is prime by considering an entering cycle edge, whose tail has only one successor. Hence all slots are met. Any omitted tournament vertex would then distinguish the first and last singleton slots, forcing the entire core. The last path vertex splits that core. A module contained in the tournament must be an interval since any intervening omission distinguishes its two sides. The alternating last-path incidences split every nonsingleton interval. This proves primeness.

The adjacency is again invertible. If \(Ay=0\), the path rows set every \(y_{u_j}\) with \(j>0\) to zero. Differences of successive tournament rows set \(y_{a_2},\ldots,y_{a_m}\) to zero. The last path row then kills \(y_{a_1}\). Row \(q\) kills \(y_{u_0}\) and the remaining chain equations kill all singleton coordinates. Thus the full partition and slice profile in Theorem W3 persists. The induced core on the singleton slots and any two tournament vertices is the split slot of (C9), and all shortest cycles overload \(u_0\). The same walk, budget and two-port comparisons therefore apply, with the same endpoint restriction on the last comparison.

## 7. Blindness under independent reversals and the exact cost of recovery

The following examples retain the entire inventory of cycle covers on **every labeled induced subgraph**. They also retain all open walks with commutative vertex marks. The lost information can be measured in ordinary polynomial degree, with an unbounded sharp threshold.

### A family with a common labeled inventory

Put \(g=q+1\), fix \(t\ge2\), and form a child \(F\) of order \(h=(t+1)g\). Phase \(i\in\mathbb Z/g\) contains a centre \(c_i\) and a set \(T_i\) of \(t\) satellites. Its exits are
\[
 O(c_i)=\{c_{i+1}\}\cup T_{i+1},\qquad
 O(a)=\{c_i,c_{i+1}\}\quad(a\in T_i).
 \tag{B1}
\]
For \(L\ge g\) and \(E\subseteq\mathbb Z/L\), take
\[
 D_E=C_L[F_0,\ldots,F_{L-1}],\qquad
 F_i=\begin{cases}F^{\rm op}&i\in E,\\ F&i\notin E.\end{cases}
 \tag{B2}
\]
All identifications use the same vertices, including within each child. The centre and satellite rule extends the reversal example in [Pillar 58, §9](../astra_datg58_directed_rep_stability_fi_modules_config_spaces_allq/report.md). Independent reversals, the simultaneous inventories and the polynomial recovery threshold below are the points of using this second cycle.

**Theorem B1.** All \(D_E\) are strong, two-sided irregular, nonnormal and \(q\)-free of girth \(g\). For fixed \(q,t,L\) the following data are independent of \(E\).

* The labeled undirected skeleton, and the inventory on every vertex subset by moved set and cycle type. In particular this includes every character immanant of \(X+uA\) and \(I-ZA\) with all diagonal variables independent.
* For every length, the enumerator of open walks by the commutative product of marks of all visited vertices with repetitions. This includes the injective part.
* Every consecutive cut rank of the ordered walk tensor and of the ordered \(g\)-cycle tensor with vertex slots. Every interior walk rank equals \(L(2g-[2\mid g])\). The walk statement applies to simple paths up through \(q\) edges.

**Proof.** The centre cycle reaches and is reached by every satellite. Inside \(F\) a circuit requires at least \(g\) advances since stationary steps only go from satellites to centres. Reversal preserves girth. Crossings between children in a closed walk require at least \(L\) steps if any occur. Complete joins also give strength. Local outdegrees on centres and satellites are \(t+1,2\), and indegrees are \(2t+1,1\). Each receives the same external increment \(h\). The degree disparity at a centre gives different diagonal entries of \(AA^\top\) and \(A^\top A\).

To change the orientation of a child, reverse every maximal run in it, reading runs cyclically on cycles. Reverse a cycle contained in that child in its entirety. The external arrows still exist because the joins are complete. This involution between the two sets of objects preserves vertices, lengths, disjointness and fixed points. Thus it preserves all the asserted inventories, including walks that revisit children. The squarefree walk terms are precisely the injective ones. A repetition on a walk of length at most \(q\) would supply a forbidden closed walk.

At an interior cut of an open walk, valid prefixes and suffixes simply repeat the rows and columns of \(A\) according to their last and first vertices. All labels occur by strength. For the child matrix \(H=A_F\), its row outputs consist of the \(g\) independent centre expressions \(x_{c_{i+1}}+\sum_{a\in T_{i+1}}x_a\), and the expressions \(x_{c_i}+x_{c_{i+1}}\) repeated over satellites. The latter have kernel on centre coordinates given by alternation, of dimension \([2\mid g]\). Also \(Hx=\mathbf1\) with \(x\) equal to \(1/2\) on centres and \(1/(2t)\) elsewhere, and \(H^\top y=\mathbf1\) with \(y\) the centre indicator. Both totals are \(g\). Consequently for either local matrix \(H_i\) its kernel has zero coordinate sum, and a preimage of \(\mathbf1\) has sum \(g\). A vector in the full kernel with block sums \(s_i\) satisfies \(H_i w_i=-s_{i+1}\mathbf1\), so \(s_i=-g s_{i+1}\). Periodicity forces zero throughout. The full kernel is exactly the direct sum of the local kernels, proving the formula.

For a \(g\)-cycle lying inside a child, reversing the order **within both sides** of a cut reverses the cycle up to rotation. This permutes rows and columns of its flattening. If \(L>g\) these interior blocks exhaust the tensor. If \(L=g\), a crossing cycle has exactly one vertex per child. Apply the same permutations only to words lying entirely in a changed child. On a side of length one the permutation is the identity, and on longer sides no word of a crossing cycle is changed. This proves equality of the full ranks. \(\square\)

### Exact values and a first minimality statement

Write \(V(E)=v_q(D_E)\), \(z=-1/q\), \(b=q/g\), and \(a_i=1-[i\in E]/g\). Then
\[
 \frac{q(1-z^L\prod_i a_i)}{V(E)}
 =\sum_{j=0}^{L-1}z^j\sum_{i\bmod L}\prod_{d=0}^{j-1}a_{i+d}.
 \tag{B3}
\]
In particular \(V(\varnothing)=g/L\), and \(V(E)\) strictly decreases under proper inclusion.

**Proof.** On \(F\), uniform centre columns give scores \(1,2q/g\) on centres and satellites. Uniform centre rows give loads \(1,q/g\). On \(F^{\rm op}\), uniform centre columns give scores \(1,q/g\). Uniform rows on one satellite per phase load each centre by \(q/g\) and every other vertex by at most \(1/g\). These matching bounds give the local values \(1,b\).

For any totals assigned to children by the column player, optimizing inside each child separately gives the reduced matrix \(K=\operatorname{diag}(a)+qA_{C_L}\), since all external terms depend only on the totals. Equivalently local optimal column and row laws lift matching bounds for \(K\). For unnormalized optimal laws take
\[
 x_{i+1}=(1-a_i x_i)/q,\qquad y_{i-1}=(1-a_i y_i)/q .
 \tag{B4}
\]
Each map sends \([0,1/q]\) into itself with positive lower endpoint and slope of magnitude at most \(1/q\). A lap is affine with slope of magnitude below one and has a unique fixed point in this interval by the endpoint inequalities. Thus both laws are positive, with \(Kx=K^\top y=\mathbf1\). Their totals coincide by pairing and equal \(1/V(E)\). Iterating the first recurrence through a lap and summing gives (B3). Constant \(a_i=1\) gives the stated initial value. When a diagonal entry decreases, pair the old normalized optimal row law with the new normalized optimal column law. Their full support makes the decrease strict, and the two equalizer equations identify the two payoffs with the two values. \(\square\)

Take the prefixes \(E_k=\{0,\ldots,k-1\}\) for \(0\le k<L/2\). These graphs are pairwise nonisomorphic by strictness, and none is opposite to another. Indeed reversal reflects the outer cycle and complements membership, giving a rotated prefix of length \(L-k\). At \(L=g\) the first two graphs already give a non-opposite pair with values one and strictly below one.

For recovery let \(p_v=(d_v^+)^2\), and let \(M_+,M_-\) be its sums on one forward and one reversed child, including external degrees. Then
\[
 \mathbf1^\top p=L M_+ + |E|\Delta,\qquad
 \Delta=M_--M_+=g t(3t-1)>0 .
 \tag{B5}
\]
Indeed adding \(h\) to all local degrees cancels from the difference of square sums, and the two degree lists in Theorem B1 give the result. On the prefixes, one quadratic invariant recovers the value. This degree is least among simultaneous-relabeling invariant polynomials in adjacency entries, even in addition to the common data of Theorem B1. Every invariant of degree at most one is constant on this family, since the diagonal vanishes and all off-diagonal entries are in one orbit with fixed total. Here and below the added polynomials must themselves be invariant. The exact number of binary answers needed on the prefixes, allowing arbitrary encoding, is \(\lceil\log_2\lceil L/2\rceil\rceil\), by distinctness and encoding the index.

### A sharp unbounded degree for two reversed children

The count in (B5) does not recover the value on the whole cube. For \(L\ge\max(g,5)\), put \(R=\lfloor L/2\rfloor\), \(D_r=D_{\{0,r\}}\), \(V_r=V(\{0,r\})\) for \(1\le r\le R\).

**Theorem B2.** All \(R\) values are distinct, and these graphs are pairwise nonisomorphic and non-opposite. For \(1\le r<s\le R\) the least degree of an invariant adjacency polynomial separating \(D_r,D_s\) is exactly \(r+4\). On the family of all two-element \(E\), even with Theorem B1's common data, the least degree sufficient to recover the value is \(R+3\). One polynomial of this degree suffices. The optimal number of bits is \(\lceil\log_2 R\rceil\).

**Proof.** The window sum at length \(j\) in (B3) is
\[
 L-2j/g+g^{-2}\big((j-r)_++(j-L+r)_+\big).
 \tag{B6}
\]
Each exceptional position lies in \(j\) windows. To contain both, the first of the two in the window must leave room for the forward distance to the other. This gives the two positive parts, where \(x_+=\max(x,0)\). Subtracting successive distances \(u,u+1\) leaves \(g^{-2}\) precisely at \(u+1\le j\le L-u-1\). Summing these geometric series for \(r\le u<s\) gives
\[
 q(1-z^L b^2)(V_r^{-1}-V_s^{-1})
 =\frac{z^{r+1}(1-z^{s-r})(1-z^{L-r-s})}{g^2(1-z)^2}\ne0 .
 \tag{B7}
\]
The reversed graph has \(L-2\) exceptional children. Its total in (B5) differs from every two-exception total. Every two-element set is a rotation of one of the indicated representatives.

For the lower bound, an invariant polynomial on zero-one adjacency matrices is a linear combination of directed homomorphism counts with at most its degree many arcs. To see this, average each monomial over permutations of the labels. Repetitions of an entry can be erased, and a diagonal factor gives zero. The average is the injective map count of the pattern of distinct indices divided by the number of injections. An unrestricted count is the sum of injective counts of the quotient patterns over all partitions into coincident labels, with loops contributing zero. Induction on the vertex count therefore expresses injective counts using unrestricted ones without increasing the arc count. Disconnected patterns multiply, so it suffices to treat a weakly connected pattern.

Fix an assignment of pattern vertices to children. Each arc is internal or advances one child, or the contribution vanishes. External constraints are now automatic and the count factors over the children. A factor containing fewer than two internal arcs is independent of reversal, since it uses only the order and possibly the arc count of \(F\). Call the remaining children active for this assignment. If two active children have cyclic distance at least \(r\), a connecting simple undirected path of the pattern uses at least \(r\) crossing arcs. There are also at least four internal arcs. Thus at degree below \(r+4\) no assignment can see both exceptional orientations at once, for either distance \(r\) or \(s\). Its contribution equals the all-forward count plus the sum of the individual changes from reversing each exceptional child alone. Summing over assignments, each single change has the same total by rotation. This proves the lower bound for all invariants, including arbitrary lists of them.

For attainment use the open walk with a two-leaf outgoing star at each end,
\[
 T_j=p^\top A^j p,\qquad \deg T_j\le j+4 .
 \tag{B8}
\]
For \(j=r\) a walk with fewer than \(r\) crossings uses an interval of at most \(r\) children. Its endpoint weights depend only on the corresponding local orientations. As above, after summing over starts the contribution is identical for either distance. The walks crossing at every step contribute
\[
 h^{r-1}\sum_i M_i M_{i+r},\qquad M_i=M_++\Delta[i\in E].
 \tag{B9}
\]
The sum of products of the two indicators is one for distance \(r\) and zero for \(s\), since \(r<R\). Thus \(T_r(D_r)-T_r(D_s)=h^{r-1}\Delta^2\). This proves sharpness. The list \(T_1,\ldots,T_{R-1}\) separates all representatives and can be packed into a single polynomial by using these integers as digits in base \(1+(Lh)^{R+4}\). Indeed \(T_j\le (Lh)^{j+5}\) by counting vertex words and bounding the endpoint weights. The last consecutive pair forces degree \(R+3\). Encoding the distance gives the bit bound, necessary by (B7). \(\square\)

These are family-specific information bounds. The examples have substitution modules. No claim of primeness is needed for this blindness result. The degree bound concerns polynomials invariant under simultaneous relabeling, with unrestricted postprocessing of their values. A specified labeled entry can contain orientation information already in degree one.

### Theorem B3. A minimal universal order for a marked determinant

For an arbitrary free graph one rank-one **direction** suffices, even using just the first derivative and its degree-two vertex marks. Fix distinct positive integers \(b_i\) in the vertex labeling, \(b=(b_i)\), and put
\[
 R_D(Z,y)=\det(I-Z(A+y\,b\mathbf1^\top)).
 \qquad
 [y z_i z_j]R_D=-b_i A_{ji}-b_j A_{ij}\quad (i\ne j). \tag{B10}
\]
Indeed the coefficient is read from the two-row principal determinant and the diagonal entries of \(A\) vanish. The three possibilities are distinct by orientation. Thus these data recover \(A\) and (1), simultaneously on every order. The direction is itself a matrix coefficient of the adjugate, since selecting two perturbed columns gives proportional columns. In particular a single first-order response suffices without a list of independent arc variables.

The sharpness here is in the following filtration. Start with the full unperturbed labeled inventory. Allow any number of known additive directions independent of the unknown graph, graded first by positive perturbation order and then by total degree in the vertex markers. Order zero fails by Theorem B1 and (B3). Terms of marker degree at most one see only the constant and the prescribed diagonal, even at higher orders. Rank zero gives no change. This proves minimal positive perturbation order one, marker degree two there, one direction and minimum nonzero matrix rank one. It does not assert that every one of the pair coefficients is required. This labeled observation model differs from the invariant model of Theorem B2.

A finite exact evaluation after recovery uses the constraints \(Mw\ge c\mathbf1,\ \mathbf1^\top w=1,\ w\ge0,\ 0\le c\le q\). All payoffs are in this range. Intersect the affine equality with all choices of \(n\) independent additional tight constraints, keep the feasible points and take the maximum \(c\). To justify attainment by this list, choose an optimum with maximal rank of tight constraints. Any nonzero null direction of these constraints allows a small displacement of either sign. Its \(c\)-component is zero by optimality. Continue to the first new tight constraint, which must exist by boundedness and increases rank. This contradiction proves the prescription. Cramer's rule makes it rational.

## 8. Exact verification and limits

The companion [standalone verifier](./verify_astra_datg80.py) runs from the repository root.

```bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg80_directed_gct_perm_det_immanants_abp_allq/verify_astra_datg80.py
```

The measured run exited **0**, with **0 warnings**, **0 bytes on standard error**, and **0** `__pycache__` directories or bytecode files under the deliverable directory. GNU time recorded **10.72 seconds** of wall time and **34,780 KiB** peak resident memory. The script also checks bytecode suppression, measures its own execution in integer nanoseconds and reads the Linux process high-water mark. Mathematical computations use integers and rational numbers only.

| Subject | Exact finite checks |
|---|---|
| Characters | All partitions and classes through order 10, orthogonality, dimensions, (7)–(9), extremal character equality, all Kronecker triples through order 7, wreath calculations for \(1\le a,b\le4,\ ab\le9\). |
| Marked inventory | Principal determinants, square-zero logarithm, disjoint collections, direct supported permutations and all shapes on 14 tight intervals and 13 substitutions. The interval check also enumerates step words. |
| Signing | All 729 orientations with absences on four labeled vertices, 4,374 replacements, 78 intervals with \(2\le q\le14,\ 1\le d\le6\), petal obstructions, independent blow-ups and a two-level tower. Large negative instances use an inconsistent subsystem. |
| Complexity | 78 open and closed cut comparisons, additional injective and run checks, character blocks, cofactors, partial derivatives and polarization. The exact cycle Waring bound is checked for \(3\le g\le9,\ 2\le k\le g+1\), the two order bounds for the same \(g\) and \(1\le m\le5\). |
| Orbits | Exact root products by reduction modulo cyclotomic polynomials, small power and commutator ranks, rooted pair counts for (G3) at \(3\le g\le6\), and the regular scaling identity. |
| Weighted tests | Tight-interval equality with permanent and squared standard character, 28 strong prime witnesses from (C6)–(C7) at \(2\le q\le8,\ m\in\{16,32\}\), including every port pair on the indicated core. Sixteen further prime instances check the exterior test at \(2\le q\le9,\ m\in\{6q,6q+1\}\). |
| Blindness and recovery | 189 pairs of matching primal and dual bounds for full games, 12 comparisons of induced inventories and full cycle cut profiles, additional whole-child inventories and whole-graph marked evaluations, window and degree formulas, rank-one responses and small exact vertex optimizations. All connected oriented patterns through four arcs give equal homomorphism counts in the first distance comparison, and the five-arc witness separates. |

Several implementation choices provide cross-checks. The character recursion assigns the next part in (4), reorders the reduced exponents with their alternating sign, and drops zero padding. A duplicate exponent gives zero. The wreath dimension check follows by summing (11) against \(f^\rho\). Column orthogonality with the identity leaves only the identity type, giving \((ab)!\, f^\alpha(f^\beta)^a/(a!(b!)^a)\). In the root calculations, dividing \(x^n-1\) by the factors for all proper divisors leaves precisely the primitive roots, since every root has one exact order and roots are simple. Reduction at those roots uses polynomial division over the integers.

For the prime checks fix an anchor \(i\). On the other vertices draw a forcing arrow \(j\to k\) when \(k\) distinguishes \(i,j\) in either direction. A set containing \(i\) is a module exactly when the remaining set is closed under these arrows, by comparison with the anchor. Thus all nonempty such sets are full iff each vertex can reach every other one. Forward and reverse searches from a single vertex test this for each anchor. For the degree lower-bound check, start with a single edge and add one edge touching the current pattern, allowing its other endpoint to be new. Every weakly connected graph can be built this way by starting with a spanning tree. Canonicalization over all permutations removes duplicates. Loops and digons map nowhere. The resulting numbers of connected patterns with one through four arcs are \(1,3,10,39\).

These computations check finite specializations and independent expansions. The quantifiers over all cutoffs, heights, orders and allowed weights come from the proofs. In particular, the separation against Pillar 40 concerns a rank profile, the two-port comparison has the boundary proved after (C10), and recovery costs depend on the observation model. The blind examples separate values, including equality from strict slack. They do not separate satisfaction from violation of weighted CH. No Lean certification or proof of unrestricted CH is asserted.

