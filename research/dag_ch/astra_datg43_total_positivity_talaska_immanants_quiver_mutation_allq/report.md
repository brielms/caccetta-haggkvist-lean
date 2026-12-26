# Boundary minors, cycle characters and mutation in digraphs of prescribed girth

**Directed Algebraic and Topological Graph Theory · Pillar 43**

## Abstract

Let \(q\ge2\). We prove the weighted Caccetta–Häggkvist inequality for oriented graphs of girth greater than \(q\) admitting an admissible quasi-Cartan companion, in particular for mutation-acyclic quivers. The key is a switching lemma on every directed ball of radius \(q-1\). We give separate proofs for finite mutation type and for quivers with a reddening sequence of length at most \(n+q-1\). Among the sharp circulants with steps \(1,\ldots,d\), precisely \(d=1\) is mutation-acyclic. The remaining circulants have infinite mutation classes.

Two other sufficient conditions use the inventory of cycle covers and a two-vertex boundary determinant. We classify the initial intervals of total nonnegativity of the score matrix, its walk analogue and the finite walk sum. Girth delays the contribution of cycles to a boundary minor but leaves the sign of its matching intact. We compute the first correction, give formulas for arbitrary minors and irreducible immanants under substitution, and characterize robust determinant dominance.

Two separation results concern the information lost by these measurements. In the first, hiding two vertices suffices to lose the distinction between equality and strict slack while retaining every ordinary irreducible immanant. In the second, two strong prime graphs are mutation equivalent and have identical principal immanants and a common multi-vertex boundary matrix, yet their exact game values differ. The unrestricted CH problem remains open.

## 1. Conventions and dependencies

All graphs are finite, simple, loopless and nonempty unless used as empty restrictions. Write \(A_{ij}=[i\to j]\), \(O(i)=\{j:i\to j\}\), \(n=|V|\), \(g=q+1\), and \(\gamma\) for directed girth, possibly infinite. The condition \(\mathrm{QFree}(q)\) means \(\gamma\ge g\). Removing repetitions shows that it excludes all positive closed walks of length at most \(q\). In particular \(A_{ij}A_{ji}=0\). We label from zero and take submatrices in increasing order. Put
\[
 M(t)=I+tA,\quad M=M(q),\qquad
 R(t)=(I-tA)^{-1},\qquad W_q(t)=\sum_{r=0}^q t^r A^r.
\]
Walk sums are formal at zero. At real arguments \(R\) denotes rational evaluation where defined. At \(t=\pm q\) the inverse exists since the determinant is \(1\bmod q\).

On the probability simplex \(\Delta_V\) set
\[
 v_q(D)=\max_{w\in\Delta_V}\min_i(Mw)_i
       =\min_{p\in\Delta_V}\max_j(M^\top p)_j .                    \tag{1}
\]
The second identity is finite minimax. The weighted assertion here is \(v_q\le1\), equivalently \(\min_i(Mw)_i\le\sum_iw_i\) for all \(w\ge0\). At unit weights it gives the literal \(n\ge1+q\delta^+\). We use the finite game throughout. The [Lean declarations](../../../LeanCH/DATG/Core.lean) also have a soft-kernel formulation with different hypotheses. For exact values it suffices to supply
\[
 x,y\ge0,\quad Mx\ge\mathbf1,\quad M^\top y\le\mathbf1,\quad
 \mathbf1^\top x=\mathbf1^\top y=Z>0 .                           \tag{2}
\]
Normalizing both vectors proves \(v_q=1/Z\). A row probability supported in a terminal strong component has zero load outside it.

Let \(I(n,d)\) have steps \(1,\ldots,d\) on \(\mathbb Z/n\), \(T_d=I(qd+1,d)\), \(C_m=I(m,1)\). The step sum gives \(\gamma(T_d)=g\). Both uniform laws in (1) give value one there. In \(B[H_i]\) replace each base vertex by its nonempty child and each base arrow by a complete join. We use the girth and game substitution laws of [Pillar 15, §§1–3](../astra_datg15_operadic_substitution_and_grand_allq_unification/report.md). In particular freeness passes to and from all factors. A module is a subset seen uniformly in each direction by every outside vertex. Prime means there is no proper module of size at least two.

The following previous results fix the comparison points.

* [Pillar 3, Proposition 2 and Theorem 7](../astra_datg3_quiver_path_algebra_nullstellensatz_modq_allq/report.md) give the complementary path expansion and equality rigidity for \(q\) disjoint open rows avoiding each prescribed column.
* [Pillar 12, Theorems 4.2 and 7.1](../astra_datg12_tropical_geometry_chip_firing_and_directed_sandpiles_allq/report.md) give the marked determinant under substitution and a switch invisible to several integral invariants.
* [Pillar 19, Theorem 16](../astra_datg19_polyhedral_tropical_ehrhart_lorentzian_allq/report.md) tests simultaneous signed complementary minors of \(M-\mathbf1\mathbf1^\top\). The two-port test below uses a different pencil, and gives a sufficient condition.
* [Pillar 34, Theorem 6](../astra_datg34_directed_incidence_hopf_algebras_and_chromatic_symmetric_allq/report.md) packs chains in reverse distance layers. Our switching argument instead controls all edges within a forward ball. [Pillar 28, §3 and the reversal construction](../astra_datg28_directed_optimal_transport_sinkhorn_schrodinger_allq/report.md) supply permanent transfers and earlier value separations.

## 2. What a boundary minor measures

[Postnikov's disk networks](https://math.mit.edu/~apost/papers/tpgrass.pdf) have a cyclically ordered boundary, a source chart and signs for winding and boundary order. In that setting [Talaska's 2008 formula](https://arxiv.org/abs/0801.4822) expresses the Plücker coordinates by positive flow polynomials divided by a positive conservative-flow polynomial. An abstract directed graph supplies neither a disk embedding nor those signs. The result relevant to its raw walks is [Talaska, *Determinants of weighted path matrices*, Theorem 2.5](https://arxiv.org/pdf/1202.3128). We distinguish a minor of this matrix from a disk boundary measurement throughout.

Give each arc an independent commuting variable times \(t\), or specialize all variables to one. Write \(D_U=\det(I-tA_U)\), incorporating the variables in \(A\). For equal-sized ordered sets \(I,J\), a system \(P\) consists of vertex-disjoint simple paths from \(I\) bijectively to \(J\), with the forced zero paths at \(I\cap J\). Denote its length, product of arc variables, matching sign and used vertices by \(\ell(P),a(P),\epsilon(P),V(P)\). For any port lists take the corresponding rectangle of \(R\), with the specified order signs.

### Theorem 1. Signed truncation, first correction and boundary signs

Put \(L_{IJ}=\sum_P\epsilon(P)a(P)t^{\ell(P)}\). Then
\[
 \det R_{I,J}
 =\frac{(-1)^{\sum I+\sum J}\det(I-tA)_{J^c,I^c}}{D_V}
 =\sum_P\epsilon(P)a(P)t^{\ell(P)}\,\frac{D_{V\setminus V(P)}}{D_V}. \tag{3}
\]
Each quotient on the right has nonnegative integer coefficients in the arc variables and \(t\). With \(c_j(P)\) the weight sum of simple \(j\)-cycles meeting \(V(P)\), counted up to rotation,
\[
 \frac{D_{V\setminus V(P)}}{D_V}
 =1+\sum_{j=g}^{2g-1}c_j(P)t^j+O(t^{2g}).                       \tag{4}
\]
Consequently if the shortest system has length \(b\), the bare signed sum is exact through degree \(b+q\). At \(b+g\) the correction is the signed sum of incidences of shortest systems with \(g\)-cycles. With no system the minor vanishes.

With independent variables, coefficientwise nonnegativity through any degree \(h\) is equivalent to **every system of length at most \(h\) having even matching**. The same equivalence holds without a degree bound. After uniform specialization the exact short test through \(q\) compares the numbers of even and odd systems separately at each total length. For a \(k\)-row rectangle \(X\), the chart \([I_k\mid X]\) has coordinate on the identity columns \(I^c\) and measurement columns \(J\) equal to
\[
             \operatorname{sgn}(I^c,I)\det X_{I,J}.                \tag{5}
\]
Here the sign sorts the concatenated list into row order.

**Proof.** Equation (3) is Jacobi complementation followed by the path expansion of Pillar 3, or directly Talaska's general theorem. The unused determinant sums vertex-disjoint cycle collections with sign \((-1)^{\#\text{cycles}}\). This proves (4) by division, as two cycles cost at least \(2g\). For all orders use
\[
 \log(D_{V\setminus S}/D_V)=
 \sum_{m\ge1}\frac{t^m}{m}
       \big(\operatorname{tr}A^m-\operatorname{tr} A_{V\setminus S}^m\big).
\]
The difference counts based closed walks meeting \(S\). Exponentiation preserves nonnegativity, and formal division by a series with constant term one proves integrality. An odd system contributes its own squarefree monomial with coefficient \(-1\). Its arcs have no cycle, so no nonconstant quotient term can yield that monomial. Its directed chains and the prescribed zero paths recover the matching uniquely. The converse follows from positivity of the quotients. Expanding on the identity columns gives (5). \(\square\)

The bound is attained by the diagonal entry on \(C_g\), equal to \(1/(1-t^g)\). Two disjoint arrows \(0\to3,1\to2\) give minor \(-t^2\) on rows \(0,1\) and columns \(2,3\) for every cutoff. A single jump across a stationary path already gives \(-t\). Thus even an acyclic graph can fail the proposed unsigned short-horizon assertion. An order-preserving linkage hypothesis restores it.

### Exact interval and substitution formulas

Write \(p(z)=z+\cdots+z^d\), \(n=qd+1\), \(\zeta\) a primitive \(n\)-th root and \(F_{ia}=\zeta^{ia}\). In the following formula use \(f_a=1+tp(\zeta^a)\) for \(M(t)\), \(f_a=(1-tp(\zeta^a))^{-1}\) for \(R(t)\), and \(f_a=\sum_{r=0}^q(t p(\zeta^a))^r\) for \(W_q(t)\). Every minor, including every boundary coordinate by (5), is
\[
 n^{-k}\sum_{|S|=k}\det F_{I,S}\det\overline F_{J,S}
                          \prod_{a\in S}f_a .                    \tag{6}
\]
Indeed the columns of \(F\) diagonalize the forward shift and \(F^*F=nI\). Apply Cauchy–Binet. In particular \(\det M(t)=\prod_a(1+tp(\zeta^a))\). For a rational implementation the first row of \(R\) is the coefficient list of \((1-tp(z))^{-1}\bmod(z^n-1)\). The \((i,j)\) entry uses residue \(j-i\). Through degree \(q\) there is no wrap in \(p(z)^r\). At degree \(g\) a return has deficits from \(d\) summing to \(d-1\), giving \(\binom{q+d-1}{q}\) returns per starting point and \(n\binom{q+d-1}{q}/g\) shortest cycles. Every such return is simple by girth.

For a substitution let \(U\) be the matrix of child indicators, \(B\) also denote the base adjacency matrix, \(Z=\bigoplus_i R_{H_i}(t)\), \(P=I-tB U^\top ZU\). Then
\[
 D_V=(\prod_i D_{H_i})\det P,\qquad
 R=Z+tZU P^{-1}B U^\top Z .                                      \tag{7}
\]
The determinant specializes to Pillar 12 at \(-q\). Factor out \(Z^{-1}\) and use \(\det(I-XY)=\det(I-YX)\), or multiply the inverse formula by \(Z^{-1}-tUBU^\top\). For an explicit minor rule write either matrix as \(H+LKR^\prime\), using (7) or \(H=\bigoplus M_{H_i}(t),L=U,K=tB,R^\prime=U^\top\). Choose equally many row and column positions \(S,T\) in \(I,J\) for the second summand. Sum
\[
 (-1)^{\sum S+\sum T}\det H_{I\setminus I_S,J\setminus J_T}
 \sum_{|E|=|F'|=|S|}
 \det L_{I_S,E}\det K_{E,F'}\det R^\prime_{F',J_T}                \tag{8}
\]
over those choices. Multilinearity, Laplace expansion and Cauchy–Binet prove the formula. Only one external row and column per child can occur in the rank-one child factors. These are rational identities before specialization. At removable intermediate poles use (3) or cancel first.

## 3. Total nonnegativity in a fixed linear order

A matrix is TN if every minor is nonnegative, TP if every nonempty minor is positive. Define the TN radius as the supremum of \(r\ge0\) for which the family is defined and TN for all \(0<t<r\). This distinguishes an initial interval from isolated points. Call the order **adjacent** if every arc joins consecutive labels, in either direction. A run is a maximal consecutive chain of adjacent arrows all pointing the same way. Isolates need no run.

### Theorem 2. Three radii and the pointwise tests

1. The radii for \(M(t)\) and \(R(t)\) are infinite in an adjacent order and zero otherwise. For \(R(t)\) adjacency is necessary and sufficient at **every** positive point of definition. For \(M(t)\) it is necessary and sufficient when \(0<t<1\).
2. At any \(t>0\), including \(q\), use the following exact additional test for \(M(t)\). Every arc \(i\to j\) must force \(i\to k\to j\) for every strictly intervening \(k\). Within each run, transpose if necessary to point forward, and put \(H=I+A_{\rm run}\). For all equally sized \(I,J\) in the run require
\[
 \sum_{U\subseteq I\cap J}(-1)^{\sum_{u\in U}(\operatorname{pos}_I u+
 \operatorname{pos}_J u)}
 (1-t)^{|U|}t^{|I|-|U|}\eta(I\setminus U,J\setminus U)\ge0.       \tag{9}
\]
The coefficients \(\eta(K,L)\) are computed from the row intervals of \(H_{K,L}\). Take successive column differences, keeping the first column, and regard each row as a signed incidence edge with the last ground column deleted. Use zero unless the edges form a tree on the columns and ground, and otherwise the sign from leaf elimination. The empty coefficient is one.
3. For \(W_q(t)\) the radius is infinite precisely for an adjacent order whose runs have at most \(q\) arrows, and zero otherwise. The same condition decides TN at every \(t>1\). For formal minors reduced modulo \(t^{q+1}\), coefficientwise TN of each of the three families is equivalent simply to adjacency.
4. For \(n>1\) none of the three families is TP at any positive point. All three radii vanish on \(T_d\) in every order. In its natural order \(W_q(t)\) is TN at a positive point exactly when \(d=1,t=1\).

**Proof.** In any nonnegative matrix \(X\) of positive diagonal, TN forces \(X_{ik}X_{kj}\ge X_{ij}X_{kk}\) for \(k\) between \(i,j\). For \(M(t)\) a jump therefore requires both shorter arcs and \(t^2\ge t\). Iterating forces all adjacent edges of the interval in the same direction. It also forces every subinterval of the jump to be an arc in that direction. Thus all arcs lie within runs, and the forward run rows of \(H\) are consecutive ones. In particular a cyclic graph cannot pass. The whole score matrix is the product of the run matrices embedded by identities. At a shared endpoint both arrows enter or both leave, so cross products of distinct off-diagonal parts vanish. TN passes to products by Cauchy–Binet and to these interval embeddings. Conversely each run is principal. Expanding \(tH+(1-t)I\) in the chosen diagonal entries gives (9). Column differencing turns each interval into a \(+1\) and a \(-1\), with a missing right endpoint grounded. An empty interval gives a zero row. A cycle gives dependence, and deleting a nonground leaf proves the tree rule by induction. This computes the full acceptance set by integer polynomials. A forward bidiagonal run is TN by the unique possible increasing matching, as is its transpose.

For an invertible TN matrix its checkerboard-conjugated inverse is TN by Jacobi, and conversely. With \(S_{ii}=(-1)^i\), TN of \(R\) forces \(S(I-tA)S\) to be TN. All arcs must span odd gaps by entry signs. The jump condition would then force an even gap. Conversely for adjacent arcs the conjugate is \(M(t)\), which passes for every \(t>0\).

For each family a jump gives a minor with leading term \(-t\). In an adjacent order all walk minors are coefficientwise nonnegative by (3), since a disjoint linkage on a line cannot reverse any pair. The same holds for \(M\) by the bidiagonal products. Reduction commutes with taking minors. If a run has \(q+1\) arrows, restrict to that segment, oriented forward. The \(W_q\) minor on \(0,1,q\) against \(1,q,q+1\) is \(-t^{q+1}\) (factor the powers by row and column). If all runs have at most \(q\) arrows then \(W_q=R\).

For the pointwise necessity at \(t>1\), \(W_q\) has diagonal one and every positive off-diagonal entry exceeds one. No pair can be positive in both directions. Its support obeys the jump condition, so its arcs, including the original arcs, lie in monotone runs. Each positive adjacent entry must be an actual arrow, since a monotone path between adjacent labels has length one. Choose a shortest original jump of length \(b\ge2\), reversing order if necessary. On its interval the only other arrows are unit arrows. If \(b>q+1\), even the first endpoint to the penultimate point has zero entry, contradicting the jump condition. If \(b\le q\), the entry \(t^b+t\) exceeds the product \(t^{b-1}t\) at the penultimate point. For \(b=q+1\) the three-row minor above changes to \(-t^{q+1}+t<0\), since the cofactor of the upper-right entry is one. This excludes all jumps.

For TP, a strictly totally positive matrix has simple positive spectrum. Indeed its compounds are entrywise positive. Perron simplicity and strict dominance on successive exterior powers force strictly decreasing eigenvalue moduli and positive successive products. Since \(A\) commutes with each family, it would preserve each real eigenline and have real spectrum. But \(\operatorname{tr} A^2=0\), so \(A=0\) in this eigenbasis. The identity fails TP for \(n>1\). Finally \(W_q(T_d)\) is a positive circulant, since the first \(q\) steps reach every residue. If its first row is \(u\), consecutive two-row and two-column minors impose \(u_j^2\ge u_{j-1}u_{j+1}\) at every cyclic index (all differences occur). Multiplication forces equality, hence constancy. The entries at offsets \(0,1,2\) are \(1,t,t^2+[d\ge2]t\). This leaves precisely the indicated all-ones matrix. \(\square\)

**Evaluating the finite sum away from zero.** For completeness, the following integer test covers arbitrary positive points of \(W_q\), including possible exceptional points in \((0,1]\). Form the acyclic network on \((i,a)\), \(0\le a\le q\), with arcs \((i,a)\to(j,a+1)\) of weight \(t\) for every original arrow. Give each \((j,a)\) a unit exit to a common terminal \(j^*\) for that label. For each pair \(I,J\), count disjoint linkages from layer zero to the terminals by total number of forward steps \(l\) and matching parity, obtaining \(E_l,O_l\). Intersect the polynomial tests
\[
                 \sum_{l=0}^{q|I|}(E_l-O_l)t^l\ge0 .
\]
This gives exactly the TN set. The path matrix is \(W_q\), and (3) on this network has no cycle factors. This is a finite sign test by integer polynomials, or one may isolate their real roots and test the intervening intervals and the roots themselves. Here disjointness concerns space **and time**. Discarding terms above degree \(q\) before the sign test would erase the long-run obstruction.

**Substitution and equality.** In concatenated child order, adjacency holds precisely when each child is adjacent and every base arrow joins consecutive singleton children. Indeed the most distant pair across a join must be consecutive. For the finite sum also test the lengths of the resulting runs. If relabeling is allowed, adjacency is possible precisely when the underlying graph is a disjoint union of paths, including isolates. These tests and (9) apply without any bound on substitution depth. A transitive triple in forward order gives a radius-zero score matrix which passes exactly at \(t\ge1\).

Each TN hypothesis on the full score or full resolvent at a positive point, and the finite-sum hypothesis at \(q\), therefore gives an acyclic graph and weighted CH. A sink row suffices. Equality is possible precisely when there is a sink receiving from every other vertex, and the only sharp law is its point mass. Indeed every sink row would require mass one. This explains why boundary tests that retain only selected ports are of greater interest.

## 4. The cycle inventory and immanants

Let \(N_\nu\) count disjoint collections with decreasing list of lengths \(\nu\), omitting fixed points. Set \(N_\varnothing=1\), \(\widehat\nu=(\nu,1^{n-|\nu|})\), and use \(p_\mu\) for power sums in a symmetric-function alphabet. Define
\[
 \mathcal Z_D(t)=\sum_\nu N_\nu t^{|\nu|}p_{\widehat\nu}.
\]
It records all ordinary irreducible immanants at once. We use \(\chi^\lambda\) for the ordinary character of \(S_n\), \(f^\lambda=\chi^\lambda(1)\), and write \(J_\lambda=\operatorname{Imm}_\lambda(M(t))\). A bar divides by \(f^\lambda\).

### Theorem 3. Exact characters, transfer and the limits of dominance

The following formulas hold with the same \(q\) at every order.
\[
 \mathcal Z_D(t)=\sum_{\lambda\vdash n}J_\lambda s_\lambda,\qquad
 J_\lambda=\sum_\nu N_\nu t^{|\nu|}\chi^\lambda(\widehat\nu).
                                                                    \tag{10}
\]
All parts of \(\nu\) are at least \(g\). In particular \(\overline J_\lambda=1+O(t^g)\). Put \(P_S=\operatorname{per}M(t)_{S,S}\), \(D^+_S=\det M(t)_{S,S}\). Then
\[
\begin{aligned}
 (1+u)\sum_{r=0}^{n-1}J_{(n-r,1^r)}u^r
   &=\sum_{S\subseteq V}u^{|S|}D^+_S P_{S^c},\\
 J_{(n-r,r)}&=[u^r](1-u)\sum_{S\subseteq V}u^{|S|}P_S P_{S^c}
                      \qquad (0\le 2r\le n).                       \tag{11}
\end{aligned}
\]
The permanent dominates the absolute normalized immanant at nonnegative weights, even coefficient by coefficient in absolute value. At positive weights \(\operatorname{per}M=\det M\) exactly when every directed cycle is odd. The inequalities
\[
            \overline J_\lambda\ge\det M(t)\quad\text{for all }\lambda
                                                                    \tag{12}
\]
hold for **every independent positive weighting of the arcs** exactly when every cycle is even and no two cycles are disjoint. Equivalently (12) holds coefficientwise with independent variables. Both universal determinant dominance and Schur positivity fail already at the common weight \(q\), even on strong graphs with positive determinant.

**Proof.** A contributing permutation is precisely a cycle collection completed by fixed points. The Frobenius change of basis \(p_\mu=\sum_\lambda\chi^\lambda(\mu)s_\lambda\) gives (10). For the hook identity, the exterior powers of the standard representation afford the hooks. The permutation representation adds one trivial summand, hence the factor \(1+u\). Its exterior trace counts invariant subsets with the sign of the restriction. Equivalently the generating polynomial on a permutation of type \(\mu\) is \(\prod_{a\in\mu}(1-(-u)^a)\), by diagonalizing each cycle. The unsigned action on \(r\)-subsets has character \(\sum_{j=0}^r\chi^{(n-j,j)}\) for \(2r\le n\), by the two single-row Pieri rule \(h_{n-r}h_r=\sum_{j\le r}s_{(n-j,j)}\). Subtraction gives the second line. These standard character identities can also be used entirely in integers. For \(b=\ell(\lambda)\), \(\delta=(b-1,\ldots,0)\), the alternant definition of Schur functions in (10) gives
\[
 \chi^\lambda(\mu)=[x^{\lambda+\delta}]
       \det(x_i^{b-j})_{1\le i,j\le b}
       \prod_{a\in\mu}\sum_{i=1}^{b}x_i^a .                        \tag{13}
\]
Indeed only the specified decreasing exponent vector survives. This provides an independent algorithm for the full table.

Unitarize by averaging the inner product over the group. Each eigenvalue has modulus one, so \(|\chi^\lambda|\le f^\lambda\). Equality of permanent and determinant requires every contributing permutation to be even, equivalent to the single-cycle assertion. For (12) an odd permutation always contributes at least its determinant coefficient. A nonidentity even permutation has strictly smaller normalized standard character than one, since the standard character is the number of fixed points minus one. Such a permutation exists exactly when there is an odd cycle or two disjoint even cycles. To see necessity even for numerical independent weights, put a common large parameter on its arrows and weight one elsewhere. First set all remaining arc weights to zero. The only highest-degree term then uses every selected arrow, with all other vertices fixed. Its difference coefficient is negative. Choose a sufficiently large finite parameter and perturb the zero weights to small positive values. This proves both versions. \(\square\)

**Uniform signs and counterexamples.** For uniform \(t\), (10) is also an exact test at a specified parameter. For each moving size \(k\), the difference in (12) has coefficient equal to the sum over odd permutations of \(1+\chi^\lambda/f^\lambda\) minus the sum over even permutations of \(1-\chi^\lambda/f^\lambda\) at that size. Positive and negative contributions can now combine. For the determinant, if \(a_k\) is the number of even minus odd contributing permutations of moving size \(k>0\), the exact sign at \(q\) is positive iff \(\sum_{k>0}a_k q^{k-1}\ge0\), since the constant term is one. There is no zero case.

* On \(C_m\), \(\operatorname{per}=1+t^m\), \(\det=1-(-t)^m\), and the normalized hook is \(1+(-1)^r t^m/\binom{m-1}{r}\). For odd \(m=2q+1\) the standard immanant is negative at \(q\), strictly below the positive determinant. For even \(m=2q+2\) the determinant is negative, as in Pillar 3. Identifying one vertex of these two cycles gives both parities on a strong graph, with determinant \(1+t^m-t^{m+1}\) for the odd \(m\).
* Replace one slot of the odd cycle by two independent vertices. Each nonempty collection consists of one \(m\)-cycle and one fixed point, in two ways. Now \(n=m+1\), \(\det=\operatorname{per}=1+2t^m\) and \(J_{(n-2,2)}=n(n-3)/2-2t^m\) by (11). This is negative at \(q\), since \(2q^{2q+1}> (q+1)(2q-1)\). Thus there is no dominance ordering extending the proposed lower bound, even on two-row shapes. These examples concern nonsymmetric matrices and do not challenge inequalities with positive semidefiniteness hypotheses.
* For the [Kazhdan–Lusztig immanants of Rhoades and Skandera](https://mathweb.ucsd.edu/~bprhoades/kl2j.pdf), take the [convention of Definition 1.1](https://arxiv.org/pdf/2002.07851) with coefficients \((-1)^{\ell(v)-\ell(w)}P_{w_0v,w_0w}(1)\) for \(v\ge w\) in Bruhat order. On the naturally labeled cycle only the identity and \(c=s_1\cdots s_{m-1}\) occur, using one-based adjacent transpositions and function composition. Take \(w=s_1\cdots s_{m-2}\). It is nonidentity and covered by \(c\). The length-one interval has polynomial one by the normalization and degree bound. The immanant is exactly \(-t^m\). This is distinct from an ordinary character immanant. The [total positivity setting of Stembridge and Haiman](https://web.math.berkeley.edu/~mhaiman/ftp/heckeimm/jams1.pdf) imposes hypotheses absent here.

**Evaluation on the requested families.** Equation (6) gives every \(D^+_S\) on \(T_d\). In its real Fourier product nonreal modes pair to positive numbers at \(t=q\) by nonsingularity. Mode one gives \(1+qd\), and mode \(-1\) appears only at even order, when \(d\) is odd and its factor is \(1-q\). Thus the determinant is negative exactly at even order. For \(P_S\) use the following restriction of [Pillar 28's transfer](../astra_datg28_directed_optimal_transport_sinkhorn_schrodinger_allq/report.md). On subsets \(T\subseteq\{0,\ldots,d-1\}\), at row \(i\) allow \(j\in\{0,\ldots,d\}\setminus T\) with \(0\in T\cup\{j\}\). Give the transition
\[
             T\longmapsto\{a-1:a\in T\cup\{j\},\ a>0\}
\]
weight one for \(j=0\), \(t\) otherwise. Outside \(S\) allow only \(j=0\). The trace of the ordered product is \(P_S\), since forcing the complementary positions fixed is exactly principal restriction. For \(S=V\) this is one transfer matrix to power \(n\). Equations (11) now compute every hook and two-row polynomial using no character enumeration.

For arbitrary substitution let \(S_i\) be the selected vertices in child \(i\), and \(r_i(a)\) the sum of permanents of all square submatrices of size \(|S_i|-a\) of its selected score matrix. Sum over nonnegative integer arrays \(k_{ij}\) supported on base arrows with row and column sums both \(a_i\le|S_i|\) at \(i\). Then
\[
       P_S=\sum_k t^{\sum_i a_i}
       \frac{\prod_i (a_i!)^2 r_i(a_i)}{\prod_{ij} k_{ij}!}.        \tag{14}
\]
Indeed internal matches leave \(a_i\) sources and targets. Distribute sources by destination using multinomial coefficients and biject the arrivals to targets. This is the principal version of the rook formula of Pillar 28. For a cyclic base all \(a_i\) coincide and (14) reduces to \(\sum_a\prod_i(a!t^a r_i(a))\). Use (7) on the restricted graph for \(D^+_S\), omitting empty children. For a general shape one may also use
\[
 J_\lambda=\sum_{\pi\in S_b}\operatorname{sgn}(\pi)
        \sum_{\substack{V=S_1\sqcup\cdots\sqcup S_b\\
                    |S_i|=\lambda_i-i+\pi(i)}}\prod_i P_{S_i}.       \tag{15}
\]
An impossible size gives zero. This follows by expanding (13), because allocation of whole cycles to labeled boxes is precisely an invariant ordered decomposition. Equations (6)–(8) and (11)–(15) are finite formulas at every depth, with no assumption that individual child equalizers are positive.


## 5. Weighted CH from the cycle inventory and two boundary ports

### Theorem 4. Cycle budgets with and without a specified shortest cycle

Write \(b_l=[t^l]\operatorname{per} M(t)\) and \(c_l=N_{(l)}\). Either of the following numerical conditions implies weighted CH.
\[
 \sum_{l\ge g} b_l\left(\frac q{l-1}\right)^l\le1,                \tag{16}
\]
\[
 b_g=1,\qquad
 \sum_{l>g} b_l\,\frac qg\left(\frac q{l-2}\right)^{l-1}\le1.       \tag{17}
\]
One may replace \(b_l\) by \(c_l\) throughout. More generally, if \(v=v_q(D)\ge1\) and there is no sink, then
\[
                     1\le\sum_{l\ge g} c_l(q/(lv-1))^l.            \tag{18}
\]
For a third test let \(C\) be the unique \(g\)-cycle. Suppose there is at most one simple cycle on each exact vertex set containing \(V(C)\). For every simple cycle \(H\) not containing all of \(V(C)\), put \(k_H=|V(H)\setminus V(C)|\) and \(l_H=|H|\). It suffices that, for each \(x\notin C\),
\[
 \sum_{\substack{H\ni x\\ V(H)\not\supseteq V(C)}}
       \frac{q}{k_H}\left(\frac q{l_H-2}\right)^{l_H-1}\le1 .       \tag{19}
\]
The latter data can be read off by marking each moved vertex in the cycle inventory. On a strong graph of order greater than one satisfying any of (16), (17), (19), equality holds precisely for the bare \(C_g\), with unique uniform law.

**Proof.** Sinks settle the weak assertion. Otherwise an attaining law \(w\) at \(v\ge1\) cannot be a point mass, since a successor of that point would score zero. Thus \((Aw)_i\ge(v-w_i)/q>0\). Independently at each vertex select one outgoing arc, choosing \(i\to j\) with probability \(w_j/(Aw)_i\). Every outcome contains a cycle. The union bound gives
\[
 1\le\sum_H\prod_{i\in H}\frac{w_i}{(Aw)_i}
 \le\sum_H F_H(v),\qquad F_H(v)=\prod_{i\in H}\frac{qw_i}{v-w_i}. \tag{20}
\]
On \(l\ge3\) variables of total \(m\le1\) the product is at most \((qm/(lv-m))^l\). To see this, for a pair of sum \(s\) the variable part is \(ab/(v(v-s)+ab)\), increasing in \(ab\) when \(s<v\). A positive maximum is interior and forces equality of every pair. At a possible singular corner \(v=m=1\) the limiting product is zero, since the other \(l-1\) factors have product of order at most \((1-w_i)^{l-1}\). This proves (18) and (16), as \(b_l\ge c_l\). Equality in the budget forces the entire mass to be uniform on each cycle counted. A shortest cycle has no chord, so this leaves just one cycle and its length is \(g\).

For (17) use \(F_H=F_H(1)\). Put \(z=w(V\setminus C)\). The short term is at most \([q(1-z)/(q+z)]^g\le(1-z)^g\), strictly below the latter if \(0<z<1\). Every longer cycle contains an outside vertex of weight \(a\). Averaging the other \(l-1\) factors gives
\[
 F_H\le q a(1-a)^{l-2}\left(\frac q{l-2+a}\right)^{l-1}
 \le \frac qg\left(\frac q{l-2}\right)^{l-1}
                  [1-(1-z)^g].
\]
Here \(l-2\ge g-1\) and \(ga(1-a)^{g-1}\le1-(1-a)^g\). When \(a>0\) the last bound is strict. Thus (20) is possible only with \(v=1,z=0\) and uniform mass on \(C\).

For (19), sum first over all supports containing the short cycle. With \(f_i=qw_i/(1-w_i)\), their contribution is at most
\[
 F_C\prod_{i\notin C}(1+f_i)
 \le \left(\frac q{q+z}\right)^g(1-z)^{g-q}\le1-z .
\]
For \(z<1\) use \(1+(q-1)a\le(1-a)^{-(q-1)}\) and \(\prod_{i\notin C}(1-w_i)\ge1-z\). At \(z=1\) the contribution is zero. For the remaining cycles average the first bound in the previous display for \(F_H\) over the \(k_H\) choices of the outside vertex and discard the factors \((1-a)^{l-2}\). The result is at most the load in (19) charged against the outside weights, strictly less than \(z\) if \(z>0\) and a positive term occurs. Thus again equality forces uniform mass on \(C\).

In a strong graph with outside vertices take an exit \(i\to x\) from \(C\), indexed in forward order. Uniform mass requires \(x\) to hit at least two cycle vertices. Girth permits only \(i+1,i+2\), and the second choice gives a distinct \(g\)-cycle. This contradicts uniqueness. Conversely \(C_g\) passes, and uniformity follows also by invertibility. \(\square\)

**Two tests of the range.** Identify a vertex of \(C_g\) with one vertex of a ring of \(L=4g\) independent pairs with all joins to the next pair. This is strong and free. Its permanent is
\[
    1+t^g+2^L(t^L+t^{2L})+2^{L-1}t^{L+g}.
\]
The ring uses zero, one or two moving vertices per layer. One gives a binary choice in every layer, two gives a bijection at each join. Half the one-track choices avoid the shared vertex. A simple cycle cannot use both blocks. The cost in (17) is at most \(3\cdot2^L/4^{L-1}<1\), since \(L-2\ge4q\). Condition (16) already spends one on the short cycle. A strict dual is uniform on both vertices of every layer except the shared layer, with maximum load at most \((1+2q)/(2L-2)\).

Alternatively retain every edge \(i\to i+1\) of \(C_g\) and add a parallel route \(i\to x_i\to i+1\). Each subset of detours gives one cycle, so the permanent is \(1+t^g(1+t)^g\). The length \(g+1\) terms alone cost \(q>1\) in (17). Condition (19) has zero residual load. Taking \(x\) in (2) equal to \(1/q\) on the rim and \(y\) equal to \(1/q\) on the detours, both zero elsewhere, gives \(v_q=q/g\).

### A two-port strengthening using a resolvent

Here is a test which retains the directed pairing information discarded in (20). On a set \(S\) and a positive probability \(w\) on it, put \(Z=\operatorname{diag}(qw_i/(1-w_i))\) and use the induced adjacency. Call a pair \(P=(i,j)\) eligible when \(U=S\setminus P\) has \(\rho(Z_UA_{UU})<1\). Define
\[
 K=A_{PP}+A_{PU}(I-Z_U A_{UU})^{-1} Z_U A_{UP},\quad
 s=w_i+w_j,\qquad e_i=1-s-qsK_{ii},\quad e_j=1-s-qsK_{jj}.
\]
Diagonal subscripts of \(K\) refer to the named ports. Thus \(K\) counts nonempty excursions with interiors in \(U\), including a factor \(Z_{xx}\) at each internal visit.

**Two-port criterion.** It suffices for CH that for every induced \(S\) of size at least three and every such \(w\) there is an eligible pair with \(e_i,e_j\ge0\) and
\[
          s^2\det(I_2+qK)+(\sqrt{e_i}+\sqrt{e_j})^2\ge0.           \tag{21}
\]
More flexibly, one need only test configurations in which every proper principal block of \(ZA\) has radius less than one and all mass-merging endpoints have radius at most one. In particular one may exclude a candidate set whenever some pair lies on no common simple cycle. For an eligible pair with nonnegative endpoints, a nonnegative two-port minor \(\det K\) suffices in (21). For exact rational data put \(L=-s^2\det(I_2+qK)-e_i-e_j\). Failure means \(L>0\) and \(L^2>4e_ie_j\).

**Proof.** A strict score failure restricts to its positive support and yields \(ZAw>w\) there, hence \(\rho(ZA)>1\) by iteration. Choose a set of minimum cardinality with **any** positive law having the latter spectral property. One or two vertices cannot work. Every proper principal block at the current masses is strictly subcritical. Indeed normalizing its smaller total increases every positive row factor by a common factor greater than one or more, and a one-vertex block has radius zero. A spectral violation at a mass-merging endpoint would likewise contradict minimality, after removing zero rows. These arguments use monotonicity of the spectral radius of a nonnegative matrix, immediate from powers and the spectral radius formula.

All pairs are eligible. Set \(a=w_i,b=w_j\) and hold \(a+b=s\) fixed. Elimination gives
\[
 E(a,b):=(1-a)(1-b)\frac{\det(I-ZA)}{\det(I-Z_U A_{UU})}
       =\frac{ae_i+be_j}{s}+ab\det(I_2+qK).                     \tag{22}
\]
Indeed the remaining matrix is \(I_2-Z_P K\). Expansion gives the indicated two endpoint values, both nonnegative by minimality. At the interior violation \(E<0\). To verify the sign, eliminate all vertices but one. The remaining scalar is \(1-h(1)\), where \(h(t)\) is the sum of first-return walks at that vertex for \(tZA\). The deleted block is subcritical up to \(t=1\), so its determinant stays positive and the series converges there. At \(t=1/\rho(ZA)<1\) the scalar vanishes by Perron–Frobenius. Nonnegative coefficients and no constant term force \(h(1)>1\). This also proves the sign when a direct appeal to determinant monotonicity would be unjustified. Dividing (22) by \(ab\) and using
\[
       \frac{e_i/b+e_j/a}{s}\ge
                   \frac{(\sqrt{e_i}+\sqrt{e_j})^2}{s^2}
\]
shows strict failure of (21) for **every** pair. The inequality is sharp by minimizing over the split, with a limiting endpoint if necessary.

For the linkage interpretation split the two ports into distinct entrance and exit copies. Connect entrance \(a\) to exit \(b\) directly for \(a\to b\), or through \(U\) with one factor per visit. The resulting walk rectangle is \(K\). By (3) every disjoint matching has a strictly positive residual determinant ratio under subcriticality, since all restricted spectral radii are below one. A negative term requires disjoint excursions \(i\leadsto j\) and \(j\leadsto i\), exactly a simple cycle through both ports. This proves the exclusion and the assertion about the sign of \(\det K\). \(\square\)

At the uniform law on \(C_g\), \(K\) exchanges the ports and (21) is an equality. The spectral majorization has a genuine cost. Replace one slot of \(C_g\) by a single directed edge. The uniform law on the old cycle using the sink of that edge works on both sides of (1). Split its slot equally for the spectral test. All singleton factors are one and both new factors are \(r=q/(2q+1)\). The three cycles intersect and \(\det(I-ZA)=1-2r-r^2\), negative whenever \(q^2>2q+1\). Thus even sharp graphs can have a spectral violation. This distinguishes the criterion from an equivalence such as Pillar 19's hereditary test.


## 6. Local mutation and an obstruction on balls

We use the arrow convention \(B=A-A^\top\). Mutation is on integral skew matrices. At intermediate stages multiple arrows are retained and girth is taken on positive support. The simple-graph hypothesis must be checked separately before applying a graph theorem to that support. For \(k\) negate row and column \(k\), and elsewhere set
\[
 b'_{ij}=b_{ij}+[b_{ik}]_+[b_{kj}]_+
                    -[-b_{ik}]_+[-b_{kj}]_+.                      \tag{23}
\]
Thus arrows are added along two-paths through \(k\), incident arrows reversed, and opposite arrows canceled. In a full induced subquiver, any word using its vertices has exactly the same internal effect as in the ambient quiver.

**One-step law.** For a simple initial graph put \(X=N^-(k),Y=N^+(k)\). If some \(x\in X,y\in Y\) lacks \(y\to x\), the new girth is three. Otherwise delete \(k\) and every arrow \(Y\to X\), obtaining \(H\). Then
\[
             \gamma'=\min\{\gamma(H),\,2+\operatorname{dist}_H(X,Y)\}, \tag{24}
\]
with infinity for an empty minimum. In either case the mutant is simple precisely when no \(x\to y\) was already present. These tests decide preservation, loss of freeness and one-step acyclicity. For integral quivers the same formula uses \(H\) equal to the actual updated off-\(k\) support and applies even in the triangle case.

Indeed every surviving \(x\to y\) gives \(x\to y\to k\to x\). Every cycle through \(k\) uses a path from \(X\) to \(Y\) in the remainder. These are all possibilities. Source and sink flips preserve the entire set of directed cycles, step by step. In a directed-triangle-free quiver a genuine two-path through \(k\) always produces a triangle. In particular for \(q>2\) the only moves that stay within \(\mathrm{QFree}(q)\) are source and sink flips. Acyclicity under unrestricted mutation can require leaving the class.

### Theorem 5. Switching in short balls

Suppose one can label the undirected edges by signs so that a chordless cycle has an odd number of positive edges exactly when it is directed. Equivalently there is an **admissible quasi-Cartan companion**, a symmetric matrix with diagonal two, absolute off-diagonal entries \(|b_{ij}|\), and that sign condition. Then the following hold.

* In every closed forward or reverse ball of radius at most \(q-1\) a vertex sign switch makes all edges negative. In particular the induced digraph of each ball is acyclic.
* Weighted CH holds, including on every induced subgraph. A strictly positive law attaining one exists exactly on a singleton or a tight interval \(T_d\) within this class, and is uniform. More generally every sharp law is uniform on a singleton receiving from all other vertices, or uniform on an induced \(T_d\) to which every outside vertex sends at least \(d+1\) arrows. These conditions suffice.
* The conclusions apply to every mutation-acyclic quiver in the stated simple free class. In particular they apply to cluster finite type.

**Proof.** Fix a root \(r\) and a breadth-first tree in the forward ball. A switch multiplies each edge sign by the product of its endpoint signs, preserving cycle parities. Choose vertex signs recursively to make tree edges negative. A branch has no chord. A forward chord shortens distance and a backward chord closes a walk of length at most \(q\).

Suppose some positive edge remains, say \(u\to v\), minimizing the sum of endpoint depths. The two tree paths separate at their last common vertex \(a\), with nonempty arms to \(u,v\). On these two arms consider cross edges between vertices strictly below \(a\), excluding \(uv\). If there are none, the two arms and \(uv\) form a chordless undirected cycle with a source at \(a\). Its only positive edge is \(uv\), impossible.

Otherwise choose a cross edge \(xy\) of largest depth sum among those remaining, with \(x\) on the \(u\)-arm. It is negative by minimality. The two terminal segments \(x\ldots u,y\ldots v\) and the two cross edges give a chordless cycle. Any additional cross chord would have larger depth sum, and branch chords were excluded. Exactly one edge is positive, so the cycle must be directed. If both terminal segments have positive length the two arrows entering \(v\) forbid this. If one has length zero, the other has length at most \(q-2\), since its first vertex has depth at least one. The resulting cycle has length at most \(q\), again impossible. This proves switching. A shortest directed cycle in the ball would be chordless and need a positive edge. Reverse all arcs for the reverse claim.

If there is a sink the weak inequality follows at once. Otherwise in every ball of radius \(i=0,\ldots,q-1\) choose a sink in its induced graph. It has distance exactly \(i\) and all its successors lie at distance \(i+1\). Thus the \(q\) open rows are disjoint and avoid \(r\). This is precisely the exterior criterion of [Pillar 3, Theorem 7](../astra_datg3_quiver_path_algebra_nullstellensatz_modq_allq/report.md), including its positive equality conclusion. The sign condition is hereditary. Restrict a sharp law to its support, where it is positive. In the sink case that support is a singleton. On an interval of size \(qd+1\), an exterior row needs \(q\) times its number of hits at least \(qd+1\), as stated. The converse follows by evaluating the laws. Each \(T_d\) does admit such signs, as shown below.

Finally [Seven's companion theorem](https://arxiv.org/abs/1701.02518), in the form [Neville, Theorem 2.25 and Definition 2.23](https://arxiv.org/pdf/2409.17832), supplies the signing at every seed reached from an acyclic quiver. The [Fomin–Zelevinsky finite type classification](https://arxiv.org/abs/math/0208229) gives the last implication. \(\square\)

**Sign test on intervals.** Use negative signs on nonwrapping forward arcs and positive signs on wrapping ones. In a chordless underlying cycle of length at least four, two successive steps cannot have opposite cyclic directions. The endpoints of such a turn would be at distance at most \(d\), a chord. Thus traversing in the correct sense gives directed steps. Each step spans no other selected vertex in its interior, since that vertex would be adjacent to both ends, impossible on an induced cycle of length at least four. The cycle winds once. For triangles, a transitive one has two successive steps whose sum agrees with the shortcut (the sum is less than \(n\)), so its wrap parity is even. A directed triangle winds once since \(3d<2n\). This proves admissibility directly. The distinction from mutation-acyclicity below is essential.

## 7. Mutation classes, coefficients and interval polynomials

Here are explicit conventions for computing a class and its seed data. A mutation class of exchange matrices and the principal-coefficient seeds above it are different objects. For a principal bottom block \(C=I\) initially, let \(\epsilon\) be the sign of column \(k\) before mutation. Put \(E=I\) with row \(k\) replaced by \(E_{kk}=-1\), \(E_{kj}=[\epsilon b_{kj}]_+\) for \(j\ne k\). Then
\[
        B'=E^\top B E,\qquad C'=CE,\qquad G'=GE^\top ,
        \qquad G=C^{-\top}.                                      \tag{25}
\]
The first equality follows by expansion for either sign. The second is rectangular matrix mutation by sign coherence, and the third uses \(E^2=I\) and [tropical duality](https://arxiv.org/abs/1101.3736). See also [Neville, Proposition 2.30](https://arxiv.org/pdf/2409.17832). Green means the column is nonnegative. A reddening word ends with every column nonpositive. A maximal green sequence is a reddening word using only green mutations. Conventions that freeze arrows in the opposite direction can equivalently use the opposite quiver.

For any input, including prime graphs, an exact word parametrization of the labeled class is given by
\[
 C_w=E_1\cdots E_s,\qquad G_w=E_1^\top\cdots E_s^\top,\qquad
 B_w=C_w^\top B C_w .                                             \tag{26}
\]
Here take all words without consecutive repeats and choose signs from the prefix products. This is also a finite-depth enumeration without duplicates by retaining the first occurrence in length-lexicographic order. To enumerate matrices alone one may prune repeated matrices and all their continuations. To retain coefficient data one must compare the pairs \((B,C)\). On connected inputs of order at least three the matrix search either closes or encounters an entry of magnitude at least three, a certificate of infinitude by the rank-three argument in §8. Indeed the alphabet \(\{-2,\ldots,2\}\) gives a finite bound before that event. Components of orders one and two are immediate. Thus this gives a terminating test for finiteness of the mutation class as well as an enumeration of infinite classes. It supplies no bounded search for membership in an arbitrary infinite class.

### Theorem 6. The interval dichotomy

Every \(T_d\) is prime. At \(d=1\) its mutation class is the simply laced Dynkin mutation class \(D_n\) (with \(D_3=A_3\)). At \(d\ge2\) its class is infinite and contains no acyclic member. For \(d\ge2\) the first three consecutive mutations already produce an edge of multiplicity at least three, and every step in the first full cyclic sweep is green with a triangle in the resulting quiver. For a cyclic sweep the first \(d+1\) mutated columns, read just before mutation, are
\[
                 e_k+\sum_{i<k}2^{k-i-1}e_i,\qquad 0\le k\le d.   \tag{27}
\]
For \(d=1\) the entire green word and terminal matrices are given below. For arbitrary \(d\) the ordered Alexander polynomial and Markov invariant in the natural order are given by (29)–(30).

**Primality and local growth.** For a module of size at least two take its smallest forward gap \(s\) between consecutive members, starting at \(i\). If \(s>1\), the outsider \(i+1\) receives from \(i\) but cannot receive from \(i+s\), since \(n-s+1>d\) by \(s\le n/2\). Thus a consecutive pair belongs to the module. If \(i,i+1\) belong, \(i+d+1\) must belong since it receives only from the second of this pair. Every intermediate vertex between \(i+1\) and \(i+d+1\) must also belong, as it receives from the first and sends to the last. Iteration fills the circle.

On \(0,\ldots,d\) the initial subquiver is a transitive tournament, and each next vertex is a source in this induced quiver at its turn. Hence each mutation adds its current column to every later one in this list, proving (27). On the four labels \(-1,0,1,2\) for \(d\ge2\), write \(\beta=b_{-1,2}\). Mutation at zero gives \(b_{-1,1}=2,b_{-1,2}=\beta+1,b_{10}=b_{20}=1\). Mutation at one gives \(b_{-1,0}=1,b_{-1,2}=\beta+3,b_{20}=1\). Mutation at two yields \(b_{-1,0}=4+\beta\ge3\). Each of these three steps has a directed triangle afterward, the last one through \(-1,0,2\). For a general later step of a sweep, (23) and (24) give the exact girth without a simplicity assumption.

**A full cyclic sweep.** In fact for \(d\ge2\) every step of \(0,1,\ldots,n-1\) is green and the girth after **each** step is three. Put \(p=n-d-1\) and \(v_j=p+j\) for \(1\le j\le d\). Let \(f_r\) count compositions of \(r\) with parts at most \(d\), including \(f_0=1\). The pivot columns, immediately before their moves, are
\[
 c_i=\sum_{a=0}^i f_{i-a}e_a\quad(0\le i\le p),\qquad
 c_{v_j}=e_{v_j}+\sum_{h<j,\ h\ge1}2^{j-h-1}e_{v_h}.
\]
In particular (27) is the initial composition range. Together with (25) this determines the entire seed at each step.

To prove this, within the prefix \(0,\ldots,p\) each vertex is a source at its turn. There is no wrap inside this prefix. Write \(a_{ji}=b_{v_j,i}\) immediately before moving \(i\). Then
\[
 a_{ji}=[i<j]-[i\ge p+j-d]+
                   \sum_{h=\max(0,i-d)}^{i-1}[a_{jh}]_+ .
\]
The first two terms are the original entries and the sum counts shortcuts via earlier prefix sources. All values are nonnegative. Indeed \(a_{j0}=1\). For \(j\ge2\) the next value is two, then the preceding two values alone offset the possible subtraction of one and give a nondecreasing sequence. For \(j=1,p>d\) the next value is one and the same argument applies. For \(j=1,p=d\) the remaining values are zero, since the initial one stays in the sum. Consequently no suffix column is updated at a prefix move, and no suffix edge changes. The prefix columns satisfy the composition recurrence. The suffix is a transitive tournament processed in source order within itself, giving the second column formula.

For the first step use the triangle through \(v_d,1,0\), and for the second use \(v_d,0,1\). At a prefix step \(i\ge2\) the edge from \(v_d\) to \(i-2\) has final signed multiplicity at this step
\(-a_{d,i-2}+a_{d,i-1}+a_{di}>0\). Together with \(i-2\to i\to v_d\) this gives a triangle.

After the prefix, the entries from \(p\) to \(v_j\) and from \(v_j\) to 0 are respectively
\[
             A_j=a_{jp},\qquad B_j=-1+\sum_{i=1}^d a_{ji}.
\]
The entry from \(p\) to 0 is \(-[p=d]\), since the prefix has simply been flipped at sources. At the turn of \(v_j\) the first two entries have become
\[
      A'_j=A_j+\sum_{h<j}A'_h,\qquad
      B'_j=B_j-\sum_{h<j}[-B'_h]_+ ,
\]
with indices starting at one. These follow from the suffix source order. For \(j\ge2\), \(A'_j\ge2,B'_j\ge2\). For \(j=1,p>d\) both are positive. Each such move increases the entry from \(p\) to 0 by \(A'_jB'_j\), making it positive, and gives \(v_j\to p\to0\to v_j\). The only remaining move has \(p=d,j=1\), with \((A'_1,B'_1)=(0,-1)\). The triangle \(p\to v_d\to0\to p\) from the prefix persists, since the middle edge loses only one of at least three arrows. This finishes the sweep argument. Subsequent sweeps can always be evaluated by (23)–(26).

**The single-step interval.** Write \(m=n\). On a directed \(m\)-cycle the word
\[
           0,1,\ldots,m-1,\quad m-3,m-4,\ldots,0                    \tag{28}
\]
has successive green columns \(e_0,e_0+e_1,\ldots,\sum_{j=0}^{m-2}e_j\), followed by \(e_{m-1},e_{m-2},\ldots,e_1\). The terminal \(C=G\) has columns \(-e_1,\ldots,-e_{m-2},-e_0,-e_{m-1}\).

For details, after the first \(s\) moves, \(1\le s\le m-2\), there is a chain \(0\to\cdots\to s-1\), arrows \(s\to s-1\to m-1\), and the directed cycle on \(s,\ldots,m-1\) in that order, with the final two-cycle canceled. The columns below \(s-1\) are \(e_{j+1}\), column \(s-1\) is \(-\sum_{j<s}e_j\), column \(s\) is \(\sum_{j\le s}e_j\), and higher columns are unchanged. In the induction the outgoing arrows of \(s\) add its column to the previous negative sum and the next unit vector. The shortcut to the previous vertex cancels its edge to the last vertex. At \(s=m-2\) the underlying graph is the fork \(D_m\), proving the class assertion by reversibility. Mutating the two tips \(m-2,m-1\) leaves the chain pointing to \(m-2\) and \(m-1\to m-3\). On descending through \(j=m-3,\ldots,0\), the only outgoing edge of \(j\) just before its turn is to \(m-2\). Indeed each flip creates \((j-1)\to m-2\) if \(j>0\) and reverses \((j-1)\to j\), with all other new edges away from the unprocessed prefix. Thus the negative sum in column \(m-2\) loses one summand in magnitude per step and all other asserted signs follow from (25).

**Polynomial obstruction.** For a linear representative of a cyclic order put \(U_{ii}=1\), \(U_{ij}=-b_{ij}\) above the diagonal and zero below. We use
\[
 \Delta(z)=\det(zU-U^\top),\qquad
 \mathfrak m=n+[z^{n-1}]\Delta=n-\operatorname{tr}(U^\top U^{-1}),
 \qquad \mathcal A=U+U^\top .                                     \tag{29}
\]
These formulas specify the ordered invariants for any input. Their scope matters. By [Fomin–Neville, §§4, 6–9 and Corollary 14.10](https://arxiv.org/pdf/2406.03604), the integral congruence class of \(U\) is preserved by proper mutations with the prescribed order update and by interchanges of consecutive nonneighbors. Total properness allows such lifts throughout the mutation class. In particular \(\Delta\), \(\mathfrak m\), and the congruence data of \(\mathcal A\) are then mutation invariants. A characteristic polynomial of \(\mathcal A\) is generally not preserved by congruence. The Coxeter convention \(\det(zI+U^{-1}U^\top)\) gives \((-1)^n\Delta(-z)\). For an unordered quiver arbitrary linear orders need not give the same polynomial. By contrast (25) always preserves the integral congruence class of \(B\), hence all its skew Smith factors.

We use two precise consequences of the cited work. In a totally proper order an induced chordless cycle has winding one when traversed as a directed cycle, zero when nonoriented. Winding adds clockwise distances divided by \(n\) on forward arrows and subtracts the corresponding quantity on backward traversal. By [Neville, Theorem 1.1 and Corollaries 6.6–6.7](https://arxiv.org/pdf/2409.17832), mutation-acyclicity supplies a totally proper order, with \(\mathfrak m\ge n-1\) on a connected quiver. Equality forces an acyclic representative on a simple tree. The bound also follows by expanding \(U^{-1}\) in an acyclic topological order, where each edge contributes at least its squared multiplicity.

On \(T_d\) such an order, if it exists, must be the natural one. Every step of size \(2,\ldots,d\) has the same clockwise length as its subdivision into units, by the zero winding of each transitive subdivision triangle. The shortest cycle with steps \(d,\ldots,d,1\) is chordless. Its winding one then says that the unit Hamilton cycle winds once. Its \(n\) positive integral distances must all be one.

Let \(N\) be the strictly upper shift with ones just above the diagonal. Put
\[
 U=I-\sum_{h=1}^d N^h+\sum_{h=1}^d N^{n-h},\qquad
 f_j=[x^j](1-x-\cdots-x^d)^{-1}.
\]
Together with (29) this gives a banded determinant for every coefficient, or equivalently use \(c_0=1\) and \(k c_k=-\sum_{i=1}^k c_{k-i}\operatorname{tr}((U^\top U^{-1})^i)\) for its descending coefficients. For \(d=1\) one gets \((z-1)(z^{n-1}+(-1)^{n-1})\). Indeed the path tridiagonal determinant of size \(j\) obeys \(D_j=(z-1)D_{j-1}+zD_{j-2}\), \(D_0=1,D_1=z-1\). Restoring the two corners adds \(zD_{n-2}\) and the two full-cycle terms, giving the displayed expression. For general \(d\),
\[
 \mathfrak m(n,d)=\sum_{h=1}^d
       \left((n-h)2^{h-1}
        -h\left[f_{n-h}-(d-h+2)2^{d-h-1}\right]\right).           \tag{30}
\]
To see this, the first \(d\) positive diagonals of \(U^{-1}\) are \(f_h=2^{h-1}\) by compositions. At offset \(n-h\) the correction to \(f_{n-h}\) is minus \(\sum_{r=0}^{d-h}[x^r](\sum f_jx^j)^2\), since two high powers already vanish. For \(r\le d-1\) one may use \((1-x)/(1-2x)\) for the generating series. The sum is \((d-h+2)2^{d-h-1}\). Taking the trace in (29) proves (30).

For \(d\ge2\) this expression strictly decreases with \(n\ge2d+1\). Indeed for \(j\ge d+1\), \(f_{j+1}-f_j\ge f_{j-1}\ge2^{d-1}\), and \(2^{d-1}\sum_{h=1}^d h>2^d-1\). At \(n=2d+1\), removing compositions with a unique part larger than \(d\) gives \(f_{d+r}=2^{d+r-1}-(r+1)2^{r-2}\) for \(1\le r\le d\). The subtracted term counts the two possibly empty compositions before and after that part by the same convolution. Hence
\[
 \mathfrak m(2d+1,d)=
 \sum_{r=1}^d 2^{r-1}\left[d-(d+1-r)(2^d-r-2)\right].
\]
For \(d\ge3\), \(2^d\ge2d+2\), so every bracket is nonpositive. At \(d=2\) the starting value is four. Only the five-vertex equality case remains. Every simple tree on five vertices has adjacency norm at most two, since its rectangular bipartite incidence block has squared Frobenius norm four. Thus in topological order its \(\mathcal A\) is positive semidefinite. But for our \(U\) the vector \((1,2,2,1,0)\) gives quadratic value \(-2\). This contradicts congruence. The proof uses ordered invariants under the hypothesis which makes them available. It does not assume all natural interval orders totally proper. \(\square\)


## 8. Two more mutation criteria

### Theorem 7. Finite mutation type and short reddening words

Each of the following is sufficient for weighted CH on a simple \(q\)-free quiver.

1. Its exchange matrix has finite mutation class. In a strong component of girth \(3<h<\infty\) in this class the sharper bound is \(v_q\le g/h\), with equality exactly on \(C_h\).
2. It admits a reddening word of length \(L\le n+q-1\), in particular a maximal green sequence of this length. In the cyclic case all induced directed cycles have length \(g\) and share at least two vertices. Equality in the game in this case requires a uniform law on an induced \(C_g\) receiving at least two arrows from each outside vertex, or a unit mass at a sink receiving from every other vertex. Each such law suffices.

Here induced directed cycles mean chordless ones. The length bound includes the shortest reddening word of \(C_g\). More generally every family of pairwise vertex-disjoint chordless directed cycles satisfies
\[
                  L-n\ \ge\ \sum_C (|C|-2).                       \tag{31}
\]

**Proof for finite mutation type.** We first establish the local restriction used also in §7. In a connected quiver of order at least three, an edge of multiplicity at least three gives an infinite class. Take a connected triple containing it. On a path, flip leaves to orient it as a directed path and mutate its middle. On a transitive triangle mutate the middle to add the product of the two path weights to the shortcut. These operations give a cyclic triangle with maximum at least three. For cyclic weights \(a\le b\le c,\ c\ge3\), mutating opposite the smallest replaces it by \(bc-a\), still cyclic when this is positive. If \(b\ge2\) this exceeds \(c\), since \((b-1)c>a\) (for \(b=2\), \(c\ge3\)). If \(a=b=1\), the first replacement gives \(c-1\ge2\) and the next gives strict growth. This proves infinitude. In particular, a double arrow \(u\to v\) in a finite class forces
\[
                    b_{uy}+b_{vy}=0\qquad(y\ne u,v).              \tag{32}
\]
Indeed with entries bounded by two, a connected path containing the double can first be oriented to produce another double or larger. A transitive triangle containing it produces at least three. The only cyclic possibilities after excluding \((1,2,2)\), which produces three, are \((1,1,2)\) and \((2,2,2)\), both balanced. A path with weights one and two produces the excluded \((1,2,2)\).

Work in a nontrivial terminal strong component, or any strong component for the stated sharper estimate. Restriction preserves finiteness. A singleton terminal component settles CH. If the girth is three, freeness implies \(q\le2\) and for any law
\[
         \min Mw\le w^\top Mw\le \sum w_i^2+2\sum_{i<j}w_iw_j=1.
\]
Assume henceforth the component is directed-triangle-free. It has no transitive triangle either. Given \(a\to b\to c\) and \(a\to c\), take a predecessor \(z\to a\). It is distinct from the three. Mutation at \(b\) doubles \(a\to c\), and \(z\to a\) survives since \(b\to z\) is forbidden by directed girth. Equation (32) would require \(c\to z\), which cannot be created at \(b\) and was forbidden before. This proves the claim.

Choose a shortest directed cycle of length \(h\), with cyclic labels. We seek \(h\) rows with disjoint out-sets. The cycle rows already work unless an exterior vertex \(x\) receives at least twice from the cycle. In that event \(x\) cannot send back to a cycle vertex \(u\). Indeed every incoming tail must then be \(u-1\) or \(u-2\) by shortest girth, and \(u-1\) gives a transitive triangle.

Choose a shortest forward gap \(a\le h/2\) between successive incoming tails \(v,w\) of \(x\). In the restriction to the cycle and \(x\), contract this gap by mutating its \(a-1\) interior vertices successively and deleting each after mutation. This is legitimate because we are testing a hereditary mutation bound. Each contraction just shortcuts the current cycle, as the interior vertices miss \(x\) and the cycle before each contraction has length at least four. The remaining length is \(h'=h-a+1\). If \(h'\ge4\), mutation at \(w\) doubles \(v\to x\) and leaves a cycle predecessor \(z\to v\) without \(x\to z\), contradicting (32). Thus \(h'=3\), forcing \(h=4,a=2\). This exceptional geometry follows from the gap inequality independently of the cutoff.

Label the square \(0\to1\to2\to3\to0\), with \(0,2\to4=x\). These are its only contacts by the minimum gap and the preceding argument. For any other vertex \(y\) write \(z_i=b_{iy}\). Mutating at 0 and then 3 doubles \(2\to4\). In the first move \(z_3\) gains \([z_0]_+\) and \(z_4\) loses \([-z_0]_+\). In the second the sum at 2 and 4 gains the updated \(z_3\). Thus (32) and the half-turn give
\[
                   z_0+z_2+z_3+z_4=0,\qquad z_1=z_3.              \tag{33}
\]
Choose \(5=y\) an out-neighbor of 4. Then \(z_4=1\) and \(z_0,z_2\ge0\) by directed girth. Hence \(z_0=z_2=0,z_1=z_3=-1\). For any further vertex apply (33) and its reversed version at 5, obtaining
\[
                 (z_0,\ldots,z_5)=(a,b,a,b,-2a-b,-2b-a).
\]
Simplicity leaves only zero or \(a=-b=\pm1\). The latter gives a directed triangle with a square edge. Thus this connected component has just six vertices. Rows \(1,3,4,5\) have respective out-sets \(\{2\},\{0\},\{5\},\{1,3\}\).

Uniform mass on \(h\) disjoint rows bounds every column by \(g/h\). Equality forces the maximizing law to be supported on the selected rows, as outside columns receive at most \(q/h\), and every selected row must bind. In the exceptional component the successors 2 and 0 of rows 1 and 3 have zero mass, so those rows would each need mass \(g/4\), impossible. In the cycle case the law must be uniform by inversion of the cycle score matrix. Every exterior vertex must therefore send to at least two cycle vertices. At an exit \(i\to x\) from the cycle, the only possible pair is \(i+1,i+2\), giving a transitive triangle. Strength excludes exterior vertices. The cycle attains the bound by averaging. This completes the first proof.

**Proof for reddening words.** We specify the two cluster-theoretic inputs to the counting argument.

* Restriction to a vertex set retains the wall crossings whose primitive normals are supported on that set, giving a reddening path for the induced quiver. In fact an upper bound on the length by the number of such crossings suffices here. This follows from [Muller, Theorems 3.1.3 and 5.1.1 and their proofs](https://arxiv.org/pdf/1503.04675). In the scattering diagram one discards the walls whose monomial uses a deleted variable. What remains is the pullback of the smaller diagram. The path from the positive to the negative chamber projects with only the retained crossings, in either direction. One may take a generic transverse representative and remove redundant crossings. With the opposite arrow convention one applies the result to the opposite quiver. Restriction commutes with reversal, and a reversed cycle is again a cycle. At a mutation the normal is the sign-corrected \(c\)-vector. For the green version see also [Keller, corrected Remark 4.3](https://arxiv.org/pdf/1904.09247).
* A directed \(m\)-cycle requires at least \(2m-2\) moves even allowing red ones. For clarity, in the [tagged triangulation model](https://arxiv.org/abs/math/0608367) start with the \(m\) plain radii of a once-punctured polygon. The all-red chamber is unique, by the chamber description in [Muller, Theorems 1.3.1 and 4.4.2](https://arxiv.org/pdf/1503.04675). Its triangulation consists of the \(m\) notched radii. Indeed (28) is green, and [Garver–McConville–Serhiyenko, Theorem 7.5](https://arxiv.org/pdf/1702.07313) identifies its endpoint by tagged rotation. The same endpoint therefore applies to any reddening path. When the first notched radius appears, at most one initial plain radius can remain, since a plain and a notched radius are compatible only at the same boundary vertex. Thus at least \(m-2\) flips precede that first appearance, and at least \(m\) flips insert final radii. For the triangle one can also check the lower bound directly. All three indices must occur, since an unmutated index has its own coefficient row unchanged. Up to rotation the three-letter candidates are \(012,021\), and (25) leaves a positive column in each. This proves the lower bound, attained by (28).

Reserve one singleton crossing for every vertex by restriction to rank one. In restriction to any chordless directed \(m\)-cycle at least \(2m-2\) crossings are supported there. Just \(m\) of these can be reserved. This proves (31), since disjoint cycles cannot share a remaining crossing. If \(L-n\le q-1\), any such cycle has \(m=g\) and must contain the support of every remaining crossing. In this case restriction has minimum length. At least one remaining crossing has nonsingleton support. Here is a useful way to see this without assuming that the original path was green.

If all mutations in a word have singleton normal, each mutation at label \(j\) uses column \(\pm e_j\). Indeed initially the diagonal entries of \(C\) are one. As long as they are \(\pm1\), a singleton pivot must be at its own coordinate, and (25) changes just the sign of that diagonal entry while leaving the others unchanged. Ending red would thus require an odd number of flips at **each label**. But at length \(2m-2\) in the punctured polygon the first \(m-2\) flips must remove distinct initial radii, and the final \(m\) flips must each insert a final radius that is never again removed. A flip retains its label on the replacement arc. Hence \(m-2\) labels occur twice. For the triangle the odd-count conclusion alone contradicts length four. A path with only singleton normals would project to one with only singleton normals, so this proves the claim.

Consequently all induced directed cycles contain a common pair, in particular a common vertex \(r\). Every directed cycle contains an induced directed cycle on a subset of its vertices, by shortening along chords. Thus deleting \(r\) leaves a DAG. We finish by a direct row construction which also applies with the sole hypothesis of such a feedback vertex.

If there is a sink use its row and the earlier equality argument. Otherwise choose a topological order of \(D-r\). For \(i=1,\ldots,q-1\), take \(x_i\) last in that order among nonroot vertices of forward distance at most \(i\) from \(r\), and put \(x_0=r\). The sets are nonempty, since \(r\) has a successor. No \(x_i\) can point to \(r\) by girth. All its exits must therefore go to layer \(i+1\), forcing its own distance to be \(i\). The last vertex \(x_q\) of the entire order sends only to \(r\), and has distance at least \(q\), possibly infinite. These \(g\) rows have disjoint out-sets. They prove CH. At equality the law is supported on them and all their scores equal one. A point mass is impossible in a sinkless graph. Therefore every selected row hits the support, and disjointness forces all \(g\) vertices into it, one hit apiece. On this support the arrows form a permutation, necessarily one \(g\)-cycle by girth. Its law is uniform. The outside condition and sufficiency follow by evaluation. \(\square\)


## 9. How much can the invariants miss?

Full labeled \(R(t)\) recovers \(A=[t]R(t)\), even at degree one. The normalized full graph chart also recovers all entries by (5). A separation therefore has to specify which ports are visible. We give two different strengths of separation. The first changes the equality status. The second preserves actual mutation equivalence, a stronger requirement than congruence of exchange matrices.

### Theorem 8. Simultaneous separations on strong graphs

For every \(q\ge2\) the following pairs exist.

* Two strong free graphs on \(g+5\) vertices have the same \(R(t)\) on a common set of \(n-2\) ports, the same \(\mathcal Z_D(t)\), and integrally congruent adjacency and exchange matrices. Their values are \(1\) and \(g/(g+f_g)<1\), where \(f_0=0,\ f_{i+1}=(1-f_i)/q\).
* Two strong **prime**, mutation-equivalent, mutation-acyclic free graphs of order \(3L-1\), \(L=2q+1\), have the same principal immanants on all induced subsets under one identification, and identical \(R(t)\) on \(L+1\) visible vertices. Their values are distinct and strictly below one.

Both transfer equalities are rational identities, hence include every minor and all the Plücker coordinates of the corresponding charts.

**Sharpness of the port count.** Hiding just one vertex cannot give such a separation on strong simple graphs. Write the adjacency as \(\left(\begin{smallmatrix}H&u\\v^\top&0\end{smallmatrix}\right)\) with the hidden vertex last. On the visible square the first two coefficients of \(R\) after the identity are \(H\) and \(H^2+uv^\top\). Strength makes both binary vectors nonzero when \(n>1\). The nonzero rows and columns of the difference recover them exactly. Thus the first pair has the largest possible number of common square ports, even if one only observes the degree-\(q\) jet.

#### 9.1. A switch behind two hidden vertices

The first pair adapts the gateway mechanism of [Pillar 12, §7](../astra_datg12_tropical_geometry_chip_firing_and_directed_sandpiles_allq/report.md). Take the directed rim \(C_g\) on \(0,\ldots,q\), and use rim indices modulo \(g\). Add \(u,a,b,c,d\), the edge \(0\to u\), and \(u\to1,2,a,b,c,d\). The remaining rows are
\[
\begin{array}{c|cccc}
 & O(a)&O(b)&O(c)&O(d)\\ \hline
 D &\{1,2\}&\{1,3\}&\{1,2,3\}&\{1,3\}\\
 D'&\{1\}&\{1,2,3\}&\{1,2,3\}&\{1,3\}.
\end{array}
\]
Every vertex is accessible from the rim and returns there. Each departure at 0 returning at index \(j=1,2,3\) costs at least \(j\) arrows, even if index 3 represents 0. Every simple cycle contains 0. In both cases there are five of length \(g\), three of length \(g+1\) and four of length \(g+2\). Indeed count the rim, the two direct exits of \(u\), and then the aggregate exits of the four satellites. This proves freeness and equality of (10).

Hide \(a,b\). In \(I-tA\) their diagonal block is identity and their incoming columns agree. The Schur correction is \(t^2\) times the common incoming column times the sum of the two exit rows, the same in both graphs. Inverting the Schur complement gives the claimed common rectangle. Moreover let \(T\) fix the basis except
\[
             e_a\mapsto e_a-e_c+e_d,\qquad
             e_b\mapsto e_b+e_c-e_d .
\]
This unimodular shear satisfies \(T^\top A_D T=A_{D'}\). The incoming difference at \(c,d\) is zero and the exit difference is precisely the unit row at 2. Subtraction of transposes proves the exchange assertion.

Uniform rim mass on each side of (1) gives one on \(D\). On \(D'\) put \(f_1,\ldots,f_g\) on the successive vertices \(1,2,\ldots,q,0\) for \(x\), and on \(q,q-1,\ldots,1,a\) for \(y\), zero elsewhere. The identities \(f_i+q f_{i+1}=1,\ qf_1=1\) give all core rows tight except 0, with score \(1+f_g\), and all core columns tight. Every exterior row sees 1, the exterior column at \(a\) has load \(f_g\), and the other exterior columns have zero load. The equal totals are \((g+f_g)/g\) by summing core rows. This proves (2).

#### 9.2. Mutation equivalence with prime supports

Take a central directed \(L\)-cycle labeled \(0,\ldots,L-1\), and attach a directed cycle of length \(m\) at 0 and one of length \(s\) at 1, otherwise vertex-disjoint. Call the extra vertices in forward order \(A_1,\ldots,A_{m-1}\) and \(B_1,\ldots,B_{s-1}\). Let
\[
                    G=(m,s)=(L,L+1),\quad H=(L+1,L).
\]
The notation specifies the two attachments to the same central circuit. These cacti are strong, and every simple undirected cycle is a constituent, so their directed girth is \(L\). A proper nonsingleton module in a strong oriented graph has distinct exterior vertices \(a,b\) with \(a\to W\to b\). Any two members of \(W\) then give an undirected four-cycle. Here \(L\ge5\), proving primality.

Reversing all arrows and reflecting the central labels by \(i\mapsto1-i\) identifies \(G^{\rm op}\) with \(H\). Thus principal immanants coincide after relabeling, by inversion of permutations. One can even identify the long attachment in forward order from its root, leaving the reflection on the central cycle and the corresponding mapping on the short attachment. All principal inventories still coincide, since only complete constituent vertex sets can be cycles. The common nonempty collections have types \((L)\) twice, \((L+1)\) once and \((L+1,L)\) once. The long attachment is the visible set. The rest meets it only at the root. Reversal of this rooted remainder transposes its internal walk matrix and exchanges its entrance and exit vectors, leaving its scalar Schur correction at the root unchanged. The visible matrices therefore agree in forward order.

For actual mutation equivalence, mutate \(2,3,\ldots,L-1\) on the center, then the first \(m-2\) extra vertices of the first attachment and the first \(s-2\) of the second. Each cycle becomes the tree of (28). No pivot is a shared vertex, so no interblock edge is added. The union is a tree. The opposite quiver under the same word becomes its reverse. Here is an explicit source-flip word between the two trees. Give tree vertices integer heights with \(h_i=h_j+1\) on each \(i\to j\), possible by unique paths. For levels \(\min h+1,\ldots,\max h\), flip all vertices of at least that height in decreasing order. Along each edge both endpoints flip in their original order in every common round, and the higher endpoint flips once more. Hence each flip is at a source and every edge ends reversed. Undoing the reduction proves the mutation equivalence and also mutation-acyclicity. Thus **all** class invariants agree. In particular one may evaluate (29) from the same tree in topological order. More explicitly on a simple tree \(T\) with \(m_j(T)\) matchings of size \(j\),
\[
                  \Delta(z)=\sum_j m_j(T)z^j(z-1)^{|T|-2j},
                  \qquad \mathfrak m=|T|-1.
\]
Only transpositions along disjoint edges can occur in the expansion, each with net factor \(z\). This gives the Alexander and Coxeter polynomials on these prime examples without enumerating seeds.

**Exact game certificates.** Write \(c=1/(q+1)\), \(r=q^{-L}\), \(F(t)=(1-t)/q\), \(f_i=F^i(0)=c(1-(-1/q)^i)\) and \(S_k=\sum_{j=1}^k f_j\). In lists of coordinates the central order is always \(0,1,\ldots,L-1\), followed by the two extra lists in forward order. The following table gives unnormalized vectors for \(G\).
\[
\begin{array}{c|ccc}
 &\text{center}& A & B\\\hline
 x&(f_{2L-1},f_L,\ldots,f_{2L-2})&(f_0,\ldots,f_{L-2})&(f_0,\ldots,f_{L-1})\\
 y&(0,f_{L-1},\ldots,f_1)&(f_{L-2},\ldots,f_0)&(f_{2L-1},\ldots,f_L)
\end{array}
\]
Every single-successor recurrence uses \(t+qF(t)=1\). At row 1 the extra target has weight zero. At 0 and the last \(A\)-row the remaining inequality is \(f_{2L-1}\ge f_{L-1}\). Columns 0 and 1 have loads \(q f_1\) and \(f_{L-1}+q f_L\), respectively. At \(A_1,B_1\) it suffices that \(f_{L-2}\le1\) and \(f_{2L-1}\le f_{L-2}\). All these follow from the displayed formula and odd \(L\). Both totals are
\[
                           Z_G=S_{L-2}+S_{2L-1}.
\]

For \(H\) put \(u=c(1+r)/(2+r)\), \(p_i=F^i(u)=c+(u-c)(-1/q)^i\), \(v=p_{L-2}, z=p_{L-1}\). Then
\[
 p_L=2u,\qquad v=c(1+q^2r/(2+r))\ge f_L\ge u.
\]
The inequality uses \(q^2\ge2+r\). Use
\[
\begin{array}{c|ccc}
 &\text{center}& A & B\\\hline
 x&(v,z,p_0,\ldots,p_{L-3})&(f_0,\ldots,f_{L-1})&(p_0,\ldots,p_{L-2})\\
 y&(u,z,p_{L-2},\ldots,p_1)&(f_{L-1},\ldots,f_0)&(p_{L-2},\ldots,p_0).
\end{array}
\]
The two-target row at 1 and the two-predecessor column at 1 both use \(z+2qu=1\). Row 0 uses \(v+qz=1\), and column 0 uses \(u+q p_1=1\). The final \(A\)-row needs \(v\ge f_L\), its first column needs \(u\le f_L\), and the remaining equalities are successive applications of \(F\). The two totals are
\[
                  Z_H=S_{L-1}+2\sum_{j=0}^{L-2}p_j+z.
\]
For transparency the geometric sums are \(S_k=c[k+c(1-(-1/q)^k)]\) and \(\sum_{j=0}^{L-2}p_j=c(L-1)-c^2q(1-qr)/(2+r)\). Substituting these and \(z=c(1-qr/(2+r))\) gives
\[
                  Z_G-Z_H=\frac{cqr(1+r)(q+2+r)}{(q+1)(2+r)}>0.    \tag{34}
\]
Thus \(v_q(G)=1/Z_G<1/Z_H=v_q(H)\). Uniform dual mass on the central cycle gives the common strict upper bound \(g/L<1\), as each column has at most one incoming hit from the center. This proves the theorem. \(\square\)


## 10. Verification and scope

The companion [exact verifier](verify_astra_datg43.py) uses the Python standard library. Matrix entries, probabilities, coefficients and all decisions use integers or rational numbers. Polynomial tuples are in ascending degree except for the explicitly descending Alexander coefficient list. A numerator and denominator need not be coprime. The script compares identities by coefficient arithmetic or, where specified, by exact evaluation. Run from the repository root.

~~~bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg43_total_positivity_talaska_immanants_quiver_mutation_allq/verify_astra_datg43.py
~~~

| Calculation | Independent checks |
|---|---|
| Boundary measurements | 2,422 minors over five graphs, including intersecting row and column sets. Literal path and cycle enumeration agrees with polynomial complementary minors, matrix-power series, rational evaluation at \(q\), chart signs and direct score minors. Fifteen block evaluations check (7). For 224 deleted sets the verifier checks the cycle-incidence correction and further series coefficients. |
| TN | All 729 oriented labeled graphs on four vertices at \(1/5,1,2\), using all-minor tests, the run rule, and inversion where defined. The finite-sum test separates the formal jet from the three-row numerical obstruction. |
| Immanants | Every character table through \(S_9\) by (13), checked by column orthogonality and both special character formulas. On ten intervals or substitutions, 167 immanant polynomials are formed from cycle inventories. Direct determinants and Ryser permanents check the masked interval and cyclic rook transfers and (11). The cover example for the Kazhdan–Lusztig sign uses only length difference one. |
| Weighted tests | 196 port eliminations and mass-split identities, seven binary-ring transfers and seven optional-detour families. All reported value witnesses use rational primal and dual inequalities, or equalizing laws. |
| Companion and mutation | Of 729 labeled orientations, 713 admit the required signing. The program tests both directions on 5,704 balls and separately checks 378 interval balls. It checks 2,916 one-step mutations, the double-arrow restrictions, gap contractions, all 243 signed attachments to the square with a common target, and the exceptional component. |
| Seeds | Ten complete cycle words and three shortest reddening distances by breadth-first search. For fixed initial matrix, sorting the columns of \(C\) identifies simultaneous relabelings since \(B_w=C_w^\top B C_w\). The script checks 36 green prefixes and 27 full cyclic sweeps, including a specified triangle at each step. It also checks 19 ordered Alexander polynomials by Newton identities and direct pencil evaluations. |
| Separations | Seven gateway pairs and four prime cactus pairs. The script compares the common cycle inventories, verifies the one-hidden-vertex reconstruction, evaluates the visible resolvents, and checks their first \(n\) moments. Since the denominator agrees and adjugate entries have degree at most \(n-1\), those moments certify equality as rational functions. On the cacti it executes the complete mutation word through tree reversal. |

The computations are finite tests of the formulas. The arguments above supply the unbounded quantifiers. In particular none of the proofs infers a statement at all cutoffs from the parameter ranges in the verifier.

The results give sufficient conditions for the weak inequality and obstructions to recognizing equality or the exact game value. Neither pair separates truth values of the weak inequality. The length restriction in Theorem 7 is used essentially in the common-support argument. We do not deduce CH from the mere existence of an arbitrarily long green or reddening word. For general prime inputs (26) describes the class by words and detects finiteness. It does not classify all infinite mutation classes up to equivalence, or supply an order-independent Alexander polynomial when the required extra structure is absent. We make no claim of a Lean formalization or of resolving unrestricted weighted or literal CH.

