# Incidence, substitution and colorings of digraphs of prescribed girth

**Directed Algebraic and Topological Graph Theory · Pillar 34**

## Abstract

We study two Hopf algebras on digraphs with no directed cycle of length at most \(q\), for every integer \(q\ge2\). In the first, splitting the vertices leads to connected partitions. In the second, splitting a substitution leads to hierarchies of modules. We give their antipodes, primitive spaces and character maps, and evaluate the Möbius function of every interval of the module partition lattice.

Three applications concern the weighted Caccetta–Häggkvist inequality. Disjoint chains in reverse geodesic orders give a sufficient condition closed under substitution in both directions. At equality the chains partition all available copies, close to shortest returns and determine a unique common optimal strategy. A second sufficient condition comes from a polynomial counting maps to tight intervals. Between two such intervals we identify the maps, modulo translation, with weak compositions of the difference of their step bounds. Finally there are strong digraphs and their opposites with different rational game values but identical acyclic coloring functions, proper ascent functions, ordinary Tutte polynomials and the entire family of directed target polynomials introduced here.

The two coloring functions have different positivity properties. For the acyclic function, elementary positivity detects acyclicity exactly. Already on tight intervals of step bound two its sign Schur coefficient oscillates with unbounded amplitude. We give coefficient formulas, positive results for proper colorings and finite exact checks. **The unrestricted CH inequalities remain open.**

## 1. Conventions and dependencies

Use finite simple loopless digraphs, tail rows \(A_{uv}=[u\to v]\), successors \(O(u)\), predecessors \(I(u)\) and distance \(\rho\), with infinity allowed. Write \(g=q+1\). A graph is \(q\)-free if it has no directed cycle of length at most \(q\), equivalently no positive closed walk of such length by taking a shortest closed subwalk. In particular it is oriented. Write \(U(D)\) for its underlying simple graph, \(D^{op}\) for its reverse and \(D[S]\) for a restriction. For \(d\ge1\) put
\[
 T_d=I(qd+1,d),\qquad C_m=I(m,1).
\]
The steps of \(I(n,d)\) on \(\mathbb Z_n\) are \(1,\ldots,d\). The girth of \(T_d\) is \(g\) by summing steps. All assertions about graphs below use the same cutoff, including those about children of a substitution.

For a nonempty graph put \(M=I+qA\) and let \(\Delta_V\) be the probability simplex. Finite minimax gives
\[
 v_q(D)=\max_{w\in\Delta_V}\min_i(Mw)_i
       =\min_{p\in\Delta_V}\max_j(M^\top p)_j.                 \tag{1}
\]
The weighted graph inequality is \(v_q(D)\le1\), or \(\min_i(Mw)_i\le w(V)\) for every \(w\ge0\). Unit weights give \(n\ge1+q\delta^+\). This is the contrapositive of the [literal Lean target](../../../LeanCH/DATG/Core.lean#L318). Throughout, weighted CH refers to this finite graph inequality. The [soft-kernel Lean declaration](../../../LeanCH/DATG/Core.lean#L401) has a different domain and trace hypotheses.

For symmetric functions, \(m_\lambda,p_\lambda,e_\lambda,h_\lambda,s_\lambda\) denote the monomial, power-sum, elementary, complete and Schur bases in commuting variables. A composition is an ordered list of positive parts. For a partition we use decreasing order, allowing ties.

We use the following results from earlier pillars.

* [Pillar 15, §§1–3](../astra_datg15_operadic_substitution_and_grand_allq_unification/report.md) gives the symmetric set operad, the prime reduction and the game action. A module is a set seen uniformly in both directions by every outside vertex. In \(B[H_i]\) children are nonempty, and every base arc is replaced by a complete directed join. Girth is the minimum of the base and child girths. For \(\Phi_B(t)=v(\operatorname{diag}(t)+qA_B)\) with the convention of (1),
\[
 v_q(B[H_i])=\Phi_B((v_q(H_i))_i).                              \tag{2}
\]
* [Pillar 3, §§3, 5](../astra_datg3_quiver_path_algebra_nullstellensatz_modq_allq/report.md) gives the marked inverse congruence and exterior packing rigidity. In particular \(M\) is invertible and neither \(M^{-1}\mathbf1\) nor \(M^{-\top}\mathbf1\) has a zero coordinate, since \(M\equiv I\bmod q\).
* [Pillar 19, §§3–4](../astra_datg19_polyhedral_tropical_ehrhart_lorentzian_allq/report.md) treats score sections and the distance hull. We use the integer distances themselves. [Pillar 24, Theorems 2 and 4](../astra_datg24_directed_discrete_morse_and_nonarchimedean_allq/report.md) gives the topology of the first return on \(T_d\) and a test using strongly connected regions. We compare with both results below.

The Hopf and reciprocity constructions have classical antecedents identified at their point of use. The arguments distinguish specializations of general identities from consequences specific to the directed families. The [verifier](verify_astra_datg34.py) checks finite instances independently of the general proofs. No formalization or priority claim is intended.

## 2. Two products and two antipodes

Work over \(\mathbb Q\). Sums use actual subsets, partitions or trees on one representative vertex set. Isomorphic outputs are collected with multiplicity. Write \(a(G)\) for the number of acyclic orientations of a simple graph, including \(a(\varnothing)=1\).

### Theorem 1. Restriction and substitution

**Restriction.** The hereditary Hopf algebra \(H_h=\mathcal H_q^{\rm her}\) has one basis vector per isomorphism class, product disjoint union, unit the empty graph, degree the vertex count, and
\[
 \Delta_h D=\sum_{S\subseteq V}D[S]\otimes D[V\setminus S].
\]
For a partition \(\pi\) into weakly connected blocks let \(D_\pi=\bigsqcup_{B\in\pi}D[B]\) and \(G_\pi\) be the simple graph of cross-block adjacencies. Then
\[
 S_h(D)=\sum_{\pi}(-1)^{|\pi|}a(G_\pi)D_\pi.                     \tag{3}
\]

**Substitution.** Use the free commutative algebra \(H_s=\mathcal H_q^{\rm sub}\) on symbols \([D]\) for **all** operations of arity at least two, with degree \(|V|-1\). A singleton denotes 1. The basis is multisets of operations. Even a disconnected operation is a single generator. Let \(L(D)\) consist of partitions into modules, ordered by refinement. Then
\[
 \Delta_s[D]=\sum_{\pi\in L(D)}\prod_{B\in\pi}[D[B]]\otimes[D/\pi].
                                                                    \tag{4}
\]
Extend multiplicatively. For a rooted unordered tree \(T\) with leaves \(V\), every internal node having at least two children, require each leaf cluster \(L_u\) to be a module. Let \(Q_u\) be \(D[L_u]\) quotiented by the child clusters. With \(b(T)\) internal nodes,
\[
 S_s[D]=\sum_T(-1)^{b(T)}\prod_{u\ {\rm internal}}[Q_u].             \tag{5}
\]
Both formulas are cancellation-free, also on isomorphism classes.

**Proof.** Restriction is closed by heredity. Ordered three-way splits give coassociativity and splits of disjoint unions are independent. In (4), the quotient is induced on representatives. For a partition into modules, a union of its blocks is a module exactly when the corresponding indices form a module of the quotient. A module inside a module is a module of the original graph. These statements follow by testing each outside vertex. Hence both iterates of (4) count flags \(\pi\le\sigma\), with middle factors \(D[B]/(\pi|_B)\) for \(B\in\sigma\). The degrees add. In both algebras projection to degree zero is the counit. The connected grading gives the antipode by the finite geometric series in convolution powers of \(\mathrm{id}-\eta\epsilon\).

For (3) that series gives ordered set partitions with sign by length. Split their blocks into weak components. For fixed resulting \(\pi\), the ordered groupings are surjective proper colorings of \(G_\pi\). Their signed count is \(\chi_{G_\pi}(-1)\), by expanding the chromatic polynomial in \(\binom{m}{j}\). This is \((-1)^{|\pi|}a(G_\pi)\) by the orientation argument proved in §7. The number of components of the output fixes the sign. This is the directed restriction of the [Humpert–Martin formula](https://arxiv.org/abs/1012.4786).

For (5) isolate the one-block term of \(S_s*\mathrm{id}=0\) in positive degree. In every other term the quotient labels the root, and the antipodes on blocks build its subtrees. This is a bijection, including the partition into singletons. The extra minus sign belongs to the root. Equivalently the Takeuchi flags level the internal nodes strictly from descendants to ancestors. Forgetting levels gives the same recursion. Each internal node contributes one polynomial generator, so even identical monomials have a common sign. This specializes the [Méndez–Liendo operad antipode](https://arxiv.org/abs/1302.0564). Identifying products in (4) with disjoint unions would already identify the degree-zero unit with a vertex and destroy this grading. \(\square\)

**Pointing.** In the hereditary algebra allow a subset of marked vertices, restricting marks and taking their union in products. Equation (3) retains the marks. Exactly one mark gives the rooted sector, a bicomodule over the unmarked algebra by taking the two possible locations of the mark. It is not closed under disjoint union. In the substitution algebra use pointed operations, where the output root is the root of the child at the base root. In (4) point the quotient at the block containing the root, force that block's point to be the root and sum independently over a point in every other block. For a two-level flag, a chosen point in each coarse block determines its distinguished fine block and that block's point. The other fine points are free. This proves coassociativity with exactly the indicated multiplicities. The same rule recursively decorates (5) without changing its signs.

**Tight intervals.** Here is an explicit gap formula for the full hereditary antipode. For a nonempty subset \(B\) of \(\mathbb Z_n\), \(n=qd+1\), list its positive cyclic gaps, using \(n\) for a singleton. Keep partitions for which each list has at most one entry greater than \(d\). Put \(E_\pi=\{BC:\min_{x\in B,y\in C}\operatorname{dist}_{\rm circle}(x,y)\le d,\ B\ne C\}\) as unordered pairs. If \(c_\pi(F)\) counts components on all blocks, then
\[
 S_h(T_d)=\sum_{\pi\ {\rm kept}}(-1)^{|\pi|}
 \underbrace{\left(\sum_{F\subseteq E_\pi}
          (-1)^{|F|+|\pi|+c_\pi(F)}\right)}_{a(G_\pi)}
 \bigsqcup_{B\in\pi}\big(B,\{xy:1\le(y-x)\bmod n\le d\}\big).      \tag{6}
\]
One large gap leaves a spanning path, and two large gaps separate nonempty runs with no cross edge. The inner evaluation follows from inclusion-exclusion on equal edge colors. For a positive count with no internal subtraction use acyclic orientations as in (3).

In contrast \(S_s[T_d]=-[T_d]\). Indeed a proper nonempty module contains some \(x\) with \(x+1\) outside. All its members point to \(x+1\), so lie in \([x+1-d,x]\) cyclically. Then \(x+d\) is outside, and among these candidates only \(x\) points to it, since \(2d<n\). This proves primality.

More generally, in a tree of substitutions with prime internal labels of arity at least three, the nonsingleton modules are exactly the internal clusters. A module meeting two children projects to a nonsingleton module, hence meets all children. If it meets child \(i\) partially, an outside vertex of that child sees all the other children uniformly. Thus the complement of \(i\) in the prime label is a proper nonsingleton module. This is impossible. Descend into single children to finish. Consequently for \(h\ge1\) internal nodes, (5) retains the root and any subset of the other nodes, composing across omitted nodes. Its total unsigned multiplicity is \(2^{h-1}\).


### Theorem 2. Primitives, flags and the module Möbius function

In the hereditary algebra a basis of the primitive space is indexed by weakly connected \(D\), with vectors
\[
 P_D=\sum_{\pi\ {\rm arbitrary}}(-1)^{|\pi|-1}(|\pi|-1)!\,D_\pi.    \tag{7}
\]
In the substitution algebra a single generator is primitive exactly when there is no proper nonsingleton module. This includes the two binary operations. For a full linear description let \(z_C\) in the graded dual extract the coefficient of the single generator \(C\). On their span \(\mathfrak g\) the bracket is given by
\[
 \langle [z_B,z_C],[D]\rangle=N_D(B,C)-N_D(C,B),
\]
where \(N_D(B,C)\) counts proper modules inducing \(B\) whose contraction gives \(C\). Then
\[
 \operatorname{Prim}(H_s)_j \cong
       \big(\mathfrak g/[\mathfrak g,\mathfrak g]\big)_j^*.           \tag{8}
\]
This gives finite linear equations and a reconstruction in every degree. For example \([E_3]-\tfrac32[E_2]^2\) is primitive for edgeless \(E_i\).

For any character \(\zeta\), the universal map to quasisymmetric functions is
\[
 \Psi_\zeta(h)=\sum_{\alpha\vDash j}
     (\zeta_{\alpha_1}*\cdots *\zeta_{\alpha_\ell})(h) M_\alpha,
 \quad \deg h=j,\qquad
 M_\alpha=\sum_{i_1<\cdots<i_\ell}x_{i_1}^{\alpha_1}\cdots x_{i_\ell}^{\alpha_\ell}.
                                                                    \tag{9}
\]
Here \(\zeta_i\) is zero off degree \(i\), and the empty composition gives 1 on the unit. On \(H_s\) take the character 1 on each generator. The coefficient at \(\alpha\) counts strict flags from the discrete to the indiscrete partition in \(L(D)\) with successive drops of block count \(\alpha_i\). In particular \(\Psi_s[T_d]=M_{(qd)}\). On \(H_h\) the coefficients count ordered partitions of the specified sizes weighted by the product of the block characters.

For \(n\ge2\) the bottom-to-top Möbius number of \(L(D)\) is
\[
 \begin{array}{c|c}
 \text{structure}&\mu_L(\hat0,\hat1)\\ \hline
 \text{proper nonsingleton strong module}&0\\
 \text{prime}&-1\\
 E_n&(-1)^{n-1}(n-1)!\\
 \text{transitive tournament}&(-1)^{n-1}.
 \end{array}                                                       \tag{10}
\]
A strong module overlaps no other module, where overlap requires intersection and two nonempty differences. The binary conventions agree. Multiply (10) over \(D[B]/(\pi|_B)\), \(B\in\sigma\), to get \(\mu_L(\pi,\sigma)\), with value one on singleton factors.

**Proof.** For either polynomial algebra the dual primitives are exactly the single-generator extractors, since they vanish on products of positive degrees and on 1. Their commutator is primitive by expanding its coproduct. Formula (4) gives the claimed bracket. Ordered products of these extractors form a basis of the graded dual. A product of length \(k\) vanishes on monomials with more than \(k\) factors. On exactly \(k\) factors the pairing is diagonal by multiset, with diagonal the product of multiplicity factorials. This triangular matrix is square in every degree. A primitive in the original algebra vanishes on all positive-degree dual products, hence on all brackets. Conversely extend a functional killing brackets by zero on 1 and on ordered products of length at least two. Reorder a word by interchanging neighbors and adding their bracket. Induction on length and inversions leaves only ordered products or length-one brackets, so the extension kills every product of two positive-degree elements. This proves (8) and its reconstruction. Nonnegative reduced coproduct coefficients give the single-generator assertion. For \(E_3\) the reduced term is \(3[E_2]\otimes[E_2]\).

For restriction the bracket vanishes by cocommutativity. The convolution logarithm of the identity gives (7) by counting orders of blocks. Its values are primitive. Indeed \(\Delta_h\) composed with the identity is the convolution product of the maps \(h\mapsto h\otimes1\) and \(h\mapsto1\otimes h\). They commute by cocommutativity, and the logarithm turns the product into the sum of their logarithms, degree by degree. For connected \(D\) the leading generator is \(D\), and all other terms are decomposable. The dimension argument above proves the basis claim.

Formula (9) is the [Aguiar–Bergeron–Sottile morphism](https://arxiv.org/abs/math/0310016). Splitting a composition gives its coproduct by coassociativity. In a product the two lists of positive degrees interleave, adding entries at simultaneous positions, exactly the multiplication of monomials \(M_\alpha\). Evaluation at \((1,0,\ldots)\) recovers \(\zeta\). Conversely splitting into \(\ell\) degrees and applying this evaluation forces every coefficient. Iterating (4) gives the flag formula. Evaluating (5) by the all-one character therefore gives the alternating strict flag sum, namely \(\mu_L(\hat0,\hat1)\).

Intersections of intersecting modules and unions of overlapping modules are modules by the outside-vertex test. Hence ordinary partition meet and join stay in \(L(D)\). Its atoms merge just one minimal nonsingleton module. If \(W\) is proper nonsingleton and strong, every atom merges entirely within \(W\) or entirely outside it. No subset of atoms joins to the top. Indeed
\(\mu_L(\hat0,X)=\sum_{\vee S=X}(-1)^{|S|}\) over subsets of atoms, since summing up to \(X\) gives zero unless \(X=\hat0\). This proves the zero case. The remaining types follow from the directed modular decomposition theorem as recorded in Pillar 15, §1.1. The prime lattice has two elements. In a linear tournament the modules are intervals and the lattice is Boolean on the \(n-1\) gaps. For \(E_n\) all partitions occur. Weight each block of size \(s\) by \((-1)^{s-1}(s-1)!\). The sum over refinements factors into signed permutation sums on the blocks, by cycle decomposition, giving exactly the Möbius recurrence. Finally the flag description of (4) identifies every interval with the stated product of lattices. \(\square\)

## 3. Directed colorings and their coefficients

Use two functions with different block constraints,
\[
 X_D^{(q)}=\sum_{c:\ D[c^{-1}(i)]\ {\rm acyclic\ for\ all}\ i}x^c,\qquad
 \vec X_D^{(q)}(t)=\sum_{c:\ {\rm proper}}t^{\operatorname{asc}_D(c)}x^c,
 \quad x^c=\prod_{v}x_{c(v)}.                                      \tag{11}
\]
Colors are positive integers, proper means unequal on every arc, and an ascent has smaller tail color. The first is (9) for the multiplicative acyclicity indicator. It is also the [hypergraph chromatic symmetric function](https://arxiv.org/abs/1506.08262) of the minimal cyclic vertex sets. Its principal specialization counts [acyclic digraph colorings](https://arxiv.org/abs/1911.09547). The second is [Ellzey's directed refinement](https://arxiv.org/abs/1709.00454) of the Stanley and Shareshian–Wachs functions. At \(t=1\) it is (9) for the edgeless indicator. The superscript restricts the domain. In the first function no forbidden block can have size at most \(q\). The ascent refinement uses ordered colors and need not be symmetric.

### Theorem 3. Coefficient calculus on intervals and substitutions

For either function let \(b_\alpha(t)\) be the coefficient of \(M_\alpha\), suppressing \(t\) in the acyclic case. The following formulas determine all four requested expansions whenever defined.

1. For \(T_d\) take words \(w_0\ldots w_{n-1}\) of content \(\alpha\) on \([\ell(\alpha)]\), with indices cyclic. In the acyclic case count words in which **each color is absent from some \(d\) consecutive positions**. In the proper case forbid equality at offsets \(1,\ldots,d\) and sum
\[
 t^{\sum_i\sum_{j=1}^d[w_i<w_{i+j}]}.
\]
In general use ordered blocks of sizes \(\alpha\) as in (11).
2. For \(B[H_i]\) sum over nonnegative integer matrices \(R=(r_{ia})\) with row sums \(|H_i|\) and column sums \(\alpha_a\). Multiply the child \(b\)'s at the rows with zero entries removed. For the acyclic case each column support must induce a DAG in \(B\). For the proper case it must be independent, and the additional factor is
\[
                  t^{\sum_{i\to j}\sum_{a<b}r_{ia}r_{jb}}.          \tag{12}
\]
3. Identify a composition with its set of proper partial sums. For \(F_S=\sum_{T\supseteq S}M_T\) the coefficient is \(\sum_{T\subseteq S}(-1)^{|S|-|T|}b_T\). The proper function is \(F\)-positive coefficientwise in \(t\).
4. In the symmetric cases put \(b_\lambda=b_\alpha\) for any rearrangement. For a partition \(\lambda=(\lambda_i)_{i=1}^l\) let \(m_j(\lambda)\) be the multiplicity of \(j\). The power-sum coefficient at \(\nu\) is
\[
 \sum_{\lambda\vdash n}\frac{b_\lambda}{\prod_j m_j(\lambda)!}
 \sum_{\substack{\pi\vdash [l]\\
          \operatorname{sort}(\sum_{i\in B}\lambda_i:B\in\pi)=\nu}}
             \prod_{B\in\pi}(-1)^{|B|-1}(|B|-1)! .                  \tag{13}
\]
For the Schur coefficient at \(\lambda\), pad to \(n\) parts and sum
\[
       \sum_{\sigma\in S_n}\operatorname{sgn}(\sigma)\,
                b_{(\lambda_i-i+\sigma(i))_{i=1}^n}.               \tag{14}
\]
A negative part contributes zero and zero parts are erased. Both functions on every \(T_d\) are symmetric. For general substitutions symmetry of the proper refinement holds exactly when the sums (12) are unchanged under permutations of the column totals. Outside that case \(p,s\) expansions in ordinary symmetric functions do not exist.

**Proof.** A cyclic subset of \(T_d\) whose successive gaps are all at most \(d\) has a directed circuit through its vertices. A gap larger than \(d\) cuts the circle into a linear order with every induced arc pointing forward. This includes the singleton convention and gives the first test. In a monochromatic subgraph of a substitution, discard empty children. Pillar 15's girth law gives exactly the column constraint. For proper colorings each cross ascent contributes one pair in (12). Inserting unused colors does not change a child count.

Boolean inversion proves the \(F\) formula. For positivity orient every underlying edge from the smaller color to the larger. The orientation is acyclic and fixes the ascent weight by agreement with the input arrows. Its reachability poset requires strictly increasing colors. Label this poset in reverse linear extension order. Sorting by color and breaking ties by increasing labels gives a linear extension, with strict jumps at its label descents. Conversely a weak color list with those strict jumps cannot tie comparable elements, since their labels decrease. This gives one fundamental function per extension with a nonnegative weight.

For symmetry on \(T_d\) take two adjacent colors in a proper coloring. Their induced digraph has indegree and outdegree at most one, since an in-window and an out-window are each cliques. Its components are alternating directed paths and even cycles. Swap the colors on paths with an odd number of vertices, including isolates. Each such path has equally many ascents and descents. All outside comparisons are unchanged. This involution exchanges the two multiplicities. Reversing the palette now gives palindromicity with exponent sum \(nd\). For a general out-star with two leaves the contents \((1,2)\) and \((2,1)\) give \(t^2\) and 1, demonstrating the obstruction.

For (13) assign distinct variable indices to the labeled parts of \(\lambda\), divide by multiplicity factorials, and impose distinctness by partition Möbius inversion from (10). For (14) multiply by \(\det(x_i^{n-j})\) and read the coefficient of \(\prod_i x_i^{\lambda_i+n-i}\). The alternant definition of Schur functions leaves precisely the wanted coefficient. \(\square\)

There is a second, integral power-sum formula for \(X\). If \(\mathcal C\) is the family of minimal cyclic sets then
\[
             X_D^{(q)}=\sum_{\mathcal A\subseteq\mathcal C}
                     (-1)^{|\mathcal A|}p_{\lambda(\mathcal A)},      \tag{15}
\]
where \(\lambda\) lists component sizes after identifying all vertices of each selected set, retaining isolates. This is ordinary exclusion of monochromatic sets. For \(T_d\) the lists of gaps have every entry at most \(d\) and every consecutive pair summing to more than \(d\), exactly the test for minimality. Under substitution use internal minimal cyclic sets and transversals of minimal cyclic base sets, by the same girth law.


**Reading the cutoff from the first missing colorings.** For \(2\le s\le n\) one has
\[
 \binom ns-\frac{[m_{(s,1^{n-s})}]X_D^{(q)}}{(n-s)!}
                   =\#\{S:|S|=s,\ D[S]\text{ contains a circuit}\}.
\]
Indeed only the class of size \(s\) can fail the coloring test. Thus the analogous acyclic function defined on a general loopless input detects \(q\)-freeness by vanishing of these deficits through \(\min(q,n)\). On the promised domain the deficit at \(g\) is the number \(c_g(D)\) of directed \(g\)-cycles up to rotation. Such a circuit is induced, since any extra arc shortens a return. By (15) this number also equals \(-[p_{(g,1^{n-g})}]X_D^{(q)}\) when \(n\ge g\). Two different minimal cyclic sets cannot merge into one block of size \(g\). Take \(c_g=0\) at orders below \(g\).

For substitutions and intervals respectively,
\[
 c_g(B[H_i])=\sum_i c_g(H_i)+
                \sum_{C\ \text{a directed }g\text{-cycle of }B}\prod_{i\in C}|H_i|,
 \qquad c_g(T_d)=\frac{qd+1}{g}\binom{d+g-2}{g-1}.
\]
The first identity counts the transversals in (15). For the second, \(g\) steps of size at most \(d\) can wind only once. Their deficits from \(d\) sum to \(d-1\), so every weak composition works. Choose an initial vertex and divide by \(g\) for rotation. This is also (29) below with source \(T_1\), divided by \(g\).

## 4. Positivity and its limits

### Theorem 4. Elementary rigidity, oscillating sign and two log-concavity laws

**Acyclic blocks.** On the entire \(q\)-free class, \(X_D^{(q)}\) is \(e\)-positive if and only if \(D\) is acyclic. On \(T_1\) it is Schur-positive. On \(T_2\), with \(n=2q+1\), its column Schur coefficient is
\[
 [s_{(1^n)}]X_{T_2}^{(q)}=1-u_n,\qquad
 u_0=2,\quad u_1=1,\quad u_{j+2}=u_{j+1}-2u_j.                    \tag{16}
\]
It is unbounded in both signs as \(q\) varies. For every cutoff there are strong \(q\)-free graphs with column coefficient \(-2\).

**Proper blocks.** For \(T_d\) at \(t=1\) write \(n=qd+1\) and \(a_0=1\). The normalized coefficients
\[
 a_k=\frac{[m_{(k,1^{n-k})}]\vec X_{T_d}^{(q)}(1)}{(n-k)!}
     =\frac{n}{n-dk}\binom{n-dk}{k},
 \qquad 1\le k\le\left\lfloor n/(d+1)\right\rfloor                \tag{17}
\]
are strictly log-concave on their positive range, and zero beyond it. So are the unnormalized coefficients, with initial term \(n!\). For \(T_1=C_g\) every elementary coefficient of the ascent refinement is nonnegative, palindromic and log-concave. More precisely for \(\lambda\vdash g\), \(l=\ell(\lambda)\),
\[
 [e_\lambda]\vec X_{C_g}^{(q)}(t)=
 \frac{g(l-1)!}{\prod_j m_j(\lambda)!}\,
        t^l\prod_i[\lambda_i-1]_t,\qquad [b]_t=1+\cdots+t^{b-1},    \tag{18}
\]
with \([0]_t=0\).

**Proof.** For \(n\ge2\) the ratio of the coefficients at \(m_{(2,1^{n-2})}\) and \(m_{(1^n)}\) in \(X\) is \(1/2\). Every pair is acyclic. In \(e_\lambda\) the ratio is
\[
 \frac{n(n-1)-\sum_i\lambda_i(\lambda_i-1)}{2n(n-1)}.
\]
Indeed the repeated letters in the slots of the elementary factors must be in different factors. All denominator coefficients are positive. A nonnegative combination attaining \(1/2\) is therefore a multiple of \(e_1^n\), and comparison at \(m_{(1^n)}\) fixes the multiple to one. Its one-color term forces acyclicity. The converse and smaller orders follow directly.

On the circuit \(C_g\), \(X=p_1^g-p_g\). In the Schur expansion of \(p_1^g\) every shape occurs with a positive coefficient by successive single-box additions. In \(p_g\) only hooks occur, with coefficient \((-1)^j\) on \((g-j,1^j)\). To see this directly multiply the Vandermonde alternant by the power sum. Raising one of its exponents \(g-1,\ldots,0\) by \(g\) moves that column to the front with the indicated sign. Thus subtraction preserves Schur positivity.

The column coefficient of \(p_\lambda\) is \((-1)^{n-\ell(\lambda)}\), for example by the involution interchanging elementary and complete functions followed by evaluation in one variable. On \(T_2\) any cyclic set has size at least \(q+1>n/2\), so a coloring has at most one cyclic color class. For a fixed cyclic set \(S\), size \(s\), the colorings with \(S\) exactly one class contribute
\[
        \sum_{j=0}^{n-s}(-1)^j\binom{n-s}{j}p_{s+j}p_1^{n-s-j}
\]
by excluding that color outside \(S\). The column coefficient is \((-1)^{s-1}2^{n-s}\). Complements of cyclic sets are precisely independent sets of the undirected rim by the gap test. Since \(n\) is odd, subtracting gives \(1-\sum_{J\ {\rm independent}}(-2)^{|J|}\). That sum is the trace of \(\left(\begin{smallmatrix}1&-2\\1&0\end{smallmatrix}\right)^n\), by reading the cyclic binary word of membership. This proves (16). Its roots are \(\sqrt2\,e^{\pm i\theta}\) with \(2\cos\theta=1/\sqrt2\). If \(\theta/\pi\) were rational this number would be an algebraic integer, impossible because its square is \(1/2\). The odd multiples are dense modulo \(2\pi\) by irrational rotation, so \(2(\sqrt2)^n\cos(n\theta)\) has arbitrarily large excursions of either sign.

For a uniform counterexample replace one vertex of \(C_{2q+1}\) by an independent pair. There are two minimal cyclic sets, and (15) gives
\(p_1^{2q+2}-2p_{2q+1}p_1+p_{2q+2}\), of column coefficient \(-2\). The cycle joins ensure strength.

For (17) choose the independent repeated class and biject the remaining vertices to their colors. Mark one of its \(k\) elements. Gaps are at least \(d+1\), so counting compositions gives \(n\binom{n-dk-1}{k-1}/k\). For consecutive positive terms
\[
 \frac{a_{k+1}}{a_k}
  =\frac{n-(d+1)k-d}{k+1}
       \prod_{i=0}^{d-1}\frac{n-(d+1)k-i}{n-dk-1-i}.
\]
Each positive factor decreases strictly by cross multiplication, using \(n\ge2d+1\). For the unnormalized sequence divide also by \(n-k\), absorbing it under the first numerator, which still gives a decreasing ratio. This proves strict log-concavity and hence unimodality.

For (18) use finitely many colors and the matrix \(K_{ij}=[i\ne j]t^{[i<j]}x_j\). The trace of \(K^g\) counts labeled cyclic words. In \(\det(I-zK)\) a principal minor of size \(b\ge2\) contributes \(-t[b-1]_t z^b\) times the product of its variables. Indeed after factoring the variables the matrix has 0 on the diagonal, \(t\) above and 1 below. Subtract the next row from each row except the last, simultaneously. The first \(b-1\) rows now have entries \(-1,t\) in consecutive columns. Expanding on the last row gives determinant \((-1)^{b-1}(t+\cdots+t^{b-1})\). Hence
\[
 \sum_{s\ge1}\operatorname{tr}(K^s)z^s
   =-z\frac{d}{dz}\log\!\left(1-\sum_{b\ge2}t[b-1]_t e_b z^b\right).
\]
Expansion gives Ellzey's cycle formula (18). The factors are interval sequences of ones. Convolution preserves log-concavity for nonnegative sequences with interval support. Indeed decreasing successive ratios give all order-two minors of their Toeplitz matrices nonnegative, including boundary zeros. The product represents convolution, so Cauchy–Binet gives the same minors. Palindromicity follows from the displayed product. \(\square\)

For the unrefined proper function on **every** \(T_d\), the elementary positivity theorem in [Vailaya, *Proper circular arc graphs are \(e\)-positive*](https://arxiv.org/abs/2609.33124) applies directly. Place equal closed arcs of length \(d\) starting at the integer points of a circle of circumference \(n\). Their intersection graph is \(U(T_d)\) and no arc properly contains another. This consequence of the cited preprint also gives Schur positivity by the elementary Pieri rule. The all-\(d\) assertion here at \(t=1\) uses that external theorem. We make no claim of general coefficientwise \(e\)-unimodality in \(t\) beyond the proved cases.

Two general obstructions clarify the parameters. Orient the join of an independent seven-set and a clique of order 22 according to a total order. The normalized counts in (17) are the independent-set numbers for any graph. Here their polynomial is \((1+z)^7+22z\), beginning \(1,29,21,35\), which violates both unimodality and log-concavity. An outward two-leaf star has two-color proper specialization \(1+t^2\), which violates both properties at every cutoff. At \(t=1\) an outward three-leaf star has Schur coefficient \(-1\) at \((2,2)\) by (14), since two independent pairs cannot partition it while the three leaves form one independent triple. All these orientations are acyclic.

## 5. Incidence algebras in the presence of cycles

A radius bound does not imply acyclicity. Add a source pointing to every vertex of \(C_g\). The result is \(q\)-free and its radius-one ball at the source contains the circuit. Even \(B_q^+(r)=V(T_d)\). Ordinary reachability on these balls is only a preorder.

Define \(P_r^{(k)}\) on the forward ball, \(0\le k\le q\), by
\[
             x\le_r y\quad\Longleftrightarrow\quad
             \rho(r,x)+\rho(x,y)=\rho(r,y).                        \tag{19}
\]
This is the order generated by arcs increasing the distance from \(r\) by one. Every shortest path to an endpoint stays in its ball, and every segment of it is shortest. Hence (19) is a poset ranked by distance, with minimum \(r\). Write \(P_r^-\) for the corresponding order in \(D^{op}\), specifying the radius when needed.

There are two useful global algebras. For ordinary reachability identify mutually reachable vertices. The quotient is the poset of strongly connected components. In a substitution, each nonsingleton base component becomes a single component (a base return connects any two vertices of a fiber). Each singleton base component is replaced by the child's component poset, with all cross comparisons inherited. This follows by projection and lifting of paths. In particular the quotient of \(T_d\) is one point.

For completeness, let \(P[Q_i]\) be any such ordered sum of posets, and write \(\mu_i\) for the child Möbius functions. Define
\[
 U_i(x)=\sum_{a\ge x}\mu_i(x,a),\qquad
 L_i(y)=\sum_{b\le y}\mu_i(b,y),\qquad
 t_i=\sum_x U_i(x).
\]
For \(x\in Q_i,\ y\in Q_j,\ i<j\) its Möbius value is
\[
     U_i(x)L_j(y)\sum_{i=i_0<\cdots<i_l=j}(-1)^l
                            \prod_{a=1}^{l-1} t_{i_a}.
\]
Indeed split the zeta matrix as block diagonal plus strictly upper block triangular in a linear extension of \(P\). Every nonzero off-diagonal block is all ones. Expanding the inverse by the finite geometric series after factoring out the diagonal gives the displayed chain products. On each diagonal block the inverse is simply \(\mu_i\). The comparison of extrema following (24) also works for this ordered sum, replacing a fiber's power of the alphabet sum by its own weak order series on that alphabet.

To keep distance information, on functions on reachable ordered pairs put
\[
 (f\star h)(x,y)=\sum_{\rho(x,z)+\rho(z,y)=\rho(x,y)} f(x,z)h(z,y).
\]
Associativity counts the same shortest factorizations into three segments. This is the quotient of the path algebra by nonshortest paths and differences of parallel shortest paths. A longer path stays nonshortest on extension, and parallel paths of equal length extend identically in the quotient. The diagonal indicator is the unit. The constant function \(\zeta=1\) is invertible because the strictly positive length part is nilpotent. Its inverse at \(x,y\) is the alternating count of chains of strict shortest factors. Equivalently it is the coefficient of \(t^{\rho(x,y)}\) in the \((x,y)\) entry of the inverse of \((t^{\rho(u,v)})\), by geometric expansion, with \(t^\infty=0\). Compare [Pillar 7, §§7–8](../astra_datg7_directed_ricci_curvature_and_magnitude_allq/report.md). On any interval of (19) all shortest intermediate vertices occur, by equality in the triangle inequality. Thus this inverse restricts to the ordinary incidence Möbius function. The ordinary incidence product sums over \(x\le z\le y\), with the same unit and zeta convention.


### Theorem 5. Möbius values and order polynomials of rooted balls

At \(r=0\) in \(T_d\) write the point \(id-a\) as \((i,a)\) for \(1\le i\le k,\ 0\le a<d\), and the root as \((0,0)\). Strict comparison means \(i<j,\ a\le b\). On a strict interval of rank difference \(h=j-i\),
\[
       \mu((i,a),(j,b))=(-1)^h\binom{b-a}{h-1}.                    \tag{20}
\]
Diagonal values are 1. The order complex of the whole ball has reduced Euler characteristic zero. After removing the root the value is
\[
                         (-1)^{k+1}\binom{d-1}{k}.                 \tag{21}
\]
For each strict interval the reduced Euler characteristic of its open part is (20).

Write \(K_P(x)=\sum_{f}\prod_{v\in P}x_{f(v)}\) over weakly order-preserving positive maps. On \([m]\) use states \(L=(L_0\le\cdots\le L_{d-1})\) with entries in \([m]\). For \(U\ge L\) entrywise define
\[
 R_{L,U}=\prod_{a=0}^{d-1}
 \begin{cases}
 x_{U_a},&U_a>\max(L_a,U_{a-1}),\\
 \sum_{s=L_a}^{U_a}x_s,& U_a=\max(L_a,U_{a-1}),
 \end{cases}
 \qquad U_{-1}=0.
\]
Other entries are zero. Then
\[
 K_{P_0^{(k)}}(x_1,\ldots,x_m)=
            \sum_{s=1}^m x_s(R^k\mathbf1)_{(s,\ldots,s)},\qquad
 \Omega(P_0^{(k)},m)=K_{P_0^{(k)}}(1^m).                           \tag{22}
\]
This finite matrix formula determines the stable series. In particular when \(d=1\) it gives \(h_{k+1}(x)\) and \(\binom{m+k}{k+1}\).

**Proof.** Rank is \(\lceil x/d\rceil\) for the ordinary representative \(x>0\). From a smaller rank a path advancing \(h\) ranks needs displacement at most \(hd\), precisely \(b\ge a\). For a chain of \(l\) strict steps between comparable endpoints, choose \(l-1\) intermediate ranks and distribute a total increase of \(b-a\) among the steps. The generating series in the increase is
\[
     \sum_{l=1}^h(-1)^l\binom{h-1}{l-1}(1-z)^{-l}
                 =(-1)^h z^{h-1}(1-z)^{-h},
\]
giving (20) by coefficient extraction. All intermediate deficits lie between the endpoints. The alternating chain formula for \(\mu\) is exactly the reduced Euler characteristic on the open interval, counting the empty face with sign \(-1\). The whole order complex is a cone. Adjoining a new top gives for the root-deleted part
\[
 -1-\sum_{i=1}^k(-1)^i\sum_{a=0}^{d-1}\binom{a}{i-1}
    =-\sum_{i=0}^k(-1)^i\binom di,
\]
which is (21) by Pascal's identity, including the empty case. At \(k=q\) every nonroot vertex is on a shortest return, since the distances in the two directions sum to \(g\). Equation (21) agrees with the stronger homology calculation in Pillar 24, Theorem 2.

Before a rank is filled, \(L_a\) is the maximum color on all earlier ranks at deficits at most \(a\), including the root. For the new row \(y\) the constraints are \(y_a\ge L_a\) and \(U_a=\max(L_a,U_{a-1},y_a)\). These choices give exactly \(R\). This proves (22). To obtain an ordinary polynomial in \(m\) directly, let \(N_\alpha(P)\) count strict flags of ideals from empty to full with size jumps \(\alpha\). Taking successive color sublevel sets gives
\[
 K_P=\sum_\alpha N_\alpha(P)M_\alpha,\qquad
 \Omega(P,m)=\sum_\alpha N_\alpha(P)\binom{m}{\ell(\alpha)}.        \tag{23}
\]
For (20) the ideals in each flag are explicit. If a rank contains any deficit \(b\), every smaller positive rank contains \(0,\ldots,b\), and the root is present. These are the only conditions. \(\square\)

**Substitution rule.** At \(r\in H_i\) the ball order for \(B[H_j]\) consists of the child ball at \(r\) and the base ball at \(i\) with each nonroot vertex \(j\) replaced by an antichain of \(h_j=|H_j|\) copies. Identify just the two roots. All copies of strictly comparable indices compare, and there are no further cross comparisons. Indeed between indices every shortest path uses only cross arcs. A path leaving and returning to \(i\) costs at least \(g>k\). A positive internal initial segment would make a cross path nonshortest. This also proves the reverse version.

Within the child use its own \(\mu\). Between fixed endpoints over strict base indices \(u<v\), allowing \(u=i\), use
\[
       \sum_{u=j_0<\cdots<j_l=v}(-1)^l
                                 \prod_{a=1}^{l-1}h_{j_a}.         \tag{24}
\]
Each intermediate index offers exactly that many independent choices. For \(K\) fix a root color \(s\) and take the child series restricted to that root color. Multiply by the following sum and then sum over \(s\). Give each other index \(j\) a range \([l_j,u_j]\subseteq[m]\), with the root range \([s,s]\), and require \(u_j\le l_b\) for strict base comparisons \(j<b\). In each summand multiply the factors
\[
 P(l_j,u_j)^{h_j}-P(l_j+1,u_j)^{h_j}-P(l_j,u_j-1)^{h_j}
                     +P(l_j+1,u_j-1)^{h_j},
 \qquad P(a,b)=\sum_{a\le t\le b}x_t .
\]
An empty sum is zero. Excluding missing extrema makes this exactly the weight for a specified minimum and maximum. Specialization gives \(\Omega\) for arbitrary child sizes. The cone assertion and the open-interval interpretation remain valid. The root-deleted Euler characteristic follows by taking minus the sum of all root-row Möbius values, including the diagonal.

## 6. Weighted CH from reverse chains

For a positive integer vector \(a\) put \(A_0=\sum_x a_x\), \(K_r=\sum_{x\to r}a_x\). In the radius-\(q\) reverse order at \(r\) delete the root and replace \(x\) by \(a_x\) incomparable copies, comparing copies across strict comparisons. A full chain has \(q\) vertices, one per positive rank. Call \(a\) admissible if **for each \(r\) there exist \(K_r\) disjoint full chains**. The packings for different roots need not be disjoint. A single vector \(a\) serves every root. Positive rational vectors are interpreted after common scaling.

### Theorem 6. A chain criterion with equality, stability and exact composition

Admissibility is equivalent to the following cut inequalities. At every root every set of original positive-rank vertices meeting all full chains has \(a\)-mass at least \(K_r\). If \(a\) is admissible, put
\[
 L_r=A_0-a_r-qK_r,\qquad \widehat\rho(x,r)=\min(\rho(x,r),q).
\]
Then \(L_r\ge0\) and
\[
 w(V)-\min_i(Mw)_i\ \ge\ A_0^{-1}\sum_r L_rw_r
       \qquad(w\ge0).                                              \tag{25}
\]
Thus both CH inequalities hold. If \(u_{rx}\) counts unused copies of \(x\ne r\), including all copies outside the ball, then
\[
\begin{aligned}
 0&\le \sum_{\{x,r\}}a_xa_r
       \big(\widehat\rho(x,r)+\widehat\rho(r,x)-g\big)\\
  &=\sum_r a_r\sum_{x\ne r}u_{rx}\big(\widehat\rho(x,r)-g/2\big)
    \ \le\ \frac{q-1}{2}\sum_r a_r L_r .                            \tag{26}
\end{aligned}
\]
The first sum is over unordered distinct pairs. The following are equivalent.

* \(v_q(D)=1\).
* Every \(L_r=0\).
* At every root the chains exhaust every copy other than that root's copies, and each chain closes with the root to a cycle of length \(g\) in the reverse graph.

In this case \(\rho(x,r)+\rho(r,x)=g\) for every distinct pair, and \(a/A_0\) is the unique strategy on **both** sides of (1). Literal equality holds exactly in this saturated case with \(a\) constant.

For \(B[H_i]\) the vector \(a\) is admissible **if and only if** each restriction to a child is admissible and the child totals form an admissible vector on \(B\). In particular existence passes both ways through substitution.

**Proof.** Use the layered graph of rank-increasing arcs in the reverse ball. Split each positive-rank vertex into an entrance and an exit with capacity \(a_x\). All connecting arcs and arcs from a source to rank one and from rank \(q\) to a sink have capacity \(A_0+1\). A minimum cut therefore uses only split arcs, giving a set as in the statement, and removal of any such set disconnects. The integer flow and cut equivalence follows by augmenting along residual paths until no such path remains. Each augmentation increases the value by at least one, bounded by \(K_r\). The reachable residual side then gives a cut of the flow value. Decompose the flow into paths and assign unused copies at each vertex. Conversely disjoint chains give such a flow since consecutive ranks compare only along arcs.

A packing uses \(qK_r\) copies disjoint from the root. Hence \(\sum_{x\ne r}u_{rx}=L_r\ge0\) and \(M^\top a=A_0\mathbf1-L\). Averaging the scores with \(a/A_0\) proves (25). Truncated round trips still cost at least \(g\), since a truncated distance contributes \(q\) and the other direction costs at least one. Each full chain has centered rank sum \(\sum_{j=1}^q(j-g/2)=0\). Expand the pair sum into ordered pairs, remove all used copies by this identity and bound each remaining centered rank by \((q-1)/2\). This gives (26).

Suppose \(v_q=1\) and \(w\) is an optimal probability. Positivity of \(a\) and (25) force \(Mw=\mathbf1\). By the marked inverse congruence \(w>0\), hence every \(L_r=0\). Conversely saturation uses all copies, so all off-diagonal distances are finite and at most \(q\). By (26) every round trip has length \(g\). The last rank in the reverse order at \(r\) is consequently exactly \(O(r)\), and all chains close. Every rank has mass \(K_r\), in particular \(a(O(r))=K_r\). Therefore \(Ma=M^\top a=A_0\mathbf1\). This proves the converse and the third characterization. Pairing with these positive optimal strategies forces any optimum on either side to equalize. Invertibility gives uniqueness. At literal equality the uniform maximizing law then forces \(a\) constant, and the reverse implication follows from \(Ma=A_0\mathbf1\).

By the substitution rule following (23), chains stay entirely in the root child's part or entirely in the inflated base part. They must use all rank-one copies, so both parts meet their separate demands. A base copy of \(j\) can be assigned bijectively to one of the \(\sum_{x\in H_j}a_x\) actual copies, and conversely. This proves the equivalence for given masses. To combine independently chosen vectors, rescale each child proportionally to its required total and clear denominators globally, repeating the packings. \(\square\)

**Examples and separations.** On \(T_d\), from 0 in reverse use the paths with \(k\)-th vertex \(-((k-1)d+b)\), \(1\le b\le d\), \(1\le k\le q\). They partition the other vertices. Thus arbitrary towers of tight intervals have saturated certificates, including unequal fibers with scaled masses. On \(C_{q+2}\) the same unit chain leaves one copy unused per root. A shortcut \(0\to2\) added to this last circuit keeps girth \(g\) but strands the rank-one vertex 1 at reverse root 2, since its only predecessor 0 is already at rank one. No positive vector works. This graph still has good forward windows of \(q\) tails from every root in the sense of [Pillar 6, §5](../astra_datg6_first_return_cohomology_and_positive_cocycles_allq/report.md). From 0 take the shortcut, from 1 follow the rim, and from later vertices take the shortcut on reaching 0. No window uses both 0 and 1 as tails, the only pair sharing a head. All paths avoid returning within \(q\) steps. For the Pillar 24 comparison one can see this directly. Each ball of radius \(i<q\) is acyclic, since the only two cycles both contain a traversal of \(2,3,\ldots,q+1,0\) and the ball cannot cover the shorter cycle. From a vertex on the shorter cycle the forward distance along it to its predecessor is \(q\), and from 1 the distance to 0 is \(q+1\). Thus all singleton regions satisfy the terminal-component test.

In the other direction consider the prime binary example of [Pillar 6, §9.1](../astra_datg6_first_return_cohomology_and_positive_cocycles_allq/report.md), with steps \(2^i,\ 0\le i<g\), modulo \(2^g-1\). That pillar proves primality and girth. In reverse at 0 take
\[
                  -\sum_{j=0}^{k-1}2^{(i+j)\bmod g},
              \qquad 1\le k\le q,\quad 0\le i<g.
\]
The proper cyclic intervals of bits are distinct. Each has distance \(k\), since carrying duplicate powers cyclically reduces the number of summands and a proper nonempty subset has a unique nonzero binary residue. This gives unit admissibility by translation. Yet even the probabilistic region condition (12) of Pillar 24 fails. Here are the details of the comparison. Every \(O(x)\) has a directed Hamilton circuit by doubling the step. In that condition a library consists of nonempty proper strong regions. For each region \(R\), slot zero must use \(R\) itself, since a proper nonempty subset has an exterior target in \(R\) by strength and the allowed load there is zero. Slot zero saturates \(O(R)\setminus R\). A region used in slot one must therefore be terminal in \(D[B_1(R)]\). For a singleton the only terminal component is its full out-neighborhood, strictly larger. For nonsingleton \(R\) every \(O(x)\), \(x\in R\), meets \(R\) and is strong, so the entire ball is strong and strictly larger by global strength. This contradicts maximal cardinality in the library.

A second separation rules out even **unanchored** fractional row packing. Use [Pillar 22, Theorem 6.3](../astra_datg22_multicover_trace_hypergraphs_and_minimal_rigidity_allq/report.md) with \(d=4q,\ L=qd+1\) on \(\mathbb Z_g\times\mathbb Z_L\), internal steps \((0,1),\ldots,(0,d)\) and all \((1,j)\) with \(j\ne0\). That theorem gives strong primality, the two antichains, and dual prices excluding any mass-\(q\) combination of open rows avoiding a specified column with unit loads. At reverse root \((0,0)\) use the internal interval paths above and also
\[
                   (-k,t-k+1),\qquad t\ne0,\quad 1\le k\le q.
\]
These take legal reverse steps, have rank \(k\) by the first coordinate and are disjoint. Internal paths cannot be shortened by leaving their layer. The \(d+L-1\) chains leave exactly \(q\) vertices unused. Translation and (25) give the exact value \((1+q(d+L-1))/(gL)=1-q/(gL)\) by regularity. The examples separate the hypotheses of the tests. Regularity itself already gives their game values.


## 7. A polynomial with interval targets

Fix \(e\ge1\), \(N=qe+1\). Use colors \((b,y)\in[m]\times\mathbb Z_N\). Think of \(b\) as a sheet. On an arc \(u\to v\) define a bad difference by
\[
                 (y_v-y_u)\bmod N\notin\{1,\ldots,e\}.
\]
Let \(H_y\) be the undirected graph of these bad pairs on the full vertex set. For an ordinary graph \(G\) set
\[
 Z_G(m,z)=\sum_{F\subseteq E(G)}m^{c(F)}z^{|F|},\qquad
 \mathcal Z_{D,e}(m,z)=\sum_{y:V\to\mathbb Z_N} Z_{H_y}(m,z),        \tag{27}
\]
where \(c(F)\) includes isolated vertices. Also allow \(e=0,N=1\) as a specialization with every difference bad. Put \(Q_{D,e}(m)=\mathcal Z_{D,e}(m,-1)\).

### Theorem 7. Reciprocity, contraction and the tight-interval mapping formula

For \(m\ge1\), \(Q_{D,e}(m)\) counts sheet assignments with a homomorphism from each sheet to \(T_e\) when \(e\ge1\). It is the principal specialization of (9) for the character \(\zeta_e(D)=|\operatorname{Hom}(D,T_e)|\). For negative arguments,
\[
 (-1)^n Q_{D,e}(-m)=
       \sum_y\ \sum_{\omega\in{\rm AO}(H_y)}\Omega(P_\omega,m),     \tag{28}
\]
where \(P_\omega\) is the reachability order of the acyclic orientation. In particular the left side at \(m=1\) counts compatible pairs of target labelings and acyclic orientations of their conflict graphs. At \(e=0\) we recover the ordinary chromatic and Tutte specializations. On **every** tight interval,
\[
 Q_{T_d,e}(1)=
 \begin{cases}
 0,&1\le e<d,\\
 (qe+1)\displaystyle\binom{e-d+qd}{qd},& e\ge d .
 \end{cases}                                                       \tag{29}
\]
All the homomorphisms counted in (29) are injective and preserve cyclic order. For arbitrary \(D\), \(Q_{D,e}(1)>0\) at some \(e\ge1\) implies weighted CH. At positive weight equality and \(n>1\) the graph must be a tight interval and the weight constant.

**Proof of reciprocity.** Expand a factor \(1+z\) for each bad pair in the same sheet and 1 otherwise. A chosen edge subset forces the sheet constant on each component, proving (27). At \(z=-1\) this gives the sheet condition. The homomorphism count is multiplicative on disjoint unions, and the ordered occupied sheets yield (9).

For fixed \(y\), the remaining count at \(z=-1\) is the chromatic polynomial of \(H_y\). Sorting a proper coloring by increasing color gives its acyclic orientation and a strictly increasing map on its reachability poset. For an \(n\)-element poset take a natural labeling and its reverse. For weak maps use the natural labeling to break ties, for strict maps the reverse as in Theorem 3. An extension with \(s\) descents in the natural labeling contributes \(\binom{m+n-1-s}{n}\) weak maps by subtracting the compulsory jumps, and \(\binom{m+s}{n}\) strict maps by complementary descents. The latter at \(-m\) is \((-1)^n\) times the former at \(m\). Summing proves (28), including the ordinary [Stanley reciprocity theorem](https://www.sciencedirect.com/science/article/pii/0012365X73901088) used in (3). \(\square\)

**Deletion and contraction.** The polynomial admits an exact arc recurrence in a class closed under contractions. Allow a shift \(b\in\mathbb Z_N\) on each arc, so the tested difference becomes \(y_v-y_u+b\). Start with shifts zero. For a nonloop arc \(a=(u,v;b)\) and bad residue set \(F_N\),
\[
      \mathcal Z(D)=\mathcal Z(D\setminus a)
             +z\sum_{s\in F_N}\mathcal Z(D/a,\ y_v=y_u+s-b).       \tag{30}
\]
In the contracted term identify the sheets and substitute the displayed relation into every remaining difference, retaining parallel constraints. A loop of shift \(b\) contributes \(1+z[b\in F_N]\). The edgeless value is \((mN)^n\). The two terms are the expansion of one local factor, and the imposed difference has a unique lift for every labeling of the contracted graph. These arguments justify (30) without assuming that a contraction preserves directed girth. This is a finite-group coloring construction related to [Zaslavsky's gain graph framework](https://people.math.binghamton.edu/zaslav/Tpapers/tpos.order-online.pdf). Its negative evaluation concerns **bad pairs**. It does not count acyclic orientations of the original graph for a general target.

**Flows and totally cyclic orientations.** For \(e=0\), (27) is the ordinary random-cluster polynomial of \(G=U(D)\), with
\[
 Z_G((x-1)(y-1),y-1)=(x-1)^{c(G)}(y-1)^n T_G(x,y).
\]
This follows by expanding the Tutte subset sum with exponents \(c(F)-c(G)\) and \(|F|-n+c(F)\). On any \(G\), including each \(H_y\), the nowhere-zero flow polynomial and the number of totally cyclic orientations are
\[
 \begin{split}
 \phi_G(k)&=\sum_{F\subseteq E}(-1)^{|E|-|F|}k^{|F|-n+c(F)},\\
 {\rm tc}(G)&=(-1)^{|E|-n+c(G)}\phi_G(-1)=(-1)^{c(G)} Z_G(-1,1).
 \end{split}                                                       \tag{31}
\]
Here all edges are required to lie on directed cycles. On a chosen support \(F\), values in the cyclic group of order \(k\) may be prescribed freely off a spanning forest. Conservation then determines the forest values by deleting leaves, with the last equation automatic per component. Inclusion-exclusion proves the first formula. For the last expression verify the orientation recurrence. An edgeless graph gives one, a bridge gives zero (pair subsets with and without it), and a loop gives a factor two (count the two directions of a loop). For an ordinary nonbridge edge the expression adds deletion and contraction by partitioning subsets. For orientations work on its connected component. A strong orientation after deletion extends both ways. If a nonstrong orientation after deletion becomes strong on contraction, its acyclic component quotient has a unique source and sink, the two endpoint components. Indeed every source and sink must meet the contracted pair, and none is isolated in a connected nonsingleton quotient. Exactly the arc from sink to source works. All other orientations have no extension. This proves the same recurrence, since being totally cyclic is equivalent to strength within each weak component. Thus (31) follows. The sign involving \(c(H_y)\) must be applied per labeling if those component counts vary.

**Closed evaluations and substitution.** On \(T_d\), take the alphabet \(\mathcal A=[m]\times\mathbb Z_N\) and write \(K(c,c')\) for the local factor \(1+z[\text{same sheet and bad difference}]\). On length-\(d\) histories set
\[
 R_{(c_1,\dots,c_d),(c_2,\dots,c_d,b)}
                       =\prod_{j=1}^d K(c_j,b)
\]
and other entries zero. Then
\[
                       \mathcal Z_{T_d,e}(m,z)=\operatorname{tr}R^{qd+1}.   \tag{32}
\]
A closed history counts a cyclic word with a specified origin. Every arc enters once at its head. For a single polynomial formula allowing arbitrary signed \(m\), take \(n=qd+1\), \(f_i=\operatorname{tr}R(i)^n\) for \(1\le i\le n\), \(f_0=0\), and use
\[
              \sum_{l=0}^{n}\binom ml
                  \sum_{i=0}^l(-1)^{l-i}\binom li f_i .
\]
This is Newton interpolation, or exclusion of unused sheets. It gives (28) and (31) on the entire interval family without a matrix of negative dimension.

In a substitution keep the child partition sum for each multiplicity vector \((r_{ic}:c\in\mathcal A)\). Sum products of these child entries times
\[
              \prod_{i\to j}\prod_{c,c'}K(c,c')^{r_{ic}r_{jc'}} .
\]
Use \(0^0=1\). This counts the cross arcs exactly. Keeping the sum of the vectors gives the state for another substitution.

**Proof of (29).** Let \(n=qd+1\) and lift each image increment of the unit rim to \(a_i\in[1,e]\). Every consecutive sum of at most \(d\) increments is at most \(e\). Induct on the length. Before reducing the next sum modulo \(N\) it is at most \(2e<N\), and the corresponding arc forces the bound. Conversely the window bounds and a total divisible by \(N\) suffice. With \(A_*=\sum_i a_i\),
\[
             0<A_*\le ne/d=qe+e/d<2N .
\]
Thus \(A_*=N\), giving injectivity and one turn. Define the nonnegative slack
\(s_i=e-\sum_{j=0}^{d-1}a_{i+j}\). Then \(\sum_i s_i=ne-dN=e-d\). The \(q\) consecutive disjoint windows following position \(i\) cover exactly its complement, giving the inverse
\[
                 a_i=1+\sum_{j=0}^{q-1}s_{i+1+jd}.                 \tag{33}
\]
Conversely for arbitrary nonnegative integral \(s\) of total \(e-d\), summing (33) over any \(d\) consecutive positions includes each slack once except the one at the initial position. Thus the window sum is \(d+e-d-s_i=e-s_i\), and the total is \(n+q(e-d)=N\). There are \(N\) choices of starting image. Stars and bars proves (29). In particular the only endomorphisms are rotations. \(\square\)

**CH consequence.** Given a homomorphism \(f:D\to T_e\), complete every allowed join on the occupied positions, preserving the independent fibers. All open rows of the completion are intervals in the cyclic order of the fibers, with any order within each fiber. Here is a direct proof of the bound. Start at a vertex of maximum weight. Whenever possible take a vertex at the furthest occupied position within the next \(e\) steps. A sink proves the bound immediately. Otherwise use \(q\) successive tails. Their open rows are disjoint, since the next tail is at the last occupied position of the preceding window, and all \(q\) windows together advance at most \(qe<N\). They miss the starting vertex. Their total score is at most \(q\max w+q(w(V)-\max w)\), proving the bound also before completion. At positive equality the completed graph has no sink if \(n>1\), and its rows admit the circular representation of [Pillar 5, §4](../astra_datg5_dowker_nerve_equivariant_topology_allq/report.md). The equality theorem there makes it a tight interval with constant weights. Every row then binds, so no positive-weight arc could have been added.

There are tight graphs without any of these target maps. In \(C_g[C_g,\ldots,C_g]\) one external predecessor would send the entire child into a single target out-window. That window induces a transitive tournament, which cannot receive a circuit. The value is one by (2). Thus the positive specialization is sufficient and fails to be necessary even at equality.


## 8. What the joint invariants miss

### Theorem 8. Simultaneous blindness on strong graphs, and separation at equal value

For every \(q\ge2\) there is a strong \(q\)-free graph \(D\) on \(11g\) vertices such that \(D,D^{op}\) have identical

* acyclic-block symmetric functions and proper ascent quasisymmetric functions, including the full parameter \(t\),
* ordinary Tutte and flow polynomials,
* polynomials \(\mathcal Z_{D,e}(m,z)\) for **all** \(e\ge0\), including all their reciprocity evaluations,

but \(v_q(D)>v_q(D^{op})\). Some common homomorphism counts are positive. Conversely two strong graphs of the same order and value one differ in both coloring functions and in the target family.

**Proof.** On \(0,\ldots,4\) take two DAGs \(A,B\) with common arrows \(01,02,12,23,34\), adding \(13\) for \(A\) and \(24\) for \(B\), where \(ij\) means \(i\to j\). In each case the proper ascent coefficients at packed content are as follows. Entries apply to every rearrangement, in increasing powers of \(t\). All unlisted contents give zero.

| Content | Coefficients from degree 0 to degree 6 |
|---|---|
| \(2,2,1\) | \(0,0,1,2,1,0,0\) |
| \(2,1,1,1\) | \(0,1,6,10,6,1,0\) |
| \(1,1,1,1,1\) | \(1,8,29,44,29,8,1\) |

For clarity, the following finite sum on the displayed five vertices is a reproducible arithmetic proof of the table. It uses only two choices for the extra edge and at most \(5^5\) words per alphabet, independently of \(q\).

~~~text
for extra in [(1,3),(2,4)]:
    E = [(0,1),(0,2),(1,2),(2,3),(3,4),extra]
    initialize all b[content,degree] to 0
    for k from 1 to 5:
        for w in {1,...,k}^5:
            if every color occurs and w[i] != w[j] for every (i,j) in E:
                content = (number of letters equal to c for c from 1 to k)
                degree = sum of [w[i] < w[j]] over (i,j) in E
                b[content,degree] += 1
~~~

Each packed proper map occurs once. An alternative recurrence used to check the arithmetic starts with \(b_{\varnothing}(\emptyset)=1\). On an induced vertex set \(S\), for first part \(a\), sum over independent \(J\subseteq S\) of size \(a\) the remaining coefficient on \(S\setminus J\) times \(t^{|E(J,S\setminus J)|}\), counting arrows from \(J\). These computations give the same rows. By palindromicity the two reverse DAGs also have the identical table.

Let \(P\) be the directed path on three vertices, let \(\bullet\) be a singleton and set
\[
 H=P[A,\bullet,B],\qquad H'=P[B^{op},\bullet,A^{op}],
 \qquad D=C_g[H,\ldots,H].
\]
Reversing the outer cycle order identifies \(D^{op}\) with \(C_g[H',\ldots,H']\). Both are strong by the outer joins, and \(q\)-free by the substitution law. Formula (12) twice proves equality of the ascent functions. Reversal preserves acyclicity on every subset and the underlying graph. The substitution \(y\mapsto-y\) in (27) preserves the entire conflict graph when all arcs reverse. These observations give the other equalities. They include equality of the hereditary ABS maps for the homomorphism characters, since reversal gives equal counts on each induced subgraph. The common targets are nonvacuous. For \(e=10g+1\) one has \(qe+1=g(e-10)\). Map each successive block in topological order to eleven consecutive positions starting at \(i(e-10)\). The interblock differences range from \(e-20\) to \(e\), all positive, and internal arrows have length at most ten.

Here are exact strategies certifying the discrepancy. Put \(h=1/q,\ j=h(1-h)\). For a child \(C\), vectors \(x,y\ge0\) with
\[
 (I+qA_C)x\ge\mathbf1,\qquad (I+qA_C)^\top y\le\mathbf1,\qquad
                 \sum x_i=\sum y_i=L_C
\]
certify \(v_q(C)=1/L_C\) by normalization. Substitution into the five coordinate inequalities gives

| \(C\) | \(x\) | \(y\) | \(L_C\) |
|---|---|---|---|
| \(B\) | \((0,0,h,0,1)\) | \((0,h,0,0,1)\) | \(1+h\) |
| \(A^{op}\) | \((1,j,0,h,0)\) | \((1,0,0,h,j)\) | \(1+h+j\) |
| \(A\) | \((0,0,h,j,1)\) | \((j,0,h,0,1)\) | \(1+h+j\) |

For a path substitution with these right children, the cover consists of zero on the left, \(h\) in the middle and \(x\) on the right. The left rows get one and the middle row gets at least one. For the dual put \(h\) on a single left vertex, zero in the middle and \(y\) on the right. Every left column receives at most \(qh=1\), the middle receives one and the right inequalities are unchanged. Both totals are \(h+L_C\). Uniform outer block masses in (2) equalize the cyclic base game on both sides. Consequently
\[
 \boxed{\displaystyle
 v_q(D)=\frac{q+(1+2h)^{-1}}{g}
 \quad>\quad
 v_q(D^{op})=\frac{q+(1+2h+j)^{-1}}{g}.}                          \tag{34}
\]
Both numbers are strictly below one. Thus the joint data do not determine the game value or its slack. This pair gives no separation of the **truth values** of weighted CH.

For the converse use \(C_g[L_g,\ldots,L_g]\) and \(C_g[C_g,\ldots,C_g]\), where \(L_g\) is the transitive tournament. Each child has value one by a unit mass at its sink or by uniformity on the circuit. Equation (2) gives one in both graphs. A cyclic \(g\)-set is a transversal or a cyclic child. Hence the coefficient at \(m_{(g,1^{g^2-g})}\) in the acyclic function is larger in the first graph by \(g(g^2-g)!\). The highest ascent degree also differs. Every transversal loses at least one of its \(g\) cross ascents, and each cross edge occurs in \(g^{g-2}\) transversals. Thus at most \((g-1)g^2\) cross ascents are possible, attained by consecutive palettes around the cycle. Within each palette the respective maxima are \(\binom g2\) and \(g-1\), attained simultaneously by ordering the vertices along the tournament or the circuit. Finally the first graph maps to a sufficiently large \(T_e\) by the consecutive block construction with \(e=(g-1)g+1\) and starting spacing \(e-(g-1)\). The second has no target by §7. \(\square\)

## 9. Exact verification and scope

The companion [Python program](verify_astra_datg34.py) is self-contained. It uses integer counts and rational certificates, and requires assertions enabled. Run from the repository root.

~~~bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg34_directed_incidence_hopf_algebras_and_chromatic_symmetric_allq/verify_astra_datg34.py
~~~

| Part | Independent finite checks |
|---|---|
| Hopf operations | Canonical adjacency keys within degree cells, actual coproducts and both coassociativity iterates, pointed flags, hereditary character convolution, Takeuchi versus orientations and laminar trees, reduced coproducts, module flags and Möbius numbers. |
| Colorings | Ordered independent or acyclic blocks, Boolean inversion and reconstruction, triangular power, Schur and elementary changes of basis with recomposition, minimal cyclic sets and first deficits, child multiplicities and the five-vertex table. |
| Incidence | Breadth-first distances and two-sided Möbius inversion for \(2\le q\le8,\ 1\le d\le5\). Ideal flags versus running maxima on 94 truncated balls, order polynomials versus range summation on prime substitutions, shortest-factor inversion and the component quotient of an inflated diamond. |
| Weighted tests | Split-vertex augmenting paths and matching cuts, unused-copy identity and saturated unequal children, explicit binary and prime paths, module closure and fractional packing prices on the Pillar 22 family. Both sides of the game are checked in the original coordinates for (34) and the equal-value pair, along with disjoint forward windows on the explicit target maps. |
| Target polynomial | Fourteen small polynomials by conflict subsets and shifted contraction, direct orientations, weak maps, transfer matrices and child sums. Direct homomorphism search fixing one image against (29) for \(2\le q\le6,\ 1\le d\le3,\ 1\le e\le d+2\), with inverse slack reconstruction. |

These tests check arithmetic and implementations. The unbounded quantifiers come from the proofs. The directed tests leave open graphs with neither an admissible chain vector nor an interval map. The positivity results do not classify Schur positivity of every acyclic-block function, and the blindness theorem concerns the stated invariants, without excluding other polynomial certificates for the inequality.

