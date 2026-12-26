# The substitution operad of directed girth and two coupled tests for Caccetta–Häggkvist

**DATG · Pillar 15 · All integer cutoffs \(q\ge2\)**

## Abstract

There are two different ways to compress a directed graph. A module can be replaced by a vertex if the data passed to its parent are chosen correctly. A hypothetical smallest weighted obstruction has no such module. On that obstruction one can still compress a Markov operator to contrasts of rooted cuts. This paper gives exact formulas for both operations.

The first result is a symmetric operad with an explicit evaluation rule for each invariant. In particular, the marked order requires the denominator of a *rescaled* local equalizer. Signed conic objectives admit a composition law on convex sets of score vectors. The fractional packing problem admits a scalar linear program on the base, and over a tight base its survival is equivalent to a sink in every child together with a base certificate.

The second result combines the two stationary Hilbert–Schmidt identities, the arithmetic of both marked orders, and rooted separators. A cut forces energy in a specified singular direction. The determinant and entrywise lower bounds on the inverse coupling force energy in the remaining directions. This yields a family of necessary inequalities on the **same** irregular, prime, two-sided minimal obstruction.

The third result allows a fraction of the diagonal cost of a packing to move from a root to its selected centers. We prove a monotone interpolation, an exact substitution rule, a rigidity theorem and a single-root test. Strong prime graphs separate the new criterion from the cochain, quiver, integral, fractional and root-transport criteria. A further prime example defeats the explicit Lovász sandwich upper test simultaneously. The optimized conic programs require a separate qualification in §7.

**Status.** These are mathematical proofs with a [standalone exact verifier](verify_astra_datg15.py). Unrestricted CH remains open. The final conjecture has a fixed numerical parameter, explicit primal and dual certificates and a finite test record. No Lean certification or literature priority is claimed.

## 1. Objects, substitution and the weighted game

All graphs are finite, nonempty, simple and loopless. We use tail rows \(A_{ij}=[i\to j]\), open sets \(O(i),I(i)\), \(\Gamma S=S\cup O(S)\), \(\partial S=\Gamma S\setminus S\), \(B_j(r)=\Gamma^j\{r\}\), and \(g\) for directed girth, possibly infinite. A graph is \(q\)-free if \(g>q\), equivalently if there is no positive closed walk of length at most \(q\). A shortest closed subwalk proves equivalence. Write
\[
 M=I+qA,\quad J=\mathbf1\mathbf1^\top,\quad
 v(B)=\max_{w\in\Delta}\min_i(Bw)_i
     =\min_{p\in\Delta}\max_j(B^\top p)_j,\qquad v_q(D)=v(M).
\]
Here \(\Delta\) is the probability simplex and the equality is finite minimax. Weighted CH is \(v_q(D)\le1\), equivalently \(\min Mw\le w(V)\) for every \(w\ge0\). At unit weights it gives \(n\ge1+q\delta^+\).

**Fixed-cutoff equivalence.** A strict weighted failure can be perturbed and cleared to a positive integral vector \(a\) with \(Ma\ge(a(V)+1)\mathbf1\). Replace vertex \(i\) by the cyclic interval \(I(qNa_i+1,Na_i)\), where \(I(m,d)\) has forward steps \(1,\ldots,d\) on \(\mathbb Z_m\). Use complete joins on old arcs. The step sum excludes short internal returns. The projection below excludes all others. The order is \(qNa(V)+n\) and each degree is at least \(N(a(V)+1)\). Take \(qN>n\). Thus the two **universal** problems agree at each cutoff, even though a weighted witness on one graph need not be uniform.

### 1.1. The symmetric operad

For every finite nonempty label set \(S\), let \(\mathcal O_q[S]\) be the set of \(q\)-free graphs on \(S\). Use transport of structure under bijections. Set \(\mathcal O_q[\varnothing]=\varnothing\). Given \(G\) on \(S\) and \(H_i\) on disjoint nonempty \(V_i\), form \(X=G[H_i]\) on \(\coprod_i V_i\). For two leaves use their internal relation if they lie in one fiber, otherwise the relation of their indices in \(G\).

**Theorem 1.** This is a unital symmetric set operad without nullary operations. Its composition reflects as well as preserves freeness. In fact
\[
                 g(X)=\min\{g(G),\min_i g(H_i)\}.                  \tag{1}
\]

*Proof.* Compress each maximal constant run of indices in a cyclic walk, including the wrap. A walk crossing blocks projects to a positive closed walk of no greater length. Each base cycle lifts by choosing representatives, and each child embeds. This proves (1). In any iterated substitution the relation of distinct leaves is the relation at their first separating node, independent of parentheses. The canonical bijections between iterated disjoint unions therefore give associativity. Singleton graphs are units. Relabeling children or indices transports precisely that first separating relation, giving both equivariance laws. Numbered sets recover the usual symmetric group actions. \(\square\)

A **module** \(U\) is seen uniformly in each direction by every outside vertex. Contracting a proper nonsingleton module gives an induced graph on representatives and recovers the original by substitution. Repeated splitting terminates and proves generation without an external decomposition theorem. For a canonical tree one takes strong modules, those overlapping no other module. The [directed modular decomposition theorem, §§2.3–2.4](https://www.cs.colostate.edu/pubserv/pubs/McConnell-rmm-digraphDecomp.pdf#page=7) gives prime, complete and linear quotient types. Representatives show that every quotient stays in \(\mathcal O_q\). The only complete type here is the independent set. A bidirected clique of size two already violates freeness. Linear nodes are transitive tournaments. Thus prime operations of arity at least three, the binary independent pair and the binary arrow generate the operad. It is not free on those operations, since independent union and ordered concatenation are associative.

**Meaning of functoriality.** The source groupoid has labeled objects and bijections preserving arcs. Evaluation of a decorated substitution tree is natural under these bijections and compatible with contraction of internal edges. When an invariant needs extra state, we exhibit that state. There is no general assertion of covariance of an optimized scalar under arbitrary digraph homomorphisms. For example independent sets of different positive sizes map both ways and have values \(1/n\).

### 1.2. Exact game action and rigidity

Let \(\Phi_G(t)=v(D_t+qA_G)\), where \(D_t\) denotes a diagonal matrix. For nonnegative leaf labels \(s\),
\[
 \Phi_{G[H_i]}(s)=\Phi_G\big((\Phi_{H_i}(s|_{V_i}))_i\big).
                                                                    \tag{2}
\]
Indeed with block masses \(a_i\) fixed, row minima inside a block can be optimized independently. The external term is \(q(A_Ga)_i\), the best internal minimum is \(a_i\Phi_{H_i}\), also for \(a_i=0\). Now maximize over \(a\). This proves an action in the endomorphism operad of nonnegative scalars. It is monotone and 1-Lipschitz in the sup norm by the minimum formula. In particular
\[
 v_q(X)=\Phi_G((v_q(H_i))_i),\qquad
 v_q(X)\le \max(1,\max_i v_q(H_i))\,v_q(G).
\]
The exact action at label one also appears in [Pillar 8, §3](../astra_datg8_directed_zeta_functions_and_dynamical_entropy_allq/report.md). Deleting any cross arcs only decreases the value.

Here and below \(M\equiv I\bmod q\), so \(\det M\equiv1\) and every coordinate numerator of \(M^{-1}\mathbf1\) and \(M^{-\top}\mathbf1\) over \(\det M\) is \(1\bmod q\). If \(v_q(D)\le1\) and \(Mw\ge w(V)\mathbf1\) with \(w>0\), pairing with a minimizing probability \(p\) gives \(M^\top p=\mathbf1\). The congruence gives \(p>0\), hence **all rows bind**.

Suppose a partition has existential quotient \(G\) and induced pieces \(H_i\), all certified at value at most one. If a positive law on the original graph satisfies \(Mw\ge w(V)\mathbf1\), complete every join. Each missing arc would produce a strict row, impossible by (2) and the preceding paragraph. With full joins each internal score is constant, say \(s_i\le a_i=w(V_i)\). Quotient scores are \(w(V)+a_i-s_i\). Apply the same argument on \(G\) to force \(s_i=a_i\). This proves [Pillar 4, Theorem 15](../astra_datg4_beyond_hamidoune_submodular_isoperimetry_allq/report.md#83-the-walk-closed-lattice-and-quotient-rigidity), including \(d^+_{H_i}=(|V_i|-1)/q\) at counting equality. The positivity qualification is essential for detecting deleted arcs.

## 2. What a child must pass to its parent

| Quantity | Composition rule | Information retained |
|---|---|---|
| Girth and freeness | Minimum and conjunction | Girth of base and children |
| Weighted score | Monotone game action (2) | One optimized value per child |
| Shifted determinant | Product times a base determinant | Determinant and total equalizer |
| Marked order | LCM after rational rescaling | Total and marked order on the chosen side |
| CP, DNN | Exact scalar reduction away from isolated indices | Game diagonals and twin mask |
| Signed PSD | Convex hull, addition and Gram pairing | Signed Gram states, or equalizers in the scalar case |
| Rooted cut | Addition along the root branch | Costs and block masses |
| Fractional ball packing | Base LP with internal congestion | One congestion number per eligible block |
| GLMY and Hodge | Orthogonal sums and graded tensor products | Marked runs, anchored gaps and metric |
| First permitted returns | Disjoint union and vertex replication | Base faces and link homology |

### 2.1. Marked arithmetic

Let \(x_i=M_i^{-1}\mathbf1,\ y_i=M_i^{-\top}\mathbf1,\ s_i=\mathbf1^\top x_i=\mathbf1^\top y_i\), where \(M_i=I+qA_{H_i}\). Write \(h_{R,i}\) for the least positive integer clearing \(x_i\), equivalently the order of \([\mathbf1]\) in the integral cokernel. Define \(h_L\) by transposition. Put
\[
 L=I+qA_G D_s,\quad c=L^{-1}\mathbf1,\quad
 L'=I+qA_G^\top D_s,\quad c'=(L')^{-1}\mathbf1.
\]
**Theorem 2.** Without sign restrictions,
\[
\begin{aligned}
 \det M_X&=\left(\prod_i\det M_i\right)\det L,\quad
 x_X|_i=c_i x_i,\qquad y_X|_i=c'_i y_i,\quad s_X=\sum_i s_i c_i,\\
 h_R(X)&=\operatorname{lcm}_i\operatorname{den}(c_i/h_{R,i}),\qquad
 h_L(X)=\operatorname{lcm}_i\operatorname{den}(c'_i/h_{L,i}).
\end{aligned}                                                     \tag{3}
\]
Here \(\operatorname{den}\) is the positive reduced denominator.

*Proof.* For the block indicator matrix \(U\),
\(M_X=\bigoplus M_i+qUA_GU^\top\). Factoring the first term and using \(\det(I+RS)=\det(I+SR)\) proves the determinant formula and invertibility of \(L\), also for the transpose. The internal equation is constant with coefficient \(1-q\sum_{i\to j}s_jc_j=c_i\), proving the solve. The integral vector \(b_i=h_{R,i}x_i\) is primitive. Any common divisor divides \(h_{R,i}\) by \(M_i b_i=h_{R,i}\mathbf1\), contradicting minimality unless it is one. Bézout now gives (3) block by block. \(\square\)

The determinant is the evaluation at \(-q\) of the path-resolvent formula in [Pillar 8, Theorem 3](../astra_datg8_directed_zeta_functions_and_dynamical_entropy_allq/report.md#3-rational-formulas-and-substitution). The denominator cancellation is important. In the arrow \(1\to2\) with a \(C_{q+1}\) at 1 and a singleton at 2, \(c_1=1-q\). Its order changes from \(q+1\) to \((q+1)/\gcd(q+1,q-1)\). Conversely substituting sharp cycles in a sharp cycle produces order \((q+1)^2\) from factors of order \(q+1\).

### 2.2. Conic values, including signed entries

We use the definitions of [Pillar 2, §6](../astra_datg2_nonnormal_operator_resolvent_lovasz_allq/report.md#6-a-directed-lovász-sandwich). Start with the Boolean union of forward distance at most \(\lceil q/2\rceil\), backward distance at most \(\lfloor q/2\rfloor\), common successor and common predecessor. Average this matrix and its transpose to obtain \(\Omega\). For \(\mathcal K=\mathrm{CP},\mathrm{DNN},\mathrm{PSD}\) use respectively Gram matrices of nonnegative vectors, entrywise nonnegative positive semidefinite matrices, and all real positive semidefinite matrices. Define
\[
 F_B(Z)=\sum_a\min_b(ZB^\top)_{ab},\qquad
 \Theta_{\mathcal K}(B,\Omega)=
 \max_{Z\in\mathcal K,\ \langle\Omega,|Z|\rangle\le1}F_B(Z).
\]
Diagonal cost and the two-by-two minors give boundedness. The mask is block constant on distinct indices, equal to \(\Omega_G(i,j)\). Distances between blocks are base distances. An internal common-neighbor witness across two blocks implies base adjacency, already fully charged. A nonisolated block has diagonal mask \(J\) by a shared external neighbor. An isolated block retains its own mask.

**Theorem 3 (exact composition).** In a common Euclidean space represent a child by vectors \(u_a\) and pass the following state
\[
 s=\sum_a u_a,\quad P=\operatorname{conv}\{\textstyle\sum_b M_{ab}u_b:a\},\quad
 L(T)=\sum_a\min_{t\in T}\langle u_a,t\rangle,\quad
 Z=\sum_a[-u_a,u_a],\quad b=\sum_{a,c}\Omega_{ac}|\langle u_a,u_c\rangle|.
\]
The segment sum is Minkowski addition. Also retain the cone generated by the vectors for DNN. Compose by adding \(s,L,Z\), taking the cone generated by their union, and setting
\[
\begin{aligned}
 P_X&=\operatorname{conv}\bigcup_i\big(P_i+q\sum_{i\to j}s_j\big),\qquad
 d_{ij}=-L_i(Z_j),\\
 b_X&=\sum_{i\ {\rm isolated}} b_i+\sum_{i\ {\rm nonisolated}}d_{ii}
       +\sum_{i\ne j}\Omega_G(i,j)d_{ij}.
\end{aligned}                                                       \tag{4}
\]
Maximize \(L_X(P_X)\) over states with \(b_X\le1\). For CP require nonnegative coordinates throughout, and for DNN require nonnegative pairings of distinct child cones at each composition. PSD needs neither restriction.

*Proof.* A target score vector in block \(i\) is translated by precisely the displayed external sum. Linear minima are unchanged on taking convex hulls. Independent choices of signs give \(d_{ij}=\sum_{a\in i,c\in j}|\langle u_a,u_c\rangle|\), proving the cost formula. Every feasible global Gram representation restricts to such states and every compatible assembly yields that Gram representation. Dimension \(n\) suffices for PSD and DNN, and \(n(n+1)/2\) for CP by eliminating dependent nonnegative rank-one summands in the symmetric matrix space. Keep relative positions in the common space. Independent rotations of children can change the result. Equations (4) recover the state of the actual union and hence are associative. \(\square\)

There is a smaller rule. If every isolated base index has a singleton child, put \(B_*=D_{(v_q(H_i))}+qA_G\). Then
\[
 \Theta_{\mathcal K}(M_X,\Omega_X)=\Theta_{\mathcal K}(B_*,\Omega_G)
                   \qquad(\mathcal K=\mathrm{CP},\mathrm{DNN}).     \tag{5}
\]
To see this, aggregate \(Y=U^\top ZU\). The cost is unchanged for nonnegative entries. For each source block sum the minima, upper bounding the sum by a common choice of target block \(j\) and target vertex. The vector on that target block has entries \(\sum_{a\in i}Z_{ab}\ge0\) of total \(Y_{ij}\). Its minimum internal score is at most \(v_jY_{ij}\). For the reverse bound lift \(Y_{ij}\) to \(Y_{ij}w_i w_j^\top\) using maximizing child probabilities. This preserves cone, cost and objective. Compare [Wave 2, §2.4](../astra_w2_1_master_dnn_signed_contrasts_allq/report.md) for DNN. Isolated indices can first be expanded into singleton slots with their actual internal edges and masks.

For signed PSD the same upper bound follows if every child has a probability \(p_j\) with \(M_j^\top p_j=v_j\mathbf1\), by averaging the target choice, since aggregation only decreases absolute cost. The lift gives the lower bound when \(M_jw_j=v_j\mathbf1\) for probabilities \(w_j\). Thus (5) holds under both equalizations. One may also use (5) for PSD when \(\Omega_G\succeq0\), by the rank-one theorem of Pillar 2 on both sides. In general (4) avoids a sign assumption. Even the universal scalar rule with isolates is false. An independent pair and an outward star with two leaves both have game value \(1/2\). On the pair \(M=\Omega=I\), the feasible \(J/2\) attains one and the diagonal bounds the objective by one. On the star \(\Omega=J\) gives \(1/2\). Substituting each into the unit separates the outputs.

### 2.3. Rooted cuts and the exact congestion law

Write \(c_w(r)=\min\{w(\partial S): r\in S,\ S\cap I(r)=\varnothing\}\). Call such sets feasible. For \(r\in V_i,\ a_j=w(V_j)\),
\[
                 c_w^X(r)=c^{H_i}_{w|_i}(r)+c_a^G(i).             \tag{6}
\]
For positive costs a least minimizer exists by submodularity of the boundary on the feasible interval. Remove points unreachable internally from the root, which cannot increase the boundary. Every touched exterior block now has a touched predecessor and can be filled without enlarging its expansion. The pins exclude blocks pointing back to \(i\). Omitted vertices there would cost strictly positive boundary. Thus the least minimizer is exactly the union of the least internal minimizer and the full external blocks of the least base minimizer. Independent minimization gives (6), extended to zero costs by continuity. This is [Pillar 4, §3.2](../astra_datg4_beyond_hamidoune_submodular_isoperimetry_allq/report.md#32-substitution-is-additive-for-rooted-minimum-cuts).

For \(C_r=B_{q-1}(r)\) write
\[
 \nu_r=\max\{\ell(V):\ell\ge0,\ \operatorname{supp}\ell\subseteq C_r,\quad
                   A^\top\ell\le\mathbf1\}.
\]
Use \(+\infty\) for an eligible sink. Each row misses \(r\). Its dual prices targets so each eligible row costs at least one. The integral transversal minimum is \(\tau_r\). Following successors in any transversal for \(q\) steps gives \(q\) distinct vertices by freeness, hence \(\tau_r\ge q\).

**Theorem 4.** Put \(S_i=B_{q-1}^{H_i}(r)\), \(S_j=V_j\) for other indices in \(B^G_{q-1}(i)\), and \(S_j=\varnothing\) elsewhere. For nonempty \(S_j\) set
\[
 \rho_j=\min_{p\in\Delta(S_j)}\max_{v\in V_j}p(I_{H_j}(v)).
\]
Set \(\rho_j=t_j=0\) for an empty slot. Then
\[
 \boxed{\ \nu_r^X=\max_{t\ge0}\{\textstyle\sum_j t_j:
        \sum_{k\to j}t_k+\rho_j t_j\le1\quad\forall j\}\ \le\nu_i^G. \ }   \tag{7}
\]
Indeed the \(S_j\) are exactly the eligible centers by projection, since leaving and returning within \(q-1\) steps is impossible. With total mass \(t_j\), the least possible peak internal load is \(\rho_j t_j\). The incoming base load is constant throughout the block. This proves necessity and sufficiency by independent local minimizers. Dropping the diagonal gives the upper bound, attained on independent children. The same proof works with any additional restrictions on eligible centers by intersecting the \(S_j\) with them.

For \(C_m[C_m]\), \(m=q+1\), the eligible blocks are \(0,\ldots,q-1\). Their congestions are \(1/q,1/m,\ldots,1/m\). Set \(b_1=1,\ b_{j+1}=1-b_j/m\). The optimum is \(\sum_{j=1}^q b_j<q\). Put \(t_i=b_{q-i}\) there and zero on the omitted block. Price the targets of block \(j=1,\ldots,q\) at \(b_j/m\) each. These feasible solutions have equal totals.

Say a **closed support** is a nonempty set \(R\) such that at each \(r\in R\) mass \(q\) can be packed on \(C_r\cap R\). The following rigidity uses the distinction between capacities of blocks and fibers.

**Corollary 4.1.** Over a sinkless \(q\)-free base with constant outdegree \(d>0\) and \(m=qd+1\), the substitution has a closed support exactly when the base does and each child has an internal sink.

*Proof.* Project any support to its indices, choosing a representative active root for each. Normalize the projected masses by \(q\) and take a stationary probability \(p\) of this stochastic matrix on its support. Writing \(L\) for the mass rows, \(p^\top L=q p^\top\) and \(LA\le J-I\) on active rows give \(M^\top p\le\mathbf1\). Equality follows by summation and constant degree, so \(p>0\) by the congruence. Thus every index is active, \(LA=J-I\) and \(L\) is invertible. From \(AL=\mathbf1 d\mathbf1^\top A^{-1}-I\) its nonnegative diagonal and row sum \(qd\) force \(AL=J-I\). Hence \(A\) also has constant column sum \(d\) and \(L\) has column sums \(q\). Each \(L_{ij}\le1\) since row \(j\) has an exit. For each \(j\) some \(i\ne j\) has \(L_{ij}>0\). That row already fills block \(j\) externally, so the selected internal centers in \(j\) must be sinks. Conversely choose one such sink per child and lift the base support to them. \(\square\)

### 2.4. Chains and first returns

We recall the orthogonal rule of [Pillar 1, Theorem 4.1](../astra_datg1_glmy_path_homology_and_directed_hodge_allq/report.md#4-an-orthogonal-substitution-theorem) to specify exactly which tensor product occurs. Let \(\Omega_p\) be the allowed walk chains whose alternating deletion is allowed, modulo adjacent repetitions, with \(\partial_0=0\). Set \(F_D(z)=\sum_{p\ge0}\dim\Omega_p z^p\). Give a word of \(r\) vertices degree \(r\) for tensor products. Write \(h_i=|V_i|\). In a singleton run of index \(i\) split off the neutral vector \(u_i=h_i^{-1}\sum_{v\in V_i}[v]\). The marked complex \(R_i\) has the augmentation kernel in degree one, \(\Omega_{r-1}(H_i)\) for \(r\ge2\), and zero otherwise.

Let \(K_{ij}\) consist of free words forming base walks between anchors \(i,j\), with deletion only of free letters, imposing zero forbidden-face coefficients. Use real chains. The first free deletion has sign \(+\), with augmentation from one letter whenever the empty word is allowed. The empty word in \(K_{ij}\) is allowed exactly for \(i\to j\). Write \(P_j,S_i\) for dropping respectively the left and right anchor, allowing the empty word. The squared norm of a neutral word is the product of the reciprocal block sizes along it. The ordinary word metric is used on marked runs. In vertex grading the isometric chain decomposition is
\[
 \widehat\Omega(X)\cong\widehat\Omega(G;h^{-1})\ \oplus
 \bigoplus_{s\ge1,\ i_1,\ldots,i_s}
 P_{i_1}\otimes R_{i_1}\otimes K_{i_1i_2}\otimes R_{i_2}
       \otimes\cdots\otimes R_{i_s}\otimes S_{i_s},                \tag{8}
\]
with a single \(R_i\) between \(P_i,S_i\) for one mark.

Indeed, split walks into maximal runs. A forbidden internal transition can only come from an internal deletion, since erasing a singleton between two equal indices would require a digon. A forbidden external transition comes from erasing a singleton by augmentation. Marked singletons vanish and neutral ones have augmentation one. The surviving marks and the unique illegal transition identify the gap uniquely, so its kernel equations are independent of the other factors. Legal faces have the tensor signs from the numbers of preceding letters. This proves (8), including the metric. In \(dd^*+d^*d\) mixed terms cancel. Spectra add on tensor factors with product multiplicities, then combine by multiset union. Writing the same letters for dimension series, \(P,S\) a row and a column, \(K\) a matrix and \(R\) diagonal, gives
\[
                 zF_X=zF_G+PR(I-KR)^{-1}S.
\]
The inverse is formal since each mark uses a letter. Replacing each factor by its homology computes the Betti series. There is no corresponding invariance of the *positive* cochain cone. Coning any internal directed cycle to an external successor expresses its positive arc circulation as a sum of triangle boundaries.

At \(g_0=q+1\), \(\mathcal R_r(g_0)\) has as faces the nonempty subwords of the interiors of \(g_0\)-returns through \(r\). This equals the directed-distance definition since expansion of a word by shortest paths must give a shortest return, with positions uniquely determined by distance from \(r\). With \(\mathcal L=\mathcal R_i^G(g_0)\) and \(r\in V_i\),
\[
 \mathcal R_r^X(g_0)=\mathcal R_r^{H_i}(g_0)\ \sqcup\ \mathcal L^{(h)},
 \qquad
 \widetilde\beta_k(\mathcal L^{(h)})=
 \sum_{\sigma\in\mathcal L}\prod_{j\in\sigma}(h_j-1)
      \widetilde\beta_{k-|\sigma|}(\operatorname{lk}_{\mathcal L}\sigma).   \tag{9}
\]
The sum applies to a nonempty base complex and includes its empty face. A facet link has one generator in degree \(-1\). Omit absent pieces and add ordinary Betti numbers on the disjoint union. A mixed return needs \(g_0\) external moves already. External faces independently color each index by one child vertex. Split each color space into a mass-one line and its augmentation kernel. A fixed set of kernel positions cannot be deleted, leaving the shifted augmented link differential on the rest. This proves (9), as in [Pillar 6, §9.3](../astra_datg6_first_return_cohomology_and_positive_cocycles_allq/report.md#93-cartesian-and-lexicographic-products). For a base cycle the external top rank is \(\prod_{j\ne i}(h_j-1)\). This contrasts with the single interval's \(\binom{d-1}{q}\) at \(n=qd+1\), computed by the deficit-word shelling in Pillar 1, Theorem 9.1. At later filtration levels one must allow mixed returns.

## 3. One prime obstruction, with the quantifiers fixed

**Theorem 5 (simultaneous reduction).** If weighted CH fails at this cutoff, minimize the order \(n\) globally among \(q\)-free failures, then **minimize** the number \(e\) of arcs at that order. Write \(D\) for this graph, \(N=M-J\). The following statements hold together on \(D\) and, with sides exchanged, on its reverse.

1. \(D\) is strong. Every strict witness has full support. Both open-neighborhood families are antichains. Every pair generates all of \(V\) under adjoining the interiors of walks of length at most \(q\) with both endpoints already present. In particular \(D\) is prime.
2. \(H=N^{-1}\ge0\) has strictly positive off-diagonal entries. For \(\lambda=\mathbf1^\top H\mathbf1\),
\[
 x=M^{-1}\mathbf1=H\mathbf1/(1+\lambda),\quad
 y=M^{-\top}\mathbf1=H^\top\mathbf1/(1+\lambda),\quad
 W=\mathbf1^\top x=\mathbf1^\top y=\lambda/(1+\lambda)<1 .
                                                                    \tag{10}
\]
Both vectors are strictly positive and \(v_q(D)=1/W\). For every arc \(i\to j\), \(qH_{ji}\ge1\). Both degree sequences are nonconstant.
3. For \(a=Ht>0,\ t\ge0\) and \(2\le |S|<n\),
\[
                a(S)+q\,a(\partial S)>a(V)+\min_{i\in S}t_i .       \tag{11}
\]
In particular \(x(S)+q x(\partial S)>1\), with equality at singletons. At **every** root \(r\), \(c_x(r)<x(O(r))\). The least minimizing sets have marked cycles with crossing sets. At each maximum coordinate of \(x\), \(\nu_r<q\le\tau_r\).
4. Write \(h_0=\operatorname{den}(W),\ \Delta=h_0(1-W)\), \(d=\delta^+\), \(s=\#\{i:d_i^+>d\}\). Then
\[
\begin{gathered}
 h_0\mid\gcd(h_R,h_L),\qquad h_R h_L/h_0\mid|\det M|,\qquad
 h_0>(e-n+1)\Delta,\\
 h_R\ge1+qd+q^{1+\lfloor(g-1)/s\rfloor},
\quad h_R\ge\sum_i\left[h_R\sum_{j<L}(-q)^j(A^j\mathbf1)_i\right]^+_{q^L}
             +[(h_R/h_0)\Delta]^+_{q^L}\quad(L\ge1).
\end{gathered}                                                       \tag{12}
\]
The bracket denotes a least positive residue. The corresponding bounds for \(h_L\) use indegrees. Also \(\Delta\equiv h_0(1-\sum_{j<L}(-q)^j\mathbf1^\top A^j\mathbf1)\bmod q^L\).
5. The analytic and packing restrictions in §§4–6 below all hold. In particular no successful single-root certificate of §6 exists at a maximum coordinate in either orientation, for **any** positive protection parameter.

*Proof.* Restrict a strict witness to its positive support or a terminal strong component. Either proper restriction would contradict minimum order. If \(Nz\ge0\) and \(z\) has a negative coordinate, start at a strict witness and move in direction \(z\) to the first zero coordinate. Strictness persists, a contradiction. Both signs of a null vector now show invertibility, and inverse columns give \(H\ge0\). The congruence \(\operatorname{adj}N\equiv(1-n)I+J\bmod q\) gives strict off-diagonal signs. Multiply out (10). Both normalized equalizers solve the game, so reversal is again a minimum-order failure.

If \(O(u)\subseteq O(v)\), inserting \(v\to u\) when absent is safe. A short path back would give a shorter closed walk by changing its first tail to \(v\). The enlarged graph is a failure of the same minimum order. At its positive equalizer the score at \(v\) exceeds the score at \(u\) by at least \(x_v+(q-1)x_u\), impossible. Reverse for columns. A proper nonsingleton walk-closed set contracts to a \(q\)-free existential quotient, since any short cycle using the contracted point lifts to a forbidden excursion. Both the quotient and the interior are smaller, contradicting §1.2. Identical exterior exits alone imply walk closure by replacing the initial tail of an excursion with its final vertex. This also proves primality.

Inside \(S\) each score is at least \(a(V)+\min_S t-q a(\partial S)\). Failure of (11) and the equality argument of §1.2 force every member to hit the whole boundary, impossible by walk closure. Each of the \(q\) balls \(B_0,\ldots,B_{q-1}\) avoids \(I(r)\), so \(x_r+q c_x(r)\le W<1=x_r+q x(O(r))\). In a least minimizing set \(K_r\) there must therefore be an internal successor. Mark all such arcs. Along a marked arc \(r\to s\), \(r\notin K_s\). If \(r\notin\partial K_s\), union and intersection are feasible for \(r,s\) respectively. Submodularity forces equality, hence \(K_s\subsetneq K_r\) by leastness. Following marks yields a cycle, with a crossing at each step leaving a smallest kernel on that cycle. At a maximum \(r\), prices \(q x_j/(1-x_r)\) off \(r\) cover the eligible rows and sum to \(q(W-x_r)/(1-x_r)<q\).

Deleting arc \(i\to j\) would preserve a nonnegative inverse if \(qH_{ji}<1\), by the rank-one update \(H+qH e_i e_j^\top H/(1-qH_{ji})\). Such an inverse gives a strict witness, contradicting arc minimality. Taking the trace of \(NH=I\) gives
\[
 \lambda=e-n+\operatorname{tr}H+\sum_{i\to j}(qH_{ji}-1)>e-n .
\]
Indeed a zero diagonal requires \(n\equiv2\bmod q\) and an arc equality requires \(n\equiv1\bmod q\), by the adjugate and determinant congruences. This gives the strict bound on \(h_0\). Constant degree \(d\) would give \(n\le qd\). Degree one contradicts girth, and \(d\ge2\) gives \(\lambda=n/(1+qd-n)\le n\le e-n\). The same trace argument works on the transpose.

For completeness the marked-order argument of [Pillar 3, Theorems 4–5](../astra_datg3_quiver_path_algebra_nullstellensatz_modq_allq/report.md#3-the-marked-cokernel-and-a-denominator-obstruction) maps \(\operatorname{coker} M^\top\) to \(\mathbb Q/\mathbb Z\) by \([u]\mapsto u^\top x\). The image has size \(h_R\) and the kernel meets the marked cyclic subgroup in size \(h_L/h_0\). The congruences follow by truncating the inverse geometric series. Sum the positive residues of the positive integers \(h_Rx_i,h_R(1-W)\) to get (12).

For the exponential bound set \(a=1+qd,\ c_i=d_i^+-d,\ z=\mathbf1-ax=qM^{-1}c\). At distance \(r\) to the excess set, \(h_R z_i\) is divisible by \(q^{r+1}\), hence vanishes at infinite distance. An excess vertex \(u\) has \(\sum_{i\in O(u)}z_i=c_u-1/q+a x_u/q>0\). Choose a positive successor and a shortest path from it to the excess set. Iterating gives a cycle of at most \(s\) such segments. One has length at least \(\lceil g/s\rceil\), and its first successor has \(h_R-a h_R x_i\ge q^{\lceil g/s\rceil}\). This proves (12). \(\square\)

**Scope of the reduction.** The proof combines [Pillar 1, §10.1](../astra_datg1_glmy_path_homology_and_directed_hodge_allq/report.md#101-what-a-counterexample-would-have-to-do), Pillar 3 and [Pillar 4, §§8–9](../astra_datg4_beyond_hamidoune_submodular_isoperimetry_allq/report.md#9-the-exact-residual-obstruction). Order minimality alone gives (11). Arc saturation can be imposed on a supergraph of the same order, with its own equalizers. We do not impose it on the arc-minimal graph. An induced-minimal failure inside an arbitrary input gives the inverse and antichains, but global quotient induction requires the global minimum. A tight graph with a comparable pair admits a proper induced failure by inserting the safe comparison arc and applying §1.2 or strictification as in Pillar 4, Theorem 14. Repeating the induced descent preserves every original incomparability requirement. Arc pruning at the global minimum is a different operation.

For every failing probability \(w\) some source \(i\) has \(d_i^+-q\sum_j w_j\dim\Omega_2(i,j)<2\) by Pillar 1, Theorem 6.1. The enlarged boundary image must contain a nonzero nonnegative circulation, with projection norm squared at least \(q+1\), as explained in §6. If \(n\le qd\) and \(d\ge2\), then \(\beta_{q-1}\le(d-2)(d-1)^{q-1}\) at each root, by the product of the reduced rank sizes in Pillar 1, §9.3. Order-minimal weighted failure alone does not give that premise.

## 4. Fusion A. Two walks, one coupling and a cut budget

### 4.1. Which law is stationary?

Assume first only strong connectivity and a positive pair \(Mx=M^\top y=\mathbf1\). Put \(W=\sum x=\sum y\),
\[
 K_+=M D_x,\quad K_-=M^\top D_y,\quad F=D_y M D_x,\qquad
 C=D_{\sqrt y}M D_{\sqrt x},\quad a=\sqrt{x/W},\quad b=\sqrt{y/W}.
\]
Both walks are stochastic. The row and column sums of \(F\) are \(y,x\). In particular \(y^\top K_+=x^\top,\ x^\top K_-=y^\top\). The two alternating products have invariant probabilities \(y/W,x/W\), respectively. Each single walk has its own stationary law. For instance, with \(Z=I-K_+\), the forward law is
\[
                 \pi_i^+=\det Z_{\widehat i,\widehat i}/
                           \sum_j\det Z_{\widehat j,\widehat j}.     \tag{13}
\]
Indeed irreducibility makes the right nullspace the constants and the left nullspace the stationary line. Rank \(n-1\) makes the adjugate a nonzero multiple of \(\mathbf1(\pi^+)^\top\). For \(n>1\) the embedded jump chain has invariant masses proportional to \(\pi_i^+(1-x_i)\) by subtracting holds. In particular \(y/W\) is stationary for \(K_+\) exactly when \(x=y\).

**An all-cutoff counterexample to both proposed shortcuts.** Use an independent blowup of \(C_{q+1}\) with successive sizes \(2,3,1,\ldots,1\), indexed from zero. Within-cell values \(u_i=x_v,\ v_i=y_v\) satisfy
\[
 u_i=(1-u_{i-1})/(q n_i),\qquad v_i=(1-v_{i+1})/(q n_i).
\]
A full circuit is a strict contraction mapping \([0,1]\) to its interior. Put \(p=(-1/q)^{q-1},\ D=(q+1)(6q^2-p),\ s=1/(q+1)\). Solving the two exceptional recurrences gives
\[
 D(u_0,u_1,v_0,v_1)=
 (3q^2+(2q-1)p,\ 2q^2+q-p,\ 3q^2+2q-p,\ 2q^2+(q-1)p).
\]
The remaining terms forward from \(u_1\), backward from \(v_0\), are \(s+(-1/q)^j(u_1-s)\) and \(s+(-1/q)^j(v_0-s)\) for \(1\le j\le q-1\). Product stationarity would require constant jump currents \(n_i u_i v_i(1-u_i)\). The difference of the first two is
\[
 \frac{1-u_0}{q}\,[2q u_0v_0-(1-u_1)v_1],\qquad
 [\,\cdots\,]=\frac{q}{D^2}
 \big[6q^4+4q^3+2q^2+p(6q^3+q-1)-(3q-1)p^2\big]>0
\]
using \(|p|<1\). No two-step return uses arcs. Summing the squared holds with multiplicities, using \(\sum_{j=1}^{q-1}(-1/q)^j=-(1-p)/(q+1)\) and \(\sum_{j=1}^{q-1}q^{-2j}=(1-p^2)/(q^2-1)\), gives
\[
 \operatorname{tr}K_+^2-\operatorname{tr}K_-^2
   =\frac{2q^2(1-p^2)}{(6q^2-p)^2(q^2-1)}>0 .
\]
So even the spectra differ. This is a positive-pair example with slack by (2) and positive-law rigidity, and refutes an inference from the two equalizer equations. It makes no assumption that a minimal failure exists.

### 4.2. Stationary and bilateral energies

Jensen gives a contraction \(K_+:L^2(x)\to L^2(y)\) with adjoint \(K_-\), represented in orthonormal coordinates by \(C\). Thus \(Ca=b,\ C^\top b=a\), and \(K_+K_-\) is similar to \(CC^\top\). Write \(C_0=C-ba^\top\) and let \(T_\pm\) be the nonconstant blocks of the two walks in their **own stationary metrics**. Write \(z_+=x,\ z_-=y\). Binary adjacency and short-return exclusion give
\[
\begin{aligned}
 U:=\|C_0\|_F^2&=qW-1-(q-1)x^\top y,\\
 U_\pm:=\|T_\pm\|_{\rm HS}^2&=qW-1-(q-1)\|z_\pm\|_2^2,\qquad
 \operatorname{tr}T_\pm^j=\sum_i(z_\pm)_i^j-1\quad(1\le j\le q),\\
 2U-U_+-U_-&=(q-1)\|x-y\|_2^2 .
\end{aligned}                                                       \tag{14}
\]
For the first identity use \(M_{ij}^2=q M_{ij}-(q-1)[i=j]\). For the single-walk identity multiply \(K_{ij}^2=q(z_\pm)_jK_{ij}-(q-1)[i=j]\, (z_\pm)_i^2\) by \(\pi_i^\pm/\pi_j^\pm\) and sum. Only all-hold words contribute to the short traces. This recovers [Pillar 2, Lemma 4 and Theorem 13](../astra_datg2_nonnormal_operator_resolvent_lovasz_allq/report.md#8-a-two-sided-singular-value-obstruction) with \(E=0\). If \(h=\operatorname{lcm}(h_R,h_L)\), then \(h(x-y)\) is entrywise zero modulo \(q\) and sums to zero. For unequal marginals the last line is at least \(2(q-1)q^2/h^2\). Irregularity alone does not assert unequal marginals.

To retain non-normality explicitly, let \(f=\sum_{j\ge2}a_j z^j\) be real analytic by this power series on a disk of radius greater than one, \(f(1)=1,\ f(t)\le t^2\) on \([0,1]\), \(a_j\le0\) for \(j>q\). In either orientation set
\[
 B_f=\sum_i(z_i^2-f(z_i)),\quad
 C_f=\sum_{j>q}(-a_j)(\operatorname{tr}K^j-\sum_i z_i^j),\quad
 \eta=\|T\|_{\rm HS}^2-\sum_{\mu\in\sigma(T)}|\mu|^2 .
\]
They are nonnegative by the hypotheses, the all-hold contribution and unitary Schur triangularization. Substitution of the traces into (14) gives in **each** orientation
\[
 q(W-1)=\eta+(q-1)(B_f+C_f)+
       \sum_{\mu\in\sigma(T)}\big(|\mu|^2+(q-1)\operatorname{Re}f(\mu)\big)
       = U-(q-1)(1-x^\top y).                                      \tag{15}
\]
The last equality couples both signed spectral sums to one singular budget, including the favorable Schur defect. A failure requires both sums including remainders to be negative for every admissible \(f\). For \(f=z^q,\ q>2\) both spectra must leave the disk of radius \((q-1)^{-1/(q-2)}\). At \(q=2\) the summand for \(z^2\) is nonnegative.

### 4.3. Cut identities including the incoming drift

Remove the diagonal of \(F\) to form \(J^\circ_{ij}=q y_i A_{ij}x_j\). The two margins are \(s_i=y_i(1-x_i),\ t_i=x_i(1-y_i)\), of total \(T=W-x^\top y\). For every rooted feasible \(S\ni r\),
\[
 t(\partial S)=(y-x)(S)+t_r+
                 J^\circ(S^c,\Gamma S\setminus\{r\}).              \tag{16}
\]
Indeed \(t(\Gamma S)=s(S)+J^\circ(S^c,\Gamma S)\), and all open arrivals to \(r\) come from \(S^c\). In particular at a minimizing \(S\), \(c_x(r)\) is the right side plus \(\sum_{j\in\partial S}x_jy_j\). Telescoping (16) on the \(q\) balls gives
\[
 T=(q+1)t_r+\sum_{j<q}(y-x)(B_j)+
    \sum_{j<q}J^\circ(B_j^c,B_{j+1}\setminus\{r\})+t(V\setminus B_q).
                                                                    \tag{17}
\]
Each arc counted, with multiplicity, in the double sum costs at least \(q/(h_Rh_L)\). Replacing the sum by this price times its arc count gives an all-\(q\) closure if the resulting right side plus \(x^\top y\) reaches one. Indeed \(W\ge1\) and \(y/W\) is then a dual. Reverse (17) with \(x,y\) exchanged. Dropping the drift as if the marginals agreed is unjustified.

### 4.4. A determinant and inverse bound on all remaining singular directions

**Theorem 6 (rooted compression).** Let \(d=n-1\), \(n>2\), and write \(P=\det(M)^2\prod_i x_i y_i\). For a proper rooted feasible set \(S\) put \(Y=y(S),\ X=x(\Gamma S),\ t=x_r,\ h=y_r\). Then
\[
 X\ge Y+t(1-h),\qquad
 L_S=\frac{th^2+(Y-th)^2/(X-t)-Y^2/W}{Y(1-Y/W)}
        \ \le\ \|C_0\|_{\rm op}^2 .
\]
In particular one can use \(X=x(S)+c_x(r)\) at a rooted minimizer. Define
\[
 \mathcal D(L,P)=
 \begin{cases}
 dP^{1/d},&L^d\le P,\\
 L+(d-1)(P/L)^{1/(d-1)},&L^d>P .
 \end{cases}
\]
Then
\[
 U\ge \mathcal D(L_S,P),\qquad
 P\ge (h_R h_L/h_0)^2\prod_i x_i y_i .                              \tag{18}
\]
Both bounds are valid on every strong positive pair. Reaching \((q-1)(1-x^\top y)\) in the first bound excludes failure by (15). The smaller marked product may replace \(P\), by monotonicity.

*Proof.* The mass sent by \(S\) is \(Y\) and is confined to \(\Gamma S\). Exactly \(th\) goes to \(r\), so \(X-t\ge Y-th\). The centered row contrast \(D_{\sqrt y}(\mathbf1_S-Y\mathbf1/W)\) has squared norm \(Y(1-Y/W)\). Its squared image under \(C^\top\) is
\[
                 \sum_j F(S,j)^2/x_j-Y^2/W .
\]
Separate \(r\), the other vertices of \(\Gamma S\), and its complement. Weighted Cauchy gives the claimed bound. The \(d\) squared singular values off constants have product \(P\), since the deleted singular value is one. If the largest is \(u\), AM–GM on the rest gives \(u+(d-1)(P/u)^{1/(d-1)}\), increasing for \(u\ge P^{1/d}\). Use \(u\ge L_S\) and (12). \(\square\)

**Several cuts without double counting.** Choose \(k<d\) independent centered indicator functions \(f_i\) in \(L^2(y)\), for example from a strict chain of rooted feasible sets. Form
\[
 R_{ij}=f_i^\top D_y f_j,\quad
 S_{ij}=f_i^\top F D_x^{-1} F^\top f_j,\qquad
 t_*=\operatorname{tr}(R^{-1}S),\quad p_*=\det S/\det R.
\]
Then \(U\ge t_*+(d-k)(P/p_*)^{1/(d-k)}\). In an orthonormal basis starting with the contrast space, the leading block of \(CC^\top|_{b^\perp}\) has trace \(t_*\) and determinant \(p_*\). Its Schur complement has determinant \(P/p_*\) and is bounded above by the trailing block. This proves the claim by AM–GM. All inputs are rational. Comparisons with a positive radical term use integer powering after checking the sign of the difference.

**An additional floor specific to the minimum.** Let \(\delta=1-W>0\) in Theorem 5. Rank-one inversion gives the second coupling
\[
 G=\delta H=\delta M^{-1}+xy^\top,\qquad
 Z=D_x^{-1}G,\qquad K_+Z=\delta I+\mathbf1 y^\top,\quad
 ZK_+=\delta I+\mathbf1 x^\top .
\]
The coupling \(G\) has row sums \(x\) and column sums \(y\). In centered coordinates \(Z\) acts as \(\delta C^{-1}\) between the complementary spaces. This inverse channel appears in [Turn 11, §1](../dag_turn11_trackB.md) and [DATG v12, §II](../astra_datg_v12_vision/report.md). To quantify its contraction, put
\[
 \ell_{ij}=\max\{[i\ne j]/|\det M|,\ [j\to i]\delta/q\},\qquad
 \alpha=W\min_{i,k}\frac{\sum_j\ell_{ij}\ell_{kj}/y_j}{x_i x_k},
 \qquad f_*=\frac{\delta^2}{1-\alpha}.
\]
The adjugate and arc floors give \(G_{ij}\ge\ell_{ij}\), since \(\det N=\delta\det M\). Each pair of rows has a common positive column in this lower bound. The stochastic positive semidefinite operator \(D_x^{-1}GD_y^{-1}G^\top\) in \(L^2(x)\) dominates \(\alpha\mathbf1 x^\top/W\) entrywise. Hence \(0<\alpha<1\), the strict upper bound following from invertibility. Subtracting this rank-one term and dividing by \(1-\alpha\) leaves a stochastic matrix. Thus every nonconstant eigenvalue is at most \(1-\alpha\). By the inverse identity every squared singular value of \(C_0\) off constants is at least \(f_*\). Consequently the minimum must satisfy
\[
 \boxed{\quad
 \max\{\mathcal D(L_S,P),\ \max(L_S,f_*)+(d-1)f_*,\quad
             t_*+(d-k)\max(f_*,(P/p_*)^{1/(d-k)})\}
      \le U < (q-1)(1-x^\top y).\quad}                              \tag{19}
\]
The last floor on the trailing block uses its own Rayleigh bound. This is one joint restriction, including the singular contribution of the directions left out by the chosen cuts. It strengthens a mere largest-singular-value test whenever there are remaining directions. It does not guarantee the required lower bound for every graph.

**A limit on short-walk projection.** In a saturated graph every missing nonloop arc \(j\to i\) has a path \(i\leadsto j\) of length at most \(q-1\). Thus \(R=(J-M^\top/q)D_y\) is admissible in [Pillar 2, (34)](../astra_datg2_nonnormal_operator_resolvent_lovasz_allq/report.md#8-a-two-sided-singular-value-obstruction). Its centered scaled block is exactly \(-C_0^\top/q\). The projection inequality then holds with equality irrespective of the sign of \(W-1\). Optimizing that projection alone merely recovers the available energy on this class.

## 5. Fusion B. What is actually being packed?

For the hierarchy assume no sinks. A sink itself is a unit dual. In the notation below \(q\) tails means \(q\) distinct tails, and a good window is a walk of \(q-1\) steps whose \(q\) open rows are disjoint. Define the following predicates.

| Symbol | Predicate |
|---|---|
| \(C\) | Strictly positive cochain annihilating the enlarged boundary of Pillar 1 |
| \(H\) | \(\sum_{\ell=1}^{q-1}h_\ell/d^\ell<1\), \(h_\ell=\sum_{i\to j}(A^{\ell+1})_{ij}\), \(d=\delta^+\) |
| \(W_0,W_\infty\) | A good window from each root, respectively an infinite walk with every window good |
| \(T\) | At each root the maximal incoming traces have bipartite intersection graph or admit nested elimination |
| \(I_b,E\) | At each root \(q\) disjoint rows in its ball \(C_r\), respectively anywhere missing \(r\) |
| \(B,B_R\) | \(\nu_r\ge q\) at all roots, respectively on a closed support as in Corollary 4.1 |
| \(U_R\) | The closed-support condition allowing any centers in the support whose rows miss the root |
| \(T_+\) | Positive root transport of Pillar 2, Theorem 3 |

Here \(H\) concerns the positive internal degrees of \(HH^1\) of the path algebra truncated at length \(q+1\). A derivation normalized to vanish on vertex idempotents sends an arrow independently to parallel paths of positive length. This respects the truncation. Inner derivations preserving normalization come from the vertex diagonal since no positive loop survives, so they affect only degree zero. Thus \(h_\ell\) counts exactly these bypasses, as in [Pillar 3, §4.2](../astra_datg3_quiver_path_algebra_nullstellensatz_modq_allq/report.md#42-bypasses-and-first-hochschild-cohomology).

### 5.1. Implications and their proofs

The following diagram lists proved implications. Strictness and incomparable branches are specified in §7. A missing arrow by itself makes no assertion.
\[
\begin{array}{c}
 C\Rightarrow W_\infty,\quad C\Rightarrow W_0,\quad H\Rightarrow W_0,\\
 W_0\Rightarrow I_b\Leftarrow T,\qquad
 I_b\Rightarrow E\Rightarrow U_R,\qquad
 I_b\Rightarrow B\Rightarrow B_R\Rightarrow U_R,\qquad
 W_\infty\Rightarrow B_R.
\end{array}                                                        \tag{20}
\]

* The enlarged boundary \(D_2\) includes GLMY two-boundaries and path-minus-shortcut chains through length \(q\). A positive annihilator makes each shortcut the sum of the path lengths. Always take a largest outgoing arc. Any common head within a window gives a bypass whose shortcut would exceed the first choice, impossible. This works indefinitely. By separation, failure of \(C\) puts a nonzero nonnegative circulation in \(\operatorname{im}D_2\). Decompose it as a positive sum of simple cycle vectors. Each has length at least \(q+1\), hence for that circulation \(z\), \(\sqrt{q+1}\|z\|_2\le\langle\mathbf1,z\rangle\). Projection gives \(\|\operatorname{proj}_{\operatorname{im}D_2}\mathbf1\|^2\ge q+1\). This contains the projection criterion and, by the smallest positive eigenvalue bound, the upper Hodge criterion of [Pillar 1, Theorem 7.1](../astra_datg1_glmy_path_homology_and_directed_hodge_allq/report.md#7-the-harmonic-cone-and-a-spectral-sufficient-condition).
* A forbidden subword of length \(\ell\) in arcs has endpoints sharing a head. Adjoin the final arrow to obtain a bypass. A random uniformly outgoing walk of \(q-1\) steps visits its specified starting vertex at most once. Conditional on that visit with enough time left, a specified prefix costs at most \(d^{-\ell}\). The union bound proves \(H\Rightarrow W_0\). In the monomial quotient killing just those subwords, the degree-\((q-1)\) test is \(W_0\). Infinite dimension is \(W_\infty\) because the graph of legal last \(q-1\) letters is finite. A periodic surviving walk supplies a window at each vertex of its period, with centers there. This proves the periodic arrow and includes the sufficient Golod–Shafarevich test of [Pillar 3, Theorem 9](../astra_datg3_quiver_path_algebra_nullstellensatz_modq_allq/report.md#52-which-paths-give-the-exterior-products).
* The maximal traces are the distinct inclusion-maximal \(I(y)\cap C_r\). If two-colored with intersecting pairs in different colors, each color extends by singletons to a partition. Each center is an edge between its two cells. A matching is a row packing, and a vertex cover gives a trace cover by replacing artificial cells with actual traces covering the point. Bipartite matching duality and \(\tau_r\ge q\) prove \(T\Rightarrow I_b\) in this case. For nested elimination take the first uncovered center and a containing trace with largest remaining suffix. Every later center sharing a target is covered by this choice. Iterate to obtain equal packing and cover sizes. These are [Pillar 4, Theorems 4–5](../astra_datg4_beyond_hamidoune_submodular_isoperimetry_allq/report.md#4-packing-outgoing-rows-in-balls).
* A window is in the ball and misses its root by girth. Exterior multiplication \(e_r\wedge\bigwedge_{i\in S}\bigwedge_{j\in O(i)}e_j\ne0\) over any field says exactly that the rows are disjoint and miss \(r\). All other arrows follow by relaxing integrality, eligibility or support. For \(E\) the positive equality classification is \(I(qd+1,d)\) with constant law, by [Pillar 3, Theorem 7](../astra_datg3_quiver_path_algebra_nullstellensatz_modq_allq/report.md#51-an-unordered-criterion-with-rigid-equality). We do not extend that classification to arbitrary fractions.

The basic common LP is \(qP A\le J-I\) with stochastic rows supported on a nonempty active set, the identity restricted to those source rows. The values \(qP_{ri}\) are center masses. The inequality at column \(r\) automatically excludes its predecessors. Hence this LP is exactly \(U_R\), with additional zero restrictions giving \(B_R\). For any allowed center set \(S_r\) the single-row dual says
\[
   q\min_{i\in S_r} w(O(i))\le w(V)-w_r\qquad\text{for every }w\ge0.
\]
Indeed the convex hull of the permitted load vectors plus the nonnegative orthant contains the target capacity vector exactly when no nonnegative separating price exists. Taking a stationary law of \(P\) gives the game dual. Compare [Pillar 6, Theorem 5.1](../astra_datg6_first_return_cohomology_and_positive_cocycles_allq/report.md#52-rigidity-at-equality-despite-independent-randomization) for unrestricted rows.

### 5.2. Where the operator tests enter

For \(T_+\), each ordered pair admits a doubly stochastic intertwiner of \(A,A^\top\) with a prescribed unit entry carrying one root to the other. By [Pillar 2, Theorem 3](../astra_datg2_nonnormal_operator_resolvent_lovasz_allq/report.md#2-positive-intertwiners-and-growth-at-every-root) each rooted counting cut is at least \(d\), and the graph is doubly regular. The degree assertion follows already by applying the intertwiners to \(A\mathbf1,A^\top\mathbf1\). The cut assertion gives \(n\ge1+qd\) by shells, so uniform rows are a dual. This is a different way to generate a local probability. The square in (7) has \(T_+\) by rotations and fails \(B_R\).

For \(H_\Omega\) the graph of off-diagonal entries priced one, Pillar 2, Theorem 8 gives
\[
 v(M)\le\Theta_{\rm CP}\le\Theta_{\rm DNN}\le\Theta_{\rm PSD}
       \le v(M)\vartheta(H_\Omega).
\]
Consequently the upper test \(v\vartheta\le1\) implies the three conic tests in reverse order, each implying a game dual. The lower inequality follows by a maximizing rank-one square. For \(\Omega=J\) a minimizing probability \(p\) gives \(F_M(Z)\le\mathbf1^\top Z M^\top p\le v\sum|Z_{ij}|\), proving exact equality for all cones. Thus strict graph-class improvement over **every** mask specialization would be logically impossible. Theorem 8 is a family of bounds, not a proposed equivalence between the cones and local packing.

## 6. A movable diagonal and an exact substitution rule

### 6.1. The unified closure

**Theorem 7 (diagonal allocation).** Partition the vertices into cells \(V_i\). On each active cell take a probability \(u_i\) supported there. Its internal cost can be certified by any preceding method. Define
\[
 B_{ij}=\max_{v\in V_j}(u_i^\top M)_v .
\]
Cross entries use actual incoming probabilities, even for partial joins. On a nonempty set \(R\) of active cells take a stochastic matrix \(P\) on \(R\), extended by zero to inactive target columns. For \(0<\epsilon\le1\), suppose
\[
                 PB+\epsilon(I-P)\le \beta J                     \tag{21}
\]
on active rows and all columns. In products \(B\) only needs active rows. Then \(v_q(D)\le\beta\). For any stationary probability \(\pi\) on \(R\), the law \(\sum_i\pi_i u_i\) proves this bound. One may replace the left side by the sharper target-by-target quantities
\[
  \max_{v\in V_j}\sum_i P_{ri}(u_i^\top M)_v
                    +\epsilon([r=j]-P_{rj}).
\]
At unit level, success for one \(\epsilon\) implies success for every smaller positive parameter, with the same cell laws and a changed selector.

*Proof.* Multiply the inequalities for each target by \(\pi_r\) and sum. The last term cancels by stationarity. For \(0<\epsilon'\le\epsilon\) set \(s=\epsilon'/\epsilon\) and
\[
      L=s(I-(1-s)P)^{-1},\qquad P'=LP .
\]
Act on the active square here. The geometric series shows \(L\) stochastic and \(L(I-P)=s(I-P')\). Left multiplication by \(L\) proves (21) at \(\epsilon'\). The proof applies to the target-by-target version before the maxima. \(\square\)

Singleton cells at \(\epsilon=1,\beta=1\) give exactly \(U_R\). A root at \(\epsilon<1\) may use a row entering that root, while paying \((1-\epsilon)P_{rj}\) at each selected center. For complete joins with optimal child laws, \(B=D_v+qA_G\). A singleton quotient with a dual supplied by \(T_+\) or a conic upper bound is a terminal case. More generally one may recursively assemble disjoint certified cells and check only (21) on their actual cross loads. The criterion permits an arbitrary whole-graph dual if one deliberately uses the whole graph as a cell. The strict separation below uses **only singleton cells** with a prescribed nonzero parameter and an explicit matrix. It does not rely on that unrestricted terminal case.

**Return-complex input.** Any \(q+1\) vertices forming a return facet with its root induce a directed cycle, since a chord shortens it. They supply \(u_i\) uniform, \(B_{ii}=1\), and
\[
 B_{ij}=\frac q{q+1}\max_{v\in V_j}|I(v)\cap V_i|\quad(i\ne j).
\]
Thus disjoint first-return facets can be mixed with exterior or transport cells using their actual head counts. The same formula works when a facet cycle bounds a sum of GLMY triangles and no positive closed cochain exists. In the prime construction below the internal facets give a cycle of cells, and (21) has a second proof using one center per cell in \(q\) consecutive positions. This use of independent local laws and partial joins differs from requiring every root to carry its own disjoint window.

**Rigidity for singleton cells.** Suppose \(\beta=1,\ Mw\ge w(V)\mathbf1,\ w>0\). Then all cells are active, \(p=\pi>0\), and
\[
       P(M-\epsilon I)=J-\epsilon I,\qquad
       M\mathbf1=n\mathbf1,\qquad w\text{ is constant}              \tag{22}
\]
for \(n>1\). Indeed pairing first forces \(M^\top p=\mathbf1\) and then full support by congruence. The nonnegative matrix slack has zero \(p\)-average in every column, hence vanishes. The right side is invertible, so \(P\) is invertible. Apply the equality to \(\mathbf1\) and use \(P\mathbf1=\mathbf1\). The conclusion for \(w\) follows by invertibility of \(M\). Conversely when \(M\mathbf1=n\mathbf1\) and \(M^\top p=\mathbf1,\ p>0\), every sufficiently small positive \(\epsilon\) works. Indeed \((J-\epsilon I)(M-\epsilon I)^{-1}\) has row sum one and tends to \(\mathbf1 p^\top>0\). At \(\epsilon=1\) the stronger \(PA=(J-I)/q\) gives the fractional rigidity of Pillar 4 and requires invertible \(A\).

This explains why the interpolation includes all root-transport graphs even with singleton cells. At slack \(v<1\), constant selector rows equal to a minimizing probability work for \(0<\epsilon\le1-v\). At transport equality (22) applies with uniform \(p\). Letting the protection shrink arbitrarily at slack therefore has limited content. A fixed parameter and explicit witnesses matter.

### 6.2. Profiles and the single-root version

For \(0<\epsilon\le1\) and any nonnegative vector of column charges \(b\), define
\[
 \psi_D(t;b)=\min_{\substack{u\ge0\\\mathbf1^\top u=t}}
             \max_j\{((M-\epsilon I)^\top u)_j+b_j\}\quad(t\ge0).
\]
This is a convex piecewise-linear function of \(t,b\) by the finite LP epigraph. For complete substitution the exact action is
\[
 \psi_X(t;b)=\min_{t_i\ge0,\ \sum t_i=t}
          \max_j\{\psi_{H_j}(t_j;b|_j)+q\sum_{i\to j}t_i\}.          \tag{23}
\]
Indeed the cross load on each column in block \(j\) is fixed by the masses. The internal minima can all be attained together. At \(b=0,\epsilon=1\) this recovers the congestion calculation with unrestricted centers. Zero restrictions on centers simply restrict the internal optimizations. For partial joins the right side remains an upper bound on using the completion.

A singleton source row \(r\) in (21) at level one with all centers allowed is exactly \(\psi_D(1;\epsilon e_r)\le1\). Its equivalent price condition is
\[
 \min_i\big((1-\epsilon)w_i+q w(O(i))\big)
                  \le w(V)-\epsilon w_r\quad\text{for all }w\ge0. \tag{24}
\]
This follows by the same upward-closed separation as in §5. At \(\epsilon=1\) the inequality includes prices concentrated at \(r\), which enforce avoidance.

**Theorem 8 (one root suffices on a positive pair).** If \(Mx=M^\top y=\mathbf1\), \(x,y>0\), it suffices for weighted CH that a single row \(r\in\arg\max x\) pass (24), or the corresponding reverse row at a maximum of \(y\). More precisely, any probability \(u\) satisfying that row obeys
\[
                   W\ge 1+\epsilon(x_r-u^\top x).                 \tag{25}
\]
Indeed pair \(u^\top(M-\epsilon I)+\epsilon e_r^\top\le\mathbf1^\top\) with \(x\). Thus \(W\ge1\) and \(y/W\) is a dual, with the roles exchanged in reverse. For a general graph the test can be applied on a least-order failure as in Theorem 5, rather than assuming a positive equalizer on the entire input.

There is a more local combination with the cut test. For **any** nonempty \(S\), on a positive pair the exact best upper bound obtainable by a row supported in \(S\) is
\[
 \max_{w\in\Delta}\left(\epsilon w_r+\min_{i\in S}
                \{(1-\epsilon)w_i+q w(O(i))\}\right).
\]
This is minimax, with the corresponding primal minimum over \(u\in\Delta(S)\). For \(S\) a rooted minimizing set in §4.3, columns outside \(\Gamma S\) can be omitted in the primal since their load is zero. In particular at every maximum-coordinate root of the relevant equalizer on the minimum obstruction, every such restricted test fails, and its singular cost is simultaneously subject to (19).

## 7. Strictness, with witnesses

### 7.1. A prime obstruction to all the direct packing tests

**Theorem 9.** For every \(q\ge5\) there is a strong prime \(q\)-free graph with both degree sequences irregular on which (21) holds with singleton cells and
\(\epsilon=(q-1)/(4(q+1)^2)\), yet \(U_R\) and \(T_+\) both fail. There is also a prime graph with these separations and \(v\vartheta(H_\Omega)>1\).

*Construction.* Put \(m=q+1,\ n=m^2\), start with \(D_0=C_m[C_m]\) on \((i,k)\in\mathbb Z_m^2\) and delete just
\[
                         (i,1)\longrightarrow(i+1,0)
                         \qquad(i\in\mathbb Z_m).
\]
Call the result \(D\). The internal cycles remain and each forward join remains nonempty, so it is strong. Equation (1) and deletion give freeness. The changed degrees exclude \(T_+\). Each block cycle is coned to vertex 2 of the next block. This kills \(C\) directly.

To check primality, the intersection of a module with a block is a module in its directed cycle, hence empty, a singleton or the entire block. Indeed a predecessor across a cut of a directed cycle distinguishes one member of any proper nonsingleton. If a module contains vertices in distinct blocks \(i,j\), at least \(m-2\) vertices of block \(i+1\) distinguish them, since one chosen tail sends to at least \(m-1\) there and the other to at most one. These distinguishing vertices must belong to the module. The entire block follows and the same argument propagates around the cycle. A single block itself is distinguished by the omitted arc. This proves primality.

*Exact obstruction even with unrestricted centers.* Rotate an excluded root of local coordinate different from zero into block 0. No center in block \(q\) can be used. Price \((1,2)\) at one, all of block 2 at \(1/m\) per vertex, \((3,2)\) at \(1-1/m\), and \((j,2)\) at one for \(4\le j\le q\), leaving the other prices zero. The total is \(q-1/m\). Block 0 reaches \((1,2)\). In block 1, tail 1 has that internal head, and every other tail hits all of block 2. Each block-2 tail gets \(1/m\) internally and the remainder in block 3. All later eligible tails get one from the next block. Thus even without a ball restriction the mass cannot be \(q\). Any closed support could only use local-zero vertices. Consecutive such rows meet at local 1 in the later block. Summing the consecutive capacity inequalities bounds their total by \(m/2<q\). This excludes \(U_R\), hence all its antecedents in (20). In particular it excludes the periodic alternative of Pillar 3 as well as every rooted integral choice.

*Explicit selector.* Write \(V=(1-\epsilon)I+q A_{D_0}\), and use
\[
                       P=J/(n-\epsilon)-\epsilon V^{-1}.
\]
On block constants \(V\) acts as \((q+1-\epsilon)I+qm S\) for a cyclic permutation \(S\). On block mean-zero vectors it acts as \((1-\epsilon)I+q S'\) for the internal permutations. The reverse triangle inequality in the sup norm bounds the two inverse norms. The averaging projection has norm one and its complement at most two, so
\[
 \|V^{-1}\|_\infty
 \le (qm-q-1+\epsilon)^{-1}+2/(q-1+\epsilon)<3/(q-1).
\]
Thus \(P>0\). Both row and column sums of \(V\) are \(n-\epsilon\), so \(P\mathbf1=\mathbf1\) and \(PV=J-\epsilon I\). Deletion only reduces the left side, proving (21). There is a separate first-return proof. Use the \(m\) uniform internal facet laws in §6. Their matrix \(B\) is \(I+qA_{C_m}\) since every join has some full column. Selecting the \(q\) consecutive base tails starting at each root, uniformly, gives (21) at \(\epsilon=1\) on these cells. Neither argument requires the deleted graph to be a complete substitution.

*Exact threshold information on the strong family.* All blocks have the same coordinate profile \(x_{i,k}=u_k\). Set \(a=-1/q\) and use least nonnegative exponents modulo \(m\) in
\[
 t_k=\frac{a^{(k-2)\bmod m}}{1-a^m},\quad c=1-t_0,\qquad
 u_0=\frac1{m^2c+q^2/m},\qquad u_k=(c+t_k)u_0 .
\]
Indeed \(t_{k+1}=a t_k+[k=1]\) and \(\sum_k t_k=q/m\). Substitution gives
\[
 u_k+q u_{k+1}+q\sum_j u_j-q[k=1]u_0=1,\qquad W=1+(q/m)u_0 .
\]
All entries are positive since \(c+t_k\ge1-(q^{2-m}+1/q)/(1-q^{-m})>0\). Reversing the two cyclic coordinates by \((i,k)\mapsto(-i,1-k)\) identifies the transpose, so \(y_{i,k}=u_{1-k}\). The maximizing coordinates are exactly 2 forward and \(m-1\) in reverse. Both neighborhood families are antichains. Within a block distinct rows have different singleton internal heads, and across blocks the full or nearly full external sets have different layers and cannot fit into one internal head. Reverse by the same isomorphism. This gives the exact game value \(1/W<1\) on a family satisfying all hypotheses of §8.

At every forward maximum the preceding prices separate the row at \(\epsilon=1\), even with all centers allowed. In fact give the root itself an additional price one. Every row now sees price at least one on its open set. The right side of (24) is \(q-1/m+1-\epsilon\), strictly below \(q\) for \(\epsilon>1-1/m\). The same argument applies in the reversed coordinates. Yet every row passes at \(\epsilon=1/n\), since \((q-1)/(4n)\ge1/n\) and Theorem 7 is monotone. Thus lowering the protection is genuinely necessary in the one-root formulation on this family.

*The additional sandwich separation.* Adjoin a source \(u\) with exactly the old row of \((0,0)\) and no arrivals. Keep the old active support and selector. The new target column costs zero. The extended graph is prime. A module meeting the old graph in a proper nonsingleton contradicts old primality, the entire old graph is distinguished by \(u\), and every pair consisting of \(u\) and one old vertex is distinguished by an old predecessor of that vertex. The preceding prices still cover a duplicate eligible row. The residual active mass is at most \(m/2+1<q\), since the extra row has a target. Thus \(U_R,T_+\) still fail.

The source and any vertex of block \(q-1\) have no common predecessor or successor and both directions exceed the half-distance budget. Thus \(\alpha(H_\Omega)\ge2\). The uniform law on the old vertices gives \(v\ge(1+qm)/m^2>1/2\), also at the duplicate row. Therefore \(v\vartheta(H_\Omega)>1\). The source extension sacrifices strong connectivity. On the strong example the mask is actually \(J\), since missing adjacent pairs share a successor and base displacements of at least two can be realized without delays. \(\square\)

This proves strict enlargement simultaneously over the named **structural** tests and the explicit sandwich upper criterion. It proves no failure of the optimized canonical \(\Theta_{\rm CP},\Theta_{\rm DNN},\Theta_{\rm PSD}\le1\) tests. There is a strict quantitative comparison even there. For \(C_{q+2}[C_{q+1}]\), uniform strategies give \(v=(q+1)/(q+2)<1\). The base mask has row sum \(q+1\) by counting the two half-balls with the half entries retained. Its lift thus has row sum \((q+1)^2\), equal to the score row sum. The uniform rank-one square after normalization proves \(\Theta_{\rm CP}\ge1\), so no cone certifies the strict slack. Theorem 7 on the internal cycle laws gives the exact value at positive protection. On the base cycle put \(v_0=(q+1)/(q+2)\), take \(V=(1-\epsilon)I+qA\) and \(P=v_0J V^{-1}-\epsilon V^{-1}\). At zero this is the strictly positive uniform matrix, and for sufficiently small positive \(\epsilon\) it remains positive, stochastic and satisfies \(PV=v_0J-\epsilon I\). The base score here is exactly the cell matrix.

### 7.2. Separating the packing branches

**Exterior without any rooted fractional success.** Take two disjoint copies of \(C_m[C_m]\), \(m=q+1\). Each root fails (7) as computed there. In the root's copy take one row in each of blocks \(0,2,\ldots<m-1\) after rotating its block to zero and using the root itself in block zero. Use the same pattern in the other copy. These \(2\lfloor m/2\rfloor\ge q\) rows are disjoint and miss the root. Thus \(E\) holds and \(B_R\) fails. No arrow survives the monomial quotient, since adjacent tails always have intersecting rows.

**Fractional balls without exterior packing.** For \(q\ge5\) take \(m=q+1\) cyclic layers, each with \(s=4q\) groups of two vertices labeled 0 and 1. Within a layer, group \(j\) sends to all of group \(j+1\bmod s\). In the next layer each vertex of group \(j\) sends to one vertex of every group \(k\), with label
\[
           w_{j\bmod4}[k\bmod3],\qquad
           (w_0,w_1,w_2,w_3)=(000,011,101,110)
\]
using zero-based positions. Projection to layers or to the internal group cycle gives freeness. Two tails of the same layer meet because any two words agree somewhere. Tails in successive layers meet by the full internal group. Consequently at most \(\lfloor m/2\rfloor\) rows are disjoint anywhere. From any root all vertices in layers \(2,\ldots,q-1\) relative to it are reached in the corresponding numbers of forward steps, since all groups occur after one step and each word coordinate takes both labels. Give each such center mass \(q/(2s(q-2))\). Each indegree is \(s+2\), so the load is at most \(q(s+2)/(2s(q-2))\le1\). Hence \(B\) holds while \(E\) fails. Together these examples prove global incomparability and strictness of both relaxations of \(I_b\).

**Integral balls without the trace hypotheses.** Take \(q+1\) cyclic layers of size three, each sending to the next layer except for a perfect matching. Every choice of one successive tail per layer along a walk works, and constant lengths are closed since every step advances a layer. For \(q\ge5\) the second layer relative to a root is fully reached. Its three pair traces are maximal, induce a triangle, and admit no first nested deletion within that layer. Centers in other layers cannot affect them. Thus \(I_b\), even \(C\), need not imply \(T\).

**Integral balls without a surviving arrow.** For \(m=q+1\ge10\) use the Cayley digraph of the \(m\) powers of two modulo \(2^m-1\). Cyclic binary carrying sends every nonempty sum of at most \(q\) steps to a nonempty proper subset of the powers, proving freeness. Doubling a step gives a common successor at every arc. The ball of radius \(q-1=m-2\) has at least \(2^m-1-m\) vertices by binary weight. Each chosen row excludes at most \(m(m-1)+1\) centers by step differences. Greedy choice gives \(q\) rows since
\[
           2^m-1-m>(m-2)(m(m-1)+1).
\]
At ten this is direct and thereafter the left side more than doubles while the right side less than doubles. This strengthens the monomial obstruction in Pillar 3, §5.2.

**Root transport is independent of the direct packing route.** The vertex-transitive square \(C_m[C_m]\) fails even \(U_R\). Indeed all rows missing a specified root exclude its preceding block, and the prices of (7) also cover every row of its own block. Conversely a \(C_m\) blown up into independent cells of unequal sizes has disjoint successive rows and disjoint maximal traces, but is irregular. The positive cochain is constant. This also proves that the spectral symmetry hypothesis is unnecessary for sharp local constructions.

### 7.3. Cohomology, windows and Hochschild counts

**Positive field versus the scalar bypass test.** In \(I(2q+1,2)\) assign the actual step length. Bypasses through \(q\) steps cannot wrap and two-step diamonds have equal sums. But \(h_1=2q+1>d=2\). For the converse, cone \(C_m\), \(m=q+1\), to a vertex \(y\). For each of these \(m+1\) vertices add a private cycle of \(m\) independent layers of size \(d=m+2\), with full forward joins. Send its owner to the entire first layer. The minimum degree is \(d\). No bypass through length \(q\) ends on a private entry arc, and all private moves advance one layer. The only bypasses are paths on the core cycle followed by the exit to \(y\), giving \(h_\ell=m\) for \(1\le\ell<q\). The scalar sum is below \(m/(d-1)<1\), while coning excludes a positive cochain.

**Windows without positive closure.** Cone \(C_m\) to \(y\), then add \(y\to z_1\to\cdots\to z_q\to c_0\) back to one cycle vertex. Every cycle vertex can exit immediately, then repeat the long route via \(c_0\). The first \(q\) tails and all subsequent windows have disjoint rows. The cone still kills positivity. Conversely an infinite survivor may live only in a separate component, as on \(C_m\sqcup C_m[C_m]\), which fails \(W_0\).

**Every root can start even when no walk survives indefinitely.** For \(q\ge5\) use the two routes
\[
 h\to B_1^i\to\cdots\to B_q^i\to P_q\to\cdots\to P_1\to h,\qquad i=0,1 .
\]
Add two private \(C_m\)'s \(U_0,U_1\) whose vertices all send to \(z_1\to\cdots\to z_q\to h\). Both \(P_1,B_{q-2}^0\) send to all of \(U_0\), and both \(P_{q-2},B_1^1\) to all of \(U_1\). Cycles outside the displayed cycles using a gadget traverse the long exit chain. Every entrance to a gadget conflicts with its first internal vertex, and every internal move conflicts via \(z_1\). On the core the only extra conflicts along a walk of \(q\) tails are the two specified pairs. In a window through \(h\) with \(k\) preceding tails, choose branch 1 if \(k=1\), and branch 0 otherwise. This avoids both pairs. Windows starting on a branch cannot reach \(h\) in time to need a new choice. Gadget roots exit immediately to the chain. Thus \(W_0\) holds. Every infinite core walk eventually traverses one of the conflicting pairs at distance \(q-1\), so \(W_\infty\) fails. This separates the quantifiers in Theorem 9 of Pillar 3.

These separations concern specified definitions and supports. In particular a single failure of a local greedy extension would not by itself refute a global stationary certificate.

## 8. One conjecture for the residual class

**Conjecture (one protected maximum).** Let \(D\) be strong, \(q\)-free, prime, irregular in both directions, with both open-neighborhood families antichains. Suppose \(x=M^{-1}\mathbf1>0,\ y=M^{-\top}\mathbf1>0\). For at least one of \((D,x)\) and \((D^{\rm op},y)\), some maximum coordinate \(r\) of the indicated law has
\[
       \boxed{\quad \psi_D(1;e_r/n)\le1
                         \quad\text{with }\epsilon=1/n .\quad}     \tag{26}
\]
Use the indicated orientation throughout. Equivalently a unit mass on rows can fit the diagonal \(1-1/n\), with capacity \(1-1/n\) at that one distinguished column and one elsewhere.

**Why this target.** It requires one protected column, allows arbitrary centers, uses either side of the bilateral coupling and permits incoming mass at the selected root. There is no mass assumption \(W\ge1\) or \(W<1\) in its hypotheses. The coefficient \(1/n\) is the cost of one uniformly chosen label. We fix it in advance and make no optimality claim about this choice. Shrinking it after solving the game could merely encode existing strict slack. At \(W=1\), (25) forces the chosen law on centers to be supported on maximizers. A unique maximum with any outgoing arc would preclude (26) on that side. Thus the conjecture makes a genuine rigidity demand.

**Implication.** A counterexample to CH gives exactly the graph of Theorem 5. At its maximum \(r\), the price \(x\) violates (24) by \(1-W\), since \(\min_i(1-\epsilon x_i)=1-\epsilon x_r\). The reverse price \(y\) does the same. This contradicts (26). Conversely we make no inference that CH alone implies (26). A counterexample to the conjecture with \(W\ge1\) would refute this route only.

A useful exact search computes
\[
 L_r=\max\{\mathbf1^\top u:u\ge0,\ (M-\epsilon I)^\top u
                  \le\mathbf1-\epsilon e_r\}
    =\min\{w(V)-\epsilon w_r:w\ge0,\ (M-\epsilon I)w\ge\mathbf1\}.
\]
At \(\epsilon=1/n<1\) the first program is bounded and (26) is \(L_r\ge1\) by downward scaling. This LP is distinct from the ball LP. The constraints (16)–(19) can be used before seeking such a price on a putative minimum. They do not currently eliminate all possible prices.

## 9. Exact verification and provenance

The [verifier](verify_astra_datg15.py) uses Python integers, rational Gaussian elimination, exact primal and dual LP checks and finite set operations. Run from the repository root with

~~~bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg15_operadic_substitution_and_grand_allq_unification/verify_astra_datg15.py
~~~

| Check | Independent comparison |
|---|---|
| Operad | Flattened substitution against nested trees, relabeling, both units, short walks, full and compressed game LPs with blockwise charges |
| Arithmetic and cones | Full versus compressed solves on both sides, determinant and marked denominators, signed and nonnegative Gram objectives, isolated slots and equalizer lifts |
| Chains and cuts | Forbidden-face kernels versus graded tensor dimensions and traces of \(d^*d\), return facets and top boundary ranks, exhaustive rooted cuts versus (6) |
| Spectra | Exact stationary vectors, trace powers, two Hilbert–Schmidt energies, asymmetric traces, drift, single and paired cut compressions and powered determinant comparisons |
| Inverse | Deliberately non-free \(C_q\) controls for the positive inverse, reciprocal products and minorization. No positive inverse on a \(q\)-free failure was assumed found |
| Separations | Explicit covers, module closure of pairs, selector identities, good-word overlap pruning, Hochschild bypass counts, triangle fillings, trace patterns and binary packings |
| Conjecture | Bland pivots with both feasible solutions and exactly matching objectives, at the first maximizing label in each orientation |

The first 99 labeled inputs use cutoffs \(2,5,6,7,8\), interval powers of steps through \(d=1,2,3\) with single deletions from row zero when \(d>1\), cyclic three-vertex layers with a nonempty proper initial run of identity joins and complementary identity joins elsewhere, and independent cyclic blowups with one double and one triple layer at each relative displacement. They also include the punctured squares at \(5,6,7\).

To test the stronger contraction restriction we added 20 graphs. For each \(5\le q\le9\), \(d\in\{4,5\}\) and \(s\in\{2,d-1\}\), keep all steps of \(I(qd+1,d)\) at zero, and omit step \(s\) at every other vertex. The verifier closes each pair by adjoining \(z\) whenever \(\delta(i,z)+\delta(z,j)\le q\) for two current members, in either order. Here \(\delta\) denotes directed distance. The test is exact by splitting walks and concatenating shortest paths.

| Sample statistic | Count |
|---|---:|
| Distinct labeled inputs | 119 |
| Both equalizers positive | 100 |
| Also prime, irregular and incomparable on both sides | 51 |
| Also every pair generates the whole graph by short walks | 20 |
| Exact orientation LPs, including the broader positive-pair controls | 200 |
| LPs with optimum exactly one | 30 |
| LPs with optimum below one | 0 |

The punctured-square proof in §7.1 establishes (26) on the entire family and excludes every protection above \(1-1/(q+1)\) there. **Zero counterexamples in the sample** is the finite evidence for the general conjecture. The sample is structured and does not exhaust the residual class. No fixed-cutoff case split is used in the universal arguments.

The four primary internal sources are linked at their individual results. The corpus index was checked for substitution and packing predecessors. In particular the underlying inverse channel, the general marked-run decomposition, the return-link formula and the unrestricted off-root row condition are prior ingredients. The contributions proposed here are the joint evaluation rules, the cut and arithmetic bounds on the same centered operator, and the movable-diagonal closure with its explicit prime separations. Exact examples check the algebra and distinguish hypotheses. The general statements rest on the proofs above.

