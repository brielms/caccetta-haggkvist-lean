# Finite spectral geometry of digraphs without short returns

**DATG · Pillar 47**  
*Alternating walks, differential forms, one-sided distances and the weighted Caccetta–Häggkvist game*

## Abstract

A directed arc has two quite different roles in finite spectral geometry. In the incidence representation it is a separate basis vector. In the adjacency representation it couples two vertex spaces. Their commutators have the same individual entries up to placement, yet their differential calculi and spectral distances differ.

We compute the incidence calculus on every oriented graph. From degree three on only vertices of indegree one contribute. For adjacency we give a finite procedure in all degrees, prove a dichotomy for each component of the bipartite lift and evaluate the cohomology on every tight interval. At step width three, the mode at \(-1\) contributes one additional third-degree cohomology class exactly when the order is even. We give exact algebraic distance formulas, closed evaluations on cycle substitutions and a directed eikonal recursion. Already on the interval with two allowed steps a point distance is irrational.

Three sufficient conditions for weighted Caccetta–Häggkvist use one-sided commutators, marked moments of the score Dirac operator, and the corners of the degree-two junk. A single family of strong prime nonnormal graphs satisfies all three while failing both an inverse positivity test and a positive closed-cochain test. Finally, for every cutoff, two strong graphs unrelated by reversal agree simultaneously in all three Dirac spectra and all represented, quotient and junk dimensions. One has game value one and the other has strict slack.

The unrestricted all-cutoff conjecture remains open here. The proofs are mathematical arguments. The [companion verifier](verify_astra_datg47.py) checks finite instances by exact arithmetic.

## 1. Setting and prior work

Throughout, \(q\ge2\) is an integer. Write \(g=q+1\). The digraph \(D=(V,E)\) is finite, simple, nonempty and loopless. Write \(n=|V|,\ m=|E|\), \(A_{xy}=[x\to y]\), \(I(y)=\{x:x\to y\}\), \(O(x)=\{y:x\to y\}\) and \(d^\pm\) for the two degrees. Brackets around a predicate denote its indicator. The condition of \(q\)-freeness excludes positive closed walks of length at most \(q\), equivalently directed cycles of those lengths. In particular there are no opposite arcs. Two distinct labels are *adjacent* when either arrow is present. Write \(U\) for this undirected graph and \(c\) for its number of components.

Use tail rows, the probability simplex \(\Delta\), and the finite game
\[
 M=I+qA,\qquad
 v_q=\max_{x\in\Delta}\min_i(Mx)_i
     =\min_{y\in\Delta}\max_j(M^\top y)_j .
\]
Weighted CH is \(v_q\le1\). Scaling gives the inequality for all nonnegative weights, including the trivial zero weight. Testing the uniform law then gives \(n\ge1+q\delta^+\). A *cover* and *packing* below mean nonnegative vectors satisfying \(Mx\ge\mathbf{1},\ M^\top y\le\mathbf{1}\), respectively. Equal masses \(T\) certify \(v_q=1/T\) by normalization.

The interval \(I(n,d)\) has vertices modulo \(n\) and steps \(1,\ldots,d\). We take \(d\ge1\) and \(n=qd+1\). A positive sum of at most \(q\) steps cannot wrap, and the regular row and column sums of \(M\) are \(n\). In \(G[H_i]\) retain each nonempty child and put every possible arc from fiber \(i\) to fiber \(j\) when \(i\to j\) in \(G\). We use the freeness and game substitution laws of [Pillar 15, §1](../astra_datg15_operadic_substitution_and_grand_allq_unification/report.md). The compressed game has diagonal \(v_q(H_i)\) and off-diagonal \(qA_G\).

The following distinctions guide the constructions.

* The algebra is the vertex algebra \(\mathbb C^V\). [Pillar 14, §1](../astra_datg14_graph_cstar_algebras_kms_and_free_prob_allq/report.md) separates this algebra, its adjacency matrices and the graph algebra with its edge partial isometries. Our traces are ordinary finite matrix traces.
* The unoriented support of the first forms is precisely the off-diagonal support of the classical shadow in [Pillar 17, §6](../astra_datg17_quantum_digraphs_noncommutative_allq/report.md). The chiral blocks keep the two directions separate.
* We use the regular word boundary and the interval GLMY calculation from [Pillar 1, §§1–2](../astra_datg1_glmy_path_homology_and_directed_hodge_allq/report.md). The subspace on which that boundary acts changes here.
* [Pillar 28, §5](../astra_datg28_directed_optimal_transport_sinkhorn_schrodinger_allq/report.md) supplies directed transport duality and the sharp round-trip inequality. Section 6 identifies which spectral construction realizes that duality.

For background see [Dimakis–Müller-Hoissen on finite differential calculi](https://arxiv.org/abs/hep-th/9404112), [Requardt on graph Dirac operators](https://arxiv.org/abs/math-ph/0108007), [Krajewski on finite real triples](https://arxiv.org/abs/hep-th/9701081) and [D'Andrea–Martinetti on the dual distance formula](https://arxiv.org/abs/1807.06935). We specify all conventions below. No literature-wide priority claim is intended.

## 2. Chiral triples and spectral actions

Let \(p_x\) be the characteristic function of \(x\). Give each basis vector a label, with \(f\) acting by multiplication by its value there. For a map \(X:\mathcal H_+\to\mathcal H_-\) set
\[
 \mathcal D_X=\begin{pmatrix}0&X^*\\ X&0\end{pmatrix},
 \qquad \gamma=\operatorname{diag}(I,-I).
\]
Use the following three choices.

| Map | Positive space | Negative space | Entries |
|---|---|---|---|
| \(B\) | vertices | arcs, labeled by tail | \((Bf)_{uv}=f_v-f_u\) |
| \(A\) | heads \(H_y\) | tails \(T_x\) | \(A_{xy}=[x\to y]\) |
| \(M\) | heads \(H_y\) | tails \(T_x\) | \(M_{xy}=[x=y]+q[x\to y]\) |

Write \(\mathcal D_1=\mathcal D_B\). The labels of both vertex copies are the original vertices. These are faithful even spectral triples by self-adjointness, anticommutation with the grading, and finite dimensionality. The lower chiral part \(P_-\mathcal D P_+\) is an oriented map. Its hermitization supplies self-adjointness. Reversing all arrows exchanges the vertex sheets for \(A,M\). A chirality-preserving identification respecting the coordinate projections recovers each arc from the lower block.

**Reality and order one.** Coordinate conjugation \(J\) is antiunitary, squares to one and commutes with \(\gamma,\mathcal D\). The opposite action \(J\pi(b)^*J^{-1}\) is the same diagonal action. Order zero holds. On a matrix entry with labels \(i,j\) the double commutator is
\[
 \mathcal D_{\alpha\beta}(f_j-f_i)(b_j-b_i).
\]
Thus order one fails exactly when there is an arc. With the natural opposite action the bimodule sites are all \((i,i)\), of multiplicities \(1,d_i^+\) in the two incidence chiralities and \(1,1\) for the doubled vertices. An arc couples \((i,i)\) to \((j,j)\), changing both labels. The incidence tail term and score identity stay at one site. This describes the offending entries in the diagram convention. These data do not constitute a first-order Krajewski diagram. On the interval the multiplicity \(d_i^+\) is \(d\), and in a substitution it is \(d^+_{H_i}(x)+\sum_{i\to j}|H_j|\). Every join contributes one forbidden coupling per ordered cross pair.

There is also a first-order edge model. For each \(u\to v\) take a pair of sites \((u,u)_-,(v,u)_+\) joined with unit weight and its reflected copy \((u,u)_-,(u,v)_+\) in a separate summand. The left action uses the first index, the right action the second. Let \(J\) exchange the copies antilinearly, and add isolated diagonal sites for isolated vertices. Each link preserves one index, so order one holds, with the same reality signs as above. Only the first copy contributes to left commutators. The squared Dirac operator is identity on the linked summands, giving \(2m\) copies each of \(+1,-1\) and one zero per added site. We call this \(\mathcal D_{\rm edge}\). On its oriented left links the diagonal multiplier with entries \(f_v-f_u\) is obtained by identifying the two ends with the arc basis. Its positive part gives the directed gauge of §6. An ordinary self-adjoint spectral distance is symmetric.


### Theorem 1. Spectrum and exact substitution

For any rectangular \(b\times a\) map \(X\) of rank \(r\), the nonzero eigenvalues are the pairs \(\pm s_i(X)\), with \(a+b-2r\) remaining zeros. For \(k\ge1\),
\[
 \chi_{\mathcal D_X}(z)=z^{b-a}\det(z^2 I_a-X^*X),\qquad
 \operatorname{Tr}\mathcal D_X^{2k}=2\operatorname{Tr}(X^*X)^k,
 \qquad \operatorname{Tr}\mathcal D_X^{2k-1}=0 .
\]
Negative powers in the determinant expression cancel. More generally the action is the sum of \(f(s_i)+f(-s_i)\) over positive singular values plus \((a+b-2r)f(0)\). These facts follow by restricting to each singular-vector pair and its orthogonal complement.

For incidence \(B^*B=L=\operatorname{diag}(d^++d^-)-A-A^\top\), of rank \(n-c\) by its edge energy. For the score \(M\) the rank is \(n\) since \(\det M\equiv1\bmod q\). On the interval put \(p(z)=\sum_{j=1}^d z^j\). The three lists of squared singular values, indexed by \(z^n=1\), are
\[
 \ell(z)=2d-p(z)-p(z^{-1}),\qquad
 a(z)=p(z)p(z^{-1}),\qquad
 m(z)=(1+qp(z))(1+qp(z^{-1})).
\]
Indeed the characters diagonalize all cyclic shifts. Only \(\ell(1)\) vanishes, since \(\gcd(n,d)=1\) excludes zeros of \(p\) on these roots. Incidence has \(nd-n+2\) zero modes. For each list \(u\) the even moment equals \(2n[z^0]u(z)^k\) in \(\mathbb Z[z,z^{-1}]/(z^n-1)\), by character orthogonality.

For a substitution write \(h_i=|H_i|\), \(P\) for the matrix of fiber indicators and \(t_i=\sum_{j\sim i}h_j\) for the exterior undirected degree. There are two separate formulas.

1. The incidence squared spectrum on vertices consists of \(L_{H_i}|_{\mathbf{1}^\perp}+t_iI\) over all children, together with the base matrix having diagonal \(t_i\) and off-diagonal \(-[i\sim j]\sqrt{h_i h_j}\).
2. For \(X=A,M\), write \(\lambda=1,q\) respectively, \(X_0=\bigoplus X_i\), \(W=P\oplus P\), \(C=\mathcal D_{\lambda A_G}\) and \(D_0=\mathcal D_{X_0}\). The exact polynomial is
\[
 \det(zI-D_0)\det\!\left(I-CW^*(zI-D_0)^{-1}W\right).
\]
Poles are removed by multiplying before evaluation. This uses only the child polynomials, their two-by-two resolvent matrices on unnormalized constant vectors, and the base. When each child has common in- and outdegree \(d_i\), the contrast spaces give \(X_i|_{\mathbf{1}^\perp}\) and the remaining singular list comes from the base with diagonal \(d_i\) or \(1+qd_i\) and off-diagonal \(\lambda [i\to j]\sqrt{h_i h_j}\).

**Proof.** Joins vanish on every fiber contrast. For the Laplacian only the extra diagonal survives there. On normalized constants the rectangular all-ones blocks contribute \(\sqrt{h_i h_j}\). For arbitrary children \(X=X_0+\lambda P A_G P^*\), so \(\mathcal D_X=D_0+WCW^*\). Factor \(zI-D_0\) and use \(\det(I-UV)=\det(I-VU)\). The last assertion follows when both chiral constant spaces reduce the map and its adjoint. This gives every action moment also in the irregular case, for example by expanding \(\chi'/\chi=\sum_{j\ge0}\operatorname{Tr}(\mathcal D^j)z^{-j-1}\) at infinity. \(\square\)

## 3. Universal forms and a finite calculation in every degree

A regular word \([x_0,\ldots,x_k]\) has distinct consecutive letters and denotes \(p_{x_0}dp_{x_1}\cdots dp_{x_k}\). These words form a basis of the universal forms on a finite set. Indeed universal one-forms are the kernel of multiplication in \(\mathcal A\otimes\mathcal A\), with basis \(p_x\otimes p_y,\ x\ne y\). Tensoring over \(\mathcal A\) concatenates matching endpoints. In these coordinates \(d\) is alternating insertion, dual to alternating deletion with irregular faces set to zero. This follows on functions from \(df(x,y)=f(y)-f(x)\), then by the graded product rule.

Write \(S\) for \(\mathcal D\) with its same-label blocks set to zero. Those blocks commute with functions. In the score case also divide by \(q\) for the calculation. The degree \(k\) representation then changes by the scalar \(q^k\), giving isomorphic differential graded algebras. Write
\[
 R^k=\pi_k(\Omega^k_{\rm univ}),\qquad
 J^k=\pi_k d(\ker\pi_{k-1}),\qquad
 \Omega^k_{\mathcal D}=R^k/J^k,\qquad J^0=0 .
\]
The symbol \(J^k\) denotes the represented junk, independent of the real structure. The Leibniz rule makes it a graded ideal in the represented algebra. The induced differential is well-defined because \(d^2=0\). We use its ordinary complex cohomology \(H^k_{\mathcal D}\).

For \(k>0\) the word matrix is
\[
 P(w)=p_{x_0}S p_{x_1}S\cdots S p_{x_k}.
\]
Here and below the same letter denotes a label projection and its representation. This identity follows by multiplying the commutators, since successive projections have zero product. View \(S\) as an undirected graph on basis vectors with the original labels. For adjacency it has links \(T_xH_y\) for \(x\to y\). For incidence it is the disjoint union of stars, centered at \(y\) with one leaf \((x,y)\) labeled \(x\) for every incoming arc. In either graph the first pair of labels fixes the lifted link, because opposite arrows are absent. Every later step, if possible, is forced. Thus a positive-length word gives either zero or one matrix unit.

### Theorem 2. Endpoint calculation, junk and cohomology

For \(k>0\), \(\dim R^k\) is the number of ordered lift pairs joined by a walk of length \(k\), counting each pair just once. Let \(W_k\) be the span of the sums of the words for each such pair, \(W_0=\mathbb C^V\). With \(\partial\) the regular word boundary,
\[
 (\Omega^k_{\mathcal D})^*=W_k\cap\partial^{-1}W_{k-1}
 \quad(k\ge1).
 \tag{1}
\]
The dual boundary is the restriction of \(\partial\). Thus for \(a_k=\dim\Omega^k_{\mathcal D}\) and \(r_k\) the rank of this boundary, \(r_0=0\),
\[
 \dim J^k=\dim R^k-a_k,\qquad
 \dim H^k_{\mathcal D}=a_k-r_k-r_{k+1}.
 \tag{2}
\]
In particular \(a_0=n,\ a_1=2m,\ r_1=n-c\). In degree two put \(c^+(x,y)=|O(x)\cap O(y)|,\ c^-(x,y)=|I(x)\cap I(y)|\). At a distinct nonadjacent ordered pair the junk is the span of \(p_xS^2p_y\), possibly zero. All other corners vanish. For adjacency this generator is
\[
 c^+(x,y)[T_x,T_y]+c^-(x,y)[H_x,H_y].
\]
Here \([a,b]\) on lifted indices denotes a matrix unit. In particular
\[
 \dim R_A^2=\sum_{x,y}([c^+(x,y)>0]+[c^-(x,y)>0]),\qquad
 \dim J_A^2=\sum_{x\ne y,\ x\not\sim y}[c^+(x,y)+c^-(x,y)>0].
 \tag{3}
\]
A pair with both kinds of common neighbor still contributes only one junk direction.

**Proof.** The matrix units give the first claim and identify \(W_k\) with the annihilator of \(\ker\pi_k\). Further annihilating \(d\ker\pi_{k-1}\) gives (1). The identity \(\partial^2=0\) proves the boundary assertion. Differences of functions span rank \(n-c\) on the links. Faithfulness gives \(J^1=0\), and the kernel in degree one is spanned by missing ordered links. Inserting a middle label there gives \(-p_xS^2p_y\), with zero end terms. This proves (3). \(\square\)

**Curvature.** For an arbitrary one-form with link coefficients \(a_{xy}\) choose the lift zero on nonlinks and write \(u_{xy}=1+a_{xy}\) on links, \(u_{xx}=1\). In \(F=da+a^2\) each lifted two-walk with labels \(x,y,z\) contributes \(u_{xy}u_{yz}-u_{xz}\) to its endpoint unit, where the missing-link convention is \(u_{xz}=1\). Sum first, then project modulo (3) or its star counterpart. This is alternating insertion plus concatenation. Changing a missing-link value adds a junk generator. In particular vertex gauges \(u_{xy}=b_x^{-1}b_y\) with nonzero scalars give zero curvature. On the star lift flatness means inverse transports on reversed edges, consistency on transitive triangles and equal two-step transport through every common head of a nonadjacent pair. These are precisely the diagonal, adjacent and nonadjacent leaf corners.

### A compressed substitution formula

Here is an explicit rank recurrence for all \(k\), including inhomogeneous children. Its storage depends on the lifted space, without listing words of length \(k\). Set \(S_{xy}=p_xSp_y,\ Q_{xy}=p_xS^2p_y\). For a word of length \(k\) in edges, let \(C(w)\) be the represented sum of the internal insertions. The full image of its differential is
\[
 D_k(P,C)=SP+(-1)^{k+1}PS+C .
\]
Initialize \(L_0(x,x)=\operatorname{span}\{(p_x,0)\}\), with other spaces zero. Compute
\[
 L_{k+1}(x,z)=\sum_{y\ne z}
 \left\{(P S_{yz},\ C S_{yz}+(-1)^{k+1}P Q_{yz}):(P,C)\in L_k(x,y)\right\}.
 \tag{4}
\]
Let \(L_k\) be the direct sum of these corner spaces. If \(t_k=\dim\operatorname{pr}_1 L_k\), then
\[
 \dim R^k=t_k,\quad
 \dim J^{k+1}=\dim L_k-t_k,\quad
 r_{k+1}=\dim D_k(L_k)-\dim J^{k+1}.
 \tag{5}
\]
Indeed after appending \(z\), insertion is either at an old gap or the new last gap, giving (4). At \(P=0\) the second coordinate is exactly the junk image. Finally \(D_k(L_k)\) contains that image and projects onto the differential range. This proves (5). In particular the ranks are over the rationals for these integer triples. Each adjacency corner needs at most four coordinates, two each for the opposite parities of \(P,C\).

For a substitution the nonzero links in (4) are child links and the complete \(T_i\)-to-\(H_j\) blocks of base arcs. For incidence add a separate leaf at every head of every such block. To calculate \(Q\) in the adjacency model use, for \(x\in H_i,\ y\in H_j\),
\[
\begin{split}
 c^+(x,y)&=\sum_{i\to l,\ j\to l}h_l+
 \begin{cases}
 c_i^+(x,y)&i=j,\\
 [i\to j]d_j^+(y)+[j\to i]d_i^+(x)&i\ne j .
 \end{cases}
\end{split}
 \tag{6}
\]
Reverse all arrows for \(c^-\). In the same expression with sets rather than counts, the shared heads index the leaf units for incidence. In (6) the degrees with a child subscript are internal. The terms partition the possible common heads by their fibers. Together (2)–(6) are a substitution algorithm for dimensions and cohomology from child data and joins. The next two results bound its necessary degree.


## 4. The star calculation and the adjacency dichotomy

### Theorem 3. All degrees for the incidence triple

Put \(b_y=d_y^-\), \(s=|\{y:b_y>0\}|\), \(t=|\{y:b_y=1\}|\), and
\[
 F=s+\sum_y b_y^2,\qquad
 j=\sum_{x\ne z,\ x\not\sim z}[c^+(x,z)>0].
\]
Define \(\rho\) in the usual antisymmetric edge space of \(U\). Write \((x,y)=-(y,x)\) for its signed edge generators. Take the dimension of the span of the following cycles.

* For \(x,z\in I(y)\) distinct and adjacent, take \((x,y)+(y,z)-(x,z)\).
* For nonadjacent \(x,z\), take the differences of \((x,y)+(y,z)\) over the different \(y\in O(x)\cap O(z)\).

For positive odd and even degrees the raw dimensions are respectively \(2m,F\). The quotient has
\[
 a_1=2m,\qquad a_2=F-j,\qquad a_k=2t\ (k\ge3).
\]
The Betti numbers in degrees zero, one and two are
\[
 c,\qquad m-n+c-\rho,\qquad F-j-m-\rho-t .
 \tag{7}
\]
All later groups vanish. In a substitution \(b_y=d^-_{H_i}(y)+\sum_{l\to i} h_l\). The common heads in (6) give the two lists of cycles and \(j\) directly.

**Proof.** Each nontrivial star gives all center-to-leaf and leaf-to-center units in odd degrees, and one center unit and a full leaf matrix in even positive degrees. The missing-link generator is a sum of distinct leaf units indexed by the common heads, proving the formula for \(j\).

To compute the kernel on one-forms, the returning leaf words first impose \(a_{xy}+a_{yx}=0\) independently on all \(m\) arcs. The center diagonal adds the sum of such equations. On a pair of distinct leaves the remaining differential has coefficient \(a_{xy}+a_{yz}-a_{xz}\) for adjacent endpoints. For nonadjacent endpoints the sums \(a_{xy}+a_{yz}\) must be constant over the common heads by the junk quotient. This is exactly the rank \(\rho\) test. Hence \(r_2=m+\rho\).

If \(x,z\) are distinct predecessors of \(y\), the word \([x,z,y]\) has no lift. Its last link would require the leaf \((z,y)\), whose sole lifted neighbor has label \(y\). The first internal insertion in its differential gives minus the unit from leaf \((x,y)\) to center \(y\). The other term \(S_{xz}Q_{zy}\) vanishes. For \(x\to z\) the intermediate center \(z\) has no two-step route to a different label. For \(z\to x\) the required second leaf would imply \(y\to x\). The same conclusion holds for a missing link. Reversal kills the adjoint. Thus every star of size at least two in leaves dies in degree three, and multiplication kills all later units there.

For a singleton star the alternating words on its two labels are unique for their lifted endpoints. Their internal deletions are irregular and the two outer deletions stay in the same two-point calculus. By (1) these units survive in all degrees. In each degree starting at two the next boundary from a singleton star has rank one, with the sum or difference of the two alternating words according to parity. The different stars have disjoint lifted units. Hence \(r_k=t\) for \(k\ge3\), proving (7). \(\square\)

On \(I(qd+1,d)\) the predecessors of a vertex form a clique, so \(j=0\). The transitive triangles successively express every long signed edge as its path of unit steps. The \(n\) unit steps stay independent modulo these relations since expansion into unit steps annihilates every triangle in the list. Indeed the two incoming step lengths and their difference lie in the same integer interval without winding. Hence \(\rho=n(d-1)\). For \(d\ge2\) we obtain
\[
 (a_1,a_2,a_3,\ldots)=(2nd,n(1+d^2),0,\ldots),\qquad
 (\dim H^k)_{k\ge0}=(1,1,n(d^2-2d+2),0,\ldots).
\]
For \(d=1\) every positive degree has dimension \(2n\) and the Betti sequence is \((1,1,0,\ldots)\).

### Theorem 4. Finite termination for the adjacency triple

Let \(C\) be a connected component of the bipartite lift with an edge, let \(D_C\) be its ordinary diameter, and restrict matrices to this component. Exactly one of the following alternatives holds.

* Some element of \(J^2\) or \(J^3\) has nonzero restriction. Every represented unit supported on \(C\) is junk in all degrees \(k\ge 4+2D_C\).
* Both restrictions vanish. All higher junk has zero restriction there. Starting in degree \(D_C\), the represented part there is the entire matrix space of the indicated bipartite parity. Its cohomology vanishes in degrees \(k\ge D_C+1\).

Consequently (4)–(5) up to a finite degree followed by these parity rules computes the entire answer for arbitrary adjacency and score substitutions. Isolated lifts contribute nothing in positive degree.

**Proof.** A nonzero junk coefficient can be cut down by its label projections to at most two units, on opposite bipartite sheets at the starting endpoint. Multiplying on the right by a single compatible edge unit isolates one, also when the other is in a different component. This produces a pure junk unit in degree at most four. Reach any desired pair of endpoints from its ends by walks of lengths at most \(D_C\) each. Bipartiteness fixes the parity, and adding backtracks supplies any excess even length. These multiplications take place inside the junk ideal.

For the second alternative write \(S_C\) for the component adjacency. Vanishing of the second junk means that two distinct labels with common lifted neighbor are adjacent. On an arc \(u\to v\) put \(L_{uv}=c^+(u,v)\), \(R_{uv}=c^-(u,v)\). If both copies of \(v\) belong to \(C\), then for every \(u\to v\to w\) the zero word \([u,v,w]\) has differential
\[
 (R_{vw}-L_{uv})[T_u,H_w].
\]
Both copies are incident with edges in \(C\), so the common value \(\lambda_v=L_{uv}=R_{vw}\) exists and is independent of the choices. Set \(\lambda_v=0\) if either copy is missing. On an arc in \(C\), \(L_{uv}>0\) forces \(T_v\) into \(C\) as well as \(H_v\), and similarly \(R_{uv}>0\) forces both copies of \(u\) into \(C\). Thus \(L_{uv}=\lambda_v,\ R_{uv}=\lambda_u\) on every arc of the component.

Let \(K\) swap the two copies at \(v\) with amplitude \(\lambda_v\) where present, and be zero elsewhere. It commutes with all labels. For \(T=S_C-K\) we have \(T^2\) diagonal. In fact the off-diagonal entries of \(S_C^2\) on each sheet equal those of \(S_CK+KS_C\), by the preceding count and the exclusion of digons. The diagonal of \(T^2\) is constant \(\eta>0\), since it commutes with \(T\) and every original link remains nonzero. Now the graded commutator
\[
 \delta Z=TZ-(-1)^{\deg Z}ZT
\]
squares to zero and agrees with the original commutator on functions. By the product rule it implements the represented universal differential on \(C\), so no junk can ever project there.

For \(k\ge D_C\) every compatible endpoint unit is represented by padding a shortest path. In that range the map \(Z\mapsto TZ/(2\eta)\) going down one degree is available whenever the previous degree is also full. Its anticommutator with \(\delta\) is identity. This proves the assertion about cohomology, since positive-degree raw units on different components are independent and no junk meets this component. \(\square\)

In particular at sufficiently high even degrees a surviving component with sheet sizes \(a,b\) contributes \(a^2+b^2\), and at odd degrees \(2ab\). The same parity counts apply to the raw part on every component.

### What the girth controls

In (1) GLMY would instead start with the span of all directed walks in the original graph. The two constructions agree on the deletion rule alone. A directed word of length at least two has zero representation for both lifts, because two successive forward steps cannot alternate. In particular a long directed cycle is not the basic source of high Connes forms. In (4) the two-step quantities are shared-head and shared-tail counts, not \(A^2\).

There is nonetheless an exact girth restriction on the calculation. Form all the label and arrow requirements of any contributing lift, insertion, or pair of walks used in a rank relation. Identify repeated labels, orient links by their actual arrows, and omit same-label scalar terms. Any resulting pattern with a directed cycle of length at most \(q\) is impossible. Conversely every finite oriented pattern without such a cycle occurs as a labeled subgraph of a \(q\)-free graph, by taking the pattern itself. This support statement concerns occurrence, not independence of the resulting vectors. Their ranks, including every \(J^2,\ldots,J^q\), are precisely (4)–(5). For example any observation with at most \(q\) distinct labels must have acyclic orientation. The restriction is on labels and orientation, not simply the degree of the form.

No positive-degree vanishing rule for the junk in that range follows from girth alone. A directed cycle of length \(g\) has no junk at any degree for either model. In the two-leaf in-star, a DAG, a missing leaf link supplies a pure leaf-to-leaf junk unit in degree two. Its products along alternating links give nonzero junk in every subsequent degree, for either model. One can also use strong examples. In \(C_g[\overline K_2,\ldots,\overline K_2]\) the two tails in a fiber give nonzero second junk, and suitable products with lifted edges remain nonzero in every higher degree. Here \(\overline K_m\) denotes \(m\) independent vertices. In contrast, [Pillar 1, §2](../astra_datg1_glmy_path_homology_and_directed_hodge_allq/report.md) gives positive GLMY dimensions \(nd(d-1)^{k-1}\) at every \(k\ge1\) on intervals with \(d\ge2\), with Betti sequence \((1,1,0,\ldots)\).


## 5. Tight intervals for the adjacency triple

### Theorem 5. Form dimensions and cohomology

Set \(n=qd+1\), and denote the ranks of the **dual** boundaries by \(r_j\), from degree \(j\) to degree \(j-1\). Write \(a_j=\dim\Omega^j_{\mathcal D_A}\). The raw dimension and hence the junk are determined in all positive degrees by
\[
 R_j=2n\min\{n,1+j(d-1)\},\qquad \dim J^j=R_j-a_j .
\]
Indeed a walk from the source sheet has alternating signed steps, positive first, with magnitudes in \([1,d]\). The possible sums form a full integer interval of the displayed length before reduction modulo \(n\). The head sheet gives its negative. For \(d=1\) every component of the lift is an edge, so \(a_j=2n\) for all \(j\ge1\), \(r_1=n-1\), \(r_j=n\) for \(j\ge2\), and the Betti sequence is \((1,1,0,\ldots)\).

For \(d\ge2\) put
\[
 h=\begin{cases}3&q=2,\ d\ge4,\\5&\text{otherwise},\end{cases}
 \quad
 K=\begin{cases}2n&d=2,\\ n+\mathbf{1}_{2\mid n}&d=3,\\ n&d\ge4.\end{cases}
\]
Then
\[
\begin{array}{c|ccccc}
j&1&2&3&4&\ge5\\\hline
a_j&2nd&2n(2d-1)&hn&2n\mathbf{1}_{d=2}&0\\
r_j&n-1&2nd-n&hn-K&(2n-1)\mathbf{1}_{d=2}&0
\end{array}
\]
Writing \(b_j=\dim H^j_{\mathcal D_A}\), we obtain \(b_0=b_1=1\), \(b_2=(2d-1-h)n+K\), \(b_3=K-(2n-1)\mathbf{1}_{d=2}\), \(b_4=\mathbf{1}_{d=2}\), and the later groups vanish.

**Proof, degrees two and three.** Any two distinct vertices with a common predecessor or successor are adjacent, so \(J^2=0\). For the second boundary, test a one-cochain of translation mode \(z^n=1\), writing its two values on the edge \(x\to x+a\), in the two traversal directions, as \(z^x f_a,z^x g_a\). For \(h_a=f_a+g_a\) or \(f_a-g_a\) let \(H_t=\sum_{a=1}^t h_a\). Evaluating on the sums of peaks \(x\to y\leftarrow x+t\) and their reverses yields, for a cocycle,
\[
 (d-t)(H_t-H_{t-1})+H_t=H_d\pm z^t H_{d-t},\qquad 1\le t<d .
\]
Indeed \(y=x+a\) ranges over \(t<a\le d\). The diagonal peak gives \(H_d=0\) in the plus case. Whenever \(H_d=0\), a first positive maximum of \(|H_t|\) is impossible since the left side has modulus at least \((d-t+1)|H_t|-(d-t)|H_{t-1}|>|H_t|\). The plus part vanishes and the minus part has at most one parameter per mode. The gradients for \(z\ne1\) and the signed increment field for \(z=1\) attain this bound, since increments telescope on every peak and valley (all endpoint differences lift without wrap ambiguity). Thus \(r_2=2nd-n\).

Write \(U_t(x)\) for the coefficient of the sum of all alternating three-walks from source \(x\) to head \(x+t\), and \(V_t(x)\) for the opposite sheets with the **same** label endpoints. Raw source displacements belong to \([2-d,2d-1]\) modulo \(n\). The dual of the junk quotient imposes exactly
\[
 U_t=V_{-t}=0\quad(3\le t\le 2d-1),\qquad
 U_t=V_t\quad(|t|\le d-2).
\]
To see this, a kernel in degree two is generated by words without lifts and differences of words with the same lifted endpoints. For a zero word \([x,y,w]\) containing a missing edge no insertion contributes, by the common-neighbour observation. For two consecutive forward steps \(a,b\), the two inner insertions contribute \(-(d-a)+(d-b)=a-b\) on the source-to-head unit of displacement \(a+b\). Unequal steps realize every sum from 3 through \(2d-1\). Reversal handles the other direction. For a peak of displacement \(t\) with first step \(a\), the inner insertions contribute \(-(d-a)\) on the head-to-source unit and \(d-a+t\) on the source-to-head unit. Outer insertions cancel in a difference. Two choices of middle exist exactly for \(|t|\le d-2\), giving the second constraint. Valleys give the same relation by interchanging sheets and reflecting the circle. This exhausts the kernel. Consequently the only possibly nonzero coefficients, per starting label, are
\[
 C=U_0=V_0,\quad A=U_1,\quad B=V_{-1},\quad D=U_2,\quad E=V_{-2},
\]
with \(U_{-1}=B,V_1=A\) for \(d\ge3\), and \(U_{-2}=E,V_2=D\) for \(d\ge4\). In the latter range \(q=2\) forces \(D=E=0\) since \(-2\equiv 2d-1\pmod n\). Unlisted coefficients vanish. This gives \(a_3\).

**Third boundary.** Work again in one mode, suppressing the factor \(z^x\). The coefficient of a peak of displacement \(t\) in the boundary is
\[
 P_t=\sum_{a=1}^d z^a V_{t-a}-\sum_{a=1}^d U_{t+a}
 -(d-\max(1,t+1))V_t+(d-\max(1,1-t))U_t,
 \quad 1-d\le t\le d-1.
\]
The first two sums delete the two ends. The last terms count the inner insertions at the smallest possible first step \(\max(1,t+1)\), with independence from the step guaranteed by the junk relations. The valley equations are exactly the same equations after the involution
\((z,A,B,D,E)\mapsto(z^{-1},B,A,E,D)\), by reflection and sheet exchange. The following eliminations solve both sets.

* If \(d\ge4\), \(P_{-2}=-(B+C+A+D)-2E\) and \(P_{-1}=zE-C-A-D-B\). Thus \((z+2)E=0\), and reflection kills \(D\). These equations and \(P_0=0\) leave \(C=-A-B, A=zB\). Conversely these values give zero in every equation. For \(t\ge2\) the remaining sum is \(z^{t-1}(A+zC+z^2B)\), for \(t\le-2\) it is \(-(B+C+A)\), and \(P_1=zC+z^2B+A\). Modular indexing adds nothing here since in the only short circumference case the support is confined to \([-1,1]\).
* If \(d=3\), the five equations in increasing order are
\[
 -(B+C+A)-2E,\quad zE-C-A-D-B,\quad
 zB+z^2E-A-D,\quad zC+z^2B+z^3E-D+A,\quad
 zA+z^2C+z^3B+2D
\]
set equal to zero. The first two and their reflections give \(D=(z+2)E, E=(z^{-1}+2)D\). Nonzero \(E\) thus requires \(z=-1\). When \(D=E=0\) the same one-dimensional solution as before results. For \(z=-1\) the complete solution is \(D=E,A=-B,C=-2E\), as substitution confirms.
* If \(d=2\), the three equations are \(zE-C-A-B=0, zB+z^2E-A-D=0, zC+z^2B-D+A=0\), with their reflections. Equivalently \(D=z^2E,A=zB,C=zE-A-B\), leaving two parameters.

This gives \(\dim\ker\partial_3=K\).

**Fourth and later degrees.** Multiplying a degree-three opposite-sheet unit difference by a single compatible edge isolates one term. On each diagonal sheet this kills all displacements in \([-2d+2,d-3]\) and their negatives, by taking \(|t|\le d-2\) and an appended negative step, then using reflection and adjoints. This exhausts degree four for \(d\ge3\). For \(d=2\) only the diagonal units remain possible. Their dual walk sums do survive. For the source at \(x\), sum \([x,a,b,c,x]\) over all alternating walks. The two outer deletions are complete sums with the corresponding lifted endpoints. The inner deletions give exactly
\[
 -[x,x-1,x+1,x]-[x,x+1,x-1,x].
\]
Indeed the pairs \((a-x,c-x)\) are in \(\{1,2\}^2\). When equal, the two choices of \(b\) are \(x\) and \(a+c-x-3\), and when unequal only \(b=x\) occurs. On deleting the middle vertex the unequal cases cancel the two nonalternating terms from the equal cases. The displayed terms are complete three-walk sums, so the boundary lies in the raw dual. Reflection gives the head case. The boundary on these two diagonal families has, in the free coordinates \((B,E)\) above, columns \((z^{-1},z^{-2})^T,(1,1)^T\) from the outer deletions. Hence the rank is two except at \(z=1\), where it is one. Finally every five-walk endpoint unit can use a nondiagonal four-step prefix. If the only prefix currently used returns to the starting lift, the final lift has another neighbour reachable from the start in two steps and hence in four. This kills degree five and all higher degrees. \(\square\)

## 6. Spectral distances and their directed versions

For a real function \(f\) put \(\Delta_{uv}f=f_v-f_u\). Define the sparse matrices
\[
 C_A(f)_{uv}=A_{uv}\Delta_{uv}f,\qquad
 C_1(f)_{(u,v),j}=[j=v]\Delta_{uv}f .
\]
The ordinary commutator norms \(L_X\) are their operator norms for \(X=A,1\). Indeed these are the lower blocks and the upper blocks are minus their adjoints. For \(M\) multiply by \(q\). Thus
\[
 L_1(f)^2=\max_v\sum_{u\to v}(\Delta_{uv}f)^2,\qquad
 L_{\rm edge}(f)=\max_{u\to v}|\Delta_{uv}f|.
\]
For \(L_X^+\) replace each difference by its positive part **before** taking the norm. This convention uses the specified oriented coordinate basis. A rectangular map has no intrinsic positive spectral part, and the full commutator is skew-adjoint. These one-sided gauges are subadditive by entrywise domination and monotonicity of the norm on nonnegative matrices. Define
\[
 d_X(\mu,\nu)=\sup_{L_X(f)\le1}(\nu-\mu)^\top f,\qquad
 d_X^+(\mu,\nu)=\sup_{L_X^+(f)\le1}(\nu-\mu)^\top f .
 \tag{8}
\]
The first supremum is unchanged by inserting an absolute value. The second gives an extended asymmetric distance satisfying the triangle inequality by addition of test differences. Write \(d_X(x,y)\) for point masses, and likewise for \(d_X^+\). The score distances are \(1/q\) times the adjacency distances.

### Theorem 6. Transport, exact algebraic evaluation and arrival times

Let \(W_U\) and \(W_D\) denote transport of order one for unit undirected and directed paths. On a strong graph with at least two vertices, put \(p=\max d^+,\ r=\max d^-\). Then
\[
 \frac{W_U}{\sqrt{pr}}\le d_A\le d_1\le d_{\rm edge}=W_U,\qquad
 d_1\ge W_U/\sqrt r .
 \tag{9}
\]
The same inequalities hold with \(W_D\) and the three \(+\) distances. For points on arbitrary graphs the formulas apply componentwise with infinity in the absence of a relevant path. In particular on \(C_g\), with \(l=(y-x)\bmod g\) in \([0,g-1]\), all three unscaled symmetric distances are \(\min(l,g-l)\) and all three one-sided distances are \(l\).

**Proof.** The edge gauge and its one-sided version give the usual potential constraints. Finite flow duality, or [Pillar 28, (19)](../astra_datg28_directed_optimal_transport_sinkhorn_schrodinger_allq/report.md), gives the two transport identities. For points the distance from the source is the maximizing potential. A large constant on unreachable vertices shows divergence. Each column norm of \(C_A\) is bounded by the operator norm and their maximum is \(L_1\). The largest entry is bounded by either norm. The reverse bounds follow by summing at most \(r\) squares per column and by \(\|C\|_{\rm op}^2\le\|C\|_{1\to1}\|C\|_{\infty\to\infty}\). The same arguments apply after clipping. On a cycle the commutator block is a weighted permutation. \(\square\)

In particular for \(m_0=\operatorname{TV}(\mu,\nu)>0\) and \(h_0=\|\mu-\nu\|_\infty\), [Pillar 28, Theorem 4](../astra_datg28_directed_optimal_transport_sinkhorn_schrodinger_allq/report.md) gives
\[
 d_X^+(\mu,\nu)+d_X^+(\nu,\mu)
 \ \ge\ h_0\widehat B_1(m_0/h_0)/\kappa_X ,
 \qquad (\kappa_{\rm edge},\kappa_1,\kappa_A)=(1,\sqrt r,\sqrt{pr}),
\]
where \(\widehat B_1\) linearly interpolates \(k\mapsto\max(g,2k)\) at positive integers. Sharpness of the cited unscaled bound applies to the edge gauge. These comparisons do not identify state distances with transport for the induced point cost of the two other triples.

**Exact distance formula for any interval or substitution.** The next formula specifies a real algebraic number for each pair by finite equations with rational coefficients. We also give a rational approximation rule with certified error. This avoids assuming that operator-norm balls are polytopes.

For \(C=C_A,C_1\) put
\[
 K(f)=I+\begin{pmatrix}0&C(f)\\C(f)^\top&0\end{pmatrix}
     =I+\sum_i f_i K_i,\qquad b=e_y-e_x .
\]
A finite point distance is the **unique real \(z\)** admitting the following primal and dual certificates.
\[
 f_x=0,\quad K(f)\succeq0,\quad Y\succeq0,\quad
 \operatorname{Tr}(YK_i)=-b_i,\quad
 z=b^\top f=\operatorname{Tr}Y .
 \tag{10}
\]
For incidence one can replace \(K\) by a direct sum over heads of matrices with identity diagonal blocks and off-diagonal column \((f_v-f_u)_{u\in I(v)}\). For either positive gauge take free additional variables \(t_e\), use them in place of the differences on the support, and append scalar diagonal blocks \(t_e,\ t_e-\Delta_e f\). Use the trace equations for **every** variable, with coefficient zero in the objective for the extra ones. In this enlarged pencil replace \(I\) in the constant term by \(K_{\rm const}=\operatorname{diag}(I,0)\) and \(\operatorname{Tr}Y\) in the value by \(\operatorname{Tr}(YK_{\rm const})\).

For \(I(qd+1,d)\) evaluate (10) at \(x=0,\ y=l\), using
\[
 C_{i,i+s}=f_{i+s}-f_i,\quad 1\le s\le d,
 \quad\text{or the head columns}\quad
 (f_i-f_{i-s})_{s=1}^d .
 \tag{11}
\]
All other entries vanish, with indices modulo \(n\). Thus there are \(\lfloor n/2\rfloor\) distinct separations to test for the symmetric case. For adjacency one may additionally impose \(f_i+f_{l-i}=z\), since reflection transposes the pattern and averaging with \(i\mapsto z-f_{l-i}\) preserves feasibility and value. The edge answers are \(\lceil\min(l,n-l)/d\rceil,\ \lceil l/d\rceil\), by partition into steps and the displacement bound on every path.

For \(G[H_i]\) the adjacency pencil has diagonal child blocks \(C_{A_i}(f_i)\) and cross blocks
\[
 [i\to j]\big(\mathbf{1}_i f_j^\top-f_i\mathbf{1}_j^\top\big).
 \tag{12}
\]
The incidence head constraint at \(v\in H_j\) uses its internal column and the appended vectors \(f_v\mathbf{1}_i-f_i\) for \(i\to j\). Its ordinary squared norm adds
\[
 \sum_{i\to j}\left(h_i(f_v-\bar f_i)^2+\|f_i-\bar f_i\mathbf{1}_i\|^2\right)
\]
to the internal energy, where \(\bar f_i\) is the child mean. The positive version clips each difference. These are exact substitution formulas even for irregular fibers. For the edge answer use the base path metric between distinct fibers. Within one fiber take the minimum of the internal distance and the shortest positive base return at that fiber, infinity allowed. For the undirected shadow an exterior neighbor gives return cost two. This is the fiber distance law of [Pillar 7, §4](../astra_datg7_directed_ricci_curvature_and_magnitude_allq/report.md).

**Why (10) computes the answer.** The Schur complement gives precisely the norm constraint. The enlarged pencil is equivalent to the clipped constraint by monotonicity. Its interior is nonempty at \(f=0\) with all \(t_e\) equal to a sufficiently small positive number, and the ordinary pencil is strictly feasible at zero. The objective is bounded for the pairs under consideration. For the ordinary problem pin on each component. For the directed point problem a maximizing sequence can be truncated to \([0,d_D(x,y)]\) after pinning and discarding negative objective values, since truncation decreases every positive increment. Thus attainment holds. The trace equations are semidefinite duality, with no pin multiplier needed because constants act trivially and \(b\) has sum zero. In detail the dual upper bound follows from \(\operatorname{Tr}(YK(f))\ge0\), and strict feasibility gives a dual optimizer of equal value by finite-dimensional conic duality. Therefore the displayed equations have exactly one possible value. Replacing positive semidefiniteness by all principal-minor inequalities and projecting onto \(z\) by real quantifier elimination gives a finite root specification over \(\mathbb Q\). In particular this is an algebraic formula, with no claim of a radicals expression or of efficient elimination for arbitrary size.

Equivalently, in the symmetric case,
\[
 d_X(\mu,\nu)=\min\{\|Z\|_*:C_X^*Z=\nu-\mu\}.
 \tag{13}
\]
Here the star on the linear map is its trace-pairing adjoint and \(\|Z\|_*\) is the sum of singular values. Extend the prescribed functional on the range of \(C_X\) by Hahn–Banach and use operator/nuclear duality, as in [D'Andrea–Martinetti](https://arxiv.org/abs/1807.06935). For incidence discard entries outside the arc supports without increasing the minimum by averaging joint row and column sign changes, one sign per head group. Thus (13) minimizes the sum over heads of Euclidean norms of signed incoming flows with the prescribed divergence. For adjacency, dropping off-support entries can change the nuclear norm.

For a rational alternative to root isolation, replace each norm constraint by \(u^\top C v\le1\) over vectors in the Euclidean unit balls with coordinates in \(k^{-1}\mathbb Z\). Retain the scalar inequalities in the clipped model. If \(C\) has size \(a\times b\), call the rational LP optimum \(z_k\). For \(k>a+b\),
\[
 (1-(a+b)/k) z_k\le d_X(x,y)\le z_k .
 \tag{14}
\]
Use the corresponding \(+\) distance where appropriate. Rounding a maximizing pair of singular vectors toward zero loses at most \((\sqrt a+\sqrt b)\|C\|_{\rm op}/k\) in the bilinear form. Scaling down gives feasibility in the true ball. In particular the decreasing dyadic outer bounds have an exact limit with explicit relative control. This is a separate computational interpretation of (10).

### The directed incidence distance

The point values \(T_v=d_1^+(x,v)\) have a simpler exact evaluation. Set \(T_x=0\). On reachable vertices other than \(x\), they solve
\[
 \sum_{u\to v}(T_v-T_u)_+^2=1 ,
 \tag{15}
\]
where unreachable predecessors do not contribute. This is the incoming graph eikonal equation, related to the arrival models of [Dunbar, Elliott and Kreusser](https://arxiv.org/abs/2201.07577).

To prove the formula, settle \(x\) first. For each unsettled vertex with settled predecessors compute the unique root above their minimum using just those predecessors. Settle the smallest such candidate. Adding this new predecessor cannot lower another root below the chosen value, since its contribution up to that value is zero. Thus the finalized values increase weakly and satisfy (15). They give a feasible potential, extending by a sufficiently large constant off the reachable set. Every feasible potential pinned at zero lies below these values by induction, using just the settled predecessors at each step. This proves (15) and maximality. Any nonnegative solution has a descending predecessor at every positive non-source vertex and is recovered by the same ordering. Roots are obtained by sorting the predecessor values, retaining the active initial segment and solving one quadratic.

On the interval \(T_l\) is obtained successively from the last \(\min(d,l)\) values starting with \(T_0=0\). Indeed the first \(d\) arrivals are one. Shifting a full window discards its smallest value and inserts the previous root, so the new root cannot decrease. Wrapped predecessors therefore make zero contribution. In particular \(T_{d+1}=1+1/\sqrt d\) when the index is present. Under substitution use the predecessor lists of (12). The unmarked contributions of an entire settled fiber enter each exterior head through the same sorted list.

### Closed evaluations and sharp comparisons

**An irrational interval distance.** On every \(I(2q+1,2)\),
\[
 d_A(0,2)=d_A^+(0,2)=\frac{2}{1+\sqrt2}.
 \tag{16}
\]
Normalize \(f_0=0,f_2=1\). Rows \(0,1\) and columns \(1,2\) contain
\(\left(\begin{smallmatrix}a&1\\0&1-a\end{smallmatrix}\right)\).
Averaging this block with its reflected transpose gives diagonal \(1/2,1/2\) without increasing the norm. In the clipped version the averaged diagonal is at least \(1/2\), so the same lower bound holds. The balanced norm is \((1+\sqrt2)/2\), by the quadratic for the two squared singular values. Put every other vertex at \(1/2\). The remaining nonzero entries lie in disjoint rows and columns from this block and have maximum absolute row and column sums at most one. This proves (16). In particular no bounded rational LP with rational objective can compute all these distances as its optimum.

**Equal independent fibers.** Let \(X=C_g[\overline K_m,\ldots,\overline K_m]\), \(m\ge2\), where in this paragraph \(m\) denotes fiber size. Write
\[
 p=m^{-1/2},\qquad a=\min(1,2p),\qquad
 s=\begin{cases}1&m\le4,\\ (3m-4)/(m\sqrt m)&m>4.\end{cases}
\]
For two different vertices the exact symmetric distances are
\[
\begin{array}{c|cc}
 &d_A&d_1\\\hline
 \text{same fiber}&\sqrt{2/m}&2p\\
 \text{neighboring fibers}&2\sqrt{m-1}/m&s\\
 \text{base separation }t\ge2&2p+(t-2)/m&s+(t-1)p
\end{array}
 \tag{17}
\]
Here \(t\) is the shorter circular separation. In this paragraph \(p\) is a reciprocal square root, independent of the degree notation of (9). For the one-sided incidence distance, if \(l\) is the forward separation, using \(g\) for different vertices in the same fiber, the answer is \(1+(l-1)p\). For distinct fibers with \(l\ge2\), \(d_A^+=2p+(l-2)/m\).

**Proof.** Each adjacency join is a separate rectangular block in both row and column coordinates. For twins, subtract the mean of the common predecessor fiber. The incoming block bounds the difference by \(\sqrt{2/m}\) for adjacency, by testing the constant row vector and a normalized difference of columns. The head bounds give \(2p\) for incidence. Give the twins opposite values and set all other entries to zero. For values \(1,-1\) the norms are \(\sqrt{2m},\sqrt m\), respectively.

For a single join compress left and right onto the constant unit vector and the normalized centered indicator of the marked vertex at that end. The block is of the form
\[
 \begin{pmatrix}m(\bar f_R-\bar f_L)&\sqrt{m-1}\,\beta\\
                 \sqrt{m-1}\,\alpha&0\end{pmatrix},
\]
where \(\alpha\) is the mean of the unmarked left values minus the marked value and \(\beta\) is the marked right value minus the mean of the unmarked right values. Pairing with \(m^{-1}\left(\begin{smallmatrix}1&\sqrt{m-1}\\\sqrt{m-1}&1\end{smallmatrix}\right)\) gives the desired difference. The dual nuclear norm is \(2\sqrt{m-1}/m\). For this separation \(D\), set the marked values to \(0,D\), the unmarked left values to \(1/\sqrt{m-1}\), the unmarked right values to \(D-1/\sqrt{m-1}\), and everything else to \(D/2\). The two means are \(D/2\), the compressed off-diagonals are one, and the two exterior blocks have norm one by summing squares. All other contrasts vanish on the central block.

For longer adjacency paths the gain from a marked endpoint to the next mean is at most \(p\) by the row or column norm. Successive means differ by at most \(1/m\) by testing both constant unit vectors. This proves the bound. For \(D=2p+(t-2)/m\) set the marked values to \(0,D\) and their peers to \(p,D-p\). On each of the two intervening paths give the first and last intermediate fibers the constant values \(p,D-p\), filling between by increments at most \(1/m\). The endpoint blocks have a single active row or column and the others are constant. If the two intermediate fibers coincide the two assigned values coincide as well. For the one-sided assertion use the forward length \(l\) alone. The return path can drop from \(D-p\) to \(p\), including across a single join. Clipped row and column tests still bound positive gains.

For incidence, each target differs from the preceding mean by at most \(p\). Hence two values in one fiber differ by at most \(2p\). With the first marked value pinned at zero, a next value \(z\ge0\) must satisfy
\[
 z^2+(m-1)(z-2p)_+^2\le1 .
\]
Its largest solution is \(s\), by substitution. Thereafter each mean or final target gains at most \(p\). We can use the forward direction for the shorter separation because the distance is symmetric and the cyclic base is translation invariant.

For equality on adjacent fibers set the first peers to \(a\), the target to \(s\), and all other values to \(a/2\). The input to the marked target has energy \(s^2+(m-1)(s-a)^2=1\), and all other head energies are at most one since \(a/2\le p,\ s-a/2\le1\). For \(t\ge2\) put \(D=s+(t-1)p\), mark \(0,D\), and set their peers to \(a,D-a\). Use constant values \(s,s+p,\ldots,D-p\) on the forward intermediate fibers. Along the other path read backwards from the first mark, use \(p,2p,\ldots,(t-1)p=D-s\), repeating the final value as needed. The two end blocks reduce to \(s^2+(m-1)(s-a)^2=1\) on an outgoing end and the inequalities \(|p-a|\le p,\ mp^2=1\) on an incoming end. All interior increments are at most \(p\). Finally (15) gives the one-sided incidence answer, with just the marked predecessor contributing initially and \(m\) equal predecessors at each further step. \(\square\)

**Completing the one-sided adjacency calculation.** For twins use \(l=g\) in \(2p+(l-2)/m\). The path upper bound still applies. Give all other peers of the marks value \(p\) and run the intermediate fibers from \(p\) to \(D-p\) as before. The starting positive block sees only the low mark and the final one sees only the high mark.

For a directed adjacent pair put
\[
 B=\frac{2}{\sqrt{m(m-1)}}+\frac{g-3}{m}.
\]
The answer \(D=d_A^+\) is the unique positive root of
\[
 D+\frac{m-1}{4}(D-B)_+^2=1 .
 \tag{18}
\]
To prove this, pin the marks at \(0,D\). Average over permutations fixing them in each fiber, then over reflection about the marked join combined with \(f\mapsto D-f\) and an exchange of the two marks. This preserves the gauge because it transposes the clipped block pattern. Thus left and right peers have values \(u,D-u\) and intermediate fibers are constant. On the return path, testing the \(m-1\) peers gives an initial rise above \(D-u\) and a final rise to \(u\) of at most \(1/\sqrt{m(m-1)}\) each. The other \(g-3\) rises are at most \(1/m\). Hence \(2u-D\le B\). The marked block has upper left entry \(D\) and two compressed off-diagonals \(\sqrt{m-1}(D-u)_+\). Replacing its nonnegative bottom right entry by zero only reduces its norm. The largest eigenvalue of this two-by-two matrix is at most one only if \(D+(m-1)(D-u)_+^2\le1\). This gives the upper bound (18). Conversely take \(u=(D+\min(D,B))/2\), and distribute the return rise \(2u-D\) monotonically between the indicated caps. All intermediate levels lie in \([D-u,u]\subset[0,D]\), so the marked vertices add no positive return entries. The central bottom right entry is zero and its norm is one, proving attainment.

## 7. Three weighted criteria

We use tail rows and write \(M=I+qA\). For a row vector of weights written as a column \(y\ge0\) of mass \(S>0\), finite minimax gives

\[
 v_q\le \frac{\max_j (M^\top y)_j}{S}.
 \tag{C1}
\]

A fact about equality will be used repeatedly. If \(y>0\), \(M^\top y\le S\mathbf{1}\) and \(v_q=1\), an optimal column probability \(x\) has \(Mx\ge\mathbf{1}\). Pairing with \(y\) forces equality in every row. Since \(M\equiv I\pmod q\), both its determinant and every entry of \(\operatorname{adj}(M)\mathbf{1}\) are \(1\bmod q\). Thus \(x=M^{-1}\mathbf{1}>0\), and pairing again forces \(M^\top y=S\mathbf{1}\). Conversely, the latter identity and \(M^{-1}\mathbf{1}>0\) suffice, since pairing shows that the inverse vector has mass one. This is the transposed version of the arithmetic argument in [Pillar 21, Theorem 2.3](../astra_datg21_channel_entropy_renyi_information_allq/report.md).

### Theorem 7. Three bounds for weighted CH

#### A one-sided commutator criterion and its equality case

Fix \(a>0\), put \(N=\sum_i a_i^2\), let \(d_j^-\) denote indegree and form the matrix

\[
 F_{ij}=A_{ij}(a_i-a_j)_+.
\]

This is the entrywise negative part of \([A,\operatorname{diag} a]\). Let \(r_j=\|Fe_j\|_2\). Write \(r=\|F\|_{\mathrm{op}}\) and \(\rho=\max_{i\to j}(a_i-a_j)_+\), with empty maximum zero. Write \(d_D\) for the directed shortest-path distance. It recovers \(\rho\) as the supremum of \((a_i-a_j)_+/d_D(i,j)\) over distinct reachable pairs, by telescoping and testing arcs. Then

\[
 v_q\le \frac1N\max_j\left[a_j^2+q\big(\sqrt{d_j^-}\,a_j+s_j\big)^2\right]
 \tag{C2}
\]

for any \(s_j\ge r_j\). In particular one may take \(r_j\), \(r\), \(\sqrt{d_j^-}\rho\) or the minimum of the last two. For the tail-incidence commutator the corresponding matrix of drops has one nonzero position per arc row at its head, so its operator norm is \(\max_j r_j\). If the right side of (C2) is at most one, weighted CH follows. On a strong graph for each of the displayed choices, equality \(v_q=1\) under this hypothesis occurs precisely when \(a\) is constant, all indegrees are \((n-1)/q\), and \(M^{-1}\mathbf{1}>0\). This includes all tight intervals.

**Proof.** Set \(y_i=a_i^2\). On the incoming coordinates at \(j\), the vector of predecessor amplitudes is bounded entrywise by \(a_j\mathbf{1}\) plus the vector of drops. Taking Euclidean norms and using the triangle inequality bounds \((M^\top y)_j\) by the corresponding bracket. Moreover any arc \(i\to j\) with \(a_i<a_j\) gives strict inequality in that column, since the vectors being compared are nonnegative. At equality all columns must bind by (C1) and the arithmetic observation. There is therefore no strict increase on a directed path. Strength forces constancy, and the remaining claims follow from the same observation. \(\square\)

#### Marked spectral actions and polynomial tests

Put \(R=MM^\top\), the row block of \(\mathcal D_M^2\). For any real polynomial \(P\) with \(y=P(R)\mathbf{1}\ge0\), \(S=\mathbf{1}^\top y>0\), put

\[
 b=\mathbf{1}^\top M^\top y,\qquad c=y^\top R y.
\]

Then

\[
 v_q\le\frac{b+\sqrt{(n-1)(nc-b^2)}}{n S}
       \le \frac{\sqrt c}{S}.
 \tag{C3}
\]

These numbers are available from the two constant vectors in the two chiral spaces, using matrix elements of powers of \(\mathcal D_M\) through order \(4\deg P+2\). The sign check on \(y\) can be performed in vertex coordinates. A sufficient scalar check is \(S\ge\sqrt{(n-1)(n\|y\|^2-S^2)}\). If the first bound in (C3) is at most one and \(y>0\), the equality criteria following (C1) apply. On a strong graph of order greater than one, even \(c\le S^2\) implies **strict** slack.

**Proof.** Let \(z=M^\top y\). Its sum is \(b\) and its squared norm is \(c\). Pair \(z-b\mathbf{1}/n\) with \(e_j-\mathbf{1}/n\) and use Cauchy–Schwarz. This gives the first upper bound and, with the sign reversed and \(z\) replaced by \(y\), the scalar sign check. The bound on the maximum is sharp given only the sum and squared norm, by taking the centered part along a positive multiple of \(e_j-\mathbf{1}/n\). The second inequality follows by Cauchy–Schwarz in two dimensions. In a strong nontrivial graph a positive coordinate of \(y\) contributes at least two positive coordinates to \(z\), so \(\max_j z_j<\sqrt c\). \(\square\)

There is a finite procedure for choosing the polynomial. Let \(m_i=\mathbf{1}^\top R^i\mathbf{1}\) and let \(s\) be the number of eigenvalues of \(R\) with nonzero projection of \(\mathbf{1}\) onto their eigenspace. For \(0\le k<s\), define

\[
 H=(m_{i+j+1})_{0\le i,j\le k},\qquad u=(m_i)_{0\le i\le k}.
\]

Then \(H\) is positive definite. Indeed its quadratic form is the sum of \(\lambda |P(\lambda)|^2\) times the positive spectral masses on these \(s\) points, all positive since \(M\) is invertible. A nonzero polynomial of degree at most \(k\) cannot vanish at all these points. The exact minimum of \(c\) at \(S=1\), prior to the sign check, is

\[
 \frac1{u^\top H^{-1}u},\qquad
 \operatorname{coeff}(P)=\frac{H^{-1}u}{u^\top H^{-1}u}.
\]

This follows by Cauchy–Schwarz in the \(H\)-inner product. If the minimizer fails the sign check, one may impose the linear inequalities \(P(R)\mathbf{1}\ge0\) in the quadratic minimization. The feasible sets of vectors are nested and stabilize at degree \(s-1\) by polynomial interpolation. This is a test on the cyclic subspace of the marked action. It requires neither the positivity of \(M^{-\top}\mathbf{1}\) used in [Pillar 33, Theorem 7](../astra_datg33_directed_random_matrix_theory_girko_and_typical_qfree_allq/report.md) nor the recovery of all singular directions.

#### A criterion from the first forms and the degree-two junk

For either triple define a simple undirected graph \(\Gamma\) by joining distinct \(i,j\) when

\[
 e_i\Omega^1_{\mathcal D}e_j\ne0\quad\text{or}\quad e_i J^2 e_j\ne0.
\]

For the tail-incidence triple these are exactly the pairs of rows of \(M\) with intersecting supports. The adjacency triple also joins pairs with a common predecessor. Write \(c_i=1+\deg_\Gamma i\), \(B=\sum_i c_i^{-1}\), \(C=\max_i c_i\). Then

\[
 v_q\le\frac{q-(q-1)/C}{B}.
 \tag{C4}
\]

Thus \(B\ge q-(q-1)/C\) suffices for weighted CH, with strict slack on strong graphs of order greater than one. A sufficient condition for strict slack using dimensions alone is

\[
 n^2\ge q\big(n+\dim\Omega^1_{\mathcal D}+\dim J^2\big).
 \tag{C5}
\]

For any nonempty \(U\subseteq V\), set \(B_U=\sum_{i\in U}(1+\deg_{\Gamma[U]} i)^{-1}\). One also has \(v_q\le q/B_U\). The corners are taken in the original graph before restricting to \(U\).

**Proof.** The degree-two computation gives, at a nonadjacent pair, one junk direction precisely when a common head exists for the tail-incidence triple, or a common head or common tail exists for the adjacency triple. The first forms give one direction at each ordered adjacent pair. Thus \(\{j\}\cup I(j)\) is always a clique. Order the vertices uniformly at random and select those that precede all their neighbors. The selected vertices form an independent set with inclusion probabilities \(p_i=1/c_i\). At most one vertex of each clique is selected, so

\[
 (M^\top p)_j=p_j+q\sum_{i\to j}p_i\le q-(q-1)p_j.
\]

This proves (C4). Equality at one under its hypothesis would force all columns to bind, since \(p>0\). Hence all \(c_i=C\) and \(1+d_j^-=C\) for every \(j\). This leaves no room for outgoing neighbors in \(\Gamma\), since opposite arcs are forbidden. This contradicts strength when \(n>1\). Next \(\sum_i c_i=n+\dim\Omega^1_{\mathcal D}+\dim J^2\) by the corner description. Cauchy–Schwarz now gives (C5). For the localized bound use the random ordering on \(U\) and extend the resulting probabilities by zero. Every incoming clique, including one for a column outside \(U\), still contains at most one selected vertex. \(\square\)

#### A cohomological version

For the incidence model put \(b_1=\dim H^1_{\mathcal D_1}\). One sufficient condition for strict slack is
\[
 n^2\ge q\left(3n-2c+2b_1+\sum_v d_v^-(d_v^--1)\right).
 \tag{C6}
\]
Indeed group all unordered pairs of incoming arcs by their two tails. For an adjacent pair keep all triangle equations in Theorem 3. For a nonadjacent pair with \(k>0\) common heads take \(k-1\) differences against a fixed head. This is a spanning list of exactly \(\sum_v\binom{d_v^-}{2}-\dim J^2/2\) equations. Its rank \(\rho=m-n+c-b_1\) cannot exceed its length. Rearranging bounds the expression in (C5) by the one in (C6). This also identifies the loss in the cohomological test as twice the number of linear dependencies in that list.

#### An unmarked spectral-action consequence

One can dispense with coordinates and with all differential ranks for a weaker test. Put
\[
 S_4=\tfrac12\operatorname{Tr}\mathcal D_A^4,\qquad
 T=\frac{\tfrac12\operatorname{Tr}\mathcal D_M^4-n-4q^2m-q^4S_4}{4q^3},
 \qquad m=\tfrac12\operatorname{Tr}\mathcal D_A^2 .
\]
Then
\[
 n^2\ge q\left(n+2m+S_4-\lceil m^2/n\rceil-2T\right)
 \quad\Longrightarrow\quad v_q<1 .
 \tag{C7}
\]
Indeed \(T\) counts transitive triples, once per choice of ordered source, middle and target. Expand the square of \(M^\top M=I+q(A+A^\top)+q^2 A^\top A\) under the trace. The quadratic term uses the absence of digons, and the cubic term counts common predecessors of adjacent labels. On the other hand
\[
 S_4=\sum_x(d_x^+)^2+\sum_{x\ne y}c^+(x,y)^2
 \ge\lceil m^2/n\rceil+2T+\dim J_1^2 .
\]
Here \(J_1^2\) denotes incidence junk. Each adjacent ordered pair contributes at least its common-head count and each missing pair at least its nonzero indicator. Now apply (C5). Thus even the *unmarked* actions have a strict sufficient region. Theorem 8 shows why no such spectral test, sound for strict slack, can contain every strict example.

### One prime family for all three tests

Let

\[
 Q=q+1,\quad K=4Q^2,\quad L=\lfloor 2K/(q-1)\rfloor,\quad n=K+L,\quad
 w=n-2,\quad b=w-q .
\]

Here \(8Q\le L\le2K\) and \((q-1)L>K\). Start with the increasing Hamilton cycle on \(0,\ldots,n-1\). Add \(i\to0\) for \(K\le i\le n-2\) and the arc \(w\to b\). We call \(K,\ldots,n-1\) the last block. A cycle avoiding zero must use \(w\to b\) and has length \(q+1\). A return through zero takes at least \(K+1\) steps. Thus the graph is strong and \(q\)-free. Its indegree and outdegree at zero differ, so the diagonal entries of \(A^\top A\) and \(AA^\top\) there certify nonnormality. The uniform row law fails since \(1+qL>n\).

A module is a set seen uniformly in both directions by every outside vertex. A module of size at least two avoiding zero has minimum \(j\le n-2\), whose outside predecessor hits no other positive vertex. A module containing zero and a positive vertex must contain \(n-1\), since otherwise its largest member hits an outside successor missed by zero. The pair \(0,n-1\) forces \(1\), and now each positive member forces its successor until the entire graph is included. This proves primeness.

The exact value has a short certificate. Set \(a_0=1/q\), \(a_{i+1}=(1-a_i)/q\) for \(0\le i<K\). All terms lie in \([(q-1)/q^2,1/q]\). Then

\[
 v_q=\left(\sum_{i=0}^K a_i\right)^{-1}<1.
\]

Indeed put \(x_i=a_i\) for \(0\le i\le K\), and put \(y_{K-1-i}=a_i\) for \(0\le i<K\), \(y_{n-1}=a_K\), setting all unlisted coordinates to zero. The cover \(Mx\ge\mathbf{1}\) binds in rows \(0,\ldots,K-1\) and each remaining row hits zero. The packing \(M^\top y\le\mathbf{1}\) binds in columns \(0,\ldots,K\). The remaining columns have load at most \(a_K\). Their equal total masses give the claim by scaling, and the displayed lower bound on the terms gives strict slack.

For (C2) use amplitudes \(f_0=1/L\) and

\[
 f_i=\max\{1/L,\min\{1,(K-i)/(2Q)\}\},\qquad i\ge1 .
\]

All drops are on the descending part of the cycle. Their matrix is a weighted partial permutation, so both the global operator norm and \(\rho\) equal \(1/(2Q)\). The squared mass is at least \(K-2Q\). In the scalar bound of (C2) the bracket at zero is at most \(1+qL/Q^2\le1+8q\), since \(f_0+\rho\le1/Q\). The extra predecessor of \(b\) causes no problem because \(f_b=f_0\) and \(d_b^-=2\). Every ordinary column is bounded by \(1+4q\). These bounds are strictly below \(K-2Q\), and the global operator bound is no larger.

For (C3) let \(H=1+qL\), \(h=qH\), \(\delta=q(Q+q)\), \(g=h+\delta\), \(t=Q^2+g\). Use the linear filter \(y=(tI-R)\mathbf{1}\). The vector \(M^\top\mathbf{1}\) equals \(Q\) except for \(H\) at zero and \(Q+q\) at \(b\). Consequently the entries of \(R\mathbf{1}\) are

| Vertices | Entry |
|---|---|
| \(0\) | \(H+qQ\) |
| \(1,\ldots,K-1\) | \(Q^2\) |
| \(b-1,b,w,n-1\), respectively | \(Q^2+h+q^2,\ Q^2+h+q,\ t,\ Q+h\) |
| Other vertices | \(Q^2+h\) |

Thus \(0\le y\le g\mathbf{1}\), with value \(g\) at \(1,\ldots,K-1\) and at most \(3qQ\) throughout the last block. For \(z=M^\top y\) we have \(z_j\le Qg\) outside \(0,b\), \(z_b\le2Qg\), and \(z_0\le g+3q^2LQ\le4Qg\). Hence

\[
 y^\top R y\le(3K+19)Q^2g^2<(K-1)^2g^2\le(\mathbf{1}^\top y)^2,
\]

where the middle inequality reduces to \(4Q^4-27Q^2+1>0\). Finally, for either triple the induced graph \(\Gamma[\{1,\ldots,K-1\}]\) is a path. Each such vertex has a distinct sole head and a distinct sole predecessor. Thus \(B_U\ge(K-1)/3>q\), proving the localized junk test.

The global test (C6) also succeeds. Here \(m=n+L\). Each of the \(L-1\) consecutive edges inside the last block, and the extra edge \(w\to b\), gives a transitive triangle with apex zero. They are independent because their edges away from zero are distinct. Hence \(\rho\ge L\). The antisymmetric cochain supported on \(0\to1\) is closed by Theorem 3, since that edge participates in none of the listed relations. Indeed zero has no other successor and one has no other predecessor. It is nonexact by its period on the Hamilton cycle. Thus \(b_1=1\). The parenthesis in (C6) is \(L^2+3K+2L+2\). Now
\[
 n^2-qL^2=K^2+L(2K-(q-1)L)\ge K^2>q(7K+2)\ge q(3K+2L+2).
\]
This certifies slack using only the order, indegrees, connectedness and first cohomology.

Even (C7) applies. We have \(\sum(d_i^+)^2=n+3L+2\). The only shared heads are zero and \(b\), with two tails \(b-1,w\) sharing both. Therefore the off-diagonal square sum is \(L(L-1)+2+4\), and \(T\ge L\) by the triangles just exhibited. Using \(\lceil m^2/n\rceil\ge n\) bounds the parenthesis in (C7) by \(L^2+3K+5L+8\). The same estimate works since \(K^2>q(13K+8)\).

Two obstructions delimit this example. First, if \(M^\top u=\mathbf{1}\) with \(u\ge0\), the equation at zero gives \(q\sum_{i=K}^{n-1}u_i\le1\). Yet any consecutive pair \(i,i+1\) in \(K,\ldots,b-1\) satisfies \(u_{i+1}+qu_i=1\), so two disjoint such pairs contradict that bound. Thus even the full inverse vector in Pillar 33's test fails positivity. Second, the cycle on \(b,\ldots,w\) has every vertex pointing to zero. Summing the GLMY transitive triangles with apex zero fills this directed cycle, as in [Pillar 1, §7.2](../astra_datg1_glmy_path_homology_and_directed_hodge_allq/report.md). A strictly positive closed cochain would integrate positively around that boundary, which is impossible. The example separates the stated sufficient conditions. It does not settle unrestricted weighted CH.

## 8. Simultaneous blindness for the adjacency, score and incidence triples

Recall that the incidence representation labels an arc by its tail. Write \(T_x,H_x\) for the tail and head copies of a vertex in the adjacency lift, so an arc \(x\to y\) gives an undirected link \(T_xH_y\). A matrix unit \([a,b]\) has row \(a\), column \(b\). Let \(R^k\) denote the represented space before division by junk.

**Theorem 8.** For every \(q\ge2\) there are two strong \(q\)-free digraphs, unrelated even by reversal, on which all three triples simultaneously agree in spectrum including multiplicities, hence in every spectral action, and in the dimensions of \(R^k,J^k,\Omega^k\) in *every* degree. Their values are
\[
  1,\qquad \frac{q+\beta_q}{q+1}<1 .
\]
The coincidence concerns numerical invariants. The represented coordinate projections retain more information.

**Proof.** Put \(g=q+1\), \(n=2q+1\). Use the two children of [Pillar 33, Theorem 8](../astra_datg33_directed_random_matrix_theory_girko_and_typical_qfree_allq/report.md). We specify the augmentation because the earlier orthogonal switch alone gives no incidence or junk comparison. Keep the core \(C=I(n,2)\) and the four vertices \(S=\{s_0,s_1,s_2,s_3\}\), all sending to 1 and 2. At the three additional core targets \(0,3,4\) take incoming subsets among \(S\) equal to \(L_i=\{s_0,s_i\}\), \(i=1,2,3\), respectively, in child zero and their complements in child one. Denote the chosen pairs by \(F_i\). Add an independent set \(P\) with no incoming arcs inside the child. Its out-neighborhoods are exactly
\[
  O(w_j)=(C\setminus\{j\})\cup S\quad(j\in C),\qquad
  O(w_*)=C,\qquad O(p_i)=C\cup(S\setminus F_i)\quad(1\le i\le3).
\]
There are no further internal arcs. Call these children \(K_b\), \(b=0,1\). Put \(h=2n+8\), \(r=n+4\), \(X_b=C_g[K_b,\ldots,K_b]\), \(N=gh\). Between consecutive fibers take all arcs in the forward direction. These graphs are strong. A directed cycle inside a fiber stays in the core, and any other cycle uses at least \(g\) joins. Every vertex has positive internal outdegree and precisely the \(r\) non-\(P\) vertices in each fiber have positive internal indegree. Thus \(\delta^+>h=\delta^-\) in both graphs, excluding a reversed isomorphism.

The earlier child values \(1,\beta_q\) persist. In the notation of the cited theorem, for core adjacency \(B\), let \(R=(I+qB)^{-1}\), \(a^t=q(e_1+e_2)^tR\), \(t=1/(n\max a_j)\), \(\beta_q=(1+t/n)^{-1}\). For clarity, the certificates from that theorem on \(C\cup S\) are as follows. Choose \(j_*\) maximizing \(a_j\). In child zero both vectors are uniform on the core and zero elsewhere. In child one the cover on \(C\) is \(\mathbf{1}/n+tRe_{j_*}\) and the packing there is \(\mathbf{1}/n-ta\). The packing also has mass \(t\) at \(s_0\), with all other entries off the core zero. Both have total mass \(1+t/n\). We use their feasibility from the cited theorem. These covers and packings extend by zeros on \(P\). Indeed the cover \(x\) is supported on \(C\) and \((I+qB)x\ge\mathbf{1}\). For any excluded \(j\) some core row avoids \(j\), and all row coefficients are at most \(q\), giving \(q\sum_{u\ne j}x_u\ge1\). The new packing loads vanish since no old vertex sends to \(P\). Spreading the normalized strategies equally over the \(g\) fibers adds \(q/g\) to either score and divides internal scores by \(g\). This proves the values and excludes ordinary isomorphism.

On each \(S\) the rational orthogonal reflection \(U=\mathbf{1}\mathbf{1}^t/2-I_4\) fixes constants and takes the indicator of each pair to that of its complement. Extended by identity elsewhere and repeated over the fibers, it conjugates the two adjacencies, including the new rows. Thus it also conjugates their scores. The total internal degree on \(S\) is constantly \(n+5\), because each optional outgoing incidence is paired with a complementary incoming one. Outside \(S\) the total degrees agree pointwise. Consequently the same orthogonal change conjugates the underlying Laplacians. Edge counts agree, so this proves all three spectral assertions including zero modes.

### The incidence calculus

Every ordered pair of distinct nonadjacent labels within a fiber has a common successor and a common predecessor via the joins. In different fibers, two labels with a common successor necessarily belong to neighboring fibers and hence are adjacent. Thus the second junk dimension is exactly the count of ordered nonedges within fibers. This also holds for the adjacency triple, since two labels with a common predecessor obey the identical restriction. In the incidence representation the dimensions of \(R^{2k-1},R^{2k}\), \(k\ge1\), are \(2|E|,N+\sum_v(d^-_v)^2\). The off-label graph is a disjoint union of stars, and even length gives the center units and all leaf-to-leaf units. The square sum agrees by orthogonal conjugacy fixing constants.

For every arc \(u\to v\) there is another \(u'\to v\) with \(u'\ne u\) nonadjacent to \(u\). For a join choose a nonneighbor in the same fiber as \(u\). A core vertex \(j\) uses \(w_j\), an \(S\) vertex uses \(w_*\), a \(P\) vertex uses another member of \(P\). For an internal arc use the same choices in the first two cases, and in the last case use any other precursor hitting \(v\), available in abundance from the \(w_j\). The second junk element at \((u,u')\) multiplied by the one-form for \((u',v)\) picks out the leaf \(u\to v\) to center \(v\) unit. Its adjoint is killed as well. Thus \(\Omega^3=0\) and all higher quotients vanish.

### The adjacency and score calculi

On the bipartite lift use \(3g\) types, namely \(T_i\) for all tails in fiber \(i\), \(H_i^+\) for the heads of internal positive indegree there, \(H_i^0\) for the remaining heads. The links of types are \(T_i\sim H_i^+\) internally and \(T_i\sim H_{i+1}^+,H_{i+1}^0\) externally. Every vertex has a neighbor in each prescribed adjacent type. At length two every possible type block is full. Indeed same-fiber pairs use a common external neighbor, while a walk between consecutive fibers uses one complete link and one internal link. Fullness persists by induction, extending from the final vertex backwards by one edge. Every legal alternating word of positive length represents a single matrix unit, since there are no digons. Thus \(\dim R^k\), \(k\ge2\), is the sum of products of the type sizes \((h,r,h-r)\) over ordered blocks in the Boolean \(k\)-th power of this type graph, common to both examples. Degree one is immediate. Second junk was counted above.

We give the degree-three computation explicitly. Write \(c^+(x,y),c^-(x,y)\) for the numbers of common successors and predecessors in the full graph. In a differential of a kernel combination of length-two words the two end insertions cancel, leaving insertion in the first gap with sign minus and in the second with sign plus. Words having a missing edge contribute just products of second junk with one-forms, by the Leibniz rule for the split at that gap. Other generators of the kernel consist of directed two-steps and their reverses, and differences of valid words representing the same unit. For \(x\to p\to y\) the interior contribution is
\[
 (c^-(p,y)-c^+(x,p))[T_x,H_y].
\]
For \(x\to p\leftarrow y\) it is
\[
 -c^-(x,p)[H_x,T_y]+c^-(p,y)[T_x,H_y],
\]
and for \(x\leftarrow p\to y\) interchange \(T,H\) and \(+,-\) on the superscripts of the counts. These formulas follow by choosing the inserted common neighbor, with the unchanged link forcing the chirality. The reversed directed path contributes in the opposite chirality. For a single valid word the displayed interior expression is used only in differences.

Consider an ordered unit \([T_x,H_y]\) and the offset of the fiber of \(y\) from that of \(x\), modulo \(g\). The possible offsets are \(a-b+c\) with \(a,b,c\in\{0,1\}\) recording the three internal or external links. The transposed units are covered by taking adjoints.

* Offset \(+1\) is killed by the nonadjacent sibling argument above. Here the second junk at \((u,u')\) has nonzero tail coefficient and multiplication by the one-form selects that coefficient. For offset \(+2\) take a directed two-step through any \(p\in P\) in the intervening fiber. The two counts are the internal indegree and outdegree of \(p\), hence different.
* In one fiber, each distinct pair of labels has a third label adjacent to exactly one. For two core labels, or a core and an \(S\) label, use \(w_j\) excluding the chosen core label. For two \(S\) labels the three \(p_i\) distinguish them. For one \(P\) label and one non-\(P\) label use another precursor hitting the latter. For two \(P\) labels use their distinct out-neighborhoods and the absence of incoming internal arcs at \(P\). Thus either a left or a right product of second junk by the distinguishing edge kills at least one of \([T_x,H_y],[H_x,T_y]\), since both coefficients of a within-fiber nonedge junk element are positive up to a common sign. Every such pair also has either a common internal successor or a common internal predecessor. Two non-\(P\) labels have a common predecessor \(w_j\) avoiding neither. When a label belongs to \(P\), the two have a common core successor since that precursor hits all but at most one core vertex and the other vertex hits at least two. Take the difference between the corresponding internal valid word and a word through an external common neighbor of the same kind. Both coefficients of its interior differential are nonzero, as same-fiber counts are at least \(h\) and neighboring-fiber counts strictly less than \(h\). Hence both units die.
* For \(x=y\) in one fiber, use an internal and an external successor in the same way. This gives the difference of the two opposite units up to a nonzero scalar. There is no further diagonal junk. Products from a missing link would require the same label pair to be both adjacent and nonadjacent, a directed two-step cannot return, and both displayed valid-word formulas have opposite equal-magnitude coefficients on the diagonal. Thus precisely one dimension per label survives.
* For offset \(-1\) distinct modulo \(g\) from \(+2\) the only possible pattern is \(010\), so the units exist exactly for \(x\) in fiber \(i\) and \(y\) of positive internal indegree in \(i-1\). No product using second junk reaches them, since its endpoints are in one fiber and the remaining forward link cannot shift by \(-1\). There is no directed two-step from \(x\) to \(y\), and the opposite directed path contributes only in opposite chirality. For \(x\to p\leftarrow y\) the intermediate \(p\) lies in \(i\), giving \(c^-(p,y)=d^-_{K_b}(y)\). For \(x\leftarrow p\to y\) the intermediate lies in \(i-1\), giving \(c^+(x,p)=d^+_{K_b}(x)\). Neither coefficient varies with \(p\), so the coordinate of the differential of every kernel difference is zero. These units all survive independently.

Consequently
\[
 \dim\Omega^3=N+2ghr\,\mathbf{1}_{g\nmid 3}.
\]
A diagonal surviving class annihilates any one-form on either side, since one can replace it by the opposite unit, whose chirality makes that product zero. For a length-four alternating word beginning in a tail, survival of the first and last triple would therefore require a reverse offset in each, reading the last triple backwards. With link bits \(a,b,c,d\) this requires \((a,b,c)=(d,c,b)=(0,1,0)\), impossible. For a word beginning in a head the same argument reads the first triple backwards and the last forwards, again forcing conflicting bits. Thus \(\Omega^{\ge4}=0\). The score commutators scale those of adjacency by \(q\), so the proof covers both. \(\square\)

## 9. Verification and scope

Run the following from the repository root.

```bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg47_noncommutative_geometry_connes_spectral_triples_allq/verify_astra_datg47.py
```

The script uses Python integers and rational numbers. It requires no third-party package. Its checks separate the two kinds of exactness used here.

* **Linear algebra.** Integer trace powers and Newton identities give the complete characteristic polynomial, including the rectangular zero factor. Cyclic convolution checks the Fourier moments. Fiber restrictions and rank-update determinants test regular and irregular substitutions. Fraction-free elimination on (4)–(5) is checked against a second implementation that inserts labels directly in regular words. The interval tests cover both parities, the wrap identification and each branch of the degree table. A transitive triangle and a fork test the two alternatives of Theorem 4 through degree nine.
* **Distances.** Unit flows and shortest-path potentials give matching rational LP certificates. For operator balls the script tests rational positive semidefiniteness by Schur complements, factored primal and dual witnesses of (10), the eikonal constraints, and selected exact evaluations in (16)–(18). For example the squared norm at unit separation in (16) is the unique root above one of \(16X^2-24X+1\). The code checks its trace, determinant, isolating signs and complementary block. It never replaces an irrational distance by a rounded rational equality. It does not implement a general real quantifier eliminator. The full interval and substitution answer (10)–(12) is a finite algebraic specification. The cycle, two-step jump, arrival recursion and equal-fiber evaluations are more explicit.
* **Weighted tests.** The code checks the prime family at three cutoffs, including pair closures for the smallest graph, the two optimal strategies, the commutator bounds, the marked polynomial and moment minimization, the junk corners, the first cohomology rank, the unmarked fourth moments and both obstructions. For the two switches it checks actual arc lists, strength, short returns, conjugation, both strategies and degree-three junk by elimination in the two possible chiral coordinates. The smaller pair also receives a direct comparison of all three characteristic polynomials and moment lists.

The following are finite regression data. The columns \(R^2,J^2,R^3,J^3\) refer to adjacency and denote dimensions in either member of the pair.

| Order | Cutoff | First value | Second value | \(R^2\) | \(J^2\) | \(R^3\) | \(J^3\) |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 54 | 2 | 1 | \(74/75\) | 4860 | 378 | 5832 | 5778 |
| 180 | 5 | 1 | \(308543905/308958936\) | 27000 | 2340 | 37800 | 32220 |

The universal statements rest on the proofs above. The verifier is a finite audit, without Lean certification. In particular the blindness theorem separates equality from strict slack within weighted CH. It gives no pair straddling one. The forward edge distance still determines the full digraph from its unit pairs, and the criteria here provide no argument that every \(q\)-free digraph admits any one of their certificates.
