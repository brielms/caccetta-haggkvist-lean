# Directed sheaves at the girth cutoff

**DATG 32 · Extension groups, descent, and the role of the generating arcs**  
*Throughout, \(q\) is an arbitrary integer at least two.*

## Abstract

The category of directed paths modulo squares and short shortcuts admits two different sources of high extensions. In a substitution, reduced homology of the fibre nerves can link positive-degree extensions on the base indefinitely. We give a formula for the extension groups and an exact cycle test for infinite global dimension when the inputs have finite global dimension. In the prime cylinders of Pillar 20 a cyclic group algebra splits off centrally. The complementary algebra has global dimension two. Consequently the cylinders have infinite global dimension precisely in the modular characteristics. Their vertex Ext groups vanish above degree two in every characteristic.

We compute the polynomial order of a tight interval, distinguish direct image from descent for voltage covers, and give a weighted Caccetta–Häggkvist criterion using images of probability simplices under flat positive maps. The criterion allows overlapping subsets in its hypotheses. At positive equality those subsets give a partition and the quotient is a tight interval. Rank two succeeds on strong primes on which rank one fails even with auxiliary ordered labels. Finally, permuting two types of fibres over a fixed directed cycle produces Morita equivalent algebras with nonisomorphic path categories, different minimum degrees and different game values.

These are conditional CH results and structural computations. The unrestricted conjecture remains open here. The [exact verifier](verify_astra_datg32.py) checks finite instances independently of the proofs.

## 1. Objects and conventions

Let \(D\) be a nonempty finite simple loopless digraph. Write \(V=V(D)\), \(n=|V|\), \(O(x)=\{y:x\to y\}\), \(A_{xy}=[y\in O(x)]\), \(M=I+qA\), \(g=q+1\). We assume **\(q\)-freeness**, the absence of a positive closed walk of length at most \(q\). A shortest such walk would be a cycle. In particular there are no digons. Put
\[
 v_q(D)=\max_{w\in\Delta_V}\min_x(Mw)_x
       =\min_{\mu\in\Delta_V}\max_z(\mu^\top M)_z ,
 \qquad \Delta_V=\{w\ge0:\ \textstyle\sum_x w_x=1\}.
\]
We use finite minimax. The weighted target is
\[
          \min_x\{w_x+q w(O(x))\}\le W=w(V) \quad (w\ge0),          \tag{1}
\]
equivalently \(v_q(D)\le1\). At unit weights this gives \(n\ge q\delta^++1\). We use the question's vertex-weight convention. The similarly named soft-kernel predicate in [the Lean core](../../../LeanCH/DATG/Core.lean) has a different domain.

### 1.1. Flatness and the coefficient category

Use [Pillar 20, Theorems 1–2 and (4)](../astra_datg20_directed_homotopy_dspaces_fundamental_cat_allq/report.md) for the directed realization \(\square_q(D)\), its vertex fundamental category \(C=C_q(D)\), the interval computation and substitution. Explicitly, objects are vertices. Words are composable arcs, subject to contextual replacements
\[
 (x,u,y)=(x,v,y),\qquad
 (x_0,\ldots,x_j)=(x_0,x_j)\quad
 (2\le j\le q,\ x_0\to x_j).                                      \tag{2}
\]
A positive word stays positive. The presentation is finite. Hom sets can be infinite. We write words in traversal order, and use the algebra convention \([b][a]=[a\text{ then }b]\). Noncomposable products vanish. The unit is \(\sum e_x\), with \(e_x\) the empty path at \(x\).

Over a field \(K\) set
\[
 \mathrm{Shv}_q(D)=\mathrm{Fun}(C,\mathrm{Vect}_K)
          \simeq K[C]\text{-}\mathrm{Mod},\qquad
 \mathrm{CoShv}_q(D)=\mathrm{Fun}(C^{op},\mathrm{Vect}_K).
\]
The equivalence takes the direct sum of stalks, with inverse \(L\mapsto(e_x L)_x\). Flatness means precisely the arc matrix identities (2). It imposes no invertibility. Kernels, cokernels and exactness are objectwise. Write \(P_x=K[C(x,-)]\), \(S_x\) for the one-dimensional vertex module with all positive arrows zero, and \(\mathbf k\) for the constant line with identity maps. Both \(S_x\) and \(\mathbf k\) make sense even in the presence of positive idempotents. Evaluation is represented by \(P_x\), and its right adjoint sends a space \(W\) to \(W^{C(-,x)}\). Taking sums of representables or products of coinduced spaces gives enough projectives and injectives.

The bounded derived category is obtained by inverting quasi-isomorphisms of bounded complexes. All module Ext groups below are taken in this full coefficient theory. We distinguish the bounded category of the finite-dimensional heart, denoted \(D^b(\mathrm{shv}_{q,\mathrm{fd}})\), and the perfect category of bounded complexes of finitely generated projectives. We do not assume full faithfulness of the comparison functor from the finite-dimensional derived category. Right derived images in general take values in \(D^+\). A bounded input can have unbounded cohomological image.

For comparison, take the face poset of nonempty directed flags, ordered by subflag inclusion. With opens the upward sets its cellular constructible sheaves are covariant diagrams on this poset. Sending a flag to its last vertex defines a functor to \(C\), using an arc or identity for each inclusion. Functoriality is the triangle relation. Pullback is exact. The flag poset alone does not impose a bare diamond or a chordless longer shortcut. The same diagram convention applies to incidence posets. For example, the sets of vertices within forward distance \(r\) of a centre, ordered by inclusion, form a poset after equal sets are identified. Keeping duplicate labels instead yields a preorder. No choice of a canonical transport between ball centres is implicit. The cellular differential of [Pillar 9, §§2–3](../astra_datg9_directed_sheaves_and_gammoids_allq/report.md) is useful before imposing (2).

### 1.2. Cohomology and size

A normalized projective resolution of \(U\) has term
\[
 \bigoplus_{x_0\xrightarrow{a_1}\cdots\xrightarrow{a_j}x_j}
 P_{x_j}\otimes_K U(x_0),                                         \tag{3}
\]
over nonidentity arrows. Faces apply \(U(a_1)\), compose consecutive arrows, or precompose the representable by \(a_j\), with alternating signs. Its augmentation is evaluation. At a test object, a generator has an extra final arrow to that object. Moving this last arrow into the string and appending the identity gives the extra degeneracy, with sign \((-1)^{j+1}\), zero on a degenerate extension. The last face gives the identity and all other faces cancel against the homotopy of the boundary. This proves exactness, including the augmented term. The cochains after applying \(\operatorname{Hom}(-,Z)\) are products of \(\operatorname{Hom}_K(U(x_0),Z(x_j))\).

In particular
\[
  H^j(C;Z)=R^j\!\lim_C Z=\operatorname{Ext}^j_C(\mathbf k,Z).        \tag{4}
\]
This is nerve cohomology with terminal-vertex coefficients, equivalently the Baues–Wirsching natural system taking \(f\) to \(Z(\operatorname{target}f)\), with postcomposition acting through \(Z\). General natural systems have more coefficients. For the comparison with Gabriel–Zisman cohomology see [Gálvez-Carrillo, Neumann and Tonks](https://arxiv.org/abs/1208.2889). With constant coefficients the chain model is the nerve, including arbitrarily long composable strings. The GLMY chains of [Pillar 1, §1](../astra_datg1_glmy_path_homology_and_directed_hodge_allq/report.md), the truncated quiver algebra of [Pillar 3, §4](../astra_datg3_quiver_path_algebra_nullstellensatz_modq_allq/report.md) and the filtered reachability chains of [Pillar 13, §§1–3](../astra_datg13_directed_persistance_magnitude_homology_and_spectral_sequences_allq/report.md) have different differentials or relations. No identification of their higher groups is used.

With a universe convention for large categories, the literal group in the question is always
\[
                       K_0(D^b(\mathrm{Shv}_q(D)))=0.              \tag{5}
\]
Indeed the degreewise countable sum \(Y\) of copies of a bounded complex \(X\) remains bounded and \(X\oplus Y\simeq Y\). For either heart the alternating cohomology class gives the inverse to the map from its Grothendieck group by truncation triangles and the long exact sequence. The finite-dimensional group is free on simple isomorphism classes by finite length. For the perfect category the corresponding description is the split group of finitely generated projectives, by taking alternating terms of complexes. These distinctions will matter even on a bare cycle.

## 2. The polynomial order of the tight interval

**Theorem 1.** For \(I(n,d)\) with steps \(1,\ldots,d\) on \(\mathbb Z/n\), \(n=qd+1,\ d\ge1\), put \(\Lambda=K[C_q(I(n,d))]\). Index rows by targets, columns by sources, starting at zero. Then
\[
 \Lambda=\bigoplus_{x,y} E_{yx}\,t^{[y<x]}K[t]\ \subset M_n(K[t]),
 \qquad \mathrm{gldim}\,\Lambda=1.                                \tag{6}
\]
The order has rank \(n^2\) over its centre and infinite dimension over \(K\). The variable \(t\) is a full lap. One can grade a monomial \(E_{yx}t^a\) by \(an+y-x\). The vertex Ext dimensions in degrees zero and one are \([x=y]\) and \([y=x+1\bmod n]\), respectively. For arbitrary \(U,Z\), writing \(u_i,z_i\) for the unit-step maps, the entire derived Hom is the two-term complex
\[
 \bigoplus_i\operatorname{Hom}(U_i,Z_i)
 \xrightarrow{\ (f_i)\mapsto(z_i f_i-f_{i+1}u_i)_i\ }
 \bigoplus_i\operatorname{Hom}(U_i,Z_{i+1}).                       \tag{7}
\]
Thus the finite-dimensional Euler form is \(\sum_i \dim U_i(\dim Z_i-\dim Z_{i+1})\). For \(L=z_{n-1}\cdots z_0\) the category cohomology is \(\ker(L-1),\operatorname{coker}(L-1),0,\ldots\). Moreover
\[
 HH^0(\Lambda)=K[t],\qquad HH^1(\Lambda)=K[t]\cdot t\partial_t,
 \qquad HH^{\ge2}(\Lambda)=0.                                     \tag{8}
\]
The finite-dimensional derived Grothendieck group has one generator per vertex and one per monic irreducible \(f\in K[t]\) other than \(t\). The perfect group is \(\mathbb Z^n\).

*Proof.* Pillar 20 identifies arrows with nonnegative advances, added under composition. This is the free quiver on the unit cycle. Advance \(h\) out of \(x\) goes to \(E_{yx}t^{\lfloor(x+h)/n\rfloor}\), \(y=x+h\bmod n\). The carries add, giving exactly (6). A central matrix must be diagonal by the \(e_i\) and scalar by the unit arrows.

Write \(E=\bigoplus K e_i\) and \(U_1\) for the \(E\)-bimodule of unit arrows. The bimodule resolution is
\[
 0\longrightarrow\Lambda\otimes_E U_1\otimes_E\Lambda
 \longrightarrow\Lambda\otimes_E\Lambda\longrightarrow\Lambda\to0,
\]
with first map the difference of the two multiplications. For each word the middle basis consists of its cuts and the left basis of consecutive pairs of cuts. This is the augmented chain complex of a line segment subdivided by the letters. The terms are projective bimodules by the vertex decomposition. It splits as a resolution on the right, so tensoring with a left module and applying Hom proves (7). A unit arrow gives a nonzero vertex extension. With \(U=\mathbf k\), eliminate \(f_1,\ldots,f_{n-1}\) successively using the first \(n-1\) equations. The remaining map is \(L-1\).

Bimodule Hom gives \(K[t]^n\to K[t]^n\), cyclic differences after factoring the corresponding arrow from each target entry. The sum map identifies the cokernel with \(K[t]\). A derivation scaling one unit arrow by a polynomial \(p(t)\) differentiates the central lap to \(t p(t)\). This realizes the displayed identification in every characteristic, without dividing by \(n\).

On a finite simple the central lap acts either by zero or invertibly. At zero the arrow ideal acts nilpotently, giving just the vertex simples. In the invertible case all unit arrows are isomorphisms, and transporting around the cycle leaves one simple \(K[t,t^{-1}]\)-module, classified by \(f\) as stated. For the perfect group, order path terms in a finite sum of representables by length and then summand. In a submodule choose, for each summand that occurs as a leading term, a monic vector of shortest such leading length, projected to its endpoint. Its prolongations have distinct leading terms and cover every possible leading term in that summand because continuation along the cycle is unique. Reduction strictly decreases the order and terminates. Thus the submodule is a direct sum of representables. In particular this applies to projective summands. Pairing with vertex simples proves independence. \(\square\)

The same computation applies to every \(n>qd\). It extends the filled degree-one calculation in Pillar 9 to arbitrary matrices and all degrees. The variable grading in (6) measures unit advance. The original generators can have several different advances.

## 3. Direct image, base change and descent

**Theorem 2.** For a functor \(p:X\to B\) between the path categories here, and a diagram \(Z\) on \(X\),
\[
 \begin{split}
 (R^s p_* Z)(i)&=H^s(i\downarrow p;Z\circ\mathrm{pr})
              =\operatorname{Ext}^s_X(p^*P_i,Z),\\
 E_2^{r,s}&=\operatorname{Ext}^r_B(U,R^s p_*Z)
        \ \Longrightarrow\ \operatorname{Ext}^{r+s}_X(p^*U,Z).
 \end{split}                                                       \tag{9}
\]
Here \(p_*\) is right Kan extension. Setting \(U=\mathbf k\) gives Leray. In a strict pullback along a discrete opfibration \(a:B'\to B\), with maps \(p':X'\to B'\), \(b:X'\to X\), we have \(a^*Rp_*Z\simeq Rp'_*b^*Z\).

For a substitution \(X=C_q(G[H_i])\), put \(B=C_q(G), F_i=C_q(H_i)\) and let \(p\) suppress internal words. The comma category in (9) has a copy of \(F_j\) over **each** \(\beta:i\to j\). From the copy at \(\beta\) to that at \(\beta'\) there is, for each pair of objects, one external arrow per positive \(\gamma\) with \(\beta'=\gamma\circ\beta\), in addition to internal arrows in the same copy. Its coefficients are the corresponding maps of \(Z\). This gives a calculation wholly in terms of the input categories and the diagram.

For a regular voltage cover \(\pi:\widetilde C\to C\) satisfying (2) in the voltage group \(\Gamma\),
\[
 (R\pi_*Z)(x)=\prod_{s\in\Gamma} Z(x,s)\quad\text{in degree zero},
 \qquad
 H^r(\Gamma;H^s(\widetilde C;\pi^*F))
        \ \Longrightarrow\ H^{r+s}(C;F).                            \tag{10}
\]
The spectral sequence in (10) starts at \(E_2\). One may replace \(\pi^*F\) by an equivariant diagram and \(F\) by its descent. Without descent data the group cohomology expression need not be defined.

*Proof.* Restriction is exact, so its right adjoint sends injectives to injectives. Evaluation and adjunction give the Ext expression. In (3) for \(p^*P_i\) a generator has one extra choice \(i\to p(x_0)\). The other comma labels along the string are then forced. The differentials agree, giving the pointwise formula and its functoriality by precomposing the labels. Apply the two filtrations to \(\operatorname{Hom}_B(P_\bullet(U),p_*I^\bullet(Z))\). Projectivity and preservation of injectives give the two sides of (9). This is a first-quadrant construction, with finite filtration in each total degree. For general background see [André spectral sequences](https://arxiv.org/abs/1112.3996) and [Stacks, Tag 015N](https://stacks.math.columbia.edu/tag/015N).

The functor \((i'\downarrow p')\to(a i'\downarrow p)\) is an isomorphism by unique lifting of arrows starting at \(i'\), then of their continuations. This proves base change on the complexes. The substitution description follows directly from Pillar 20 (4). In particular a positive base endomorphism contributes its own copy, even at the original base object. Replacing the comma categories by ordinary fibres would generally change the answer.

Use the voltage convention of [Pillar 8, §2](../astra_datg8_directed_zeta_functions_and_dynamical_entropy_allq/report.md), with right sheet transport \(s\mapsto s a_e\) and left deck action. By [Pillar 20, §5.1](../astra_datg20_directed_homotopy_dspaces_fundamental_cat_allq/report.md), (2) on voltages gives unique lifts of morphisms with either specified end. Conversely a mismatched disk already prevents this lifting description. Every lifted relation projects to a base relation, since a short closed projection is excluded. Each \((x\downarrow\pi)\) is a disjoint union over initial sheets, with initial objects the identity lifts. This gives the product in (10) and its exactness. Transport of a tuple along \(f:x\to y\) sends its \(s\) entry by the lifted map to the \(s a_f\) entry, where \(a_f\) is the voltage of \(f\).

For descent use the cochains (3)–(4) upstairs. Their invariants are precisely the cochains downstairs, by unique lifting of every string. Each cochain space is coinduced from a vector space, by choosing one lift of each base string and allowing arbitrary functions on the deck group. It is acyclic for invariants since coinduction is right adjoint to exact forgetful restriction and vector spaces are injective. Resolve the trivial group module by free modules and take Hom into these cochains. Taking group cohomology first leaves just the invariant complex. Taking category cohomology first gives (10). Equivariant descent itself is obtained by identifying the stalks in each free transitive sheet set using equivariance. \(\square\)

**Two rank calculations.** First let the base be a complete bipartite orientation with \(m\) sources, each sending to every sink. Use discrete source fibres of sizes \(a_i\), and discrete sink fibres of total size \(b\). Put \(a=\sum a_i\), with both parts nonempty. Over source \(i\) the comma nerve is the graph \(K_{a_i,b}\). At each sink it is the discrete fibre. The constant coefficient diagram \(R^0\) restricts one constant at each source to every target sheet. Its differential is incidence of \(K_{m,b}\). The \(R^1\) stalks occur only at sources. Hence the only possibly nonzero ranks are
\[
              (e_{00},e_{10},e_{01})=(1,(m-1)(b-1),(a-m)(b-1)).
\]
They add on the first diagonal to \((a-1)(b-1)\), as required by the graph upstairs.

Second, take the degree-\(l\) cover of the directed \(n\)-cycle by the \(ln\)-cycle, \(n>q\), with constant field coefficients. Rotations act trivially on the two one-dimensional cohomology groups by (7) and the sum of edge entries. If \(\operatorname{char}K\mid l\), the cyclic resolution below gives one copy of \(K\) at every position of rows 0 and 1 in (10). All
\[
                       d_2^{r,1}:K\longrightarrow K
                          \quad(r\ge0)
\]
are isomorphisms. Indeed every target has total degree at least two, there are no later differentials and the abutment vanishes there. In the other characteristics only column zero survives on \(E_2\). Exact pushforward is consistent with a nonzero transgression.

## 4. A substitution formula for Ext

The marks in this section are reduced nerve chains. This parallels the use of orthogonal contrasts in [Pillar 1, §4](../astra_datg1_glmy_path_homology_and_directed_hodge_allq/report.md) but works on all composable morphisms and over any field.

Fix the substitution of Theorem 2. The input from Pillar 20 is
\[
 X(x,y)=
 \begin{cases}
 F_i(x,y)\ \sqcup\ B^+(i,i)& x,y\in H_i,\\
 B^+(i,j)&x\in H_i,\ y\in H_j,\ i\ne j .
 \end{cases}                                                       \tag{11}
\]
Here \(B^+\) consists of nonidentities. In any composition with an external factor one multiplies the base labels and keeps the actual ends. An internal arrow in such a product has base label identity. This describes a lax diagram of profunctors and explains why ordinary fibre cohomology alone does not suffice.

Call the extension of an \(F_i\)-module \(U\) by zero, killing **all** external maps, \(J_iU\). It is a diagram by positivity of composites. The second kind of coefficient is \(p^*L\) for a base module \(L\). At vertex \(i\) of \(B\) let \(s_i\) be the base vertex simple. Use the following graded spaces
\[
 \begin{array}{ll}
 W_i=\widetilde H_*(N F_i;K),&
 G_{ij}=\operatorname{Ext}^{>0}_B(s_i,s_j),\\
 A_i(U)=\operatorname{Ext}^*_{F_i}(U,\mathbf k),&
 D_i(Z)=\operatorname{Ext}^*_{F_i}(\mathbf k,Z),\\
 L_i(L)=\operatorname{Ext}^*_B(L,s_i),&
 R_i(L)=\operatorname{Ext}^*_B(s_i,L).
 \end{array}                                                       \tag{12}
\]
Here \(N F_i\) denotes the nerve of the nonempty fibre category. Reduced degree zero is permitted. Write \(W_i^\vee\) for the degreewise dual, **retaining** degrees. Products of graded factors below add degrees.

**Theorem 3 (extension groups).** The following rules compute the indicated Ext groups. In the locally finite setting one takes a direct sum over the displayed choices and a tensor product of the factors in a row. The exact arbitrary-size interpretation is given immediately below.

Choose a possibly empty list of marks \(i_1,\ldots,i_h\), with repetitions allowed. Insert a factor \(W_{i_a}^\vee\) at each mark. The marks and any fixed internal endpoints form an ordered list of indices. Insert \(G_{ij}\) between **each consecutive pair** of that list. Supply the two outside factors from the table.

| Source | Target | Ordered list | Left factor | Right factor |
|---|---|---|---|---|
| \(J_i U\) | \(J_j Z\) | \(i,i_1,\ldots,i_h,j\) | \(A_i(U)\) | \(D_j(Z)\) |
| \(J_i U\) | \(p^*N\) | \(i,i_1,\ldots,i_h\) | \(A_i(U)\) | \(R_{\rm last}(N)\) |
| \(p^*L\) | \(J_j Z\) | \(i_1,\ldots,i_h,j\) | \(L_{\rm first}(L)\) | \(D_j(Z)\) |
| \(p^*L\) | \(p^*N\) | \(i_1,\ldots,i_h\), \(h>0\) | \(L_{i_1}(L)\) | \(R_{i_h}(N)\) |

Add the following two summands where applicable.

* In the first row, when \(i=j\), add \(\operatorname{Ext}^*_{F_i}(U,Z)\).
* In the last row, the empty list contributes \(\operatorname{Ext}^*_B(L,N)\).

In particular the first row with \(U=S_x,\ Z=S_y\) computes all vertex extensions, including returns to the same fibre. In the third and fourth rows \(L=\mathbf k\) computes category cohomology for the indicated coefficients. For arbitrary coefficients (9) gives the functorial spectral sequence, or equivalently one uses (3) with (11) and all endpoint actions.

**Size convention.** For each choice of degrees replace the left factor by the homology of its **input** chain complex, as follows. For \(A_i(U)\) take the direct sum over internal strings of \(U(x_0)\) with its source action and trivial constant terminal action. For \(L_i(L)\) do the same on the base with terminal vertex fixed to \(i\) and zero last action. For each \(G_{ij}\) take homology of positive-length base strings from \(i\) to \(j\) with just the inner faces. These homologies have the spaces in (12) as algebraic duals. Tensor the input homologies with the \(W_i\), then take **all linear maps** from that tensor into the indicated right factor. This is the answer without finiteness assumptions. It specializes to the table of tensor products when the input homologies are finite dimensional. In a fixed total degree there are finitely many choices of indices and degrees, since every intervening gap costs at least one.

*Proof.* In a string in (3) record the successive positive base arrows, say \(b_1,\ldots,b_l\). There is an internal string at each of the \(l+1\) positions, possibly only an object. By (11) the choices of the strings are independent. A position between two base arrows contributes the normalized nerve chain complex \(T_i=C_*(N F_i;K)\). For example composing the last internal arrow with the outgoing base arrow deletes that internal arrow, including its last object, exactly the last nerve face. At an end with a pullback module the same description holds, since internal transport is identity. At a left internal endpoint use the source-action complex in the size convention. At a right internal endpoint the resulting cochains have terminal coefficients \(Z\). If both endpoints are internal and \(l=0\), take the ordinary internal complex separately. Its separation follows because both endpoint actions of positive base arrows are zero.

Split each ordinary \(T_i\) by choosing one object \(o_i\),
\[
      T_i=K[o_i]\oplus\ker\epsilon_i,\qquad
      \epsilon_i(x)=1,\quad \epsilon_i(T_{i,>0})=0.                 \tag{13}
\]
The first summand has degree zero. The second has homology \(W_i\). The remaining faces, beyond those internal differentials, delete an entire position when composing two successive base arrows or acting by an outer base arrow. They can do so only at internal length zero. Their dependence on the disappearing object is exactly \(\epsilon_i\), by (11) and the pullback action. At an internal endpoint such an outer face is zero. Thus **no face deletes a marked summand** \(\ker\epsilon_i\). The order and indices of these summands split the complex.

Between consecutive retained positions there is a nonempty string of positive base arrows. Unmarked intervening positions carry only the chosen object. Its differential composes adjacent arrows, with no endpoint action, hence it is the positive part of the two-vertex bar complex. Even for equal endpoints, the zero-length part of that complex splits because positive arrows act as zero. On an outer pullback side the base string can be empty and the outside action survives. This gives exactly the full \(L\) or \(R\) factor. In the mixed case with no marks, zero base length is already the degree-zero length of that outer gap. With two pullbacks and no marks the ordinary base complex remains.

For precision about signs, order the factors as they occur along the path. Every local face index is increased by the sum of the preceding arrow lengths. This is the total-complex sign. The resulting cochain complex for a nonempty retained list is graded Hom from the tensor of the described input chains to the final cochain factor, with the nonnegative cochain degree equal to input degree plus output degree. Equivalently place input chains in negative cohomological degrees, with the usual change of signs for Hom. Over a field each complex splits into its homology and contractible two-term pairs, by choosing complements to boundaries and cycles. Tensor and Hom carry those contractions to contractions, also on products. This proves the size convention and the formula. \(\square\)

### 4.1. The derived direct image on the two coefficient types

**Corollary (splitting in the derived category).** For \(Y=J_jZ\) or \(Y=p^*N\), take the appropriate one of the last two rows of Theorem 3. For each nonempty retained list beginning at \(i\), omit the left factor \(L_i(L)\), and denote the graded result by \(V_{\rm list}\), using the size convention on the remaining inputs. Then in \(D^+(B)\)
\[
 Rp_*Y\simeq Y_0\ \oplus\
  \bigoplus_{\rm lists}\ \bigoplus_{b\ge0}
           (s_i\otimes_K V_{\rm list}^{\,b})[-b],
 \qquad
 Y_0=\begin{cases}0&Y=J_jZ,\\ N&Y=p^*N.\end{cases}
\]
Here \(Y_0\) is chosen according to the presentation being used. The sum is locally finite in cohomological degree. In particular (9) degenerates at \(E_2\) for either kind of target.

*Proof.* Keep the source \(L\) variable in the bar proof. For a category \(C\) the cochain functor in that source is represented termwise by a complex of injectives. In degree \(a\) take the product, over all strings of length \(a\), of the right adjoint to evaluation at the initial object applied to the terminal coefficient space. The faces are determined by naturality in the source. This is an injective resolution of the target, as is seen by testing the augmentation on all representables using (3). Thus the cochains on \(X\) with source \(p^*L\) are represented on \(B\) by the direct image of this resolution.

The splitting (13) is independent of \(L\). After a first retained position \(i\), let \(V^\bullet\) be the complex of the remaining factors, including that position. The outer base string now gives exactly the cochain functor of the base bar resolution with source \(L\) and target complex \(s_i\otimes V^\bullet\). The target action of a positive arrow is zero because the retained position cannot disappear. This identification follows term by term from the adjunction for vector spaces \(\operatorname{Hom}(U\otimes W,Z)=\operatorname{Hom}(U,\operatorname{Hom}(W,Z))\), so requires no finiteness of stalks. By representability the corresponding summand of the direct image is the total injective resolution of that target complex. Split \(V^\bullet\) over the field as in Theorem 3. The unmarked pullback term represents \(N\) itself. This proves the formula. Computing derived Hom from \(L\) into the resulting sum of shifts gives the asserted degeneration, since the truncation filtration of a split complex has zero connecting maps. The splitting may depend on the choices in (13). \(\square\)

### 4.2. From the two coefficient types to all modules

**Theorem 4 (global dimension and simple objects).** In the table of Theorem 3 replace each graded factor by its largest nonzero degree, using supremum, and use the following four endpoint weights in place of the variable factors:
\[
 \begin{array}{ll}
 A_i:\operatorname{id}_{F_i}\mathbf k,&
 D_i:\operatorname{pd}_{F_i}\mathbf k,\\
 L_i:\operatorname{id}_B s_i,& R_i:\operatorname{pd}_B s_i.
 \end{array}
\]
Here \(\operatorname{id}\) denotes injective dimension. Omit lists with a zero space. Add the weights in each remaining list. Then
\[
 \mathrm{gldim}\,K[X]=
 \sup\bigl(\{\mathrm{gldim}\,K[B]\}
       \cup\{\mathrm{gldim}\,K[F_i]:i\in B\}
       \cup\{\text{list weights}\}\bigr).                           \tag{14}
\]
In particular, if all input global dimensions are finite, form a directed graph on the indices with \(W_i\ne0\), with \(i\to j\) when \(G_{ij}\ne0\), allowing loops. The output has infinite global dimension **if and only if that graph has a directed cycle**.

The union of the two following disjoint lists freely generates the finite-dimensional Grothendieck group.
\[
 \{J_i U:U\text{ simple finite-dimensional on }F_i\},\qquad
 \{p^*L:L\text{ simple finite-dimensional on }B,\ L\not\simeq s_i
                 \text{ for every }i\}.                            \tag{15}
\]

*Proof.* For a module \(Y\) let \(I\) be the submodule spanned by images of external maps, and \(K'\) the submodule killed by all outgoing external maps. Closure under internal and external maps follows from (11). In
\[
                      0\subset I\cap K'\subset I\subset Y
\]
the first and last quotients have zero external action. They are sums over the individual fibres. The middle subquotient is a pullback. Indeed at a vertex \(x\) over \(i\), factor the map from the direct sum over all incoming external labels and their source vertices to the product over all outgoing external labels and their target vertices through \(Y_x\). Each matrix entry of the composite is the map of the composed positive base label with the specified outer ends. It is independent of \(x\). Its common image is \(I_x/(I_x\cap K'_x)\). Internal maps induce identities on these images. An external map acts by selecting its outgoing coordinate and then taking all outgoing maps at the next vertex. Composing the labels shows independence of both vertex choices. This proves the assertion also for disconnected fibres.

The long exact sequences in both variables bound all Ext degrees by the supremum on these pieces. Conversely all the pieces used in the table are available as modules. The endpoints can be chosen independently, and a space of linear maps over a field is nonzero precisely when both spaces are nonzero. Thus each indicated supremum is attained or approached in the Ext groups. The two additional summands give the input dimensions. This proves (14), with global dimension taken for all left modules.

If the inputs have finite global dimensions, the weights of \(W_i\) are bounded by the corresponding fibre dimensions by (4) and duality over the field. A cycle gives arbitrarily many positive gaps, by putting repeated traversals between internal endpoints with \(U=Z=\mathbf k\) in their home fibres. Both extreme factors have a degree-zero identity. Without cycles, no mark repeats in a nonzero list, and all weights are bounded.

Finally, for a simple with nonzero external action one has \(I=Y,\ K'=0\). It descends to a simple base module, since pullback is exact and detects nonzero objects. Conversely on a nonvertex simple base module the images of positive maps span it and the common outgoing kernel is zero. In its pullback any nonzero submodule therefore produces a nonzero vector by an external map. This vector occurs at every vertex of the target fibre. The subspaces common to all vertices of each fibre then form a nonzero base submodule, so are the full spaces. This proves simplicity. Base modules are recovered by restricting to one chosen vertex per fibre and the external lifts, so distinct base classes stay distinct. Zero external action gives exactly the first list. Apply §1.2. \(\square\)

**Two consequences.** Use a base cycle of length \(n>q\). With each fibre a discrete set of \(a\ge2\) vertices, the dimension of \(\operatorname{Ext}^r(S_x,S_y)\), \(r\ge1\), is
\[
          [\,p(y)=p(x)+r\bmod n\,]\,(a-1)^{r-1}.                    \tag{16}
\]
Indeed every gap must advance by one in degree one, and every intervening mark has dimension \(a-1\) in degree zero. For a contrasting computation take a directed cycle of length \(g\) in every fibre. Each \(W_i\) is now a line in degree one. By (7) both \(\operatorname{Ext}^*(S_x,\mathbf k)\) and \(\operatorname{Ext}^*(\mathbf k,S_x)\) vanish internally, since the single scalar differential is an isomorphism. Thus all vertex Ext above one vanish, yet (14) gives infinite global dimension. More explicitly \(r\) unit gaps and \(r-1\) marks give a nonzero degree \(2r-1\) between the two corresponding \(J_i\mathbf k\)'s. One can take the tight base \(C_g\) itself. This is a sharp weighted family by the substitution game formula of [Pillar 15, §1.2](../astra_datg15_operadic_substitution_and_grand_allq_unification/report.md).

For either example the outer factors \(L_i(\mathbf k),R_i(\mathbf k)\) vanish on the base. Consequently the constant category cohomology remains a line in degrees zero and one and vanishes otherwise. The unbounded groups occur with other coefficients.

## 5. Prime cylinders and a central group algebra

Fix \(k\ge2,\ m>2q,\ t=m-1,\ H=g,\ l=km\). We recall the strong prime examples of [Pillar 20, §7.3](../astra_datg20_directed_homotopy_dspaces_fundamental_cat_allq/report.md). There is a bottom directed \(m\)-cycle \(A_i\), a directed \(l\)-cycle \(B_{r,j}\) in each row \(1\le r\le H\), and an extra vertex \(y\). All horizontals increase their index by one. Use arrows
\[
 \begin{gathered}
 u_j:A_{j\bmod m}\to B_{1,j},\qquad
 v_{r,j}:B_{r,j}\to B_{r+1,j}\quad(r<H),\\
 s_j:B_{H,j}\to y,\qquad b:y\to A_0,\qquad
 A_t\to B_{r,t}\ (1\le r\le H),\qquad e:A_t\to y .
 \end{gathered}
\]
Duplicates are ignored. Write \(a_i\) for bottom horizontals, \(h_{r,j}\) for the others, \(R\) for the lap at \(A_t\), and \(N=m+Hl+1\) for the order. We use from Pillar 20 the girth and primality, \(R^ke=e\), \(R^{k+1}=R\), and the faithful-on-powers voltage modulo \(l\). Its values are 1 on horizontals and \(b\), \(t-j\) on \(s_j\), and zero on the other arrows. Modulo \(m\) this is target phase minus source phase, with phase \(t\) at \(y\) and the column index elsewhere.

**Theorem 5 (normal forms).** For this cylinder
\[
                    K[C]\simeq M_N(K[\mathbb Z/k])\times Q .       \tag{17}
\]
The second algebra has all the displayed vertices. In this section a bottom segment uses the indicated forward indices, with empty product allowed. Remove the extra fast arrows, \(e\), and \(a_t\), leaving \(u_t\) in place. Its defining relations, written in traversal order, are
\[
 \begin{aligned}
 u_j h_{1,j} &=
 \begin{cases}
 a_i u_{j+1}& i=j\bmod m<t,\\
 0&i=t ,
 \end{cases}\\
 v_{r,j} h_{r+1,j}&=h_{r,j}v_{r,j+1},\\
 h_{H,j}s_{j+1}&=s_j .
 \end{aligned}                                                     \tag{18}
\]
Indices of upper columns are modulo \(l\). In particular \(Q\) still has unbounded horizontal paths.

*Proof.* We first check the presentation before taking a quotient. Expand every fast arrow by triangles into the initial part of column \(t\), and \(e\) into that full column followed by its exit. Retain \(a_t=eb\) temporarily and use all squares in (18), including the bottom square with \(i=t\) and its nonzero right side. Include the top triangles. All these moves are in (2).

These relations suffice. In a word avoiding \(y\) after expanding fast arrows, squares move all horizontal steps to the lowest visited row. From the bottom the final column specifies which upload to use after those steps. For two short paths avoiding \(y\), the horizontal counts agree by phase, being in \([0,q]\). From an upper vertex the path to its first \(y\) is always equivalent to going straight up and exiting. Move horizontals to the top and absorb them there. A competing short path from row \(r\) through \(y\) to row \(s\ge r\) would cost at least \(H-r+2+s>q\), since \(A_t\) is out of reach after \(b\). From the bottom any visit to \(y\) within budget must pass through \(A_t\) and either use \(e\) or climb by a fast arrow there. The segment from that \(A_t\) to \(y\) reduces to \(e\) by the top triangles and squares. If the path continues, replace \(eb\) by \(a_t\) and use the avoiding comparison. If it ends there, the initial bottom segment is unique within budget. Paths starting at \(y\) have forced first step \(b\). There is never a second visit within budget. This checks all equal-endpoint short comparisons, hence in particular (2).

Let \(\mathcal I\) be the two-sided ideal of arrows admitting a factorization through the **arrow** \(e\). We claim it contains precisely \(k\) arrows for every ordered pair of objects. Write \(E_{i,j}\) for the direct column path from \(A_i\) to \(y\) at \(j\equiv i\bmod m\). The squares and top triangles give
\[
                        E_{i,j}=a_i E_{i+1,j+1}.                   \tag{19}
\]
Advance the column until it is \(t\bmod l\). Since \(E_{t,t}=e\), every such exit factors through \(e\). Every bottom-to-\(y\) word up to its first visit has this form after moving its horizontal steps, with a possible initial bottom segment. It reduces to
\[
              a_i\cdots a_{t-1}\ R^h e,\qquad h\bmod k .
\]
Here and below the bottom segment is empty if it starts at \(t\). A word from an upper vertex up to its first \(y\) has the unique straight exit described above. Between successive visits to \(y\) the word is a positive power of \(L=b a_0\cdots a_{t-1}e\), and \(L^{k+1}=L\) follows from \(R^k e=e\).

To see the end of the normal form, start with a factorization containing \(e\) and expose every bottom seam \(a_t=eb\). After the last \(y\) the word is empty or starts with \(b\) and has no further seam. Move its horizontals down. If this creates a seam, expose it as well. Equivalently first move down all horizontals in the final avoiding segment and then split it at its bottom seams. The remaining tail is unique for the prescribed end, consisting of the bottom prefix from \(A_0\) and possibly the upload in the prescribed column. For a start at \(y\) or above the bottom, at least one complete \(y\)-loop occurs in a word through \(e\), counting the start at \(y\) as a visit. For a bottom start multiply any such loops into the first exit by \(eL=Re\). We have at most \(k\) forms in each case. Inserting extra laps before \(e\) gives all \(k\) compatible voltages, since one lap adds \(m\). Thus the bound is exact.

Choose integer lifts of the vertex phases. Subtract the lifted target-minus-source difference from the voltage and divide by \(m\) modulo \(k\). This additive label identifies the ideal with matrix units decorated by \(\mathbb Z/k\). Its linear span has its own unit \(c\), the sum of the zero-labelled ideal loops. Any two-sided ideal with a unit has central unit, since \(\lambda c=c\lambda c=c\lambda\). This proves the product splitting once the quotient is identified.

Killing \(e\) kills \(a_t\). In the resulting relations the imposed zero on the full column at \(t\) is redundant. Indeed (19) now advances any column to a zero seam, using (18) alone. The quotient presentation is exactly (18). For later use the following are bases of the projectives \(P_x^Q\), described as paths out of \(x\).

* From \(A_i\) there is one path to each \(A_j\) with \(j\ge i\) and each \(B_{r,j}\) with \(j\bmod m\ge i\). There is none to \(y\).
* From \(y\) take its identity and \(b\) followed by the preceding basis from \(A_0\).
* From \(B_{r,j}\) take the paths with \(h\ge0\) horizontals to \(B_{s,j+h}\), \(s\ge r\), and the straight exit to \(y\) followed by any basis path from \(y\).

For independence, normalize a word by splitting at visits to \(y\). In any segment starting at the bottom move horizontals down and kill the word if it crosses the seam or reaches \(y\). In an upper segment without an exit record the exact horizontal count, and in an upper segment with an exit forget the count. These data are unchanged by (18) in every context, including a preceding bottom upload, for which a subsequent exit already gives zero. A zero seam relation always forces the zero case. The retained words normalize to their distinct listed data. This proves independence as well as spanning. \(\square\)

### 5.1. Resolutions, periodicity and cohomology

**Theorem 6.** The cylinder has
\[
 \mathrm{gldim}\,K[C]=
 \begin{cases}
 2&\operatorname{char}K\nmid k,\\
 \infty&\operatorname{char}K\mid k ,
 \end{cases}                                                       \tag{20}
\]
with characteristic zero in the first case. The dimensions of \(\operatorname{Ext}^a_C(S_x,S_z)\) are as follows.

| Degree | Multiplicity at \((x,z)\) |
|---|---|
| 0 | \([x=z]\) |
| 1 | Number of arrows \(x\to z\) in the presentation of \(Q\), excluding the \(s_j\) |
| 2 | Number of relations from \(x\) to \(z\) in the first two lines of (18), including the zero paths |
| \(>2\) | 0 |

For a general diagram \(F\), put \(U=(cF)_{A_0}\), with generator \(T\) of the cyclic factor acting there, and \(\mathcal N=1+T+\cdots+T^{k-1}\). Then
\[
 \begin{array}{ll}
 H^0(C;F)=\ker(T-1),\\
 H^{2r+1}(C;F)=\ker\mathcal N/(T-1)U & (r\ge0),\\
 H^{2r+2}(C;F)=\ker(T-1)/\mathcal N U & (r\ge0).
 \end{array}                                                       \tag{21}
\]
The group-block Ext between \(F,F'\) uses (21) with \(\operatorname{Hom}_K(U,U')\) and action \(f\mapsto T'fT^{-1}\). In particular the constant simple has a self-extension of dimension one in **every** positive degree in modular characteristic and none otherwise. The other block uses the length-two resolution below, with no mixed extensions.

*Proof.* For a \(Q\)-module \(F\), take the complex
\[
 0\to\bigoplus_{\rho:x\leadsto z}P_z^Q\otimes F_x
 \xrightarrow{d_2}\bigoplus_{\alpha:x\to z}P_z^Q\otimes F_x
 \xrightarrow{d_1}\bigoplus_x P_x^Q\otimes F_x
 \xrightarrow{\mathrm{ev}}F\to0.                                  \tag{22}
\]
The first sum is indexed by relations (18) and the next by generators, including the top exits. On a tail word \(w\) following \(\alpha\), \(d_1\) gives \(\alpha w\otimes u-w\otimes F(\alpha)u\). For a word \(p\) define its expansion on \(u\) with following tail \(w\) by
\[
             \sum_{p=p_1\alpha p_2}
               (p_2 w)\otimes F(p_1)u
                  \quad\text{in the respective }\alpha\text{ slots}.
\]
Apply this linearly to the relation for \(d_2\). Telescoping proves the complex identities and exactness at the vertex term. Modulo \(\operatorname{im}d_2\), the expansion of a word with empty tail depends only on its class. Under a contextual relation the contributions outside the replacement agree, and those inside differ by the corresponding \(d_2\) element with context. This works also for a zero path. Thus expansion defines a map from the vertex term into the arrow term modulo \(\operatorname{im}d_2\). Its composite with \(d_1\) on any arrow-slot input recovers that input modulo \(\operatorname{im}d_2\), by splitting off the first arrow. This proves exactness there.

For injectivity of \(d_2\), first inspect the slots \(u_j\) in increasing order of \(i=j\bmod m\). The coefficient of the relation starting with \(u_j\) is prefixed by \(h_{1,j}\), which is injective on the following path basis by Theorem 5. The only other possible contribution is from a preceding term \(a_{i-1}u_j\) for \(i>0\), already eliminated. Thus all bottom relation coefficients vanish. Next inspect the \(h_{r,j}\) slots for \(r=1,\ldots,H-1\). Earlier row coefficients have vanished. The new coefficient is prefixed by \(v_{r,j+1}\), again injective, including on words through \(y\). Finally the \(h_{H,j}\) slots prefix by \(s_{j+1}\), injectively on the \(y\)-basis. Tensoring with a vector space preserves these injections. This proves (22) for arbitrary \(F\).

All vertex simples annihilate \(c\). On applying Hom to (22) for \(F=S_x\) with target \(S_z\), only linear terms of relations can survive in the second differential. These are precisely the \(-s_j\), once each in independent slots. This proves the table and gives \(\mathrm{gldim}\,Q=2\), since vertical squares exist. For arbitrary finite-dimensional residual modules of dimension vectors \(u,v\), the Euler form is
\[
          \sum_x u_xv_x-\sum_{\alpha:x\to z}u_xv_z
                          +\sum_{\rho:x\leadsto z}u_xv_z .
\]
In particular the top exits cancel with their relations.

In (17) the constant diagram lies entirely in the matrix factor since every stable loop acts as identity. Taking the \(A_0\) corner is a Morita equivalence there, carrying it to the trivial group module. For \(R_0=K[T]/(T^k-1)\) that module has free resolution
\[
 \cdots\xrightarrow{T-1}R_0\xrightarrow{\mathcal N}R_0
       \xrightarrow{T-1}R_0\longrightarrow K\to0 .
\]
Indeed \(T-1\) has kernel the norm line and image the augmentation kernel, while the norm sends a vector to its coefficient sum times the norm. This remains true when \(k=0\) in the field. Tensor the resolution over \(K\) with a group module \(U\) using diagonal action. Each term is free since \(T^j\otimes u\mapsto T^j\otimes T^{-j}u\) untwists the action. Hom now gives (21) with the asserted conjugation. If \(k\) is invertible, averaging any vector-space splitting makes it equivariant, so this block has global dimension zero. Otherwise the trivial action makes both cochain differentials zero. This proves (20)–(21). \(\square\)

**Grothendieck groups.** For the finite-dimensional heart take the \(N\) vertex classes, one class for each upper row and each monic irreducible \(f\ne t\) in \(K[t]\), and one class per **distinct** irreducible factor of \(T^k-1\). Indeed in \(Q\) the ideal generated by all arrows except upper horizontals is nilpotent. A surviving word has at most one exit, one \(b\), one bottom run of bounded length and two bounded vertical climbs, by (18) and the bases. The quotient is \(K^{m+1}\) times \(H\) free cycle algebras. A nilpotent ideal kills every simple. The matrix factor contributes precisely the cyclic simples. For the perfect group the rank is \(N\) plus the number of those distinct factors, with a free basis. In \(Q\) the projective basis modulo the nilpotent ideal lifts by vertex idempotents. An isomorphism of reductions between projectives lifts in both directions by projectivity, and composites lifting identity are invertible by a finite geometric series. This gives the same projective group as the quotient. The cyclic ring splits by coprime primary factors into local rings, over each of which a finite projective is free by lifting a residue basis and using nilpotence of the maximal ideal.

**Separation.** In characteristic prime to \(k\) these are strong primes of finite global dimension with a positive loop \(R^k\) trivial in groupoid completion. It lifts closed to the universal cover. Also \(R^{k+1}=R\) prevents prefix cancellation, since a positive word cannot be empty. For every fixed field one can choose such \(k\). Conversely a positive unit grading does not force finite global dimension. The discrete blowups in (16) have only diamonds, and hence a positive grading and acyclic universal cover. They even allow prefix cancellation, since each positive morphism is determined by its ends and positive advance, and advance adds. These separations do not decide whether finite global dimension implies (1).

## 6. Positive maps and the weighted inequality

### 6.1. A criterion on subsets of vertices

Use a contravariant diagram of real vector spaces with specified orthants and positive column-stochastic arc matrices
\[
          T_{xy}:\mathbb R^{r_y}\longrightarrow\mathbb R^{r_x},
          \qquad P_{xy}=T_{xy}\Delta_{r_y}\subset\Delta_{r_x}.
\]
Here positive means **all** entries strictly positive. Matrices multiply in traversal order and satisfy (2). Dualizing gives a covariant flat directed sheaf preserving the dual cones and carrying the order units \(\mathbf1\) to one another. In particular these units define a positive degree-zero section. The geometry of the images will be essential. Write \(\operatorname{ri}\) for relative interior in the affine span, so a point is its own relative interior.

Optionally include a flat label \(\ell\) in a left partially ordered group, with \(\ell_e\ge1\) and multiplication in traversal order. The trivial group is allowed. An exit is **neutral** if its label is \(1\). The matrix and label parts need only be flat separately.

A certificate is defined by induction on order. A graph with a sink is certified, with the point mass at the sink as dual. Otherwise choose a cyclic list of nonempty proper subsets \(B_i\), \(i\bmod L\), with the following properties.

1. Each induced \(D[B_i]\) has a certificate. Use the dual probability \(\mu_i\) it supplies, extended by zero.
2. Every arc from \(B_i\) to \(B_{i+1}\) is present.
3. Use one flat pair \((T,\ell)\) on the current graph. For every \(x\in B_i,\ y\in B_{i+1}\) and \(z\in O(x)\setminus(B_i\cup B_{i+1})\), exclude both possibilities
\[
 \begin{split}
 &\ell_{xz}>\ell_{xy},\\
 &\ell_{xz}=\ell_{xy},\quad y\text{ has a neutral exit},\quad
                      P_{xz}\subseteq\operatorname{ri}P_{xy}.
 \end{split}                                                       \tag{23}
\]
Incomparability causes no restriction. In the unlabelled version only the relative-interior test remains, since \(y\) has exits by the next join. The list need neither cover \(V\) nor consist of disjoint sets. A subset may recur.

The positive matrix condition has a useful implication. If a path \(x\to y\leadsto z\) of length between 2 and \(q\) has shortcut \(x\to z\), then
\[
                     P_{xz}\subseteq\operatorname{ri}P_{xy}.        \tag{24}
\]
Indeed the nonempty suffix maps the simplex into its interior. Its image under \(T_{xy}\) consists of convex combinations with positive coefficients on **all** columns. Any supporting hyperplane containing one such combination contains every column, proving (24) even for dependent columns. The shortcut label is at least the first label. In case of equality the entire suffix is neutral, because the successive products are nondecreasing by left invariance. Consequently (23) excludes all the competing shortcuts needed in the proof.

**Theorem 7 (positive-cone criterion and rigidity).** Every certified graph satisfies (1). At a cyclic node put
\[
                   E_i=\left(\bigcup_{x\in B_i}O(x)\right)\setminus B_i .
\]
The dual probability \(\mu=L^{-1}\sum_i\mu_i\) works for every law. More precisely, for \(w\ge0\),
\[
 W-\min Mw\ \ge\ \frac1L\sum_i
 \left[
 w\!\left(V\setminus\left(B_i\cup\bigcup_{j=0}^{q-1}E_{i+j}\right)\right)
 +w(B_i)+q w(E_i)-\mu_i^\top Mw
 \right]\ge0.                                                      \tag{25}
\]
If \(w>0\) and \(\min Mw=W\), the distinct sets at every cyclic node **partition** that node. All external joins are complete, their quotient is a tight interval, and the law gives equal mass to its children. Thus the positive equality graphs are precisely iterated complete substitutions of tight intervals, including singleton leaves. Conversely all such graphs admit certificates with equality for the recursively equally split law. At a singleton-block node with positive equality the graph itself is \(I(qd+1,d)\) and \(w\) is constant.

*Proof.* A sink settles the bound and excludes positive equality except at a singleton. At a cyclic node \(B_i\) and \(B_{i+a}\) are disjoint for \(1\le a\le q\), since successive complete joins would otherwise close a short walk. For the same reason \(B_i\) misses \(E_{i+j}\) for \(0<j<q\), and it misses \(E_i\) by definition.

Suppose \(z\in E_i\cap E_{i+j}\) for \(1\le j<q\), witnessed by tails \(x\in B_i,\ u\in B_{i+j}\). Follow complete joins from \(x\) to \(u\) and then go to \(z\). The shortcut \(x\to z\) would violate (23) by (24) unless \(z\in B_{i+1}\). When \(j=1\) this contradicts the definition of \(E_{i+1}\). For \(j>1\), starting instead at \(z\in B_{i+1}\) and ending via \(u\) closes a walk of length \(j\). Hence
\[
           \mathbf1_{B_i}+\sum_{j=0}^{q-1}\mathbf1_{E_{i+j}}
                         \le\mathbf1_V .                           \tag{26}
\]
The internal dual gives \(\mu_i^\top Mw\le w(B_i)+q w(E_i)\). Sum (26) around the list. Every external set occurs \(q\) times, giving the simultaneous dual and (25).

Assume positive equality. All terms in (25) vanish and every window (26) partitions \(V\). Each internal dual binds on all its columns, and every tail in its support sends to every vertex of \(E_i\). In fact all its coordinates are positive. For any induced adjacency \(A'\), \(M'=I+qA'\) has determinant \(1\bmod q\), and every entry of \(\mathbf1^\top\operatorname{adj}(M')\) is \(1\bmod q\). Consequently a nonnegative solution of \(\nu^\top M'=\mathbf1^\top\) has no zero coordinate. Apply this to the internal dual and also to the global dual, which binds on every column by positive equality. Thus the sets cover, and **all** members of \(B_i\) have the same exterior heads \(E_i\). Each member has score \(W\), since its positive dual coefficient occurs in an average equal to the minimum. Hence
\[
          w(B_i)+q w(E_i)=W,\qquad
          q w(E_i)=\sum_{j=0}^{q-1} w(E_{i+j}).                     \tag{27}
\]
The internal scores are \(w(B_i)\), so the induction hypothesis gives internal strong connectivity and rigidity. Taking a maximum in the second equation and propagating forward shows all external masses, and then all block masses, are equal.

Distinct intersecting sets cannot be nested by positivity and equal mass. If \(B,B'\) overlap without nesting, internal strong connectivity gives an arc from their intersection into each difference, with heads \(d\in B\setminus B'\) and \(e\in B'\setminus B\). Uniform exterior incidence gives \(B'\to d\) and \(B\to e\), a digon. Thus the distinct sets partition \(V\).

Subtract successive exact windows to get
\[
          \mathbf1_{E_{i+q}}-\mathbf1_{E_i}
                         =\mathbf1_{B_i}-\mathbf1_{B_{i+1}}.        \tag{28}
\]
For two vertices in the same block their difference of memberships in \(E_i\) is \(q\)-periodic by (28). A window beginning at their block gives \(q\) consecutive zeros. They therefore have identical membership in every \(E_i\). This proves completeness of all joins. The quotient is \(q\)-free by lifting a short cycle, and has a walk of \(q\) tails with pairwise disjoint out-sets from each root by (26). The positive block masses give equality by (27). Apply the rigidity theorem of [Pillar 6, Theorem 5.2](../astra_datg6_first_return_cohomology_and_positive_cocycles_allq/report.md) to the deterministic slots from these walks. Its hypotheses are exactly unit mass at each successive reachable tail and coverage at most one off the root. The quotient is a tight interval. This finishes the induction.

Conversely, for a complete substitution at an interval node use the children in the cyclic order obtained by taking step \(d\), a single orbit since \(\gcd(d,qd+1)=1\). Give internal arcs additive label zero and joins their positive base advance. This is flat by (11) and Theorem 1. Use the constant positive averaging matrix on each arc. Every other external step is smaller than \(d\), proving (23). Equal division gives equality by the internal score identity. For a single interval one can dispense with labels and use powers \(T^s\) of the rank-two matrix below on step \(s\). Its nested image segments make (23) hold for step \(d\). \(\square\)

**Relation to earlier criteria.** A strictly positive ordered functor of [Pillar 20, Theorem 9](../astra_datg20_directed_homotopy_dspaces_fundamental_cat_allq/report.md) supplies a singleton-block certificate by taking a periodic orbit of maximal exits. Ties have no neutral continuation. This includes the small positive turns of Pillar 9 by their additive lifts. A sink is handled directly. For singleton blocks the proof gives interval rigidity, and for general blocks it permits sharp noninterval substitutions. For a zero-containing law (25) remains valid. Under the additional hypothesis that its nonempty support has a certificate, equality is equivalent to positive equality on that induced support and outside scores at least \(W\), by restriction. We make no automatic heredity claim for the chosen list.

### 6.2. A strict rank separation on strong primes

**Proposition.** For every \(q\) there is a strong prime \(q\)-free graph on \(2g^2\) vertices with \(v_q=q/g\), certified with trivial labels and rank two, admitting **no** rank-one stochastic certificate of §6.1 even with arbitrary weak ordered labels. Every arc has intersecting endpoint out-sets. No positive ordered functor exists.

*Construction.* Indices are cyclic modulo \(g\). In position \(i\) take an old directed \(g\)-cycle \(B_i\) with a distinguished arc \(r_i\to u_i\). Adjoin a second cycle sharing just \(u_i\),
\[
       u_i=t_{i,0}\to t_{i,1}\to\cdots\to t_{i,g}=p_i\to u_i .
\]
Call the union \(H_i\). Add every arc \(H_i\to B_{i+1}\), and just one further arc \(r_i\to p_{i+1}\) at each index. This extends the marker construction of [Pillar 6, §6.3](../astra_datg6_first_return_cohomology_and_positive_cocycles_allq/report.md) by a private path and its exits. A crossing increases position by one, so a return with crossings needs at least \(g\) of them. The internal cycles have lengths \(g,g+1\). Strong connectivity follows from the joins and the two internal cycles. Internal arcs have common heads in the next old block, ordinary crossings share the successor of their head, and an exceptional crossing shares \(u_{i+1}\).

*Primality.* A module is a set seen uniformly in both directions by each outside vertex. Its old part is a module of \(C_g[C_g]\). Inside an oriented cycle a proper nonempty part of size at least two is distinguished by an exterior predecessor. If a module meets several old blocks, their index set is a module of the index cycle, hence all indices. An omitted old vertex then distinguishes the preceding and following blocks. Thus the old part is empty, a singleton, one full block, or all old vertices. The last case forces every private vertex by its nonuniform incidence with the old graph. A full block \(B_i\) alone as old part forces \(p_{i+1}\) by its unique old predecessor. That marker sends to \(B_{i+2}\), unlike \(B_i\).

If the old part is a singleton \(v\), a private companion must have the same old out-set off \(v\). Each old vertex has \(g+1\) old heads and a private nonmarker has only \(g\). A marker \(p_i\) therefore is the only possibility, and equality of the old profiles forces \(v=r_i\). An old vertex of \(B_{i-1}\) other than \(r_{i-1}\) distinguishes them. Finally a purely private nonsingleton module must consist of nonmarkers from one chain by its old out-profiles. The predecessor of its earliest member distinguishes it. This proves primality.

*The representation.* Put
\[
             T=\tfrac14\begin{pmatrix}3&1\\1&3\end{pmatrix},
       \qquad J=\tfrac12\begin{pmatrix}1&1\\1&1\end{pmatrix}.
\]
Use \(T\) on old internal arcs, on the length-\(g\) paths from \(u_i\) to \(p_i\), and on exceptional crossings. Use \(J\) elsewhere, in particular on \(p_i\to u_i\). Both fix the uniform vector, and \(TJ=JT=J^2=J\). In the basis of the uniform and contrast lines the two eigenvalue pairs are \((1,1/2)\) and \((1,0)\). For positive vectors in dimension two the Hilbert projective distance is the absolute difference of log odds. On odds \(r>0\) the derivative for \(T\) of the transformed log odds with respect to log odds is
\[
           \frac{8r}{(3r+1)(r+3)}\le\frac12 ,
 \qquad (3r+1)(r+3)-16r=3(r-1)^2 .
\]
Equality at \(r=1\) gives the exact Lipschitz constant. The reset \(J\) has Lipschitz constant zero.

To check (2), any word containing \(J\) gives \(J\). A word consisting only of \(T\)-edges inside one position runs around the old rim, possibly leaving along the private path, or starts on that path. Within \(q\) steps it cannot shortcut a longer segment to an internal arc. Indeed within that budget the two cycles meeting at \(u_i\) cannot make a full turn, and the only extra internal edge \(p_i\to u_i\) starts at a \(T\)-terminal vertex. No direct internal \(T\)-edge has a longer short competitor for the same reason. A \(T\)-only crossing word ends immediately at \(p_{i+1}\) via \(r_i\). To shortcut it one would have to start at \(r_i\) and make a full turn. A competing bypass of that exceptional edge via the other entrance to \(p_{i+1}\) needs at least the whole private path after entering the next old block. Internal two-step \(T\)-paths have unique midpoint by the two cycles, and a crossing two-step \(T\)-path must enter \(r_i\) from its predecessor. That predecessor cannot reach the other predecessor of \(p_{i+1}\) in one step. Thus every nontrivial comparison has \(J\) on both sides.

Choose the old \(B_i\) as the list. They have the cycle certificate, and the selected joins have singleton image under \(J\). The only other external arcs out of old vertices are the exceptional crossing and the start of the private path. Both have nondegenerate image, proving (23). The induced cycle certificates can themselves use \(T\).

*Why a scalar cannot do this.* Every internal label in any weak ordered system is neutral. Indeed, cone either internal cycle to any fixed point of \(B_{i+1}\). The triangles identify its exit with the lap followed by that exit. Group cancellation makes the lap label identity, forcing neutrality of every factor. This already precludes positive ordered labels. From any fixed tail all its crossing labels agree by the next rim triangles, including the exceptional one by \(p_{i+1}\to u_{i+1}\). Every vertex has a neutral exit.

In rank one every normalized image is a point. Suppose successive sets in a proposed certificate are \(U,V'\). If a selected arc \(x\to y\) stays in \(H_i\), its label is neutral. No vertex of \(B_{i+1}\) is in \(U\), since it would send to \(y\), forming a digon. Condition (23) then forces **all** of \(B_{i+1}\) into \(V'\), since their labels from \(x\) are at least neutral. But the common out-set of \(B_{i+1}\) is \(B_{i+2}\), missed by \(y\). There could be no next nonempty set. Thus every selected arc crosses. Completeness of each join now places successive sets in single successive \(H_i,H_{i+1}\). The crossing ties force all of \(B_{i+1}\) into the latter set. This holds at every index. In particular \(r_i\) belongs to the former set and forces \(p_{i+1}\) into the latter, impossible for the other members of \(B_i\). The graph has no sink. This excludes every rank-one choice of the list, including lists with repetitions. The separation concerns the specified stochastic criterion, with no claim about every possible scalar proof.

*Exact value.* The uniform law on the \(g^2\) old vertices gives scores \(1\) there, \(q/g\) on private nonmarkers and \(q(g+1)/g^2\) on markers. Conversely take the uniform dual on the \(g(g-1)\) private nonmarkers. Each old column receives \(g-1\) of their arcs, giving \(q/g\). A private column receives at most one such arc and at most one diagonal contribution, giving at most \((q+1)/(g(g-1))=1/q\le q/g\). The claimed value follows. \(\square\)

## 7. Morita equivalence can lose the value even over one fixed base

The isomorphic-category example already follows from Pillar 20. The tight \(I(qd+1,d)\) and the directed cycle on the same set have the same category for \(d\ge2\). In a graph regular in both directions of degree \(a\), uniform play on both sides gives \(v_q=(1+qa)/n\). Thus the respective values are \(1\) and \((1+q)/(qd+1)\). All unmarked invariants of §2 agree. We next change the category itself.

**Theorem 8.** Fix any \(m\ge q+1\), put \(s=m+2,\ n=q+3\). There are two strong \(q\)-free digraphs \(X_1,X_2\) of order \(2s+(n-2)sg\), both substitutions over \(C_n\), such that
\[
 \begin{gathered}
 C_q(X_1)\not\simeq C_q(X_2),\qquad
 K[C_q(X_1)]\ \text{and}\ K[C_q(X_2)]\ \text{are Morita equivalent over every }K,\\
 \delta^+(X_1)=s+1,\qquad \delta^+(X_2)=s+q+2,\qquad
                         v_q(X_1)<v_q(X_2).
 \end{gathered}                                                     \tag{29}
\]
The equivalence is exact on the hearts, preserves finite dimensionality and hence induces equivalences on the corresponding bounded derived categories. Formulas (31)–(32) below give both values.

### 7.1. Two kinds of fibres

Use the rim of [Pillar 20, §7.2](../astra_datg20_directed_homotopy_dspaces_fundamental_cat_allq/report.md). On \(0,\ldots,t=m-1\) take the oriented cycle, with extra vertices \(y,p\) and arcs
\[
      i\to y\ (q-2\le i\le t),\qquad y\to p\to0,\qquad t\to p .
\]
Call this graph \(S\). In \(S^+\) add \(i\to p\) for \(q-1\le i\le t\), ignoring the duplicate. Both are strong. The earliest exit via \(y\) returns to 0 in \(q+1\) steps from 0, as does the earliest direct exit via \(p\) in \(S^+\). All cycles meet 0 and the ordinary rim has length \(m\ge g\). Put \(L=S^+[C_g]\), replacing each vertex by a \(g\)-cycle. These fibres have sizes \(s,sg\) and minimum degrees \(1,g+1\) for \(S,L\), respectively. Substitution preserves \(q\)-freeness by projection of crossing walks. It also gives strong connectivity here.

**Cut calculation.** For either rim graph there is an isomorphism
\[
                     K[C]\simeq M_s(K)\times K\vec A_s ,           \tag{30}
\]
where the line is \(y,p,0,\ldots,t\) in that order. Indeed every arrow expands along the extended rim, the line followed by the cut \(e=t\to y\). For the spokes expand to the next by triangles, for the direct \(p\)-arcs expand through \(y\), and for \(t\to0\) expand via \(p\). The relation \(R e=e\) of Pillar 20 for the bottom lap \(R\) remains valid. It also follows by expanding around all spokes, with the wrap \(t\to0\to\cdots\to q-2\to y\) of length \(q\). Hence every extended word crossing the cut reduces to the unique one with its ends and exactly one crossing. Two consecutive crossings contain the expanded \(R e\).

A pure line path is isolated from nontrivial moves. A line segment of length at least two has no shortcut because all extra arcs go backwards. A bypass expanding a line edge out of \(y,p\) would require a short return after the forced first step. Out of \(i<t\) a detour to \(i+1\) by a spoke at \(h\ge q-2\) costs at least \(h+4\) steps, via a direct \(p\)-arc at \(h\ge q-1\) at least \(h+3\), and around the rim at least \(m+1\). Two-step line paths ending at a positive rim index have forced last edge, and \(y,p,0\) has forced first edge. This excludes all diamond changes. Thus there is one cut class per ordered pair and additionally one pure line class at every weakly increasing pair. The cut classes multiply as matrix units and form a two-sided ideal with its own unit. Killing it leaves the line algebra. This proves (30).

In particular these strong prime \(S\) from Pillar 20 have global dimension one over every field, by the free line resolution, while \(R^2=R\ne1\) obstructs both prefix cancellation and acyclicity of the universal directed cover. This also gives a characteristic-independent separation.

Call the matrix-unit arrows \(c_{xy}\). Composing with **any** arrow on either side produces the corresponding \(c\) with the new ends. The large fibre \(L\) also has this property. Use as \(c_{xy}\) the external lift of the cut class of \(S^+\) between the underlying vertices, including when they coincide. Equation (11) gives the assertion even against arbitrarily many internal laps. In particular at every vertex the chosen loop is a positive idempotent.

### 7.2. Moving the fibres

For \(d=1,2\) put \(S\) at indices \(0,d\) of \(C_n\) and \(L\) everywhere else to form \(X_d\). Here \(d\) records the separation of two positions, independently of the girth cutoff. The minimum outdegrees follow by adding the size of the next fibre to the internal minimum. For adjacent small fibres there is a small-to-small step. In the separated case the smallest total is the large-to-small step, since \(1+sg>s+g+1\).

Write \(A_i\) for a fibre algebra and \(c_i\) for the sum of its selected idempotent loops. In the whole algebra \(1_i-c_i\) annihilates every touching external map on either side by (11), and is central in the fibre. These complementary factors therefore split off as the product of \((1_i-c_i)A_i\). In the remaining factor the internal basis is the matrix units \(c_{xy}\) and the external basis consists of all positive base advances at the specified ends. Multiplication adds advances with the matrix-unit composition rule, treating the \(c_{xy}\) as advance zero. Take the sum \(f\) of one diagonal unit per fibre. The corner is precisely \(K[C_q(C_n)]\), and \(f\) is full because every other diagonal unit factors through its chosen representative. Explicitly the equivalence restricts a representation to the chosen summands, and its inverse duplicates the space at each index using the internal matrix units. This also proves finite-dimensional preservation. The complementary factors are permuted unchanged. This constructs the Morita equivalence, or equivalently a tilting generator concentrated in degree zero, consisting of the full corner projective together with the complementary regular summands.

The two categories nevertheless differ. An arrow \(a:x\to z\) is internal to a top-level fibre precisely when there is some \(b:z\to x\) with the composite \(ab\) in traversal order idempotent. In the forward direction take the selected return \(c_{zx}\). In the reverse direction every composite involving a top-level external arrow has strictly positive base advance, which doubles on squaring a loop. Thus the fibres are intrinsic, since each is strong. Collapsing internal arrows to identities recovers the base category. Indeed all lifts with the same advance become equal by composing with internal arrows to change either end, and different advances remain separated by projection. The indecomposable nonidentity base arrows are exactly the unit advances, so every induced automorphism is a rotation. No rotation carries the two size patterns to one another for \(n\ge5\). These categories are skeletal with only identity isomorphisms because positive words cannot become empty, so even equivalence is excluded.

### 7.3. Exact game computation

Set \((T_0,\ldots,T_q)=(y,p,0,\ldots,q-2)\) and define
\[
 u_0=1/q,\qquad u_{j+1}=(1-u_j)/q,\qquad
 a=\left(\sum_{j=0}^q u_j\right)^{-1}
   =\left(1+\frac{1-(-1/q)^{q+1}}{(q+1)^2}\right)^{-1}<1 .
\]
The sum follows by subtracting the fixed point \(1/(q+1)\) from the recurrence. On \(S\) use unnormalized primal entries \(u_j\) on \(T_j\) and zero elsewhere. The first \(q\) rows there give 1, the last gives \(1+u_q\), and all remaining vertices hit \(y\), giving at least 1. For the dual put \(u_{q-1-j}\) on \(T_j\) for \(0\le j<q\), zero on \(T_q\), and \(u_q\) on the rim vertex \(q-1\), zero elsewhere. Each column on the list gives 1 by the recurrence. The remaining nonzero columns have values \(u_q,q u_q\) at \(q-1,q\). Both laws have mass \(1/a\), proving \(v_q(S)=a\). On \(S^+\) the uniform law on the list works on both sides at value 1, as every outside row hits \(y,p\) and an outside column receives at most one list arc. Substituting the tight cycles gives \(v_q(L)=1\).

By the game action of [Pillar 15, (2)](../astra_datg15_operadic_substitution_and_grand_allq_unification/report.md), the base game now has diagonal \(t_0=t_d=a\), all others 1, and entries \(q\) on the cyclic successor. Indeed with the block masses fixed, internal conditional laws optimize independently. Solving \(t_i x_i+q x_{i+1}=1\) cyclically gives a positive primal, and the reverse recurrence gives a positive dual. Each affine step maps \([0,1/q]\) into its strictly positive part with Lipschitz constant at most \(1/q\), so the cyclic fixed points exist and are unique. Their sums agree by pairing the two equations. Put \(r=-1/q\) and let \(P_j(d)\) be the sum of the products of the \(t_i\) over cyclic windows of \(j\) positions, including \(P_0=n\). Iterating one lap and normalizing gives
\[
       v_q(X_d)=1/Z_d,\qquad
       Z_d=\frac{\sum_{j=0}^{n-1} r^j P_j(d)}
                    {q(1-r^n a^2)} .                              \tag{31}
\]
Each of the two special positions occurs \(j\) times. A window containing both spans one of the two intervening directed distances. Thus for \(0\le j<n\)
\[
 P_j(d)=n-2(1-a)j+(1-a)^2\big((j-d)_+ +(j-n+d)_+\big).
\]
It follows that
\[
             Z_1-Z_2=
     \frac{(1-a)^2\sum_{j=2}^{n-2}r^j}{q(1-r^n a^2)}>0 .           \tag{32}
\]
The alternating sum starts with a positive even power and has strictly decreasing absolute terms. This proves (29). \(\square\)

### 7.4. A sufficient marking

In the algebra mark the subspaces
\[
       F_0=\bigoplus_x K e_x,\qquad
       F_1=F_0+\operatorname{span}_K\{[a]:a\text{ an original arc}\}.
\]
The higher arc filtration is \(F_j=F_1^j\), allowing shorter words via identities. The primitive idempotents of \(F_0\) give the vertices up to permutation. Precisely
\[
             A_{xy}=\dim_K e_y(F_1/F_0)e_x .                        \tag{33}
\]
Every individual arc is positive, the graph is simple, and the path classes form a basis. A shortcut can place a longer product in \(F_1\), which is why filtration suffices even when word length fails to grade the algebra. Equivalently, in the derived category mark the regular projective with its vertex splitting and the indicated subspace of its opposite endomorphism algebra. Then (33) reconstructs the entire game and the order threshold. Merely specifying the standard heart cannot suffice by Theorem 8. No minimality of the marking is asserted.


## 8. Verification and scope

Run the [standalone verifier](verify_astra_datg32.py) from the repository root.

```bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg32_derived_directed_sheaves_and_categorified_allq/verify_astra_datg32.py
```

It uses Python integers, rational numbers and prime-field arithmetic. No tolerance decides a test. The command exited 0. A separate timed run of the same script and flags took 1.91 seconds with peak resident memory 17,072 KiB, empty standard error and no bytecode cache in the deliverable directory. These measurements describe this environment.

| Check | Recorded results |
|---|---|
| Interval orders and resolutions | 12 parameter pairs, 4,541 vertex pairs, bimodule cuts through two laps, Euler and Hochschild ranks, matrix monodromy |
| Substitution | 1,114 comparisons with normalized bar differentials and 20 positive-advance sectors of cyclic substitutions |
| Comma categories | \(E_2\) ranks \((1,2,6)\) and \((1,10,15)\) in positions \(00,10,01\) |
| Cyclic resolutions and descent | 20 period and field combinations, four covers, both parities of the modular transgression |
| Prime cylinders | Three graphs, 40,321 short words, aggregate finite chain dimensions \((100366,208029,108105)\), vertex Ext totals \((442,849,410)\) |
| Positive maps | Six prime graphs, 22,224 pair closures, the contraction identity, flatness, windows and both game witnesses |
| Morita equivalences | Cut products and full corners, three pairs of expanded graphs with exact primal and dual values |

**What is compared.** For the substitution tests the base is a free directed line and fibres are discrete or complete bipartite orientations. The resulting category is an ordinal sum of antichains. The code computes Ext directly on chains of that poset, including both outer actions, then compares with the four rows of Theorem 3. For cyclic discrete substitutions a fixed advance lifts a string to strictly increasing times, with a free colour at each interior time. This gives a separate finite bar calculation even when the end vertex repeats. In the cover calculation the code takes an edge representative of the upstairs cohomology class, applies the horizontal differential, lifts through the vertical incidence differential and applies the next horizontal differential. A nonzero constant measures the transgression.

For the cylinders the tests use \((q,k)=(2,2),(5,3),(6,2)\) and \(m=2q+1\). The program propagates exact multiplicities, voltages and residual types along every short walk. It retains all exit words in the residual basis and cuts off the upper horizontal count at \(m\) for the finite subcomplexes of (22). Each first-boundary column is zero or a coordinate vector. Each second-boundary column is a difference of two coordinates, with a distinguished zero endpoint allowed. Joining two previously separate components at every such difference proves independence over every field by leaf elimination in the resulting forest. The code checks the composite, image and dimension identities, then separately the linear terms remaining under Hom to vertex simples. The unbounded resolution is justified by the basis proof of Theorem 6.

For the rank separation, pair closure adjoins every vertex distinguishing two current members, in either direction. Reaching all vertices from every pair excludes a proper nonsingleton module. Products of a given length are represented by the corresponding power of \(T\) or the reset. The verifier compares both sides of the defining relations and checks the dual and primal scores on every vertex. For (29) the code constructs the actual two-level substitutions and tests the lifted strategies on every row and column, in addition to the base recurrence and (32).

**Limits.** The finite calculations are audits of the formulas. The all-parameter arguments are the proofs above. There is no assertion of a general word-problem algorithm, a finite test for the existence of all possible cone diagrams, or a Lean formalization. At a fixed cutoff, the examples show why neither the unmarked derived category nor the vertex Ext table by itself identifies the CH threshold. Whether finite global dimension alone suffices for the weighted inequality, and whether every graph in the class satisfies that inequality, remain open here.

