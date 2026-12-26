# Directed girth through representations of truncated path algebras

**DATG 36 · Cartan forms, King stability and Hall numbers for every integer \(q\ge 2\)**

## Abstract

The first two radical layers of the projectives of a truncated quiver algebra determine a matrix game. We realize its value in two ways. A fixed framed representation has a slice of its King cone whose maximum is the value. On the other side, subrepresentations of explicit star representations detect the rational upper bounds. We determine the irreducible components of these quiver Grassmannians and count their points over finite fields. At an optimum with a fully supported maximizing law, each nonempty variety at the optimal ratio is a product of ordinary Grassmannians.

Two consequences for weighted Caccetta–Häggkvist have sharp equality statements. A bound on the symmetrized Cartan entries forces every equality support to be a directed \((q+1)\)-cycle or a singleton. A second criterion excludes one configuration consisting of a bypass and an incoming arrow. It covers every algebra of finite or tame representation type. For this class a nonsingleton equality graph must itself be the directed \((q+1)\)-cycle.

The numerical Coxeter transformation of a tight interval, whenever defined, is orthogonal and eventually has infinite order at fixed \(q>2\). On strong prime quivers its Mahler measure can be arbitrarily large. Finally, for every cutoff, two strong examples with nonsingular Cartans have the same Cartan spectrum, Coxeter polynomial and all labeled indecomposable counts over every finite field. One attains the CH threshold and the other has strict slack.

The unrestricted conjecture remains open. The [companion verifier](verify_astra_datg36.py) tests finite instances. The universal arguments are proofs over the indicated fields.

## 1. Conventions and inputs

Let \(D\) be finite, nonempty, simple and loopless, with tail rows \(A_{ij}=[i\to j]\). A path in the path algebra is a walk. Assume **\(q\)-freeness**, meaning no positive closed walk of length at most \(q\). In particular there are no opposite arrows. Put
\[
 N=q+1,\quad h(X)=1+X+\cdots+X^q,\quad
 E=kD/J^N,\quad C=h(A),\quad M=I+qA,
\]
where \(J\) is the arrow ideal. We use traversal order, right modules, \(P_i=e_iE\), simples \(S_i\) and column dimension vectors. Write \(\mathbf1\) for the all-ones column, \(\mathcal J=\mathbf1\mathbf1^\top\), and \(\Delta\) for the probability simplex. Finite minimax gives
\[
 v_q(D)=\max_{w\in\Delta}\min_i(Mw)_i
       =\min_{p\in\Delta}\max_j(M^\top p)_j.                    \tag{1}
\]
Weighted CH means \(v_q(D)\le1\). Homogeneity gives the formulation for all nonnegative weights, including zero. The uniform law gives the literal inequality \(1+q\delta^+\le n\). All dimensions and counting matrices have integer entries before any change of scalars. Numerical Coxeter matrices live over \(\mathbb Q\). For varieties we use an algebraically closed field, with characteristic zero for the generic differential tests. All graph inequalities are over \(\mathbb R\).

Here are the precise earlier inputs.

* [Pillar 3, §§4–5](../astra_datg3_quiver_path_algebra_nullstellensatz_modq_allq/report.md) supplies the path basis, simple resolutions and the bypass criterion. Its formula (16) is
  \[
  \dim HH^1(E)_a=\sum_{i\to j}(A^{a+1})_{ij},\qquad 1\le a<q.
  \]
  In particular positive degrees **can occur**. The arrows \(s\to u\to t,\ s\to t\) already give one. The hypothesis excluding short closed paths does not exclude parallel paths. We use the actual vanishing implication of Theorem 9 and the equality result of Theorem 7.
* [Pillar 4, Lemmas 12–13](../astra_datg4_beyond_hamidoune_submodular_isoperimetry_allq/report.md#82-an-induced-obstruction-with-two-antichains) gives strictification and the two neighborhood antichains for an induced-minimal violation. [Pillar 15, §1](../astra_datg15_operadic_substitution_and_grand_allq_unification/report.md) gives the girth and game laws of complete lexicographic substitution. Its reduction at minimum order also imposes primality and irregularity. We use only the induced-minimal facts where heredity matters.
* [Pillar 14, §§2–5](../astra_datg14_graph_cstar_algebras_kms_and_free_prob_allq/report.md) supplies the reciprocal interval identity and the cyclic-layer theorem. Its graph-algebra \(K\)-groups use a different presentation from the Cartan cokernel here.
* [Pillar 20, §6](../astra_datg20_directed_homotopy_dspaces_fundamental_cat_allq/report.md) treats cancellation and acyclicity of the cover with short-path relations. The tree in §7 below covers the **underlying graph** with monomial zero relations lifted. It has no short-path identifications.

## 2. Projectives, heights and substitution

### Theorem 1. Homological dimensions and the numerical pencil

Let \(H_i\) be the supremum of lengths starting at \(i\) in the original graph, \(H=\max H_i\), allowing infinity. Write \(F_b(a)=2\lfloor a/N\rfloor+[a\bmod N\ge b]\) for \(1\le b<N\), with \(F_b(\infty)=\infty\). Then
\[
\begin{split}
 [P_i:S_j]&=C_{ij},\qquad C_{ii}=1,\qquad
 \operatorname{LL}(P_i)=1+\min(q,H_i),\\
 \operatorname{LL}(E)&=1+\min(q,H),\qquad
 \operatorname{gl.dim}E=F_1(H),\\
 \operatorname{findim}E&=\max\left(\{0\}\cup
 \{1+F_{N-l}(H_j):1\le l\le q,\ H_j<\infty,\
                (\mathbf1^\top A^l)_j>0\}\right).              \tag{2}
\end{split}
\]
Here findim is the supremum of finite projective dimensions of finite dimensional right modules. In particular global dimension is finite precisely for DAGs. On every \(I(qd+1,d)\), \(d\ge1\), the three dimensions in order are \(N,\infty,0\), where the first is Loewy length.

For the hereditary quiver the Euler–Ringel form is \(x^\top(I-A)y\). For \(E\) of finite global dimension it is \(x^\top C^{-1}y\). More generally, put \(C(t)=h(tA)\). Then
\[
 C(t)^{-1}=(I-tA)(I-t^N A^N)^{-1},\quad
 \det C=\prod_{\lambda\in\operatorname{Spec} A} h(\lambda)
       =\prod_{\substack{\zeta^N=1\\\zeta\ne1}}\det(I-\zeta A).   \tag{3}
\]
The spectrum includes algebraic multiplicity. If \(\det C\ne0\), define
\[
 \Phi=-C^\top C^{-1},\qquad
 \chi(X)=\det(XC+C^\top)/\det C.                                 \tag{4}
\]
The polynomial is reciprocal with constant one. In infinite global dimension the inverse at \(t=1\), if defined, gives a numerical pairing. An ordinary alternating sum of all Ext dimensions need not exist. At singular \(C\) we keep the pencil and make no inverse-based definition.

**Proof.** The layer and simple resolution formulas of Pillar 3, (14)–(15), give the first lines of (2) since the successive degrees are \(rN,rN+1\). The largest simple projective dimension is the global dimension, by composition series and the radical filtration (also for arbitrary modules by semisimple layers). A vertex has infinite height exactly when it reaches a cycle. The hereditary formula also holds on arbitrary finite dimensional quiver representations by the vertex-to-arrow Hom differential described in §5. The formal inverse follows from the same resolution. Specialization in the acyclic case is polynomial. Factor \(h\) to obtain (3), take the determinant of \((XI-\Phi)C\) for (4), and transpose to get reciprocity. In particular (3) works even when \(1\) is an adjacency eigenvalue.

For the last line of (2), a path of length \(l\) ending at \(j\) generates a right ideal isomorphic to \(P_j/P_jJ^{N-l}\). The first missing extensions have length \(N-l\), their kernels next require \(l\) further arrows, and the two steps repeat. Indeed at each stage the distinct minimal missing prefixes generate disjoint path ideals by unique factorization. Thus the test lengths are \(0,N-l,N,2N-l,2N,\ldots\), giving \(F_{N-l}(H_j)\).

For completeness, let \(U\subset PJ\) be a first syzygy inside a finite projective cover, filtered by \(U\cap PJ^r\). In the associated graded choose endpoint-wise complements in degree \(r\) to the extensions by one arrow of degree \(r-1\), starting with zero in degree zero. In the ambient projective, extension from degree \(r-1\) tensored over \(k^V\) with the arrow space is injective for \(r<N\), by the unique last arrow. Induction shows that all surviving extensions of the chosen bases form a graded basis. Lift the basis generators preserving endpoints. The lifted extensions form a filtered basis, and extensions past degree \(q\) vanish. Each generator therefore gives exactly one of the indicated cyclic modules, and their sum is direct. This bounds every finite projective dimension. Conversely quotient a projective by the ideal of any indicated path. This is a projective cover with that nonzero kernel, attaining the proposed value. \(\square\)

### An explicit substitution calculus

For \(D=B[H_i]\) use \(B\) also for the base adjacency, \(T=\bigoplus A_{H_i}\), and the rectangular block-indicator matrix \(U\). Thus \(A=T+UBU^\top\). In the ring of polynomials modulo \(t^N\) put
\[
 R=\bigoplus h(tA_{H_i}),\quad L=U^\top R U,\quad
 K=tB(I-LtB)^{-1}.
\]
The inverse is the finite geometric sum through degree \(q\). With \(\Sigma\) denoting the sum of the coefficients of the unique degree-\(<N\) representative,
\[
 C=C_0+Z,\qquad C_0=\bigoplus C_{H_i},\quad Z=\Sigma(RUKU^\top R).
                                                                    \tag{5}
\]
Indeed, separate a walk at every crossing. An intermediate block contributes its total internal walk series, a diagonal entry of \(L\). The first and last block retain the marked endpoint series. This proves (5), including the order of the noncommuting factors. Substituting \(t=1\) before reducing would count long walks.

Here are smaller determinant and inverse formulas, including singular child inputs. Write \(K_b=[t^b]K,\ R_a=T^a\), and
\[
 F=[R_a U]_{0\le a<q},\quad G=\operatorname{col}_{0\le c<q}(U^\top R_c),
 \qquad W_{ac}=\sum_{1\le b\le q-a-c}K_b .
\]
Brackets in \(F\) denote horizontal concatenation. Then \(Z=FWG\). For \(D_0=C_0+sI\), let \(T_0=I+WG D_0^{-1}F\). Direct block elimination gives
\[
 \det(C+sI)=\det D_0\det T_0,\quad
 (C+sI)^{-1}=D_0^{-1}-D_0^{-1}F T_0^{-1}WG D_0^{-1}.              \tag{6}
\]
For the pencil use the determinant formula with
\[
 D_0=XC_0+C_0^\top+sI,\quad F'=[F,G^\top],\
 G'=\operatorname{col}(G,F^\top),\quad W'=\operatorname{diag}(XW,W^\top).
\]
These identities follow by taking the two Schur complements of the matrix with block rows \((D_0,F),(-WG,I)\), and solving its first block column. Work over rational functions, cancel and set \(s=0\) for determinants and for the inverse when nonsingular. Equations (4)–(6) compute the full matrix and polynomial with corrections of sizes \(q|B|\) and \(2q|B|\), respectively.

For (2) a vertex has infinite height if its block can reach a cyclic base component or any block with an internal cycle. Otherwise its height at \(u\in H_i\) is
\[
 H^{\rm int}_{i,u}+
 \max_{i=i_0\to\cdots\to i_r}\sum_{a=1}^r(1+\max_v H^{\rm int}_{i_a,v}).
\]
The trivial base path is included. This follows by independent choices of longest internal runs under complete joins. The terminal-path test in (2) uses the coefficients before summation in (5). This handles nonuniform and iterated substitution without a regularity assumption.

## 3. Intervals and the arithmetic of the unit circle

### Theorem 2. Nullity, determinant growth and Coxeter order

Take \(n=qd+1,\ d\ge1\), and let \(S_n\) be the forward cyclic shift. Write \(f(z)=z+\cdots+z^d,\ c(z)=h(f(z))\), and \(P_a(z)=1+\cdots+z^{a-1}\). Then \(A=f(S_n)\), \(C=c(S_n)\). The entry at forward offset \(b\in[0,n-1]\) is exactly \([z^b]c(z)\), since \(\deg c=n-1\). Its nullity in characteristic zero is
\[
 \gcd(n,q+1)-1+
 [q\ {\rm odd}]\big(\gcd(n,q-1)-1-[2\mid n]\big).               \tag{7}
\]
In particular even the tight cycle has singular Cartan. Define the monic polynomial
\[
 H_q(z)=\sum_{j=0}^q(-1)^j P_q(z)^{q-j}.
\]
Then
\[
 \det C=h(d)\operatorname{Res}(P_n,H_q).
                                                                    \tag{8}
\]
For nonsingular inputs the Fourier eigenvalues of \(\Phi\), hence all the factors of its characteristic polynomial, are
\[
 \phi_\xi=-c(\xi^{-1})/c(\xi),\quad \xi^n=1,\qquad
 \chi(X)=\prod_{\xi^n=1}(X-\phi_\xi).
\]
The entry of \(\Phi\) at offset \(b\) is \(n^{-1}\sum_\xi\phi_\xi\xi^{-b}\). It is a rational orthogonal matrix. Its polynomial has Mahler measure one. For every fixed \(q>2\) and all sufficiently large nonsingular \(d\), the matrix nevertheless has infinite order.

For a fixed-size determinant formula remove from \(H_q\) the factor
\[
 U_q=P_{q+1}\quad(q\text{ even}),\qquad
 U_q=P_{q+1}P_{q-1}/(z+1)\quad(q\text{ odd}),
 \qquad R_q=H_q/U_q .
\]
For nonsingular inputs,
\[
 \det C=h(d)\prod_{R_q(\alpha)=0} P_n(\alpha),\qquad
 |\det C|=\frac{h(d)\,\mathfrak M(R_q)^n}{|R_q(1)|}
               \big(1+O_q(\rho_q^n)\big),\quad 0<\rho_q<1.         \tag{9}
\]
Here \(\mathfrak M\) of a monic polynomial is the product of \(\max(1,|\alpha|)\) over its roots with multiplicity. It exceeds one for \(R_q\) when \(q>2\). Nonsingular degrees include all multiples of \(q^2-1\).

**Proof.** The Fourier columns \((\xi^i)_i\) diagonalize the shift. For \(\xi\ne1\) the identity \(f(\xi)P_q(\xi^d)=-1\) from the interval calculation in Pillar 14 changes variables to \(z=\xi^d\), permuting the nontrivial \(n\)-th roots. The product of \(P_q(z)\) over them is one since \(\gcd(n,q)=1\). Thus \(c(\xi)=H_q(z)/P_q(z)^q\) gives (8).

At \(z=1\) the polynomial \(H_q\) is nonzero. A unit root elsewhere requires \(|P_q(z)|=1\), equivalently \(z^q=z\) or \(z^q=z^{-1}\) by equal chord lengths. In the first case \(P_q(z)=1\) and \(h(-1)=0\) exactly for odd \(q\). In the second \(P_q(z)=-z^{-1}\) and \(h(z)=0\). The only possible overlap is \(-1\). The roots are simple. Indeed the outer polynomial \(Y^q h(-1/Y)\) has simple roots, and \(P_q'\) has no unit zero. At a root of \(P_q\) this is simplicity. Elsewhere on the circle the real part of \(zP_q'/P_q\) is \((q-1)/2\) by summing over its unit roots. This proves (7) and the formula for \(U_q\). The nontrivial roots of each removed factor are permuted under powering by \(n\) in the nonsingular case. The product of their \(P_n\)-values is therefore one, also at the overlap. The degree of \(H_q\) is even, so interchanging the resultant arguments introduces no sign. This proves (9) by factoring \(\alpha^n-1\) at the finitely many roots off the circle.

For even \(q>2\), \(R_q\) is nonconstant monic with constant term one and no unit root. For odd \(q\), \(H_q(0)=0\) and \(H_q'(0)=(q+1)/2\), with \(U_q(0)=1\). Thus the product of the moduli of the nonzero roots of \(R_q\) exceeds one. The remaining even endpoint has \(R_q=1\).

Fourier inversion gives the matrix formula. Complex conjugacy gives orthogonality. To prove the order claim, set \(a=q(q-1)\),
\[
 F(z)=z^a H_q(1/z)/H_q(z).
\]
This equals \(c(\xi^{-1})/c(\xi)\) at the transformed roots. If the matrix has finite order, \(F(e^{2\pi i/n})\) is a root of unity in the \(n\)-th cyclotomic field, hence has order dividing \(2n\). Indeed adjoining a primitive \(m\)-th root would otherwise increase the degree, by the totient formula at \(\operatorname{lcm}(m,n)\). Since \(F(1)=1\), its continuous argument near angle zero is \(O_q(|\theta|)\). Thus \(F(e^{2\pi i/n})^2=e^{2\pi i k/n}\) with \(|k|\) bounded independently of \(n\). Infinitely many such \(n\) would give \(F(z)^2=z^k\) identically for some fixed \(k\). For odd \(q\) the initial Laurent coefficient of \(F\) is \(2/(q+1)\), impossible. For even \(q>2\), \(F(0)=1\), so the identity forces \(F=1\). But the coefficients of \(z\) and \(z^{a-1}\) in \(H_q\) are \(q/2\) and \(q\). This proves the claim. \(\square\)

## 4. Strong primes with roots off the circle

### Theorem 3. A spectral classification for a symmetric closing layer

Take \(N\) layers of size \(m\ge2\). Use identity matchings forward between consecutive layers and an irreducible symmetric \(0,1\) matrix \(B\) from the last to the first. Diagonal entries of \(B\) join different vertices. These graphs are strong, \(q\)-free and prime for substitution. Here a module is a vertex set seen uniformly in each direction by each outside vertex, and prime means that no proper module has more than one vertex. If \(t\) runs through the real eigenvalues of \(B\), then
\[
 \det C=\prod_t(1-t)^{N-1},\qquad
 \chi(X)=\prod_t p_t(X),\qquad
 p_t=1+X^N+(1+t)\sum_{j=1}^{N-1}X^j,                              \tag{10}
\]
where \(\chi\) requires \(1\notin\operatorname{Spec}B\). Write \(a=(N+1)/(N-1)\). Each factor has at most one reciprocal pair off the unit circle. It has a positive such pair precisely for \(t<-a\), and a negative one precisely for
\[
 t>a\ \ (N\text{ odd}),\qquad t>1\ \ (N\text{ even}).
\]
Boundary roots on the circle are included in the unit part. In particular for \(B=\mathcal J_m,\ m\ge4\), the Mahler measure lies strictly between \(m-1\) and \(m+1\).

**Proof.** Full laps move the label along \(B\), giving strong connectivity, and layer displacement gives the girth bound. An external vertex cannot see every member of a set meeting two layers in either direction. Such a module would have no crossing edge. A pair in one layer is distinguished by an external matching neighbor, proving primality.

Orthogonal diagonalization on labels gives cyclic shifts \(W_t\) of size \(N\) with last weight \(t\). They satisfy \(W_t^N=tI\) and \(\det(I-W_t)=1-t\). Thus \(C_t=(1-t)(I-W_t)^{-1}\) for \(t\ne1\), and the determinant identity extends polynomially. Multiplying the pencil by the two inverse Cartans reduces the monic polynomial to
\[
 \det((1+X)I-W_t-XW_t^\top)/(1-t).
\]
Interchanging the transpose factors has no effect on the determinant. At \(t=1\) the numerator vanishes. The terms using one corner entry are the two full cycles contributing \(-t(1+X^N)\). Those using both contribute \(-t^2X P_{N-1}(X)\), since the length-\(j\) open tridiagonal determinant is \(P_{j+1}(X)\) by the two-term continuant recursion. Subtraction at \(t=1\) proves (10).

Now \((X-1)p_t=X^N(X+t)-tX-1\). For \(|t|\ne1\) the circle map \((tz+1)/(z+t)\) has winding number \(-1\) for \(|t|<1\) and \(1\) for \(|t|>1\), by the zero and pole positions. A continuous argument starting at zero shows that the difference from \(N\theta\) in the order \(N\theta-\arg\) hits at least \(N+1\) or \(N-1\) distinct multiples of \(2\pi\) on \([0,2\pi)\). This counts distinct unit roots including the extra root 1. For \(t=-1\) use \(1+X^N\). Reciprocity and real coefficients force any exceptional pair to be real. Substitution of \(X=e^u,\ u>0\), gives
\[
 t=-\sinh((N+1)u/2)/\sinh((N-1)u/2).
\]
For \(X=-e^u\) the ratio is positive, with the same hyperbolic sines for odd \(N\) and cosines for even \(N\). The positive ratios increase strictly to infinity by logarithmic differentiation, since \(x\coth x\) and \(x\tanh x\) increase on \(x>0\). Their initial limits give the asserted thresholds. For \(t=m\ge4\) at \(X=1-m,-1-m\) the terms \(X^N(X+m)\) have opposite signs and dominate \(|mX+1|\), since \((m-1)^3>m(m+1)+1\). All other modes for the all-ones cut have \(t=0\). \(\square\)

The game is at most one throughout this class by [Pillar 14, Theorem 8](../astra_datg14_graph_cstar_algebras_kms_and_free_prob_allq/report.md). For the all-ones cut put \(s=(-1/q)^q\),
\[
 a_0=\frac{q+s}{N(qm+s)},\qquad
 a_i=\frac1N+(-1/q)^i(a_0-1/N).
\]
The numbers are positive, since \(0<a_0<1/N\). They satisfy \(a_i+qa_{i+1}=1\) for \(i<q\), \(a_q+qm a_0=1\). The law proportional to \(a_i\) at each vertex of layer \(i\) and its layer reversal are opposing equalizers. Thus \(v_q=1/(m\sum_i a_i)\). The Mahler growth occurs within the weighted CH class.

## 5. King cones and generic decomposition

We use the sign in which \(\theta(d)=0\) and every subobject has weight \(\le0\). Stability means strict inequality on nonzero proper subobjects. This is the negative of the subobject sign in [King, Definition 1.1 and Theorem 4.1](https://www.math.uni-bielefeld.de/~sek/sem/stability/king.pdf). For a fixed object the inequalities use its actual subdimensions. For a dimension vector the question is existence of a semistable object. These give different sets in general.

### Generic tests on the original quiver

Let \(Z\) be an irreducible component of the representation variety of dimension \(d\). Write \(e\hookrightarrow_Z d\) if **every** object in \(Z\) admits subdimension \(e\). Then the exact set of effective real weights is
\[
 \bigcup_Z\{\theta:\theta(d)=0,\quad
          \theta(e)\le0\ \text{for all }e\hookrightarrow_Z d\}.     \tag{11}
\]
This is a union of rational polyhedral cones. In the unbound case there is one component. For the truncated algebra a single convex cone is not presumed.

Indeed the incidence of representations preserving given subspaces is closed over the product of vertex Grassmannians. Projection is proper, so the representations admitting \(e\) form a closed set. Avoid all the proper such closed subsets at once, a finite intersection of dense opens in \(Z\). This proves (11), including the distinction between generic and special objects.

Here are effective descriptions of the tests in (11).

1. For the ordinary quiver put \(f=d-e\). Use independent generic arrows \(X\) on \(e\), \(Y\) on \(f\). The test is surjectivity of
   \[
    \partial_{X,Y}:\bigoplus_i\operatorname{Hom}(k^{e_i},k^{f_i})
       \longrightarrow\bigoplus_{i\to j}\operatorname{Hom}(k^{e_i},k^{f_j}),
       \qquad H\longmapsto(H_j X_{ij}-Y_{ij} H_i)_{ij}.           \tag{12}
   \]
   This is the [Schofield generic subdimension test](https://doi.org/10.1112/plms/s3-65.1.46). To see directly why cycles cause no difficulty here, the incidence variety is a vector bundle over the Grassmannian product. In split coordinates preserving \(e\), the only missing blocks in the derivative of projection are the lower-left blocks, supplied precisely by (12) by varying the subspaces as graphs. The diagonal blocks \(X,Y\) are arbitrary. In characteristic zero dominance is equivalent to surjective differential somewhere by generic smoothness and the rank criterion. Properness then gives the claim. Kernel and cokernel are Hom and \(\operatorname{Ext}^1\), respectively, by the same split-block description of extensions modulo change of splitting. Their dimension difference is the Euler–Ringel form. A symbolic full minor decides the test, or one may use a grid of size one more than the row count in each independent scalar, by the univariate root bound applied successively.
2. For \(E\), enumerate arrays \(l_{ir}\ge0,\ 0\le r\le q,\ \sum_r l_{ir}=d_i\). Use flags \(V_i=F_{i0}\supseteq\cdots\supseteq F_{iN}=0\) with these successive quotient sizes, and impose \(X_{ij}F_{ir}\subseteq F_{j,r+1}\). The incidence is an irreducible vector bundle over the flag product. Its projective-base projection has closed irreducible image. These images cover, since every representation has the radical flag. Keep the maximal distinct images, or use all images in (11) with the same proof. For an explicit finite test choose standard flags and independent indeterminates for every permitted block. Over the algebraic closure of their function field test the subspace equations on each ordinary pivot chart. Concretely, set pivot rows of \(U_i\) to the identity, introduce free rows and unknown matrices \(L_{ij}\), and test whether the ideal of \(X_{ij}U_i-U_j L_{ij}\) is proper on some chart. The Nullstellensatz and elimination give a finite decision. Change of bases transports standard flags to every flag, so closedness gives precisely the required universal tests on the image. This procedure accounts for relations even when (12) for the free quiver would give another answer.
3. In thin dimension \(\mathbf1_S\) this simplifies further. For the ordinary quiver take the full induced arrow support, and for the bound quiver take every maximal subset \(F\) of those arrows containing no \(N\)-walk. Products of scalars show that the latter components are exactly coordinate spaces. On a chosen support the tests are the successor-closed subsets. Equivalently
   \[
      \theta|_S=\sum_{i\to j\in F} a_{ij}(e_i-e_j),\qquad a_{ij}\ge0 .
                                                                    \tag{13}
   \]
   To prove sufficiency sum over a closed set. Conversely a functional nonpositive on the generators is nondecreasing along arrows. After subtraction of a constant it is a nonnegative combination of indicators of upper level sets, all successor-closed. Separation proves (13). Integral \(\theta\) has integral flows by the augmenting path algorithm with supplies and demands at the vertices. Thus its flow monomial gives a semi-invariant nonzero on the support. For stability the support must be weakly connected and a flow positive on every supported arrow must exist. Necessity follows by subtracting a sufficiently small positive multiple of the sum of all generators before applying (13), and sufficiency by an entering arrow for every nontrivial closed cut. A disconnected component and its complement cannot both have negative weight.

### Ordinary canonical decompositions

For arbitrary \(d\) a finite generic algorithm complements (12). For each nontrivial split \(d=e+f\), require both (12) and its reverse to be surjective at a common pair. The two nonempty open conditions automatically intersect. If such a split exists, recurse on the two parts. Otherwise output \(d\) (omit the zero vector). Indeed the map taking a pair of representations and a change of bases to the conjugated direct sum has free diagonal variations and off-diagonal variations exactly the two differentials. The same characteristic-zero dominance argument applies, now with constructible image containing a dense open when dominant. A finite union of nondense images cannot cover a dense open. Recursion on generic factors is valid since a dominant map remains dominant on a dense open. Krull–Schmidt gives uniqueness of the resulting multiset. This is a rank implementation of the canonical decomposition in the setting of [Schofield](https://doi.org/10.1112/plms/s3-65.1.46). We apply it only to unbound representations.

There is a closed answer on **every** connected induced support of constant dimension \(r>0\), hence on all connected primes and intervals. Put \(b=|E(S)|-|S|+1\), counting arrows. Generically every arrow is invertible. Gauge an undirected spanning tree to identities, using inverses against orientations. There remain \(b\) independent invertible matrices up to simultaneous conjugation.

* At \(b=0\) one obtains \(r\) copies of the same thin tree representation.
* At \(b=1\) a simple spectrum gives \(r\) pairwise nonisomorphic thin summands.
* At \(b\ge2\) the generic object is a brick. The first matrix may be diagonal with distinct eigenvalues and the second invertible with no zero entry. Their common centralizer is scalar, an open minimal-kernel condition. They also have no common proper nonzero invariant subspace, since the invariant subspaces of the first are coordinate subspaces. On strong supports every subrepresentation has constant rank by directed propagation, so this last assertion gives simplicity.

In the brick case the generic isomorphism classes have \(1+(b-1)r^2\) parameters by orbit dimension. On a strong support the thin invertible moduli are explicitly \((k^\times)^b\), and the simple-spectrum case is given by the unordered distinct eigenvalues. On \(I(qd+1,d)\), \(b=1+n(d-1)\), giving the transition at \(d=1\). In the truncated thin case the generic summands on each component are instead the weak components of its support. On the open stratum of nonzero coordinates the same tree gauge gives a torus of dimension \(|F|-|S|+\#\pi_0(F)\). For instance a full nonzero cycle cannot survive the truncation.

### Theorem 4. A fixed King object and a determinant at the original weight

Let \(m_{ij}=M_{ij}\). These multiplicities are intrinsic to the labeled modules
\[
 T_i=S_i\oplus(\operatorname{rad}P_i/\operatorname{rad}^2P_i)^{\oplus q}.
\]
Use an auxiliary star with central source \(U=k^n\) and targets \(V_j=\bigoplus_i k^{m_{ij}}\). For every slot \((i,j,a)\) put one arrow \(U\to V_j\) projecting onto coordinate \(i\) and inserting into that slot. Adjoin a one-dimensional vertex \(f\) with arrows to the members of a basis of **each** old space. This framed representation \(R\) is a brick, because the basis arrows force every endomorphism to be the same scalar. Its longest path has length two, so it obeys the same truncation at every cutoff.

For \(x\ge0,\ t\ge0\) set
\[
 \theta_U=t,\qquad \theta_j=-x_j,\qquad
 \theta_f=\sum_j x_j\dim V_j-nt .
\]
Then
\[
 R\text{ is }\theta\text{-semistable}\quad\Longleftrightarrow\quad
 Mx\ge t\mathbf1,\qquad
 v_q(D)=\max_{\substack{x\in\Delta\\R\ {\rm semistable}}} t.      \tag{14}
\]
In particular weighted CH says that the slice has no point with \(t>1\). It suffices to exclude integral weights with \(t>\sum_j x_j\) and \(x\ne0\). For integral nonnegative \(x,t\) feasibility is equivalent to nonvanishing at \(R\) of a determinantal semi-invariant of character \(\prod_v\det(g_v)^{-\theta_v}\), with no multiplication of the weight.

**Proof.** A subrepresentation containing \(f\) is the whole. Otherwise let \(W\subset U\) be its central space, and \(I\) the set of coordinates with nonzero projection. Its targets must contain all corresponding slots, so its weight is at most \(t\dim W-\sum_{i\in I}(Mx)_i\). Conversely the subobject generated by a single coordinate gives each required inequality. This proves (14), and rational polyhedrality justifies clearing denominators for strict failure.

Write \(b_j=x_j,\ r=t\). Make a square matrix of maps
\[
 U^{\oplus r}\oplus k_f^{\oplus\theta_f}
          \longrightarrow \bigoplus_j V_j^{\oplus b_j}.
\]
Under feasibility \(\theta_f\ge0\). For each \(i\) match its \(r\) source copies to distinct among the \((Mb)_i\) target slots labeled \(i\), using the corresponding projection arrows. Place the sum of the selected arrows in each block. Use the basis arrows from \(f\) to fill all leftover slots bijectively. At \(R\) this is a permutation matrix. The determinant as a polynomial in variable arrow maps transforms by the claimed character. Conversely scaling a subobject by \(z\) and its complement by 1 has a finite limit on the representation as \(z\to0\). A semi-invariant nonzero at \(R\) acquires the factor \(z^{-\theta(\text{subobject})}\), which cannot have a pole. This proves necessity. \(\square\)

The construction uses the projective layers of \(D\), followed by a change of quiver. Ordinary thin stability on \(D\) itself has little power to measure the score. On **every** strong graph the full nonzero thin object is simple, and every weight of sum zero works. The separation in §9 therefore applies even to that entire cone. The proof of (14) needs no extension of acyclic semi-invariant saturation to bound quivers.

## 6. The dual game as a quiver Grassmannian

### Theorem 5. Components, Hall counts and equality scales

Take integers \(s>0,\ K\ge0\). In the unframed star of §5 replace each coordinate by a copy \(U_i=k^s\), each slot by a separate copy of \(U_i\), and use the same projections and insertions. Pad the targets by unused coordinates to
\[
 h_j=\max\{K+s,\ s\sum_i m_{ij}\}.
\]
Let \(\mathcal G_{s,K}\) be the quiver Grassmannian with central dimension \(s\) and target dimensions all \(K\), considered as a reduced variety. Then
\[
 \begin{split}
 \mathcal G_{s,K}\ne\varnothing
 &\iff \exists a\in\mathbb Z_{\ge0}^n,\quad
       \sum_i a_i=s,\quad M^\top a\le K\mathbf1,\\
 v_q(D)&=\min\{K/s:\mathcal G_{s,K}\ne\varnothing\}.             \tag{15}
 \end{split}
\]
Nonemptiness is independent of the field. Weighted CH is equivalent to nonemptiness at \(K=s\) for some \(1\le s\le n!q^n\).

The irreducible components over an algebraic closure are indexed without repetition by
\[
 b\in\{0,\ldots,s\}^n,\quad |b|=\sum_i b_i\ge s,\qquad
 c=M^\top b\le K\mathbf1.
\]
Their dimensions are
\[
 \sum_i b_i(s-b_i)+s(|b|-s)+\sum_j(K-c_j)(h_j-K).                 \tag{16}
\]
In particular at \(K=s\) the component counts exhibit three regimes. They vanish identically when \(v_q>1\), are \(O(s^{n-1})\) and nonzero on multiples of some integer when \(v_q=1\), and are \(\Theta(s^n)\) when \(v_q<1\).

**Proof.** Let \(W\subset\bigoplus U_i\) be the source plane and \(B_i\) its projections, of dimensions \(b_i\). We have \(|b|\ge s\) and the generated subspace at target \(j\) is the direct sum \(L_j(B)\) of the indicated copies, of dimension \(c_j\). Shrink the \(b_i\) to integers \(a_i\) of sum \(s\). Conversely the direct sum of any corresponding coordinate planes works, extending targets arbitrarily. Minimax and a rational optimal vertex prove (15). For feasibility at value one take a vertex of the polytope \(\sum p_i=1,\ p\ge0,\ M^\top p\le\mathbf1\). A nonsingular active system has determinant of absolute value at most \(n!q^n\) by expansion, giving the scale bound.

For fixed \(b\) first choose arbitrary \(B_i\in\operatorname{Gr}(b_i,s)\), then \(W\in\operatorname{Gr}(s,\bigoplus B_i)\) and \(T_j\in\operatorname{Gr}(K,V_j)\) containing \(L_j(B)\). This smooth projective iterated Grassmann bundle is irreducible of dimension (16). Its image forgetting the \(B_i\) is closed. Generically all projections of \(W\) are full, since for each separately fullness is a nonempty open condition by \(b_i\le s\le|b|\). On this open set projection images recover the \(B_i\) regularly by constant rank, so the image is birational to the bundle. Moreover generically \(T_i\) meets the distinguished self slot \(U_i\) precisely in \(B_i\). In the quotient by \(L_i\) the two dimensions \(K-c_i,s-b_i\) sum to at most \(h_i-c_i\). Thus membership of a generic point in an image indexed by \(b'\) forces \(b'\ge b\) from source projections and \(b'\le b\) from target intersections. The images cover by construction and none is redundant.

At \(K=s\) divide by \(s\). A feasible \(b/s\) of sum greater than one could be normalized to give strict slack. When \(v_q<1\), perturb an optimal dual slightly toward the uniform law and then inflate slightly to obtain a point of sum greater than one with all inequalities strict, including the coordinate bounds. This gives an interior box of positive volume, and counting mesh points gives the lower bound. At equality only the sum-one hyperplane remains. Rational feasibility supplies the multiples. \(\square\)

**Exact Hall formula.** Over \(\mathbb F_p\) write \({h\brack r}_p=\prod_{i=0}^{r-1}(p^{h-i}-1)/(p^{r-i}-1)\) for \(0\le r\le h\), and zero otherwise. For the same indices as (16) one has
\[
 \#\mathcal G_{s,K}(\mathbb F_p)=
 \sum_b\prod_i {s\brack b_i}_p\ \prod_j {h_j-c_j\brack K-c_j}_p
 \sum_{0\le r\le b}{|r|\brack s}_p
       \prod_i {b_i\brack r_i}_p(-1)^{b_i-r_i}p^{\binom{b_i-r_i}2}.       \tag{17}
\]
Here the sum is by **actual projection ranks**, so intersections of component closures cause no overcount. Count possible \(B_i\) and target extensions first. To impose full projections on \(W\), invert the count of \(s\)-planes in a direct sum of subspaces of \(B_i\) on the product of their subspace lattices. In codimension \(d\) the Möbius number is \((-1)^dp^{\binom d2}\), since summing these coefficients over subspaces gives \(\prod_{i=0}^{d-1}(1-p^i)\) by expanding the product inductively with the Gaussian recurrence. This proves (17). The count sums ordinary Hall numbers with ambient object fixed and both subobject and quotient dimensions prescribed. Each feasible rank stratum even has a rational point over the prime field. In an \(s\)-row basis matrix for \(W\), use \(b_i\) consecutive distinct standard columns cyclically in each successive block, giving total rank \(s\).

**Rigidity at the minimum.** If \(x>0\) is an optimal maximizing law and \(K/s=v_q\), then
\[
 v_q |b|\le b^\top Mx\le K.
\]
Thus \(|b|=s\) and \(M^\top b=K\mathbf1\). Since \(M\equiv I\bmod q\), the candidate \(b=KM^{-\top}\mathbf1\) is unique. It is nonnegative by optimal duality. Nonintegrality gives emptiness. Otherwise \(W=\bigoplus B_i\) and all targets are generated, so the variety is isomorphic to \(\prod_i\operatorname{Gr}(b_i,s)\) by the constant-rank projection maps. On any \(d\)-in/out-regular graph at the optimum one needs \(n\mid s\) and obtains \(b_i=s/n\). In particular a tight interval first appears at scale \(n\), explaining why testing only the smallest dimension vector would lose the equivalence.

## 7. Representation type and the first CH criterion

### The type boundary and Auslander–Reiten quivers

Here \(k\) is algebraically closed. We include finite type in the nonwild side. There is an exact, generally infinite, test on the original combinatorial data. For each weak component lift the orientations to its ordinary graph covering tree \(\widetilde D\), realized by reduced undirected walks from a root. For every finite connected subtree \(T\) with adjacency \(A_T\) test
\[
      x^\top(I-A_T+A_T^N)x\ge0\qquad(x\in\mathbb Z_{\ge0}^T).      \tag{18}
\]
The algebra \(E\) is nonwild **if and only if** all tests pass. In particular a negative tree witness is a finite certificate of wildness. This is a use of two classification results, with the following hypotheses.

Each lifted category is locally bounded, since degrees are bounded and only paths of length \(<N\) survive. The deck group is free and torsion-free. Unique path lifting identifies the orbit category with \(E\) on the component. The lifted relations are monomial, so there is no additional path identification to impose. By [Drozd–Ovsienko, Theorem 9.1 and Corollary 9.7](https://imath.kyiv.ua/~drozd/cover.pdf#page=39), tameness passes both ways. On the tame side the Auslander–Reiten quiver consists of the deck orbit of the upstairs quiver and a disjoint union of homogeneous tubes for the remaining indecomposables. A finite subtree is convex. Extension by zero preserves all Hom spaces and decompositions, and every finite support lies in its finite tree hull. For a fixed upstairs dimension vector one such hull suffices for all representations and families. Hence tameness upstairs is equivalent to tameness on all these finite subtrees.

Each finite tree algebra is triangular and strongly simply connected. Every connected convex subcategory has underlying tree, and any presentation has this ordinary quiver with no possible nontrivial reduced undirected loop. The minimal relations are precisely the individual length-\(N\) paths, since shorter paths are independent and longer relations are generated by them. Thus (18) is its bound Tits form. The [Brüstle–de la Peña–Skowroński theorem](https://doi.org/10.1016/j.aim.2010.07.007) identifies weak nonnegativity with tameness for these strongly simply connected algebras. This proves the test, using the tame–wild dichotomy. For finite type one may equivalently require that at each tree vertex only finitely many indecomposable isomorphism classes have support meeting it, by [Drozd, Corollary 10.4](https://imath.kyiv.ua/~drozd/survey.pdf#page=31). These statements concern ordinary representation type. An unspecified shape condition on one Auslander–Reiten component would be weaker data.

### A common reduction for both CH theorems

For an induced-minimal strict failure \(H\), Pillar 4, Lemma 13 gives strong connectivity, incomparable distinct open out-sets and incomparable distinct open in-sets, and positive probabilities
\[
             Mw=M^\top p=v\mathbf1,\qquad v>1 .                  \tag{19}
\]
We also need the equality variant. Suppose every induced subgraph passes weighted CH and a law on the original graph has every score at least one. Restrict to its positive support \(S\). There all rows bind by strictification. A minimizing dual on \(S\) must bind in every column by pairing. It is strictly positive since the numerators of \(M^{-\top}\mathbf1\) over \(\det M\) are \(1\bmod q\). A proper terminal component would have mass less than one and inherit every score, giving strict failure after normalization.

For the two antichains suppose, for example, \(O(i)\subseteq O(j)\). Then \(i\not\to j\). Inserting \(j\to i\) is safe, since a short return from \(i\) to \(j\) could be closed one step sooner by replacing its first tail by \(j\). If the arc was present, the score at \(j\) already exceeds the score at \(i\). Otherwise it creates a strict row, so strictification gives a violation. An induced-minimal violation after insertion cannot retain both endpoints, by Lemma 13, and therefore was present before insertion, impossible. For \(I(i)\subseteq I(j)\) insert \(i\to j\), using the positive transpose equalizer to exclude the already-present case. The same strictification works on the original row law when the arc is new. Thus (19) with \(v=1\) and both antichains hold on the equality support. A singleton support is possible precisely when every other vertex points to it.

### Theorem 6. One incoming arrow beyond a bypass

Call a length-\(l\) path \(s=x_0\to x_1\to\cdots\to x_l=t\), \(2\le l\le q\), together with \(s\to t\), a bypass. If there is **no** such bypass with an additional arrow \(z\to x_1\) from outside its vertices, weighted CH holds. In this class \(v_q=1\) precisely in the following cases.

* There is a vertex receiving an arrow from every other vertex.
* The entire graph is a directed \(N\)-cycle.

The first case includes the singleton. Every nonwild \(E\) satisfies the hypothesis. On a strong graph of order greater than one in this class equality therefore characterizes the \(N\)-cycle.

**Proof.** In an antichain graph any bypass forces the indicated extra arrow. Otherwise \(I(x_1)=\{s\}\subseteq I(t)\), since a second predecessor along the path would give a return of length at most \(q\). Apply this on a minimal induced failure. It has no bypass, contradicting Pillar 3, Theorem 9. The hypothesis is hereditary, so the equality reduction applies as well. A nonsingleton equality support has no bypass, hence is a tight interval by Pillar 3, Theorems 7 and 9 (with no forbidden prefixes every root has a window). Step bound \(d\ge2\) gives \(0\to1\to2,\ 0\to2\), impossible. Thus it is an \(N\)-cycle with constant law. An outside vertex would need at least two heads in the cycle. Order two of them as \(y,x\) with forward distance at most \(q-1\), possible since the distances sum to \(q+1\). The outside vertex, followed by \(y\) and the segment to \(x\), gives a bypass whose extra predecessor is the cycle predecessor of \(y\). Conversely the point law or the uniform cycle law gives the stated equalities.

To see the representation obstruction directly, set all unwanted arrows to zero. The selected subquiver has no directed path longer than \(l\). Put \(V^5\) on the bypass vertices, identity maps along the path, and \(\operatorname{diag}(\lambda_1,\ldots,\lambda_5)\otimes I_V\) on the shortcut for five distinct scalars. Given two arbitrary operators \(X,Y\) on \(V\), put \(V^2\) on the extra vertex and use
\[
                (a,b)\longmapsto(a,b,a+b,a+Xb,a+Yb)
\]
on its arrow. A morphism between such objects is constant on the path and block diagonal by the shortcut. The first two entries determine the leaf map, the third identifies the first three blocks, and the last two identify all five and impose exactly the two intertwining equations. This is a fully faithful exact representation embedding of the free two-generator algebra, given by matrices over that algebra on finite free spaces. Hence the algebra is wild.

For the same obstruction in (18), lift the undirected bypass cycle to a bi-infinite line, take five successive copies of \(x_1\) and the connecting segment, and attach the five lifted extra leaves. The directed runs have length at most \(l\). Put 2 on the line segment and 1 on each leaf. The value is \(4+5(1-2)=-1\). This explains the transition from the bare bypass, whose underlying affine cycle has no relations at this cutoff, to wildness with a single extra arrow. \(\square\)

For the first equality case the vertex is necessarily a sink by \(q\)-freeness. The qualification concerning singletons matters, for example on an oriented star. On the tight intervals the type transition is exact. For \(d\ge2\) the displayed triangle admits the extra predecessor \(-1\to1\). For \(d=1\) the algebra is a cyclic Nakayama algebra, with \(N^2\) indecomposables as described in §8.

### Theorem 7. Cartan and hereditary form bounds with equality

Each of the following hereditary hypotheses suffices for weighted CH.

1. \(C+C^\top\le2\mathcal J\) entrywise. In particular it suffices that \(C+C^\top\) be positive semidefinite.
2. Every proper induced subgraph has weakly nonnegative **hereditary** Tits form. This includes the hypercritical boundary where the whole form is indefinite.

Under either hypothesis the laws attaining a minimum score of one are precisely the uniform laws on a singleton receiving an arrow from every outside vertex, or on an induced directed \(N\)-cycle receiving at least two arrows **from each** outside vertex. In particular ordinary equality gives just the singleton or the \(N\)-cycle.

**Proof of the first criterion.** Positive semidefiniteness gives the entry bound by order-two principal minors and diagonal 2. The entry bound is hereditary by monotonicity of path counts under restriction. It is equivalent to \(x^\top Cx\le(\mathbf1^\top x)^2\) on the nonnegative orthant, by testing on pairs and using the diagonal.

Take the minimal failure in (19), or, after excluding failure, a nonsingleton equality support. Work throughout on this induced graph with \(v\ge1\). If every outdegree is one, strong connectivity gives a cycle, of value \(N/|S|\), proving the assertion there. Otherwise let \(k\) count the vertices of outdegree one. Their targets are private by the two antichains. If \(k\ge q\), use \(q\) such rows and one branching row. Their out-sets are pairwise disjoint, hence the uniform law on these \(N\) rows has every column load at most \((1+q)/N=1\). At equality all columns must bind by \(w>0\), so every vertex lies among the \(N\) rows, since outside loads are at most \(q/N\). Every column then has one incoming hit, contradicting branching. Consequently \(k\le q-1\).

Let \(m\) be the \(w\)-mass on these \(k\) vertices. Put \(a_j=w^\top A^j w,\ b_j=w^\top A^j\mathbf1\). Multiply \(Mw=v\mathbf1\) on the left by \(w^\top A^j\) and sum for \(0\le j<q\) to obtain
\[
        N w^\top Cw=v\sum_{j=0}^{q-1}b_j+q\|w\|^2+a_q .          \tag{20}
\]
There are no sinks, so \(b_j\ge b_1\ge 2-m\) for \(j\ge1\). Every vertex has a predecessor of positive weight, so every \(w_i<v/q\), giving \(Aw>(q-1)v\mathbf1/q^2\). Thus \(a_q>(q-1)/q^2\). Cauchy gives \(\|w\|^2\ge m^2/(q-1)\), also for \(k=0\). Subtracting \(N\) in (20) gives the strict lower bound
\[
\begin{aligned}
 N(w^\top Cw-1)
 &>(q-1)(1-m)+\frac{q m^2}{q-1}+\frac{q-1}{q^2}-1\\
 &\ge \frac{(m-(q-1)/q)^2}{q-1}+\frac{2m^2}{q}
 \ \ge\ \frac{2(q-1)^2}{q^2(3q-2)} .                            \tag{21}
\end{aligned}
\]
The first weak inequality drops \((q-2)(1-m)(1-m/q)\ge0\), and the second minimizes a quadratic. This contradicts the Cartan bound and quantifies the necessary excess on any branching obstruction.

**Proof of the second criterion.** Write \(Q(x)=x^\top(I-A)x\). On a connected graph containing an undirected cycle, weak nonnegativity forces the underlying graph to be just that cycle. Indeed on a cycle the all-ones vector has value zero, a chord lowers it, and attaching a neighbor with a sufficiently small positive coordinate lowers it too. Clear denominators. In a strong graph with all proper induced forms weakly nonnegative, take a shortest directed cycle of length \(g\). It is chordless because either direction of a chord shortens it. There can be at most one outside vertex, by adding a neighbor to this cycle.

In the antichain situation of (19) a single outside vertex \(z\) is impossible. Index the cycle cyclically. If \(i\to z\), then \(z\to i+1\), since otherwise \(I(i+1)=\{i\}\subseteq I(z)\). Conversely if \(z\to i+1\), then \(i\to z\), since otherwise \(O(i)=\{i+1\}\subseteq O(z)\). Two distinct indices with this property would yield directed cycles through \(z\) of lengths summing to \(g+2<2g\), impossible. A single index gives \(O(z)=\{i+1\}\subset O(i)=\{i+1,z\}\), contradicting the antichain. Strong connectivity rules out zero indices. Again only a cycle remains.

For either proof a cycle with positive equalizer has \(v=N/g\) by averaging, and \(g\ge N\). At equality its law is uniform by invertibility of \(M\). The outside rows require \(q\) times the number of hits to be at least \(N\), exactly the stated two hits. Conversely these supports give the indicated scores. At ordinary equality the uniform law on the entire graph reaches one. \(\square\)

The first condition can hold without semidefiniteness. Adjoin to the directed \(N\)-cycle a source pointing to two consecutive vertices. The cycle block is \(\mathcal J_N\), and the off-block column of the symmetrization has entries 1 or 2, both occurring, by following the two heads for up to \(q-1\) steps. It is nonconstant, so a difference of cycle coordinates has zero quadratic value but is not in the kernel. This gives an indefinite example at equality for every \(q\). The extra predecessor argument of Theorem 6 shows that it is wild.

### A column bound allowing excess paths

The conclusion of Theorem 7 still holds if its first condition is relaxed to
\[
  \max_j\sum_i [C_{ij}+C_{ji}-2]_+\ \le\ \frac{q(q-1)}{2N},
     \qquad [z]_+=\max(z,0).                                    \tag{21a}
\]
For example, the graph of three internally disjoint length-two paths with the same ends has maximum excess one. It separates (21a) from the entry bound whenever the displayed allowance reaches one.

**Proof.** This condition is hereditary. In the minimal failure or equality support suppose there is branching, and put \(r=n-N\ge0,\ b=|E(D)|-n\), using the induced graph throughout. Outdegree-one vertices correspond bijectively by their arrows to indegree-one vertices. In one direction this follows from the out-set antichain and in the other from the in-set antichain. Thus the branching tails \(U\) and branching heads \(H\) have the same size \(a\), and exactly the arrows with tails in \(U\) have heads in \(H\). Summing the scores and then summing over \(U\) gives
\[
 2(nv-N)=2q\sum_{j\in H}(d_j^--1)w_j
   =av-w(U)+q\sum_{j\in H}(d_j^--2)w_j < bv .
\]
Indeed \(w_j<v/q\) and the last multiplicities sum to \(b-a\). Hence \(b\ge 2r+1\).

Write \(W_j=\mathbf1^\top A^j\mathbf1\). Since every vertex has a predecessor, \(W_{j+1}-W_j=\mathbf1^\top A^j(A\mathbf1-\mathbf1)\ge b\). The analogue of (20) with left factor \(\mathbf1^\top\) gives
\[
 N\mathbf1^\top Cw
 =v\sum_{j<q}W_j+q+\mathbf1^\top A^q w
 \ge qn+bq(q-1)/2+N.
\]
Also \(w^\top C\mathbf1>N\) by branching and positivity. Consequently
\[
 N\mathbf1^\top(C+C^\top-2\mathcal J)w
  > bq(q-1)/2-(q+2)r.
\]
Whenever \(q(q-1)\ge q+2\) the right side is at least \(q(q-1)/2\), contrary to (21a). For the remaining integer cutoffs the allowance is less than one, so the original entry bound applies directly. This proves the extension. \(\square\)

### Reading the other quadratic forms

Put \(G=A+A^\top\), the ordinary simple undirected adjacency. The hereditary form is \(\tfrac12x^\top(2I-G)x\). Weak positivity or nonnegativity on nonzero nonnegative integral vectors is equivalent here to positive definiteness or semidefiniteness, respectively. Taking absolute values can only decrease the form. A negative direction can be rationally approximated, and a singular rational semidefinite matrix has a nonzero rational kernel vector.

Here is a direct classification. Each component of a nonnegative form is a path, a cycle, a tree with one trivalent vertex and arm lengths \(a,b,c\ge1\) satisfying
\[
                (a+1)^{-1}+(b+1)^{-1}+(c+1)^{-1}\ge1,
\]
the four-leaf star, or a path between two trivalent vertices with two additional leaves at each end. Positive definiteness permits only paths and the strict three-arm cases. These are exactly the simply laced finite and affine diagrams with simple edges, oriented subject to the original girth constraint. To verify completeness, the cycle argument above handles nontrees. A degree-four star has a positive null vector with center 2 and leaves 1. Two branch vertices likewise give a minimal subtree of the last listed shape with 2 along the joining path and 1 on the leaves. Any extension of either makes the form negative as before. A connected graph with a positive null vector \(u\) for \(2I-G\) has nonnegative form by the identity \(x^\top(2I-G)x=\sum_{ij\ {\rm edge}}u_i u_j(x_i/u_i-x_j/u_j)^2\), counting edges once. On a path the leading determinants are \(j+1\) by recurrence. Eliminating each arm of length \(a\) subtracts \(a/(a+1)\) from the central pivot, proving the remaining test. This is a form classification and does not identify the representation type after truncation. In this nonnegative subclass a nonsingleton equality support cannot have an outside neighbor, so such a support must be the entire graph.

For \(Q_{D,q}(x)=x^\top(I-qA)x\), positivity forces an edgeless graph by the two endpoints of an edge. Nonnegativity permits precisely disjoint edges and isolated vertices with \(q\le2\) if any edge occurs. Indeed a three-vertex path already gives a negative value on \((1,2,1)\). All these graphs have sinks. The plus form \(x^\top Mx\) is strictly positive on nonzero nonnegative vectors for every graph here. On the full real space its least symmetric eigenvalue is \(1+q\lambda_{\min}(G)/2\). More relevant to the game is the exact identity
\[
 x^\top Mx=(\mathbf1^\top x)^2+(q-2)\sum_{i\to j}x_ix_j
                         -2\sum_{\{i,j\}\ {\rm nonedge}}x_ix_j .
\]
It bounds the minimum score from above for probability \(x\). The orientation has disappeared from both quadratic forms. The next two sections specify what additional information extension counts supply.

## 8. Point counts and Hall multiplication

Use a field of size \(p\) (any prime power). We count points on fixed spaces separately from isomorphism classes. Use the untwisted Hall convention \(g_{X,Y}^Z=\#\{U\subseteq Z:U\simeq Y,\ Z/U\simeq X\}\).

**Arbitrary dimension, affine point counts.** For the ordinary quiver the answer is \(p^{\sum_{i\to j}d_i d_j}\). For \(E\), take the arrays \(l\) from §5 and put
\[
 f_{jr}=\sum_{b\ge r}l_{jb},\qquad
 u_{jr}=\sum_{i\to j}l_{i,r-1}\quad(1\le r\le q).
\]
Then the exact representation count is
\[
 \sum_l\left(\prod_j\prod_{r=0}^q{f_{jr}\brack l_{jr}}_p\right)
 \prod_j\prod_{r=1}^{q}
    p^{u_{jr} f_{j,r+1}}\prod_{a=0}^{l_{jr}-1}(p^{u_{jr}}-p^a).   \tag{22}
\]
The first product is over all vertices and layers. For a fixed flag choose splittings. The combined maps from the preceding layers onto layer \(r\) at \(j\) must be surjective, giving the last product by independent rows. Higher target blocks are free, giving the power of \(p\). Surjectivity forces the flag to be the radical flag. Indeed the images of \(F_{r-1}\) span \(F_r\) modulo \(F_{r+1}\), and descending induction shows they span all of \(F_r\). Conversely the radical flag has these surjections. It is unique, so flag counting gives (22) without multiplicity. For intervals \(u_{jr}=\sum_{a=1}^d l_{j-a,r-1}\) with cyclic indices. In a substitution add to the internal sum at \(j\in H_i\) the totals of layer \(r-1\) in every predecessor block of \(i\). These are finite formulas even for singular Cartan.

**Thin Kac polynomials and the effect of relations.** For \(\mathbf1_S\), \(S\ne\varnothing\), let \(\mathcal F\) be all subsets of the induced arrows, or those containing no \(N\)-walk for the truncated count. Write \(c(F)\) for the number of weak components including isolated vertices. Then
\[
 \begin{array}{ll}
 \text{points}&\displaystyle\sum_{F\in\mathcal F}(p-1)^{|F|},\\
 \text{classes}&\displaystyle\sum_{F\in\mathcal F}(p-1)^{|F|-|S|+c(F)},\\
 \text{absolutely indecomposable classes}&
 \displaystyle\sum_{F\in\mathcal F,\ c(F)=1}(p-1)^{|F|-|S|+1}.
 \end{array}                                                       \tag{23}
\]
Indeed the support records exactly the scalar relations, tree gauge removes a scalar for each forest edge, and endomorphisms are constant on components over every field extension. For the ordinary choice the last polynomial is the Kac polynomial. For the bound choice this is a direct point count without an assertion of general Kac polynomiality.

For example the full thin \(N\)-cycle has ordinary polynomial \(p-1+N\) and bound count \(N\). A bypass with just its indicated arrows has ordinary and bound count \(p-1+(l+1)\). For an interval of any step bound or arbitrary substitution there is also a partition formula avoiding edge subsets for the ordinary polynomial. With \(e(W)\) the number of arrows internal to \(W\), it is
\[
 \frac{\sum_{\pi\ {\rm partition\ of}\ S}
 (-1)^{|\pi|-1}(|\pi|-1)!\ p^{\sum_{W\in\pi}e(W)}}{(p-1)^{|S|-1}} .
                                                                    \tag{24}
\]
Each support with \(c\) components contributes the sum of these coefficients over partitions of \(c\) objects, which is \([c=1]\) by the coefficient identity \(\log(1+(e^z-1))=z\) in exponential generating functions. On intervals \(e(W)=\sum_{a=1}^d|W\cap(W-a)|\). With \(W_i=W\cap H_i\) it is \(\sum_i e_i(W_i)+\sum_{i\to j\ {\rm in}\ B}|W_i||W_j|\) on substitutions. The edge formula (23) exhibits the polynomial cancellation in (24).

**Hall constants.** For thin \(Z\), \(g_{X,Y}^Z\) is zero unless the supports of \(X,Y\) partition that of \(Z\), the support of \(Y\) is successor-closed in the nonzero arrows and the two restrictions are isomorphic to \(X,Y\), respectively. In that case it is one, because the subspaces are forced. More generally if \(X,Y\) are semisimple of dimensions \(a,b\) and \(Z\) has dimension \(a+b\), set \(R_j=\sum_{i\to j}\operatorname{im}Z_{ij},\ L_j=\bigcap_{j\to i}\ker Z_{ji}\). Then
\[
 g_{X,Y}^Z=\prod_j {\dim L_j-\dim R_j\brack b_j-\dim R_j}_p       \tag{25}
\]
when \(R_j\subseteq L_j\) throughout, and zero otherwise. These are precisely the subspaces between the two bounds. In particular the labeled Hall products of distinct simples detect the orientation. For \(i\to j\) the nonsplit thin edge occurs in \([S_i][S_j]\) with coefficient one and in the reversed product with coefficient zero.

For clarity, on the directed \(N\)-cycle write \(U(i,l)\) for a chain of length \(l\) in vertices, starting at \(i\), \(1\le l\le N\). These are all indecomposables and stay so after scalar extension. Indeed the direct sum of all vertex spaces carries a nilpotent degree-one operator \(T\) with \(T^N=0\). Choose homogeneous bases of the successive quotients of \(\ker T\cap\operatorname{im} T^{l-1}\) by \(\ker T\cap\operatorname{im} T^l\) and homogeneous preimages under \(T^{l-1}\). Their chains are independent by applying the highest remaining power in any relation and using the chosen basis of \(\ker T\). Their lengths sum to the dimension by telescoping the drops of \(\dim\operatorname{im}T^j\). Each chain is uniserial. Thus the only nonzero constants with indecomposable middle and nonzero factors are
\[
              g^{U(i,l)}_{U(i,l-b),\,U(i+l-b,b)}=1,\quad 0<b<l .
\]
For \(l<N\) the almost split sequence ending in \(U(i,l)\) is
\[
 0\to U(i+1,l)\to U(i,l+1)\oplus U(i+1,l-1)\to U(i,l)\to0,
\]
with length zero interpreted as zero. The last map is quotient plus radical inclusion. Its kernel is the displayed chain by taking opposite signs on the common radical quotient. A nonsplit map from an indecomposable either lands in the radical or is a surjection from a longer chain and factors through the quotient. Dually a nonsplit map from the kernel either kills its socle or embeds it in a longer chain and extends across its one-step enlargement. This proves the almost split assertions, including the end ranks.

## 9. What is lost by forgetting the generating arrows?

### Theorem 8. Strong pairs on opposite sides of equality

For every \(q\) there are strong \(q\)-free graphs with nonsingular Cartans, equal Cartan spectra and Smith factors, identical Coxeter polynomials and identical ordinary Kac polynomials in **all** labeled dimension vectors, with one game value equal to one and the other strictly less. The same pair has equal counts in each dimension of representations, isomorphism classes, indecomposables and absolutely indecomposables over every finite field even after truncation.

Take \(d\ge1\) with \(\gcd(d+1,q-1)=1\), for instance \(d=q-1\), \(n=qd+1\), and base \(B=I(n,d)\). Replace every vertex by the inward star on \(r\ge2\) leaves and one center, obtaining \(D_+\). Take \(D_-=D_+^{\rm op}\), with labels unchanged. Then
\[
          v_q(D_+)=1,\qquad v_q(D_-)=\frac{qd+1/r}{qd+1}.         \tag{26}
\]

**Proof.** Each graph is strong since full joins lift base paths and a lap allows return to a different vertex of the same slot. Freeness follows from Pillar 15. Use the uniform base mass. In the first graph put it entirely on each center, in the second uniformly on its leaves. In each graph this same law works on both sides of (1). The external score and load are \(qd/n\), while the internal minimum and maximum load are \(1/n\) and \(1/(rn)\), respectively. This proves (26).

For nonsingularity, on a base Fourier mode write \(\lambda=\xi+\cdots+\xi^d,\ \xi^n=1\). If \(T\) denotes the internal star adjacency then the mode adjacency is \(T+\lambda\mathcal J_{r+1}\), and
\[
 \det(I-z(T+\lambda\mathcal J_{r+1}))
       =1-\lambda z(1+r+rz).                                      \tag{27}
\]
Indeed \(T^2=0\), so the rank-one determinant correction uses the total of \(I+zT\). For a root of unity \(z\ne-1\), the algebraic integer \(1+r+rz\) has all conjugates of modulus greater than one, since \(|1+r+rz|^2=1+2r(r+1)(1+\operatorname{Re}z)\). Its norm precludes an algebraic integer inverse. This excludes a zero in (27), as \(\lambda z\) is integral. At \(z=-1\) a zero requires \(\lambda=-1\), forcing \(\xi\ne1,\ \xi^{d+1}=1\), impossible by \(\gcd(n,d+1)=1\). Apply (3).

Transposition preserves the Cartan characteristic polynomial and determinantal divisors, and transposes the entire pencil. Vector-space duality on every arrow is an involutive bijection of the representation data preserving direct sums and compatible with extension of scalars. It respects all length-\(N\) zero products in reverse order. This proves all count equalities, hence equality of the ordinary Kac polynomials by equality on infinitely many finite fields. The same duality **reverses** Hall multiplication. Formula (25) shows exactly where retaining labeled multiplication recovers the directions. \(\square\)

### A pair not related by opposition

There is also a separation without taking a global opposite. Let \(J_0\) be a bipartite quiver on two seven-element parts, with arrows from the first to the second and neighborhoods, in order,
\[
                 012,\quad012,\quad034,\quad145,\quad256,\quad346,\quad356 .
\]
Each part has degree three across the incidence, the row list has repetitions and the columns are distinct. Adjoin to \(J_0\) one universal sink for \(H_+\), or one universal source for \(H_-\), leaving the bipartite arrows fixed. Use the same base \(B\) as above and form \(B[H_\pm]\) uniformly. Then the respective values are
\[
                       1,\qquad (qd+1/7)/n .                       \tag{28}
\]
The center law and the uniform law on the second part certify these values on both sides as in (26). Both graphs are strong and \(q\)-free. Their outdegree multisets differ. In the opposite of the first graph, the vertices of outdegree \(15d+3\) have distinct out-sets, whereas in the second they have duplicates. Within a slot this is the column versus row test. Different slots are distinguished by which slots of the same degree class they hit, since the base intervals of heads have distinct starts.

In each slot split orthogonally into the space constant on each of the two parts and the center, and the subspace of vectors centered on both parts with zero center coordinate. Both adjacency and transpose preserve the splitting by biregularity. On the centered spaces the two adjacencies agree. On the constant spaces they are transposes up to reflecting the base and swapping the two parts. These operations are isometries, since the two parts have equal size. Thus the Cartan spectra, singular values and determinant pencils agree blockwise. For the invertibility check the internal walk totals are \(15,35,21\) and then zero. The analogue of (27) uses \(15+35z+21z^2\) in place of \(1+r+rz\). On the circle its squared modulus is \(1+1260(1+\operatorname{Re}z)^2\), and its value at \(-1\) is 1. The same norm proof applies.

The ordinary thin Kac polynomials agree on every labeled support by (23). The truncated thin counts also agree on supports of size at most \(N\). Indeed an \(N\)-walk on at most \(N\) vertices must be an \(N\)-cycle, by freeness. Such a cycle must use only crossings, since internal graphs are acyclic and the projection needs at least \(N\) crossings. These arrows have not changed. For the same small supports even the numbers of arbitrary-dimensional isomorphism classes agree. In Burnside's average over vertex basis changes, impose the common external relations first. Every internal arrow is unconstrained except for intertwining its two vertex changes. Reversing that arrow preserves the dimension of its intertwiner space by transposition and similarity of a matrix to its transpose. The fixed-point counts therefore agree term by term.

The ordinary Grothendieck group of finite dimensional \(E\)-modules is free on the vertex simples by composition multiplicities. The Cartan map from projectives has matrix \(C^\top\) in column convention. A general associative algebra here comes with no specified tensor product making this group a canonical representation ring. We claim neither a ring identification of that kind nor a covariant derived equivalence. These examples separate **equality from slack**. They supply no violation of weighted CH.

## 10. Verification and limits

The companion program uses exact integer elimination, rational linear systems, polynomial interpolation, explicit finite-field enumeration and rational primal/dual witnesses. The tests are reproducible from the repository root with

~~~bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg36_directed_representation_theory_quivers_king_stability_allq/verify_astra_datg36.py
~~~

The verifier uses neither a floating tolerance nor numerical root finding. In the spectral tests it compares polynomial coefficients, integer norms and sign brackets. It tests the morphism equations of the representation embedding by computing intertwiner dimensions and negative tree witnesses. For the subdimension criterion it evaluates all entries of (12) on degree-bounding grids when needed, and checks the framed determinant by explicit matchings. It compares the Hall sum with binary row-reduced subspace enumeration and checks thin support formulas against scalar orbits and idempotents over finite fields. Each numerical game certificate checks both sides of (1). A rational simplex algorithm using Bland pivots also computes both laws independently of the family formulas.

| Finite test | Coverage |
| --- | --- |
| Cartan arithmetic | 29 intervals, 10 nonsingular orthogonality checks and 8 prime closing layers |
| Stability | 1,041 generic subdimension comparisons, including non-thin tests, and determinant matchings with infeasible controls |
| Hall theory | 22 thin orbit and partition comparisons over fields of sizes 2, 3 and 5, binary subspace enumeration, radical flags and serial almost split Hom identities |
| CH | 2,448 labeled graph and cutoff instances through four vertices, plus parametric equality, obstruction and separation families |

The small enumeration takes all orientations of all simple graphs on each positive order through four, including omitted edges, and all cutoffs from two through one beyond the order, filtering for freeness. Its role is regression testing. None of the all-cutoff proofs depends on this range.

The type test (18) has unbounded tree size. The incidence tests of §5 and the point sums of §§6 and 8 can be expensive. The matrix game is encoded on an auxiliary representation obtained from \(E\), and no efficient universal search for its upper certificate is asserted. In particular the results leave open the wild case with both the bypass obstruction and large Cartan entries. No Lean certification is claimed.

