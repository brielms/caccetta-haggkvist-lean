# Directed girth, graph algebras and the Brown measure

*DATG · Pillar 14 · All integer cutoffs \(q\ge 2\)*

## Abstract

A graph has two quite different operator representations. The edge partial isometries remember which paths can be concatenated. The adjacency matrix in a finite tracial algebra remembers closed words, including words in which some arrows are reversed. We use the first representation to prove a weighted Caccetta–Häggkvist theorem with a rigidity statement, and the second to bound mixed moments and logarithmic determinants.

For the interval \(I(qd+1,d)\) we give an integral presentation of size \(\min(d,q)\), a formula for every Smith factor and a determinant of asymptotic magnitude \((d-1)2^{qd+1}/(q+1)\) at fixed \(q\). For \(I(qt+1,t)[C_{q+1}]\) we determine the invariant factors explicitly, including a correction at the prime two invisible in a rational splitting. For arbitrary substitutions we give an integral formula that retains the attachment maps, and a temperature-dependent formula for all equilibrium states, including at singular parameters.

The graph theorem applies when a terminal component has \(h>q/2\) cyclic layers and more generally when a family of vertex projections admits short paths back to selected representatives. At \(q=2h-1\) equality on a strongly connected layered graph forces a single directed \(2h\)-cycle. On the other hand, even the unital graph algebra and the entire finite Brown measure together can lose the minimum degree and the weighted value on strongly connected \(q\)-free graphs of equal order.

For contractions with \(q\) vanishing holomorphic moments the sharp determinant bounds are \((1\pm |z|^{q+1})^{1/(q+1)}\). For entrywise bounded nonnegative kernels we obtain sharp simultaneous bounds on short mixed words by counting linear extensions. We compute the circle limits, block cyclic laws and a free lift, specifying the trace in each case.

**Scope.** The proofs below are mathematical arguments. The [companion program](verify_astra_datg14.py) checks finite instances in exact arithmetic. Unrestricted weighted and literal CH remain open in this chapter. We make no assertion of literature-wide priority or Lean verification.

## 1. The objects and the conventions

All graphs are finite and nonempty. For CH we use simple directed graphs with tail rows \(A_{ij}=1_{i\to j}\), \(O(i)=\{j:i\to j\}\), \(I(i)=\{j:j\to i\}\), \(n=|V|\) and \(\delta=\min_i|O(i)|\). Write \(\mathbf1\) for a column of ones and \(J=\mathbf1\mathbf1^\top\), with sizes given by context. A positive closed walk contains a cycle. Thus `QFree(q)` means exactly that there are no positive returns of length at most \(q\). For the score matrix and game value put
\[
 M=I+qA,\qquad
 v_q(D)=\max_{w\in\Delta_V}\min_i(Mw)_i
       =\min_{p\in\Delta_V}\max_j(M^\top p)_j .                         \tag{1}
\]
The second equality is finite minimax. Weighted CH is \(v_q\le1\), equivalently \(\min_i(w_i+q w(O(i)))\le\sum w_i\) for all \(w\ge0\). Uniform weights then give the [literal target](../../../LeanCH/DATG/Core.lean#L318) \(n\ge1+q\delta\). We call equality in the game *weighted tightness*. Degree tightness means \(n=1+q\delta\).

### 1.1 Edge algebras and the singular columns

Write \(s_e^*s_e=p_{r(e)}\), \(s_e^*s_f=0\) for different edges, and take the \(p_v\) mutually orthogonal. In the Toeplitz algebra define
\[
 Q_v=p_v-\sum_{s(e)=v}s_es_e^*\ \ge0.
\]
The graph quotient sets \(Q_v=0\) at the nonsinks \(R\). The algebraic version over a field \(K\) uses ghost edges and the same equality relations, giving \(L_K(D)\). The circle action has degree one on edges, degree zero on vertices. A path \(\mu\) gives \(s_\mu^*s_\mu=p_{r(\mu)}\) and the range projection \(s_\mu s_\mu^*\le p_{s(\mu)}\). The path spaces of a fixed length with prescribed endpoints are read from these generators. The scalar adjacency operator below lives in a different algebra, usually \(M_n(\mathbb C)\). A purely infinite simple graph algebra has no tracial state on which to evaluate its adjacency Brown measure.

Let \(E_R:\mathbb Z^R\hookrightarrow\mathbb Z^V\) be coordinate inclusion. We use the graph \(K\)-theory theorem in the form
\[
 B_D=(I-A^\top)E_R,\qquad
 K_0(C^*(D))=\operatorname{coker} B_D,\qquad
 K_1(C^*(D))=\ker B_D,\qquad [1]=[\mathbf1].                         \tag{2}
\]
See [Drinen–Tomforde, Theorem 3.1](https://arxiv.org/pdf/math/0103036#page=8). The same \(K_0\) follows by group completion of the vertex monoid for \(L_K(D)\), by [Ara–Moreno–Pardo](https://arxiv.org/abs/math/0412243). Algebraic \(K_1\) is a different invariant. In the sinkless case (2) is the transposed Bowen–Franks presentation. Transposing a square matrix preserves the abstract Smith factors. The group with its specified generators merits keeping the convention explicit. For a single sink (2) gives \(\mathbb Z,0\), whereas the full square matrix gives zero cokernel. We use \(\det(I-A)\) for the signed determinant in either case. Its absolute value is the order of the group only for a nonsingular square presentation.

A vertex set is hereditary if it contains every successor of its elements, and saturated if it includes any **nonsink** all of whose successors it contains. Gauge-invariant ideals correspond to saturated hereditary sets. The analogous statement holds for graded ideals of the Leavitt algebra. Simplicity requires exactly trivial saturated hereditary sets and an exit on every cycle, for both algebras. In the simple finite case pure infiniteness is equivalent to having a cycle. See [Bates–Pask–Raeburn–Szymański, §§4–5](https://documents.uow.edu.au/~dpask/index_files/papers/BPRSZ.PDF), [Abrams–Aranda Pino](https://arxiv.org/abs/math/0509494) and [Abrams, Theorems 1.11–1.12](https://arxiv.org/pdf/1410.1835#page=6).

For a finite graph the triviality test can be phrased as follows. Every vertex must reach every sink and some point on every cycle. Indeed the vertices failing to reach a fixed sink or cycle form a saturated hereditary set. Conversely, the complement of a proper saturated hereditary set contains a sink or an infinite path staying in the complement, hence a cycle there. This also supplies a simplicity test for every substitution in §3. Checking infinite paths alone misses sinks. For nonsimple pure infiniteness, reachability of cycles with exits alone is insufficient. A cycle with a single exit into a disjoint strongly connected branching component has a quotient which is a matrix algebra over \(C(\mathbb T)\).

### 1.2 KMS states in tail rows

Set \(z=e^{-\beta}>0\) and \(b=z^{-1}\). At \(\beta=0\) we use **invariant traces**, as in [an Huef–Laca–Raeburn–Sims, Proposition 2.1 and Theorems 3.1, 4.3](https://arxiv.org/pdf/1205.2194). For real finite inverse temperature the Toeplitz states are determined by
\[
 \phi(s_\mu s_\nu^*)=[\mu=\nu]z^{|\mu|}m_{r(\mu)},\qquad
 m\ge0,\quad\mathbf1^\top m=1,\quad
 \varepsilon=(I-zA)m\ge0.                                          \tag{3}
\]
The graph states form the face \(\varepsilon|_R=0\). Indeed gauge invariance kills unequal lengths, and moving \(s_\mu\) across the KMS identity gives (3) for equal lengths. In particular \(\phi(Q_v)=m_v-z\sum_{v\to u}m_u\). This fixes the transpose issue. **The matrix in (3) is \(A\)** under the relations in §1.1. The opposite graph supplies \(A^\top\). Sufficiency follows from the path-state construction in the cited theorems and the reducible classification [by the same authors, Theorem 5.3](https://arxiv.org/pdf/1402.0276). We give the full finite prescription next.

**Proposition 1 (all temperatures).** A component means a strongly connected component, including trivial ones. In the following lists, “reaches” allows length zero. Normalize each nonzero vector to sum one.

* A vertex \(j\) contributes a finite-path extreme ray if every component reaching \(j\) has radius \(<b\). On the ancestor set of \(j\) take \((I-zA_{\rm anc})^{-1}e_j\), extended by zero.
* A component \(C\) of radius \(b\) contributes a harmonic extreme ray if every **other** component reaching \(C\) has radius \(<b\). Take a positive right Perron vector \(r_C\) there. On the proper ancestors \(U\) take \(z(I-zA_U)^{-1}A_{U,C}r_C\), and put zero elsewhere.
* The Toeplitz simplex is the convex hull of these normalized rays. The graph simplex keeps the harmonic rays and only the finite rays ending at sinks. An empty list means no state.

*Proof.* Positivity propagates to predecessors. Pair \(bm_C-A_Cm_C=b\varepsilon_C+\sum_{F\ne C}A_{C,F}m_F\) with a positive left Perron vector on \(C\). A supercritical component of radius \(>b\) must vanish, and a critical one of positive mass has neither defect nor positive outgoing contribution. This proves the eligibility restrictions. Subtract the listed harmonics with the prescribed critical coordinates and the finite rays with the prescribed defects, using unnormalized vectors. The difference is zero on all components of radius at least \(b\), and solves an invertible homogeneous triangular system on the rest. Uniqueness of these coefficients also proves extremality. \(\square\)

In particular when \(z\rho(A)<1\), put \(R_A(z)=(I-zA)^{-1}\). The vertices of the simplex are its columns divided by their sums \(Z_j\), with
\[
 Z_j=\mathbf1^\top R_A(z)e_j,\qquad Z_D(z)=\sum_j Z_j
 =\mathbf1^\top R_A(z)\mathbf1=\sum_{k\ge0}z^k\mathbf1^\top A^k\mathbf1. \tag{4}
\]
The defect simplex is \(\{\varepsilon\ge0:\sum_j Z_j\varepsilon_j=1\}\). On a strongly connected graph with an edge, only the critical temperature supports a graph KMS state. It is unique there and is also the unique Toeplitz equilibrium there. Below \(\log\rho(A)\) there are no states. A cycle at \(\beta=0\) has many unrestricted traces. The invariant one is unique.

Write \(Ar=\rho r,\ l^\top A=\rho l^\top,\ \sum r_i=l^\top r=1\). The critical vertex vector is \(r\). The [Parry law](https://doi.org/10.1090/S0002-9947-1964-0161372-1) is stationary with
\[
 \pi_i=l_i r_i,\qquad P_{ij}=A_{ij}r_j/(\rho r_i).
\]
Multiplying a critical cylinder mass by \(l_{s(\mu)}\) gives exactly its stationary probability, by telescoping. Thus the two vertex laws can differ. The residue \(\lim_{z\uparrow1/\rho}(1-z\rho)R_A(z)=rl^\top\) recovers both. This distinguishes the equilibrium information in marked cylinders from the scalar sum in (4).

## 2. Arithmetic of intervals

Write \(I(n,d)\) for steps \(1,\ldots,d\) modulo \(n\), \(1\le d<n\). Positive step sums give girth \(\lceil n/d\rceil\). Indeed \(n\) is a sum of \(\lceil n/d\rceil\) such steps and all proper partial sums are smaller. Both degrees are \(d\), so both uniform strategies are optimal and \(v_q=(1+qd)/n\). The graph is strongly connected. For \(d\ge2\) all cycles have exits and both graph algebras are purely infinite simple. For \(d=1\) they are \(M_n(C(\mathbb T))\) and \(M_n(K[x,x^{-1}])\). If one allows \(d=0\), there are \(n\) sinks, the graph algebras are direct sums of scalars, \(K_0=\mathbb Z^n,\ K_1=0\), and every vertex law works at every temperature.

Here is a closed invariant-factor convention. For an integral \(a\times c\) matrix \(T\) define \(g_0=1\) and
\[
 g_j(T)=\gcd_{\substack{|S|=|U|=j}}
 \left|\sum_{\sigma\in\mathfrak S_j}\operatorname{sgn}(\sigma)
               \prod_{i=1}^j T_{s_i,u_{\sigma(i)}}\right| .
\]
With \(r\) the last nonzero index, write
\[
 \mathcal G(T)=\mathbb Z^{a-r}\oplus
       \bigoplus_{j=1}^r \mathbb Z/(g_j/g_{j-1}),\qquad
 \mathcal H(T)=\mathbb Z^{c-r}.                                    \tag{5}
\]
This is the determinantal-divisor formula, since unimodular operations preserve the minor ideals and on a Smith diagonal successive gcds are prefix products. Units may be omitted. For a monic polynomial \(f\) of degree \(k\), \(C(f)\) is multiplication by \(X\) on \(1,\ldots,X^{k-1}\) modulo \(f\), with columns in that order.

**Theorem 2 (two short integral formulas).** Put
\[
 F_d(Y)=Y^d-\sum_{j=0}^{d-1}Y^j,\quad T_d=I-C(F_d)^n,\quad
 h_q(Z)=Z^q+Z-2,\quad H_q(Z)=h_q(Z)/(Z-1)=2+Z+\cdots+Z^{q-1}.
\]
Then
\[
 \begin{aligned}
 K_0(I(n,d))&\cong\mathcal G(T_d),&
 |\det(I-A)|&=\left|\prod_{F_d(y)=0}(1-y^n)\right|,\\
 K_0(I(qd+1,d))&\cong\mathcal G\big(F_d(2I-C(h_q))\big),&
 |\det(I-A)|&=\frac{d-1}{q+1}\left|\prod_{H_q(z)=0}(1-z^{qd+1})\right|.
 \end{aligned}                                                     \tag{6}
\]
Here and below graph \(K\)-groups refer to \(C^*\)-algebras. For \(d>1\) the signed determinant is negative, \(K_1=0\), and the unit has order \(d-1\). For \(d=1\) both groups are \(\mathbb Z\) and the unit is \(n\) times a generator of \(K_0\). In particular (5)–(6) are finite gcd formulas of size at most \(\min(q,d)\) in the tight case. They give every factor, without a cyclicity assumption or factoring the order.

*Proof.* With \(X[e_i]=[e_{i+1}]\), the relations on vertex generators are translates of \(1-X-\cdots-X^d\). Substitution \(Y=X^{-1}\) in the cyclic group ring gives
\[
 \mathbb Z[Y]/(F_d(Y),Y^n-1).
\]
Impose \(F_d\) first to get \(T_d\). The identity \((Y-1)F_d=1-Y^d(2-Y)\) forces any common unit-circle root to satisfy \(|2-Y|=1\), hence \(Y=1\), and \(F_d(1)=1-d\). This proves the rank statements. For the sign, pair complex conjugate Fourier modes. The real mode at \(1\) gives \(1-d\), and the possible mode at \(-1\) gives a positive factor. When nonsingular the only rational preimage of \(\mathbf1\) under \(I-A^\top\) is \(\mathbf1/(1-d)\), giving the unit order.

Now \(Z=2-Y\) is a unit modulo \(F_d\), with \(ZY^d=1\). For \(n=qd+1\), multiplying \(Y^n-1\) by \(Z^q\) gives \(2-Z-Z^q\). The change of variables is integral in both directions. Impose \(h_q\) first to get the second matrix. Its determinant is the product of \(F_d(2-z)\) over the roots of \(h_q\), counted with multiplicity. At \(1\) the value is \(1-d\). Elsewhere \(2-z=z^q\), so \((1-z)F_d(2-z)=1-z^n\). Use \(H_q(1)=q+1\). This also proves the product formulas in the singular case. \(\square\)

Two useful consequences follow.

1. Every root of \(H_q\) has modulus \(>1\), since \(z^q+z=2\) and \(|z|\le1\) force \(z=1\). Their product has modulus two. Thus at fixed \(q\), with \(n=qd+1\) and \(\theta_q=\max_{H_q(z)=0}|z|^{-1}<1\),
\[
 |\det(I-A)|=\frac{(d-1)2^n}{q+1}\big(1+O_q(\theta_q^n)\big).
\]
2. Define \(a(u,v)=\gcd(u,v)-[\,\nu_2(u)\ge\nu_2(v)\,]\). Then
\[
 \dim_{\mathbb F_2}K_0/2K_0=a(n,d+1).
\]
Indeed \(F_d\bmod2=(Y^{d+1}-1)/(Y-1)\). Take the degree of its gcd with \(Y^n-1\). Before division this degree is \(\gcd(n,d+1)\), and the multiplicity at one in \(Y^k-1\) is \(2^{\nu_2(k)}\). The correction follows. In the tight case the gcd is \(\gcd(q-1,d+1)\). Removing the factor \(Z-1\) from the presentation by rational diagonalization would risk losing integral extensions.

### 2.1 Exact equilibrium kernels

For any strongly connected graph regular of degree \(D\) on both sides, (4) gives \(Z=N/(1-zD)\), \(Z_j=1/(1-zD)\). The full high-temperature simplex has vertices
\[
             (1-zD) R_A(z)e_j,\qquad 0<z<1/D.                     \tag{7}
\]
At \(1/D\) both simplices consist of the uniform law. The graph simplex is empty elsewhere, and both are empty for \(z>1/D\). For the interval, writing \(f_d(x)=x+\cdots+x^d\), the entries in (7) use
\[
 R_A(z)_{ij}=\frac1n\sum_{\xi^n=1}\frac{\xi^{i-j}}{1-z f_d(\xi)} .
\]
This follows on the eigenvectors \((\xi^i)_i\). Root sums describe rational functions over \(\mathbb Q\), including when the graph is periodic.

## 3. Substitution with all attachment data

Let \(B\) be the loopless base on \(m\) vertices, \(H_i\) the internal adjacency matrices of nonempty cells, \(N=\sum n_i\), \(H=\bigoplus H_i\), \(U_{vi}=[v\text{ belongs to }i]\). The substituted adjacency is \(A=H+UBU^\top\). Each external edge of the base fills its entire rectangle. The formulas also apply to multiplicities under this additive convention. The CH statements use binary graphs.

**Theorem 3 (integral substitution).** For \(E=E_R\) taken in the **whole graph**, form
\[
 \mathcal B=
 \begin{pmatrix}
   (I-H^\top)E & UB^\top\\
    U^\top E & I_m
 \end{pmatrix}.                                                      \tag{8}
\]
Then \(K_0=\mathcal G(\mathcal B)\), \(K_1=\mathcal H(\mathcal B)\), with unit represented by \((\mathbf1,0)\). This is a formula in the cell presentations, the incoming and outgoing attachment vectors, and \(B\). It works with singular cells, internal sinks and global sinks.

*Proof.* Subtract \(UB^\top\) times the bottom block row from the top, then clear the lower left by column operations. The result is \(B_D\oplus I_m\). Both operations are integral shears and the first fixes \((\mathbf1,0)\). For a compressed formula, take rectangular Smith reductions \(P_i(I-H_i^\top)E_i Q_i=D_i\), where \(E_i\) keeps the globally regular columns of the cell. In (8) replace the top left by \(\bigoplus D_i\), the upper attachments by \(P_i\mathbf1_i\) times row \(i\) of \(B^\top\), and the lower attachments by \(e_i\mathbf1_i^\top E_iQ_i\). For every unit position with upper-right row \(v\) and lower-left column \(u\), subtract \(uv\) from the bottom right and delete the unit row and column. These statements follow by the same shears. Track the unit by the same row operations. Thus only nonunit, zero and unmatched positions, and the \(m\) attachment coordinates, need remain. \(\square\)

The computation explains why abstract child \(K_0\)'s alone do not supply a substitution rule. A child which is internally a sink emits at a joined vertex. Even when every child map is square, the two attachment vectors are needed.

**Theorem 4 (partition, determinant and simplex).** Use the polynomials and rational functions
\[
 D_i=\det(I-zH_i),\qquad C_i=\mathbf1_i^\top\operatorname{adj}(I-zH_i)\mathbf1_i,
 \quad L=\operatorname{diag}(C_i/D_i),\quad
 T=\operatorname{diag}(D_i)-z\operatorname{diag}(C_i)B.
\]
With \(C=(C_i)_i\) a column,
\[
 \begin{split}
 D_A(z)&=\det(I-zA)=\det T,\qquad |\det(I-A)|=|\det T(1)|,\\
 C_A(z)&=\mathbf1^\top\operatorname{adj}(T)C,\qquad
 Z_A(z)=C_A(z)/D_A(z).                                               \tag{9}
 \end{split}
\]
For a prescribed defect \(\varepsilon\), let \(R_i=(I-zH_i)^{-1}\), \(c_i=\mathbf1_i^\top R_i\varepsilon_i\). At high temperature the unnormalized vertex vector is
\[
 a=(I-zLB)^{-1}c,\qquad
 m_i=R_i\varepsilon_i+z R_i\mathbf1_i(Ba)_i,\qquad a_i=\mathbf1_i^\top m_i .
                                                                         \tag{10}
\]
Take \(\varepsilon=e_j\) and normalize to get all extreme states. At any temperature, including a pole of a cell resolvent, use instead
\[
 (I-zH_i)m_i-z\mathbf1_i(Ba)_i=\varepsilon_i,\qquad
 a_i=\mathbf1_i^\top m_i,\qquad m,\varepsilon\ge0,\quad\sum a_i=1 .    \tag{11}
\]
This linear formula and the ray list of Proposition 1 determine the simplex without taking any singular inverses. A nontrivial base strong component lifts to a single strong component, since a return to a cell can choose any endpoint there. A singleton base component splits according to its child components. Reachability across distinct cells is base reachability. Thus the ray list can be implemented at cell level, using (9) on each lifted component to obtain its radius from the first positive root, or zero for an acyclic component. For graph states impose the global nonsink equalities.

*Proof.* Factoring \(I-zH\) and using \(\det(I-XY)=\det(I-YX)\) gives \(\prod D_i\det(I-zLB)\). The row denominators clear to \(T\). This determinant identity is also [DATG 8, §3.2](../astra_datg8_directed_zeta_functions_and_dynamical_entropy_allq/report.md#32-arbitrary-cells). Solving (11) and summing within each cell gives (10). With \(\varepsilon=\mathbf1\), the totals satisfy \(Ta=C\), so the adjugate gives the second polynomial identity by agreement near zero. Each is valid even at singular values. The state constraints are exactly (3). \(\square\)

The girth is the minimum of the base and child girths, with the empty minimum infinite. Erase internal steps of a mixed closed walk, and lift base cycles by choosing representatives. Simplicity can also be decided without enumerating cycles. Every sink is a sink in a terminal singleton base cell. In the lifted component decomposition just described, every vertex must reach every component containing a cycle and every sink. A cycle without exits occurs precisely when a cyclic component is terminal and every vertex there emits just one edge. Indeed such a cycle exhausts its component. With a cycle present these tests also decide purely infinite simplicity.

For later comparison the exact game substitution law is
\[
 v_q(D)=\max_{a\in\Delta_m}\min_i\{a_i v_q(H_i)+q(Ba)_i\}.             \tag{12}
\]
For fixed masses optimize the normalized cell laws independently, ignoring zero masses. In particular weighted CH passes from the base and all children to the substitution. This is the game identity in [DATG 8, equation (7)](../astra_datg8_directed_zeta_functions_and_dynamical_entropy_allq/report.md).

## 4. The tight cycle modules

Set \(s=q+1,\ m=qt+1,\ t\ge1,\ B=I(m,t)\) (also denoting its adjacency), and \(X=B[C_s]\). Then \(N=ms=1+qD,\ D=1+st\). Girth is \(s\), both degrees are \(D\), both uniform strategies have value one and both graph algebras are purely infinite simple. In particular (7) applies. With \(\eta^m=\omega^s=1\), the Fourier character \(\eta^i\omega^a\) has eigenvalue
\[
 \lambda_{\eta,\omega}=\omega+[\omega=1]s f_t(\eta).
\]
Thus the resolvent entry from \((i,a)\) to \((j,c)\) is \(N^{-1}\sum_{\eta,\omega}\eta^{i-j}\omega^{a-c}/(1-z\lambda_{\eta,\omega})\). The nonconstant internal modes annihilate the all-ones joins. This proves the formula and gives the entire KMS simplex via (7). The determinant polynomial is \((1+\cdots+z^{s-1})^m\det((1-z)I_m-zsB)\), as in DATG 8, §3.3.

**Theorem 5 (explicit Smith factors).** Put
\[
 a=\begin{cases}
  a(m,t+1)&s\equiv2\pmod4,\\
  0&\text{otherwise},
 \end{cases}
 \qquad a(u,v)=\gcd(u,v)-[\nu_2(u)\ge\nu_2(v)] .
\]
Then
\[
 \boxed{\quad K_0(X)\cong
 (\mathbb Z/2)^a\oplus(\mathbb Z/(s^2/2))^a
 \oplus(\mathbb Z/s^2)^{m-1-a}\oplus\mathbb Z/(s^2t).\quad}          \tag{13}
\]
Omit both initial blocks when \(a=0\). These factors are in divisibility order. Moreover \(K_1=0\), the unit has order \(st\) and \(|\det(I-A_X)|=s^{2m}t\).

*Proof.* Use vertex generators \(g_{i,c}\), \(H_i=\sum_c g_{i,c}\), \(R_i=(BH)_i\), and \(g_i=g_{i,0}\). The relations give \(g_{i,c}=g_i-cR_i\). Introducing \(H_i\) by a defining relation and eliminating all \(c>0\) are integral operations. The remaining relations are
\[
     s g=(I+LB)H,\qquad sBH=0,\qquad L=\binom{s}{2}.                 \tag{14}
\]
Subtracting successive rows in the presentation by \(B\) identifies indices at distance \(t\), hence all of them since \(\gcd(m,t)=1\). The remaining relation is \(t\) times the generator. Thus \(B\) has absolute determinant \(t\) and Smith diagonal \(1^{[m-1]},t\). The block triangular determinant in (14) gives the order and the zero kernel. Regularity gives the unit order as in Theorem 2.

Localize at a prime \(p\). For \(p\nmid s\), eliminate \(g\) to leave \(B\). For \(p\mid s,\ p\mid L\), the matrix \(I+LB\) is invertible locally and commutes with \(B\). Eliminate \(H\) to leave \(s^2 B\). The remaining case is \(p=2,\ \nu_2(s)=1\). Here \(L\) is odd and \(I+LB\bmod2=I+B\). Its nullity is the gcd degree of \(X^m-1\) and \(1+X+\cdots+X^t\) over \(\mathbb F_2\), exactly \(a\) by §2.

If \(t\) is odd, \(B\) is invertible at two. Thus \(2H=0\), and after unit rescaling the remaining equations are \(2g=(I+LB)H\). Independent changes of the \(g\) and \(H\) bases lift rank reduction modulo two. Each nonzero pivot supplies \(\mathbb Z/4\), each zero supplies two copies of \(\mathbb Z/2\). If \(t\) is even then \(m\) is odd and the constants split integrally at two from the sum-zero submodule by \(J/m\). On constants \(1+Lt\) is odd, giving a single cyclic factor with two-part \((s^2t)_{(2)}\). On the complement \(B\) is invertible since its determinant there has absolute value one. The same pivot argument applies with dimension \(m-1\), and all \(a\) zero pivots are there. Finally \(a\le t<m\). Align the prime-power lists on the right, padding with units on the left. Each lost two-primary factor of order four splits into two of order two, giving precisely (13). \(\square\)

For example \(q=5,t=3\) gives \(m=16,\ s=6,\ a=3\). The nonunit factors are three 2's, three 18's, twelve 36's and one 108. The determinant alone would also be consistent with fifteen 36's and a 108. Their reductions modulo two distinguish them.

## 5. What the equilibrium data prove about CH

### 5.1 An exact positive-temperature test and a signed specialization

**Proposition 6 (defect test).** Fix any \(z>0\) with \(z\rho(A)<1\). In the Toeplitz algebra of \(D^{\mathrm{op}}\) put \(Q=\sum_i Q_i\) and
\[
                 F_j=Q_j+q\sum_{i\to j\text{ in }D} Q_i .
\]
Then
\[
 v_q(D)=\min_{\phi\ {\rm KMS}_{-\log z}}\max_j\frac{\phi(F_j)}{\phi(Q)}.
                                                                         \tag{15}
\]
Thus one equilibrium state satisfying \(\phi(F_j)\le\phi(Q)\) for all \(j\) certifies weighted CH. The operators \(F_j\) are positive linear combinations of defect projections.

*Proof.* The probability \(p_i=\phi(Q_i)/\phi(Q)\) runs over the entire simplex by (3)–(4). In fact for any \(p\) the required vertex vector is \(R_A(z)^\top p/(\mathbf1^\top R_A(z)^\top p)\), with strictly positive denominator. Apply (1). \(\square\)

This exact reformulation uses the freedom to prescribe all finite-path defects. At a sinkless critical graph state they vanish, so (15) cannot be specialized by dividing by zero. Marked partition functions retain more information than the sum \(Z\). For example \(R_A(z)_{ij}\) at any one subcritical \(z>0\) recovers the entire adjacency by inversion.

For the signed specialization, \(\det M\equiv1\bmod q\) ensures invertibility. With \(x=M^{-1}\mathbf1,\ y=M^{-\top}\mathbf1\) we have
\[
 Z_D(-q)=\mathbf1^\top x=\mathbf1^\top y.
\]
If \(x,y\ge0\), both normalize to optimal strategies and \(v_q=1/Z_D(-q)\). More generally \(y\ge0,\ \mathbf1^\top y\ge1\) suffices for the dual certificate. This is rational continuation of (4). It is not a positive KMS temperature or a convergent path sum in general. A single directed edge has \(Z(-q)=2-q\) and weighted value one by its sink. The sign hypotheses matter.

**An induced-subgraph criterion.** Weighted CH on *every induced subgraph* is equivalent to \(Z_H(-q)\ge1\) on every nonempty induced \(H\) with both equalizers positive. For completeness take a smallest failure \(H\) and \(C=M_H-J\). There is \(w\ge0\) with \(Cw>0\). Any such \(w\) has full support by restriction. If \(Cu\ge0\) and \(u\) has a negative coordinate, move from \(w\) along \(u\) until the first zero, a contradiction. This gives invertibility by applying it to both signs of a kernel vector, and \(C^{-1}\ge0\). The two sums of rows and columns of the inverse are positive vectors with common total \(s>0\). Dividing each vector by \(1+s\) gives the two equalizers of \(M_H\) with total \(s/(1+s)<1\). The converse uses (1). This recasts the [minimal-support argument in DATG 5, §9](../astra_datg5_dowker_nerve_equivariant_topology_allq/report.md) in partition-function terms. It does not give positivity on arbitrary graphs.

### 5.2 Terminal ideals and the critical state

A terminal strong component \(S\) is hereditary. Its vertex projection \(P_S=\sum_{v\in S}p_v\) cuts out \(C^*(S)\) inside the ideal it generates. Indeed the spanning path monomials starting on both sides in \(S\) stay there, and the gauge-invariant uniqueness theorem gives injectivity. The same argument uses graded uniqueness for \(L_K\). The saturated closure can be larger than \(S\). A dual certificate on \(S\) extends by zero since there are no edges from \(S\) to its exterior. A sink gives the point mass certificate. The component KMS state need not extend by zero to a KMS state of the original graph.

Suppose all edges in \(S\) go from layer \(V_i\) to \(V_{i+1}\), indices modulo \(h\), and \(S\) has an edge. Equivalently the nonzero orthogonal diagonal sums \(P_i\) partition \(P_S\) and \(P_i s_e=s_e P_{i+1}\) for every edge of \(S\) and every \(i\). These are the cyclic projections for the degree-one space. The stationary law from §1.2 gives each projection mass \(1/h\).

**Proposition 7 (a critical-state certificate).** For \(h>q\), \(\pi_v+q\pi(I(v))\le(q+1)/h\). For \(h=q\) on a \(q\)-free graph,
\[
                 \pi_v+q\pi(I(v))\le1-(q-1)\pi_v<1 .
\]
Indeed every predecessor lies in the previous layer. When \(h=q\), a path starting at \(v\) at time zero lies in that layer at time \(q-1\), outside \(I(v)\). Its cylinder and the cylinders ending then in \(I(v)\) are orthogonal, since a return would otherwise close by time \(q\). Their stationary masses are \(\pi_v,\pi(I(v))\). This proves the result, including the zero extension. \(\square\)

### 5.3 A longer range and its equality case

**Theorem 8 (cyclic projections).** If a terminal strong component of a \(q\)-free graph has \(h>q/2\) cyclic layers, then \(v_q(D)\le1\). For \(2\le h\le q\) the component alone has order at least \(2h\) times its own minimum outdegree. On a strongly connected such graph with \(h\le q\), weighted equality is possible precisely for \(q=2h-1\) and \(D=C_{2h}\). Its optimal laws are uniform. Here \(h\) is a permissible grading, not necessarily the largest period.

*Proof.* Proposition 7 handles \(h>q\). We prove the remaining assertion even for a sinkless cyclically layered graph which need not be strong. There is no \(h\)-return. Each layer has at least two vertices, since a singleton would receive every length-\(h\) continuation from itself. Normalize the weights to total one. Put
\[
 W_i=w(V_i),\quad M_i=\max_{x\in V_i}w_x,\quad
 c=\min_x(w_x+q w(O(x))),\quad
 \alpha_i=\min_{x\in V_i}\frac{w(O(x))}{W_{i+1}} .
\]
In the analysis of \(c\ge1\) all \(W_i>0\), since a vanishing layer would leave some row in the preceding layer with score at most \(1/2\).

For \(x\in V_{i+1}\) follow any path of length \(h-2\) to \(y\in V_{i-1}\), with length zero allowed. In \(V_i\) the projections on \(I(x)\) and \(O(y)\) are disjoint, as an intersection closes an \(h\)-walk. Thus \(w(I(x))\le(1-\alpha_{i-1})W_i\). Average over \(x\) with weights \(w_x/W_{i+1}\) and exchange the edge sum. This gives
\[
 \alpha_i+\alpha_{i-1}\le1,\qquad \sum_i\alpha_i\le h/2.              \tag{16}
\]
For uniform weights it follows that \(\delta\sum_i |V_i|^{-1}\le h/2\), giving the order bound by Cauchy–Schwarz independently of \(c\).

Every vertex of \(V_i\) is missed by some row in \(V_{i-1}\), obtained by following \(h-1\) edges from that vertex. Apply this to its largest atom. Then
\[
 c\le M_{i-1}+q(W_i-M_i),\qquad
 c-M_i\ge c-W_i+(c-M_{i-1})/q.
\]
Iterate the latter inequality, dropping a nonnegative remainder. For any \(k\ge0\),
\[
 \sum_i\frac{c-W_{i-k}}{W_{i+1}}
 \ge h^2(c-1)+h(h-1)=h(hc-1).
\]
Indeed \(\sum1/W_i\ge h^2\), and \(1-W_{i-k}\) is the sum over the other \(h-1\) cyclic shifts. The ratios in each shift have product one. Consequently
\[
 \frac h2\ \ge\sum_i\alpha_i
 \ \ge\sum_i\frac{c-M_i}{qW_{i+1}}
 \ \ge\sum_{k\ge0}q^{-k-1}h(hc-1)
 =\frac{h(hc-1)}{q-1}.                                               \tag{17}
\]
Thus \(c\ge1\) forces \(c\le(q+1)/(2h)\le1\).

At equality \(q=2h-1\). Equality of the shift bounds forces \(W_i=1/h\) (take a shift containing neighboring ratios). The cyclic recurrence is an equality and gives \(M_i=1/(2h)\), \(\alpha_i=1/2\). Equality in the averaging step of (16) says every positive-weight tail has outgoing mass \(\alpha_i W_{i+1}\). Its own mass must be \(M_i\). Each layer therefore has exactly two supported vertices, each reaching exactly one next supported vertex. The maps between the two-point sets are bijections, since a nonbijective map would make a full turn constant and give a fixed point. Their composition is a swap. The support forms a \(2h\)-cycle.

Every outside row must hit both next supported points to score at least one. An edge from the support to an outside point would close an \(h\)-walk by choosing the appropriate one of these two points and then following the cycle. Hence the support is terminal, so in a strong graph it is everything. Conversely the uniform strategies work on \(C_{2h}\). Every optimum there equalizes by averaging and is unique by invertibility of \(I+qA\). \(\square\)

The unweighted and weighted conclusions for the purely layered class overlap [DATG 8, Corollary 10](../astra_datg8_directed_zeta_functions_and_dynamical_entropy_allq/report.md), since a competing walk for an edge has length at least \(h+1\). The argument above handles sparse maximizing laws and gives a direct obstruction in terms of the layer masses. The following extension allows immediate shortcuts.

**Theorem 9 (short paths to representatives).** Choose disjoint nonempty sets \(S_i\) of representatives, \(i\bmod h\), \(h\ge2\). For each \(s\in S_i\) choose a disjoint vertex block \(B_s\ni s\), so each \(u\in B_s\) has a path to \(s\) of length at most \(b_i\), with the trivial path allowed. Every edge from \(S_i\) must end in a block of \(S_{i+1}\). Other rows are unrestricted. If
\[
                  h+\sum_i b_i\le q\le2h-1                         \tag{18}
\]
and \(D\) is \(q\)-free, then weighted and literal CH hold. For a sinkless graph at \(q=2h-1\), equality holds exactly when there is a directed \(2h\)-cycle of representatives and every vertex outside that cycle has at least two successors on it.

*Proof.* On the representatives declare \(s\to t\) when \(p_s\,\operatorname{span}\{s_e\}\,P_{B_t}\ne0\). Multiplying such an edge by the chosen path from its endpoint to \(t\) gives a partial isometry with initial projection \(p_t\). An \(h\)-return in this compressed graph lifts to a positive closed walk of length at most \(h+\sum b_i\). Thus none exists. No other positive return length below \(2h\) is possible. A sink is immediate, and otherwise the layered proof applies. For the transfer put \(a_s=w(B_s)\). On each chosen row the original score is bounded above by its compressed score for \(a\). The total compressed mass is at most the original mass, proving the claim.

At equality the compressed mass is one and the proof of Theorem 8 gives a uniform supported \(2h\)-cycle. Each of its compressed rows scores exactly one. Hence each own mass equals its block mass, and the outgoing term must hit the actual next representative. Every remaining vertex has zero mass and needs two hits. Conversely uniform mass on such a cycle gives all scores at least one. \(\square\)

For example label a \(2h\)-cycle \(0,\ldots,2h-1\) by residues modulo \(h\), and add \(0\to u\to1\) retaining \(0\to1\). Put \(u\) in the block of \(1\). One may also add \(u\to2\). Both graphs are strong and primitive, with cycles of lengths \(2h,2h+1\) and none shorter. They satisfy (18) at \(q=2h-1\). Without the optional arrow the game is strict, and with it the game is tight. The uniform critical law on the compressed cycle supplies a certificate in the original game even though the original graph has exits from the cycle.

## 6. What survives isomorphism?

### 6.1 Identical algebras and identical scalar partition functions

**Theorem 10.** For each \(q\) there are three graphs of order \(q+3\), minimum outdegree one, with the same unital graph \(C^*\)-algebra, the same ungraded Leavitt algebra and the same rational \(Z\), whose game values are respectively greater than, equal to, and less than one.

Take a \(k\)-cycle and attach sources going only into it, with distinct targets within each row.

| \(k\) | Outdegrees of the added sources | Girth | \(v_q\) |
|---|---|---|---|
| \(q\) | \(2,2,2\) | \(q\) | \((q+1)/q\) |
| \(q+1\) | \(3,2\) | \(q+1\) | \(1\) |
| \(q+2\) | \(4\) | \(q+2\) | \((q+1)/(q+2)\) |

*Proof.* Every positive-length path is determined by its first edge and its length. With \(L=q+6\) edges,
\[
 Z(z)=q+3+\frac{Lz}{1-z}.
\]
Both players uniform on the cycle give the claimed value. An outside row scores at least \(2q/k\), and outside dual columns are zero. Fix a cycle point \(b\). The first-arrival paths to \(b\) include the trivial path there, one from each other cycle point, and one for each source edge. Their \(L\) partial isometries have common initial projection \(p_b\) and orthogonal ranges summing to one by the graph relations. They identify the algebra with \(L\times L\) matrices over the corner at \(b\). The corner is generated by the cycle unitary, since every path from \(b\) is deterministic. The gauge action rotates its spectrum through the whole circle. In the Leavitt case nonzero powers have distinct degrees and are linearly independent. The two algebras are therefore \(M_L(C(\mathbb T))\) and \(M_L(K[x,x^{-1}])\) in every row. \(\square\)

The first graph is deliberately outside `QFree(q)`. Even the unital isomorphism type loses the girth test. The remaining two distinguish weighted equality inside the admissible class. For literal tightness one can already use plain cycles of lengths \(q,q+1,q+2\). All are Morita equivalent to the same circle algebra, and the three orders fall on the three sides of \(1+q\delta\).

### 6.2 Joint blindness of the Brown measure and the unital algebra

We use \(\operatorname{Tr}\) for ordinary matrix trace, \(\tau_n=\operatorname{Tr}/n\). In a finite von Neumann algebra with faithful normal tracial state \(\tau\), write
\[
 \Delta(T)=\exp\tau(\log|T|),\qquad
 \log\Delta(z-T)=\int_{\mathbb C}\log|z-\lambda|\,d\mu_T(\lambda).
                                                                        \tag{19}
\]
Allow the logarithm to be \(-\infty\). The distributional Laplacian of the potential divided by \(2\pi\) gives the Brown probability. We use multiplicativity of \(\Delta\), the normal spectral theorem and the logarithmically integrable affiliated extension as in [Haagerup–Schultz, §2](https://arxiv.org/pdf/math/0605251). For matrices the determinant is \(|\det T|^{1/n}\) by the product of singular values. Factoring the characteristic polynomial shows that \(\mu_T\) counts eigenvalues with algebraic multiplicities, regardless of Jordan blocks. In particular \(\mu_{1+qT}=(\lambda\mapsto1+q\lambda)_*\mu_T\), and \(\Delta(z-1-qT)=q\Delta((z-1)/q-T)\).

**Theorem 11.** There are strongly connected \(q\)-free digraphs of equal order, with isomorphic unital graph \(C^*\)-algebras, isomorphic Leavitt rings and identical Brown measures of both \(A\) and \(I+qA\), having different minimum degrees, Hilbert–Schmidt energies and weighted game values.

*Proof.* Write \(\ell=q+1,\ f=\ell-3\). Blow up a directed \(\ell\)-cycle by independent sets, with complete joins to the next set. Compare the two size vectors
\[
       m=(1,5,8,\underbrace{2,\ldots,2}_{f}),\qquad
       m'=(2,2,10,\underbrace{2,\ldots,2}_{f}).
\]
Both have \(n=14+2f,\ P=\prod m_i=40\cdot2^f\), girth \(\ell\) and branching. Their minimum outdegrees are one and two. The adjacency kills the within-cell sum-zero spaces, and its cell-constant restriction is a weighted cycle of product \(P\). Hence both characteristic polynomials are \(\lambda^{n-\ell}(\lambda^\ell-P)\). In contrast, subtracting the counts \(\sum m_i m_{i+1}\) gives 9 for an empty padding and 15 for nonempty padding. This is the difference of \(\operatorname{Tr}(A^*A)\).

For the integral computation index cells from one. All vertices in cell \(i\) have the same class \(g_i\) by their identical relations, and \(g_i=m_{i+1}g_{i+1}\). Elimination gives \(K_0=\mathbb Z/(P-1)\), generated by \(g_3\), and \(K_1=0\). Moreover
\[
 [1]=\sum m_i g_i=\sum g_i
    =\big(1+m_3+m_2m_3+40(2^f-1)\big)g_3.
\]
The coefficients are \(P-1+10\) and \(P-1-8\), both invertible modulo \(P-1\). The algebras are purely infinite simple. The unit-preserving \(K\)-isomorphism gives a unital \(C^*\)-isomorphism by [Kirchberg–Phillips in the finite graph form, Theorem 1.12](https://arxiv.org/pdf/1410.1835#page=7). The signed determinants both equal \(1-P\), so [Abrams–Louly–Pardo–Smith, Corollary 2.7](https://arxiv.org/pdf/0812.0553#page=19) also gives a ring isomorphism over a common field. Neither assertion requires the isomorphism to preserve the graph generators or their grading.

It remains to separate the values. By (12) the cell game has matrix \(G=\operatorname{diag}(a)+qU\) with \(a_i=1/m_i\) and \(U\) the forward shift. The cyclic equations \(x_{i+1}=(1-a_i x_i)/q\) are contractions of \([0,1/q]\) into itself with strictly positive image. They give \(x=G^{-1}\mathbf1>0\), and the reversed recursion gives \(G^{-\top}\mathbf1>0\). Thus \(v_q=1/H\) with \(H=\sum_i x_i\). Put \(C_k=\sum_i\prod_{j=0}^{k-1}a_{i+j}\). Iteration for one turn yields
\[
 q(1-(-1/q)^\ell/P)H=\sum_{k=0}^{\ell-1}(-1/q)^k C_k.
\]
Subtract primed from unprimed. The differences at \(0,\ell-1\) vanish since \(C_{\ell-1}=n/P\). At one the difference is \(9/40\). For \(2\le k\le\ell-2\) it is \((15/40)2^{1-k}\). Indeed windows containing the entire initial triple or no part cancel. The two single-end contributions have combined difference \((21/40)2^{1-k}\), and the two adjacent pairs contribute \((-3/40)2^{2-k}\). A window in this range cannot contain both ends while omitting the middle. The resulting alternating sum starts negative with strictly decreasing magnitudes. Thus \(H<H'\), giving \(v_q(m)>v_q(m')\). Both obey weighted CH by (12). \(\square\)

### 6.3 A failure of continuity

For the directed path \(J_n\) every finite Brown measure is \(\delta_0\). For a fixed word in \(J_n,J_n^*\), record partial sums with steps \(+1,-1\). An unbalanced word has zero trace. For a balanced word of range \(R\) the normalized trace is \((n-R)_+/n\), by counting allowed starting sites. Hence the limiting \(*\)-law is Haar unitary. Its Brown measure is uniform on the circle and its determinant potential exponentiates to \(\max(1,|z|)\), whereas every finite value is \(|z|\). This rules out passing from bounded \(*\)-moment convergence alone to Brown convergence. The same example shows why a DAG can carry nontrivial mixed moments while its Brown measure coincides with that of zero.

## 7. Two tracial bounds and a graph-specific refinement

For a finite nonnegative matrix, \(\tau_n(A^k)\) is the sum of the weights of closed \(k\)-walks divided by \(n\). Thus vanishing for \(1\le k\le q\) is **equivalent** to \(q\)-freeness of the positive support. Cancellation destroys the converse for general complex weights. In an abstract tracial algebra call this condition a holomorphic moment gap. There is no intrinsic entrywise order there. Operator positivity \(a\ge0\) and faithful \(\tau(a)=0\) would force \(a=0\). A gap alone gives no upper bound on \(\tau(a^*a)\), as scalar multiples of a Haar unitary demonstrate.

### 7.1 A sharp Fuglede–Kadison inequality

**Theorem 12.** Suppose \(\|a\|\le1\), \(\tau(a^k)=0\) for \(1\le k\le q\), and put \(L=q+1,\ r=|z|<1,\ s^2=\tau(a^*a)\). Then
\[
 \boxed{\ (1-r^L)^{1/L}\le \Delta(1-za)\le(1+r^L)^{1/L}.\ }         \tag{20}
\]
Both bounds are sharp. More precisely with \(h(u)=u^L(s^2+u)/(1+s^2u)\),
\[
 -\int_0^r\frac{h(u)}{1-h(u)}\frac{du}{u}
 \le\log\Delta(1-za)\le
 \int_0^r\frac{h(u)}{1+h(u)}\frac{du}{u},\qquad
 |\log\Delta(1-za)|\le s^2\sum_{k\ge L}r^k/k .                      \tag{21}
\]

*Proof.* Let \(H(z)=\tau((1+za)(1-za)^{-1})\). The Hermitian part inside the trace is
\((1-za)^{-*}(1-r^2a^*a)(1-za)^{-1}>0\).
Thus \(f=(H-1)/(H+1)\) maps the disk into itself and vanishes to order at least \(L\). Repeated Schwarz gives \(|f|\le r^L\). The coefficient of \(z^L\) is \(\tau(a^L)\), of modulus at most \(s^2\) since tracial Cauchy–Schwarz gives \(|\tau(a^k)|\le\|a\|_2\|a^{k-1}\|_2\le s^2\) for \(k\ge2\). Schwarz–Pick on \(f(z)/z^L\) improves the radius to \(h(r)\), including the constant unimodular case by continuity.

Inside the disk the logarithm is
\[
 \log\Delta(1-za)=-\Re\sum_{k\ge L}\tau(a^k)z^k/k .
\]
For example, differentiate \(\frac12\tau\log(T^*T)\) along \(T=1-za\). The integral representation of log and cyclicity give \(\Re\tau(T^{-1}T')\), which integrates to the displayed series. The coefficient bound proves the last inequality. On a fixed ray the radial derivative times \(r\) is \(-\Re(f/(1-f))\). For \(|f|\le b<1\) its extremes are \(-b/(1-b)\) and \(b/(1+b)\) by the image circle. Integrate first with \(b=h(r)\), then with \(b=r^L\), proving (21) and (20). For the directed \(L\)-cycle, \(\Delta(1-zU)=|1-z^L|^{1/L}\). The positive and negative real values of \(z^L\) realize both bounds. \(\square\)

For matrices one can replace the norm hypothesis in (20) by \(\rho(a)\le1\) by applying it to the normal diagonal of eigenvalues. The energy refinement is also valid with their mean square, bounded by \(\tau_n(a^*a)\) by Schur triangularization. In particular (20) applies in the whole subcritical KMS disk after scaling by the Perron radius. It makes no assertion at the large signed argument \(-q\).

### 7.2 Short words and linear extensions

**Theorem 13.** Let \(0\le A_{ij}\le1\) with \(q\)-free support. For \(w\in\Delta_n\) put \(T=D_{\sqrt w} A D_{\sqrt w}\). For a word \(u\) of length \(2\le m\le q\) orient the edge from position \(i\) to position \(i+1\bmod m\) forward for \(T\), backward for \(T^*\). Let \(e(u)\) be the number of linear orders respecting all arrows, zero in the cyclic case. Keep both edge constraints for \(m=2\). Then
\[
 0\le\operatorname{Tr}u(T,T^*)\le\frac{e(u)}{m!},\qquad
 \operatorname{Tr}(T^*T)\le\frac{1-\sum_i w_i^2}{2}.                  \tag{22}
\]
All the first bounds are simultaneously sharp in the limit on transitive tournaments with uniform weights. For \(2k\le q\),
\[
 \operatorname{Tr}((T^k)^*T^k)\le\frac{\binom{2k-2}{k-1}}{(2k)!},
 \qquad
 \operatorname{Tr}((T^*T)^k)\le\frac{(2^{2k}-1)\zeta(2k)}{\pi^{2k}}.  \tag{23}
\]
For ordinary adjacency these imply \(\tau_n(A)=0,\ \tau_n(A^*A)\le(n-1)/2\) and \(\tau_n u(A,A^*)\le n^{m-1}e(u)/m!\).

*Proof.* Expand the trace as an expectation over \(m\) independent vertex samples with law \(w\). Each position contributes two square roots of its weight. Conditional on the unordered samples, distinguish repeated occurrences and randomly permute them. Their induced positive relation is acyclic, since a cycle projects to a closed walk of length at most \(m\). Fix a linear extension on the occurrences. At most \(e(u)\) of the \(m!\) arrangements can contribute, and each product is at most one. On a total order with distinct samples exactly that many contribute. The probability of a tie tends to zero for uniform sampling as \(n\to\infty\). For the energy, sum \(w_i w_j A_{ij}^2\) using at most one direction for each unordered pair.

The first special word orders two chains sharing their two endpoints, giving the binomial coefficient. For the alternating word use the continuous total order on \([0,1]\). The probability is the integral trace of \((V^*V)^k\), \(Vf(x)=\int_x^1 f(y)\,dy\), by kernel multiplication (at \(k=1\) use the Hilbert–Schmidt norm). The kernel of \(V^*V\) is \(\min(x,y)\). Differentiating its eigenvalue equation twice gives \(g''=-g/\lambda,\ g(0)=g'(1)=0\). The sine basis gives eigenvalues \(4/((2j+1)^2\pi^2)\), \(j\ge0\). Summing powers proves (23). \(\square\)

In particular the energy bound in (22) gives \(\|T\|\le b_w=\sqrt{(1-\sum w_i^2)/2}\). If \(b_w>0\), apply (20) to \(T/b_w\) with parameter \(b_w z\). For \(|z|b_w<1\) this yields the entrywise version
\[
 (1-|z|^{q+1}b_w^{q+1})^{1/(q+1)}
 \le |\det(I-zT)|^{1/n}
 \le (1+|z|^{q+1}b_w^{q+1})^{1/(q+1)} .
\]
When \(b_w=0\) the matrix vanishes. The rational interpretation \(e(u)/m!\) avoids evaluating any transcendental quantity in the verifier. Long words can see genuine cycles on the sampled vertices. The proof uses the cutoff precisely at that point.

### 7.3 Stationary normalization and the cost of a violation

We spell out how these estimates differ from the [stationary identity of DATG 2, Lemma 4](../astra_datg2_nonnormal_operator_resolvent_lovasz_allq/report.md#31-stationary-identities). For a strong binary graph take \(w>0,\ s=Mw\ge\mathbf1,\ W=\sum w_i,\ u_i=w_i/s_i\) and \(K=D_s^{-1}MD_w\). Its stationary probability is denoted by \(\pi\). Conjugate by \(D_{\sqrt\pi}\) and delete the constant block, obtaining the contraction \(T_0\). With ordinary trace,
\[
 \begin{split}
 \operatorname{Tr}T_0^j&=\sum_i u_i^j-1\quad(1\le j\le q),\\
 \|T_0\|_{\rm HS}^2&=qW-1-(q-1)\sum_i u_i^2-E,\\
 E&=q\sum_{ij}(\pi_i/\pi_j)w_j K_{ij}(1-1/s_i)\ge0 .                \tag{24}
 \end{split}
\]
Only all-hold words close. For the second line use \(K_{ij}^2=q(w_j/s_i)K_{ij}-(q-1)[i=j]u_i^2\), sum with factor \(\pi_i/\pi_j\), apply stationarity and subtract one. Jensen's inequality gives the contraction. Thus a violation scaled to \(W<1\) would leave strictly less than \(q-1-(q-1)\sum u_i^2\) of centered energy.

There is also a determinant estimate retaining the holding probabilities. Let \(S_j=\sum_i u_i^j,\ B=qW-1-(q-1)S_2-E\). For \(r=|z|<1\),
\[
 \left|\log|\det(I-zK)|-\log|1-z|
       +\Re\sum_{j=1}^{q}(S_j-1)z^j/j\right|
       \le B\sum_{j>q}r^j/j .                                       \tag{25}
\]
Indeed split off the constant eigenvalue and use \(|\operatorname{Tr}T_0^j|\le\|T_0\|_{\rm HS}^2\) for \(j\ge2\). For the **open** walk \(P\) any stochastic kernel supported on the arcs with a positive stationary law gives a conjugated contraction with a genuine gap, so (20)–(21) apply directly. The centered holding walk does not have that gap. In particular one cannot erase the additive one in (1) by treating these two normalizations as identical.

## 8. The tight circle has more than one limit

Fix \(q\) and let \(n=qd+1,\ d\to\infty\). We separate three meanings of a continuum shift. The finite spectral identities and the two spectral scalings below start from [DATG 2, Theorems 10–11 and §7.2](../astra_datg2_nonnormal_operator_resolvent_lovasz_allq/report.md#72-two-limits-on-different-scales).

### 8.1 The convolution operator and its traces

On \(L^2(\mathbb R/\mathbb Z)\) take the graph-kernel convention
\[
 W_q f(x)=\int_0^{1/q} f(x+t)\,dt,\qquad V_q=qW_q .
\]
The first corresponds to \(A/n\), the second to \(A/d\). The Fourier eigenvalues of \(V_q\) are
\[
 \nu_0=1,\qquad \nu_k=q\,\frac{e^{2\pi ik/q}-1}{2\pi ik}\quad(k\ne0).
\]
This compact normal operator is Hilbert–Schmidt. The infinite-dimensional \(B(L^2)\) has no tracial state, as two isometries with orthogonal ranges show. Lebesgue measure on the input circle does not by itself specify a tracial probability on the Fourier modes. For **any** choice of positive weights \(p_k\) summing to one on the Fourier diagonal \(\ell^\infty(\mathbb Z)\), the exact answer is
\[
 \mu_{W_q,p}=\sum_{k\in\mathbb Z}p_k\delta_{\nu_k/q},\qquad
 \Delta_p(z-W_q)=\exp\left(\sum_k p_k\log|z-\nu_k/q|\right).           \tag{26}
\]
This follows by diagonal functional calculus, with the usual extended logarithm. Repeated zero modes aggregate into one atom. One concrete faithful convention is \(p_k=2^{-|k|}/3\). The vanishing finite traces need not survive a change of state.

With **normalized finite matrix traces**, the answer for either scaling is instead the limiting zero operator in distribution, with Brown law \(\delta_0\) and determinant \(|z|\). Indeed \(\|A/d\|=1,\ \tau_n((A/d)^*(A/d))=1/d\). Cauchy–Schwarz and boundedness force every nonempty word to tend to zero. The normal finite laws concentrate by their second moment. There is no pointwise determinant convergence claim at exceptional points. At \(z=1\) each \(I-A/d\) is singular while the limiting zero operator gives determinant one.

**Proposition 14 (regularized continuum determinant).** Let \(a_r=(e^{2\pi ir/q}-1)/(2\pi i)\) for \(1\le r<q\). The unnormalized, regularized limit is
\[
 \lim_{d\to\infty}\det(I-tA/d)
 =\det\nolimits_2(I-tV_q)
 =(1-t)e^{qt/2}
     \prod_{r=1}^{q-1}\frac{\sin\big(\pi(r/q-ta_r)\big)}{\sin(\pi r/q)}. \tag{27}
\]
Convergence is locally uniform in \(t\). Substitute \(t/q\) for the \(W_q\) formula. This is a Hilbert–Schmidt regularized Fredholm determinant, distinct from (26).

*Proof.* Center the Fourier indices of the finite interval and pad by zeros. The eigenvalues of \(A/d\) are Riemann sums converging at each fixed \(k\) to \(\nu_k\). The geometric sum and \(|\sin(\pi k/n)|\ge2|k|/n\) on the centered range give a uniform bound \(O_q((1+|k|)^{-1})\). Hence convergence holds in \(\ell^2\). Inserting the regularizers \(\exp(t\lambda_k/d)\) in the finite product changes nothing because \(\operatorname{Tr}A=0\). Tails now differ from one factorwise by a summable quadratic bound on compact \(t\)-sets.

The zero mode contributes \((1-t)e^t\). The other multiples of \(q\) contribute one. In the residue class \(k=r+jq\) we have \(\nu_k=a_r/(j+r/q)\). For \(0<x<1\) the paired Euler product for sine gives
\[
 \prod_{j\in\mathbb Z}\left(1-\frac{u}{j+x}\right)e^{u/(j+x)}
 =\frac{\sin\pi(x-u)}{\sin\pi x}\,e^{\pi u\cot\pi x}.
\]
Indeed pair \(j,-j\) in the linear product and use the logarithmic derivative of the sine product for the symmetric sum of reciprocals. Finally \(\pi a_r\cot(\pi r/q)=(1+e^{2\pi ir/q})/2\). Adding one for the zero mode gives \(q/2\) in the exponent. \(\square\)

**A finite product and a check by volumes.** In fact (27) is
\[
 \prod_{\xi^q=1} F_\xi(t),\qquad
 F_\xi(t)=1-\sum_{j\ge1}\frac{\xi(1-\xi)^{j-1}}{j!}t^j .
\]
For \(\xi\ne1\) this factor is \((1-\xi e^{t(1-\xi)})/(1-\xi)\). Express the sine ratios in exponentials to obtain it, since the extra exponentials multiply to \(e^{-qt/2}\). At \(\xi=1\) the factor is \(1-t\). The coefficient of \(t^m\) in the negative logarithmic derivative multiplied by \(t\) vanishes at \(m=1\) and for \(m\ge2\) is
\[
 \sum_{k\in\mathbb Z}\nu_k^m
 =\frac{q}{(m-1)!}\sum_{\substack{l\ge1\\lq<m}}
              \sum_{i=0}^{lq-1}(-1)^i\binom mi(lq-i)^{m-1}.
\]
Indeed the left side is the value at zero of the \(m\)-fold circle convolution of the density \(q1_{[0,1/q]}\), by absolute Fourier summability. Scale to a sum of \(m\) independent uniform variables on \([0,1]\). Its distribution function at \(x\) is the volume of the positive simplex of sum at most \(x\) inside the cube. Inclusion–exclusion on coordinates above one gives \(\sum_i(-1)^i\binom mi(x-i)_+^m/m!\). Differentiate and periodize to get the expression above. Thus the first nonzero coefficient is \(q/q!\) at \(m=q+1\). These are ordinary traces of trace-class powers for \(m\ge2\), distinct from (26).

### 8.2 The unscaled bulk and its logarithmic potential

Let \(S_q(X)=1+X+\cdots+X^{q-1}\), let \(U\) be the forward cyclic shift, and let \(u\) be the coordinate Haar unitary in \(L^\infty(\mathbb T)\). In the finite graph
\[
                  A S_q(U^d)=J-I.                                  \tag{28}
\]
Indeed the products index all steps \(1,\ldots,qd\) exactly once. Since \(d\) is coprime to \(n\), the nonconstant eigenvalues are \(-1/S_q(\zeta)\), once for every \(\zeta^n=1,\ \zeta\ne1\), besides the constant eigenvalue \(d\). Thus the **unscaled** weak limit is the spectral law of the affiliated normal operator
\[
 B_q=-1/S_q(u),\qquad
 \mu_{B_q}=(\zeta\mapsto-1/S_q(\zeta))_*m_{\mathbb T}.
\]
Bounded continuous tests reduce to Riemann sums with finitely many possible discontinuities. The poles are simple and \(\log^+|B_q|\) is integrable, though \(|B_q|\) is not. This is a Brown law in the logarithmic class, not a bounded \(*\)-moment limit.

Write \(\mathfrak M(f)=|c|\prod_j\max(1,|\alpha_j|)\) for \(f(X)=c\prod_j(X-\alpha_j)\). Angular integration of each logarithm gives Jensen's Mahler measure formula, also for roots on the circle. Since \(\mathfrak M(S_q)=1\),
\[
 \boxed{\quad\Delta(z-B_q)=\mathfrak M(1+z S_q),\qquad
 \Delta(B_q)=1,\quad\Delta(1-B_q)=2,\quad\Delta(1+qB_q)=q-1.\quad}   \tag{29}
\]
The two last polynomials \(1+S_q=H_q\) and \(S_q-q\) have no zeros in the open unit disk, by §2 and the strict triangle bound respectively. Their constant coefficients give the values.

For these last two specializations the finite normalized logarithmic determinants really converge. For \(I-A\) this is Theorem 2. For the score, put
\[
 P_q(X)=\frac{S_q(X)-q}{X-1}=\sum_{j=0}^{q-2}(q-1-j)X^j .
\]
The only unit-circle zero of \(S_q-q\) is the simple root one, so all roots of \(P_q\) lie outside. Also \(\prod_{\zeta^n=1,\zeta\ne1}S_q(\zeta)=1\) by permutation under the \(q\)-th power. Using \(\prod_{\zeta\ne1}|1-\zeta|=n\) and the constant mode score \(n\) gives
\[
 |\det(I+qA)|=\frac{n^2(q-1)^n}{\binom q2}
                \prod_{P_q(\alpha)=0}|1-\alpha^{-n}|.               \tag{30}
\]
The empty product is one. This proves convergence of the \(n\)-th roots even at the symbol zero on the integration contour. Weak convergence alone would not justify it.

## 9. Cyclic shifts, free weights and Brown laws

The integer \(q\) is a girth cutoff throughout. It is unrelated to the deformation parameter in a \(q\)-Gaussian or \(q\)-circular system. We specify the cyclic model and its weights. Holomorphic moment vanishing alone cannot determine a Brown measure. Even a Haar unitary and a circular element have different Brown laws and the same zero positive moments.

### 9.1 The radial formula

An \(R\)-diagonal element has vanishing free cumulants except for even alternating words in \(a,a^*\). Consequently every positive holomorphic moment vanishes. We use the [Nica–Speicher product property](https://arxiv.org/abs/funct-an/9604012) and the [Haagerup–Larsen theorem, in the form of Zhong, Theorem 2.2](https://arxiv.org/pdf/2204.01896#page=4). For \(Y=a^*a\) write \(\psi_Y(s)=\tau((1-sY)^{-1})-1,\ S_Y(w)=(1+w)\psi_Y^{\langle-1\rangle}(w)/w\), using the negative-real branch. If \(a\ne0,\ \kappa=\tau(1_{\{0\}}(Y))\), its Brown law is uniform in angle with radial quantile
\[
 R(t)=0\ (0<t\le\kappa),\qquad R(t)=S_Y(t-1)^{-1/2}\ (\kappa<t<1).
\]
The constant-radius case gives a circle, and \(a=0\) gives \(\delta_0\). Thus the determinant at every point is
\[
 \log\Delta(z-a)=\int_0^1\log\max(|z|,R(t))\,dt .                    \tag{31}
\]
This follows by the angular mean of \(\log|z-Re^{i\theta}|\). A unit Haar element gives \(\max(1,|z|)\) after exponentiation. For a standard circular \(c\) with \(\tau(c^*c)=1\), the alternating moments are Catalan by the free pairing rule. Their series \(M=1+sM^2\) gives \(S_{c^*c}(w)=1/(1+w)\). Hence \(R(t)=\sqrt t\), the law is uniform on the unit disk, and the log determinant is \((r^2-1)/2\) inside and \(\log r\) outside, \(r=|z|\).

### 9.2 An exact block formula without a freeness assumption

**Theorem 15.** Let \(L\ge2\), \(X=\sum_{i=0}^{L-1}E_{i,i+1\bmod L}\otimes x_i\), with bounded weights in a tracial von Neumann algebra. Give the block algebra the normalized matrix trace times \(\tau\), and put \(P=x_0\cdots x_{L-1}\). Then
\[
 \tau_L(X^k)=\begin{cases}\tau(P^{k/L})&L\mid k,\\0&L\nmid k,\end{cases}\qquad
 \Delta(z-X)^L=\Delta(z^L-P).                                       \tag{32}
\]
The Brown law splits the mass at each \(\lambda\) of \(\mu_P\) equally among its \(L\)-th roots, counted with multiplicity.

*Proof.* Nonmultiples shift the diagonal off itself. Cyclic invariance of the trace gives the moment at multiples. For \(z\ne0\) eliminate the last \(L-1\) rows and columns of \(z-X\) by block shears. The eliminated diagonal is \(zI\) at each pivot and the final Schur complement is \(z-z^{1-L}P\). Unipotent triangular factors have determinant one, for instance by the trace-log derivative along their linear path from the identity. Multiplicativity with the normalized trace gives (32). At zero, \(X^*X\) is block diagonal with the shifted \(x_i^*x_i\), so the same conclusion holds by multiplicativity, including zero determinants. Factor \(z^L-\lambda\) in the potential (19) and use uniqueness. \(\square\)

In particular \(L\ge q+1\) suffices for the gap. With **exactly \(q\) layers**, one needs \(\tau(P)=0\) as well. For one standard circular weight and all other weights one, the radial CDF inside the disk is \(r^{2L}\), with log determinant \((r^{2L}-1)/(2L)\). For \(L\) freely independent standard circular weights the answer is the uniform disk again. Indeed \(P\) is \(R\)-diagonal and
\[
 S_{P^*P}(w)=\prod_i S_{x_i^*x_i}(w).
\]
For two weights this follows by cycling the trace of powers to the product of the free positive variables \(x_0^*x_0,\ x_1x_1^*\) and using free multiplicative convolution. Iterate for the rest. Thus for free \(R\)-diagonal weights with zero kernels the radial quantile of \(X\) is \(\big(\prod_i S_{x_i^*x_i}(t-1)\big)^{-1/(2L)}\). For arbitrary kernels apply (31) to \(P\) and take \(L\)-th roots, including the atom at zero. The block law need not itself be \(R\)-diagonal for the root formula to apply.

### 9.3 A free lift of a directed graph

Let \(D\) be \(d\)-regular on both sides. Hall's condition in the bipartite incidence graph follows by counting edges from any set of tails. Removing perfect matchings successively gives \(A=\sum_{j=1}^d P_j\) with permutation matrices \(P_j\). In \(M_n\overline\otimes L(\mathbb F_d)\) put
\[
                         X=\sum_j P_j\otimes u_j,
\]
where \(u_j\) are the canonical free Haar generators. Every nonempty reduced word in these tensor unitaries has trace zero because of its group coordinate. Thus they are free Haar unitaries and their sum is \(R\)-diagonal by cumulant additivity. This lift loses the base girth altogether. It has a gap at every finite cutoff, even if the base has short cycles.

For \(d=1\) the law is Haar. For \(d>1\), the known free Haar sum law (see [Haagerup–Larsen, Example 5.5](https://www.isibang.ac.in/~soumyashant/misc/collected-works-of-haagerup/2000s/2000_Spectral_distribution_measure_for_R-diagonal_elements_in_finite_von_Neumann_algebras.pdf#page=32)) has the following form for this lift, with \(r=|z|\):
\[
 \begin{aligned}
 \mu_X(\{|w|\le r\})&=\frac{(d-1)r^2}{d^2-r^2},\\
 \log\Delta(z-X)&=\frac12\log d+
             \frac{d-1}{2}\log\frac{d(d-1)}{d^2-r^2}
                         &&(0\le r\le\sqrt d).
 \end{aligned}                                                       \tag{33}
\]
Outside, the CDF is one and the potential is \(\log r\).

*Derivation.* The moment \(\tau((X^*X)^k)\) counts alternating-sign words returning to the identity. At positive reduced length exactly one of the \(d\) letters cancels the top, and \(d-1\) move away. At zero all \(d\) move away. Splitting excursions at their first return gives branch series \(F=1/(1-(d-1)sF)\) and root series \(M=1/(1-dsF)\), with \(s\) marking pairs of steps. Eliminating \(F\) gives \(s=y(d+y)/(d^2(1+y)^2)\) for \(y=M-1\), so \(S(w)=(d+w)/(d^2(1+w))\). The identity extends on the negative real axis by the resolvent, and \(s\to-\infty\) forces \(y\to-1\), excluding a kernel atom. Hence \(R(t)=d\sqrt{t/(d-1+t)}\). Invert it and integrate (31) to get (33). This is an operator calculation. It contains no convergence assertion for finite random lifts.

### 9.4 A collision bound returning to CH

**Proposition 16.** Select a spanning \(d\)-out-regular subgraph of a \(q\)-free graph with \(d=\delta\ge1\), calling its adjacency \(A\). Put \(U_j=\sum_{i=1}^j A^i,\ b_j=\sum_{i=1}^j d^i\) and \(E_j=\tau_n(U_j^*U_j)-b_j\). For \(k,l\ge1,\ k+l\le q\), set \(b=b_k+b_l,\ E=E_k+E_l\). Then
\[
 n\ge1+\max\{b^2/(b+E),\ b-E/2\}.                                  \tag{34}
\]
In particular when \(b\ge qd\), the sufficient condition
\[
 E\le\max\{b^2/(qd)-b,\ 2(b-qd)\}
\]
proves the literal bound. For an original graph regular of degree \(d\) on both sides this also proves weighted CH by the uniform dual.

*Proof.* \(E_j\) counts ordered pairs of distinct walks of lengths one through \(j\) with common start and endpoint, per start. In the doubly regular case \(b_j\) is exactly \(\tau(U_j(X)^*U_j(X))\) in the free lift, since distinct positive words are orthogonal. For \(B=U_k+U_l^*\) the two supports are disjoint and avoid the diagonal by the gap. Its entry sum is \(nb\) and squared Frobenius norm \(n(b+E)\). Cauchy–Schwarz on \(n(n-1)\) positions gives the first bound. For an integer entry \(m>0\), \(m-1\le m(m-1)/2\). Sum over the support for the second. \(\square\)

For \(k+l=q\) one always has \(b\ge qd\). Keeping the collision term is essential. The free lift replaces it by zero while also discarding the finite set of possible endpoints.

## 10. Verification record and remaining questions

Run the companion script from the repository root.

```bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg14_graph_cstar_algebras_kms_and_free_prob_allq/verify_astra_datg14.py
```

The command completed with exit code zero and no warnings. A separately timed invocation of the same verifier measured **17,788 KiB peak RSS** on Linux. The script checks its own peak against \(600\,000\,000\) bytes. It uses only the Python standard library, integers and `fractions.Fraction` for the mathematical calculations. It reads no data and writes no files. The directory contained no `__pycache__` after verification.

| Finite checks | Comparison |
|---|---|
| 24 Smith calibration matrices | Euclidean reduction against the gcd of all minors in each size, including rectangular and singular cases |
| 105 intervals and 45 tight specializations | Full Smith diagonal against the recurrence and, for tight inputs, the \(q\)-dimensional formula, the two-rank, signed determinant, reciprocal identity and score product |
| 23 cycle substitutions, up to 225 vertices | Full vertex presentation, the two-block reduction and the explicit prime-dependent factors |
| 6 unequal or singular substitution tests | Rectangular and bordered groups, cleared determinant and partition numerator at \(N+1\) points, all resolvent columns at two positive rational fugacities |
| Temperatures and the game | Reducible critical example, opposite-graph defects, 16 regular saddles, 7 uneven layered families and 7 sharp examples with shortcuts |
| 9 triples and 9 strong pairs | Rational partition or characteristic polynomials, Smith groups, unit quotients for the strong pairs, and primal and dual game laws |
| 252 short words and 256 path words | Integer traces and rational weighted moments against permutation counts and partial-sum ranges |
| 72 determinant inequalities and 8 cyclic block identities | Cleared rational powers and polynomial equality at \(2L+1\) nodes for noncommuting two-dimensional weights |
| 135 circle coefficients | Formal logarithmic differentiation in \(\mathbb Q[X]/(X^q-1)\), summing by \(q\) times the constant coordinate, against independent simplex volumes |
| 24 free moments, 28 collision tests and 7 stationary examples | Reduced words against the tree recursion, endpoint counts against (34), stationary weighted squares and traces against (24) |

**How the checks avoid numerical inference.** For a nonsingular square matrix with determinant magnitude \(d\), its cokernel is annihilated by \(d\) by the adjugate identity. The program computes \(d\) by Bareiss elimination, uses row and column operations with centered reductions modulo \(d\) to control coefficient growth, and replaces diagonal entries \(u\) by \(\gcd(u,d)\), including \(u=0\). This yields the cyclic summands over \(\mathbb Z\) because reduction modulo \(d\) has preserved the cokernel. For singular or rectangular inputs reduction stays over \(\mathbb Z\). Pairwise gcd/lcm operations sort the valuations at every prime into invariant-factor order. In the partition tests Newton identities supply the coefficients and the rank-one identity
\[
 \det(I-z(A+J))=D_A(z)-z C_A(z)
\]
supplies the numerator independently of the cell formula. In (9) each determinant row has degree at most its cell size, including a column replaced by \(C\). Thus the integer evaluations suffice to certify both polynomial identities for each tested input. No floating-point root finding, estimates of logarithms or random samples enter any pass condition.

**Limits of the conclusions.** The finite checks do not prove the general statements, the classification theorems, or convergence of any ensemble. The proofs use the cited graph-algebra and free-probability results and the arguments above. The indexed CH corpus was checked for KMS, graph-algebra, Brown-measure and stationary precedents. The direct antecedents used here are the stationary and interval calculations of Pillar 2, the minimal induced failure argument of Pillar 5 and the substitution and pressure arguments of Pillar 8.

Three questions remain distinct.

1. Can the marked defect projections in (15) produce a simultaneous dual bound on every \(q\)-free support without first solving the game? The scalar partition function and unmarked algebra cannot decide this in general, as Theorem 10 shows.
2. Which strongly connected graphs without a large cyclic grading admit a system of representatives satisfying (18), or a weighted version with a comparable return bound? Theorem 9 allows short detours but supplies no universal construction.
3. What additional control of small singular values permits Brown convergence for a specified finite lift model, and what control of endpoint collisions suffices beyond (34)? Even a fully known limiting \(*\)-law can miss the logarithmic potential of finite approximants.

The unrestricted implication from `QFree(q)` to \(v_q\le1\), and hence the general literal target, is not established here.
