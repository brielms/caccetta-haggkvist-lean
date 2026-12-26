# Directed path homology at the Caccetta–Häggkvist threshold

**DATG · Pillar 1**  
*Interval circulants, orthogonal substitution, weighted obstructions and the topology of first returns*

## Abstract

Two operations expose different information in a directed path. Deleting a vertex tests whether its neighbours can be joined by an arc. Closing the path tests how long a return takes. The first operation defines GLMY homology. The second supplies information that even the entire unlabelled GLMY Hodge spectrum can lose.

We compute the path dimensions of every interval circulant, give its Hodge characteristic polynomials by Fourier blocks and split the path complex of an arbitrary substitution over an oriented base into orthogonal tensor products. In particular the tight interval and a tight cycle substitution with the same order and degree have identical dimensions and Betti numbers in **every** degree. Their rooted shortest-return complexes have respectively one and two components. We compute the remaining homology of these complexes as well.

Two sufficient conditions for weighted Caccetta–Häggkvist (CH) come from different parts of the theory. One bounds the loss of distinct endpoints measured by weighted degree-two path spaces. The other tests the projection of the constant arc field onto a space of boundaries, with a strict threshold supplied by directed girth. Both are uniform in the cutoff. **The unrestricted all-\(q\) conjecture remains open in this chapter.** Theorems below are paper proofs. The [exact verifier](verify_astra_datg1.py) checks finite instances independently.

### Principal formulas

Write \(I(n,d)=C_n^{1,\ldots,d}\), \(F_X(z)=\sum_{p\ge0}\dim\Omega_p(X)z^p\), and \(g\) for directed girth. Products of series are formal.

| Object | Result | Location |
|---|---|---|
| \(I(n,d)\), \(n>2d\) | \(F=n(1+z)/(1-(d-1)z)\), \(\beta=(1,1,0,\ldots)\) | §§2–3 |
| \(I(n,t)[H]\), \(n>2t\) | \(F=n(1+z)F_H/(1+z-tzF_H)\), same Betti sequence | §§4–5 |
| Arbitrary oriented substitution | Orthogonal sum over sequences of marked fibers, with two outer factors and intervening factors | §4 |
| \(q\)-free, \(d\ge2\), \(\Omega_2=0\) | Weighted CH for every nonnegative weight, including weights with zeros | §6 |
| Enlarged degree-two boundary matrix \(B\) | \(\lVert P_{\operatorname{im}B}{\bf1}\rVert^2<q+1\) implies weighted CH | §7 |
| Shortest returns at a root of \(I(qd+1,d)\) | Only possibly nonzero reduced Betti number is \(\widetilde\beta_{q-1}=\binom{d-1}{q}\) | §9 |

## 1. Conventions, finite formulas and the Euler correction

Let \(D=(V,E)\) be finite, nonempty and loopless. Write \(n=|V|\), \(m=|E|\), \(O(x)=\{y:x\to y\}\), \(r_x=|O(x)|\), \(d=\min r_x\). A digraph is \(q\)-free when \(g(D)>q\), with \(g=\infty\) for a DAG. Throughout the CH arguments \(q\ge2\) is an integer. In particular opposite arcs are excluded. The target for a nonnegative weight \(w\) is
\[
 \min_x\bigl(w_x+q\,w(O(x))\bigr)\le W,\qquad W=\sum_xw_x.                 \tag{1}
\]
Unit weights give \(n\ge qd+1\). We normalize \(W=1\) when convenient, the zero law being immediate.

Any positive-length closed walk contains a simple directed cycle of at most its length. Consequently every allowed \(p\)-path is injective even for \(p=q\). Its endpoints differ for \(1\le p\le q\), and a closing arc is impossible for \(p\le q-1\). A zero-path has coincident endpoints. These assertions do **not** make every face allowed.

### 1.1. The complex and its metric

Use rational chains for dimensions, real chains for Hodge theory and complexification for characters. Follow [Grigor'yan, Lin, Muranov and Yau](https://arxiv.org/abs/1207.2834). Take the alternating deletion differential on vertex words modulo words with an adjacent repetition. This quotient is legitimate because the two deletions separating a doubled letter cancel and all other faces retain a repetition. We use \(\partial_0=0\). Let \(A_p\) be spanned by the walks of length \(p\). Then
\[
 \Omega_0=A_0,\qquad \Omega_p=A_p\cap\partial^{-1}A_{p-1}.
\]
The identity \(\partial^2=0\) gives \(\partial\Omega_p\subseteq\Omega_{p-1}\). Put \(a_p=\dim\Omega_p\), \(\rho_p=\operatorname{rank}\partial_p\), \(b_p=\beta_p=\dim H_p\). With the elementary path basis orthonormal in the ambient space, give each subspace its induced metric. For a positive diagonal metric on words the same arguments work. For example use squared norms \(\prod_i\mu_{v_i}^{-1}\) for a strictly positive vertex or stationary law. Weights in (1) can have zeros. A singular metric requires separate treatment.

Here is an exact formula for **any** high-girth graph given its incidence data. For each position \(0<i<p\), each prefix and suffix, and each missing jump \(x\not\to z\) with \(x\ne z\), put one row in \(R_p\) summing the coordinates obtained by filling that jump with \(x\to y\to z\). Keep only actual walks. A forbidden regular face has a unique illegal transition, so these are precisely the forbidden-face equations, up to row signs. Let \(T_p\) be the allowed rows of alternating deletion, \(Z_p\) any full basis matrix of \(\ker R_p\), \(W_p\) the ambient metric, \(G_p=Z_p^*W_p Z_p\), and \(M_p\) the unique matrix with \(Z_{p-1}M_p=T_p Z_p\). Use zero maps at the bottom. Then
\[
\begin{aligned}
 a_p&={\bf1}^T A^p{\bf1}-\operatorname{rank}R_p,\qquad
 \rho_p=\operatorname{rank}\binom{R_p}{T_p}-\operatorname{rank}R_p,\\
 b_p&=a_p-\rho_p-\rho_{p+1},\qquad M_p^\dagger=G_p^{-1}M_p^*G_{p-1},\\
 \det(XI-L_p)&=X^{b_p}\,Q_p(X)Q_{p+1}(X),\\
 Q_p(X)&=X^{-(a_p-\rho_p)}\det(XI-M_p^\dagger M_p).
\end{aligned}\tag{2}
\]
Here \(A\) is outgoing adjacency, \(Z_0=I\), and \(Q_0=1\). Empty determinants equal one. The rank difference is rank on the kernel by rank-nullity. The last two formulas follow from the orthogonal decomposition
\[
 \Omega_p=\operatorname{im}\partial_{p+1}\ \perp\ \ker L_p\
             \perp\ \operatorname{im}\partial_p^*,\qquad
 L_p=\partial_{p+1}\partial_{p+1}^*+\partial_p^*\partial_p.
\]
Indeed the quadratic form is the sum of the two squared norms, and each homology class has a unique harmonic representative. The two positive spectra are squared singular values with their multiplicities. See also [Grigor'yan, Lin and Yau](https://arxiv.org/abs/2406.09814). A kernel basis assembled from differences of paths generally has a nonidentity Gram matrix.

In every degree range the precise Euler and strong Morse identity is
\[
 \chi_{\le k}:=\sum_{p=0}^k(-1)^p a_p
 =\sum_{p=0}^k(-1)^p b_p+(-1)^k\rho_{k+1}.                           \tag{3}
\]
This follows by cancellation. Multiplication by \((-1)^k\) makes the correction nonnegative. Cutting the chain complex at \(k\) adds \(\rho_{k+1}\) to its top Betti number. An acyclic **directed graph** has finite chain sequence since its walks are simple. Its ordinary Euler characteristic is obtained at \(k=n-1\). Such a graph need not have trivial reduced homology, as the join example in §4 shows. A finite graph with directed cycles can have infinitely many nonzero chain groups.

### 1.2. Degree two and a high-girth class with a closed spectrum

Let \(c_{xz}=|O(x)\cap I^-(z)|\), where \(I^-(z)\) is the set of in-neighbours. For an oriented graph write \(b_{xz}^{(2)}=\dim\Omega_2(x,z)\), the summand with fixed endpoints. Then
\[
 b_{xz}^{(2)}=c_{xz}-{\bf1}_{c_{xz}>0,\ x\not\to z},\qquad
 a_2=\sum_y d^-(y)r_y-|\{(x,z):\operatorname{dist}(x,z)=2\}|.           \tag{4}
\]
There are no length-two loops. A shortcut permits every middle vertex. A missing shortcut imposes one sum-zero equation on a nonempty set. This proves (4), including the familiar distinction between transitive triangles and differences of parallel two-paths. The latter need not be induced squares.

If \(a_2=0\), every two-step continuation has a unique middle and no shortcut. The same equations at the first internal position force \(a_p=0\) for all \(p\ge2\). With \(c\) weak components,
\[
 (a_0,a_1)=(n,m),\quad (b_0,b_1)=(c,m-n+c),\quad
 \chi_{\le0}=n,\quad\chi_{\le k}=n-m\ (k\ge1).
\]
\(L_0\) is the ordinary underlying graph Laplacian. \(L_1\) has its positive eigenvalues and \(m-n+c\) zeros, and higher spectra are empty. This holds in particular for underlying undirected girth at least five. Directed girth alone does not exclude triangles with a shortcut or parallel two-paths.

For a dense supply of examples take the directed line graph of any \(q\)-free digraph. Its vertices are arcs and its moves concatenate arcs. The middle of a two-step walk is forced by the two outer arcs, and a shortcut would require a loop. Closed walks project to closed walks of the same length. This gives the class above with arbitrarily large minimum outdegree. More explicitly, for a base with both degrees \(s\) everywhere and vertex-arc tail and head matrices \(S,T\), the line graph has
\[
 L_0=2sI-T^TS-S^TT,\qquad
 \det(XI-L_0)=(X-2s)^{m-2n}
 \det\left((X-2s)I_{2n}+\binom{S}{T}[T^T\ S^T]\right).
\]
Here \(m,n\) refer to the base. The determinant identity follows by block elimination, with cancellation if the exponent is negative.

## 2. Interval circulants in every degree

Let \(1\le d<n\). Lifting a walk to positive increments in \([d]=\{1,\ldots,d\}\) gives \(g(I(n,d))=\lceil n/d\rceil\). A return sums to a positive multiple of \(n\), and \(n\) itself is a sum of \(\lceil n/d\rceil\) such increments. Thus \(q\)-freeness is exactly \(n>qd\).

**Theorem 2.1.** For \(n>2d\),
\[
 a_0=n,\quad a_p=nd(d-1)^{p-1}\ (p\ge1),\quad
 \chi_{\le k}=n(1-d)^k,\quad (b_0,b_1,b_2,\ldots)=(1,1,0,\ldots).
                                                                    \tag{5}
\]
Use \(0^0=1\). For \(d<n\le2d\), outside the oriented range, put \(r=n-d-1\). Then
\[
 F(z)=\frac n{1-dz+rz^2},\qquad
 \chi_{\le k}=[z^k]\frac{F(-z)}{1-z},\qquad b_p={\bf1}_{p=0}.        \tag{6}
\]
The interval homology in (5) is [Tang–Yau, Theorem 3.15](https://arxiv.org/pdf/2602.04140v2). We give a proof to identify which parts also control substitution and twisted spectra.

**Proof of the dimension formulas.** Fix the starting vertex and encode walks by step words. The dual of the allowed space modulo the span of forbidden rows is the degree-\(p\) part of the free associative algebra on \(x_1,\ldots,x_d\) modulo
\[
 R_j=\sum_{a=j}^d x_a x_{d+j-a},\qquad 1\le j\le r=\min(d,n-d-1).
\]
Indeed a merge is forbidden exactly for integer sums \(d+1,\ldots,\min(2d,n-1)\). A sum \(n\) is degenerate and a larger sum wraps to an allowed step. The constraints have arbitrary contexts on the left and right.

Reduce \(x_dx_j\) to minus the remaining terms of \(R_j\). This strictly decreases fixed-length lexicographic order. Disjoint reductions commute. If \(r<d\) there are no overlaps. Otherwise the only overlap is \(x_dx_dx_j\). Reducing on the left gives zero. Reducing on the right and then in the first two positions gives
\[
 \sum_{k=j}^{d-1}\sum_{a=k}^{d-1} x_a x_{d+k-a}x_{d+j-k}
 =\sum_{a=j}^{d-1}x_a R_{d+j-a},
\]
which reduces to zero in the last two positions. Induction down the order therefore gives a unique linear normal form, annihilating the whole relation ideal and fixing each normal word. The normal words are a basis. For \(r=d\) only the final letter can equal \(d\). For \(r<d\) their counts satisfy \(h_0=1,h_1=d,h_p=dh_{p-1}-rh_{p-2}\), since appending \(d\) never makes a forbidden pair. Multiply by \(n\) and sum the series. The alternating partial sums give (5)–(6). \(\square\)

**Proof of the Betti formulas.** For the oriented range use the infinite graph on \(\mathbb Z\) with steps \([d]\) and finite-support chains. Every finite interval \([a,b]\) contracts by moving its leftmost remaining vertex one position to the right, fixing all others. Each move is a digraph map allowing collapsed arcs, pointwise equal or forward-adjacent to the identity. For such maps \(f\to g\) the prism
\[
 P[v_0\ldots v_p]=\sum_{i=0}^p(-1)^i
 [fv_0,\ldots,fv_i,gv_i,\ldots,gv_p]
\]
has \(\partial P+P\partial=g_*-f_*\) by cancellation. It sends allowed words to allowed words or zero, and the identity makes it preserve \(\Omega\). Every finite cycle is carried by a finite interval. Thus the lift has just \(H_0=\mathbb Q\). Translation \(T\) acts freely on the starting vertex in each chain group, with the same step equations at each start. Hence
\[
 0\longrightarrow\Omega(\mathbb Z)\xrightarrow{T^n-1}\Omega(\mathbb Z)
 \longrightarrow\Omega(I(n,d))\longrightarrow0
\]
is exact degreewise. This uses \(2d<n\) so that the lift has exactly the same forbidden rows. Translation acts trivially on \(H_0\), giving (5) by the long exact sequence. In the dense range partition the circle into consecutive blocks of sizes \(d,n-d\). Collapse each to its last vertex. These last vertices are joined in both directions, and the identity points to the collapse, which points to a constant. The same prism proves (6). \(\square\)

For \(d>1\) in (5) the unreduced Euler sum over all chain degrees does not converge in the ordinary sense. The homological sum is zero. Formula (3) accounts exactly for the difference at every truncation.

## 3. Exact Hodge spectra and flat twists

### 3.1. Characteristic polynomials of the interval

Here a spectrum specified by a monic polynomial means its multiset of roots, with algebraic multiplicities. This avoids a choice of radicals or a numerical diagonalization. The following blocks are independent of the order \(n\) in size in the oriented range.

For a step word \(u\) of length \(p\), put \(Z_p[u,v]\) equal to the coefficient of the normal word \(v\) in its reduction in §2. This is the transpose of the normal form map in the usual column convention. Its normal rows form the identity. Its columns are a basis of the chain space at one start since they annihilate all forbidden rows and have the correct dimension. Let \(J_p\) select those normal rows and let \(G_p=Z_p^T Z_p\). For \(p=0\) take the one empty step word.

For \(\zeta^n=1\), use the normalized sum over starts \(x\) with coefficients \(n^{-1/2}\zeta^{-x}\). On words of length \(p\ge1\) define
\[
 D_p(\zeta)[s_1\cdots s_p]
 =\zeta^{s_1}[s_2\cdots s_p]+(-1)^p[s_1\cdots s_{p-1}]
 +\sum_{\substack{1\le i<p\\ u_i\in[d]}}(-1)^i
 [s_1\cdots s_{i-1},u_i,s_{i+2}\cdots s_p],
 \quad u_i=(s_i+s_{i+1})\bmod n.
\]
Set \(M_p(\zeta)=J_{p-1}D_p(\zeta)Z_p\), \(M_0=0\), and use the adjoint in (2) with these block Grams.

**Theorem 3.1.** For every \(1\le d<n\), the full characteristic polynomial in degree \(p\) is
\[
 \prod_{\zeta^n=1}\det\!\left(XI_{h_p}-
 M_{p+1}(\zeta)M_{p+1}(\zeta)^\dagger-
 M_p(\zeta)^\dagger M_p(\zeta)\right),\qquad h_p=a_p/n.               \tag{7}
\]
All entries are specified by integer word reduction and arithmetic in roots of unity. In degree zero the roots are
\[
 \lambda_{n,d}(k)=\sum_{s=1}^d\bigl(2-2\cos(2\pi ks/n)\bigr),
 \qquad 0\le k<n.
\]
For \(d=1,\ n\ge3\), the same list occurs in degree one and every higher spectrum is empty. In particular this computes the directed \((q+1)\)-cycle.

**Proof.** Only the initial face changes the start. Its translation accounts for \(\zeta^{s_1}\). Normal-row restriction recovers coordinates on the image of \(Z_{p-1}\). Fourier orthogonality is compatible with the induced Grams. This proves (7), and the degree-zero block is the squared norm of the row \((\zeta^s-1)_s\). In the oriented range translation is homotopic to the identity by the forward-one prism, so only \(\zeta=1\) supports homology. In each block \(\operatorname{rank}M_1={\bf1}_{\zeta\ne1}\) and \(\operatorname{rank}M_p=(d-1)^{p-1}\) for \(p\ge2\) by (5) and rank-nullity. \(\square\)

**An explicit check in all degrees.** For \(d=2,\ n>4\), put
\[
 \sigma_1=|\zeta-1|^2+|\zeta^2-1|^2,\qquad
 \sigma_p=(|\zeta+(-1)^p|^2+p-1)
          (1+|\zeta-(-1)^p|^2/p)\quad(p\ge2).
\]
The block spectrum is \(\{\sigma_1\}\) at zero and \(\{\sigma_p,\sigma_{p+1}\}\) at \(p\ge1\), including the zero at \(\zeta=1,p=1\). Indeed take \(A_p\) the all-ones step word and \(B_p\) the alternating sum of the \(p\) words with one 2, starting with positive sign at position one. They solve the sum-zero equations and have Gram \(\operatorname{diag}(1,p)\). For \(p\ge2\),
\[
 \partial A_p=(\zeta+(-1)^p)A_{p-1}-B_{p-1},\qquad
 \partial B_p=(\zeta-(-1)^p)\partial A_p.
\]
For the second equality the image has rank one, and the first and last faces give coefficient \(-\zeta+(-1)^p\) on \(B_{p-1}\). Computing the squared singular value in these metrics gives the formula.

### 3.2. Which twists are honest differentials?

Assign unit transports \(u_{xy}\) to arcs. Multiply only the first face by \(u_{v_0v_1}\). A sufficient flatness rule is that products \(u_{xy}u_{yz}\) agree for all two-paths with the same endpoints and equal \(u_{xz}\) when the shortcut exists. On oriented graphs \(\Omega\) is unchanged, since no first face is forbidden. In the boundary square all terms except the first two face positions cancel as usual. On a shortcut the remaining difference is zero by flatness, and on a missing jump a common product multiplies a sum-zero fiber. Equivalently extend the first-face rule arbitrarily to missing arcs and perform this calculation on the ambient words. Thus the result lies in \(\Omega\) and squares to zero. A uniform transport on every arc need not obey this rule when shortcuts exist.

On \(I(n,d)\), \(n>2d\), take \(u_{x,x+s}=\tau^s\), \(|\tau|=1\). Formula (7) holds with \(\zeta\) replaced throughout the blocks by \(\tau\zeta\). The twisted complex is acyclic exactly when \(\tau^n\ne1\). Indeed replace \(T^n-1\) in §2 over \(\mathbb C\) by \(T^n-\tau^n\). The quotient decomposes into the distinct translation eigenvalues \(\tau\zeta\), with exactly these differential matrices. On lift homology the multiplier is \(1-\tau^n\). This proves the claim, and (3) gives the full truncated Euler correction even in the twisted acyclic case. A positive change of metric alone preserves Betti numbers.

## 4. An orthogonal substitution theorem

Let \(X=G[H_i:i\in V(G)]\). The nonempty fibers are disjoint. Keep each internal graph and put all arcs from fiber \(i\) to fiber \(j\) when \(i\to j\) in \(G\). Assume \(G\) and the fibers are oriented. A closed walk either stays inside a fiber or projects, after compressing consecutive equal indices, to a positive closed base walk of no greater length. Conversely base cycles lift. Thus \(g(X)=\min(g(G),\min_i g(H_i))\).

Grade chains temporarily by **vertex count**, so a \(p\)-chain has degree \(p+1\). Write \(\widehat\Omega\) for this grading with the original differential. A run is a maximal consecutive word in one fiber. Let \(h_i=|H_i|\) and
\[
 u_i=h_i^{-1}\sum_{x\in H_i}[x],\qquad
 R_i(r)=
 \begin{cases}
 \ker(\epsilon:\Omega_0(H_i)\to\mathbb Q),&r=1,\\
 \Omega_{r-1}(H_i),&r\ge2,\\
 0,&r=0,
 \end{cases}
\]
where \(\epsilon\) sums coefficients. The differential of \(R_i\) stops at degree one. A singleton run splits orthogonally into the neutral line \(\mathbb Q u_i\) and \(R_i(1)\). Call any run in \(R_i\) marked. The word of marks records their base indices in order, including repetitions.

### 4.1. The intervening complexes

For fixed anchors \(i,j\), take all words \(v_1\cdots v_r\) such that \(i,v_1,\ldots,v_r,j\) is a base walk. Allow the empty word precisely if \(i\to j\). Delete **only** the \(r\) free letters, starting with sign \(+\), using the ordinary alternating deletion on the surrounding word space. Take the kernel of forbidden-face rows as in §1. This defines \(K_{ij}(r)\). Dropping the left anchor defines \(P_j\) and dropping the right defines \(S_i\), both with an allowed empty word. In particular deletion from one free letter to the empty word is an augmentation when the latter is allowed. Each free word has squared norm
\[
                         \prod_{a=1}^r h_{v_a}^{-1}.                    \tag{8}
\]
The same boundary-square argument gives a chain complex in each case. All data use only the base and the fiber sizes. The anchors do not contribute to the degree or the metric.

**Theorem 4.1 (substitution).** There is an isometric chain isomorphism
\[
\begin{aligned}
 \widehat\Omega(X)\ \simeq\ &
 \widehat\Omega(G;\text{metric (8)})\\
 &{}\oplus
 \bigoplus_{s\ge1}\ \bigoplus_{i_1,\ldots,i_s}
 P_{i_1}\otimes R_{i_1}\otimes K_{i_1i_2}\otimes R_{i_2}
 \otimes\cdots\otimes K_{i_{s-1}i_s}\otimes R_{i_s}\otimes S_{i_s}.
\end{aligned}\tag{9}
\]
For one mark use just \(P_i\otimes R_i\otimes S_i\). The sum is finite in each degree. For **homology** replace every factor by its homology with the same grading. For **spectra**, fix each tuple of factor degrees adding to \(p+1\), take all sums of one eigenvalue from each factor in those degrees with product multiplicity, and take multiset union over tuples and summands. Include the unmarked spectrum in degree \(p\) of \(G\) with the indicated metric.

**Proof.** Concatenate the runs, inserting the vectors \(u_i\) at neutral positions. Before imposing forbidden rows this is an orthogonal expansion of allowed chains, by uniqueness of the run decomposition and orthogonality in each singleton. There are two kinds of forbidden regular face.

1. An illegal edge inside a surviving fiber run can arise only by deleting inside that run. Deleting an entire intervening singleton to join two copies of the same base vertex would require opposite arcs in \(G\). The internal constraints therefore impose the fiber \(\Omega\) equations independently on every run. An endpoint deletion from a longer run keeps the neighbouring base transition legal.
2. An illegal transition between distinct fibers can arise only by erasing a singleton run. This acts by augmentation on its fiber. It vanishes on a marked singleton and equals one on \(u_i\). In the resulting row expand the surviving singleton positions in the same orthogonal splitting. The surviving marks are fixed, and the unique bad transition identifies the gap in which the deletion occurred, possibly a gap with no free letters left. All possible insertions in that row are exactly the forbidden-face equation of that gap. No coefficient from a different surviving mark word or a different gap can cancel it.

Taking the intersection of the resulting kernels gives their tensor product with the other factors unchanged. This follows by choosing complements to each kernel over the field. The zero-mark case imposes exactly the ordinary base equations. For legal faces an internal differential remains in the marked complex, including the map to the augmentation kernel from two vertices. A deleted neutral singleton leaves its neighbouring runs separate because the base has no opposite arcs. Each sign is the internal deletion sign multiplied by \((-1)\) to the total vertex count of earlier factors. This is the tensor differential. An unmarked path consisting of a single vertex has zero boundary by convention. Norms multiply by (8), proving the isometry.

On a tensor product the cross terms in \(dd^*+d^*d\) cancel by the same signs. The operator is the sum of the separate factor Laplacians. Tensor eigenbases give the spectral assertion, and positivity makes its zero space the tensor product of the zero spaces. This proves the homology formula as well. \(\square\)

For explicit scalar formulas let \(f_C(z)=\sum_r\dim C(r)z^r\) in the displayed grading. Write \(P,S\) as the row and column of outer series, \(R\) as the diagonal matrix of fiber series, and \(K=(f_{K_{ij}})\). Then
\[
 zF_X=zF_G+P R(I-KR)^{-1}S,\qquad
 \chi_{\le k}(X)=[z^k]\frac{F_X(-z)}{1-z}.                            \tag{10}
\]
The same expression with homology dimensions everywhere gives the Betti series. \(R\) has zero constant term. Thus every coefficient is computed by a finite formula even on a cyclic base. Equations (2), (8) and (9) give spectrum polynomials without assembling the large substituted graph. For independent blowups \(R_i\) has just \(h_i-1\) zero modes in degree one.

**Checks on the scope.** For a transitive tournament on \(1<\cdots<m\), each gap is the augmented simplex on the strictly intervening vertices, or zero for impossible orders. An augmented simplex on a nonempty set contracts by adjoining its first vertex. Thus only the complete mark word \(1,\ldots,m\) contributes reduced homology, with ordinary reduced Betti polynomial \(z^{m-1}\prod_i\widetilde F^{\,H}_{H_i}(z)\), where \(\widetilde F^{\,H}\) counts reduced homology in edge degrees. This recovers the [GLMY join rule](https://www.math.uni-bielefeld.de/~grigor/dnoterev.pdf). Three independent pairs as fibers give a DAG with \(b_2=1\). In general the intervening complexes cannot be discarded.

## 5. Interval bases and tight cycle modules

**Theorem 5.1.** For \(G=I(n,t)\), \(n>2t\), and arbitrary nonempty oriented fibers, the base inclusion by neutral vectors induces an isomorphism on homology. For a common fiber \(H\),
\[
 F_{G[H]}=\frac{n(1+z)F_H}{1+z-tzF_H}.                               \tag{11}
\]

**Proof.** Lift \(P_i\) uniquely to increasing walks ending at \(0\) in \(\mathbb Z\), with steps in \([t]\). Forbidden rows lift faithfully because a merged jump is at most \(2t<n\). For the lifted free prefix append \(-1\) just before the anchor with sign \((-1)^r\), sending repetitions to zero. This is the usual augmented simplex contraction on negative letters. For allowed prefixes it preserves allowance, since the previous last step to zero is shortened by one, or was already one. The identity \(dH+Hd=1\) on the ambient normalized words shows it carries invariant chains to invariant chains. The empty prefix maps to the one-letter prefix \(-1\). For \(S_i\) prepend \(1\) after the anchor with positive sign. Hence every marked summand is contractible.

Put \(A=F_G/n=(1+z)/(1-(t-1)z)\). Each outer series equals \(A\) by fixing the last or first vertex of the base chains. The interior series have row sum \((A-1)/z\) by fixing the starting vertex of an \((r+1)\)-path and summing over its last vertex. These identifications use only forbidden **interior** faces. More precisely, \(\dim K_{ij}(r)\) counts normal step words of length \(r+1\) with sum \(j-i\bmod n\), since the word reductions preserve total sum. Each mark has series \(R=z(F_H-1)\), removing just the neutral line. Therefore
\[
 zF_{G[H]}=nzA+\frac{nA^2R}{1-(A-1)R/z}.
\]
Substitution of \(A\) gives (11). \(\square\)

For a common interval fiber of order \(h>2e\) and degree \(e\), including \(e=0\) for an independent set, put \(N=nh\) and \(D=th+e\). Then
\[
 F_{G[H]}=\frac{N(1+z)}{1-(D-1)z},\quad
 b=(1,1,0,\ldots),\quad \chi_{\le k}=N(1-D)^k.                       \tag{12}
\]
For \(n=qt+1,\ h=q+1,\ e=1\), one has \(N=qD+1\). The single interval \(I(N,D)\) has exactly the same data.

### Spectra of the modules

For \(I(n,t)[C_h]\) the unmarked summand contributes \(h\) times the spectrum (7) of \(I(n,t)\), since its degree-\(p\) metric is scaled by \(h^{-(p+1)}\). Each mark contributes
\[
 r=1:\ \lambda_{h,1}(k),\quad 1\le k<h,\qquad
 r=2:\ \lambda_{h,1}(k),\quad 0\le k<h.
\]
For a gap of \(r\) letters use the normal basis of §2 on \(r\) steps for an outer gap and \(r+1\) steps of the prescribed residue for an inner gap. Form the alternating deletion matrix on the **free vertices only**, projecting onto normal coordinates as in (7), with Gram \(h^{-r}Z^T Z\). This specifies every gap polynomial by (2) and hence every eigenvalue by (9), for arbitrary \(p,q,t\). In degree zero this simplifies to
\[
 \{h\lambda_{n,t}(k):0\le k<n\}
 \ \sqcup\ n\cdot\{2th+\lambda_{h,1}(k):1\le k<h\},                 \tag{13}
\]
where \(n\cdot\) repeats a multiset. Indeed on each fiber's zero-sum subspace the cross-fiber adjacency vanishes and the external diagonal degree is \(2th\).

When \(t=1\) the inner gaps survive only in degree zero between successors. Each outer gap has degrees \(0,1\), differential of coefficient one and Laplacian \(h\) in both. Thus in addition to the unmarked contribution, take \(n\) choices of starting index, any \(s\ge1\) consecutive marks, degrees \(r_j\in\{1,2\}\), and \(a,b\in\{0,1\}\) with \(a+b+\sum r_j=p+1\). Include
\[
                    2h+\sum_{j=1}^s\lambda_{h,1}(k_j)
\]
once per choice with the mark ranges above. For example \(L_1\) on \(C_3[C_3]\) has eigenvalues \(0,6,9,12\) with multiplicities \(1,3,20,12\).

## 6. A weighted CH theorem from the loss of endpoints

For a probability \(w\), set
\[
 y_x=w(O(x)),\quad B_x=w(\{z:1\le\operatorname{dist}(x,z)\le2\}),\quad
 \ell_x(w)=\sum_z w_z b_{xz}^{(2)}.
\]
This last quantity is the trace of endpoint multiplication by \(w_z\) on the source-\(x\) part of \(\Omega_2\). It measures exactly the mass lost in passing from two-step walks to *new* endpoints. Equation (4) gives
\[
                  B_x=y_x+\sum_{x\to y} y_y-\ell_x(w).               \tag{14}
\]

**Theorem 6.1 (weighted endpoint bound).** Let \(g(D)>q\ge2\). If
\[
                    r_x-q\ell_x(w)\ \ge 2\quad\text{for all }x,       \tag{15}
\]
then (1) holds. In particular \(\Omega_2=0\) and \(d\ge2\) imply weighted CH for every law. For the unweighted conclusion with \(\Omega_2=0\) even the degree restriction can be dropped. A sink suffices at degree zero, and a sinkless finite graph has a cycle, so \(n\ge q+1\) at degree one.

The proof uses a weighted expansion estimate. Its use of a minimal induced subgraph concerns only a density inequality on the square graph. It does not assume CH on a smaller graph or cutoff.

**Lemma 6.2.** Let \(F\) be loopless with \(g(F)>h\ge2\). For \(0<\alpha<1\), if
\[
            (1-\alpha)^{\lfloor h/2\rfloor}
           +(1-\alpha)^{\lceil h/2\rceil}\le1,                       \tag{16}
\]
then for any probability \(w\) some vertex satisfies \(w(O_F(x))\le\alpha(1-w_x)\).

**Proof.** Suppose all rows strictly exceed this bound. Restrict to the support, then take an induced subgraph of minimum order retaining strictness with its weights renormalized. Continue to write \(w\) for the normalized law. Every nonempty proper set \(U\) has some \(u\in U\) with
\[
 w(O_F(u)\cap U)\le\alpha(w(U)-w_u).
\]
Thus \(w(O_F(u)\setminus U)>\alpha(1-w(U))\). For fixed \(x\), let \(U_i(x)\) consist of endpoints reached in one to \(i\) steps. They exclude \(x\) through \(h\). The first set is nonempty and has mass \(>\alpha(1-w_x)\). Applying the preceding inequality to \(U_i(x)\) and using \(O_F(u)\subseteq U_{i+1}(x)\) gives by induction
\[
 w(U_i(x))>(1-w_x)(1-(1-\alpha)^i),\qquad 1\le i\le h.
\]
Take \(a=\lfloor h/2\rfloor,\ b=h-a\). An ordered pair with \(y\in U_a(x)\) cannot have \(x\in U_b(y)\). Summing the two estimates against \(w_x\), with pairs reversed in the second sum, gives a strict lower bound of at least \(1-\sum w_x^2\) by (16), whereas disjointness gives at most that quantity. \(\square\)

**Proof of Theorem 6.1.** Under strict failure of (1), \(qy_x>1-w_x\). Using (14) and (15) gives
\[
 q B_x>r_x+(q-1)y_x-q\ell_x(w)
           \ \ge\ 2+(q-1)y_x,\qquad
 B_x>\alpha(1-w_x),\quad \alpha=\frac{3q-1}{q^2}.                    \tag{17}
\]
Let \(F\) have precisely the distance-one and distance-two arcs, and \(h=\lfloor q/2\rfloor\). A cycle in \(F\) of length at most \(h\) lifts to a positive closed walk of length at most \(q\), impossible.

When \(h=1\), the weighted sum of \(B_x+(q-2)y_x\) against \(w_x\) is at most \(1-\sum w_x^2\). This follows by pairing the distance-at-most-two relation with the reversed distance-at-most-\((q-2)\) relation, empty at radius zero. But (17) gives
\[
 q(B_x+(q-2)y_x)>2+(2q-3)y_x\ge q(1-w_x)
\]
using \(qy_x>1-w_x\) and \(2\le q<4\). This is a contradiction.

When \(h\ge2\), put \(t=\alpha/(2-\alpha)\). Then
\[
 ht\ge\frac{3q-1}{4q-2}>\frac34,\qquad
 1-\alpha=\frac{1-t}{1+t}\le e^{-2t}<e^{-3/(2h)}.
\]
Substituting this last exponential bound into both terms, the power sum in (16) is bounded by \(2e^{-3/4}\) for even \(h\), and by \(2e^{-3/4}\cosh(3/(4h))\) for odd \(h\). In the odd case \(h\ge3\), so the power series estimate \(\cosh u\le e^{u^2/2}\) bounds the latter by \(2e^{-23/32}<1\). The last inequality follows from the cubic Taylor lower bound for \(e^{23/32}\). Lemma 6.2 contradicts (17). \(\square\)

### 6.1. A Betti obstruction and a coarser global test

Let \(b_x^{(2)}=\sum_z b_{xz}^{(2)}\). The map \(\partial_2\) is injective on chains starting at a fixed \(x\). Project its image to arcs whose tail is different from \(x\). The coefficient on \(y\to z\) recovers exactly the coefficient of \([x,y,z]\). Therefore
\[
 \max_x b_x^{(2)}\le\rho_2=m-n+b_0-b_1\le a_2.
\]
Taking uniform weights gives the chain of sufficient conditions
\[
 q a_2\le n(d-2)\quad\Longrightarrow\quad
 q(m-n+b_0-b_1)\le n(d-2)\quad\Longrightarrow\quad
 q b_x^{(2)}\le n(r_x-2)\ \ (\forall x)
 \quad\Longrightarrow\quad n\ge qd+1.                              \tag{18}
\]
Equivalently, a violation must have a source with a large degree-two space and a sufficiently large boundary rank. This is a case where **large** first Betti number at fixed \(n,m,b_0\) helps. The bound has a genuine limitation. On a tight interval, \(b_x^{(2)}=d(d-1)\), and \(qd(d-1)>(qd+1)(d-2)\). The endpoint test misses this equality family.

## 7. The harmonic cone and a spectral sufficient condition

The local test above penalizes every duplicated endpoint. A closed arc cochain can instead measure additivity along paths. We now distinguish the ordinary GLMY closure equations from additional relations needed by a greedy walk.

Use the real Euclidean arc space. Form a two-dimensional chain complex with the usual vertices, arcs and incidence. In degree two take the orthogonal direct sum of \(\Omega_2\) with a free Euclidean space having one orthonormal generator for each path \(P=(x_0,\ldots,x_j)\), \(3\le j\le q\), with shortcut \(x_0\to x_j\). Map these by
\[
 c_P=\sum_{i=0}^{j-1}[x_i,x_{i+1}]-[x_0,x_j].
\]
Write \(B\) for this boundary, using \(\partial_2\) on the first summand. Telescoping gives \(\partial_1B=0\). Equivalently one can retain higher GLMY chains by mapping \(\partial_3\) to the first summand. The ordinary GLMY part already includes all length-two shortcuts and equalities of two-step sums over diamonds. Write \(U=BB^*\), \(P_B\) for the orthogonal projection onto \(\operatorname{im}B\), and \({\bf1}\) for the constant arc vector.

**Theorem 7.1.** Each of the following conditions suffices for weighted CH on any \(q\)-free graph, for every nonnegative \(w\).

1. There is a strictly positive arc cochain \(\alpha\) with \(B^*\alpha=0\).
2. \(\|P_B{\bf1}\|^2<q+1\).
3. \(U\ne0\) and, writing \(\lambda^+(U)\) for its smallest positive eigenvalue,
\[
 \#\{\text{two-paths with shortcut}\}+
 \sum_{j=3}^q(j-1)^2\,\#\{j\text{-paths with shortcut}\}
                     < (q+1)\lambda^+(U).                            \tag{19}
\]

Condition 3 implies 2, which implies 1. If \(U=0\), condition 2 is automatic.

**Proof of 1.** If there is a sink take that row. Otherwise choose \(x_0\) of maximum vertex weight. Follow an outgoing arc maximizing \(\alpha\) at each step to obtain \(x_0,\ldots,x_q\). The \(q\) sets \(O(x_i)\), \(0\le i<q\), are disjoint. Indeed a common head of \(x_i,x_j\) for \(i<j\) supplies a shortcut for the path following the chosen walk from \(x_i\) to \(x_j\) and then going to that head. Its length is between two and \(q\). Closure makes the shortcut value strictly larger than the first arc by positivity, contradicting maximality. None of the sets contains \(x_0\) by girth. Consequently
\[
 \sum_{i=0}^{q-1}\bigl(w_{x_i}+q\,w(O(x_i))\bigr)
 \le q w_{x_0}+q(W-w_{x_0})=qW.
\]
At least one row works. This explains both the extra length-\(q\) relations and the choice of the initial vertex. The earlier [repository shortcut argument, §6](../dag_turn9_datg.md) uses relations through \(q-1\) and an incoming row for its ordinary bound.

**Proof of 2 and 3.** A subspace \(\operatorname{im}B\) contains no nonzero nonnegative vector exactly when its orthogonal complement contains a strictly positive vector. Indeed separate it from the compact probability simplex, or project the simplex onto the orthogonal complement and take the point nearest zero. The edgeless case is immediate. A nonzero \(z\ge0\) in the image is a circulation. Repeatedly subtract the smallest flow on a directed cycle of positive support to write \(z=\sum_C a_C{\bf1}_C\), \(a_C>0\). Every such simple cycle has length at least \(q+1\). Hence
\[
 \|z\|_2\le\sum_C a_C\sqrt{|C|}
 \le\frac{\sum_C a_C|C|}{\sqrt{q+1}}
 =\frac{\langle P_B{\bf1},z\rangle}{\sqrt{q+1}}.
\]
Cauchy–Schwarz contradicts 2. Finally \(\lambda^+(U)\|P_B{\bf1}\|^2\le\langle{\bf1},U{\bf1}\rangle\). The right side is precisely the left side of (19). On the GLMY part the shortcut elementary triples are orthonormal, and every sum-zero middle fiber pairs to zero. The extra generators contribute \((j-1)^2\) each. \(\square\)

### 7.1. When the ordinary Hodge operator suffices

Each \(c_P\) is a cycle. It lies in \(\operatorname{im}\partial_2\) exactly when it pairs to zero with every element of \(\ker L_1\). If these finitely many pairings vanish, condition 2 uses the ordinary upper projection alone. One may then use only the two-path count in (19) and the positive gap of \(\partial_2\partial_2^*\), or the possibly smaller positive gap of \(L_1\) when the upper operator is nonzero. This is a sufficient condition in the original spectrum **with** its harmonic pairing test. A positive closed representative can include a gradient, since every closed cochain is \(h+\partial_1^*f\) for harmonic \(h\).

One intrinsic source of such a representative is an ordinary closed cochain with integral periods on integral incidence cycles and \(0<\alpha_e<1/q\). The difference along a path and a shortcut is an integer by the period condition. Both values lie strictly between zero and one for paths through length \(q\), so they agree. Equivalently integrate the field modulo one along a spanning forest to obtain phases with these small positive increments.

On \(I(n,d)\) with \(n>qd\), the field \(\alpha(x,x+s)=s/n\) is closed, has integral periods by telescoping modulo \(n\), and is harmonic since the in- and out-sums coincide. It certifies (1). In fact the harmonic line is spanned by the step vector and the constant field is divergence-free. Thus
\[
 \|P_B{\bf1}\|^2=n\left(d-\frac{(\sum_{s=1}^d s)^2}{\sum_{s=1}^d s^2}\right)
                 =\frac{nd(d-1)}{4d+2}.
\]
The projection threshold can fail even when the positive field exists.

### 7.2. An obstruction to positive forms that survives at equality

In a fiber with an external successor, choose a vertex \(y\) in that successor. For any internal directed cycle \(Z\), cone each arc \(x_i\to x_{i+1}\) to \(y\). The transitive triples satisfy
\[
                 \partial_2\sum_i[x_i,x_{i+1},y]=Z.
\]
The extra arcs telescope. Hence no ordinary closed cochain is strictly positive there. In the tight cycle modules all internal cycles are disjoint, so projecting \({\bf1}\) onto just their span already has squared norm \(N\). The spectral and positive-cochain tests genuinely miss these examples.

Weighted CH nevertheless composes under substitution. Apply (1) on the base to fiber masses \(W_i\), then inside the selected fiber \(i\) to find \(x\) with \(w_x+q w(O_{H_i}(x))\le W_i\). Add \(q\sum_{i\to j}W_j\). This proves (1) for the substitution, including arbitrary iterates of the interval examples. Conversely, universal ordinary CH at a fixed \(q\) implies universal weighted CH. If all rows failed strictly, approximate by positive rational weights \(m_i/M\), scaling the integers so that \(m_i+q\sum_{i\to j}m_j>M+q\). Substitute intervals \(I(m_i,\lfloor(m_i-1)/q\rfloor)\), allowing zero degree. The resulting order is \(M\) and \(q\) times each outdegree is at least \(m_i-q+q\sum_{i\to j}m_j>M\), a contradiction. This equivalence concerns the universal claims, not each individual graph.

## 8. What the unlabelled invariants forget

The [repository ledger, D38](../LEADS_LEDGER.md) and its [degree-two screen](../carbon_wave9_new_primitives/report.md) record a low-degree collision. The following separations specify the information lost in all degrees.

**Why the general high-girth formulas use incidences.** Put \(a=qd+1\). Compare three disjoint copies of \(I(a,d)\) with \(I(a,d)\sqcup I(2a,d)\). Both are \(d\)-regular of order \(3a\) and girth \(q+1\). They have exactly the same \(F\) by (5), yet their first two Betti numbers are respectively \((3,3)\) and \((2,2)\), by additivity on components. Even knowing all dimensions along with order, degree and girth does not specify the Betti numbers or the Hodge spectra.

**Betti numbers and girth.** For every \(q\ge3\), \(I(qd,d)\) and \(I(qd+1,d)\) have identical Betti sequences by (5). The first graph has girth \(q\), the second \(q+1\). The first is outside the hypothesis of CH. Even fixing order and all dimensions, compare \(C_{q+1}\sqcup C_{q+1}\) with \(C_q\sqcup C_{q+2}\). Both have \(a_0=a_1=2q+2\), \(b_0=b_1=2\) and all higher groups zero. Their girths differ.

**All dimensions versus positive spectra.** In (12) the two tight graphs have identical \(a_p,b_p,\rho_p\) in every degree. For \(q\ge3\) they are distinguished by \(\operatorname{tr}L_0^3\). Both underlying graphs are \(2D\)-regular, and every triangle is transitive, counted once at its source. The single interval has a complete out-neighbourhood at each source. In the module, each of the \(t\) full external blocks contributes \(h\) edges instead of \(\binom h2\), and all other pairs are adjacent. Thus
\[
 \operatorname{tr}L_0^3(\text{module})-\operatorname{tr}L_0^3(\text{interval})
                   =3Nth(h-3)>0,
\]
since the trace of the cube of undirected adjacency is six times the triangle count. For \(q=2\) both underlying graphs are complete.

**Theorem 8.1 (even the full Hodge spectrum can forget the minimum).** For every \(q\ge2\) there are strongly connected \(q\)-free digraphs of the same order having isometrically isomorphic real GLMY complexes in all degrees, with different positive minimum outdegrees. For every \(q\ge3\) one can arrange that one is tight and the other has slack \(q\).

**Proof.** Use \(G=I(qt+1,t)\), \(t\ge1\), and \(h=\max(4,q+1)\). Compare \(G[C_h]\) and \(G[H']\), where \(H'\) reverses one arc of the directed \(h\)-cycle. Both fibers have \(\Omega_{\ge2}=0\). For \(h=4\) the two source-to-sink routes in \(H'\) have lengths one and three, so there is no diamond. On vertices use the identity and on arcs negate the reversed basis element, fixing the others. This is an isometric chain isomorphism preserving augmentation and the neutral vector. By (9) it extends across every summand. Strong connectivity follows from the complete transitions along the strongly connected base, including a trip around the base to move within a fiber. The girth assertion follows from §4. The minima are \(th+1\) and \(th\). For \(h=q+1\) the order is \(q(th+1)+1\). \(\square\)

The sign change loses the positive cone of the distinguished arc basis. It explains why a condition such as §7 can see information absent from eigenvalue lists. Even girth can be lost by full spectra outside the promised domain. For \(q\ge4\) the same fiber reversal with \(h=q\) changes whether the substitution is \(q\)-free. There is **no** example here of a \(q\)-free violation. No collision between two graphs satisfying CH disproves a universal sufficient condition on the promised domain. Conversely, knowing \(a_0=n\) and being separately given \(d\) already permits the numerical comparison. The substantive question is which constraints force that comparison.

## 9. A filtered complex of returns

The [reachability complex of Hepworth and Roff](https://arxiv.org/abs/2312.01378) and its [length filtration](https://arxiv.org/abs/2404.06689) retain distances. [Asao](https://arxiv.org/abs/2201.08047) relates magnitude and path homology, and [Kaneta and Yoshinaga](https://arxiv.org/abs/1803.04247) use order complexes of metric intervals. We give a rooted construction with the two occurrences of a base point held fixed. In particular the empty interior is excluded. Ordinary distance from the root to itself would give zero and lose the first positive return. The construction and calculations below are self-contained. No priority claim for the general idea of filtered path spaces is needed.

### 9.1. The relation to the GLMY differential

First allow all regular words of finite total directed distance with no fixed root, filtered by that total. On the associated graded piece of length \(p\), the degree-\(p\) words are exactly the walks of \(p\) arcs. There are no words of degree \(p+1\) at that length. In the length-preserving boundary the two end faces disappear. An internal face survives exactly when the merged jump has distance two. Thus its matrix is \(R_p\) up to row signs, and the top homology of this graded piece is \(\Omega_p\). For a chain in that kernel the remaining boundary has length \(p-1\) and is precisely the GLMY differential. This is the diagonal calculation behind the magnitude–path comparison. The rooted construction below keeps the two endpoints and discards the zero-length return instead.

### 9.2. First nonempty level and the return order

Fix \(x\in V\) and write \(\delta\) for directed distance, infinite if unreachable. For integer \(L\) let \(\mathcal R_x(L)_p\), \(p\ge0\), be the free space on regular words \(v_0,\ldots,v_p\) from \(V\setminus\{x\}\) with
\[
 \delta(x,v_0)+\sum_{i=0}^{p-1}\delta(v_i,v_{i+1})+\delta(v_p,x)\le L.
                                                                    \tag{20}
\]
Use the normalized alternating deletion of these interior letters and zero differential on a single letter. The triangle inequality and the degenerate-word cancellation make this a filtered chain complex. There are no generators for \(p>L-2\). One variant splits the root into an outgoing copy and an incoming copy and measures interior distances avoiding the root. That variant records **first-hit** returns. We use (20), which agrees with it at the first nonempty level and allows shortest segments through the root at later levels.

Let \(g_x\) be the length of a shortest positive closed walk through \(x\), infinite if none. Then
\[
 g_x=\min_{v\ne x}\bigl(\delta(x,v)+\delta(v,x)\bigr)
     =\min\{L:H_0(\mathcal R_x(L))\ne0\},\qquad
 D\text{ is }q\text{-free}\ \Longleftrightarrow\
 \bigoplus_x H_0(\mathcal R_x(q))=0.                                 \tag{21}
\]
The first equality follows by splitting and concatenating walks. For the second, every nonempty level has a vertex and its augmentation annihilates all boundaries. The minimum of an empty set is infinite. Thus the degree-zero Hodge kernel detects this exclusion exactly. At the level of mere existence (21) is a distance test. The additional topology appears in how the alternatives fit together.

Suppose \(g_x=g<\infty\). At level \(g\), expanding a generator by shortest segments gives a shortest return. It is simple away from the two occurrences of \(x\), since any other repetition could be removed. All segments in a shortest return are geodesic when they do not form the entire return. In particular a vertex has a unique rank \(j=\delta(x,v)\) on all shortest returns containing it. Define
\[
 V_j(x)=\{v:\delta(x,v)=j,\ \delta(v,x)=g-j\},\quad 1\le j<g,
\]
and put \(u\prec v\) when \(j(u)<j(v)\) and \(\delta(u,v)=j(v)-j(u)\). The triangle inequality gives transitivity. A chain of comparable vertices expands to a shortest return by concatenation, and every subword of a shortest return gives such a chain. Thus \(\mathcal R_x(g)\) is the simplicial chain complex of this order complex. It is pure of dimension \(g-2\), and its facets are exactly the rooted shortest cycles.

### 9.3. A CH test in top return homology

Assume \(g_x=q+1\), put \(l_j=|V_j(x)|\), and let \(d\ge2\). Then
\[
 \beta_{q-1}(\mathcal R_x(q+1))\le\prod_{j=1}^q(l_j-1).
\]
Indeed the order complex embeds in the join of the \(q\) discrete rank sets. There are no chains one degree higher, so inclusion is injective on top homology. In the full join a top cycle is an array whose sum in each coordinate direction is zero. This is the tensor product of the \(q\) augmentation kernels by splitting each coordinate, proving the product formula. If \(n\le qd\), the nonnegative integers \(l_j-1\) sum to at most \(q(d-1)-1\). Balancing any two entries differing by at least two increases their pair product and cannot decrease the full product. Hence
\[
 \boxed{\quad\beta_{q-1}(\mathcal R_x(q+1))>(d-2)(d-1)^{q-1}
                    \quad\Longrightarrow\quad n\ge qd+1.\quad}       \tag{22}
\]
For the blowup of a \((q+1)\)-cycle by independent sets of size \(d\), all \(q\) rank sets have size \(d\) and all choices are compatible. The Betti number is \((d-1)^q\), so the criterion is attained on a nontrivial family. It is not necessary, as the computations below show. If no root has a return of length \(q+1\), the test supplies no information.

### 9.4. Exact first-return homology of intervals and their substitutions

Consider \(I(n,t)\), \(n>2t\), let \(g=\lceil n/t\rceil,\ k=g-1,\ c=gt-n+1\), so \(1\le c\le t\). Allow each **external** intermediate vertex of a shortest base return to have \(h\) distinguishable copies. In the single interval \(h=1\). In a uniform substitution these are the choices in each intermediate fiber when shortest returns use only external arcs.

**Theorem 9.1.** The external complex \(K(k,c,h)\) has face numbers and reduced homology
\[
 \begin{aligned}
 f_{a-1}&=\binom ka\binom{c+a-1}{a}h^a,\qquad 1\le a\le k,\\
 \widetilde\beta_i&=0\quad(i\ne k-1),\\
 \widetilde\beta_{k-1}
 &=\sum_{j=0}^k\binom kj\binom{c-1}{j}h^j(h-1)^{k-j}.
\end{aligned}\tag{23}
\]
Use the usual zero convention for binomial coefficients outside their range.

**Proof.** A shortest return has total increment \(n\), since \(gt<n+t<2n\). Write its increments as \(t-a_i\). The deficits are nonnegative and sum to \(c-1<t\). At rank \(j\) the lifted position is \(jt-s_j\) with \(s_j=a_1+\cdots+a_j\). Every sequence
\[
                   0\le s_1\le\cdots\le s_k\le c-1
\]
occurs, since differences give the deficits and the last deficit completes their sum. The rank intervals of positions are disjoint. Colors \(b_j\in\{0,\ldots,h-1\}\) at these positions are arbitrary. A face specifies ranks, a weakly increasing subsequence and colors. Every such subsequence extends. This counts the faces.

Order the facets lexicographically by their successive pairs \((s_j,b_j)\), comparing \(s_j\) first, and set \(s_0=0\). The minimal face of a facet that was absent from earlier facets is the set of ranks
\[
               J=\{j:s_j>s_{j-1}\ \text{or}\ b_j>0\}.
\]
Indeed if a face omits such a rank, reduce its color when positive, or reduce \(s_j\) to \(s_{j-1}\) when it is a jump of color zero. This produces an earlier facet containing that face. Conversely at the first place of a lexicographic decrease either the old color was positive or the old value exceeded its predecessor. An earlier facet cannot contain all the specified ranks of \(J\).

The first facet is a simplex. For each subsequent one the intersection with the earlier union is the union of the codimension-one faces opposite ranks in \(J\). For nonempty proper \(J\) this is a cone with any rank outside \(J\) as apex. For \(J\) the entire rank set it is the full boundary. The relative homology sequence, starting with a connected simplex and using \(k\ge2\), adds one top generator exactly in the latter case and no lower reduced homology. For exactly \(j\) jumps choose their positions and their strictly increasing positive values. At jumps all \(h\) colors work, elsewhere one needs a nonzero color. This yields (23). \(\square\)

In a substitution with shortest base return and shortest internal return both of length \(g\) at the root, a mixed return would need at least \(g\) external steps plus an internal step. The external and internal complexes at this level are therefore disjoint, since a shortest base return cannot revisit its root fiber internally. For the tight comparison \(h=q+1,\ n=qt+1,\ D=th+1,\ N=qD+1\), this gives the following table at any root.

| Graph | Vertices per rank | \(\beta_0\) | \(\beta_{q-1}\) |
|---|---:|---:|---:|
| \(I(N,D)\) | \(D\) | \(1\) | \(\binom{D-1}{q}\) |
| \(I(n,t)[C_h]\) | \(th+1\) | \(2\) | \(\sum_j\binom qj\binom{t-1}{j}h^j(h-1)^{q-j}\) |

All remaining positive Betti numbers vanish. The internal component in the second row is a simplex. The two graphs match in every GLMY dimension and in every rank size of the shortest-return order. The incidence between ranks separates them already in degree zero. For the single cycle the first return is just one simplex.

For example take \(q=3,t=2\). Both graphs have \(N=28,D=9\), ordinary GLMY dimensions \(28,252,2016,\ldots\), and the same homology. At level four the single interval has return Betti numbers \((1,0,56)\). The module has \((2,0,135)\) since its external top rank is \(3^3+3\cdot4\cdot3^2\). These numbers follow from the all-parameter calculation.

## 10. The remaining problem and the computational record

### 10.1. What a counterexample would have to do

For a fixed \(q\), suppose a strict weighted failure exists and choose a graph of least order admitting one. It has full support for every strictly failing law, since a zero-weight vertex could be deleted. It is strongly connected, since a terminal strong component would inherit the strict inequalities against its own total weight. It has no nontrivial proper module, meaning a set of at least two vertices that every outside vertex sees uniformly in each direction. Indeed its quotient is an induced graph on representatives, and the quotient and the module would both satisfy weighted CH by minimality. Section 7.2 would compose their certificates.

For every failing probability on this graph there must be an \(x\) with \(q\ell_x(w)>r_x-2\). Independently there must be a nonzero nonnegative circulation in the enlarged boundary image, and \(\|P_B{\bf1}\|^2\ge q+1\). For an ordinary violation, (18) and (22) impose their respective rank bounds as well. The argument gives no reason for the order-minimal weighted obstruction to have a uniform failing law. The interval blowup establishes the equivalence of universal statements without that inference.

**Open direction.** Can the position of the positive boundary circulations within the shortest-return orders force a successful weighted row on a graph with no nontrivial proper module? A positive circulation decomposes into cycles, but those cycles need not be shortest returns, and the decomposition need not respect its signed filling by shortcut cells. The coned fiber cycles show why the module qualification matters. None of the preceding results supplies this missing implication. The first-return test detects the exclusion exactly, while (22) requires additional homology. There is no deduction of unrestricted CH from the absence of short returns alone here.

### 10.2. Exact checks and reproducibility

Run from the project root.

```bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg1_glmy_path_homology_and_directed_hodge_allq/verify_astra_datg1.py
```

The verifier uses only the Python standard library. It builds allowed words, separates regular forbidden faces from allowed faces, eliminates the forbidden columns over the rationals and reconstructs the restricted differentials in free coordinates. It checks the image expansion, the boundary square, the ranks and (3). To compute \(b_p\) or \(L_p\) it always includes degree \(p+1\). In spectral tests it forms the induced Grams, verifies metric self-adjointness, and eliminates the actual Laplacians. It compares characteristic polynomials by Newton identities using exact traces. In particular it evaluates Laurent polynomials at cyclic shift matrices, avoiding approximations to roots of unity.

| Check | Finite scope and result |
|---|---|
| Interval formulas | 14 graphs, eight in the oriented range and six in the dense range. Direct elimination matches normal-word spaces through the tested degrees, with Betti checks up to degree six. |
| Spectra | Two-step intervals of orders \(5,7,9\) through degrees \(4,3,2\) respectively. Exact characteristic polynomials match §3. A nonconstant positive product metric is tested on \(I(7,3)\). |
| Substitution | Six base and fiber configurations. Direct calculations agree with the tensor prescription on dimensions, nullities and first two spectral moments, including a nonzero marked homology class. The entire degree-one polynomial of \(C_3[C_3]\) is checked. Five tight modules are checked separately. |
| Blind pairs | For cutoffs \(2,3,4\) the verifier checks strong connectivity, girth, the different minima, equality of \(L_0\) and signed conjugacy of \(L_1\). The all-degree result uses (9). |
| Return complexes | 17 cases, including non-tight intervals and independent blowups. Distance comparisons generate the faces without using the deficit parametrization. Boundary ranks check (23) and the independent blowup examples of (22). |
| Hodge pairing | Direct tests of the step field, projector norm, shortcut energy and the sign twist \(\tau=-1\), and a lower bound on projection in a module. |
| Weighted endpoints | 26 weighted line-graph or modified line-graph instances, including zero weights and nonzero degree-two spaces. The rational power inequality is checked for \(4\le q\le300\). All \(3^6\) labelled oriented graphs on four vertices are built, yielding 1,821 admissible graph and cutoff pairs for \(2\le q\le4\). |

A measured Linux run with warnings promoted to errors exited **0** with no warnings and peak resident size **26,680 KiB**. The script checks a strict decimal 600 MB ceiling. These are finite regression checks. The universal claims depend on the arguments above. No Lean certification or full-corpus build is claimed.
