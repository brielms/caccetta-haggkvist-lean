# Short directed cycles, integral equalizers and path algebras

**DATG • Pillar 3 • All integer cutoffs \(q\ge2\)**

## Abstract

A short-cycle exclusion deletes the first \(q\) coefficients of a determinant. What survives when one also remembers a marked vector, the endpoints of paths, or the degree filtration on a polynomial kernel? We prove three results.

* **Arithmetic.** If \(x=(I+qA)^{-1}\mathbf1>0\), \(d=\delta^+\), and exactly \(s>0\) rows have degree above \(d\), the order of \([\mathbf1]\) in the integral cokernel is at least
  \[
  1+qd+q^{\lfloor q/s\rfloor+1}.
  \]
  The leading constant is asymptotically optimal for each fixed \(s\). We give the two-sided restrictions on a minimal weighted obstruction. A separate construction preserves every principal determinant polynomial, the Smith form, the exact total equalizer mass and arbitrarily many digits of both cofactor sums, while changing whether a sharp law exists.
* **Exterior algebra.** If for each \(v\) some \(q\) outgoing row monomials have nonzero wedge with \(e_v\), weighted CH holds. A positive law attaining equality forces the directed interval graph on \(qd+1\) vertices with steps \(1,\ldots,d\). No order on the selected rows or regularity is assumed. A monomial quotient of the path algebra and the positive internal degrees of first Hochschild cohomology supply sufficient conditions.
* **Polynomial method.** A fitting kernel of total degree \(n-1-s\) forces expansion by at least \(ks\) on sets triangular for \(k\)-step reachability, for every \(k\le q\). We prove an exact formula for the degree of the associated diagonal tensor, a weighted block version, and obstructions to attaining the row degree bound even on strongly connected regular inputs.

**Scope.** These are paper proofs, with a separate exact finite verifier. Unrestricted all-\(q\) CH remains open here. The examples refute specific algebraic shortcuts. None violates CH. We make no priority claim for the general algebraic tools or the previously recorded reductions.

## 1. The two targets and the equality face

Let \(D\) be a nonempty finite simple digraph. Write \(V=[n]\), \(A_{ij}=[i\to j]\), \(O_i=N^+(i)\), \(I_i=N^-(i)\), \(J=\mathbf1\mathbf1^\top\), \(M=I+qA\), and \(B=M-J\). A **\(q\)-free** graph has no directed cycle of length \(1,\ldots,q\). This is equivalent to excluding positive closed walks in the same range, by removing repetitions. In particular there are no digons. Let \(g\) be the directed girth, infinity for an acyclic graph. The targets are
\[
 n\ge q\delta^++1,\qquad
 \min_i (Mw)_i\le W:=\mathbf1^\top w\quad(w\ge0).                 \tag{1}
\]
The weighted assertion implies the ordinary one on the same graph. For fixed \(q\) their universal versions are equivalent. Indeed a strict weighted violation can be perturbed and scaled to a positive integral vector \(a\). Replace \(i\) by the cyclic interval graph of order \(qNa_i+1\) with forward steps \(1,\ldots,Na_i\), using complete joins for the old arcs. A short cycle within a block cannot wrap around. A short cycle traversing blocks projects, after deleting stationary steps, to a forbidden closed walk. Every new degree in block \(i\) is at least \(N(Ma)_i\) and the order is \(qN\sum a_i+n\). Taking \(qN>n\) suffices.

Write
\[
 x=M^{-1}\mathbf1,\quad y=M^{-\top}\mathbf1,\quad
 \sigma=\mathbf1^\top x=\mathbf1^\top y,\quad
 \mathcal W=\{w\ge0:\mathbf1^\top w=1,\ Mw\ge\mathbf1\}.
\]
Invertibility follows already from \(M\equiv I\bmod q\). Each numerator of \(x,y\) over \(\det M\) is \(1\bmod q\), so no coordinate vanishes. If \(x,y>0\), the probability strategies \(x/\sigma,y/\sigma\) equalize every row and column at \(1/\sigma\). Pairing against \(y/\sigma\) gives the matching upper bound on the minimum score. Thus \(\sigma<1\) is strict failure, \(\sigma>1\) is strict slack, and \(\sigma=1\) gives the unique sharp law \(x\). Without positivity this interpretation is invalid. Always
\[
 \det B=\det M\,(1-\sigma),\qquad
 M^{-1}\mathbf1=\operatorname{adj}(M)\mathbf1/\det M.             \tag{2}
\]

**Proposition 1 (W4, Theorem 3).** For fixed \(q\), universal ordinary CH is equivalent to \(|\mathcal W|\le1\) on every \(q\)-free graph.

**Proof.** An ordinary counterexample gives strict scores at the uniform probability and hence at distinct nearby probabilities. Conversely, average two distinct laws and restrict to the union \(C\) of their supports. The average is positive on \(C\). If there is no strict violation there, separation of the convex hull of the columns of \(M_C\) from the open orthant above \(\mathbf1\) supplies a probability \(u\) with \(M_C^\top u\le\mathbf1\). The normal is nonnegative because the orthant is unbounded in each positive coordinate. Pairing with the average forces equality in every column. The cofactor observation gives \(u>0\), so both laws must achieve equality in every row on \(C\). Invertibility makes them identical. A strict violation on \(C\) gives an ordinary one by the preceding construction. \(\square\)

This argument is from [W4 #1, §4.1](../astra_w4_1_tight_twin_free_and_sharp_face_dnn/report.md). The cycle expansion, several first digits and the rank-one subtraction also occur in [Turn 9, §7](../dag_turn9_datg.md), [MR-7](../neon_wave10_multiroots_allq/report.md) and [Wave 9, §3A](../neon_wave9_goal2_prime_l03/report.md). We include the necessary details to distinguish their consequences from the additional restrictions below.

## 2. Integral cycle and path expansions

### 2.1. Principal minors and the adjugate

All polynomial identities in this section hold over \(\mathbb Z\), hence after base change. One can put an independent commuting weight on every arc, multiplying each path or cycle by the product of its weights. For \(U\subseteq V\) write \(D_U(t)=\det(I-tA_U)\). Expanding in permutations gives
\[
 D_U(t)=\sum_{\mathcal C}(-1)^{|\mathcal C|}t^{\sum_{C\in\mathcal C}|C|},       \tag{3}
\]
where the sum includes the empty collection of vertex-disjoint directed simple cycles in \(U\), each taken up to rotation. An \(\ell\)-cycle contributes \((-1)^{\ell-1}(-t)^\ell=-t^\ell\). Thus
\[
 D_U(t)\equiv1\pmod{t^{q+1}},\qquad
 [t^j]D_U(t)=-c_j(U)\quad(q+1\le j\le2q+1),
\]
with \(c_j\) the simple cycle count. For \(|U|\le q\) the determinant is exactly 1. In particular
\[
 \det M_U\equiv1+(-1)^q q^{q+1}c_{q+1}(U)\pmod{q^{q+2}}.          \tag{4}
\]
The exponent \(q+1\) in the congruence to 1 is best possible on a single \((q+1)\)-cycle. At order \(q+1\) the principal determinant is either 1 or \(1+(-1)^q q^{q+1}\), since a spanning shortest cycle admits no chord. No division by cycle length is required in finite characteristic.

For all \(L\ge1\),
\[
 \operatorname{adj}(I-tA)\equiv D_V(t)\sum_{j<L}t^j A^j\pmod{t^L}.
\]
Multiply by \(I-tA\) and use its invertible constant term. At \(t=-q\), both \(M^{-1}\) and \(\operatorname{adj} M\) are therefore congruent to
\[
 I-qA+\cdots+(-q)^q A^q\pmod{q^{q+1}}.                            \tag{5}
\]
The inverse alone has the geometric expansion through *every* precision without a girth assumption. For the adjugate, the next coefficient in \(t\) is \(A^{q+1}-c_{q+1}(V)I\). Equivalently a diagonal cofactor omits the cycles through its deleted vertex. At finite directed distance \(b\) from \(i\) to \(j\), the first possible digit of \((\operatorname{adj}M)_{ij}\) is \((-q)^b(A^b)_{ij}\bmod q^{b+1}\). Multiplicity can cancel this digit.

For composite \(q\) the completion here is \(\varprojlim_L\mathbb Z/q^L\mathbb Z=\prod_{p\mid q}\mathbb Z_p\) by the Chinese remainder theorem. We use divisibility by powers of \(q\), without assuming a field or a discrete valuation for composite \(q\). Rational denominators coprime to \(q\) are units at every precision. In particular \(M\) is invertible over every \(\mathbb Z/q^L\mathbb Z\).

### 2.2. Exterior powers retain disjoint paths

**Proposition 2.** Take row and column sets \(R,S\) of size \(k\), ordered increasingly. Let \(U=R\setminus S,\ Z=S\setminus R,\ C=R\cap S,\ b=|U|\). Write \(\epsilon\) for the product of the reordering signs to \((U,C)\) and \((Z,C)\), each piece increasing. Then
\[
 \det(I-tA)_{R,S}
 =\epsilon(-1)^b\sum_{\mathcal P}\operatorname{sgn}(\pi_{\mathcal P})
      t^{|\mathcal P|}D_{C\setminus\operatorname{int}\mathcal P}(t).           \tag{6}
\]
Here \(\mathcal P\) joins the ordered sources \(U\) bijectively to the ordered sinks \(Z\) by vertex-disjoint directed paths with internal vertices in \(C\), \(\pi\) is the matching, and \(|\mathcal P|\) counts arcs.

**Proof.** A bijection of rows to columns decomposes uniquely into these paths and a permutation of the unused common vertices. With direct paths its sign after reordering is the matching sign times the unused sign. Subdividing an arc by an unused fixed point flips the sign and introduces a further factor \(-t\). This gives (6), including \(b=0\). \(\square\)

If the shortest such system has total length \(\ell\), deleting all residual determinants from (6) and replacing them by 1 is exact modulo \(t^{\ell+q+1}\). The minor vanishes if there is no system. At \(t=-q\) it is divisible by \(q^\ell\), with first digit the signed shortest-system count times \(\epsilon(-1)^{b+\ell}\). For a cofactor this recovers the simple-path expansion of the adjugate with an unused-vertex determinant. A shortest length need not give the actual order of divisibility.

These minors are precisely the entries of \(C_k(M)=\Lambda^k M\). Its diagonal entries are \(1\bmod q^{q+1}\), whereas a general off-diagonal entry need only be \(0\bmod q\). For \(1\le k\le n\),
\[
 \det C_k(M)=(\det M)^{\binom{n-1}{k-1}},\qquad
 \det(\operatorname{adj}M)_{R,S}
 =(-1)^{\sum R+\sum S}(\det M)^{k-1}\det M_{S^c,R^c}.              \tag{7}
\]
Triangularize over \(\mathbb C\) and count each eigenvalue in the diagonal products for the first identity. For the second, pair the exterior basis with its complementary basis by wedging into the volume element. Applying \(M\) on both factors multiplies this pairing by \(\det M\), giving the complementary minor formula for \(M^{-1}\). Scaling by \(\det M\) gives (7). Every compound has full rank over \(\mathbb Q\) and modulo every prime dividing \(q\), even without freeness. Over a field of characteristic zero the normalized antisymmetrization in the Clifford algebra recovers the same exterior coefficients. This follows by multilinearity and alternation in the input vectors. No division by \(k!\) is needed for the exterior calculation itself. Ordinary Clifford multiplication need not vanish on repeated vectors, so the support test in §5 specifically uses the exterior product.

### 2.3. Real signs at arbitrary precision

**Counterexample 3.** On a directed \(m\)-cycle, \(\det M=1-(-q)^m\). Thus the first even \(m>q\) gives a negative determinant with all proper principal minors 1. This is the smallest possible negative order by (4) and the order-\(q+1\) description. Two disjoint copies have positive determinant and a negative principal minor. Even a positive determinant and positive principal minors do not imply nonnegative off-diagonal minors, as the minor on rows \(1,2\) and columns \(2,3\) for the single arc \(1\to3\) equals \(-q\).

A stronger comparison fixes \(L\ge q\) and even \(n>3L\). On \(\mathbb Z/n\) take steps \(\{1,2\}\) and \(\{1,3\}\). Both are strongly connected, have both degrees 2 and girth \(>L\) by lifting the steps to integers. Both have \(x=y=\mathbf1/(1+2q)\). All corresponding principal minors agree modulo \(q^{L+1}\), as do both vectors of cofactor sums. Yet the determinants have opposite signs. In the Fourier product the nonreal roots of unity pair into strictly positive factors by nonsingularity. At \(1\) the factor is \(1+2q\) and at \(-1\) it is respectively \(1\) and \(1-2q\). Both games are strictly slack. Even at any fixed precision these data do not give a real sign. The full matrix modulo \(q^2\) would already reveal the adjacency matrix.

## 3. The marked cokernel and a denominator obstruction

Let \(h_R,h_L\) be the least common denominators of the coordinates of \(x,y\), and \(h_0\) the reduced denominator of \(\sigma\). For integral nonsingular \(M\), \(h_R\) is the order of \([\mathbf1]\) in \(\mathbb Z^n/M\mathbb Z^n\), and \(h_L\) is its transpose analogue. In Smith coordinates \(PMQ=\operatorname{diag}(a_i)\) with unimodular \(P,Q\) and positive invariant factors,
\[
 h_R=\operatorname{lcm}_i\, a_i/\gcd(a_i,(P\mathbf1)_i).
\]
Every \(a_i\) is coprime to \(q\). The marked vector matters. In fact
\[
 h_0\mid\gcd(h_R,h_L),\qquad h_R h_L/h_0\mid |\det M|.              \tag{8}
\]
For the second assertion map the transpose cokernel to \(\mathbb Q/\mathbb Z\) by \([v]\mapsto v^\top x\bmod\mathbb Z\). Its image has order \(h_R\) by the least common denominator property. Its kernel meets the subgroup generated by \([\mathbf1]\) in a subgroup of order \(h_L/h_0\). Apply Lagrange's theorem.

### 3.1. Few exceptional rows force large order

**Theorem 4.** Suppose \(D\) is \(q\)-free, \(x>0\), \(d=\delta^+\), \(a=1+qd\), \(S=\{i:d_i^+>d\}\), and \(s=|S|\ge1\). Then \(g<\infty\) and
\[
 \boxed{\quad h_R\ \ge\ a+q^{\,1+\lfloor(g-1)/s\rfloor}
                 \ \ge\ a+q^{\,1+\lfloor q/s\rfloor}.\quad}       \tag{9}
\]
The analogous bound uses \(h_L,y\) and indegrees. No assumption about the sign of \(\det M\), equality of masses, or minimality is needed.

**Proof.** Put \(b=h_Rx\in\mathbb Z_{>0}^n\), \(c_i=d_i^+-d\) and \(z=\mathbf1-a x=qM^{-1}c\). At a vertex \(i\) of distance \(r\) to \(S\), the first \(r\) terms in the inverse series applied to \(c\) vanish. Thus
\[
 h_R-a b_i\equiv0\pmod{q^{r+1}}.                                  \tag{10}
\]
Infinite distance forces this integer to vanish. For \(u\in S\),
\[
 \sum_{i\in O_u}z_i=d+c_u-a(1-x_u)/q=c_u-1/q+a x_u/q.
\]
Since \(z_i<1\), at least \(c_u\) successors have \(z_i>0\). From each \(u\) choose one such successor and then a shortest path from it to \(S\), which exists by (10). The resulting map \(S\to S\) has a cycle. Concatenating its at most \(s\) paths, including the first arcs, gives a positive closed walk. Some segment has length at least \(\lceil g/s\rceil\). At its first successor \(i\), the positive integer \(h_R-a b_i\) is divisible by \(q\) to at least that exponent. Now \(b_i\ge1\) and \(\lceil g/s\rceil=1+\lfloor(g-1)/s\rfloor\). \(\square\)

For example, a single excess row at order \(qd+1\) forces \(h_R\ge q^{q+1}+qd+1\) whenever the right equalizer is positive. Formula (10) also gives a local test. If \(h_R<a+q^{r+1}\), at least \(c_u\) successors of each excess row must reach \(S\) in **fewer** than \(r\) steps.

**Sharpness in the leading term.** Fix \(1\le s\le q\), \(k=\lfloor q/s\rfloor+1\) and a positive divisor \(c\) of \(\gcd(q+1,k)\). Arrange \(s\) roots in a directed ring and join each root to the next by \(c+1\) internally disjoint paths of length \(k\), all interiors private. For one root the paths return to it. The girth is \(sk\), the minimum degree is 1, and only the roots have larger degree. Set
\[
 a=q+1,\quad D_*=1-(c+1)(-q)^k,\quad X=(1-qc/D_*)/a.
\]
The equalizer has value \(X\) on roots and \(1/a+(-q)^j(X-1/a)\) at distance \(j\) from the next root along a path, by the equation on a one-exit row and substitution at the root. These entries are positive since \(c q^k<|D_*|\). Reversal gives the same multiset. Furthermore
\[
 h_R=h_L=|D_*|/c,\qquad \det M=1-(c+1)^s(-q)^{sk}.               \tag{11}
\]
Indeed \(b_*=D_*X=(D_*-qc)/a\) is integral, and \(\gcd(D_*,b_*)\) divides \(c\) since \(D_*\) is a \(q\)-unit. Expanding \((-q)^k=(1-a)^k\bmod a^2\) gives \(b_*\equiv(c+1)k-c\bmod a\), so \(c\mid b_*,D_*\). All other entries follow from \(X\) by the integral recurrence \(u\mapsto1-qu\). For the determinant all cycles share the roots, and each chooses one path per segment. This proves (11). The examples are slack since \(qX<1\) by a predecessor equation and
\[
 (q+1)\sigma=s[1+(c+1)(k-1)-qcX]>s[1+(c+1)(k-1)-c]\ge sk\ge q+1 .
\]
For each fixed \(s\), take \(q+1=sk\) and \(c=k\) along \(k\to\infty\). Then \(h_R/q^k\to1\), proving the claimed sharpness of (9).

### 3.2. What a strict failure would require

**Theorem 5.** If a \(q\)-free graph fails weighted CH, some subgraph \(H\), obtained by deleting vertices and possibly arcs, satisfies all of the following. Use the notation above on \(H\), with \(m\) vertices and \(e\) arcs.

1. Both equalizers are positive, \(0<\sigma<1\), and \(H\) is irregular on **both** sides. Hence both (9) and its transpose hold on the same subgraph.
2. For \(\Delta=h_0(1-\sigma)\in\mathbb Z_{>0}\),
   \[
    h_0>(e-m+1)\Delta,\qquad
    \Delta\equiv h_0\left(1-\sum_{j<L}(-q)^j\mathbf1^\top A^j\mathbf1\right)
                   \pmod{q^L}\qquad(L\ge1).                       \tag{12}
   \]
3. With \([z]^+_N\) the least *positive* representative modulo \(N=q^L\),
   \[
    h_R\ \ge\
    \sum_i\left[h_R\sum_{j<L}(-q)^j(A^j\mathbf1)_i\right]^+_N
       +\left[(h_R/h_0)\Delta\right]^+_N .                         \tag{13}
   \]
   The same inequality holds on the left. All orders must simultaneously satisfy (8).

Thus one obtains a hereditary sufficient condition for weighted CH by excluding such subgraphs. Checking just the original matrix generally loses the minimality hypotheses.

**Proof.** Minimize the vertex set of a strict failure and then delete arcs to minimality. No proper induced subgraph can become a failure through these deletions. For \(Bv>0,\ v\ge0\), restricting to the support shows \(v>0\). If \(Bz\ge0\) and some \(z_i<0\), the ray \(v+t z\) first meets the boundary with image still strictly positive. This is impossible. Applying the conclusion to both signs of a kernel vector and to preimages of basis vectors gives \(H'=B^{-1}\ge0\). With \(\lambda=\mathbf1^\top H'\mathbf1\), multiplication by \(M=B+J\) gives
\[
 x=H'\mathbf1/(1+\lambda),\qquad y=H'^\top\mathbf1/(1+\lambda),
 \qquad \sigma=\lambda/(1+\lambda).
\]
Every row and column of \(H'\) is nonzero.

For an arc \(i\to j\), \(qH'_{ji}\ge1\). Otherwise the inverse after deleting it is
\(H'+qH'e_i e_j^\top H'/(1-qH'_{ji})\ge0\), giving a strict witness by applying it to \(\mathbf1\). The trace of \(BH'=I\) now gives
\[
 \lambda=e-m+\operatorname{tr}H'+\sum_{i\to j}(qH'_{ji}-1)>e-m .
\]
Indeed \(\operatorname{adj}B\equiv(1-m)I+J\bmod q\), by the adjugate of \(I-J\). A zero diagonal of \(H'\) requires \(m\equiv2\bmod q\), while equality on an arc requires \(m\equiv1\bmod q\) by \(\det B\equiv1-m\bmod q\). There is an arc since a sink prevents strictness. The same calculation applies to the transposed data, with the same arc inequalities.

If all outdegrees equal \(r\), then \(\sigma=m/(1+qr)<1\). Degree one would give \(m\le q\) and a forbidden cycle. For \(r\ge2\), \(\lambda=m/(1+qr-m)\le m\le e-m\), a contradiction. The indegree argument is identical using \(y\). Now (12) follows from \(h_0/\Delta=1+\lambda\) and the geometric expansion. The \(m+1\) positive integers \(h_R x_i\) and \(h_R(1-\sigma)\) sum to \(h_R\), giving (13). \(\square\)

The inverse and trace steps use the archived *CH Proof Strategy Library*, *ch-markov-paper*, Chat 73 §§2–5. The [earlier minimal-support sign theorem](../astra_full_ch_sovereign/report.md) also gives \((-1)^{m+1}\det M>0\) under vertex minimality. We do not use it to infer a sign on arbitrary graphs. The further arithmetic information here is the marked order, its distance lower bound, and the simultaneous denominator tests. There is no general upper bound here that contradicts them.

### 3.3. Exact principal data and finite precision miss the equality face

**Counterexample 6.** For each \(q\ge2\) and \(L\ge2\) there are two sinkless \(q\)-free graphs of order \(q+2L+1\) with the same labeled principal determinant polynomials, the same Smith form of \(M\), the same \(h_R,h_L,\sigma\), the same \(y\), and both vectors of cofactor sums identical modulo \(q^L\). One has a singleton \(\mathcal W\) and the other has empty \(\mathcal W\).

**Construction and proof.** Start with a terminal directed \((q+1)\)-cycle on \(0,\ldots,q\). For \(j=0,\ldots,m=L-2\) add two vertices of level \(j\), each pointing to \(0,1\) and, for \(j>0\), also to the first vertex of level \(j-1\). Their common right equalizer coordinate \(u_j\) satisfies
\[
 u_{-1}=0,\qquad u_j=(1-q)/(q+1)-q u_{j-1}.
\]
Choose disjoint sets \(P,N\) by putting cycle vertex 1 in \(P\), then putting both vertices of each level \(j<m\), and just the first vertex of level \(m\), into \(P\) for odd \(j\) and \(N\) for even \(j\). Add two final sources with the following rows.

| Graph | First source | Second source |
|---|---|---|
| \(D\) | \(\{0\}\cup P\) | \(\{0,2\}\cup N\) |
| \(D'\) | \(\{0\}\cup N\) | \(\{0,2\}\cup P\) |

All cycles are confined to the core. Every principal determinant polynomial is therefore the corresponding core one, and integral elimination of the exterior triangular block with unit diagonal leaves the core plus identity summands. The two transpose equalizers coincide because both sources have transpose coordinate 1 and their combined incidence vector is unchanged. Both right denominators are \(q+1\), forced by the core and preserved by integral recursion. Crucially,
\[
 x(P)-x(N)=\frac1{q+1}+\sum_{j=0}^m(-1)^{j+1}(u_j-u_{j-1})
 =\frac{1-(1-q)\sum_{j=0}^m q^j}{q+1}=\frac{q^{L-1}}{q+1}.
\]
Only the source coordinates change, by opposite amounts \(q^L/(q+1)\). This proves the sum and congruence claims using (2).

Summing the cycle score inequalities forces all probability mass onto the cycle. Its rows must then all be tight and invertibility forces the uniform cycle law. This law passes on \(D\), since each exterior row hits at least two cycle vertices. The first source of \(D'\) sees only one. The uniform cycle dual certifies weighted CH on both graphs. Thus even the *exact* scalar \(\det(M-J)\) together with the listed data does not recognize sharpness. This does not preclude a CH argument using more information.

**Positive principal minors alone.** For every cutoff, take a sink \(s\) and at least two other vertices, each sending its sole arc to \(s\). Delete one of those arcs to form a second graph. All principal minors of \(M\) in both graphs are 1 since both are acyclic. In the first graph the point mass at \(s\) is the unique sharp law. Two sinks make a sharp law impossible in the second. Thus even strict positivity of all principal minors does not decide equality.

## 4. The truncated quiver and what it remembers

Let \(K\) be any field, \(\mathfrak r\) the arrow ideal in the path algebra \(KD\), \(N=q+1\), and \(E=KD/\mathfrak r^N\). Paths multiply in traversal order. We use right projectives \(e_iE\) and put the starting vertex in the row. Hilbert matrices count dimensions as integers, including when \(K\) has positive characteristic.

### 4.1. Cartan, Euler and higher extensions

The completed walk series and the graded Cartan matrix of \(E\) are respectively
\[
 C_\infty(t)=(I-tA)^{-1},\qquad
 C_E(t)=\sum_{j=0}^{N-1}t^j A^j=(I-t^N A^N)C_\infty(t).           \tag{14}
\]
The path basis proves both identities. The diagonal of \(C_E\) is exactly \(I\) in the sense that every diagonal polynomial is 1. For \(C_\infty\) this assertion holds only through degree \(q\). The radical of \(E\) is the image of the arrow ideal, since this ideal is nilpotent and the quotient is a product of fields. Layer \(j\) of \(e_iE\) has simple multiplicities \((A^j)_{i*}\). A sink has only layer zero. Every projective has all \(q+1\) layers precisely when the digraph is sinkless.

For the untruncated algebra the vertex simples have the one-step resolution obtained by splitting off the first arrow from each nontrivial path. This gives the Euler–Ringel pairing \(u^\top(I-A)v\) on their classes. For the truncated algebra put
\[
 \nu(2r)=rN,\qquad \nu(2r+1)=rN+1.
\]
The minimal resolution of \(S_i\) in homological degree \(j\) has one copy of \(e_{\mathrm{end}(p)}E\) generated in internal degree \(\nu(j)\) for each path \(p\) from \(i\) of length \(\nu(j)\) in the original quiver. Indeed split \(p=p'u\) at length \(\nu(j-1)\) and send \(p\otimes b\) to \(p'\otimes ub\). The path basis images that survive are distinct. Exactly the terms with \(|b|\ge N-|u|\) die, and these are supplied by the next differential since consecutive suffix lengths sum to \(N\). The maps land in the radical. Consequently
\[
 \dim_K\operatorname{Ext}^j_E(S_i,S_v)=(A^{\nu(j)})_{iv},\qquad
 \sum_{j\ge0}(-1)^j t^{\nu(j)} A^{\nu(j)}
      =(I-tA)(I-t^N A^N)^{-1}=C_E(t)^{-1}.                       \tag{15}
\]
This is the \(N\)-Koszul degree pattern. In particular \(\operatorname{Ext}^2\) already sees length \(q+1\) returns. Absence of loops in the first \(q\) path degrees does not give vanishing of higher self-extensions. The resolution is finite for all simples exactly in the acyclic case. One cannot generally specialize the Euler series at 1, as \(C_E(1)=J\) on the \(N\)-cycle.

Two immediate weighted closures are useful. If a terminal strong component \(T\) has \(\langle\mathbf1_T,\mathbf1_T\rangle_D\ge0\), it has at most \(|T|\) arcs. It is a sink or a directed cycle of length at least \(N\), so the uniform law on it is a dual certificate \(M^\top p\le\mathbf1\). This applies in particular if the hereditary form is nonnegative on the nonnegative integral cone. Also, in the displayed truncated presentation all composable arrow pairs survive. The string algebra condition of at most one permitted successor per arrow therefore forces outdegree at most one at every vertex of positive indegree. Again the terminal test applies. A gentle presentation with these very relations would require a quadratic generating set, so \(\mathfrak r^N=0\) already in \(KD\). These statements concern the indicated algebra and presentation, without extra relations.

### 4.2. Bypasses and first Hochschild cohomology

Let \(e\) count the arcs and \(c_0\) the weak components. A bypass of an arrow is a longer path with the same ordered endpoints. In the internal grading, a degree-\(\ell\) derivation increases path length by \(\ell\). In our range,
\[
 \dim HH^1(E)_0=e-n+c_0,\qquad
 h_\ell:=\dim HH^1(E)_\ell=\sum_{i\to j}(A^{\ell+1})_{ij}
          \quad(1\le\ell<q),                                     \tag{16}
\]
and all other internal degrees vanish. For general background see [Xu, Han and Jiang, *Hochschild cohomology of truncated quiver algebras*](https://arxiv.org/abs/math/0509202).

**Proof.** Use derivations modulo inner derivations. Subtract the commutator with \(\sum_i D(e_i)e_i\) from a derivation \(D\) to make it vanish on all vertex idempotents, by differentiating \(e_i e_j=\delta_{ij}e_i\). A normalized derivation assigns an arbitrary element of \(e_iEe_j\) to each arrow \(i\to j\). All such images have positive length, so the relations of length \(N\) are respected. The inner derivations that remain come from elements commuting with every \(e_i\), hence from \(\bigoplus_i e_iEe_i=\bigoplus_i K e_i\) by freeness. These have degree zero and rank \(n-c_0\). Counting gives (16). \(\square\)

If \(E\) has finite representation type, all \(h_\ell=0\). Indeed any bypass through length \(q\) is a simple path. Put \(K^r\) at every vertex of that path, identity maps on its arrows, a single unipotent Jordan block of size \(r\) on the parallel arrow, and zero elsewhere. All paths of length \(N\) act by zero. An endomorphism is a common matrix commuting with the block, so its algebra is \(K[t]/(t^r)\), which has only trivial idempotents. This gives indecomposables of unbounded dimension over any field. The weighted consequence follows below.

## 5. Exterior packing, equality and a monomial quotient

### 5.1. An unordered criterion with rigid equality

For each tail \(i\) let \(\omega_i=\bigwedge_{j\in O_i}e_j\) in the exterior algebra on \(K^V\), in increasing order, with empty product 1. Consider the condition
\[
 \text{for every }v\text{ there is }S_v\subseteq V,\quad |S_v|=q,\qquad
 e_v\wedge\bigwedge_{i\in S_v}\omega_i\ne0.                       \tag{17}
\]
Equivalently the selected rows have pairwise disjoint out-sets missing \(v\). They need not initially be assumed to contain \(v\) among their tails. Over every field the criterion is precisely a \(0,1\) matrix \(T\) with \(T\mathbf1=q\mathbf1,\ TA\le J-I\), taking the inequality over integers.

**Theorem 7.** Condition (17) implies weighted CH. Under (17), a strictly positive \(w\) with \(Mw\ge W\mathbf1\) exists if and only if \(D\) is isomorphic to
\[
 \mathbb Z/(qd+1),\qquad i\longrightarrow i+1,\ldots,i+d,\quad d\ge1.          \tag{18}
\]
Such \(w\) must be constant. The same classification applies to ordinary equality \(n=q\delta^++1\).

**Proof of the inequality.** Take \(v\) maximizing \(w_v\). Under strict failure each selected row has \(w(O_i)>(W-w_i)/q\ge(W-w_v)/q\), contradicting disjointness off \(v\). Alternatively let \(\pi^\top T=q\pi^\top\) for a stationary probability of \(T/q\), obtained by Cesàro averaging. Then \(q\pi^\top A\le\mathbf1^\top-\pi^\top\), an explicit dual.

**Proof of rigidity.** Positive \(w\) as stated forces \(\pi^\top M=\mathbf1^\top\) by pairing. The mod-\(q\) cofactor observation gives \(\pi>0\). Since \(\pi^\top(J-I-TA)=0\),
\[
 TA=J-I.                                                         \tag{19}
\]
Both factors are invertible over \(\mathbb Q\) since \(n\ge q\ge2\). Comparing \(TA\mathbf1\) with \(T\mathbf1\) forces every outdegree to be \(d=(n-1)/q\).

Fix \(v\). In the induced graph on \(S_v\), each vertex other than \(v\) has exactly one incoming arrow from \(S_v\) by (19). If \(v\notin S_v\), this forces a cycle of length at most \(q\). Thus \(v\in S_v\), with indegree zero there, and following parents backwards gives a rooted tree directed away from \(v\). Take any \(z\in I_v\), which exists by invertibility of \(A\). Its unique covering tail \(u\in S_v\) has depth at least \(q-1\), since the path from \(v\) followed by \(u\to z\to v\) is closed. The tree on \(q\) vertices is therefore one path
\[
 x_0=v,\ x_1=f(v),\ldots,x_{q-1}=l(v).
\]
For every such \(z\) the covering tail must be last, so \(I_v\subseteq O_{l(v)}\). Summing the bounds \(|I_v|\le d\) forces equality everywhere.

Any predecessor of \(x_1\) other than \(v\) belongs to \(O_v\). Indeed it lies in some row of the partition (19), and membership in \(O_{x_j}\) for \(j\ge1\) would close a walk of length \(j+1\le q\) from \(x_1\). By equal sizes,
\[
 O_{l(f(v))}=I_{f(v)}=\{v\}\cup(O_v\setminus\{f(v)\}).             \tag{20}
\]
If \(f(v)=f(u)\) for distinct \(v,u\), (20) gives a digon. Hence \(f\) is a permutation. By (19), (20) and invertibility of \(A\), the row indicator of \(S_{f(v)}\) is that of \(S_v\) minus \(e_v^\top\) plus \(e_{l(f(v))}^\top\). Since its last vertex is \(l(f(v))\), the remaining path is precisely the old suffix in its induced order. Thus the paths concatenate, \(x_j=f^j(v)\), and
\[
 \mathbf1_{O_{f^q(v)}}=\mathbf1_{O_v}+e_v-e_{f(v)}.               \tag{21}
\]
For any \(f\)-orbit \(C\), summing (19) over its roots gives \(\mathbf1_C^\top M=|C|\mathbf1^\top\). Reducing modulo \(q\) forces the nonempty orbit to be all of \(V\). Label \(f^t(v)\) by \(td\bmod n\), possible since \(\gcd(d,n)=1\). Interval rows as in (18) obey (21), since \(qd\equiv-1\bmod n\). The difference of the two row vectors is independent of the root, because \(f^q\) is transitive. Every coordinate of that common difference vanishes at its own diagonal. This proves (18). The equalizer is unique and uniform by invertibility. Conversely the step-\(d\) orbit supplies the \(q\) rows in (17) and every row score at the uniform law is 1. Ordinary equality uses \(w=\mathbf1\). \(\square\)

Compare [Turn 14, (20)](../dag_turn14_trackA.md) and [Turn 17, §5](../dag_turn17_trackA.md) for previous ordered successor arguments. Here the ordered paths, the permutation and both regularities follow from the unordered exterior products at equality.

**Corollary 8 (an inverse characterization).** On a \(d\)-in/out-regular \(q\)-free graph of order \(qd+1\), \(d>0\), (18) is equivalent to
\[
 |\det A|=d,\qquad A^{-1}\le J/d\quad\text{entrywise}.             \tag{22}
\]
Indeed (19) gives \(T=J/d-A^{-1}\). Since integer eigenvalues \(q,d\) divide the respective determinants of \(T,A\), their absolute product \(n-1=qd\) forces \(|\det A|=d\), \(|\det T|=q\). Conversely the image \(A\mathbb Z^n\) lies in the lattice of coordinate sum zero modulo \(d\), and both have index \(d\). Thus the differences of columns of \(A^{-1}\) are integral. Each row has a common residue \(\alpha\bmod1\). From \(A^{-1}A=I\), \(d\alpha=0\bmod1\), and the row sum gives \(n\alpha=1/d\bmod1\). Hence \(\alpha=1/d\bmod1\). Now \(T=J/d-A^{-1}\) is integral and nonnegative, with \(TA=J-I\) and row sums \(q\). Each entry is at most 1 since every row of \(A\) has a 1. Apply Theorem 7. The same lattice argument gives cyclic cokernels of orders \(d,q\) for \(A,T\), since (19) and regularity also give column sums \(q\) for \(T\).

### 5.2. Which paths give the exterior products?

In the *untruncated* path algebra kill every path \(u_0\ldots u_\ell\), \(1\le\ell<q\), whose endpoints have a common out-neighbor. Let \(F\) be the resulting monomial quotient. Those relations are exactly the prefixes obtained by erasing the final arrow of a bypass in (16), with duplicate prefixes counted once. A word survives if and only if every window of at most \(q\) consecutive vertices has disjoint out-sets. In a window of \(q\) vertices the initial vertex is missed by all these sets, by \(q\)-freeness.

**Theorem 9.** Each of the following is sufficient for weighted CH.

1. Every \(e_vF\) has a nonzero element in degree \(q-1\).
2. \(F\) is infinite-dimensional.
3. \(d=\delta^+>0\) and \(\sum_{\ell=1}^{q-1}h_\ell/d^\ell<1\).

In particular vanishing of the positive internal part of \(HH^1(E)\), and hence finite representation type of \(E\), suffices. All conclusions include arbitrary real nonnegative weights.

**Proof.** The first gives (17). For the second, arbitrarily long surviving paths give a periodic surviving walk by recording the last \(q-1\) vertices in a finite transition graph and repeating a directed cycle of states. For a period of length \(p\) let \(a_i\) count occurrences of \(i\). Summing the window inequalities around the period gives \(a^\top M\le p\mathbf1^\top\), since each tail occurs in \(q\) windows counted with multiplicity. This produces a dual even if some vertices have no long surviving paths. At positive equality \(a/p=y>0\) by the cofactor test, so every root then has a window and Theorem 7 applies.

For the third start a uniformly outgoing random walk at any prescribed root and take \(q-1\) steps. Each fixed forbidden prefix of length \(\ell\) can occur with probability at most \(d^{-\ell}\). Its starting vertex is visited at most once, and conditional on reaching it with enough time left the specified transitions cost at most that product. There are at most \(h_\ell\) such prefixes. The union bound gives the first condition. If \(d=0\), a sink proves weighted CH directly. \(\square\)

There is a matrix test for the second condition. Write \(S_j\) for the surviving path count matrices, \(S(t)=\sum S_jt^j\), and \(R_\ell(u,v)=(A^\ell)_{uv}[(AA^\top)_{uv}>0]\). Then
\[
 S(t)\left(I-tA+\sum_{\ell=1}^{q-1}t^\ell R_\ell\right)\ \ge\ I               \tag{23}
\]
coefficientwise. Every bad one-step extension of a good word has a newly forbidden suffix, with a good prefix preceding it, proving the inequality by counting even if several suffixes qualify. If the parenthesis evaluated at some real \(t>0\) maps a nonzero \(z\ge0\) to a nonpositive vector, \(S\) cannot be a polynomial by (23). This is a path-counting version of a Golod–Shafarevich inequality. No convergence assumption on an infinite series is used.

**Examples.** A grading in which every arrow advances by one modulo \(h>q\) gives no positive-degree bypass through length \(q\). The matrix test also allows bypasses. Take \(q+2\) cyclic layers of two vertices with complete joins to the next layer, and one additional arc from a vertex \(u\) of layer 0 to a vertex of layer 2. The girth is \(q+1\). The extra arc has two parallel length-two paths. These are the only bypasses through degree \(q\), since advancing at most \(q+1\) places cannot wrap a full turn. Here \(h_1/d=1\), so the strict scalar test misses the example. Yet (23) at \(t=1,\ z=\mathbf1\) passes. Only row \(u\) has forbidden prefixes, with two charges against three outgoing arcs.

**Two boundaries.** On \(\mathbb Z/(2^{q+1}-1)\) take the \(q+1\) powers of 2 from \(1\) to \(2^q\) as steps. To see that the girth is \(q+1\), combine any identical tokens by cyclic binary carrying, replacing two \(2^q\)'s by 1 at the wrap. A nonempty multiset of at most \(q\) tokens ends as a nonempty proper set of distinct powers, whose sum is strictly between 0 and the modulus. The full set sums to the modulus. Every arc of step \(s\) has a common successor at displacement \(2s\). Thus \(F\) has no surviving arrow despite a uniform dual, since \(2^{q+1}-1\ge q(q+1)+1\) by induction.

Even (17) fails on actual equality graphs. Replace every vertex of a \((q+1)\)-cycle by another such cycle, with complete forward joins between successive blocks. Projection proves freeness. Both degrees are \(q+2\), the order is \((q+1)^2=q(q+2)+1\), and the uniform law is sharp. Two distinct rows intersect exactly when their blocks are equal or cyclically adjacent. At most \(\lfloor(q+1)/2\rfloor<q\) disjoint rows exist. The same example shows why the interval conclusion cannot be asserted without its hypothesis.

## 6. Interpolation, trace cancellation and expansion

For background on the polynomial method see [Alon's Combinatorial Nullstellensatz](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/abs/combinatorial-nullstellensatz/E32C7ED059D6B92C6C67E18CC716872A) and [Tao's symmetric formulation of the slice-rank argument](https://terrytao.wordpress.com/2016/05/18/a-symmetric-formulation-of-the-croot-lev-pach-ellenberg-gijswijt-capset-bound/). The exact interpolation and support statements needed here are proved below.

Label \(V\) injectively by a grid \(S\) of \(n\) distinct elements of a field \(K\), identifying vertices with labels. An extension field may be used. A **fitting kernel** \(P(X,Y)\) has \(P(a,a)\ne0\) and vanishes at \((a,b)\) for \(a\ne b\) unless \(a\to b\). Arcs are allowed to have zero values. Write
\[
 G(X)=\prod_{a\in S}(X-a),\quad L_a(X)=G(X)/((X-a)G'(a)).
\]
Degree always means total degree unless specified. A minimum outdegree row has \(n-1-d\) forbidden roots. Thus
\[
 n-1-d\le\min\deg P\le n-1,\qquad d=\delta^+.                     \tag{24}
\]
The upper bound uses \((G(X)-G(Y))/(X-Y)\). The column root bound similarly uses \(\delta^-\). Call \(P\) optimal for the row bound when \(\deg P=n-1-d\).

### 6.1. An exact degree formula and a slice-rank barrier

The cyclic product
\[
 T(X_1,\ldots,X_q)=\prod_{i=1}^q P(X_i,X_{i+1}),\qquad X_{q+1}=X_1,
\]
is supported on the full diagonal on \(S^q\). A nonconstant surviving tuple would give a positive closed walk of length at most \(q\) after deleting stationary steps. Its diagonal weight is \(h(a)=P(a,a)^q\). Using only arc indicators with zero diagonal instead would give the zero tensor.

**Theorem 10.** For any everywhere nonzero diagonal weights \(h\), let \(H\) be the degree-\(<n\) interpolant of \(h(a)/G'(a)^{q-1}\). The unique representative \(T_{\rm red}\) with degree \(<n\) in every variable has
\[
 \boxed{\deg T_{\rm red}=(q-1)(n-1)+\deg H.}                      \tag{25}
\]
For the cyclic product with \(\deg P=n-1-d+e\) this implies
\[
 n\ge qd+1+\deg H-qe.                                             \tag{26}
\]
In particular attaining the row bound proves ordinary CH. If \(n=qd+1\) and \(e=0\), \(P(a,a)^q/G'(a)^{q-1}\) must be constant.

**Proof.** Division by the monic \(G\) in each variable does not increase total degree. Univariate uniqueness applied successively gives the reduced representative \(\sum_a h(a)\prod_i L_a(X_i)\). The coefficient of \(\prod_{i<q}X_i^{n-1}\), as a polynomial in \(X_q\), is \(H\). For the upper bound, synthetic division gives
\([X^{n-1-j}]L_a=P_j(a)/G'(a)\) with \(P_j\) monic of degree \(j\). The coefficient with exponent deficits \(j_i\) is
\[
 \sum_a H(a)\prod_i P_{j_i}(a)/G'(a).
\]
This vanishes if \(\deg H+\sum j_i<n-1\), by taking the leading interpolation coefficient of a polynomial of degree below \(n-1\). This proves (25). Comparing with \(q\deg P\) gives (26). \(\square\)

There is a useful anchored variant. Fix the last slot at \(v\), replacing its two incident factors by the monic root products for forbidden successors and forbidden predecessors of \(v\), respectively. The result is a nonzero point mass in \(q-1\) variables, with reduced degree \((q-1)(n-1)\). Adding the two root degrees and the other \(q-2\) kernel degrees gives
\[
 n-1\ge d_v^++d_v^-+(q-2)(d-e).                                  \tag{27}
\]
Thus a large incident degree can absorb some interpolation error.

**Exact slice-rank barrier.** Each full diagonal tensor in Theorem 10 has slice rank exactly \(n\), regardless of \(d\). A slice is a function of one slot times a function of the other slots. The upper bound is immediate. For the lower bound induct from ordinary matrix rank at \(q=2\). If \(r<n\) slices suffice, group \(r_q\) of them by the last slot. Contract there by a vector annihilating their one-variable factors, with at least \(n-r_q\) nonzero coordinates. Such a vector exists by setting pivot coordinates of a row-reduced basis of the annihilator to 1. The surviving diagonal has rank at least \(n-r_q\) by induction after restriction, but at most \(r-r_q\) slices remain. This is impossible over any field. The direct monomial bound \(q(1+\min(n-1,\lfloor\deg T_{\rm red}/q\rfloor))\) already exceeds or equals \(n\) at the floor in (25). Neither that bound nor the diagonal rank alone retains the outdegree. The extra datum in (26) is the cost of factoring the tensor into **compatible low-degree transitions**.

### 6.2. A filtered operator and its exterior minors

**Theorem 11.** Suppose \(\deg P=n-1-s\), \(s\ge0\). Define \(U_{ab}=P(a,b)/G'(b)\). Let \(B_k^+[X]\) be all vertices reachable from \(X\) in at most \(k\) steps, including \(X\). For every nonempty \(X\) and \(1\le k\le q\),
\[
 |B_k^+[X]|\ \ge\ ks+\operatorname{rank} U^k[X,X].                \tag{28}
\]
In particular this is at least \(ks+|X|\) whenever the positive reachability relation of lengths \(\le k\) on \(X\) is acyclic, as it is when \(k|X|\le q\). The in-ball version uses the transposed kernel. Every singleton ball grows to at least \(ks+1\). For \(s=d\) and \(n=qd+1\) both singleton bounds are equalities for every \(k\le q\), and weighted CH then holds for all masses.

**Proof.** On evaluation vectors of polynomials of degree at most \(j\), \(U\) lowers the degree bound to \(j-s\), with negative degree meaning zero. Indeed for a term \(X^aY^b\), the weighted sum against a polynomial \(f(Y)\) vanishes if \(b+j<n-1\) by the interpolation identity above. Otherwise \(a\le j-s\). In particular \(U\) is nilpotent for \(s>0\).

Rows of \(U^k\) from \(X\) are supported in \(B_k^+[X]\), annihilate evaluations of degrees below \(ks\), and are individually nonzero since \((U^k)_{vv}=U_{vv}^k\) by short-cycle exclusion. On this support the restricted evaluation space has dimension \(\min(ks,|B_k^+[X]|)\) by Vandermonde independence. The row space therefore has dimension at most \(|B_k^+[X]|-ks\), giving (28). Acyclicity orders the principal submatrix triangularly, with a nonzero determinant, or equivalently a nonzero top wedge of these restricted rows. A cycle in the relation would concatenate to a walk of length at most \(k|X|\).

At equality take the forward \(k\)-ball and the backward \((q-k)\)-ball at the same vertex. They intersect only at their root. Their lower bounds sum to \(n+1\), forcing equality individually, also using the trivial zero-ball at the endpoints. In particular every indegree and outdegree is \(d\). The uniform dual proves weighted CH. \(\square\)

On a circulant of order \(n\) with step set \(R\) use labels \(\xi^i\) for a primitive \(n\)-th root of unity, for example over \(\mathbb C\). Then
\[
 P(X,Y)=\prod_{j\notin R\cup\{0\}}(Y-\xi^j X)
\]
attains (24). This recovers the cyclic case, which is classical even for general Cayley graphs by Hamidoune's theorem, surveyed by [Nathanson](https://arxiv.org/abs/math/0603469). No transitivity was used in (25)–(28).

### 6.3. The cost of compatibility

**Proposition 12.** For a \(d\)-out-regular graph, optimality in (24) for a given labeling is equivalent to the existence of a monic polynomial \(R(X,Y)\) in \(Y\) of total degree \(d\) with
\[
 R(a,Y)=\prod_{b\in O_a}(Y-b)\qquad(a\in S).                      \tag{29}
\]
Indeed the coefficient of \(Y^{n-1-d}\) in an optimal kernel is a nonzero constant and every row has exactly its prescribed forbidden roots. Normalize to monic. Divide \(G(Y)\) by it in \(K[X][Y]\). The quotient has total degree at most \(d+1\), since monic division by a polynomial whose total degree equals its \(Y\)-degree respects this bound. At each \(a\) the quotient is \((Y-a)\prod_{b\in O_a}(Y-b)\). Dividing the quotient by \(Y-X\) gives (29) after evaluation. Conversely divide \(G(Y)\) by \((Y-X)R(X,Y)\) and take the quotient. On each row it is the monic forbidden-root product of the required total degree.

**Counterexample 13.** For every \(q\ge2,\ d\ge2\) there is a strongly connected \(d\)-in/out-regular \(q\)-free graph admitting no row-optimal kernel over any field or injective labeling.

In (29), suppose \(d\) vertices share an out-set. The coefficients at \(Y^{d-j}\) have \(X\)-degree at most \(j\) and are constant on those \(d\) labels. For \(j<d\) they are constant globally. All rows are therefore fibers of a single monic univariate polynomial, with only its constant term varying. Any two out-sets must be identical or disjoint.

Take two copies of a directed \((q+1)\)-cycle with each vertex replaced by \(d\) independent twins and each arrow by the complete forward join. Swap the heads of one chosen layer-0 to layer-1 arc in each copy. Both degrees are preserved and all arcs still advance one layer. Each copy with one arc missing is strongly connected since one can revisit either layer via the other \(d-1\) choices. The crossed arcs connect the copies both ways. An untouched layer gives the \(d\) twins, but the switched row and another row in its original layer have intersection size \(d-1\). This proves the obstruction. The uniform dual still certifies weighted CH.

For \(d=1\), two disjoint directed cycles of lengths \(q+1,q+2\) already force minimum degree of a fitting polynomial to be \(n-1\). Equation (29) would make the successor permutation affine. A nonidentity translation has one common orbit length on a finite invariant set. An affine permutation with slope different from 1 is conjugate to a multiplication and all its nonfixed finite orbits have equal length. Both possibilities contradict the two cycles.

### 6.4. Weighted blocks and a converse reduction

**Theorem 14 (weighted interpolation).** Use positive integral masses \(m_v\) and disjoint label sets \(S_v\) of those sizes, \(N'=\sum m_v\) and \(b=\min m_v\). Suppose \(P\) is nonzero on every label diagonal and vanishes on \(S_v\times S_u\) for every forbidden pair of distinct vertices. Write
\[
 D_0=\max_v\bigl(N'-m_v-m(O_v)\bigr),\qquad \deg P=D_0+e .
\]
Row roots give \(e\ge0\). Then
\[
 \min_v\{m_v+q m(O_v)+(q-1)(m_v-b)\}\le N'+qe.                    \tag{30}
\]
In particular an optimal block kernel proves weighted CH for these masses. Rational weights can be cleared of denominators. For zero weights it suffices to apply the test on their positive support. A certificate for one prescription of masses is a claim about that prescription only.

**Proof.** Fix the last label in a lightest block. The cyclic product of \(q\) factors vanishes unless all remaining labels lie in that same block, by projection, and is nonzero when all labels agree. In its reduced form each variable has the \(N'-b\) outside labels as roots identically in the others, by uniqueness of grid interpolation. The product of all these univariate factors divides the reduction. Thus \(q(D_0+e)\ge(q-1)(N'-b)\), which rearranges to (30). \(\square\)

For a nonuniform example take \(q+1\) cyclic layers of two labels each, with complete forward joins. Partition the first layer into two singleton vertices and keep every other layer as one vertex of mass two. Label by powers in a cyclic group of order \(2(q+1)\) with layers given by residues modulo \(q+1\). The step set \(\{1,q+2\}\) gives the required kernel of degree \(N'-3=D_0\). It may vanish on some permitted within-block pairs.

**Theorem 15 (why ordinary optimality is insufficient as a reduction).** At fixed \(q\), weighted CH on *all* graphs admitting an ordinary row-optimal kernel is equivalent to unrestricted weighted CH. This equivalence persists if the tested graphs are required to be strongly connected.

**Proof.** Suppose there is a weighted violation on \(r\) vertices, with minimum score \(\mu>1\) at a probability. Make \(q+1\) layers of size \(r\) with complete joins to the next cyclic layer. Put the offending graph inside layer 0. Inside every other layer put a star with arrows pointing to a sink. This graph is strong and \(q\)-free by projection. Its minimum outdegree is \(r\). The bare layer graph is circulant on \((q+1)r\) labels with steps \(1+(q+1)j\), \(0\le j<r\), so its optimal kernel still fits the enlarged graph.

Use the offending probability conditionally in layer 0, and point mass at the sink in every star. For layer masses \(p_i\) the minimum in each layer is \(\mu_i p_i+q p_{i+1}\), with \(\mu_0=\mu\) and all other \(\mu_i=1\). At uniform masses only layer 0 is strict. Let \(P_c\) be the cyclic shift and solve
\[
 (I+qP_c)z=(-q,1,\ldots,1)^\top .
\]
Invertibility holds modulo \(q\) and hence over \(\mathbb Q\). Summing gives \(\sum z_i=0\). Adding a sufficiently small positive multiple of \(z\) to the uniform masses preserves positivity and strictness in layer 0 while making every star strict. This proves the nontrivial implication by contraposition. \(\square\)

Consequently the ordinary polynomial class solves (1) for unit weights but still contains the full weighted problem. A genuine weighted hypothesis such as the one in Theorem 14 changes what can be inferred.

### 6.5. The Alon–Tarsi coefficient can vanish

For \(\prod_{i\to j}(X_i-X_j)\) the coefficient at \(\prod_i X_i^{d_i^+}\) equals \(\sum_F(-1)^{|F|}\) over arc subsets balanced at every vertex. Select the head term exactly on \(F\) to see this. A directed odd cycle longer than \(q\) makes the coefficient zero, while on an even cycle the coefficient is 2 over \(\mathbb Z\). For a matched regular comparison at any \(d\ge2\), take an odd and an even directed cycle of lengths exceeding \(q\), sharing one vertex. At each core vertex of current degree \(c\in\{1,2\}\), attach \(d-c\) private copies of the circulant on even order \(h>q(2d-1)\) with odd steps \(1,3,\ldots,2d-1\). In each copy subdivide a chosen arc through the core vertex. Each such copy contributes one incoming and one outgoing arc there. The result is strong, regular, \(q\)-free and of even order \(n\). A simple cycle cannot cross pieces through their sole articulation, and subdivision never shortens a cycle.

A balanced subset restricts to a balanced subset of each attached copy, since the sum of imbalances in that piece is zero and all its nonattachment vertices are balanced. The remaining core subset is balanced too, so it selects all or none of the odd cycle. Toggling it cancels the coefficient. In contrast the circulant of the same order \(n\) with the same \(d\) odd steps is strong, \(q\)-free and bipartite. Every balanced subset decomposes into even cycles, so its coefficient is positive over \(\mathbb Z\). This controls one coefficient only. Other polynomial encodings are not ruled out.

## 7. What remains open

A minimal weighted violation would have positive bilateral equalizers with small total mass, large marked orders as in (9), and the trace and residue constraints (12)–(13). Its exterior products must fail at some root and its bypass quotient must be finite-dimensional. None of these facts alone relates the *real* mass defect to an upper bound on the orders. Counterexample 6 specifically separates sharp-law existence from principal data and arbitrary fixed cofactor precision. It does not give two different CH truth values.

The interpolation argument isolates another missing step. Independent row root products always exist, but their coefficients need not interpolate within the required degrees. Counterexample 13 shows why a universal proof cannot simply posit row optimality. One precise sufficient target is to control the error \(e\) by the diagonal degree in (26), or by the incident excess in (27), on a suitable ordinary counterexample reduction. For arbitrary weights, Theorem 15 prevents treating the passage from ordinary kernels to weighted bounds as automatic. These are open directions, without a claimed universal estimate.

## 8. Exact verification and provenance

Run from the repository root.

~~~bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg3_quiver_path_algebra_nullstellensatz_modq_allq/verify_astra_datg3.py
~~~

The [standalone verifier](verify_astra_datg3.py) uses Python integers, exact rational elimination and modular arithmetic at explicitly tested primes. It uses no random search, external packages, data files, or floating-point decisions. Assertions are mandatory. The following finite regression checks are independent of the proofs for unbounded parameters. A measured Linux run with the stated interpreter returned status 0 with no warnings and a peak resident set of 15,840 KiB.

| Checks | Extent and independent comparisons |
|---|---|
| Determinants | 2,764 minors across eight graphs, direct permutation coefficients against disjoint paths, Bareiss evaluations, complementary minors, compound determinants and nine Fourier sign pairs |
| Marked orders | 128 rings with \(2\le q\le12\), \(1\le s\le q\), \(c\mid\gcd(q+1,k)\), order at most 75, solved in both directions, plus eight directed cycles outside the hypothesis for the strict inverse identity |
| Equality | 24 matched pairs at \(L=2,q+1,q+4\) for \(2\le q\le9\), exact left and right solves, core scores and the unit triangular elimination condition |
| Quivers and wedges | 21 graded Cartan/Euler and path relation checks, 21 tight interval certificates, seven nested examples and seven cyclic binary examples |
| Polynomial method | 21 finite-field kernels, ball supports, vanishing moments and restricted ranks, 14 switched examples, seven block grids and 12 complete diagonal coefficient calculations |
| Alon–Tarsi | Six pairs of matched degree-two graphs for \(2\le q\le7\), with the signed coefficient computed by retaining partial imbalances and eliminating each vertex at its last incident arc |

The code checks the indicated algebraic consequences and examples. It does not enumerate all graphs, compute general Hochschild cohomology by a separate resolution package, or decide CH. The general representation-theoretic arguments, equality reconstruction, universal reductions and Alon–Tarsi family are proved in the text.

**Local research record.** In addition to the linked repository antecedents, the indexed Drive corpus contains *The two equalized weights and their conditional walks* (10 November 2026), on shortest-return adjugate entries and the two marginals, and *CH Proof Strategy Library / 08 Local campaign archive in Markdown / ch-markov-paper / Notes - ch-markov-paper - 003.md*, Chat 73, on the arc threshold and the critical trace. The archived *GuardedTightDeterminantSignControl* concerns the rank-one subtraction \(M-J\). Its sign question is different from Counterexample 3. These are context for the paper proofs above, with no claim of a new Lean verification.
