# Directed clocks, Hecke cells and local intersection forms

**Pure DATG • Pillar 86 • Every integer \(q\ge 2\)**

## Abstract

How much of a directed score game is visible in its short paths? We construct Eulerian lattices from parallel directed paths with prescribed clocks, calculate both Kazhdan–Lusztig–Stanley functions and the full flag index, and give a signed Bott–Samelson realization of their \(Z\)-polynomials. The first closed clock is exactly the first excess primitive dimension on a diagonal interval. A change in the rank of the local resolution gives sharp failures of positivity and real-rootedness.

On a fiber of \(n\) paths or covers we use the type A Hecke action with one distinguished position. Two actual left cells survive. We compute every word trace and give substitution formulas including covers that visit one child several times. The local forms lead to two weighted Caccetta–Häggkvist tests. One counts differences of paths with common endpoints. The other projects pairs of continuations onto a sign cell. Each test works strictly on infinitely many strong primes where the other fails.

Even all lengths, a named root, paired incoming and outgoing endpoint series, and the unmarked cover cells together miss the game value. Two named endpoints suffice. On a family with \(r\) independent choices the exact extra information cost is \(r\) bits. All assertions below concern the specified constructions. Unrestricted Caccetta–Häggkvist remains open.

## 1. Definitions, scope and comparison

Write \(D=(V,E)\) for a nonempty finite simple digraph, \(A_{xy}=[x\to y]\), \(O(x)\) and \(I(x)\) for its successor and predecessor sets, \(d_x=|O(x)|\), and \(g=q+1\). The condition \(\mathrm{QFree}(q)\) excludes positive closed walks of length at most \(q\). A shortest closed subwalk is a directed cycle, so this says precisely that the girth is at least \(g\), allowing infinity. In particular the graph is oriented. With \(\Delta_V\) the probability simplex, put
\[
 M=I+qA,\qquad
 v_q(D)=\max_{w\in\Delta_V}\min_x(Mw)_x,\qquad
 \min_x(Mw)_x\le p^\top Mw\le\max_y(M^\top p)_y
 \quad(p,w\in\Delta_V).                                             \tag{1}
\]
The maximum exists by compactness. If \(v_q\le1\), homogeneity gives a row of score at most \(\sum_y w_y\) for every nonnegative weighting. Uniform weights give \(1+q\delta^+\le |V|\), the literal all-cutoff bound. Call equality positive when a strictly positive probability has every score at least one and \(v_q=1\). We will construct both sides of each asserted exact game value directly.

The definitions distinguish three levels of information.

* A **clock** fixes a length and possibly a source and a destination. The elements being counted are actual directed walks. For lengths through \(q\) these are simple since any repetition would give a forbidden return.
* A **resolution** is a specified lattice replacing a set of parallel choices. We specify the construction explicitly so that the same rule applies on every graph. A raw reachability order need not be Eulerian. Even the order of three successive instants on a directed path has a rank-two interval with only one intermediate point.
* A **spectrum** keeps interval and character data with multiplicity. Which endpoints remain named matters. Section 9 gives precise equivalences. Retaining both names already reveals every arc.

For orientation, the incidence convention is the one in [Proudfoot's treatment of KLS functions](https://arxiv.org/abs/1712.01250). The compositional form in §6 follows the bimodule perspective of [Elias and Williamson](https://annals.math.princeton.edu/wp-content/uploads/annals-v180-n3-p06-p.pdf). We give elementary proofs for the particular algebras here. There is no reliance on a general positivity, decomposition, or Hodge theorem.

| Related work in this repository | Interface here |
|---|---|
| [34, §§5–7](../astra_datg34_directed_incidence_hopf_algebras_and_chromatic_symmetric_allq/report.md) | Exact clocks retain parallel paths lost in geodesic ranks. We compare both reverse-chain packing and all tight-interval targets. |
| [43, §4](../astra_datg43_total_positivity_talaska_immanants_quiver_mutation_allq/report.md) | Its KL immanant weights permutations in one matrix. Our KLS kernel lives on clock intervals. The type A KL basis enters separately in §5. |
| [50, §§5–7](../astra_datg50_directed_braids_yang_baxter_quandles_skew_braces_allq/report.md) | The operators mix resolved paths, with no assumption of an endpoint-preserving set-theoretic switch on every graph. Section 8 specifies the restrictions needed for a strict comparison. |
| [58, §§1,4](../astra_datg58_directed_rep_stability_fi_modules_config_spaces_allq/report.md) | Walks and directed flags give different restriction rules. We use their clock fibers and flag intervals without requiring that deleting a middle vertex preserves a path. |
| [80, §§6–7](../astra_datg80_directed_gct_perm_det_immanants_abp_allq/report.md) | We compare both pointed-character tests and the exterior test. The blindness construction also preserves endpoint series with one root fixed. |

The claims of new criteria refer to the explicit hypotheses and separating classes below. Their final averaging step is (1). No historical priority claim is needed.

## 2. Clock intervals and Eulerian resolutions

### 2.1. The underlying incidence data

For a horizon \(h\), order \((i,x)\), \(0\le i\le h\), by
\[
 (i,x)\le(j,y)\quad\Longleftrightarrow\quad
 i\le j,\qquad (A^{j-i})_{xy}>0 .
 \qquad W_k(x,y)=\{x=x_0\to\cdots\to x_k=y\}.                     \tag{2}
\]
Here \(A^0=I\). Concatenation proves transitivity, and clock monotonicity proves antisymmetry. Covers advance one instant since a longer witness splits. The maximal chains between these endpoints are precisely \(W_{j-i}(x,y)\). For every intermediate instant \(b\), cutting there gives the disjoint union over \(z\) of
\(W_{b-i}(x,z)\times W_{j-b}(z,y)\). Thus the rank is elapsed time and the number of witnesses is the indicated matrix entry.

At a source \(x\) use also the Boolean lattice on the reachable pairs \((k,y)\), \(1\le k\le q\), with atoms labeled by their full witness sets. Forgetting the clocks gives the Boolean lattice on the radius-\(q\) punctured forward ball, obtained by taking unions of all atoms with a common destination. Both have canonical reverse versions. Neither requires an induced ball to be acyclic.

An **acyclic cut** here keeps an inclusion-maximal vertex set \(C\) inducing a DAG, equivalently removes a minimal feedback vertex set. Use (2) again in \(D[C]\). We also keep the inclusion orders of all acyclic sets and of all directed flags. A flag is a subset admitting an ordering in which every earlier letter sends an arc to each later one. This order is unique because the graph is oriented. Both set families are hereditary, so every interval \([S,T]\) is the Boolean lattice on \(T\setminus S\). For each size one may also take the whole set of flags of that size as a choice set. These conventions distinguish maximality from maximum cardinality.

For any of these finite posets the incidence product is
\[
 (f*h)_{xy}=\sum_{x\le z\le y} f_{xz}h_{zy},\quad
 \overline f_{xy}=t^{\rho(x,y)} f_{xy}(t^{-1}),\quad
 \rho(x,y)=\operatorname{rank}(y)-\operatorname{rank}(x).            \tag{3}
\]
Associativity is summation over two ordered intermediate elements. The diagonal delta is the identity and rank additivity makes the bar multiplicative on Laurent entries.

### 2.2. Resolving parallel choices

For a finite set \(S\) put one copy of \(B_3\), the Boolean lattice of subsets of three positions, on each letter of \(\{*\}\sqcup S\). Identify their minima and their maxima, with no other comparisons between copies. Write \(L(S)=L_{3,1+|S|}\), and similarly \(L_{b,r}\) for \(r\) copies of \(B_b\), \(b\ge2\). The three positions may be read as the entrance, the chosen route and the exit. The idle copy supplies a reference even at an empty clock. For a pointed nonempty set use its distinguished member as the reference, so that the number of copies is \(|S|\). This last convention will be used for a path and its alternatives.

Elements on distinct open branches have meet the bottom and join the top. Within a branch use the Boolean operations. This proves the lattice assertion. Bijections transport these constructions without ordering the routes. Our Eulerian window intervals are these lattices for \(S=W_k(x,y)\), including empty fibers, their products over specified clocks, Boolean reachability and flag intervals, and all subintervals. Products may for example assemble every clock of a fixed endpoint pair into one interval. This gives a family indexed by the original clocks, with a separate incidence algebra on each resolved interval. We do not assume that unrelated resolutions glue into the original order (2).

### Theorem 1. Both KLS functions and the first return

An interval of a product has Boolean factors of total rank \(a\) and whole parallel factors \(L_{3,1+s_i}\). Put \(N=a+3l\) for \(l\) whole factors. Then the kernel, right and left KLS functions and \(Z\)-function on the interval are
\[
 \begin{split}
 R&=(t-1)^N,\qquad P^R=P^L=\prod_{i=1}^l(1+3s_i t),\\
 Z&=(1+t)^a\prod_{i=1}^l\big((1+t)^3+6s_i t(1+t)\big),\\
 Z&=\sum_h\gamma_h t^h(1+t)^{N-2h},\qquad
 \sum_h\gamma_h z^h=\prod_i(1+6s_i z).
 \end{split}                                                        \tag{4}
\]
These are unnormalized incidence \(R\)-polynomials. In particular their signs are alternating. For the unpointed single clock \(s=|W_k(x,y)|\),
\[
 [t]P=3(A^k)_{xy},\qquad [t]Z-3=6(A^k)_{xy}.
                                                                         \tag{5}
\]
The first positive diagonal excess, minimized over vertices and positive times, occurs exactly at girth. Consequently the vanishing test through \(q\) is equivalent to \(q\)-freeness.

**Proof.** Every proper subinterval of \(L_{b,r}\) is Boolean. The alternating rank sum of the full interval is \((1-r)(1+(-1)^b)\) by the binomial theorem. Hence \(b=3\) gives Eulerian intervals, meaning equal numbers of even and odd ranks in every nontrivial interval. Alternating sums multiply under products. On each interval \(\overline R=(-1)^N R\), so \(R*\overline R=\overline R*R=1\) by this cancellation, where \(1\) is the incidence identity.

Use diagonal entries one, degrees strictly below half the rank off the diagonal, and
\[
 \overline {P^R}=R*P^R,\qquad
 \overline {P^L}=P^L*R,\qquad
 Z=\overline {P^L}*P^R=P^L*\overline {P^R}.                         \tag{6}
\]
For a positive rank \(b\), the coefficients below \(b/2\) of \(\overline P-P\) are exactly the negatives of those of \(P\). This proves inductive uniqueness. Boolean intervals have \(P=1\) by the binomial expansion of \(t^b\), and \(Z=(1+t)^b\). On a whole odd parallel factor either recursion requires
\[
 \overline P-P=r(t^b-1)+(1-r)(t-1)^b.                                \tag{7}
\]
Indeed all internal terms use proper Boolean intervals and have multiplicity \(r\binom bj\) at rank \(j\). The right side is anti-palindromic, so the lower coefficients give an actual solution. At \(b=3\) it is \(P=1+3(r-1)t\). In (6) the endpoints contribute \(P+\overline P\) and internal ranks contribute \(r\sum_{0<j<b}\binom bj t^j\). This gives (4) on each factor. Coordinatewise multiplication solves (6) on products because all sums separate and the strict degree bound survives on a nontrivial product. Equation (5) and the first-return assertion follow from (2). \(\square\)

### Theorem 2. Sharp shape laws

In (4) the \(P\)- and \(Z\)-coefficients are nonnegative and unimodal. All roots are real and negative. The \(Z\)-sequence increases strictly up to the middle, with the two middle entries equal in odd rank. Each factor with \(s_i>0\) splits two roots off \(-1\), one on each side. The multiplicity of \(-1\) is exactly \(N-2|\{i:s_i>0\}|\).

The choice of rank three has a sharp boundary among parallel Boolean lattices with \(r>1\). Even ranks fail the Eulerian condition. In odd rank \(b=2k+1\ge5\) one has
\[
 P=1+(r-1)\sum_{j=1}^k(-1)^{j+1}\binom bj t^j,\quad
 \frac{Z_j}{\binom bj}=
 \begin{cases}2r-1&\min(j,b-j)\text{ odd},\\1&\text{otherwise}.\end{cases} \tag{8}
\]
Here \(P\) has a negative coefficient, \(Z\) fails real-rootedness, and \(Z\) is unimodal precisely for \((b,r)=(7,2)\).

**Proof.** Each cubic in (4) is \((1+t)(1+(2+6s)t+t^2)\). The quadratic formula and product of the roots prove the root statements. Strict growth of \(Z\) follows from its centered binomial expansion with \(\gamma_0=1\). For \(P\), multiplication by \(1+ct\), \(c>0\), preserves log-concavity without internal zeros. Indeed the difference of the central square and the product of its neighbors in the output has coefficients in \(1,c,c^2\) equal to the old differences at \(j,j-1\) in the outer positions and \(p_jp_{j-1}-p_{j-2}p_{j+1}\) in the middle. The latter is nonnegative by nonincreasing successive ratios, with zero extension at the ends. This proves unimodality by induction.

The alternating sum already proves the even obstruction. Equations (7) and (6) give (8). If \(Z\) were real-rooted, its positive coefficients and nonzero constant would put every root below zero. By Rolle's theorem the same holds for \(Z'\), counting multiplicities. For a degree \(m\ge2\) polynomial \(a_0\prod(1+c_i t)\) with positive \(c_i\), the sum of squared pair differences gives \((a_1/m)^2\ge a_0a_2/\binom m2\). Applied to \(Z'\) this says \(b_2^2\ge b_1b_3\) for \(b_j=Z_j/\binom bj\), contradicted by (8). For unimodality only steps to even \(j\le k\) are in doubt. The required ratio is \((b-j+1)/(j(2r-1))\ge1\), hardest at the last even \(j\). For even \(k\), \((k+2)/k<3\). For odd \(k\ge3\), \((k+3)/(k-1)\le3\), with equality only at three. This proves the classification. \(\square\)

## 3. Flag indices and closed graph formulas

### Theorem 3. A positive Cartesian recursion

For rank \(N>0\) let \(f_S\) count chains using precisely the internal ranks \(S\subseteq[1,N-1]\), with both endpoints implicit. Define
\[
 \Psi=\sum_S f_S u_1\cdots u_{N-1},\quad
 u_i=\begin{cases}\mathbf b&i\in S,\\\mathbf a-\mathbf b&i\notin S,\end{cases}
 \quad \mathbf c=\mathbf a+\mathbf b,\quad
 \mathbf d=\mathbf a\mathbf b+\mathbf b\mathbf a.                    \tag{9}
\]
The letters do not commute. A point is assigned index one separately. Every interval in Theorem 1 has an integral nonnegative \(\mathbf{cd}\)-index. In particular
\[
 \Psi(B_1)=1,\qquad \Psi(L_{3,1+s})=\mathbf c^2+(1+3s)\mathbf d.       \tag{10}
\]
Here are two exact algorithms for products.

1. For each rank in \(S\) choose a vector of coordinate ranks with the prescribed sum, weakly increasing in each coordinate along the chain. In a factor \(L_{b,r}\), including \(r=1\), adjoin ranks zero and \(b\). For successive differences \(e_j\), use \(b!/\prod_j e_j!\), multiplied by \(r\) if any internal rank occurs there. Sum products of these numbers over the vectors to obtain \(f_S\).
2. To compute directly in \(\mathbf{cd}\), suppress boldface temporarily and work modulo \(z^4\) with \(z\) central. Put
\[
 W=z+cz^2/2+dz^3/2,\qquad
 V=1+cz+(c^2+d)z^2/2+(cd+dc)z^3/2,\quad
 J_k(u)=[z^k]u(c+Wd,Vd)V.                                           \tag{11}
\]
Starting with any one positive-rank factor, adjoining \(B_1\) applies \(J_1\). Adjoining \(L_{3,1+s}\) applies \(J_1^3+6sJ_3\). Split Boolean factors into copies of \(B_1\).

**Proof.** In a coordinate any chain that uses an internal point stays on a single branch. Successive differences assign the \(b\) positions to successive additions, proving the first rule.

For the second rule label a Boolean cover by the position added, using labels \(1,2,\ldots\). On one branch of \(L_{3,r}\) do the same. On every extra branch give the bottom and top edges label 2, and alternately label the six edges between ranks one and two by 1 and 3 around their incidence hexagon. Inside a rank-two interval exactly one of the two chains increases. An extra branch has no increasing full chain. Thus every interval has a unique increasing refinement. On products put all labels of each new factor above all earlier labels. Increasing refinements then take the coordinates in order. Consecutive labels on a maximal chain are distinct.

For any \(S\), refining each gap increasingly identifies the counted chains with maximal chains whose descent set is contained in \(S\). In (9), summing over the optional positions replaces \((a-b)+b\) by \(a\), so \(\Psi\) enumerates descent words with \(b\) at descents and \(a\) elsewhere. The six orders of three distinct letters give \(a^2+2ab+2ba+b^2\), and each extra branch adds \(3(ab+ba)\). This proves (10).

To shuffle in new larger labels, write \(A_*=1+Wb,\ B_*=1+aW\) and let \(\Phi\) send \(a,b\) to \(a+aWb,b+aWb\), respectively. The expression \(A_*\Phi(u)B_*\) allows inserted runs at the beginning, the internal comparisons and the end. An internal run erases the old comparison and inserts an ascent, the run's own word and a descent. At the two ends only one new comparison is made. The coefficient of \(z\) counts a single insertion. Twice the coefficient of \(z^3\) counts insertion of three letters with the two internal words \(ab,ba\), each once. For one run the weight is \(d\), for a double and a singleton the two possibilities on the double sum to \(c\), and for three singletons there are two possibilities. This accounts for every placement with its multiplicity.

The conversion to (11) uses the following identities through degree three in \(z\).
\[
 A_*B_*=V,\qquad A_*\Phi(c)=(c+Wd)A_*,\qquad
 A_*\Phi(d)=VdA_* .                                                  \tag{12}
\]
For detail, \(A_*B_*=1+Wb+aW+WbaW\). Its positive coefficients are \(c,(cb+ac+2ba)/2,(db+ad+cba+bac)/2\), which give \(V\). For the second identity the difference expands to
\(2aWb+Wbc-cWb-Wd+2WbaWb-WdWb\).
Using \(c=a+b\) this is
\(([a-b,W]+W(ba-ab)W)b\), with \([x,y]=xy-yx\).
Since \([a-b,c]=2(ab-ba)\) and \([a-b,d]=a^2b+ab^2-ba^2-b^2a\), its coefficients vanish through degree three. For the last identity, from \(\Phi(a)=aA_*\), \(\Phi(b)=B_*b\) one gets
\[
 A_*\Phi(d)=A_*aVb+VbaA_*,\qquad
 A_*aVb-VabA_*=A_*a\{Vb-(1+Wa)bA_*\}.
\]
The braces equal \(\big([a-b,W]+W(ba-ab)W\big)b\) by expanding \(V=(1+Wb)(1+aW)\). This proves (12). Thus \(A_*\Phi(u)B_*=u(c+Wd,Vd)V\). Inserting the ordinary Boolean branch is three successive single insertions. The remaining \(3s\) copies of \(d\) give the other term of the rule. All coefficients in (11) are nonnegative. Integrality follows by triangularity. Under lexicographic order \(a>b\) the leading words of \(c,d\) are \(a,ab\) with coefficient one, and concatenations decode uniquely by pairing each \(b\) with the preceding \(a\). Successively subtract the largest remaining leading term from the integral \(ab\)-index. This also proves uniqueness. \(\square\)

For example, a two-clock product with \(s_1=1,s_2=2\) gives
\[
 \begin{split}
 Z&=1+24t+159t^2+272t^3+159t^4+24t^5+t^6,\\
 \Psi&=c^5+13(c^3d+dc^3)+54(cdc^2+c^2dc)+93(cd^2+d^2c)+82dcd.
 \end{split}                                                        \tag{13}
\]
For a direct calculation use \(u=c^2+4d\) in (11) and take \(J_1^3u+12J_3u\). The \(ab\)-index in this and every formula is obtained by the two substitutions in (9).

### Theorem 4. Tight intervals and cyclic towers

For \(d,m\ge1\) write \(T_d=I(qd+1,d)\), with steps \(1,\ldots,d\) on \(\mathbb Z_{qd+1}\), and \(D_m=C_g^{\circ m}=C_g[D_{m-1},\ldots,D_{m-1}]\), \(D_0\) one point. Substitution uses all arcs from one child to another on a base arc and keeps the child digraphs internally. Put \(b_h=g^h,\ e_h=(b_h-1)/q\). With \(k\ge1\) and \(a\) the least nonnegative representative of \(y-x\) on \(T_d\), the following are the inputs \(s\) for (4) and (10).

| Clock | \(T_d\), \(n=qd+1\) | \(D_m\), \(n=g^m\) |
|---|---|---|
| \(x\to y\) in \(k\le q\) steps | \([z^a]\, (z+\cdots+z^d)^k\) | \(0\) for \(x=y\), otherwise (14) |
| Fixed start, free end | \(d^k\) | \(e_m^k\) |
| First positive diagonal, \(k=g\) | \(\binom{q+d-1}{q}\) | \(\sum_{h=0}^{m-1}g^{hq}\) |
| Number of maximal acyclic cuts | \(n\) | \(g^{1+q+\cdots+q^{m-1}}\) |
| Size of each such cut | \(n-d\) | \(q^m\) |

For distinct words \(x,y\) of length \(m\) over \(\mathbb Z_g\), let the first differing letter have \(h\) letters on its right and forward cyclic difference \(a\in[1,q]\). Then
\[
 s=\begin{cases}
 0& k<a,\\
 \binom{k}{a}b_h^{a-1}e_h^{\,k-a}&a\le k\le q.
 \end{cases}                                                        \tag{14}
\]
Use \(0^0=1\). The flag enumerator \(F(z)=\sum_{S\text{ flag}}z^{|S|}\) is
\[
 F_{T_d}=1+nz(1+z)^d,\qquad F_0=1+z,\qquad
 F_m=1+g(F_{m-1}-1)+g(F_{m-1}-1)^2.                                 \tag{15}
\]

**Proof.** On \(T_d\) any walk through time \(q\) advances between \(k\) and \(kd<n\), so there is no wrap in the displacement. Every integer there occurs by distributing at most \(d-1\) extra units to each step. At time \(g\) the only positive multiple possible is \(n\), since \(gd<2n\). The deficits from all steps \(d\) sum to \(d-1\), giving the displayed binomial by inserting \(g-1\) separators. At arbitrary later times sum the coefficients with exponents congruent to \(a\).

In the tower an arc changes its first altered letter by \(+1\) and resets its suffix freely. Choosing this letter gives degree \(\sum_{h<m}g^h=e_m\) in both directions. The earliest letter ever altered cannot return in fewer than \(g\) steps. For (14) it must therefore be the first difference and change exactly \(a\) times. Choose the instants of change. On suffixes each such move has matrix \(J\) of all ones, and every intervening step has matrix \(A_h\) of \(D_h\). Since \(JA_h=A_hJ=e_hJ\) and \(J^2=b_hJ\), this gives (14). For a first return all \(g\) changes must be at that earliest letter. There are \(b_h^{g-1}\) choices of internal suffixes and a prescribed final suffix. Sum over letters. Thus both families have first return exactly \(g\), and (5) changes there for every vertex.

A nonempty subset on \(T_d\) is acyclic exactly when it has a cyclic gap greater than \(d\) between consecutive members, counting a singleton gap as \(n\). Small gaps give a cycle, and a larger gap cuts every possible arc into forward order. A maximal set therefore omits exactly \(d\) consecutive vertices, and every such omission is maximal. Linearize the retained interval. The clock counts there are the same coefficient formula with ordinary nonnegative displacement, zero for negative displacement. A flag is specified by its unique first vertex and an arbitrary subset of its next \(d\) vertices, which proves (15) there.

For any substitution a set is acyclic exactly when each child intersection and the support on the base are acyclic. A base cycle lifts by one representative in each occupied child. A cycle crossing children compresses to a positive closed base walk. Thus maximality requires a maximal base support and maximal cuts in the occupied children, since a missing admissible child could supply one vertex. On a directed cycle this omits one child and retains \(q\) maximal cuts. The size and number follow by induction. To compute a cut clock in a tower, order its \(q\) occupied children linearly after the gap. In one child use its cut count recursively. From child \(i\) to later \(j\), sum over nonnegative run lengths \(k_i+\cdots+k_j=k-(j-i)\) the product of the first child's row sum, all internal children's total sums and the final child's column sum at these lengths. A return to an earlier child is impossible. This is the unique decomposition by crossings. At the bottom a point has only the zero clock. A tower flag can occupy one child or two consecutive children, since a directed cycle has no transitive triple and its adjacent pairs are directed. The two internal flags concatenate in the latter case. This proves (15) and the cut formulas. \(\square\)

These evaluations also determine all Boolean reachable-set ranks. For example the exact \(k\)-th support size at \(T_d\) through time \(q\) is \(k(d-1)+1\). In the tower sum \(b_h\) over pairs \((h,a)\) with (14) positive. For the punctured ball through time \(q\) the rank is \(n-1\) in either family, by the displacement ranges or by taking \(k=a\).

## 4. Substitution before taking characters

### Theorem 5. Exact transfer with open paths

Let \(D=G[H_i]\) for arbitrary nonempty heterogeneous children. A positive walk that crosses children and returns induces a closed walk on \(G\) of length its number of crossings. Conversely any base cycle lifts without extra steps. Thus the girth is the minimum of the base and child girths. These operations preserve the cutoff.

Use the formal series \(K_i(z)=\sum_{r\ge0}z^r A_i^r\), the block diagonal \(K=\bigoplus_i K_i\), and \(J_G\) with off-diagonal rectangular all-one blocks for base arcs and zeros elsewhere. Then
\[
 \sum_{r\ge0}z^r A_D^r=K\sum_{b\ge0}(zJ_G K)^b.                       \tag{16}
\]
In the summand with itinerary \(i_0,\ldots,i_b\), \(b>0\), the endpoint entry is
\[
 z^b(K_{i_0}\mathbf1)_x
 \left(\prod_{a=1}^{b-1}\mathbf1^\top K_{i_a}\mathbf1\right)
 (\mathbf1^\top K_{i_b})_y.                                         \tag{17}
\]
In particular revisiting one child generally contributes several factors. Through time \(q\) in a free substitution the itinerary has no repeats. For simple paths at arbitrary lengths one can additionally put a variable on each visited vertex, counting the starting vertex once and every next vertex on arrival, and set its square to zero. This kills exactly the nonsimple words.

A partial cover is a disjoint collection of directed cycles, permitting unused vertices. The empty collection is included. For a full cover disallow unused vertices. Use the following child states.

* Select disjoint internal cycles and disjoint nonempty directed paths, allowing singleton paths. Other vertices are unused.
* Retain the cycle supports and give each path a distinct name, its child and its vertex support. For a chosen tuple of states let \(\mathcal B\) be the set of named paths and \(i(B)\) the child of \(B\).

The cover polynomial in cycle variables \(u_\ell\) is
\[
 \sum_{\text{tuples of states}}\ \prod_{\text{internal }C}u_{|C|}
 \sum_{\substack{\pi\in\mathrm{Sym}(\mathcal B)\\
                  i(B)\to i(\pi B)\ \forall B}}
 \ \prod_{J\text{ orbit of }\pi}u_{\sum_{B\in J}|B|}.                 \tag{18}
\]
Sum over actual cycles and paths, retaining multiplicities when supports agree. The paths themselves serve as names. There is no factorial divisor. One can replace each size variable by a variable for the union of the indicated supports.

**Proof.** Cut a walk at every crossing. Each resulting run is a child walk of possibly zero edges. Concatenation is unique, and multiplying rectangular one matrices sums the two free endpoints of each join independently. This proves (16)–(17). The square-zero refinement follows by recording each occurrence exactly once.

Cut the cross edges in every covering cycle. Pure internal cycles remain intact. Each other component becomes a collection of paths with one entrance and one exit apiece. The erased edges define the indicated permutation. Conversely the complete joins realize its specified exits and entrances uniquely for the given paths. Each orbit becomes one cycle, proving (18). The same bijection marks individual positions, cycle memberships and flags of selected components. To iterate with open child states, permit a partial injection in place of \(\pi\). Each open chain of blocks concatenates to a new path and each closed orbit to an internal cycle. Mark omitted vertices separately. This gives exactly the states needed at the next level. Cutting at two nested levels in either order gives identical original runs with their boundary edges, proving associativity. A singleton is the substitution unit.

For flags one needs only the base flags and the nonempty child flags on their occupied positions. Comparability across children forces all of one child to precede all of the other, so the series is \(\sum_{S\text{ base flag}}\prod_{i\in S}(F_i-1)\). Maximal acyclic cuts were treated in Theorem 4. These rules, followed by (4), (11) and the character calculations below, give the full substitution algorithm. In particular one retains boundary data until after joining. \(\square\)

## 5. Directed Hecke modules and the surviving KL cells

### 5.1. What the generators act on

Use a fiber \(\mathcal F\) of actual routes with a fixed clock and endpoints, or routes with just the start fixed, or partial covers of a fixed cycle type. One can refine a cover fiber by the individual cycle supports. Other useful fibers are whole flag classes and ordered continuations of a path. Put \(n=|\mathcal F|\). The free space on these objects has one basis vector per object. An enumeration identifies it with \(E_n\) below. Changing enumeration simultaneously conjugates every operator. Equivalently one may carry the space of all frames, taking the indicated matrices in each frame. Only the isomorphism class and traces of this action are canonical without a chosen ordering.

One can also keep the underlying object fixed and mark one of \(n\) positions, for instance the steps of a walk or the components of a cover. This gives one copy of the same \(E_n\) per object. A sum over fibers of equal size uses the diagonal action of one algebra. For unequal sizes we keep the family graded by \(n\). Empty fibers have zero space and a singleton has only the unit action. This convention specifies the precise path and cover representations being calculated. In particular an adjacent generator on a fiber of routes may change the entire route.

Use \(H_n(t)\) generated by \(T_i\), \(1\le i<n\), with far commutation, adjacent braid and \((T_i-t)(T_i+1)=0\). On \(E_n\) set
\[
 T_i f_j=
 \begin{cases}
 f_{i+1}& j=i,\\
 t f_i+(t-1)f_{i+1}&j=i+1,\\
 t f_j&\text{otherwise}.
 \end{cases}                                                        \tag{19}
\]
For a formal invertible \(v\) put \(t=v^2\), \(h_i=-T_i/v\), \(U_i=h_i+v\), \(\delta=v+v^{-1}\). The variable \(v\) here is unrelated to the game value.

### Theorem 6. The action, its traces and the zero specialization

The \(U_i\) give a representation of \(TL_n(\delta)\) with \(U_i^2=\delta U_i\), \(U_iU_{i\pm1}U_i=U_i\) and far commutation. Formula (19) gives the Hecke action including \(t=0\), where \(\pi_i=-T_i\) are idempotent braid generators of the 0-Hecke algebra. For an index word \(J=(j_1,\ldots,j_b)\) define \(L(\varnothing)=n\) and otherwise use the cyclic product
\[
 L(J)=\prod_{a=1}^b c_{j_a j_{a+1}},\quad j_{b+1}=j_1,\qquad
 c_{ij}=
 \begin{cases}\delta&i=j,\\1&|i-j|=1,\\0&|i-j|>1.\end{cases}
 \qquad
 \operatorname{tr}U_J=L(J),\quad
 \operatorname{tr}T_J=\sum_{S\subseteq[b]}(-1)^{|S|}v^{2b-|S|}L(J|_S).
                                                                         \tag{20}
\]
Read a subword in its original order. For nonempty \(J\) the trace of \(\pi_J\) equals one for a constant word and zero otherwise.

**Proof.** Use the ordered basis and vectors
\[
 m_j=(-1/v)^{j-1} f_j,\qquad r_i=m_{i+1}+v m_i .
\]
From (19), \(U_i m_i=r_i\), \(U_i m_{i+1}=v^{-1}r_i\) and the other \(m_j\) go to zero. Thus \(U_i=r_i\lambda_i\) for a covector with \(\lambda_i(r_j)=c_{ij}\). This proves the TL relations and the first trace by rank-one multiplication. Expanding \(T_i=v^2-vU_i\) gives the other trace and the quadratic. For adjacent \(U,V\), the braid difference for \(v-U,v-V\) is
\((-v^2+v\delta-1)(U-V)=0\) by the three TL relations. Far commutation is immediate. Polynomiality of (19) extends the identities to zero. There \(\pi_i\) maps \(f_i\) to \(-f_{i+1}\), \(f_{i+1}\) to itself and the rest to zero. These matrices are triangular with one diagonal 1 at position \(i+1\), proving the final assertion. \(\square\)

### Theorem 7. Exact left cells on the fibers

Use the KL normalization with bar-invariant \(C_i=h_i+v\). For \(n\ge2\) precisely the following two left cells of the symmetric group survive the cyclic projection to \(E_n\).
\[
 \{1\},\qquad \{s_1,\ s_2s_1,\ \ldots,\ s_{n-1}\cdots s_1\}.            \tag{21}
\]
Their images are \(m_1\) and the \(r_i\), respectively. The second cell spans a submodule. Its character on \(U_J\) for nonempty \(J\) is \(L(J)\) and on the identity is \(n-1\). The quotient is the character \(T_i=t\). Over \(\mathbb Q(v)\) these two modules are simple and split. Thus a marked \(n\)-position fiber with \(b\) underlying objects has each listed cell \(b\) times. On a bare fiber of \(n\) objects each occurs once. The statement is about characteristic-zero KL cells before specialization. A cell filtration need not split at a singular parameter.

**Proof of the KL assertion.** We include the necessary regular-algebra argument to justify that these are genuine left cells. On the free module with basis \(b_w\), \(w\in S_n\), let
\[
 h_i b_w=b_{s_iw}+\eta[\ell(s_iw)<\ell(w)]b_w,\qquad \eta=v^{-1}-v,  \tag{22}
\]
with \(\ell\) inversion number, and define right operators by right swaps. A left swap interchanges two consecutive values, a right swap two consecutive places. The descent tests are unchanged by the other swap unless those values occupy exactly those places. In that exceptional case the operators coincide on the two-dimensional pair. Hence left and right actions commute. Every permutation is obtained from the identity by successive inversion-increasing swaps, by reversing a sort of adjacent descents. Therefore a left operator in the generated algebra is determined by its vector on \(b_1\), since it commutes with all right operators. The quadratic follows on each pair. The two sides of the braid and of far commutation agree on \(b_1\), being reduced expressions for the same permutation, so agree everywhere. Likewise each reduced word for \(w\) gives the same operator \(h_w\). These operators form a basis by evaluation on \(b_1\).

For clarity this regular construction realizes the presentation. Any two reduced adjacent-swap expressions are connected by commuting and braid moves. Induct on length, comparing their final swaps \(i,j\). If the swaps agree, cancel the common end. Two distinct descents in disjoint places can be removed in either order, so induction on each prefix connects the given expressions to the two orders with a common shorter prefix. At neighboring descents the three entries decrease. Sorting them removes three inversions by either \(iji\) or \(jij\). Again apply induction to the shorter prefixes before the final swap and then use that braid. A product appending a descent can consequently use an expression already ending in that swap and reduce by the quadratic. This proves spanning in the presentation and establishes the identification.

The semilinear bar \(v\mapsto v^{-1}\), \(h_i\mapsto h_i^{-1}=h_i-\eta\) preserves the relations and is an involution. Expanding a reduced word shows that \(\overline{h_w}-h_w\) uses only shorter terms. The KL element \(C_w\) is the unique bar-fixed element with leading \(h_w\) and shorter coefficients in \(v\mathbb Z[v]\). To see existence, begin with the product of the \(C_i\) along a reduced word, and handle lower terms in decreasing length. For coefficient \(\sum a_jv^j\) at \(h_x\), subtract
\[
 \left(a_0+\sum_{j<0}a_j(v^j+v^{-j})\right)C_x.                      \tag{23}
\]
Induction supplies these shorter elements. A longest coefficient in a difference of two answers would be bar-fixed in \(v\mathbb Z[v]\), hence zero. This triangular characterization also gives the usual Bruhat support. In a reduced adjacent-swap word a pair of letters crosses at most once since each step creates an inversion. If a subsequent swap decreases length, delete the previous crossing of that pair from the reduced prefix. This interchanges their subsequent trajectories, giving exactly the permutation after the decreasing swap. Inductively any subword reduces to a reduced subword by deletion. The standard products above use only such subwords, and (23) may use their reduced subexpressions recursively.

Fix a right swap \(j\). In the two-term pairs \(h_x,h_{xs_j}\) with an ascent at \(x\), the right \(h_j\)-eigenspace for \(v^{-1}\) is spanned by \(h_{xs_j}+v h_x\). For any \(w\) with this descent the element \(C_w\) belongs to the eigenspace. Start (23) with \(C_{ws_j}C_j\), which already lies there. At a lower descent, corrections remain there by induction. At a lower ascent \(x\) the coefficient is \(v\) times that at \(xs_j\), already corrected or the leading coefficient one. It needs no correction. This proves the assertion.

Project the regular left module by \(H\mapsto Hm_1\). Every \(C_w\) having a right descent \(j\ge2\) vanishes, since \(h_jm_1=-v m_1\) while \(C_wh_j=v^{-1}C_w\). The remaining permutations have their last \(n-1\) entries increasing, giving exactly (21). Along \(s_i\cdots s_1\) every subword is reduced. Indeed a simple swap not previously used acts across a still uncrossed boundary between the two initial sets of places. The product \(C_i\cdots C_1\) is therefore already triangular with strictly positive powers below its leading term. It maps to \(r_i\) by Theorem 6. Along with \(m_1\) these images are a basis, so the killed KL vectors span exactly the kernel.

By definition left cells are the strongly connected components of the arrows \(w\to y\) for a nonzero \(C_y\)-coefficient in some \(C_iC_w\). The kernel has no arrows back to the survivors. In the quotient the \(r_i\) have both arrows between neighbors and no route back to \(m_1\). This proves (21) in the full group. The traces follow from Theorem 6. Finally \((c_{ij})_{1\le i,j<n}\) has determinant monic of degree \(n-1\) in \(\delta\) by diagonal expansion. Any nonzero vector of the second cell space therefore hits some \(r_i\) under a generator, and then all its neighbors. This proves simplicity. The common kernel of the \(\lambda_i\) is a complementary line, giving the split. \(\square\)

Equations (16)–(18) compute the sizes of each input fiber in a substitution. Applying (19)–(21) to those sizes computes all required cells and characters. If actual matrices are desired, order the run records lexicographically after choosing child orders and use the bijections of Theorem 5. Iterating with other orders changes the matrices by simultaneous conjugation. This also explains the information lost by passing to characters.

## 6. Local Bott–Samelson forms and Hodge–Riemann signs

Here a local form is a matrix of compositions from a fixed bimodule into a resolution and back, relative to the indicated trace adjoints. We first construct the maps over polynomial rings and then pass to numerical multiplicity spaces. This gives a combinatorial Soergel model with specified grading shifts. It does not identify a singular variety attached to an arbitrary digraph or assert that KLS positivity for arbitrary posets follows from Soergel theory.

### 6.1. Two elementary calculations

Use polynomial degree one and write \(B_s=R\otimes_{R^s}R\) for the unshifted reflection bimodule. Juxtaposition of bimodules means tensor over \(R\). A word in the \(B_s\) is a Bott–Samelson bimodule. We specify all degrees on multiplicity spaces directly.

First take \(R=\mathbb Q[x]\), \(s(x)=-x\). The invariant ring is \(\mathbb Q[x^2]\). Write \(\partial(f)=(f(x)-f(-x))/(2x)\), the odd coefficient over the invariants. In \(B_s^{m+1}\) there are \(m\) intermediate polynomial slots. For \(J\subseteq[m]\) send \(a\otimes b\in B_s\) to the tensor with outside factors \(a,b\) and \(x^{[j\in J]}\) in slot \(j\). Denote this inclusion by \(i_J\). Define \(p_J\) back by applying \(\partial(x^{[j\in J]}f_j)\) at every middle slot, multiplying the invariant answers into the outside tensor. The maps respect the balancing relations because invariant factors can move between neighboring slots. Since \(1,x\) are a basis over the invariants and \(\partial(1)=\partial(x^2)=0,\partial(x)=1\),
\[
 p_J i_K=[K=J^c]\,\mathrm{id}_{B_s}.
                                                                         \tag{24}
\]
Thus the inclusions give a direct sum decomposition with grading indexed by \(|J|\). The maps back are the adjoints for the product of the trace pairings \((f,h)\mapsto\partial(fh)\) in the middle slots. Reduction modulo positive invariants turns each middle slot into \(\mathbb Q[x]/(x^2)\). Hence the numerical local form is complement pairing on a squarefree basis.

A negative scalar arises already in type \(A_2\). Put \(R=\mathbb Q[x_1,x_2,x_3]\), \(s=(12),\,t=(23)\) in this paragraph only. Write \(\partial_s f=(f-sf)/(x_1-x_2)\) and analogously for \(t\). These are invariant-valued since the numerator vanishes on the reflecting hyperplane and changes sign on reflection. Define
\[
 \begin{split}
 i(a\otimes d)&=a\otimes x_2\otimes1\otimes d
                  -a\otimes1\otimes x_3\otimes d\in B_s B_t B_s,\\
 p(a\otimes b\otimes c\otimes d)&=a\,\partial_s(bc)\otimes d\in B_s,\\
 p i&=\partial_s(x_2-x_3)\,\mathrm{id}_{B_s}=-\mathrm{id}_{B_s}.
 \end{split}                                                        \tag{25}
\]
To see that \(i\) is balanced, \(x_2\otimes1-1\otimes x_3\) commutes with the two outer polynomial actions in \(B_t\). For \(x_1\) this is invariance. With \(u=x_2\otimes1,\ w=1\otimes x_2\) and \(e=x_2+x_3\) movable, the needed product is \((u-w)(u+w-e)=0\), since both satisfy \(X^2-eX+x_2x_3=0\). This also proves the identity for \(x_3=e-x_2\). The map \(p\) respects the middle balance by ordinary multiplication and the outer balances by invariant linearity.

Use the pairing given by multiplication followed on a pure tensor by
\(a\,\partial_s(b\,\partial_t(c\,\partial_s(d)))\), and on \(B_s\) by \(a\,\partial_s(d)\). These traces are balanced by invariant linearity. They are nondegenerate as left-module trace pairings. Indeed over the two-variable symmetric subring \(1,x_i\) are a basis at the swap \((i,i+1)\). Reduction by the monic quadratic above gives spanning, and subtraction after swapping proves independence. The trace matrix in this basis is \(\left(\begin{smallmatrix}0&1\\1&x_i+x_{i+1}\end{smallmatrix}\right)\) with determinant \(-1\). Iterating the corresponding dual bases from the last slot gives nondegeneracy. For adjointness use
\(x_2\partial_t(f)-\partial_t(x_3f)=f\), obtained by expansion. With \(f=c\,\partial_s(dh)\) this reduces the pairing against \(i(1\otimes h)\) to \(a\,\partial_s(bc)\partial_s(dh)\), exactly the pairing against \(p\). This proves (25) as a local intersection form.

### Theorem 8. Directed exchange forms and the score trace

Fix a finite fiber \(S\) of routes, and a graph \(\Gamma\) on these routes specifying the permitted exchanges. For example use the complete graph on all parallel refinements of one clock gap, or join two walks differing at one internal instant. Orient its edges arbitrarily. Take a copy of the target \(B_sB_tB_s\) of the inclusion in (25) for every route, and for an edge \(P\to Q\) use the difference of its two inclusions. If \(B\) is the signed vertex-edge incidence matrix then the numerical composition matrix is
\[
 \mathcal I_\Gamma=-B^\top B,\qquad
 \operatorname{rank}\mathcal I_\Gamma=|S|-c(\Gamma),\qquad
 \operatorname{tr}\mathcal I_\Gamma=-2|E\Gamma|.                       \tag{26}
\]
Here \(c(\Gamma)\) counts components including isolated points. All nonzero signs are negative. In particular take all exchanges on \(S=\{*\}\sqcup W_k(x,y)\) and use three copies of the form. Its rank is \([t]P\) in (5). On the pointed fiber \(W_k(x,y)\ne\varnothing\) with no idle choice the rank is \(3(|W_k|-1)\). Thus both the full clock and the pointed coefficient admit difference-space realizations.

**Proof.** Compositions between different direct summands vanish and the same-summand composition is \(-1\) by (25). This proves the matrix and the trace. Over the reals its negative is the squared Euclidean norm after \(B\). The kernel of \(B^\top\) consists of functions constant on each component, proving the rank and all signs, also over the rationals by ordinary elimination. Consecutive differences along any ordering of a complete fiber of size \(m\) give a basis of the sum-zero space by telescoping. The sign-reversed local matrix has diagonal 2 and adjacent entries \(-1\), with all other entries zero. Its determinant in size \(j\) obeys \(D_j=2D_{j-1}-D_{j-2}\) by last-row expansion, \(D_0=1,D_1=2\), hence \(D_{m-1}=m\). The rank identifications now follow from (4). \(\square\)

For a source \(x\) take the direct sum of the three-copy negative spaces modulo radicals over all one-step targets \(y\). Denote it by \(N_x\). Let \(E_y\) project to target \(y\). Then
\[
 \operatorname{tr}_{N_x} E_y=3A_{xy},\qquad
 v_q(D)=\max_{w\in\Delta_V}\min_x
 \left(w_x+\frac q3\operatorname{tr}_{N_x}\sum_y w_y E_y\right).       \tag{27}
\]
This follows from the rank in (26). It explains why correlating the target projections with their sources will matter.

### Theorem 9. A polarization and every signature

Give the \(Z\)-polynomial in (4) a multiplicity space as follows. For each \(\gamma_h\) use that many copies of the \(N-2h\) middle slots of (24), shift degrees up by \(h\) and give the pairing sign \((-1)^h\). The sign can be implemented by \(h\) independent tensor factors (25) over separate variable sets. More concretely a single parallel factor takes the ordinary three slots together with six shifted one-slot copies per non-idle route. These are two copies of each of the three exchange directions in the basis of differences from the reference, tensored with one slot. The negative exchange space may carry its actual negative Gram matrix. Replacing its positive magnitude by an orthonormal metric over the reals does not affect any signature. The tensor product construction gives (4) by distributing the choices of shifted factors.

In each squarefree summand let \(L\) add one missing position in all possible ways, and \(F\) delete one position in all possible ways. Write \(z_i=[t^i]Z\), \(z_{-1}=0\). For \(0\le i\le N/2\),
\[
 \begin{split}
 &L^{N-2i}:\mathcal H_i\xrightarrow{\sim}\mathcal H_{N-i},\qquad
 \dim\ker(F|_{\mathcal H_i})=z_i-z_{i-1},\\
 &Q_i(u,w)=\langle u,L^{N-2i}w\rangle,\qquad
 \operatorname{sign} Q_i=\sum_{j=0}^i(-1)^j(z_j-z_{j-1}).
 \end{split}                                                        \tag{28}
\]
Here sign is positive dimension minus negative dimension. On the primitive subspace \(\ker F\), \((-1)^iQ_i\) is positive definite. Thus the full positive and negative indices are \((z_i\pm\operatorname{sign}Q_i)/2\). For (13) the successive signatures are \(1,-22,113,0\).

**Proof.** On \(m\) slots, with the squarefree basis orthonormal for an auxiliary positive inner product, \(L^\top=F\). On degree \(j\), \(FL-LF=m-2j\) by cancellation of replacements. Therefore
\(\|Lu\|^2=\|Fu\|^2+(m-2j)\|u\|^2\), proving injectivity below the middle. Orthogonal splitting into \(L\) of the preceding level and \(\ker F\) gives the primitive dimensions. For primitive \(u\) in degree \(j\), commuting \(F\) through the product gives
\[
 F L^d u=d(m-2j-d+1)L^{d-1}u.                                      \tag{29}
\]
This follows by summing \(m-2(j+a)\) for \(0\le a<d\). Taking norms proves the resulting string is nonzero through \(d=m-2j\) for nonzero \(u\) and ends there. Different primitive degrees give orthogonal strings on each level for the auxiliary product by moving powers to the other side using \(F\). They fill the lower levels by splitting and the upper ones by binomial symmetry. This proves the isomorphisms and identifies \(\ker F\) below the middle also with \(\ker L^{m-2j+1}\) on degree \(j\).

For \(u=\sum_{|J|=j}u_J e_J\) primitive, \(\sum_{J\supseteq T}u_J=0\) for \(|T|<j\), by the coefficients of \(F^{j-|T|}u\). For \(|K|=j\), the coefficient at \(e_{K^c}\) of \(L^{m-2j}u/(m-2j)!\) is
\[
 \sum_{J\cap K=\varnothing}u_J
   =\sum_{T\subseteq K}(-1)^{|T|}\sum_{J\supseteq T}u_J=(-1)^j u_K. \tag{30}
\]
Complement pairing now gives the signed factorial times the positive auxiliary product. The shift adds sign \((-1)^h\) to give \((-1)^{j+h}\) in the actual degree. Multiplication by \(L\) is self-adjoint for complement pairing. Primitive strings of distinct starting degrees are orthogonal for \(Q_i\) too, since moving all powers toward the later primitive exceeds its string length. Moving them within one string reduces the form to its primitive form. Summing the signs proves (28). \(\square\)

In rank three the primitive dimension in degree one is \(2+6s\). Thus the first *excess* above two is a return detector on diagonal clocks. The model uses a direct sum of explicit bimodule forms. The Hodge–Riemann signs hold after quotienting the radicals in (26). The original exchange forms are negative semidefinite.

## 7. Two weighted all-\(q\) criteria

### 7.1. Two operations on the short resolution

For a selected edge \(x\to y\) take the Boolean resolution on the other exits from \(x\). Its graded trace at \(t=u-1\) is \(u^{d_x-1}\) by (4). At \(u=0\) this is the alternating slot sum, zero when one can toggle any unused exit. Keeping \(u\) variable records how many independent toggles there are. Write \(m_{xz}=|W_2(x,z)|\).

**Test A uses parallel paths.** At an actual path \(x\to y\to z\) use both unused-exit resolutions, and point the fiber \(W_2(x,z)\) at that path. Its pointed \(P(1)\) is one plus the rank of three exchange forms (26). Take that many copies of the two-slot-set trace.

**Test B uses a sign cell.** After a selected first step \(x\to y\) take all pairs of distinct continuations \(y\to z,y\to z'\). For each unordered pair the two orders form \(E_2\). Project by \(U_1/\delta\) over \(\mathbb Q(v)\). By (20) this is an idempotent of trace one, with \(T_1=-1\) on its image. At \(v=1\) it is the ordinary antisymmetrizer. Sum its trace tensored with the first unused-exit resolution. The line is spanned by \(v f_1-v^{-1}f_2\), an ordinary path difference at \(v=1\). Each pair has its own two-route module.

Consequently both trace polynomials require only two steps, available at every cutoff.
\[
 \begin{split}
 F_x^A(u)&=\sum_{x\to y\to z}\big(1+3(m_{xz}-1)\big)u^{d_x+d_y-2},\\
 F_x^B(u)&=\sum_{x\to y}\binom{d_y}{2}u^{d_x-1},\\
 p_x^H(u)&=1+8q(1-u)F_x^H(u)\quad (H=A,B).
 \end{split}                                                        \tag{31}
\]
An empty sum is zero. Every exponent actually used is nonnegative. The coefficient \(8q\) and the interval below are common explicit choices giving uniform margins in Theorem 11. Neither is asserted optimal. The constant term 1 outside the trace ensures full support.

For instance on vertices \(0,\ldots,4\) keep \(0\to1,2\). Add \(1\to3,2\to3\) or \(1\to3,2\to4\). The two paths from zero have the same endpoint in the first graph and distinct endpoints in the second. Thus \(F_0^A=8u\) or \(2u\) despite identical outdegrees and identical total walk counts from each source at every length. Replace the second pair of added arcs by \(1\to3,4\) with 2 a sink. This keeps the number of two-step walks from vertex \(0\) equal to two and changes \(F_0^B\) from zero to \(u\). These DAGs illustrate the two distinct losses under plain walk counting.

### Theorem 10. Finite coefficient tests, stability and positive equality

Put \(D_*=\max(1,2\max_x d_x-1)\), \(\epsilon=1/(512q)\). For a polynomial \(f=\sum_j f_j u^j\) of degree at most \(D_*\) form
\[
 \beta_i(f)=\sum_{j=0}^i f_j\epsilon^j
             \frac{\binom ij}{\binom{D_*}j},\qquad 0\le i\le D_*.
                                                                         \tag{32}
\]
For **either** choice \(H\), put \(b_{ix}=\beta_i(p_x^H)\), \(B_i=\sum_x b_{ix}\).
The following is a sufficient condition for weighted CH, with no free row-law parameters.
\[
 \boxed{\quad L_{iy}=B_i-b_{iy}-q\sum_{x\to y} b_{ix}\ \ge0
                \qquad(0\le i\le D_*,\ y\in V).\quad}                 \tag{33}
\]
For nonnegative \(w\) the defect is bounded below by
\[
 \sum_y w_y-\min_x(Mw)_x
 \ \ge\ \max_{0\le i\le D_*} B_i^{-1}\sum_y L_{iy}w_y.                \tag{34}
\]
Strict positivity of one entire row of slacks gives \(v_q<1\). Within the passing class the following conditions together are equivalent both to \(v_q=1\) and to positive equality.

1. All indegrees equal \((|V|-1)/q\).
2. \(F_x^H\) is the same polynomial at every vertex.
3. The determinants obtained from \(M\) by replacing one column by ones all have the same nonzero sign as \(\det M\).

The attaining probability is uniquely \(M^{-1}\mathbf1\). The unique minimizing probability for the maximum column load in (1) is uniform. Literal equality in \(1+q\delta^+\le |V|\) within the passing class is equivalent to both degrees being constantly \((|V|-1)/q\).

**Proof.** The degree bound follows from (31). With \(D=D_*\), multiply the Bernstein basis \(\binom Di s^i(1-s)^{D-i}\) by \(\binom ij/\binom Dj\) and sum over \(i\). Cancelling factorials leaves \(s^j(s+1-s)^{D-j}=s^j\). At \(s=u/\epsilon\) this proves that (32) gives the coefficients of \(f\) in that basis. In particular the transform is invertible. For \(e+1\le D\),
\[
 0\le\beta_i((1-u)u^e)\le\epsilon^e,\qquad
 \beta_i(1-u)\ge1-\epsilon.                                         \tag{35}
\]
For \(i<e\) the first coefficient vanishes. Otherwise the ratio of the subtracted term to the first is \(\epsilon(i-e)/(D-e)\le\epsilon\). Thus \(b_{ix}\ge1\). Each coefficient row divided by \(B_i\) is a probability and (34) follows by averaging separately with each one. This proves both sufficiency and the strict assertion.

Suppose equality holds and \(w\) attains it. Every row must bind since each \(b_{ix}\) is positive. The integer matrix \(M\) has determinant \(1\bmod q\). After any one column is replaced by ones, reducing modulo \(q\) also gives determinant one by expanding in the remaining unit columns. Thus \(M\) is invertible and no entry of \(M^{-1}\mathbf1\) vanishes by column expansion of the determinant. Hence \(w>0\) and the sign condition holds. Equation (34) forces all \(L_{iy}=0\). Inverting the coefficient transform gives the polynomial identity
\[
 M^\top p^H(u)=\left(\sum_x p_x^H(u)\right)\mathbf1 .                 \tag{36}
\]
Evaluate at \(u=1\) to get the first condition. Then \(M^{-\top}\mathbf1=|V|^{-1}\mathbf1\). Applying this to (36) and canceling the nonzero polynomial factor \(8q(1-u)\) proves the second condition.

Conversely the first two conditions give equality in (33). The third gives \(M^{-1}\mathbf1>0\), with sum one by the first condition. This proves sufficiency for equality and uniqueness on the column side. Any row law with maximum load one must equalize against this positive column law, hence is uniquely uniform by invertibility. Finally if literal equality holds the uniform column law attains one and must equalize all rows. Both degrees are then as asserted. The converse is immediate by counting outgoing arcs. \(\square\)

Every vertex-transitive graph with both degrees \((n-1)/q\) passes both tests sharply. In particular translations act transitively on \(T_d\), and independent cyclic translations of the letters act transitively on the towers. Their degrees were computed in Theorem 4. In fact on a regular graph of degree \(d\), test B has \(F^B=d\binom d2 u^{d-1}\) for \(d>0\). For test A and \(d>0\) the graph-dependent coefficient after factoring out \(u^{2d-2}\) is \(3\sum_z m_{xz}^2-2d^2\) by grouping paths at their endpoints. This displays the additional collision condition in A.

## 8. Strict separations on strong prime graphs

A module is a vertex subset such that each outside vertex has constant incidence to it in each direction. Prime means every proper module has size at most one. Nonnormal means \(AA^\top\ne A^\top A\).

### Theorem 11. Opposite strict decisions at every cutoff

Take \(m\) a multiple of four, \(m\ge128q\). Put \(L=m/4,\ n=1+m+L,\ p=q+1,\ z=n-(q+2)\). On \(0,\ldots,n-1\) take every chain edge \(i\to i+1\), the extra edge \(n-1\to z\), and edges \(i\to0\) precisely for \(i\in K=[1,n-1]\setminus S\). Use either of the following sets, with integer endpoints.
\[
 S_{\rm long}=[1,L],\qquad
 S_{\rm split}=[1,p]\cup\{p+2j:1\le j\le L-p\}.                       \tag{37}
\]
Both graphs are strong, prime, irregular in each degree, nonnormal and of girth \(q+2\). The decisions are as follows. A strict pass means all coefficients in (33) are positive.

| Hypothesis | Long | Split |
|---|---|---|
| A, pointed KLS and exchange ranks | strict pass | fail |
| B, two-continuation sign traces | fail | strict pass |
| Uniform dual, or any positive row weights with ratio at most two | fail | fail |
| 34, any positive reverse-chain capacities | fail | fail |
| 34, a map into any tight interval | fail | fail |
| 50, natural projected incidence quandle with any invariant law | fail | fail |
| 50, balanced brace labelings or balanced pushforward rack laws as specified below | fail | fail |
| 80, either pointed-character test for any character | fail | fail |
| 80, exterior rank test | fail | fail |
| 50, unrestricted brace labels allowing omissions | pass | pass |

**Proof of structure.** The sets \(S\) have \(L\) members, and \([z-1,n-1]\subseteq K\) since \(\max S\le2L\) and \(z-1=5L-q-2>2L\). The Hamiltonian rim is present. A cycle missing zero must use the unique backward edge in the positive chain, giving the suffix cycle of length \(q+2\). A cycle through zero must first reach a member of \(K\), whose least index is at least \(q+2\), and then return. This proves girth. Indegrees are \(m\) at zero, two at \(z\), and one elsewhere. Outdegrees are two on \(K\) and one otherwise. At zero the unequal degrees are unequal diagonal entries of the two products defining normality.

If zero is outside a nonsingleton module, the predecessor of its least member distinguishes that member from every other one. If zero lies inside, successive vertices of unique incoming edge must belong as soon as their predecessor belongs, since a singleton incoming set cannot contain the whole module. This forces the prefix through \(z-1\). The vertex \(z\) receives from \(z-1\) and misses zero, so it too belongs. The remaining unique entrances finish the chain. This proves primeness.

**Proof of the two decisions.** Call a vertex of \(S\) a hit when its \(F\) in (31) has constant term one. Each has one exit to its chain successor. If that successor lies in \(S\), A has one hit there and B none. If it lies in \(K\), A gives \(2u\) and B gives one. This uses the fact that a unique first step prevents multiple paths to the same second endpoint. On \(K\) neither test gives a constant term. Let \(R\) be the number of runs of \(S\) in the chain.
\[
\begin{array}{c|ccc}
 &R&\#A\text{ hits}&\#B\text{ hits}\\ \hline
 \mathrm{long}&1&L-1&1\\
 \mathrm{split}&1+L-p&p-1&L-p+1
\end{array}                                                         \tag{38}
\]
Thus the winning hit count is at least \(L-p\ge15m/64\), since \(p\le2q\le m/64\), and the losing count is at most \(q\).

For any coefficient row, the contribution of a hit to its weight is at least \(8q(1-\epsilon)\) above baseline by (35). There are at most four two-step walks per source and at most two per fixed endpoint. So the sum of the coefficients of either \(F\) is at most 16 and its constant term is at most one. Every weight on \(K\) is at most \(1+8q\cdot16\epsilon=5/4\). All weights are at most \(1+8q+1/4<9q\). At zero the slack is exactly
\[
                 b_i(S)-(q-1)b_i(K).                                \tag{39}
\]
In the winning test \(b_i(S)\ge8q(1-\epsilon)15m/64>3qm/2\). This beats \((q-1)5m/4\). Every nonzero target has load at most \((1+2q)9q<3qm/2\), below the total. In the losing test take \(i=0\) in (32), which evaluates at zero. The slack (39) is at most \(L+8q^2-(q-1)m<0\) by \(m\ge128q\). This proves the first two lines, including strictness for the passing test.

**Proof of the comparisons.** If all positive row weights have maximum at most twice their minimum, (39) is negative since \(2L<(q-1)m\). This directly covers the uniform law. The two tests in Pillar 80, Theorem C1, include at their first parameter the weights \(1+f_i\) or \(1+u_i\) with \(f_i,u_i\) probabilities of fixed or moved status under squared-character weights. These belong to \([1,2]\) regardless of character, since the identity has positive weight for a nonzero character. Both fail. In its Theorem C3 the open matrix \(B\) is \(A\) because every vertex avoids \(g\)-cycles. The rows \(K\setminus\{n-1\}\) restricted to their distinct successor columns form an identity matrix. Thus
\(1+q\operatorname{rank}B[K,:]\ge1+q(m-1)>n\ge\operatorname{rank}B\), violating the test at zero.

For Pillar 34, in the reverse geodesic order rooted at zero every copy in rank one must start a full chain of \(q\) positive ranks. Vertex \(n-1\) has only predecessor \(n-2\), already in rank one. No positive capacity there can continue. Also \(I(0)\) contains the suffix cycle. An arc-preserving map into \(I(qe+1,e)\), \(e\ge1\), would send it into the \(e\) consecutive predecessors of the image of zero. In linear order these have only forward edges since \(qe+1>2e\). A closed walk there is impossible. This defeats every one-sheet interval specialization, independently of the failure of chains.

For Pillar 50 the incidence quandle on \(V\times\mathbb Z_r\) has right translations
\((x,a)\mapsto(x,a+A_{xy})\). Every probe word preserves the projected row \(x\). At any charged point select \(y\in O(x)\). The conjugated diagonal scores at that point are all \(q\), so their sum for \(k\) probes exceeds \(k\). The spacing version fails as well, since all powers preserve the entire predecessor fiber. More generally for any invariant law and label map, averaging the pointwise bound \(\sum_{j=1}^k U_j^{-1}\operatorname{diag}(M_{\pi(\cdot),y})U_j\le kI\) over the law gives a feasible pushforward. Disjoint powers avoiding the target give the same conclusion by adding their masses. Thus every such law whose pushforward has full support and ratio at most two fails.

Here is a self-contained check for the product version of Pillar 50. In the finite group used by that test let \(F_y\) be the target label fiber and \(E_y\) its predecessor fiber. After left translation by the inverse center let \(S\) be the translated predecessors and \(T\) the union of the translated target with the identity. For a nonempty target fiber the center is chosen in it. The hypothesis is \(S^j\cap T=\varnothing\) for \(1\le j\le q\). It forces
\[
                       q|E_y|+|F_y|\le |\text{group}|.              \tag{40}
\]
Indeed, if finite \(U,W\) contain 1 and have only the trivial expression of 1 in \(UW\), then \(|UW|\ge |U|+|W|-1\). Among all such pairs whose product is contained in the original product maximize first the sum of cardinalities, then the first cardinality. A common \(x\ne1\) gives two eligible pairs
\((U\cup Ux,W\cap x^{-1}W)\) and \((U\cap Ux^{-1},W\cup xW)\).
Containment follows by moving the \(x\) to the other side. An extra expression \(uxw=1\) forces \(u=xw=1\) in the first case and \(ux=w=1\) in the second, contradicting \(x^{-1}\notin W,U\), respectively. The changes in cardinality sum are opposite, and on a tie the first union enlarges \(U\), since \(Ux=U\) would give \(x^{-1}\in U\). Thus the maximizing sets meet just at 1 and their union proves the bound. Apply it successively to \((\{1\}\cup S)^{j-1}\) and \(\{1\}\cup S\). A nontrivial expression for 1 would be forbidden after deleting identities. Each gain is at least \(|S|\), and the final set meets \(T\) only in 1. This proves (40), also for omitted targets. Consequently every onto labeling with largest fiber at most twice the smallest fails, including every bijective labeling in either group law.

For the positive control take the trivial brace on \(\mathbb Z_g\), labeling \(j-1\) by \(j\) for \(1\le j\le g\). Each labeled vertex has only its chain exit, so each target with a labeled predecessor has just one. Take the center one step after that predecessor's color, which is the target color whenever present. The translated step is \(-1\) and \(T=\{0\}\), so all short products avoid \(T\). Empty predecessor sets impose no condition. This finishes the table. \(\square\)

### 8.1. The polynomial and the choice of cell can change the answer

The long and split examples exhibit opposite decisions through (38). The next two controls isolate the nonconstant KLS term and the sign projection themselves. Each works for every cutoff. The graphs in these controls are strong. Primeness is only claimed for (37).

**Proposition 11a.** There are free graphs on which A gives \(v_q<1\) but replacing the pointed \(P(1)\) by 1 makes (33) fail. There are others on which B gives \(v_q<1\) but replacing the sign projector on the continuation square by either the identity or the symmetric projector makes (33) fail.

**Proof for A.** Put
\[
 h=16(q-1),\qquad d=(q+1)h-1,\qquad m=16(11q+4),\qquad Q=(q-1)m.
 \tag{40a}
\]
Start with a chain \(0\to a_1\to\cdots\to a_{h+1}\to B_1\). Each \(B_i\), \(1\le i\le d\), sends to two private vertices which both send to \(B_{i+1}\), where \(B_{d+1}=K_1\). Continue \(K_1\to\cdots\to K_m\to R_1\to R_2\). All the \(K_i\) send to zero. Add \(R_1\to B_2\) and \(R_2\to B_1,B_3\). These are all arcs. Zero reaches all vertices and each returns to zero. A cycle through zero contains the long prefix. A cycle avoiding zero must use one of the three returns from \(R_1,R_2\) and cross the suffix from \(B_3\) through \(K_m\). Thus all cycles exceed the cutoff.

Let \(S\) exclude zero and the \(K_i\). The constant balance at zero is \(|S|+8qh=Q\), by \(|S|=h+3+3d\). For A one obtains
\[
 F_{K_i}=u+2u^2,\qquad
 \sum_{x\in S}F_x=h+(12d+2)u+8u^2.                                  \tag{40b}
\]
Indeed each \(K_i\) has a degree-one and a degree-two successor with disjoint next sets. Each of the first \(h\) chain vertices contributes 1 and the last contributes \(2u\). At a hub \(B_i\) the two continuations have the same endpoint, giving \(2\cdot4u=8u\). Its two private vertices contribute \(2u\) each. Each \(R\) contributes \(4u^2\), since the next sets of its two successors are disjoint. This proves (40b).

Write \(a=12d+2-Q,\ b=8-2Q\). After cancellation the column-zero slack divided by \(8q\) is
\[
                   (a-h)u-(a-b)u^2-bu^3.                            \tag{40c}
\]
Here \(a-h=(q+7)h-10>qh\), \(0<a-b=(23q+16)h-18<32qh\) and \(b<0\). For \(i>0\), \(\beta_i(u)>0\) and \(\beta_i(u^2)\le\epsilon\beta_i(u)\) by (32). Thus all these coefficients are strictly positive and the zeroth is zero. Elsewhere indegrees are at most three, and all outdegrees at most two, so the \(9q\) weight bound from Theorem 11 applies. The total is at least \(8q(1-\epsilon)h>(1+3q)9q\) since \(h\ge8q\). This proves strict game slack by (34). Replacing the pointed multiplier by 1 changes just the \(8u\) hub terms to \(2u\). The linear coefficient at zero after division by \(8q\) becomes \(6d+2-Q-h<0\). The constant is zero, so \(\beta_1\) is negative. This isolates the contribution of parallel-path intersections.

**Proof for B.** Use the split construction (37) with \(m=640q\) and now \(L=m/10\), still taking \(n=1+m+L\). For every old \(x\in K\) add a private vertex \(r_x\) and edges \(x\to r_x\to0\). This preserves strength. A return through a new vertex has only lengthened the old step \(x\to0\), so freeness follows by the same prefix and suffix argument. Now \(I(0)\) consists of the \(2m\) old and private returning vertices. Old \(K\)-vertices have degree three, all other vertices degree one.

Each private vertex has \(F^B=0\) since zero has just one exit. An old returning vertex has \(F^B\le9u^2\) coefficientwise. Its weight coefficients are at most \(1+72q\epsilon^2<9/8\). On \(S\) there are \(L-p+1=L-q\) run ends, each contributing 3 to \(F^B\). Thus the weight of \(S\) at each coefficient is at least
\(24q(1-\epsilon)(L-q)>9qm/4\), greater than \((q-1)m(1+9/8)\). This proves the column-zero bound. The other indegrees are at most two and all weight coefficients at most \(1+24q<25q\). The same total lower bound beats \((1+2q)25q\), giving strict passage.

On the full ordered square of continuations put the exchange module on each unequal pair and the trivial line on each diagonal. At \(v=1\) the sign, identity and symmetric projectors have ranks \(\binom t2,t^2,t(t+1)/2\) for \(t\) possible continuations, by counting diagonal and unordered off-diagonal pairs. Under either replacement the rank is 1 for \(t=1\) and at most 9 for \(t=3\). At \(u=0\) each private weight becomes \(1+8q\), each old returning weight is 1, and \(S\) has total at most \(L(1+72q)\). This is strictly below \((q-1)m(2+8q)\) since \(L=m/10\) and \(q\ge2\). Both replacements therefore fail. \(\square\)

### Proposition 12. Why an unrestricted quandle separation is impossible

For any rational probability \(p\) with \(M^\top p\le\mathbf1\), there is a finite auxiliary quandle with an invariant law and target-specific probes realizing the Pillar 50 spacing criterion and its pointwise bound. In particular neither test here can strictly separate from the unrestricted existential version of that result.

**Proof.** Clear denominators, labeling a finite uniform set \(X\) with fiber sizes proportional to \(p\). For each \(y\) make \(q\) disjoint sets of size \(|E_y|\) outside \(F_y\), taking \(E_y\) first. The column inequality supplies exactly the necessary room. Cycle corresponding points in the sets and fix all remaining points, giving a permutation \(\tau_y\) fixing \(F_y\) pointwise. Its first \(q\) powers starting at zero give the required spacing, and the sum of the \(q\) diagonal scores along any such orbit in the charged set \(X\) is at most \(q\).

On the disjoint union \(X\sqcup\mathrm{Sym}(X)\) let the group act naturally on \(X\) and by conjugation on itself. Put \(d(x)=1\) on \(X\) and \(d(a)=a\) on the group. Use \(x\triangleright a=d(a)x\). Each translation is invertible, fixes its own probe and satisfies right self-distributivity because \(d(bx)=bd(x)b^{-1}\). This defines a quandle. The uniform law on \(X\) extended by zero is invariant. Label the rest arbitrarily and use the elements \(\tau_y\) as probes. Thus the construction works on the charged support. Formula (32) gives rational laws in (33), proving the limitation claimed. \(\square\)

## 9. Blindness at all lengths

### 9.1. A precise spectrum

The following convention records both directions at each root. Write \(K_{xy}(z)=\sum_{k\ge0}(A^k)_{xy}z^k\). At a **named root** \(x\) keep the diagonal separately and the multiset
\[
          \mathcal D_x=\{\!\{(K_{xy},K_{yx}):y\in V\}\!\}.          \tag{41}
\]
Each pair is kept jointly through every length. In particular the same anonymous endpoint is used across all clocks in that pair. The other endpoint is not identified across different roots. This is the one-root convention. The unmarked spectrum forgets the names of the roots as well.

Equation (41) determines the complete list of resolved endpoint windows, all intervals inside them, the clock products at each endpoint and each root, Boolean reachability ranks, and their \(R,P^L,P^R,Z,ab,cd\) data. Indeed (41) supplies the cardinality on every branch index in (2), so a matching of the series gives actual isomorphisms of the corresponding resolved lattices. Boolean reachability atoms can be transported by the same per-root matching. Theorem 7 then gives the cell and trace spectra of endpoint and rooted walk fibers, and of walks with marked positions. This is an equality of interval data including multiplicity. It does not keep a common labeled table indexed by both ends.

We also compare the analogous spectra after maximal acyclic cuts, all Boolean acyclic and flag intervals, whole flag classes, partial-cover fibers by type and their marked-position versions. For cover supports and hereditary sets we will give an additional equality on literal vertex sets under the original names. That equality is a separate refinement from matching (41). The two identifications need not agree.

### Theorem 13. Strong non-opposite graphs with identical spectra and different values

Here are two lists of subsets of \(\{0,\ldots,6\}\). A string lists the elements of a subset.
\[
\begin{array}{c|rrrrrrrr}
 i&0&1&2&3&4&5&6&7\\ \hline
 X_i&012&034&15&36&2&4&5&6\\
 Y_i&014&023&15&46&2&3&5&6
\end{array}                                                         \tag{42}
\]
Form a DAG \(H\) with sources \(U_i\), middle vertices \(M_j\) and sinks \(W_i\), using exactly
\[
       U_i\to M_j\quad(j\in X_i),\qquad M_j\to W_i\quad(j\in Y_i).
                                                                         \tag{43}
\]
Put \(l=q+5\). In a directed \(l\)-cycle replace phase zero by \(H\) for \(D^+\) and by \(H^{op}\) for \(D^-\). Replace phase two by two independent vertices and keep all other phases singletons. These graphs have order \(l+23\), are strong and free through \(q\), and are neither isomorphic nor opposite. All spectra in §9.1 agree. Even the two polynomials \(F^A,F^B\) agree row by row under a matching of roots. Nevertheless
\[
                       0<v_q(D^-)<v_q(D^+)<1.                      \tag{44}
\]
Exact rational formulas are given in (47)–(49).

**Proof of the combinatorial assertions.** Complete cyclic joins give strength, including between two points in the same phase by a lap. Every cycle traverses all phases, and one representative per phase gives girth \(l\).

A directed cycle of length at least three is prime. A proper nonsingleton subset has an entering edge whose tail sees only one member. In the substitution, if a module meets more than one phase, its occupied indices form a module of the base by looking at all unoccupied phases. It must then meet every phase. A vertex omitted in one phase hits the next occupied phase and misses the preceding one, impossible. Thus the maximal proper modules are exactly the phases. Any isomorphism of the graphs induces a rotation, fixed by the unique large phase. An opposite isomorphism would reflect indices fixing zero and carry the unique size-two phase from 2 to \(-2\), impossible since \(l\ge7\). Inside \(H\) ask whether some source of degree three has two distinct middle successors that are also successors of degree-one sources. In \(X\) the singleton indices are \(2,4,5,6\), and the first two rows each use only one of them. In \(Y\) the singleton indices are \(2,3,5,6\), and row 1 uses two. This rules out the rotation as well.

**Proof of the endpoint matching.** Match \(U_i\) with \(W_i\) in both directions, and exchange \(M_3,M_4\), leaving the remaining middles and the exterior unchanged. Call this bijection \(\sigma\). Give each vertex a color comprising its phase, internal outdegree and internal indegree. The colors agree under \(\sigma\). Internally the source degrees and sink indegrees have common list \(3,3,2,2,1,1,1,1\). Each middle has two entrances and two exits. The row sums of the internal walk series are \(1+d z+2d z^2\) on a source of degree \(d\), \(1+2z\) on a middle and 1 on a sink. Column sums are the reverse list. In particular every such sum is determined by color.

For a fixed root, keep the other vertex's color as well as the two internal series. We claim the resulting multisets match. The constant terms just mark the root. For a source or sink the one-step middle neighbors all have the same color. For a middle, the degree pairs on its two sides can be read columnwise in (42).
\[
\begin{array}{c|rrrrrrr}
 j&0&1&2&3&4&5&6\\ \hline
 X\text{ incident degrees}&33&32&31&32&31&21&21\\
 Y\text{ incident degrees}&33&32&31&31&32&21&21
\end{array}
\]
They match after the indicated middle swap and reversal. The only two-step entries are \(U_i\) to \(W_j\) with matrix
\[
 B=(|X_i\cap Y_j|)_{ij}=
 \begin{pmatrix}
 2&2&1&0&1&0&0&0\\
 2&2&0&1&0&1&0&0\\
 1&0&2&0&0&0&1&0\\
 0&1&0&1&0&1&0&1\\
 0&1&0&0&1&0&0&0\\
 1&0&0&1&0&0&0&0\\
 0&0&1&0&0&0&1&0\\
 0&0&0&1&0&0&0&1
 \end{pmatrix}.                                                     \tag{45}
\]
Each displayed entry is the sum of the seven products of membership indicators in (42). Comparing with \(B^\top\) only exchanges the two permutation matrices on the rectangle \(\{0,1\}\times\{4,5\}\) and its transpose. The exchanged endpoints have equal degree within each pair. The one- and two-step supports are disjoint and there are no longer internal paths. This proves the claim, including all zero entries by the color counts.

Apply (17) to every positive number of crossings. For fixed endpoint colors its contribution depends only on the row series of the first endpoint, the column series of the last and the totals of intermediate children. These data are identical, also for several complete laps. Adding the no-crossing terms just matched gives (41) with endpoint colors, simultaneously in both directions and at every length. A maximal acyclic cut omits one phase and retains all others, since the children are DAGs. Repeat the same matching with that phase deleted, which merely suppresses itineraries through it. This also proves simultaneous equality of the cut clock lists for each retained root.

For detail on the pointed refinements in (31), the multiset of degrees of successors is determined by the colored one-step data. For the two-step rows it suffices to keep \((d_y,m_{xz})\) for every \(x\to y\to z\). There are three possible phase displacements.

* At displacement zero both steps are internal. Every intermediate is a middle of the same degree, and (45) counts the paths by multiplicity.
* At displacement one there is one internal edge. If the start phase is the large one, all intermediates are internal successors of \(x\) and every vertex in the next phase receives all those paths. If the end phase is the large one, intermediates are internal predecessors of \(z\), and the multiplicity is their number. For each \(z\) this number is its internal indegree. At a middle the two predecessor degrees have the joint list above, and at a sink all internal predecessors are middles. If neither phase is large there is no such edge.
* At displacement two every vertex of the intervening phase is an intermediate to every vertex of the destination phase. Only color counts are needed.

Deleting a phase suppresses the corresponding cases. The same argument uses the remaining degrees, since deletion removes an entire next phase uniformly. Thus all pointed branch and continuation multiplicities used by A and B agree under \(\sigma\).

**Flags and covers.** A set is acyclic exactly when it misses a phase. For flags, reversing all arcs inside one phase preserves each flag support, since it reverses the internal order and the external comparisons are uniform. This gives literal equality of the hereditary inclusion orders. Each internal run of a walk through the large phase can be reversed, with the joins still present. For a closed cycle interpret runs cyclically. In particular this gives a support-preserving bijection of partial covers, invertible by the same operation. Here there cannot be two cycles in a cover because every one uses the singleton at phase one, and no simple cycle makes two laps. There are 23 internal one-vertex paths, 28 directed edges and \(7\cdot2\cdot2=28\) internal paths of two edges. The size-two phase doubles each count.

| Cover size | 0 | \(l\) | \(l+1\) | \(l+2\) |
|---|---:|---:|---:|---:|
| Number in either graph | 1 | 46 | 56 | 56 |

Reversal also matches all partitions into disjoint child paths by their supports. Thus (18) gives the same answer independently. The cover bijection uses the original vertex names. Applying (19)–(21) to these fiber sizes proves equality of all word traces and surviving cells, including the 0-Hecke specialization. This completes the spectral claims.

### 9.2. Exact games

We give constructive saddle laws. For a matrix \(N\), nonnegative vectors \(x,y\) of the same positive mass \(a\) with \(Nx\ge\mathbf1\) and \(N^\top y\le\mathbf1\) prove value \(1/a\) by normalization and (1).

For the two possible large children use the following subsets of the indices from (42).
\[
\begin{array}{c|c|c|c}
 \text{source list}&\text{middle columns covering all rows }J
 &\text{rows with disjoint incident sets }I& |I|=|J|\\\hline
 X&2,4,5,6&4,5,6,7&4\\
 Y&1,2,3,5,6&0,4,5,6,7&5
\end{array}                                                         \tag{46}
\]
For \(X\) the four chosen columns have endpoint pairs \((0,4),(1,5),(2,6),(3,7)\). For \(Y\) they have pairs \((0,2),(1,4),(1,5),(2,6),(3,7)\). The displayed independent rows for \(X\) are distinct singletons. For \(Y\) row 0 uses \(0,1,4\) and the four singletons use the remaining columns. Give column mass one to each sink and \(1/q\) to each chosen middle. This covers every source, and every middle reaches a sink. Give row mass one to each sink and \(1/q\) to each chosen source. Loads at sinks are one, at middles at most one by disjointness, and at sources at most \(1/q\). The masses on both sides agree. Therefore
\[
             t_+=v_q(H)=\frac q{8q+4},\qquad
             t_-=v_q(H^{op})=\frac q{8q+5}.                         \tag{47}
\]

For the outer cycle put \(t_0=t_+\) or \(t_-\), \(t_2=1/2\) and all other \(t_i=1\). Equal uniform row and column probabilities give these latter child values. Let \(N=\operatorname{diag}(t_i)+qA_{C_l}\). Define \(a,b\) by the cyclic recurrences
\[
       a_{i+1}=(1-t_i a_i)/q,\qquad b_{i-1}=(1-t_i b_i)/q.          \tag{48}
\]
Each step sends \([0,1/q]\) into \([(q-1)/q^2,1/q]\). A lap is an affine map \(s\mapsto c+ds\) with \(|d|\le q^{-l}<1\). Its endpoint differences from the identity have opposite weak signs, so its unique fixed point is \(c/(1-d)\) in that interval. This specifies exact rational numbers with no limiting procedure. Then \(Na=N^\top b=\mathbf1\), and evaluating \(b^\top Na\) in the two ways gives equal totals. We obtain
\[
                    v_q(D^\pm)=\left(\sum_i a_i\right)^{-1}.         \tag{49}
\]
Indeed distribute each \(a_i\) according to the normalized child column witness and each \(b_i\) by the normalized row witness. Scores in phase \(i\) are at least \(t_i a_i+q a_{i+1}=1\), and loads at most \(t_i b_i+q b_{i-1}=1\). This proves (49).

Increasing \(t_0\) strictly increases the value. Pair the normalized row equalizer for the larger matrix with the normalized column equalizer for the smaller one. Their payoffs on the two matrices are their respective values. The difference is the positive increment times the two strictly positive phase-zero masses. Finally \(\sum a_i\ge l(q-1)/q^2>1\) since \(l=q+5\). This proves (44) and Theorem 13. \(\square\)

## 10. Minimal recovery and the cost of independent reversals

### Theorem 14. Sharp endpoint order and bit cost

In the hierarchy that first keeps no endpoint names, then the one-root decks (41), then two named endpoints, the minimum universal order recovering \(v_q\) is **two**. At order two only a first-clock primitive excess is needed, one bit per ordered pair. For the pair of Theorem 13 one specified bit suffices and zero cannot suffice.

More strongly, for every \(r\ge1\) there is a common spectral class containing \(2^r\) different values. Given its construction, the exact worst-case number of further binary answers needed to recover the value in this family is \(r\). Even if one query returns the *whole* ordered endpoint series in both directions, \(r\) such queries are necessary in the worst case for the aligned family, and first-clock bits suffice. This is a statement about named endpoint queries and binary information, with no claim of a unique minimal statistic among arbitrary real-valued functions.

**Proof of universal recovery.** On the single clock from \(x\) to \(y\) of length one let \(p_1(x,y)\) be the degree-one primitive dimension from (28). By (4) and (28),
\[
 \frac{p_1(x,y)-2}{6}
 =\frac{[t]P_{1;x,y}}3
 =\frac{\operatorname{tr}_{N_x} E_y}{3}
 =A_{xy}\in\{0,1\}.                                                  \tag{50}
\]
Thus any of the three data reconstructs (1). This also gives a finite exact algorithm. In the variables \(w,c\) impose \(\sum w=1,\ w\ge0,\ 0\le c\le q,\ Mw\ge c\mathbf1\). Scores are at most \(q\) since the entries of \(M\) are at most \(q\). Enumerate full-rank systems formed from the equality and active bounds, solve by rational elimination, discard infeasible solutions and maximize \(c\). To justify the enumeration take an optimum with maximal active rank. Any nonzero direction annihilating all active rows permits short movement in both directions, so its \(c\)-coordinate must vanish by optimality. Moving to the first new bound, which exists by boundedness, adds an independent equality, a contradiction. Thus a full-rank optimum exists. At length zero every clock is the fixed identity, and Theorem 13 rules out all one-root data even through arbitrary lengths.

For (42) align the names in the minus graph by \(\sigma\). The bit for \(U_0\to M_2\) is one in the plus graph, since \(2\in X_0\), and zero in the aligned minus graph since \(2\notin Y_0\). One may instead use the intrinsic trivalent-source predicate in the proof of Theorem 13. Either determines which rational formula applies. The strict inequality proves the lower bound.

**Proof of the unbounded assertion.** Keep the same outer necklace. At phase zero put a disjoint union grouped into \(r\) named groups. Group \(j\), \(0\le j<r\), contains \(2^j\) copies, each using \(H\) when \(\varepsilon_j=0\) and the aligned reverse when \(\varepsilon_j=1\). The whole graph is still strong, with girth \(l\). Every copy has the same total internal series in either direction, and the same named row and column sums after alignment. For an internal endpoint in another copy every no-crossing term vanishes. Thus the color proof of (41) holds in each copy independently, including the clock and cut refinements, and the total child factors in (17) remain unchanged. The preceding flag and cover bijections can also be applied independently before alignment. The same spectra result.

For a disjoint union concatenate the unnormalized child witnesses of unit lower and upper score used in (46). There are no cross terms, so the resulting mass is the sum of the masses. The new input to (48) is therefore
\[
 t_0(\varepsilon)=
 \left((2^r-1)(8+4/q)+\frac1q\sum_{j=0}^{r-1}2^j\varepsilon_j\right)^{-1}.
                                                                         \tag{51}
\]
The binary sums are distinct, as is seen by the most significant differing bit. Strict monotonicity in (49) gives \(2^r\) distinct values. A binary decision tree of depth \(b\) has at most \(2^b\) leaves by induction, so at least \(r\) answers are necessary. Query the bit (50) in one specified copy of every group to attain this bound.

For the stronger query claim, contributions involving a crossing depend only on fixed named row and column series and totals, by (17). Contributions with no crossing can depend on a choice only when both endpoints lie in the same copy. Then they depend on at most one group bit, even jointly over all lengths and both directions. Each adaptive query has at most two answers at any node. The same decision-tree argument applies. \(\square\)

This lower bound concerns the loss of a common endpoint identification when forming separate root decks. If the phrase “identical across all intervals” were to require a *single* simultaneous bijection of both labeled endpoints preserving the first-clock polynomials, (50) would force a graph isomorphism. Under that stronger reading a blindness pair cannot exist.

## 11. Exact verification and scope

[The companion verifier](verify_astra_datg86.py) uses integer and rational arithmetic throughout. It reads no graph data files and invokes no external solver. The universal arguments are the proofs above. A finite run checks the following independent constructions.

| Calculation | Direct check |
|---|---|
| Incidence, KLS and flags | Both triangular recursions and the inverse kernel on 4,983 intervals. Chain enumeration versus rank allocation and noncommutative insertion, including (13). Parallel ranks \(2\) through \(15\), branch counts \(1\) through \(8\). |
| Forms | Complement matrices and symmetric rational elimination for 20 Boolean degree pairs through seven slots. Primitive difference vectors, product signatures, divided-difference adjoints and exchange ranks. |
| Hecke | Laurent-polynomial operators at fiber sizes \(2\) through \(6\), all generator words through length four, specialization at zero, canonical bases and full left-cell graphs through size four. |
| Transfers | Five heterogeneous substitutions through eight vertices. Endpoint powers through \(2n+1\) versus final-run gluing. Cycle supports by child partial injections versus direct permutations. |
| Graph formulas | \(2\le q\le9,\ 1\le d\le6,\ 1\le m\le3\) for interval and tower clocks. Exhaustive maximal cuts and flag supports through twelve vertices. Both tests at equality on the smaller instances. |
| Separation | Both constructions, \(2\le q\le10,\ m\in\{128q,160q\}\). All Bernstein coefficients with inverse transform, structural forcing and rank witnesses, comparison inequalities and the omission control. |
| Projection controls | Both families of Proposition 11a, \(2\le q\le10\), including the modified weights and failing coefficients. |
| Blindness and recovery | \(2\le q\le9\) for the base pairs, including module closures, child path partitions, support inventories, the finite colors implying all lengths, powers through twice the order and both global saddle witnesses. Independent choices through six groups for \(2\le q\le8\). |

As controls on (50), the edgeless triple has value \(1/3\), the path on three vertices has value \(q/(q+1)\), adding an isolated point to that path gives \(q/(2q+1)\), and \(C_g\) has value one. For the edgeless graph and the cycle take uniform witnesses. On \(a\to b\to c\) give unit mass to \(c\) and \(1/q\) to \(b\) on the column side, and unit mass to \(c\) and \(1/q\) to \(a\) on the row side. These meet the unit bounds of §9.2. An isolated point adds one to each unnormalized mass. The verifier recovers these values independently by the active-constraint algorithm.

The report establishes sufficient conditions, with no assumption that an arbitrary free digraph satisfies either one. The lattice, the local resolution, the representation on a fiber and the information retained in a spectrum are all specified choices. In particular the claims about signs do not extend automatically to other KLS kernels or arbitrary intersection forms. The comparison with unrestricted quandle probes has the precise obstruction in Proposition 12. These are mathematical proofs supported by exact finite checks, without a Lean formalization.


### Reproduction record

From the repository root run

```bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg86_directed_hecke_kazhdan_lusztig_soergel_allq/verify_astra_datg86.py
```

The measured run used GNU time around this invocation with the environment assignment supplied by env.

| Measurement | Observed |
|---|---:|
| Exit code | 0 |
| Warnings with warnings promoted to errors | 0 |
| Standard error bytes | 0 |
| Wall time | 8.17 s |
| Peak resident set | 33,740 KiB |
| Bytecode files or cache directories in the pillar folder | 0 |

