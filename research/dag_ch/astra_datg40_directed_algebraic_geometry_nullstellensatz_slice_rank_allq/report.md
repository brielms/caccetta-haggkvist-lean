# Short cycles in matrix space, score polynomials and ranks of directed paths

**Directed Algebraic and Topological Graph Theory, Pillar 40**

**Integer cutoffs \(q\ge 2\)**

## Abstract

There are two geometries behind the equation that a short return has weight zero. Setting each return monomial to zero gives a union of coordinate spaces. Over \(\mathbb C\), setting the traces to zero instead gives a normal rational complete intersection in the zero-diagonal space for every order at least three. We compute the degrees, local tests for smoothness and the kernel of the map from characteristic coefficients to the first coordinate ring.

Three polynomial tests separate aspects of the weighted Caccetta–Häggkvist problem. A coefficientwise permanent bound detects strict slack and has a sharp quadratic elevation scale on cycles of order \(q+2\). A truncated power detects the weak inequality, with an exact cutoff in the characteristic and a finite-field point-count interpretation. A homogeneous sum-of-squares certificate reaches equality, with minimum degree equal there to the least denominator of a dual probability. This degree can be exponential on strong prime graphs. For a specified grid presentation we also compute the exact Hilbert Nullstellensatz degree of infeasibility.

We evaluate the Alon–Tarsi number and the signed Eulerian count for uniform transitive substitutions of tight intervals. A minimum over submatrix ranks gives the partition rank of every ordered path tensor. We determine when every order has full adjacency rank and construct strong graphs with identical Eulerian enumerators and path ranks but different rational game values. The tests give sufficient conditions and exact obstructions. Universal CH remains open in this work.

## 1. Conventions and dependencies

Let \(D=(V,E)\) be a nonempty finite simple loopless digraph of order \(n\), with adjacency \(A_{ij}=[i\to j]\) and open out-neighborhood \(O(i)\). Write \(g(D)\) for directed girth, infinite for acyclic graphs. We call \(D\) *free* or `QFree(q)` if \(g(D)>q\), equivalently if there is no directed cycle of length at most \(q\). Deleting closed subwalks shows the equivalent prohibition of positive closed walks through length \(q\). In particular free graphs are oriented. Put \(S(x)=\sum_i x_i\), \(\Delta=\{x\ge0:S(x)=1\}\), \(M=I+qA\), \(L_i(x)=(Mx)_i\). Finite minimax gives
\[
 v=v_q(D)=\max_{w\in\Delta}\min_i L_i(w)
          =\min_{p\in\Delta}\max_j(M^\top p)_j.                    \tag{1}
\]
The weighted target is \(v\le1\). Uniform \(w\) then gives the literal bound \(n\ge1+q\delta^+\), where \(\delta^+=\min_i|O(i)|\). We call \(v=1\) tight and \(v<1\) strict. A strict **failure** means \(v>1\). The repository's [formal definitions](../../../LeanCH/DATG/Core.lean#L318) use a soft kernel for `WeightedAllQCH`. Here we use the graph game in (1), with the universal transfer as in [Pillar 19, §§1 and 10](../astra_datg19_polyhedral_tropical_ehrhart_lorentzian_allq/report.md). No transfer of proof degrees is presumed.

Write \(I(n,d)\) for steps \(1,\ldots,d\) modulo \(n\), \(C_n=I(n,1)\), \(T_m\) for the transitively ordered tournament and \(E_m\) for the independent graph. A substitution \(B[H_i]\) keeps the children and completes each directed join prescribed by \(B\). Crossing cycles project to closed walks, so freeness is preserved. The tight interval \(I(qd+1,d)\), \(d\ge1\), is free by the step sum. Its uniform law is a saddle of value one by both degree sums. We use [Pillar 3, §2 and §6.5](../astra_datg3_quiver_path_algebra_nullstellensatz_modq_allq/report.md) for the cycle expansion and Eulerian sign convention. Further dependencies are given at their uses. In the formulas \(\mathbb N\) includes zero, \(|a|=\sum a_i\) for a nonnegative vector, and all degrees of certificates count products before reduction.

## 2. Supports and characteristic coefficients

Let \(\Omega=\{ij:i\ne j\}\), \(N=n(n-1)\), \(s=\min(q,n)\), and \(R=K[X_e:e\in\Omega]\). Set \(X_{ii}=0\). For a simple directed cycle \(C\) let \(m_C=\prod_{e\in C}X_e\). Work over any field for the monomial statements, interpreting geometric points over its algebraic closure. Define
\[
 J=(m_C:2\le |C|\le s),\qquad \mathcal M=V(J),\qquad
 \mathcal F=\{F\subseteq\Omega:(V,F)\text{ is free}\}.
\]
Including monomials of nonsimple closed walks through the cutoff leaves \(J\) unchanged. Write \(b=\binom n2\).

### Theorem 1. Components, local rings and markings

The displayed generators form the reduced Gröbner basis of \(J\) for every term order, and
\[
 J=\bigcap_{F\text{ maximal in }\mathcal F}(X_e:e\notin F),\qquad
 \operatorname{Hilb}_{R/J}(t)=\sum_{F\in\mathcal F}
                            \left(\frac t{1-t}\right)^{|F|}.          \tag{2}
\]
The intersection is irredundant. Its index sets are exactly the free supports in which each absent arc \(i\to j\) has a return \(j\leadsto i\) of length at most \(q-1\). The dimension is \(b\), and the usual degree, counting top-dimensional components, is \(2^b\) when \(q=2\) and \(n!\) when \(q\ge3\).

At a point of support \(F\), use displacements \(Y\) from the point. The scheme-theoretic tangent cone is the product of the free space on \(F\) with the cone on the link, with ideal
\[
                  \left(\prod_{e\in C\setminus F}Y_e: |C|\le q\right).
                                                                         \tag{3}
\]
Here and below cycles are simple and have length at least two. The tangent space kills exactly the missing coordinates with a return through \(F\) of length at most \(q-1\). The local dimension is the maximum size of a facet containing \(F\). Smoothness is equivalent to containment in exactly one facet.

For \(D(z)=\det(I+zX)=1+\sum_{k=2}^n c_k z^k\), the kernel of \(K[u_2,\ldots,u_n]\to R/J\), \(u_k\mapsto c_k\), is exactly \((u_2,\ldots,u_s)\). Marking rows instead of total degree, let \(K_s\) be generated by \(\det X_{U,U}\), \(2\le|U|\le s\). Then
\[
               \sqrt{K_s}=J,\qquad K_s=J\ \Longleftrightarrow\ s\le2.
                                                                         \tag{4}
\]
Independent arc markings recover \(J\) itself by taking coefficients through degree \(s\).

**Proof.** A monomial survives precisely when its support is free, equivalently when that support lies in some maximal free set. This gives the intersection, its irredundancy and (2), since a positive exponent contributes \(t/(1-t)\). No two distinct cycle monomials divide one another. The return condition describes exactly when one more arc is forbidden. At most one arc can occur on a pair, and transitive tournaments attain \(b\). All tournaments qualify at cutoff two. Once triangles are forbidden, the tournament relation is transitive by comparing the ends of each two-step path. Each labeled order occurs once. Taking the leading pole in (2) gives the asserted degree.

In the local ring all occupied entries are units. Removing them from the products leaves (3), homogeneous in the displacements, so the same equations give the associated graded ring. Its linear equations are precisely its singleton generators. The local components are the coordinate spaces indexed by the facets through \(F\). A single one gives a regular local ring, while several give zero divisors. This proves the local assertions.

By the [cycle expansion of Pillar 3, (3)](../astra_datg3_quiver_path_algebra_nullstellensatz_modq_allq/report.md), reduction modulo \(J\) retains exactly the disjoint cycle collections all of whose members have length \(>q\), with sign \((-1)^{\sum_C(|C|-1)}\). In particular the low coefficients vanish. Specialize to the unit chain \(1\to2\to\cdots\to n\) with independent returns \(k\to1\) of weights \(a_k\) for \(k>q\). All cycles share vertex 1, and \(c_k=(-1)^{k-1}a_k\) for \(k>q\). This gives the kernel, including the empty list of higher coefficients.

The coefficients of \(\det(I+\operatorname{diag}(z_i)X)\) are the principal minors. A shortest support cycle has no additional arc on its vertices, since a chord and the return segment make a shorter cycle. Its principal minor is therefore a single signed nonzero product. This proves (4) set-theoretically and hence up to radical. For \(s\ge3\), on three labels the two cyclic cubic monomials occur in a single sum. Modulo multiples of the digons they are linearly independent in degree three, so neither is obtained separately. For \(s\le2\) the claim is immediate. With a variable per arc, each simple cycle gives its own marked coefficient and the remaining short collections give multiples. \(\square\)

**The determinant level.** For fixed \(\lambda\ne0\), on each facet \(F\) restrict \(D(\lambda)-1\) by zeroing entries outside \(F\), calling the result \(f_F\). It vanishes identically exactly on acyclic facets, by the distinct cycle monomials. Otherwise it is squarefree as a polynomial, since it is of degree at most one in each variable. Thus
\[
 \sqrt{J+(D(\lambda)-1)}
       =\bigcap_F\big((X_e:e\notin F)+(f_F)\big).
\]
This describes the reduced section, allowing lower-dimensional pieces and redundancies. For integral entries supported on a free set the specialization \(\lambda=q\) gives the congruence modulo \(q^{q+1}\) of Pillar 3, (4). A lone \(C_{q+1}\) realizes the first correction. In particular the determinant equality is a stronger requirement on that graph.

**Two local calculations.** On the interval with \(n=qd+1\), a missing forward step \(r\in[d+1,qd]\) has return displacement \(n-r\le(q-1)d\), attainable by at most \(q-1\) positive steps. In \(C_{q+1}[T_d]\) the missing internal arcs reverse existing ones. A missing arc between classes at forward separation \(r\ge2\) has a return of length \(q+1-r\). Hence in each case the entire cone (3) is the coordinate space on the occupied arcs, of respective dimensions
\[
                    (qd+1)d,\qquad (q+1)\left(d^2+\binom d2\right).
\]
The first is \(2/q\) times the maximum dimension at that order. Saturation need not mean maximum dimension.

**Boolean points and finite fields.** Adjoining \(X_e^2-X_e\) gives a product of copies of \(K\), one for each free graph. All points are smooth of dimension zero, by the one-variable idempotent decomposition. The squarefree free monomials are a basis by triangular evaluation on their supports. Together the Boolean and cycle generators are a universal reduced basis, since their proposed standard monomials already have the quotient dimension. On a host with \(a\) possible arcs and short cycles \(\mathcal C\), the count without idempotence over \(\mathbb F_p\) is
\[
 Z=\sum_{F\text{ free}}(p-1)^{|F|}
   =\sum_{\mathcal B\subseteq\mathcal C}(-1)^{|\mathcal B|}
           (p-1)^{|U_{\mathcal B}|}p^{a-|U_{\mathcal B}|},\quad
 U_{\mathcal B}=\bigcup_{C\in\mathcal B}E(C).
\]
The second equality excludes events of all-nonzero cycles. If \(b_0\) arcs belong to no short cycle then \(p^{b_0}\mid Z\). This already implies the [Ax–Katz bound](https://www.math.mcgill.ca/goren/SeminarOnCohomology/Katz.pdf) with exponent \(\max(0,\lceil(a-\sum |C|)/\max |C|\rceil)\) when the list is nonempty, including Chevalley–Warning when the degree sum is small. If the cycles are arc-disjoint, \(Z=p^{b_0}\prod_C(p^{|C|}-(p-1)^{|C|})\) has exactly this free-coordinate valuation \(b_0\). Divisibility from the unmarked cycle system alone can therefore be paid for entirely by unused variables.

## 3. The trace scheme

Over \(\mathbb C\) let \(\mathcal T\) have the same ambient zero-diagonal space and equations \(\operatorname{tr}(X^k)=0\), \(1\le k\le q\). Put \(h=s-1\). The first equation is automatic. Newton identities identify the ideal with \((c_2,\ldots,c_s)\), since division by \(1,\ldots,s\) is allowed and the characteristic recurrence handles \(k>n\).

### Theorem 2. Geometry of the truncated trace equations

For \(n\ge3\), \(\mathcal T\) is a normal, rational, irreducible complete intersection of dimension \(N-h\), degree \(s!\), and Hilbert series
\[
                   \frac{\prod_{k=2}^s(1-t^k)}{(1-t)^N}.
\]
Its tangent space consists of zero-diagonal \(H\) satisfying
\[
                  \operatorname{tr}(X^jH)=0\qquad(1\le j\le h).       \tag{5}
\]
A point is singular exactly when \(\sum_{j=1}^h a_jX^j\) is diagonal for some \(a\ne0\). The resulting matrix may be zero. On weakly connected support the singularity criterion simplifies to \(X^h=0\). In order two the scheme is the union of the two coordinate lines, singular only at zero. In order one it is a point.

**Proof.** We detail the dimension argument, since the trace equations are being restricted to a fixed linear section. With characteristic polynomial prescribed there are finitely many Jordan types. A matrix with block sizes \(b_{\lambda i}\) at eigenvalue \(\lambda\) has centralizer dimension
\[
                  c=\sum_\lambda\sum_{i,j}\min(b_{\lambda i},b_{\lambda j}).
\]
Indeed a commuting map respects generalized eigenspaces, and a module map between two cyclic nilpotent blocks is determined by the image of a generator killed by the source power. Thus \(c\ge n\), with \(c\ge n+2\) unless there is one block per eigenvalue. When \(c=n\) the minimal polynomial has degree \(n\).

Fix a Jordan matrix \(J_0\) with trace zero. On the open subset of \(\mathrm{GL}_n\) where \(X=PJ_0P^{-1}\) has connected undirected support, the diagonal map \(P\mapsto\operatorname{diag}(X)\) to the sum-zero hyperplane has surjective differential. Indeed a diagonal functional \(D_0\) annihilating all commutators satisfies
\[
             0=\operatorname{tr}(D_0[H,X])=\operatorname{tr}([X,D_0]H)
             \quad\text{for all }H.
\]
A commuting diagonal is scalar along each support edge and hence everywhere. The zero fiber in this open set is therefore smooth of dimension \(n^2-(n-1)\) if nonempty. The fibers of the map to \(X\) are cosets of the invertible centralizer of dimension \(c\). This bounds the dimension of the connected zero-diagonal section of the orbit by \(n^2-(n-1)-c\).

There are \(n-s\) free characteristic coefficients. Adding this base dimension by the fiber dimension bound gives at most \(N-h\) on connected support and at most \(N-h-2\) there for minimal polynomial of degree below \(n\). Disconnected support lies in a finite union of spaces with at least \(2(n-1)\) entries zero among the off-diagonal coordinates. Since \(h\le n-1\) and \(n\ge3\), this too has dimension at most \(N-h-2\). The height bound for \(h\) equations gives the reverse dimension inequality on every component.

We spell out the scheme implications. In a polynomial ring this expected codimension for the homogeneous equations gives a regular sequence and a Cohen–Macaulay quotient (see [Stacks, Tag 02JN](https://stacks.math.columbia.edu/tag/02JN), applied at the homogeneous maximal ideal, or locally at closed points). Differentiation gives (5), with nonzero scalar factors \(j+1\). Dependence means precisely that \(\sum_{j=1}^h a_jX^j\) is diagonal for some \(a\ne0\). On connected support it must be scalar by commutation and zero by trace. This is impossible at minimal polynomial degree \(n\). Thus the whole scheme is regular in codimension one, and the Cohen–Macaulay property gives \(S_2\). By [Serre's criteria](https://stacks.math.columbia.edu/tag/033P) it is reduced and normal. Every component of a homogeneous cone contains its vertex, whereas a normal local ring is a domain. There is just one component. Successive multiplication by the regular sequence gives the Hilbert series and its leading pole gives the degree.

For the sharper connected criterion, dependence forces minimal polynomial degree at most \(h\). If the distinct nonzero eigenvalues are \(\lambda_1,\ldots,\lambda_r\), then \(r\le h\). The first \(r\) trace equations give a Vandermonde system times \(\operatorname{diag}(\lambda_i)\) on the multiplicities. It is nonsingular, forcing \(r=0\). Nilpotence of index at most \(h\) follows. The converse follows from (5).

For rationality write \(X=\left(\begin{smallmatrix}B&c\\ u&0\end{smallmatrix}\right)\), \(u\) a row. The identity
\[
      \det(tI-X)=t\det(tI-B)-u\,\operatorname{adj}(tI-B)c
\]
makes the equations for \(u\) affine linear. Their coefficient columns, up to sign, are a unit triangular recombination of \(c,Bc,\ldots,B^{h-1}c\), by expanding the resolvent at infinity. They are independent on a nonempty open base chart, as witnessed by the shift \(Be_i=e_{i+1}\) ending in zero and \(c=e_1\). Solve for \(h\) entries of \(u\) there. This exhibits a dense open rational chart. For \(n=2\) the sole necessary equation is \(X_{12}X_{21}=0\), which also verifies the small-order assertion. \(\square\)

At the full cutoff this is the zero-diagonal nilpotent locus, also appearing before taking a torus quotient in [Setiabrata, §1](https://math.mit.edu/~setia/hikita-surjectivity-arxiv.pdf). For both named supports of §2 at their binary points, choose for each \(j=1,\ldots,q-1\) a pair at distance \(j\), of displacement \(jd\) or class difference \(j\). Its entry in \(X^j\) is positive and in all earlier powers is zero. Thus (5) has rank \(q-1\). The trace tangent cone at either point is the linear space (5). The trace local dimension can be much larger than in (3).

The inclusion \(\mathcal M\subseteq\mathcal T\) is strict for \(n\ge3\). Pad the matrix
\[
                  \begin{pmatrix}0&1&1\\1&0&0\\-1&0&0\end{pmatrix}
\]
by zeros. Its cube vanishes despite two digons. On nonnegative real points positivity of walk weights gives equality of the two loci, in particular on Boolean points. In characteristic \(p\), even the Boolean equivalence fails on \(p\) disjoint digons, for which every trace vanishes in the field. The characteristic-zero scheme theorem makes no assertion there.

## 4. The directed graph polynomial

Use
\[
 P_D=\prod_{u\to v}(x_u-x_v),\qquad
 \operatorname{AT}(D)=1+\min\{\|\alpha\|_\infty:[x^\alpha]P_D\ne0\}
\]
over \(\mathbb Q\). This number is orientation-independent on a fixed simple underlying graph. The coefficient at the prescribed outdegrees retains orientation information. Let \(\mathcal E_D(t)=\sum_F t^{|F|}\) over all balanced arc subsets, including the empty subset. Its value at \(-1\) is that coefficient by [Pillar 3, §6.5](../astra_datg3_quiver_path_algebra_nullstellensatz_modq_allq/report.md).

### Theorem 3. Windows, ordered cliques and arbitrary substitutions

Let \(n=qd+1\), \(a=\lfloor n/(d+1)\rfloor\), \(m\ge1\), and \(G=I(n,d)[T_m]\) with every child \(T_m\). Then
\[
 \operatorname{AT}(G)=\left\lceil\frac{nm}{a}\right\rceil,\qquad
 \mathcal E_G(-1)=
   \begin{cases}
     \displaystyle\frac{(m(d+1))!}{(m!)^{d+1}} & d+1\mid n,\\
     0 & d+1\nmid n.
   \end{cases}                                                       \tag{6}
\]
This includes the interval and \(C_{q+1}[T_m]\). The evaluation uses the coloring geometry of powers of circuits, for which see [Prowse and Woodall](https://doi.org/10.1007/s00373-002-0486-8). We give the coefficient arguments, including a finite formula for every substitution below.

**Proof.** We use the following interpolation form of the [Combinatorial Nullstellensatz](https://doi.org/10.1017/S0963548398003411). For \(\deg P\le\sum b_v\) and any lists \(S_v\) of \(b_v+1\) distinct scalars,
\[
 [x^b]P=\sum_{z\in\prod S_v}
              \frac{P(z)}{\prod_v\prod_{t\in S_v\setminus\{z_v\}}(z_v-t)}.
                                                                         \tag{7}
\]
Univariate Lagrange interpolation gives zero on exponents below \(b_v\) and one on \(b_v\). Every monomial under the total degree cap other than the target is below in some coordinate. This proves (7) and implies the chromatic lower bound for AT.

An independent set uses at most one label per block and cyclic separations at least \(d+1\), giving independence number \(a\) by equal spacings \(d+1\) with the residual gap added at the seam. Thus \(k=\lceil nm/a\rceil\) is a lower bound. When \(a=1\) the graph is complete and a Vandermonde monomial gives equality. Otherwise place each block as \(m\) consecutive positions starting at \(\lfloor iak/n\rfloor\) on a circle of length \(ak\), periodically extending starts to all integers. Consecutive starts differ by at least \(m\), and the span from start \(i\) to start \(i+d+1\) is at most
\(\lceil(d+1)ak/n\rceil\le k\).
All required edges occur in \(I(ak,k-1)\). Its outdegree coefficient is \(k!\). Indeed (7) on a common list of size \(k\) permits only repetitions of a permutation, since each \(k\)-window uses all colors. At every vertex the outgoing differences exactly cancel its denominator. The ambient polynomial is therefore nonzero modulo \((x_v^k:v\in V_{\rm ambient})\). It is divisible by \(P_G\) up to sign, proving the upper bound, also over primes larger than \(k\).

For the second assertion put \(K=m(d+1)\), and label vertices in each block \(j=0,\ldots,m-1\) from source to sink. Their outdegrees are \(K-1-j\). Use (7) with the lists \([K-j]=\{1,\ldots,K-j\}\). Equivalently sum over the full lists \([K]\) using the full denominators and insert into the numerator the factors
\[
                         f_j(x)=\prod_{r=K-j+1}^{K}(x-r).
\]
Indeed these vanish at discarded colors and cancel the extra factors elsewhere. Each \(d+1\) successive blocks partition the \(K\) colors. Block color sets repeat with period \(d+1\), impossible unless \(d+1\mid n\), since a smaller gcd period repeats a nonempty set inside one window.

Fix an ordered partition of \([K]\) into the first \(d+1\) block sets. At each vertex all differences to colors outside its block cancel against outgoing interblock factors. In a block with assigned colors \(s_0,\ldots,s_{m-1}\) the internal Vandermonde cancels one direction of the remaining denominator for each pair. Summing over the orders of these colors leaves
\[
 \sum_{\pi}\frac{\prod_j f_j(s_{\pi(j)})}
                  {\prod_{j<l}(s_{\pi(l)}-s_{\pi(j)})}
   =\frac{\det(f_j(s_l))_{j,l}}{\prod_{j<l}(s_l-s_j)}=1
\]
by monicity and consecutive degrees. These sums factor independently over all blocks. Counting the ordered partitions gives (6). \(\square\)

**Full coefficient rule.** For arbitrary \(B[H_i]\) use separate slots for the labels of every child. Define
\[
 K_D(z,t)=\prod_{u\to v}(1+t z_v/z_u).
\]
Multiply the children's \(K\)'s by one factor per base arc \(i\to j\), using \(X=V_i,\ Y=V_j\). That factor is
\[
 \sum_{\substack{0\le r_u\le |Y|,\ 0\le c_v\le |X|\\ |r|=|c|}}
 t^{|r|}z_X^{-r} z_Y^c
        [y^c]\prod_{u\in X}e_{r_u}(y_Y),                             \tag{8}
\]
where \(e_i\) is elementary symmetric. In fact the binary incidence table of chosen crossing edges has margins \(r,c\), and its rows choose subsets independently. If \(k_{\beta,l}=[z^\beta t^l]K_D\) and \(b=d^+\) on the result, then
\[
 \mathcal E_D(t)=\sum_l k_{0,l}t^l,\qquad
 [x^{b+\beta}]P_D=\sum_l(-1)^l k_{\beta,l},\qquad
 \operatorname{AT}(D)=1+\min_{\beta:\,\sum_l(-1)^lk_{\beta,l}\ne0}
                                      \max_i(b_i+\beta_i).
\]
This computes the number by bounded integer convolutions from the blocks, including nonuniform children. It also gives even and odd counts by half the sum and difference of \(\mathcal E_D(1)\) and \(\mathcal E_D(-1)\). For any specified variable order the lexicographic leading term assigns each edge to its earlier endpoint and has sign \((-1)^{\#\{\text{arcs pointing to the earlier endpoint}\}}\), by multiplication of leading terms. Formula (8) can be exponential. It requires the unbalanced child data as well as the balanced counts.

## 5. Permanent bounds and their cost

Write \(Q_{D,q}=\prod_i L_i\). Its squarefree top coefficient is \(\operatorname{per} M\), by assigning distinct columns to the factors. Inserting the signs of the assignments gives \(\det M\). Equivalently these are sums over disjoint directed cycle collections with weights \(q^{\sum |C|}\), respectively with the further factors \(\prod_C(-1)^{|C|-1}\). The permanent is always positive. Its nonvanishing alone imposes no score bound.

For \(a\in\mathbb N^V\), \(m=|a|\ge1\), let \(F_a=\prod_i L_i^{a_i}\). For \(N\ge m\) define
\[
 C_{a,N}=\max_{|\alpha|=N}
       \frac{[x^\alpha]\,S^{N-m}F_a}{\binom{N}{\alpha}},\qquad
 \rho_a=\max_{\Delta} F_a .
\]
Here \(N\) denotes an elevation degree. Denote falling factorials by \((u)_j\).

### Theorem 4. A finite permanent test and the equality obstruction

Each individual ratio is \(\operatorname{per} B/N!\), where \(B\) uses \(a_i\) copies of row \(i\) of \(M\), \(N-m\) ones rows, and \(\alpha_j\) copies of column \(j\). We have
\[
       v^m\le \rho_a\le C_{a,N+1}\le C_{a,N}
                 \le \rho_a\,\frac{N^m}{(N)_m}.                       \tag{9}
\]
Some \(C_{a,N}<1\) exists exactly when \(v<1\). Some \(C_{a,N}\le1\) exists exactly when \(v<1\) or there is a sink. Nevertheless there is a finite test also for the weak target. Put \(H=(q(n+1))^{n+1}\), \(N=H^2+H+1\). Then
\[
       v\le1\quad\Longleftrightarrow\quad
       C_{a,N}<(1+1/H)^m\text{ for some }1\le m=|a|\le H.           \tag{10}
\]
With the actual product \(a=\mathbf1\), on \(C_n\), \(n=q+2\), the least \(N_*\ge n\) giving \(C_{\mathbf1,N_*}\le1\) satisfies
\[
       n(\lfloor n/2\rfloor-3)\le N_*\le \binom n2+n-1.
                                                                         \tag{11}
\]
In particular its leading term is \(n^2/2\).

**Proof.** For a fixed column multiset every assignment is counted \(\prod_j\alpha_j!\) times in the permanent. After division by \(N!\) this is the expected product on \(m\) ordered distinct slots from a population of \(N\) labeled slots. Sampling with replacement gives \(F_a(\alpha/N)\). The event of distinct slots has probability \((N)_m/N^m\), proving the last bound by nonnegativity. Multiplication by \(S\) takes each normalized coefficient to an average of the preceding ones with weights \(\alpha_j/(N+1)\) at the new index. Evaluation on \(\Delta\) is a multinomial average. A primal optimum gives the left inequality.

Choose a rational optimal dual \(p=a/m\). Then \(F_a^{1/m}\le p^\top Mx\le v\) on \(\Delta\) by AM–GM. Thus \(\rho_a=v^m\), proving the strict criterion. For (10), a vertex of the dual LP in \(p,v\) has a common denominator at most \(H\) by Cramer's rule and the bound \(q(n+1)\) on every row norm of a square active system. Hence \(v>1\) implies \(v\ge1+1/H\). When \(v\le1\) take that vertex and use \(N/(N-H)<1+1/H\) in (9). This proves both directions.

Suppose now \(v=1\) and \(C_{a,N}\le1\). Let \(w\) be a primal optimum with support \(T\). The coefficientwise nonnegative difference \(S^N-S^{N-m}F_a\) vanishes there, so every coefficient supported in \(T\) is zero. Canceling \(S^{N-m}\) after restriction gives \(F_a|_T=(S|_T)^m\). Unique factorization forces every used linear form to be proportional to \(S|_T\). All proportionality constants are one, since at \(w\) each is at least one and the product is one. The only entry equal to one in row \(i\) is at \(i\). Thus \(T=\{i\}\) and only row \(i\) is used. An out-neighbor would give \(F_a(e_j)=q^m>1\). Conversely a sink supplies \(L_i=x_i\) and the bound in degree one.

On \(C_n\) uniform strategies give \(v=(n-1)/n\). For the upper bound of (11), use (9) and
\[
 \log C_{\mathbf1,N}\le n\log(1-1/n)+\sum_{j<n}-\log(1-j/N)
                <-1+\frac{n(n-1)}{2(N-n+1)} .
\]
For the lower bound put \(h=\lfloor n/2\rfloor-3\). If \(h\le1\) it is automatic. At \(N=nh\) consider balanced counts \(h\) at each column. Tilt the independent draws by their row entries. Each row then chooses itself with probability \(1/(n-1)\) and its successor with probability \(q/(n-1)\), followed by a uniform choice of one of \(h\) labels. By conditioning, the balanced coefficient ratio is
\[
            (1-1/n)^n\,\frac{(nh)^n}{(nh)_n}\,
                   \Pr_{\rm tilted}(\text{no repeated label}).
\]
Only adjacent rows can collide. The union bound gives collision probability at most \(nq/(h(n-1)^2)<1/h\). For \(h\ge2\) the log of the ratio therefore exceeds
\[
       -1-\frac1{n-1}+\frac{n-1}{2h}-\frac1{h-1}
       \ \ge\ \frac5{2h}-\frac1{n-1}-\frac1{h-1}>0 ,
\]
since \(n\ge2h+6\). Monotonicity proves (11). \(\square\)

**How the endpoint is approached.** Suppose \(v=1\), \(p=a/m\) is dual feasible and \(F_a\) has a unique maximum \(w\) on \(\Delta\). Then
\[
       \lim_{N\to\infty} N(C_{a,N}-1)
                   =\frac{m(q-1)}2(1-p^\top w).                     \tag{12}
\]
Indeed list the repeated rows as \(R_1,\ldots,R_m\), with \(\ell_i(x)=R_i x\). For \(x=\alpha/N\) expand the expectation with replacement after excluding equal-slot pairs. The normalized ratio equals
\[
 F_a(x)+\frac1N\left\{\binom m2F_a(x)
   -\sum_{i<j}\Big(\sum_k R_{ik}R_{jk}x_k\Big)
              \prod_{l\ne i,j}\ell_l(x)\right\}+O_{D,a}(N^{-2}).
\]
Two distinct coincidences have probability \(N^{-2}\) and entries are bounded, so this expansion is uniform even on faces. Maximizing grid points tend to \(w\) by compactness and (9). For a lower bound round \(Nw\) within its support to counts of sum \(N\) with bounded errors. The linear term in the Taylor expansion of \(F_a\) there is zero along that face, so the rounding loses \(O(N^{-2})\). Together with \(F_a\le1\) this identifies the limit as the expression in braces at \(w\). Every used \(\ell_i(w)=1\) and \(\sum_i R_{ik}=m\) on the support. Also \(M_{ik}^2=qM_{ik}-(q-1)[i=k]\). Expanding the square of the column sum now gives (12). On the tight interval take \(a=\mathbf1\). Equality in AM–GM forces \(Mw=\mathbf1\), unique since \(\det M\equiv1\bmod q\). The limit is \((q-1)(n-1)/2\).

**A test with no repeated factors and no elevation.** For \(k\ge25\), take \(n=kq\) and add to \(C_n\) the arcs \(i\to k\) for \(0\le i\le k-2\). The graph is strong and every simple cycle can use at most one shortcut, giving length at least \(n-k+1>q\). The uniform dual fails at column \(k\), of sum \(1+kq=n+1\). Divide the first \(k\) rows by \(k\). Each new column sum is at most \(q+1\). Thus
\[
       Q_{D,q}(x)\le
         \left(\frac{k^{1/q}(q+1)}{n} S(x)\right)^n
           \le (3S(x)/10)^n\qquad(x\ge0).
\]
At \(|\alpha|=n\), \([x^\alpha]Q_{D,q}\prod_j\alpha_j!\le Q_{D,q}(\alpha)\), using \(0^0=1\). This is at most \((3n/10)^n<n!\), since \(n!>(n/3)^n\) follows by induction from \((1+1/n)^n<3\). Thus \(C_{\mathbf1,n}<1\) on the same graph.

## 6. A nonvanishing test, digits and affine zero counts

Introduce the score monomials and a truncated ring
\[
        U=\sum_i X^{M_{i,:}},\qquad
        R_B(K)=K[X_1,\ldots,X_n]/(X_j^{B+1}:1\le j\le n).
\]
Let \(\mathcal P=\{p\in\Delta:M^\top p\le\mathbf1\}\). Write \(b_*\) for the least positive denominator of a point of \(\mathcal P\), or infinity if empty. A denominator means any common denominator. This polynomial uses the whole marked score row as one monomial. The characteristic issue is related to the general splitting-polytope framework of [Hernández](https://www.cambridge.org/core/journals/nagoya-mathematical-journal/article/fpurity-versus-log-canonicity-for-polynomials/C2B1AC4DE840F29BF067D7E9C8FE25CC).

### Theorem 5. Exact characteristic threshold and a residue certificate

Over \(\mathbb Q\), \(U^B\ne0\) in \(R_B\) precisely when \(\mathcal P\) contains a point of denominator \(B\). Thus the first surviving positive power is \(b_*\), and \(v\le1\) iff such a power exists, equivalently one exists through \(H\) of (10). In characteristic \(p\) prime,
\[
 \begin{aligned}
 \exists B\ge1:\ U^B\ne0\text{ in }R_B
    &\ \Longleftrightarrow\ b_*<p,\\
 U^{p^e-1}\ne0\text{ in }R_{p^e-1}\quad(e\ge1)
    &\ \Longleftrightarrow\ (p-1)\mathcal P\cap\mathbb Z^n\ne\varnothing .
 \end{aligned}                                                        \tag{13}
\]
The first surviving positive degree in the first line is again \(b_*\) when finite and \(<p\). If \(D\) is sinkless then no prime \(p\le q\) works. If \(v<1\) every sufficiently large prime works even in the second line.

For the residue version take positive integers \(r_j\), \(R=\sum r_j\), with \(Mr\le R\mathbf1\). Replace each \(X_j\) in \(U\) by a product of \(r_j\) distinct new variables, all blocks disjoint, to get \(U_r\). Write \(Z_p(r)\) for the number of affine zeros over \(\mathbb F_p\). Then
\[
 Z_p(r)\equiv(-1)^{R+1}[X^{(p-1)\mathbf1}]U^{p-1}\pmod p.           \tag{14}
\]
In particular \(p\nmid Z_p(r)\) certifies \(v\le1\). It holds exactly when \(y=M^{-\top}\mathbf1\) is a nonnegative probability and \((p-1)y\) is integral. If \(d_0=\max_i(Mr)_i<R\), then the stronger divisibility \(p^{\lceil(R-d_0)/d_0\rceil}\mid Z_p(r)\) holds.

**Proof.** Expansion gives terms
\[
                 \binom{B}{u} X^{M^\top u},\qquad |u|=B.
\]
The exponent vectors for different \(u\) are distinct as integer vectors since \(M\) is invertible over \(\mathbb Q\). This also precludes collisions of monomials after base change, even at primes dividing \(\det M\). A surviving exponent is exactly \(M^\top u\le B\mathbf1\), proving the rational assertion by minimax and the vertex bound. Over \(\mathbb F_p\) write \(B=\sum b_jp^j\). Frobenius factors the power as \(\prod_j(\sum_i X^{p^j M_{i,:}})^{b_j}\). The contributing \(u_i\)'s therefore add without carries, and every such multinomial is nonzero as its digit factorials are units. For the highest place \(p^l\) put \(t_i=\lfloor u_i/p^l\rfloor\). Then \(|t|=b_l>0\), \(M^\top t\le b_l\mathbf1\) by nonnegativity and integrality. Conversely \(B=b_*<p\) needs no carries. At \(B=p^e-1\) the highest digit is \(p-1\), and a solution at \(p-1\) can be repeated in all places. This proves (13).

Every positive \(u_i\) on a sinkless graph costs at least \(q\) at some column, so \(b_*\ge q\). For strict slack, rounding \(B\pi\) for a strictly feasible law \(\pi\) to integer counts of sum \(B\) with coordinate errors at most one costs at most \(nq\) per column, absorbed for large \(B\).

Finally sum \(1-U_r^{p-1}\) over the field. A monomial contributes modulo \(p\) only if each exponent is a positive multiple of \(p-1\), by the power sums in the field. The total degree bound \(R(p-1)\) forces all exponents to equal \(p-1\). The resulting sign is \((-1)^{R+1}\). An exact central exponent is equivalent to the unique count vector \((p-1)y\) having the prescribed total and nonnegative integral entries. Its multinomial is a unit. The last divisibility is [Katz's theorem](https://www.math.mcgill.ca/goren/SeminarOnCohomology/Katz.pdf) for a single polynomial. \(\square\)

For \(I(qd+1,d)\) use all \(r_j=1\). The residue is nonzero exactly for \(p\equiv1\bmod n\), and then the coefficient in (14) is \((p-1)!/(((p-1)/n)!)^n\). The two tests in (13) have distinct arithmetic conditions. A prime exceeding \(n\) always works in some degree. Passing to \(p^e-1\) can never repair a failed first digit.

**Separation from earlier sufficient conditions.** Put \(g=q+1\) and replace one vertex of \(C_g\) by \(I(g,1)\), the other \(q\) vertices by \(I(g^2,q+2)\). These orders are \(1+qd_i\). On a child of size \(s_i\) give each label mass \(1/(g s_i)\). Both score vectors are one, by internal regularity and the two adjacent block totals. This common law \(w\) is the unique dual by positivity and invertibility. Hence \(b_*=g^3\), \(r=g^3w\) gives (14), and its nonzero residues are exactly \(p\equiv1\bmod g^3\).

* For each arc its endpoints have a common out-neighbor. Use the next block for an internal arc and an internal successor of the head for a crossing arc. A reachable selection of at least two tails therefore puts a triangle in the union of their undirected stars. This rules out [Pillar 19, Theorem 19](../astra_datg19_polyhedral_tropical_ehrhart_lorentzian_allq/report.md).
* Fix a root \(r_0\) in the small block. A mass-\(q\) packing \(u\) of open rows avoiding \(r_0\), with \(A^\top u\le\mathbf1\), would satisfy
  \[
    q=u^\top Mw=u^\top w+q\,u^\top Aw
                    \le q w_{r_0}+q(1-w_{r_0})=q .
  \]
  Equality puts all the mass on maximum-weight vertices, precisely the small block. This overloads each head in the next block. The rooted degree-two generation tests in [Pillar 27, Theorem 5](../astra_datg27_directed_commutative_algebra_symbolic_powers_allq/report.md) imply such a packing at every root, so they fail here, as does the global generation test. All rows have size above two. Its separate power test (11) would give integers \(u\) of mass \(qb+a\), \(u_i\le a\), \(A^\top u\le b\mathbf1\). Every marked load must be tight by pairing with \(w>0\), forcing \(u_i=a\) everywhere and contradicting uniqueness of the nonuniform dual.

Thus the marked truncated power can succeed where these hypotheses fail. The exact Waldschmidt identity of [Pillar 27, Theorem 1](../astra_datg27_directed_commutative_algebra_symbolic_powers_allq/report.md) and the hereditary inverse criterion of [Pillar 19, Theorem 16](../astra_datg19_polyhedral_tropical_ehrhart_lorentzian_allq/report.md) concern different presentations or quantifiers. The rational part of (13) is an algebraic form of grid feasibility. Its additional content in positive characteristic is the digit restriction and the point-count test.

## 7. A finite counterexample scheme and exact proof degree

An ideal for inequalities requires a choice of presentation. We give one for arbitrary hosts and another for fixed score matrices. Both keep a single total-size equation separate from an order ideal of admissible partial assignments. This choice is essential for the lower bound. For a system of equations \(f_i=0\), the Hilbert Nullstellensatz refutation degree here is the least possible \(\max_i\deg(h_i f_i)\) in \(1=\sum_i h_i f_i\).

### Theorem 6. Staircases and the last degree of a refutation

Let \(l\ge1\) and let \(Y\subseteq\mathbb N^l\) be a finite nonempty downset for coordinatewise order, and write \(\alpha=\max_{u\in Y}|u|\). Work over \(\mathbb Q\), or in characteristic \(p>\max(\alpha,T)\) when testing a positive integer total \(T\). Put \(L=\sum_i x_i\), \(f_a=\prod_i(x_i)_{a_i}\). The vanishing ideal of \(Y\) has universal reduced Gröbner basis
\[
                \{ f_a : a\text{ minimal outside }Y\}.                \tag{15}
\]
Its associated graded quotient for the total-degree filtration has Hilbert series \(\sum_{a\in Y}t^{|a|}\). Adding \(T-L=0\) is inconsistent exactly for \(T>\alpha\), and then the exact refutation degree in this presentation is \(\alpha+1\). The normal form of the forced multiplier of \(T-L\) is
\[
                 H_T=\sum_{a\in Y}
               \frac{\binom{|a|}{a}}{(T)_{|a|+1}} f_a.              \tag{16}
\]

**Proof.** Each \(f_a\) outside the staircase vanishes on \(Y\), with leading monomial \(x^a\) in every order and all other terms strict divisors. For minimal excluded \(a\) all these divisors lie inside. Division leaves a span of \(\{x^a:a\in Y\}\) and never raises total degree. The \(f_a\) for \(a\in Y\) are triangular on the points of \(Y\), with diagonal entries \(\prod_i a_i!\) invertible. Thus this span has exactly the quotient dimension and no further relations. This proves (15) and the Hilbert series. The attainable sizes fill the integer interval from zero to \(\alpha\).

For \(T>\alpha\), the multiplier of \(T-L\) must be its inverse in the point algebra. On a point of size \(l_0\le\alpha\) use
\[
 \frac1{T-l_0}=\sum_{k=0}^{l_0}\frac{(l_0)_k}{(T)_{k+1}},
 \qquad
 (L)_k=\sum_{|a|=k}\binom{k}{a} f_a .
\]
The first identity telescopes after multiplying by \(T-l_0\). The second counts ordered draws from labeled groups and is a polynomial identity over the integers. Terms outside \(Y\) vanish, giving (16). Every top index of \(Y\) has a nonzero leading coefficient there. Hence every multiplier has degree at least \(\alpha\), by degree-nonincreasing division. Conversely divide \(1-(T-L)H_T\) by (15). The remainder vanishes and all products in the division have degree at most \(\alpha+1\). \(\square\)

**Literal hosts.** Take any nonempty set of possible arcs \(E_0\) on \(n\) labels, \(d\ge1\), \(n\le qd\). Use its Boolean subsets that are free and have at most \(d\) arcs per tail. The basis (15) consists of Boolean equations, short cycle products present in the host and all products of \(d+1\) distinct arcs of one tail. Set \(T=nd\). This tests existence of a literal counterexample inside \(E_0\), since a graph with minimum degree at least \(d\) can be thinned row by row. On the complete loopless host this is the order-\(n\), floor-\(d\) problem. In the infeasible case the degree is exactly
\[
             1+\max_{F\subseteq E_0\ {\rm free}}\sum_i\min(d,d_F^+(i)).
                                                                         \tag{17}
\]
Indeed thinning attains this size and no allowed subset exceeds it. Formula (17) is an extremal characterization, with no assumption of uniform feasibility or efficient computation. For \(n\le q\) the host problem on all arcs has the explicit maximum \(\sum_{j=0}^{n-1}\min(d,j)\), by topological order and a thinned transitive tournament. For \(d=1\) compare the different row-equality presentation of [Pillar 37, §5](../astra_datg37_proof_complexity_sos_certification_barriers_allq/report.md).

If the host has no arcs, including the one-label complete loopless host, the total equation is the nonzero constant \(nd\). Its refutation degree is zero. For nonempty hosts the variable count in Theorem 6 is positive. At the critical order \(n=qd\) on the complete host, deleting one vertex of \(I(qd+1,d)\) leaves \(nd-d\) arcs with all rows under the cap. Consequently any refutation in (17) has degree between \(nd-d+1\) and \(nd\). This conditional lower bound uses no assumption that CH holds at the given order.

**Fixed graphs.** For \(B\ge1\) use one integer variable per label. Impose the basis of one of the following two downsets and then the total equation \(T-L=0\) with \(T=B\).
\[
 \begin{aligned}
   Y_B^- &= \{u\in\mathbb N^V:M^\top u\le B\mathbf1\},\\
   Y_B^+ &= \{u\in\mathbb N^V:(qJ_0-M)u\le((q-1)B-1)\mathbf1\}.
 \end{aligned}                                                        \tag{18}
\]
Here \(J_0\) is the all-ones matrix. Both coefficient matrices are nonnegative with strictly positive diagonals, ensuring finiteness. The first tests a dual probability on the \(B\)-grid. In the second, at total \(B\), the inequalities are exactly \(Mu\ge(B+1)\mathbf1\), a strict failure on that grid. Thus for \(v\le1\), \(\alpha_B^+\le B-1\) by thinning. If \(v>1\) some \(B\le H\) works by applying the same active-system argument as in (10) to the primal LP, clearing the value denominator as well. These are finite procedures. No large margin is imposed on a hypothetical failure.

The Gröbner basis in (18) is explicit without a point enumeration. For each single row \(c\) with cap \(b\), take all \(a\) with \(c a>b\) and \(c a-c_i\le b\) for every \(a_i>0\). Retain the divisibility-minimal indices in the combined lists. These are exactly the minimal violations. In particular the degrees in (15) have maximum \(\max |a|\) over the retained indices. For \(Y_B^+\) the elementary pure-power bound per coordinate is \(\lfloor((q-1)B-1)/\max_i(q-M_{ij})\rfloor+1\), the exact first excluded pure power.

**Exact maximum Gröbner degree for the dual.** On any sinkless free graph containing an arc \(i\to j\) with \(O(i)\cap O(j)=\varnothing\), write \(b_0=\lfloor B/q\rfloor\). The largest degree in the reduced basis for \(Y_B^-\) is
\[
 \max\left(\{b_0+1\}\ \cup
   \{u+(B+1-u)/q:1\le u\le b_0,\ u\equiv B+1\bmod q\}\right).
\]
In fact each pure minimal violation is at \(b_0+1\), since each tail has an exit. Every mixed minimal violation has each coordinate at most \(b_0\). A violated column forces its support to consist only of that head and predecessors. Without the head the minimal total is \(b_0+1\). With head multiplicity \(u>0\) the load is exactly \(B+1\), by removing one head unit. This gives the displayed upper bound. Conversely put \(u\) units at \(j\) and \((B+1-u)/q\) at \(i\). The latter count lies between one and \(b_0\). By disjointness and absence of a reverse arc only column \(j\) can be overloaded, and removing either kind of unit repairs it. Thus all listed degrees occur. The hypothesis holds on the interval by taking step \(d\), and on \(G_h\) of §8 by taking an arc whose tail has a unique exit.

On \(I(n,d)\), \(n=qd+1\), the dual system is feasible exactly for \(n\mid B\), by positivity of the uniform primal and invertibility. For either sign there is a short finite expression for the full staircase polynomial. Let \(b\) be the cap in (18), and use the alphabet \(0,\ldots,B\). On words of length \(d\), the transition
\[
            (x_0,\ldots,x_{d-1})\longrightarrow(x_1,\ldots,x_d)
\]
has weight \(t^{x_0}\) if its test holds and zero otherwise. For the minus sign use \(x_d+q\sum_{j<d}x_j\le B\), obtaining a matrix \(P^-\). For the plus sign at proposed total \(l\) use \(x_0+q\sum_{j=1}^d x_j\ge ql-b\), obtaining \(P_l^+\). The two series are
\[
         \operatorname{tr}((P^-)^n),\qquad
         \sum_{l=0}^{nB}t^l[t^l]\operatorname{tr}((P_l^+)^n).
\]
All coordinates are within the alphabet by the diagonal bounds. A closed walk with fixed starting index records one labeled cyclic word. The incoming and outgoing tests are precisely (18) at that total. This uses the transfer idea of [Pillar 19, Proposition 4](../astra_datg19_polyhedral_tropical_ehrhart_lorentzian_allq/report.md), now for every partial size. One plus the top nonzero degree gives the exact refutation cost whenever infeasible.

**An unbounded exact sequence of degrees.** If \(v=1\) and an optimal primal law has denominator \(t_0\), then for
\[
                        B=1+l t_0,\qquad l\in\mathbb N,
\]
the strict grid system has exact refutation degree \(B\). Indeed \(u=(B-1)w\) satisfies \((qJ_0-M)u\le(q-1)(B-1)\mathbf1\le((q-1)B-1)\mathbf1\), giving \(\alpha_B^+=B-1\). This applies with \(t_0=n\) on the interval. For an irregular prime example take \(t_0=(q+1)^h\) on the next family. Formula (16) gives the multiplier even when \(B\) is exponentially large.

## 8. Real certificates on the simplex

We recall the prime family used to state the degree separation. A module has identical incidences to each outsider in each direction. Prime means no proper module of size at least two. Let \(g=q+1\), \(h\ge2\). Starting at a marked singleton \(b\), nest the current graph in slot zero of a \(C_g\), leaving the other \(q\) slots singleton, \(h\) times. At level \(j\) counted from the outside denote the singletons by \(u_{j1},\ldots,u_{jq}\). Add \(z\) with only \(b\to z\) and \(z\to u_{11},u_{12}\). We use [Pillar 37, Theorem 5](../astra_datg37_proof_complexity_sos_certification_barriers_allq/report.md) for its strong, prime, free, tight graph \(G_h\) of order \(qh+2\), with unique dual
\[
               w_{u_{ji}}=g^{-j},\qquad w_b=g^{-h},\qquad w_z=0 .
\]
It is irregular, since \(z\) has two exits and some outer singleton has one. The same vector is an optimal primal. On the core both sets of scores are one, and at the added label the primal score is \(2q/g\), the dual load \(qg^{-h}\). In particular \(b_*=g^h\). Thus (13) requires \(p>g^h\) in some degree, and \(p\equiv1\bmod g^h\) at a degree \(p^e-1\). Formula (12) also applies at \(a=g^hw\). Equality in AM–GM and the slack dual column force zero mass at \(z\) and equal scores on the core, which determines the maximizer by invertibility.

### Theorem 7. Minimum product degree versus the linear formulation

In the simplex preordering allow sums of squares times squarefree products of the \(x_i\), modulo \(S-1\). Minimize the proof degree over all \(a\in\mathbb N^V\), \(m=|a|\ge1\), for the polynomial certificates
\[
                            S^m-F_a\ge0 .                            \tag{19}
\]
Any such certificate proves \(v\le1\). If \(v\le1\), a certificate exists of degree \(b_*\). For a tight graph with \(n>1\) the minimum is exactly \(b_*\), even if one only requires pointwise validity in (19) before choosing a proof. In the formulation \(x_i=z_i^2\) on \(\sum z_i^2=1\), pure SOS modulo the sphere equation has minimum degree \(2b_*\) at tightness. Thus the two minima on tight intervals are \(qd+1,2(qd+1)\), and on \(G_h\) they are \(g^h,2g^h\).

For comparison, on the hypograph \(x\in\Delta,\ t\le L_i(x)\) the minimum degree for \(1-t\ge0\) in either the quadratic module or the preordering is one whenever \(v\le1\).

**Proof.** At any strict failure every nonempty score product exceeds one. Conversely take \(a/m\in\mathcal P\), list the \(m\) scores with repetitions as \(y_1,\ldots,y_m\), put \(E_j=e_j(y)/\binom mj\), and \(Y=E_1\). Then \(S-Y\) has nonnegative coefficients. The first summand on the right in
\[
 S^m-F_a=(S-Y)\sum_{l=0}^{m-1}S^{m-1-l}Y^l+
             \sum_{k=1}^{m-1}Y^{m-k-1}(Y E_k-E_{k+1})
\]
has nonnegative coefficients. Each term in the second sum uses
\[
 m(m-k)\binom mk(Y E_k-E_{k+1})
           =\sum_{i<j}(y_i-y_j)^2 e_{k-1}(y_{\widehat i,\widehat j}).\tag{20}
\]
To check it, the square terms on the right sum to
\((m-k)(e_1e_k-(k+1)e_{k+1})\), and the cross terms contribute \(-k(k+1)e_{k+1}\). The sum telescopes. Products of nonnegative linear forms expand into nonnegative monomials, each a square times a squarefree monomial up to a positive factor. This is a homogeneous Schmüdgen-type certificate of degree at most \(m\) and becomes an SOS of degree \(2m\) after squaring coordinates.

Suppose \(v=1\) and (19) holds on \(\Delta\). At an optimal primal \(w\), every used score equals one. Differentiate \(F_a\) from \(w\) toward \(e_j\). Its one-sided derivative \(\sum_i a_i(M_{ij}-1)\) is nonpositive by maximality. Thus \(a/m\) must be dual feasible, proving the lower bound on \(m\) even for boundary optima. For \(n>1\), no \(L_i\) is a multiple of \(S\). The degree-\(m\) form \(S^m-F_a\) is therefore not divisible by \(S\). It retains degree \(m\) on the affine hyperplane, since cancellation by the equality would require divisibility of the top form. Similarly \(\sum z_i^2\) is irreducible over \(\mathbb R\) for \(n\ge2\) and divides none of the substituted score factors, so the sphere bound is sharp as well.

Finally any \(p\in\mathcal P\) gives the Putinar-type identity
\[
       1-t=(1-S)+\sum_j(1-(M^\top p)_j)x_j+\sum_i p_i(L_i-t).
\]
The inequality multipliers are nonnegative constants and \(1-t\) depends on \(t\), so degree one is exact. \(\square\)

The same tight inputs illustrate how the choice of polynomial affects what can be certified.

| Certificate | \(I(qd+1,d)\) | \(G_h\), \(g=q+1\) |
|---|---:|---:|
| Permanent bound \(C_{a,N}\le1\) | No finite degree | No finite degree |
| First nonzero \(U^B\) in \(R_B(\mathbb Q)\) | \(B=qd+1\) | \(B=g^h\) |
| Minimum preordering degree for (19) | \(qd+1\) | \(g^h\) |
| Strict grid refutation degree at \(B=b_*+1\) | \(qd+2\) | \(g^h+1\) |
| Linear hypograph degree | \(1\) | \(1\) |

The exponential cost in (19) is for representing a dual mix by whole product multiplicities. It does not imply a lower bound against unrestricted real proofs of the score inequality. On the same prime family the permanent test at threshold one fails in every grade, the preordering succeeds at the precise degree above, and the linear certificate is immediate once the dual is known.

## 9. The rank of an ordered path

Use [Pillar 25, §1](../astra_datg25_directed_hypergraphs_tensors_and_higher_spectral_allq/report.md)'s ordered array
\[
       P_k(i_1,\ldots,i_k)=\prod_{j<k} A_{i_j i_{j+1}},\qquad k\ge2.
\]
Arguments of a tensor as a multilinear form will be vectors. On free graphs these words have distinct labels through \(k=q+1\). We keep the walk convention at longer orders. The closed tensor \(C_k=P_k A_{i_k i_1}\), with entrywise multiplication, vanishes identically through \(q\).

A partition term is the product of multilinear forms on complementary nonempty sets of slots. A slice has one factor on a single slot. Write \(\operatorname{pr}\) and \(\operatorname{sr}\) for the minimum numbers of such terms and slices, respectively. For matrices both give ordinary rank. We use the codimension of the zero set of the contraction in the last slot, as in [Kopparty, Moshkovitz and Zuiddam](https://arxiv.org/abs/2002.09472), taken over the algebraic closure. Denote this geometric rank by \(\operatorname{gr}\).

### Theorem 8. Cuts, analytic bias and full slice rank

Over any field, even for an arbitrary matrix of transition weights \(A\), set \(S_0=V,\ S_{k-1}=\varnothing\) and
\[
      \mu_k=\min_{S_1,\ldots,S_{k-2}\subseteq V}
               \sum_{i=1}^{k-1}\operatorname{rank} A[S_{i-1},V\setminus S_i].
\]
Then
\[
     \operatorname{gr} P_k=\operatorname{pr} P_k=\mu_k
        \ \le\ \operatorname{sr} P_k\ \le\ r=\operatorname{rank}A.     \tag{21}
\]
The following statements are equivalent.

1. \(\operatorname{sr}P_3=r\).
2. For every \(S\subseteq V\), \(\operatorname{rank}A[:,S^c]+\operatorname{rank}A[S,:]\ge r\).
3. Geometric, partition and slice rank all equal \(r\) at every order.

Over a field of size \(P\), define
\[
 B_{ST}=\sum_{U\subseteq T}(-1)^{|T\setminus U|}
                    P^{-\operatorname{rank} A[S,U^c]}.
\]
The analytic bias and analytic rank satisfy
\[
 \beta_k=(B^{k-1})_{V,\varnothing},\qquad
 P^{-\mu_k}\le\beta_k\le 2^{n(k-2)}P^{-\mu_k},\qquad
 \operatorname{ar}P_k=-\log_P\beta_k.                              \tag{22}
\]
Thus along growing finite extensions the analytic rank tends to the cut minimum.

**Proof.** For a chosen sequence of sets, group words \((v_1,\ldots,v_k)\) by the first step \(i\) with \(v_{i+1}\notin S_i\), imposing \(v_j\in S_{j-1}\) for \(j\le i\). At this step split the rectangle \(A[S_{i-1},S_i^c]\) into rank-one matrices and extend by zero. Each term separates the first \(i\) slots from the others. This gives \(\operatorname{pr}P_k\le\mu_k\). Splitting the first matrix alone gives \(\operatorname{sr}P_k\le r\).

A partition decomposition with \(l\) terms gives \(l\) nonconstant multilinear factors omitting the last slot, ignoring any zero terms. Their common zeros include the origin and lie in the vanishing locus of the contraction. The height theorem gives \(\operatorname{gr}P_k\le l\). For the opposite estimate, let
\[
     W_0=\mathbf1^\top,\qquad W_i=(W_{i-1}\odot x_i)A,\quad i<k ,
\]
where the \(x_i\) are rows and \(\odot\) is coordinatewise multiplication. The contraction vanishes exactly for \(W_{k-1}=0\). Stratify that locus by the exact supports \(S_i\) of \(W_i\). Given the earlier rows, vanishing off \(S_i\) has codimension \(\operatorname{rank} A[S_{i-1},S_i^c]\) in \(x_i\), because scaling by the nonzero entries on \(S_{i-1}\) is invertible there. The other support conditions are open. Adding successive fiber dimension bounds gives codimension at least \(\mu_k\) in the finite union. Matrix ranks are unchanged by field extension, proving (21) over the original field.

For \(k=3\) every partition is a slice, so the first two statements are equivalent. Put \(f(S)=\operatorname{rank} A[S,:]\). Under statement 2, for any \(S,T\) one has
\[
 \operatorname{rank} A[S,T^c]
  \ge f(S)-\big(r-\operatorname{rank} A[:,T^c]\big)\ge f(S)-f(T),
\]
by projecting the row space onto \(T^c\). Telescoping gives \(\mu_k\ge r\), proving the equivalence.

For (22), take independent uniform vectors. Averaging a nontrivial additive character over the last slot gives the probability \(W_{k-1}=0\). Given exact support \(S\), the next row is uniform on the span of \(A[S,:]\). Its probability of support contained in \(U\) is \(P^{-\operatorname{rank}A[S,U^c]}\). Inclusion-exclusion gives \(B\). For the lower bound require successive supports merely contained in the sets of a minimizing cut. A smaller previous support can only increase the next conditional probability. For the upper bound use exact support trajectories, each of probability at most \(P^{-\mu_k}\). There are at most \(2^{n(k-2)}\) of them. \(\square\)

**A slice formula when the two ranks differ.** For subspaces \(U_i\) in the argument spaces, the minimum of \(\sum_i\operatorname{codim} U_i\) subject to vanishing on \(\prod_i U_i\) equals slice rank. Indeed annihilate all singleton factors of any decomposition. Conversely extend a basis of each \(U_i\) to a full basis and group the nonzero entries by one slot outside its chosen basis. This also proves the following formula. Start with \(E_0=\langle\mathbf1^\top\rangle\), and minimize over row subspaces \(E_i\subseteq\operatorname{row}A\), \(1\le i<k\):
\[
 \operatorname{sr}P_k=
  \min\left(\sum_{i=1}^{k-1}\operatorname{rank}\Phi_i+\dim E_{k-1}\right),
 \qquad
 \Phi_i(x):w\in E_{i-1}\longmapsto (w\odot x)A\bmod E_i .            \tag{23}
\]
Use \(\ker\Phi_i\) and \(E_{k-1}^\perp\) for one inequality. For the reverse, given annihilating \(U_i\), let \(E_i\) be the span of transitions from \(E_{i-1}\) using \(x\in U_i\). Then \(U_i\subseteq\ker\Phi_i\) and \(U_k\subseteq E_{k-1}^\perp\). Over finite fields this is a finite subspace computation.

### 9.1. Intervals, cyclic classes and density

For \(A\) of \(I(n,d)\), \(n=qd+1\), consecutive row differences in the equations \(Ax=0\) give \(x_j=x_{j+d}\). Since \(\gcd(d,n)=1\) the only possible kernel vectors are constant, and the same holds on the left. Thus all the ranks in (21), including ordinary adjacency rank, are
\[
             n-[\,\operatorname{char}K\text{ is positive and divides }d\,].
\]
Indeed in the singular case any proper subset of columns or rows is independent, so condition 2 holds, and in the invertible case it is automatic.

For a cycle of \(L>q\) nonempty independent classes of sizes \(m_i\), with full forward joins, write \(b_i\) for the class indicators. Then
\[
                   P_k=\sum_{i\bmod L} b_i\otimes\cdots\otimes b_{i+k-1}.
\]
Restrict one label per class and permute each slot to obtain the diagonal tensor of size \(L\). Its prefix zero set has codimension \(L\), since for each label one of its first \(k-1\) coordinates must vanish. This proves all ranks in (21) equal \(L\), including on \(C_{q+1}[E_m]\). The bias is \((1-(1-1/P)^{k-1})^L\) since the class sums in each uniform slot are independent uniform field elements. The closed tensor equals \(P_k\) for \(L\mid k\) and zero otherwise.

There is an exact obstruction to bounding total density from partition and slice ranks alone. At the same \(n>q\), take \(C_n\) and the \(C_{q+1}\) substitution with one \(T_{n-q}\) and all other children singleton. Their arc counts are
\[
                    n,\qquad \binom{n-q}{2}+2(n-q)+q-1.
\]
Both have invertible adjacency in every characteristic. In the substitution, a vector in the right kernel has each class sum zero by the last row of the preceding class. Consecutive internal row differences kill every coordinate except the first in each class, which must then vanish too. Hence all path partition and slice ranks agree and all forbidden closure tensors vanish. The second count is asymptotic to \(\binom n2\) for fixed \(q\). The game values are \((q+1)/n\) and one. For the latter take both laws uniform on the last vertices of the classes. Every row receives score at least one and every dual column load is at most one. Even for regular inputs at \(n=qd+1\), the rational path partition and slice rank profiles agree for minimum outdegrees \(1\) and \(d\) on \(C_n\) and \(I(n,d)\). These comparisons delimit the information in those ranks. They do not rule out a sharp upper bound using further data.

### 9.2. A gap on strong free digraphs

Let \(L=3(q+1)\) cyclic layers have size \(d\ge2\), and repeat the transition word \(I_d,J_d,I_d\), using \(J_d\) for the all-ones matrix. Use no other arcs. The graph is strong since a full join allows every label choice, and the layer projection gives girth \(L\). Then
\[
                  \operatorname{pr}P_4=L,\qquad
                  \operatorname{sr}P_4=L(d+2)/3 .
\]
Each starting layer gives one direct summand, with disjoint blocks in each slot. A window has precisely one full join. Splitting there gives the upper partition bound, and using one common label per layer gives the diagonal lower bound. A summand \(I,J,I\) is \([i=j][k=l]\) on local labels. It has slice rank \(d\), since with total codimension below \(d\) neither bilinear pairing can vanish identically on its pair of subspaces, and the two choices are independent. The upper bound follows by slicing the first slot. A full join at either end leaves a singleton factor, giving rank one.

For completeness, slice ranks add on these direct sums. Order the summands. At index \(i\) project the part of \(U_1\) supported on blocks \(\ge i\) onto block \(i\), and in the other slots project the parts supported on blocks \(\le i\). The projected spaces annihilate the \(i\)-th summand because any lifts can meet only in that block. By successive dimension differences the sum of their codimensions over blocks is the original total codimension. Apply the subspace characterization above, with the reverse inequality given by concatenating decompositions.

### 9.3. Joint blindness of the Eulerian enumerator and tensor ranks

For every cutoff put \(L=2q+4\). On the independent cyclic classes above, double just the cells at positions \(0,r\) for \(r=2,3\). Denote the two graphs by \(D_r\). Both are strong and free of girth \(L\). They have \(L+2\) vertices, \(L+4\) arcs and
\[
   \operatorname{AT}=3,\qquad \mathcal E(t)=1+4t^L,\qquad
   \operatorname{sr}P_k=\operatorname{pr}P_k=L\quad(k\ge2).
\]
They agree even on the analytic biases at every field size, the full closed tensor rank profile and, up to renaming the arcs, the multivariate Eulerian polynomial. Yet their values satisfy
\[
                   v_q(D_3)<v_q(D_2)\le(q+1)/L<1 .                  \tag{24}
\]

**Proof.** A balanced subset has one common flow across the layer boundaries. A singleton-to-singleton join bounds it by one. At flow one each doubled cell independently chooses a label, using its two incident edges. If \(t_e\) mark arcs, the polynomial is
\[
      1+\left(\prod_{\text{ordinary }e}t_e\right)
             \prod_{i=1}^2(t_{i1}^{\rm in}t_{i1}^{\rm out}
                              +t_{i2}^{\rm in}t_{i2}^{\rm out}).
\]
There are \(L-4\) ordinary edges. The four nonempty balanced subsets all have even size, giving signed imbalance five including the empty subset. The outdegrees are at most two, and the number of edges exceeds the vertex count. These give both bounds for AT. The rank claims follow from §9.1.

To see what the enumerator loses, put \(a_i=1/m_i\), \(z=-1/q\). We use the cyclic recurrence of [Pillar 25, §6](../astra_datg25_directed_hypergraphs_tensors_and_higher_spectral_allq/report.md). For clarity the unnormalized primal and dual totals solve \(x_{i+1}=(1-a_ix_i)/q\) and \(y_{i-1}=(1-a_i y_i)/q\). Each composition around the cycle contracts \([0,1/q]\) into itself with strictly positive image. Distribute each total equally in its class. Both score systems are then one and the total masses agree by pairing. Hence \(1/v_r=\sum x_i\). A dual uniform on class representatives gives the upper bound in (24).

Iterating once around the cycle, then summing over all endpoints, gives
\[
 \frac{q(1-z^L/4)}{v_r}=
 \sum_{j=0}^{L-1}z^j\left[L-j+
                 \frac{(j-r)_++(j-(L-r))_+}{4}\right].             \tag{25}
\]
Indeed the products over length-\(j\) windows use \(a_i=1-\tfrac12[i\in\{0,r\}]\). Each special position occurs in \(j\) windows. The numbers containing both in the two possible orders are the two positive parts. The product around a full lap is \(1/4\). Subtracting \(r=3\) from \(r=2\) leaves the difference \(1/4\) in brackets exactly for \(3\le j\le L-3\). Consequently
\[
 q(1-z^L/4)(v_2^{-1}-v_3^{-1})
          =\frac{z^3(1-z^{L-5})}{4(1-z)}<0 .
\]
This proves the separation with no numerical comparison. \(\square\)

The separation concerns the value inside the strict region. Neither graph violates CH. The pair also has identical \(\det(I+tA)\), since every simple cycle uses one label per class and no two are disjoint. The coefficient in (25) that distinguishes the graphs counts joint occurrences of the two exceptional cells on open windows.

## 10. Verification and scope

The [standalone verifier](verify_astra_datg40.py) uses Python integers, modular inverses and rational arithmetic. It has no package, data-file or network dependency. The proofs above cover the unbounded parameters. The following finite computations check the formulas and include independent expansions where possible.

* It enumerates the free support links on complete hosts through order four, checks the first Hilbert coefficients, and matches the signed permutation expansion against disjoint cycle packings through order six. It checks return coordinates and trace differentials on both named families, cancellation examples, and zero counts for disjoint and overlapping cycle systems. In orders three and four it compares homogeneous row spaces for the trace and characteristic equations over \(\mathbb Q\) and \(\mathbb F_{101}\), through degrees six and four respectively.
* It compares full graph polynomials with binary margin convolution, enumerates Eulerian subsets with balance pruning, checks the interval embedding, and compares elevated score coefficients with injective assignments and explicit small permanents. The cycle multiplier bounds are checked by integer inequalities. For (12) it evaluates the balanced coefficient at a single elevated degree per sampled cycle, as a finite check of the correction term.
* It multiplies truncated powers in characteristic zero and over prime fields, counts affine zeros directly on small fields and checks the degree and normal form of (16) over \(\mathbb Q\) and \(\mathbb F_{101}\). It compares the two transfer series with direct grid enumeration, checks the exact dual basis degrees, tests primality by closing every pair under outside distinguishers, verifies exact saddles and expands (20) coefficient by coefficient.
* For paths it compares the cut recurrence and the support transition counts with actual contractions over \(\mathbb F_2,\mathbb F_3\), checks rational and modular matrix ranks, and verifies the diagonal restrictions and the three types of full-join windows. On the two graphs of §9.3 it enumerates the edge-marked balanced subsets and solves both periodic recurrences in rationals.

Run from the project root with assertions enabled.

~~~bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg40_directed_algebraic_geometry_nullstellensatz_slice_rank_allq/verify_astra_datg40.py
~~~

The trace geometry is over \(\mathbb C\). The grid lower bounds fix the generators and the SOS lower bounds for products fix the family (19). The tensor statements use ordered slots. The paper does not establish a general mechanism forcing survival in (13) at some prime from cycle vanishing or forcing the maximum inside (17) below \(nd\) on every complete host. Those remain the missing implications for a universal proof.
