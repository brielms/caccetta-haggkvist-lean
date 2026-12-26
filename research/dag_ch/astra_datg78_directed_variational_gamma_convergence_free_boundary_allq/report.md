# Directed energies, contact forces and the weighted girth game

**Pure DATG · Pillar 78 · Every integer \(q\ge2\)**

## Abstract

The one-sided gradient has two different roles in the score game. On a proposed support it gives a Dirichlet minimizer whose loads can be tested by a directed flow inequality. Off the support it transports unit sources to a lower obstacle, where the unused force gives a second certificate. The two sufficient conditions have exact equality rules. Neither implies the other, even on strong prime digraphs with both degree sequences irregular. The examples defeat uniform averaging, the local scaling bound, all finite-exponent vertex cycle modulus tests and the localized two-moment test.

We compute the first directed variational eigenvalue by rearrangement on circular intervals and by convergent formulas on towers. We distinguish essential slope from finite-exponent energy in passing to circle and first-difference kernels. The score obstacle has its own convergence issue at the optimal height. A bounded set of exceptional rows can change the limiting game value without changing any of the limiting energies. On an explicit family one marked contact force recovers exactly what was lost.

## 1. Scope and notation

Use finite nonempty simple digraphs, tail rows \(A_{ij}=[i\to j]\), \(n=|V|\), \(g=q+1\). The class \(\mathrm{QFree}(q)\) excludes positive closed walks of length at most \(q\), equivalently cycles of those lengths by taking a shortest subwalk. Thus loops and opposite pairs are absent. Write \(O_i,I_i\) for open successors and predecessors. A strong graph has directed paths between every ordered pair. A module has identical incidence in each direction with every outside vertex. Prime means no proper module of size at least two. On the probability simplex \(\Delta\), with laws written as columns, put
\[
 M=I+qA,\qquad
 v=v_q(D)=\max_{w\in\Delta}\min_i (Mw)_i
          =\min_{r\in\Delta}\max_j(M^\top r)_j .                 \tag{1.1}
\]
Indeed for any \(t\) above the first optimum separate \(M\Delta\) from \(t\mathbf1+\mathbb R_+^V\) by the segment joining nearest points. Differentiating squared distance along either set gives the two separating inequalities. The normal toward the orthant is nonnegative by unboundedness in every positive direction. Normalize to mass one and take a convergent subsequence as \(t\) decreases. Pairing gives the other inequality. The uniform input gives \(v\ge(1+q\delta^+)/n\), so \(v\le1\) implies the counting conclusion.

The interval \(I(n,d)\) has steps \(1,\ldots,d\) on \(\mathbb Z/n\). When \(n=qd+1\), \(d\ge1\), no sum of at most \(q\) steps goes around, and \(q\) steps of size \(d\) followed by a unit step close. The two uniform laws give value one. Substitution \(G[H_i]\) keeps the children and makes every base arrow a complete join. A return either stays in one child or compresses to a positive base return by suppressing stationary steps. Conversely base cycles lift on representatives. This proves the minimum rule for girth, with infinity allowed. Towers use repeated substitution.

Our continuum space is an atomless probability space, represented on the unit interval or a countable product of finite alphabets. A digraphon is a measurable \(0\le W\le1\), with \(W+W^\top\le1\) almost everywhere and
\[
 \int\prod_{i=1}^k W(x_i,x_{i+1})\,d\mu^k=0
 \quad (2\le k\le q,\ x_{k+1}=x_1) .                              \tag{1.2}
\]
The diagonal can be set to zero. Use \(T_W f(x)=\int W(x,y)f(y)\,d\mu(y)\) and the continuum score \(qT_W\). For finite graphs the unscaled diagonal in (1.1) is essential. For densities on equal cells its coefficient becomes \(1/n\).

**Interfaces.** The kernel convention and limiting examples follow [Pillar 11, §§1, 4, 7–8](../astra_datg11_directed_flag_algebras_limits_and_digraphons_allq/report.md). Here we study convergence of the functionals on fields and of the moving obstacle. The comparison tests are precisely [Pillar 28, (16)](../astra_datg28_directed_optimal_transport_sinkhorn_schrodinger_allq/report.md), [Pillar 41, (22)](../astra_datg41_directed_potential_theory_kemeny_capacity_modulus_allq/report.md) and [Pillar 66, (29)–(31)](../astra_datg66_directed_symplectic_poisson_momentum_polytopes_allq/report.md). Section 9 uses the unequal interval cells of Pillar 66 with a different exterior that separates intake from total discharge. Each needed implication is proved below. These comparisons concern specified sufficient tests. An exact minimax reformulation would decide every example. We claim neither unrestricted weighted CH nor a classification of all stationary nonlinear eigenvectors. Novelty here refers to the constructions and implications relative to these interfaces.

## 2. One-sided variation, eigenfunctions and extension

### 2.1. The differential and its dual

Use counting measure in §§2–3, with \(n\ge2\) for gaps. Write \(Bx(e)=x_j-x_i\) for \(e=i\to j\), \(r(x)=(Bx)_+\), and take positive conductances \(a_e\). Zero conductances can be deleted. Set
\[
 E_{p,a}(x)=\sum_e a_e r_e(x)^p,\qquad
 \Delta_{p,a}x=\partial(E_{p,a}/p)(x),\qquad
 L(x)=\max(0,\max_e Bx(e)).                                      \tag{2.1}
\]
The last functional is the limit of the \(p\)-th roots, by the bounds from a maximizing edge and the sum of conductances. We take the **positive** Laplacian convention. Reversal gives \(E_{p,a}(-x)\) with the same arc weights transported. A signed difference can carry separate nonnegative prices on its two signs by adding the reversed functional, giving ordinary absolute variation at equal prices. Score weights, for example \(a_{ij}=(Mw)_i(Mw)_j\), are frozen when taking this partial differential. Varying the law as well would add derivatives of the prices.

**Proposition 2.1 (flux).** For \(1<p<\infty\), with \(p'=p/(p-1)\),
\[
 \frac{E_{p,a}(x)}p
 =\max_{z\ge0}\left\{x^t B^t z-\frac1{p'}\sum_e a_e^{1-p'} z_e^{p'}\right\},
 \qquad \Delta_{p,a}x=B^t(a_e r_e(x)^{p-1})_e .                   \tag{2.2}
\]
At one, retain only the linear term and require \(0\le z_e\le a_e\). At infinity use \(L\), with \(z\ge0,\ \sum z_e\le1\). In both endpoint cases the subdifferential consists of the divergences of maximizing fluxes. In particular the one-flux is saturated at rises, zero at drops and arbitrary in its box on ties.

**Proof.** Each scalar maximization in (2.2) has the indicated maximizing coordinate by differentiation, including zero for a nonpositive difference. Substitution gives the identity. The endpoint sets have exactly the stated support functions, as is seen by filling the box or placing all mass at a largest positive rise. For a compact convex divergence set \(K\), a subgradient of its support function at \(x\) pairs to the value by testing \(0,2x\), and pairs below the support function everywhere. Separation from \(K\) would contradict the second property. Conversely each attaining point of \(K\) satisfies the supporting inequality. This also proves the assertion for sums of the two signs by using the sum of the two divergence sets. \(\square\)

Write \(E_p=E_{p,1}\). The translation quotient and its gap are
\[
 D_p(x)=\min_c\|x-c\mathbf1\|_p,\quad
 \lambda_p=\lambda_1^{(p)}=\min_{x\ \mathrm{nonconstant}}
          \frac{E_p(x)}{D_p(x)^p},\quad
 \rho_p=\lambda_p^{1/p},\qquad
 \rho_\infty=\min_{x\ \mathrm{nonconstant}} L(x)/D_\infty(x).
                                                                    \tag{2.3}
\]
All minima exist by setting the minimum coordinate to zero and the maximum to one. The quotient uses **positive** rescaling. Replacing \(x\) by \(-x\) can change the quotient on the same graph. The gaps are positive exactly for strong graphs, since zero rises force constancy along mutually reachable pairs, while the indicator of a proper source component has no rises.

**Proposition 2.2 (eigenvalue and coarea).** Write \(\phi_p(t)=|t|^{p-2}t\) with value zero at zero. For \(1<p<\infty\), on a strong graph \(\lambda_p\) is the smallest positive eigenvalue in
\[
 B^t r(x)^{p-1}=\lambda\phi_p(x),\qquad x\ne0.                      \tag{2.4}
\]
At one, writing \(e(S,T)\) for the arc count from \(S\) to \(T\),
\[
 \lambda_1=h=\min_{\varnothing\ne S\subsetneq V}
       \frac{e(S,S^c)}{\min(|S|,|S^c|)}.                             \tag{2.5}
\]
The endpoint eigencondition uses a common vector in the subgradient of the numerator and the gap times the subgradient of \(D_p\), with numerators \(E_1,L\) respectively and gaps \(h,\rho_\infty\).

**Proof.** Minimize \(E_p(x)/D_p(x)^p\) by allowing the center to be its optimal value. This center is unique and solves \(\sum_i\phi_p(x_i-c)=0\). It is continuous under changes in \(x\) by boundedness between the extrema and uniqueness of each subsequential limit. Comparing the minima before and after an increment using each center in the other objective sandwiches the differential of \(D_p^p/p\) between first-order expansions with the same gradient \(\phi_p(x-c)\). Differentiating and recentering proves (2.4). Conversely summing (2.4) forces this centering and pairing with \(x\) gives the quotient.

For \(S_t=\{i:x_i\le t\}\), integrating \(e(S_t,S_t^c)\) counts every positive rise in full. Integrating \(\min(|S_t|,|S_t^c|)\) gives \(D_1\) by splitting at a median, which minimizes the absolute deviation since its two one-sided slopes straddle zero. The indicator of \(S^c\) attains the cut quotient. At either endpoint the numerator dominates the gap times \(D_p\) with equality at a minimizer. Any supporting vector of the latter there supports the former. At one take the signs about a median, choosing entries in \([-1,1]\) on ties to make the sum zero, as the median inequalities allow. At infinity take half the difference of the point masses at a maximum and a minimum. Each vector annihilates constants and pairs below the corresponding norm with equality at \(x\). Conversely pairing a common vector with \(x\) recovers the quotient by homogeneity. \(\square\)

A finite-exponent consequence is useful when explicit root formulas are large. Let \(D_*\) be the larger maximum in- or outdegree on a strong graph, and let \(k\) be the smaller size of a minimizing cut. Then for \(1<p<\infty\),
\[
 \frac{h^p}{p^p D_*^{p-1}}\ \le\ \lambda_p\ \le\
 h\left(1+\left(\frac{k}{n-k}\right)^{1/(p-1)}\right)^{p-1}.
                                                                    \tag{2.5a}
\]
Indeed, subtract a median from the field and write the result as \(f-g\) with disjoint nonnegative parts. Coarea on \(f^p\), supported on at most half the vertices, gives
\[
 h\sum f_i^p\le \sum_{i\to j}(f_j^p-f_i^p)_+
 \le p E_p(f)^{1/p}\left(D_*\sum f_i^p\right)^{1-1/p}
\]
by the scalar slope bound and Hölder's inequality. Apply the same argument to \(g\) on the reverse graph, where the cut minimum is unchanged by complementation. On each edge the two signed differences of \(f\) and \(-g\) have the same weak sign, so \(E_p(f-g)\ge E_p(f)+E_p(-g)\). The two \(p\)-masses sum to at least the minimized \(p\)-deviation to power \(p\). This proves the lower bound. For the upper bound use the cut indicator of Proposition 2.2. Its denominator is the minimum of \(k(1-c)^p+(n-k)c^p\) for \(0\le c\le1\), attained at \(c/(1-c)=(k/(n-k))^{1/(p-1)}\). Substitution gives the displayed bound.

The two bounds in (2.5a) also squeeze \(\lambda_p\) to \(h\) as \(p\downarrow1\), since the power of the parenthesis in the upper bound is between one and \(2^{p-1}\). On a nonstrong graph the quotient minimum stays zero. The designation “first” refers to a gap after quotienting by constants. Proposition 3.4a separately determines the first positive stationary level when these two notions differ.

### 2.2. Metric boundary data and the limit of the nonlinear equation

**Theorem 2.3.** On a strong graph of order at least two let \(d_+(i,j)\) denote shortest directed distance and \(R\) its diameter. Then
\[
 \frac{\rho_\infty}{n^{1/p}}\le\rho_p\le |E|^{1/p}\rho_\infty,
 \qquad \rho_\infty=2/R\le2/q\quad\text{on }\mathrm{QFree}(q).      \tag{2.6}
\]
For prescribed data \(b\) on a nonempty set \(F\), the optimal extension constant is
\[
 K=\max_{i\ne j\in F}\frac{(b_j-b_i)_+}{d_+(i,j)},\qquad
 u^-(x)=\max_{j\in F}(b_j-Kd_+(x,j)),\quad
 u^+(x)=\min_{i\in F}(b_i+Kd_+(i,x)),                              \tag{2.7}
\]
where the empty maximum for \(K\) is zero. These are the least and greatest optimal extensions. For \(p\to\infty\), all cluster points of energy-minimizing extensions minimize the **decreasingly sorted list** of positive-part rises lexicographically, with zeros retained. They solve the stationary fair-coin equation
\[
 2u_i=\max_{j\in O_i\cup\{i\}}u_j+
       \min_{k\in I_i\cup\{i\}}u_k,\qquad i\notin F .               \tag{2.8}
\]

**Proof.** Telescoping gives \(x_j-x_i\le L(x)d_+(i,j)\). Use \(D_\infty=\operatorname{osc}(x)/2\), with equality in the resulting bound for the distance from a diametral initial vertex. A reverse path to an arc has length at least \(q\). The finite-\(p\) inequalities follow by comparing the two norms on vertices and arcs before minimizing, and also imply convergence. The same telescope proves the constraints in (2.7). The directed triangle inequalities give the rise bound for each displayed envelope, and the definition of \(K\) gives its prescribed values.

Minimizers for the fixed data exist since a bound on all rises bounds every coordinate by paths to and from \(F\). Comparison with \(u^+\) gives the uniform bound \(L\le |E|^{1/p}K\), hence compactness. At an interior vertex the sum of the incoming \((p-1)\)-powers of rises equals the corresponding outgoing sum by (2.2). Taking roots and passing to the limit proves (2.8). With equal probability a maximizer moves forward or a minimizer backward, each allowed to stay. Conditioning on the first move gives precisely the right side divided by two for one step, and iteration gives the finite-horizon game with fixed boundary payoff and terminal payoff \(u\). No assumption of almost sure stopping is required.

For the stronger selection statement let \(x_l\to x\) be minimizers along \(p_l\to\infty\). If \(y\) has a lexicographically smaller list, let \(T>0\) be the largest value of \(r_e(x)\) on an edge whose rise changes. Indeed gains alone cannot improve the sorted list. All larger rises are fixed edgewise. No changed edge can exceed \(T\) at \(y\), since the sorted list would then increase. On level \(T\) the directional differences \(B(y-x)\) are thus nonpositive with at least one strictly negative, and they vanish on larger levels. The derivative of \(E_{p_l}/p_l\) at \(x_l\) in this fixed direction is eventually negative. To see this, choose two numbers strictly between the largest lower level (or zero) and \(T\), with the smaller bounding all lower rises from above and the larger bounding the strictly decreasing rise from below for large \(l\). The ratio of their \((p_l-1)\)-powers tends to zero. This contradicts stationarity. Two lexicographic minima have identical edgewise rises, since otherwise at the highest level of disagreement their midpoint would lose a copy of that level without increasing any higher level, by convexity of the positive part. The functions themselves can differ. On an interval prescribe every vertex except one, setting its predecessors to one and its successors to zero and all remaining prescribed entries to zero. Every free value in \([0,1]\) minimizes all the energies, as every incident rise vanishes. \(\square\)

## 3. Exact gaps on the intervals and their towers

### 3.1. A rearrangement by deleting intermediate ranks

Let \(P_n^d\) have ordinary undirected edges at linear distances \(1,\dots,d\) in \(1,\dots,n\), without wraparound. For an integer \(a\ge0\) put
\[
 F_d(a)=\sum_{j=1}^d (a-j)_+,\qquad
 C_d(a)=da-F_d(a)\quad(0\le a\le n/2).
                                                                    \tag{3.1}
\]
Thus \(C_d(a)=d(d+1)/2\) for \(a\ge d\).

**Lemma 3.1 (circular cut).** For any \(n\ge2d+1\), the smallest outgoing cut of an \(a\)-set in \(I(n,d)\) equals \(C_d(\min(a,n-a))\), attained by consecutive vertices.

**Proof.** It suffices to maximize the internal count. This counts unordered pairs of circular distance at most \(d\). We give the rearrangement argument also for nonnegative vertex weights, internal pairs contributing the product of their weights. Fix a generic point \(z\) of the circle at distinct distances from the vertices. Reflect in any diameter preserving the vertex set, and in each exchanged pair put the larger weight on the side of \(z\). Fixed vertices cause no change. For two representatives \(u,v\) in this half-circle, \(u,v\) are at most as far apart as \(u\) and the reflection of \(v\). Indeed in angular coordinates from the axis, \(0\le u,v\le\pi\), and \(|u-v|\le\min(u+v,2\pi-u-v)\). The kernel of the pair count decreases with distance. The change for two exchanged pairs is therefore nonnegative, being zero or the difference of the two kernel values times the two absolute weight differences. The pair within each orbit is unchanged. Any inversion of weights by distance to \(z\) can be corrected by the reflection exchanging those two vertices. Each nontrivial operation strictly decreases the sum of weights times distances to \(z\), and only finitely many permutations exist. The result is sorted by distance. For indicators it is consecutive. When \(a\le n/2\) its internal count is \(F_d(a)\), by listing linear distances. Otherwise use the complementary set, since indegrees equal outdegrees and the two cut directions have equal size. \(\square\)

**Theorem 3.2 (interval spectrum at the bottom).** For \(n=qd+1\) and every \(1\le p<\infty\),
\[
 \boxed{\displaystyle
 \lambda_p(I(n,d))=
 \min_{x\ \mathrm{nonconstant}}
 \frac{\sum_{j=1}^d\sum_{i=1}^{n-j}|x_{i+j}-x_i|^p}{D_p(x)^p}
 =\min_{0=x_1\le\cdots\le x_n=1}
 \frac{\sum_{j=1}^d\sum_{i=1}^{n-j}(x_{i+j}-x_i)^p}{D_p(x)^p}.}       \tag{3.2}
\]
In particular for \(p=2\) the answer is the least positive zero of \(\det(L(P_n^d)-tI)\), with \(L(P_n^d)\) its ordinary degree-minus-adjacency matrix. For \(p>1\) it is the least \(t>0\) admitting a strictly increasing solution \(x_1=-1<x_2<\dots<x_n\) of
\[
 \sum_{i\le k<j,\ j-i\le d}(x_j-x_i)^{p-1}
     =-t\sum_{i=1}^k\phi_p(x_i)\quad(1\le k\le n).                \tag{3.3}
\]
For \(d=1\) this is a scalar shooting formula. Start with \(J_0=0,x_1=-1\), form \(J_i=J_{i-1}-t\phi_p(x_i)\), and when \(i<n\) take \(x_{i+1}=x_i+\phi_{p'}(J_i)\). Use the first positive root \(J_n=0\) with positive intermediate fluxes. In particular \(\lambda_2(I(n,1))=2-2\cos(\pi/n)\).

**Proof.** Fix disjoint sets of low and high vertices \(U,V'\) with \(j_0\) remaining intermediate vertices. Among arrangements of these three classes in the directed circle, the least number of arcs from low to high is attained in linear order low, intermediate, high. If \(j_0\ge d\) the ordered count is zero. Otherwise delete the intermediate vertices. Every surviving forward step of at most \(d-j_0\) in the shortened circle lifts to a step of at most \(d\). Apply Lemma 3.1 there, since \(n-j_0\ge2(d-j_0)+1\). The ordered arrangement attains the shortened cut exactly, as every low-to-high forward displacement then increases by exactly \(j_0\) upon reinsertion. On the undirected line the identical minimum holds. After deletion the two classes have at most \(F_{d-j_0}(|U|),F_{d-j_0}(|V'|)\) internal edges respectively, by numbering each class in order. Both bounds are attained by consecutive classes. Reinsertion in the middle again attains the bound, and the ordered line count is exactly the ordered circle count from low to high.

For \(p>1\) use
\[
 (b-a)_+^p=p(p-1)\int_{s<t}(t-s)^{p-2}
        \mathbf1_{a\le s}\mathbf1_{t\le b}\,ds\,dt.
                                                                    \tag{3.4}
\]
Integrating twice proves the formula. For the undirected version count either assignment of the two ends. At each threshold pair the preceding argument applies, and sorting attains every lower bound simultaneously. For \(p=1\) use the single-threshold formula of Proposition 2.2. The denominator is permutation invariant. This proves (3.2).

The ordinary path problem has the same differential proof as Proposition 2.2 using both arc directions. Summing the first \(k\) equations gives (3.3), and differencing recovers them. A nondecreasing eigenvector attaining (3.2) is strictly increasing. In a plateau \(x_i=x_{i+1}\), subtract the degree-minus-neighbor nonlinear equations at \(i,i+1\). The common neighbors cancel, leaving a nonnegative contribution from the lost left neighbor \(i-d\) and another from the gained right neighbor \(i+d+1\) whenever present. Both must vanish, extending the plateau to each present neighbor. In a maximal plateau \([a,b]\) with \(b>a\), the tie at \(a\) thus implies \(a\le d\), and the tie at \(b-1\) implies \(b>n-d\). Using the ties at \(d+1\) and \(n-d-1\) now extends it to both ends since these ties lie in the plateau for \(n\ge2d+1\). This contradicts nonconstancy. Centering and scaling give the normalization in (3.3). Every such solution has its stated quotient by pairing. For \(p=2\) the real symmetric path matrix has constants as exactly its kernel by its sum of squares, so diagonalization gives the root assertion. Indeed the maximum of the quadratic form on the unit sphere gives an eigenvector by differentiation, and symmetry leaves its orthogonal complement invariant, giving an orthonormal eigenbasis by induction. When \(d=1\), direct substitution of \(x_i=\cos(k\pi(i-1/2)/n)\), \(0\le k<n\), into the matrix gives the eigenvalues \(2-2\cos(k\pi/n)\), using equal reflected endpoint values. These \(n\) distinct eigenvalues exhaust the dimension. \(\square\)

For comparison **every** strong graph of order \(n\) satisfies \(\lambda_p(D)\ge\lambda_p(I(n,1))\). For each positive gap of the sorted coordinates some arc crosses that gap upwards by strong connectivity. Its total rise to power \(p\) dominates the sum of the \(p\)-powers of the gaps assigned to it by superadditivity on the positive half-line. Summing gives the path lower bound, attained on the directed \(n\)-cycle, which is free for every \(q<n\). At infinity the same conclusion follows from \(R\le n-1\).

### 3.2. Closed endpoint descent and the quadratic gap

Let \(T=I(n,d)[H,\ldots,H]\), \(n=qd+1\), where \(H\) is a tower of intervals for this \(q\), possibly the singleton. Write \(b=|H|,\ N=nb,\ r=\lfloor n/2\rfloor,\ C=d(d+1)/2\). Each such tower is regular in both directions, of degree \((N-1)/q\), by \(bd+(b-1)/q=(nb-1)/q\).

**Theorem 3.3.** With \(h(\mathrm{singleton})=0\) only as a recursion convention,
\[
 h(T)=\frac{b^2 C+\lfloor b/2\rfloor h(H)\,[n\ \mathrm{odd}]}
              {\lfloor nb/2\rfloor},\qquad
 \rho_\infty(T)=2/q .                                                \tag{3.5}
\]
There is a minimizing cut of smaller size \(\lfloor N/2\rfloor\). For \(T=I(n,d)^{\circ m}\) the formulas simplify to
\[
\begin{array}{c|c|c|c}
 &\lambda_1&\lambda_2&\rho_\infty\\ \hline
 n\ \mathrm{even}& n^{m-1}C/r & n^{m-1}\lambda_2(I(n,d)) & 2/q\\
 n\ \mathrm{odd}& 2C(n^m+1)/(n^2-1)& n^{m-1}\lambda_2(I(n,d)) & 2/q
\end{array}                                                         \tag{3.6}
\]
Here the middle column is the **squared** gap in norm units.

**Proof.** Between distinct children the distance is exactly base distance by compression and lifting, and within a child the distance is at most its internal distance. Each interval has diameter \(\lceil(n-1)/d\rceil=q\), proving the assertion at infinity. For \(q=2\) all the towers in question are regular tournaments, because each pair has one orientation at its first differing letter. The outgoing cut at size \(k\) is exactly \(k(N-k)/2\) by subtracting \(\binom{k}{2}\) from total outdegree on the set. Hence the minimum cut ratio is attained at \((N-1)/2\). The cut there is \((N^2-1)/8=b^2(n^2-1)/8+(b^2-1)/8\), which gives (3.5).

Suppose \(q>2\), so \(n\ge3d+1\) and \(r\ge d+1\). We first prove that for \(0\le x_i\le1,\ t=\sum x_i\le n/2\),
\[
 d t-\sum_{i\to j\ \mathrm{in}\ I(n,d)}x_i x_j
       \ \ge\ C\min(t/r,1).                                         \tag{3.7}
\]
For \(t\le d+1\), even without the upper bounds, the sum of products is at most \(dt^2/(2(d+1))\). Indeed transfer mass between two nonadjacent positive coordinates, choosing an endpoint maximizing the resulting affine function, until the support is a clique. Such a clique has at most \(d+1\) vertices. Relative to one of them all others lie at distances at most \(d\) to its left or right. If both sides occur the extreme distances must sum to at most \(d\), since their sum is at most \(2d<n-d\). On the clique subtract the sum of squares from \(t^2\) and halve, using the square-mean bound. This gives (3.7) since \(dt-dt^2/(2(d+1))\ge dt/2=Ct/(d+1)\).

For \(d+1\le t\le n/2\), take a maximizer of the sum of products on the capped simplex with fewest fractional coordinates. Its fractional coordinates form a clique, by the same affine transfer stopped at zero or one. Apply the weighted sorting in Lemma 3.1, preserving fractional count, hence also this clique property. Let \(s\) be the number of ones and \(f\) the number of fractional coordinates. If \(f\ge2\), then \(s>0\) since \(f\le d+1\) and \(s+f>t\ge d+1\). These coordinates flank the \(s\) ones on both sides since the distance order grows a consecutive interval by adding alternately at either end. The linear separations of opposite flanks attain every integer from \(s+1\) through \(s+f-1\). Now \(s+f-1\ge d+1\) and \(s+1\le\lceil n/2\rceil\le n-d-1\). Some pair is therefore nonadjacent, impossible. With \(f\le1\), the left side of (3.7) is an interpolation of consecutive-set cuts at \(\lfloor t\rfloor,\lceil t\rceil\), both equal to \(C\) by Lemma 3.1. This proves (3.7).

For a cut of size \(k\le N/2\) use \(x_i=k_i/b\) for its child fractions. Its external cost is \(b^2\) times the left side of (3.7), and its internal cost is at least \(h(H)\sum_i\min(k_i,b-k_i)\). Up to \(k=rb\) the ratio is thus at least \(bC/r\). Beyond that point \(n\) is odd and the last sum is at least \(k-rb\) by rounding each \(k_i\) to a nearest multiple of \(b\) and using the triangle inequality. The ratio is bounded below by
\[
 \frac{b^2 C+(k-rb)h(H)}{k}.
\]
This decreases with \(k\), since \(h(H)\le(b-1)/q\le bC/r\) by a singleton cut and \(r=qd/2\) in this odd case. At \(\lfloor N/2\rfloor\) take \(r\) consecutive full children and, for odd \(n\), an optimal half cut of the next child. The external cost is exactly \(b^2C\) by interpolation between the two balanced base cuts. Induction proves the first formula. For repeated factors it sums a geometric progression for odd \(n\) and stops at the first level for even \(n\).

For the quadratic assertion put \(\ell=\lambda_2(I(n,d))\). For \(m>1\) choose one independent uniform sample \(X_i\) of the field from each child, with means \(u_i\) and variances \(\sigma_i^2\). The external energy equals \(b^2\mathbb E E_2(X)\) on the base. Expanding the square of the random average gives
\[
 \mathbb E D_2(X)^2=D_2(u)^2+(1-1/n)\sum_i\sigma_i^2.
\]
The internal energy is at least \(b\lambda_2(H)\sum_i\sigma_i^2\), and \(\lambda_2(H)=b\ell/n\) by induction. Summing yields at least \(b^2\ell(D_2(u)^2+\sum_i\sigma_i^2)\), exactly \(b\ell\) times the full squared deviation. Lifting a base minimizer as a constant on each child attains the bound. \(\square\)

### 3.3. An exact expression for every real exponent

For arbitrary towers the following series specifies the intermediate values by **finite sums, powers and comparisons** with a geometric error bound. It also applies to any strong finite graph. It is exponential in order. It needs neither an assumption that a minimizing field is constant in the children nor an algebraic interpretation of an irrational exponent.

**Theorem 3.4.** Put \(s=|E|,\ H_k=2^k\) and for an integer \(H\ge1\) define
\[
 A_H=\min_{\substack{z\in\{0,\dots,H\}^n\\ \min z=0,\ \max z=H}}
 \frac{\sum_{i\to j}(z_j-z_i)_+^p}
      {\min_{c=0,1,\ldots,H}\sum_i |z_i-c|^p}.
\]
In the interval case only sorted lists need be used. In a tower the arcs here are exactly those decided by the base step rule at the first unequal letter of the two words. Then
\[
 \lambda_p=A_1+\sum_{k\ge0}(A_{H_{k+1}}-A_{H_k}),\qquad
 |\lambda_p-A_{H_k}|\le p\,s\,2^{p-1}(1+n2^{p-1})\,2^{-k}.            \tag{3.8}
\]
The series is absolutely convergent. For general graphs the full positive quadratic spectrum also has a finite root prescription. For each subset \(F\) of arcs, keep the positive eigenvalues of \(B_F^t B_F\) admitting a nonzero eigenvector \(x\) with \(Bx\ge0\) on \(F\) and \(Bx\le0\) elsewhere. Take the union with no multiplicities.

**Proof.** Divide the grid by \(H\) and round a normalized minimizer and its center to nearest grid points. Both extrema remain fixed. Each difference changes by at most \(1/H\), so the numerator changes by at most \(ps/H\), by the slope bound for \(t^p\) on \([0,1]\). The minimized denominator changes by at most \(pn/H\), using the rounded center in one direction and a discrete minimizer in the other. These bounds hold also in passing from a discrete minimizer to the same field with a continuous center. Both denominators are at least \(2^{1-p}\) from the two extrema, and the numerators are at most \(s\). Subtraction of fractions gives (3.8), with absolute convergence by the sum of two consecutive error bounds. Sorting for intervals preserves the discrete denominator and reduces the numerator by Theorem 3.2. For the root prescription an edge on a tie contributes zero either way. On the stated cone the left side of (2.4) is precisely \(B_F^tB_Fx\), proving both directions. \(\square\)

**Proposition 3.4a (the whole stationary value set).** The following alternative handles even reducible graphs, where the gap (2.3) can vanish in the presence of positive stationary levels. Suppose there is at least one arc, \(p>1,\ t=p-1,\ \theta=\min(t,1)\). Put
\[
 l=\frac1{n(n-1)^t},\quad U=2^t\max_i(d_i^++d_i^-),\quad
 R(x,\lambda)=B^\top(Bx)_+^t-\lambda\phi_p(x).
\]
On \(\|x\|_\infty=1,\ l\le\lambda\le U\) take successive finite grids of the faces of the cube and the interval, including endpoints, with mesh at most \(1/H\) in each variable. Retain the closed interval of radius \(1/H\) around each tested \(\lambda\) for which some grid point on the faces has
\[
 \|R(x,\lambda)\|_\infty\le
 \big[(2\max_i(d_i^++d_i^-)+U)\,2^{t+1}(1+t)+1\big] H^{-\theta}.
                                                                    \tag{3.8a}
\]
Intersect the unions for \(H=1,2,4,\ldots\) with \([l,U]\). The resulting closed set is exactly the set of **all positive eigenvalues** in (2.4). In particular the left endpoints of the running intersections increase weakly to the first positive stationary level. For rational \(t=A/C>0\) there is also a finite system of polynomial equalities and inequalities for this set. Choose signs of the coordinates and of \(Bx\), introduce the nonnegative \(C\)-th roots of \(|x_i|\) and \((Bx)_+\) by polynomial equations, then use the signed \(A\)-th powers for the vertex terms and ordinary \(A\)-th powers for the edge terms in \(R=0\). Take the union over sign choices and project to the value coordinate.

*Proof.* A positive level exists by maximizing \(E_p\) on the unit \(p\)-sphere, since a field rising on one arc gives positive energy. Differentiating after normalization gives (2.4). Pair any positive eigenpair with its field. The bound \(|a-b|^p\le2^t(|a|^p+|b|^p)\) gives the upper endpoint. In the undirected graph of strictly rising arcs take any nonconstant connected component. Summing (2.4) on it forces both signs there. Along an undirected simple path between its extrema the energy is at least the oscillation to power \(p\) divided by \((n-1)^t\) by Hölder. Pairing on that component alone gives the lower endpoint, since the \(p\)-mass is at most \(n\) times that oscillation to power \(p\). Normalize by a positive factor to the cube.

On \([-2,2]\) each of the signed and positive-part powers of order \(t\) changes by at most \(2^{t+1}(1+t)|a-b|^\theta\). For \(t\le1\) use subadditivity on the positive half-line and split at zero when necessary. For \(t>1\) bound the derivative. Rounding changes a difference by at most \(2/H\), and changing \(\lambda\) costs at most \(1/H\) on the unit cube. This proves (3.8a) for every rounded eigenpair. Conversely any value in the intersection has witnesses with residual tending to zero and value coordinate tending to that value. Compactness and continuity give an eigenpair. Nested nonempty compact sets have their minimum coordinates converging to the minimum of the intersection, by taking a convergent subsequence. The root variables are uniquely determined by their nonnegativity, proving the polynomial assertion. With no arcs the positive set is empty by pairing. \(\square\)

### 3.4. Spectral limits

Use (2.3) with probability integrals, essential extrema, the kernel energies of §4 and infima in place of minima. Write \(F\) for the first-difference kernel of the repeated interval of order \(n\), and \(W_q\) for the circle kernel of width \(1/q\). The following are values of gaps, with no assertion of compactness of all minimizing sequences.

**Corollary 3.5.** For \(1\le p<\infty\),
\[
 \begin{aligned}
 \lambda_p(F)&=\lim_{m\to\infty} n^{-m}\lambda_p(I(n,d)^{\circ m}),\\
 \lambda_p(W_q)&=\lim_{d\to\infty} n^{-1}\lambda_p(I(n,d))
 =\inf_{u\ \mathrm{nondecreasing},\ D_p(u)>0}
 \frac{\displaystyle\iint_{0<y-x<1/q}|u(y)-u(x)|^p\,dx\,dy}{D_p(u)^p}.
 \end{aligned}                                                      \tag{3.9}
\]
Here \(u\) ranges over \(L^p[0,1]\). In particular
\[
 \lambda_1(W_q)=q^{-2},\qquad
 \lambda_1(F)=\frac{2C}{n^2-[n\ \mathrm{odd}]},\qquad
 \lambda_2(F)=\frac{\lambda_2(I(n,d))}{n},\qquad
 \rho_\infty(F)=\rho_\infty(W_q)=2/q.                                \tag{3.10}
\]

**Proof.** For either kernel a finite field normalized by \(D_p=1\) in probability units may be centered so that \(\|u\|_p=1\). On such fields the absolute energy error is uniformly \(o(1)\) by the row and column estimate in §4.1, since \(|u(y)-u(x)|^p\le2^{p-1}(|u(y)|^p+|u(x)|^p)\). Thus each finite infimum in probability units is at least the limiting infimum minus \(o(1)\). Conversely project any fixed nonconstant limit field onto the finite cells. Norm convergence of these projections, proved in §4.1, implies convergence of \(D_p\) by the triangle inequality and of the kernel energy roots since their change is bounded by twice the norm error. This proves convergence of the infima. Finite probability units divide the counting quotient by the order. In the circle case we may take sorted finite minimizers by (3.2). For these fields the only positive rises in the limiting circle kernel occur on the indicated linear strip. Thus their quotients, up to \(o(1)\), bound the restricted infimum from above, and the reverse inequality follows by inclusion. Equations (3.5)–(3.6) give the finite-exponent entries of (3.10).

Almost every ordered pair on the circle can be connected in \(q\) steps with positive measure of intermediate choices. Split the forward displacement into \(q\) equal parts and perturb the intermediate points slightly. For \(F\), at the first differing digit choose a base path of length at most \(q\), fixing that prefix and the intervening digits while leaving all subsequent digits free. For length one the edge is present directly. Fubini's theorem therefore lets us telescope an almost everywhere rise bound along such paths for almost every pair, giving essential oscillation at most \(q\) times the bound. On \(F\) the distance on the first digit from a fixed letter realizes equality. On the circle take zero on \([0,\epsilon]\) with \(0<\epsilon<1/q\), and \(\lceil q(x-\epsilon)\rceil\) elsewhere. Wraparound can only decrease this nondecreasing field, its rises on forward steps of length less than \(1/q\) are at most one, and both zero and \(q\) occur on sets of positive measure. \(\square\)

## 4. Limits of the energies and of the obstacle

### 4.1. The ambient space and the three limits

Use Lebesgue or product probability \(\mu\). A kernel \(W\) takes values in \([0,1]\), with \(W+W^t\le1\) almost everywhere and \(T_W f(x)=\int W(x,y)f(y)\,d\mu(y)\). Here freeness means zero integral of every directed cycle product of length \(2,\ldots,q\). All limit kernels below are binary. For \(Df(x,y)=f(y)-f(x)\), set
\[
 E_{p,W}(f)=\iint W(Df)_+^p,\qquad
 E_{\infty,W}(f)=\operatorname*{ess\,sup}_{W>0}(Df)_+,\qquad S=qT_W .
 \tag{4.1}
\]
The empty supremum is zero. For a graph of order \(L\), let \(K\) be its adjacency kernel on equal cells, \(P\) the averaging projection on these cells, and use
\[
 E_{p,K}=L^{-2}E_p\quad\text{on cell functions},\qquad
 S_L=qT_K+L^{-1}P.                                                   \tag{4.2}
\]
The normalization at infinity is one. With density \(f_i=Lw_i\), (4.2) gives precisely \(Mw\). Thus the diagonal in the game has vanishing operator norm, although at a binding obstacle it can matter to first order.

**Continuum first variation.** Write \(d\sigma=W\,d\mu^2\). For \(1<p<\infty\) the differential of \(E_{p,W}/p\) in \(L^p\) is represented in \(L^{p'}\) by
\[
 \Delta_{p,W}f(x)=
 \int W(y,x)(f(x)-f(y))_+^{p-1}\,d\mu(y)
 -\int W(x,y)(f(y)-f(x))_+^{p-1}\,d\mu(y).                          \tag{4.1a}
\]
Indeed the arc derivative is \(j=(Df)_+^{p-1}\in L^{p'}(\sigma)\). Jensen with missing row or column mass at zero puts both integrals in \(L^{p'}\). The first variation against \(h\) is \(\int jDh\,d\sigma\) by domination by \((|Df|+|Dh|)^{p-1}|Dh|\), and Fubini gives (4.1a). For continuity of the derivative with \(p\le2\) use the scalar bound \(|u_+^{p-1}-v_+^{p-1}|\le|u-v|^{p-1}\). For \(p>2\) bound the difference by \((p-1)(|u|+|v|)^{p-2}|u-v|\) and apply Hölder. Integrating the derivative along a segment now gives the Fréchet differential. The same pointwise maximization as (2.2) gives the dual over nonnegative \(j\in L^{p'}(\sigma)\), with cost \(\int j^{p'}d\sigma/p'\). At one the constraint is \(0\le j\le1\), attained by the indicator of positive rise. At infinity the supremum of \(\int jDf\,d\sigma\) over bounded nonnegative \(j\) of mass at most one is the essential slope, by testing normalized indicators of upper level sets and allowing zero. Attainment need not be assumed.

For the continuum one-gap, (2.5) holds with infimum over measurable cuts of both sides of positive measure, \(\sigma(S\times S^c)\) in the numerator and the smaller side mass below. Integrate the same level identities by Tonelli, choosing a median by the half-mass quantile. Indicators give the reverse inequality. If a nonconstant finite-\(p\) quotient minimizer exists for \(1<p<\infty\), it solves (2.4) with (4.1a) after centering. For the center argument of §2, boundedness now follows from \(|c|\le2\|f\|_p\) at a minimizing center by the triangle inequality.

Use one of the following alignments. In both interval constructions put \(a=1/q,\ n=qd+1,\ N=n^m\). At depth \(m\ge1\) take the graph \(I(n,d)^{\circ m}\), optionally replacing every leaf by \(b\ge1\) independent clones, so \(L=bN\). Words are ordered lexicographically. Two different words have an arc exactly when the first differing digit has forward increment in \(\{1,\ldots,d\}\).

| Limit | Approximants | Kernel \(W\) | Recovery projection \(R\) |
|---|---|---|---|
| Circle | \(d\to\infty\), arbitrary \(m,b\) | \(W_q(x,y)=[0<(y-x)\bmod 1<a]\) | First digit, \(n\) cells |
| Infinite tower | Fixed \(d\), \(m\to\infty\), arbitrary \(b\) | \(F(x,y)\) given by the first differing digit on uniform base-\(n\) sequences | First \(m\) digits |
| Independent blowup | Fixed graph \(H\) of order \(h\), \(b\to\infty\) clones per vertex | Step kernel of \(H\) | All \(hb\) cells |

Use standard base-\(n\) expansions off the null set of ambiguities. For the circle the sum of at most \(q\) allowed increments lies strictly between zero and one. On the infinite tower the first digit at which a cyclic tuple is nonconstant compresses its equal runs to a forbidden closed walk if the cycle product is positive. Constant tuples have measure zero. The blowup projects to a base walk. Thus the limits are free whenever the finite base is free. These are the circle and substitution objects of [Pillar 11, §§7–8](../astra_datg11_directed_flag_algebras_limits_and_digraphons_allq/report.md). We need control of individual rows and the moving obstacle in addition to convergence of kernels.

For \(1\le p<\infty\) use \(X=L^p(\mu)\), and for \(p=\infty\) use \(X=L^2(\mu)\) with an extended-valued energy. All graph functionals are extended by \(+\infty\) off the space of graph cell functions. Write \(\iota_C=0\) on \(C\), \(+\infty\) elsewhere. The density constraint is \(\mathcal D=\{f\in X:f\ge0,\ \int f=1\}\), optionally with a fixed upper cap \(B\ge1\).

**Theorem 4.1 (simultaneous Mosco convergence).** In each line of the table the energies converge to (4.1). On \(X\times\mathbb R\) the same holds with the density constraint and with either of the following terms, replacing \(S_L\) by \(S\) in the limit,
\[
 -t+\kappa\|(t-S_L f)_+\|_r^r
 \quad(1\le r<\infty,\ \kappa\ge0),\qquad
 -t+\iota_{\{S_L f\ge t\}} .                                        \tag{4.3}
\]
One may omit the energy, multiply it by a positive constant, use \(\kappa\|(t-S_L f)_+\|_\infty\) as penalty, or use the upper obstacle \(S_L^*f\le t\) with reversed signs. One may use both obstacles with independent densities and heights. Mosco here means the lower bound along every weakly converging sequence and a strongly converging recovery sequence at every limit point. In particular we get strong and sequential weak \(\Gamma\)-convergence. For the endpoint energy one can equally take the simultaneous limit of \(E_{p_L,K}^{1/p_L}\) with arbitrary \(p_L\to\infty\) in the indicated \(L^2\) topology.

**Proof.** For an integral kernel \(U\), let \(\rho(U)\) be the larger of its essential maximal absolute row and column integrals. Write \(\delta=\rho(K-W)\). In the circle alignment the possible differences occur only at offsets \(0,d,d+1\) in first digits, so \(\delta\le3/n\). In the infinite tower they occur only inside depth-\(m\) cells, giving \(\delta=a/N\), since each tail has in- and outdegree \(\sum_{j\ge1}d/n^j=a\). In the last line \(\delta=0\). The elementary bounds
\[
 \begin{split}
 |E_{p,K}(f)-E_{p,W}(f)|&\le 2^p\delta\|f\|_p^p,\\
 \|S_L-S\|_{L^s\to L^s}&\le q\delta+L^{-1}\qquad(1\le s\le\infty)
 \end{split}                                                        \tag{4.4}
\]
follow from \(|u-v|^p\le2^{p-1}(|u|^p+|v|^p)\) and rowwise Jensen applied to \(|U|/\rho(U)\) with missing mass at zero, followed by column integration. The supremum case uses just the row bound. Both estimates also hold for transposes. For finite \(p\), \(E_{p,W}^{1/p}\) is convex and \(2\)-Lipschitz in \(L^p\) by the triangle inequality. Its closed convex sublevels are weakly closed by separation. Equation (4.4) proves the energy lower bound on weakly convergent, hence bounded, sequences.

For the endpoint take any bounded test \(u\ge0\) with \(\iint Wu=1\). Along \(f_L\rightharpoonup f\) in \(L^2\), the integrals \(\iint KuDf_L\) converge to \(\iint WuDf\) since replacing \(K\) costs at most \(2\delta\|u\|_\infty\|f_L\|_1\). The former integral is bounded above by \(E_{\infty,K}(f_L)\iint Ku\), or by \(E_{p_L,K}(f_L)^{1/p_L}(\iint Ku^{p_L/(p_L-1)})^{1-1/p_L}\). Both multipliers tend to one. Testing normalized indicators of positive upper levels gives the lower bound including the case of an infinite limit. The zero bound needs no test.

The densities form a weakly closed convex set. Equation (4.4) gives weak convergence of the scores in the ambient space. On bounded subsets of the input space the output scores are uniformly bounded in \(L^\infty\) since the score kernel has entries at most \(q\). The penalty sublevels are convex and norm closed in the score variable by passage to an almost everywhere convergent subsequence and integration of the lower limit, or the pointwise bound for the supremum. The same argument applies to the hard constraint. Thus all lower bounds hold simultaneously.

For recovery take \(f_L=Rf\). These averages preserve density constraints and converge strongly by contraction and approximation by continuous functions on the interval, whose oscillation on each cell tends uniformly to zero. This proves the finite-energy assertion using (4.4). For the endpoint on the tower and on a fixed blowup, every graph arrow between recovery cells corresponds to a complete continuum rectangle. Average the limiting one-sided inequality over that rectangle. For the circle put \(c=E_{\infty,W_q}(f)<\infty\). Fubini gives \(f(x+s)-f(x)\le c\) almost everywhere in \(x\) for almost every \(0<s<a\). The integral of the positive part of \(f(x+s)-f(x)-c\) is continuous in \(s\), by translation continuity in \(L^1\) (approximate by continuous functions). Thus the inequality holds at every shift \(k/n\), \(1\le k\le d\). Average in the source cell. Arrows internal to it have zero increment. In all cases \(E_{\infty,K}(Rf)\le c\), which also bounds every root energy.

Finally
\[
 \|S_L Rf-Sf\|_\infty
 \le q\|Rf-f\|_1+\|(S_L-S)f\|_\infty=o(1).                            \tag{4.5}
\]
For the second term truncate \(f\) at absolute height \(C\), apply (4.4) to the bounded part and bound the tail by \(2q\int_{|f|>C}|f|\). The proof for the transpose is identical. This recovers all penalties at fixed height, and for the hard lower obstacle subtract the error in (4.5) from \(t\). For the upper obstacle add its transpose analogue. This proves the theorem. \(\square\)

### 4.2. Rates and the obstruction at a fixed height

A rate for \(\Gamma\)-convergence needs an error functional. We give uniform errors at a common input, recovery estimates and the best order of vertical relaxation. Common-input comparisons use the integral formulas on the entire function space before imposing the cell constraint.

**Theorem 4.2 (sharp orders).** The entries for the energy are for \(\sup_{0\le f\le1}|E_{p,K}(f)-E_{p,W}(f)|\) with \(p<\infty\). Constants in orders may depend on \(q,p\) and on the fixed digit base in the infinite-tower row.

| Alignment | Finite-power energy error | Score error \(\lVert S_L-S\rVert_{\infty\to\infty}\) |
|---|---|---|
| Circle | \(\Theta(n^{-1})\), except \(q=2,p=1\), where it is \(1/(8N)\) | \(\Theta(n^{-1})\), exactly \(2(q-1)/n\) for \(m=b=1\) |
| Infinite tower | \(\Theta(N^{-1})\) | \(\Theta(N^{-1})\), exactly \(2(1-a)/N\) for \(b=1\) |
| Fixed independent blowup | Zero | \(1/L\) |

**Proof.** The energy upper estimates follow from \(\iint |K-W|\) except for the stated exception. For the circle, measure coordinates in units of one first-digit cell, \(x=(i+u)/n\), \(y=(j+v)/n\). At offset \(d\) the continuum loses area \((1-a)^2/2\) against the graph and at offset \(d+1\) gains \(a^2/2\), by cutting the unit square at \(v-u=a\) and \(v-u=a-1\), respectively. At offset zero the unfilled single-level graph loses area \(1/2\). Thus for a first-digit signal \(z\),
\[
 E_{p,W_q}(z)-E_{p,K}(z)=
 \frac{a^2\sum_i(z_{i+d+1}-z_i)_+^p-(1-a)^2\sum_i(z_{i+d}-z_i)_+^p}{2n^2}.
                                                                         \tag{4.6}
\]
For \(a<1/2\), independent fair Boolean entries give expectation \((2a-1)/(8n)\). Equivalently, averaging over all words proves existence with at least that absolute discrepancy. For \(a=1/2\) the two offsets are negatives. Follow the single cycle of step \(d\) (coprime to \(n\)), repeating \(0,1/2,1\) as often as possible and padding with zeros. The numerator in (4.6) is \(\lfloor n/3\rfloor(1-2^{1-p})/4\), positive for \(p>1\).

For \(q=2,p=1\), both kernels are balanced, so \(E_{1,U}=\iint(U+U^t)|Df|/4\) by integrating \(Df\) to zero. The circle covers every unordered pair up to null sets. The graph covers precisely pairs outside common depth-\(m\) cells. Inside a cell the mean absolute difference of two independent \([0,1]\) variables of the same law is at most \(1/2\), by integrating \(2s(1-s)\le1/2\) over level sets of mass \(s\). Splitting each cell into two equal parts with values zero and one attains the bound. This proves \(1/(8N)\). On the infinite tower the entire discrepancy is the nonnegative internal energy. Take the indicator of digit \(m+1\) being zero, which contributes \(d/(n^2N)\) at every exponent.

For a kernel operator on these spaces the \(L^\infty\) operator norm is the maximal absolute row integral in the essential sense. Indeed a countable set of simple signs on rational interval partitions suffices to approximate the sign of each integrable row in its absolute measure, and a countable supremum commutes with essential supremum. On the circle the off-diagonal discrepancy of score rows is \(q|1-a-u|/n\), giving the order lower bound for every \(m,b\). At \(m=b=1\) add \([q-1-(q-2)u]/n\) on the diagonal cell. Convexity in \(u\) gives the maximum at an endpoint. For the infinite tower the internal score kernels are \(qF\) and the same-clone indicator, on a cell of mass \(1/N\). Their absolute difference integrates on each row to \(N^{-1}(1+1/b-2s)\) where \(s\) is the tail measure of forward neighbors in the same clone cell. At \(b=1\), \(s=a\), and at \(b\ge2\), \(s\le1/b\) gives a lower bound of \(1/(2N)\). A fixed blowup has only the diagonal correction. \(\square\)

A recovery estimate follows from the elementary inequality for differences of powers,
\[
 |E_{p,K}(Rf)-E_{p,W}(f)|
 \le 2^p\big(\delta\|f\|_p^p+
 p\|f\|_p^{p-1}\|Rf-f\|_p\big),                                       \tag{4.7}
\]
using the root Lipschitz bound and contraction, with the usual exponent-zero convention. For Lipschitz data the projection term is at most the Lipschitz constant times the recovery mesh. The obstacle penalties on bounded height and score ranges have error at most (4.5) times their scalar Lipschitz constant. At the endpoint a uniform vanishing common-input bound is impossible for the first two rows. In the circle use values zero and one respectively at first digits \(0,d+1\), with \(1/2\) elsewhere. In the tower use zero and one on two successive next-digit subcells of a **single** depth-\(m\) cell, \(1/2\) elsewhere. In both cases the continuum sees a unit rise on positive measure and the graph sees at most \(1/2\). The recovery proof of Theorem 4.1 avoids this loss at fixed limit inputs.

**Theorem 4.3 (height loss).** In the circle and infinite-tower limits both in- and outdegrees are \(a\). The finite constant score at density one is \(1-\tau\) with \(\tau=(1-1/b)/N\). These give the respective optima \(1,1-\tau\) by averaging against density one. For the circle, bounded densities admit recovery with vertical error \(O(1/n)\) regardless of tower height. Without clones this order is sharp uniformly for projection of bounded optimal densities. For the fixed smooth optimal density
\[
 f(x)=1+\varepsilon\cos(2\pi qx),\qquad 0<\varepsilon\le1,
\]
at \(b=1\) every sequence of cell densities \(f_L\to f\) in \(L^1\) satisfying \(S_L f_L\ge 1-\eta_L\) obeys
\[
 \eta_L\ \ge\ \frac{\pi(q-1)\varepsilon/2+o(1)}{n^2}.                 \tag{4.8}
\]
Projection attains this order. In particular for the circle without clones the fixed-height constraint at one has a different \(\Gamma\)-limit. In the infinite tower without clones the height need never move.

**Proof.** The regular outdegree and indegree at depth \(m\) are \(d(1+n+\cdots+n^{m-1})=(N-1)/q\). Cloning multiplies both by \(b\). Averaging over the first digit commutes with the score in the sense
\[
 R S_L f = \left(\frac{I+qA_{I(n,d)}}{n}-\tau I\right)Rf
            =S_L Rf .                                                \tag{4.9}
\]
Complete joins give the off-diagonal terms, and internal regularity on both sides gives the displayed diagonal. For the circle, \(S_L Rf=S_n^{\rm single}f-\tau Rf\), so Theorem 4.2 bounds the vertical error by \([2(q-1)/n+\tau]\|f\|_\infty\). In the infinite tower the analogous formula with \(R\) now averaging at depth \(m\) is \(S_L Rf=RSf-\tau Rf\), by integrating the regular tail. Thus any lower floor is preserved up to \(\tau B\) under cap \(B\), exactly for \(b=1\). In fact at floor one on the infinite tower each of these finite projections must then be constant by regularity and invertibility of the finite score matrix modulo \(q\). Their convergence forces the original density to be one.

Take \(b=1\) and the densities \(f^{(k)}=1+\varepsilon\cos(2\pi k qx)\), \(k\) a positive integer. Their continuum scores are one by integration over whole periods. For \(0<kq<n\), put \(w=e^{2\pi\mathrm i k/n},\ z=w^q,\ J_q(w)=\sum_{j=0}^{q-1}w^j\). The coefficient of a first-digit vector \(u\) is \(n^{-1}\sum_i z^{-i}u_i\). Its multiplier in (4.9) is
\[
 B_{n,k}=\frac{1+q\sum_{s=1}^d z^s}{n}
        =\frac{J_q(w)-qw^{q-1}}{nJ_q(w)},                             \tag{4.10}
\]
since \(z^d=w^{-1}\). For fixed \(k=1\), the numerator polynomial vanishes at one with derivative \(-q(q-1)/2\), so \(n^2B_{n,1}\to-\pi\mathrm i(q-1)\). The coefficient of \(Rf_L\) tends to \(\varepsilon/2\), by \(L^1\) convergence and uniform approximation of \(e^{-2\pi\mathrm i qx}\) by its left endpoint values. A nonnegative vector has coefficient bounded in modulus by its mean. Apply this to \(RS_Lf_L-1+\eta_L\), of mean \(\eta_L\), to get (4.8). Projection of the cosine gives \(\operatorname{Re}(z^i\gamma)\), where \(|\gamma|=\sin(\pi kq/n)/(\pi kq/n)\) by integration over a cell. Thus the height loss at \(k=1\) is at most \(\varepsilon|B_{n,1}|\).

For the uniform claim let \(k=\lfloor n/(2q)\rfloor\) for sufficiently large \(n\), so \(0<2kq<n\) and \(w\to e^{\pi\mathrm i/q}\). Now \(J_q(w)\) tends to a nonzero number of modulus strictly less than \(q\), by the geometric sum and strict triangle inequality. Hence \(|B_{n,k}|=\Theta(1/n)\). The coefficient of \(Rf^{(k)}\) has modulus tending to \(\varepsilon/\pi\) since the conjugate frequency is distinct. The same nonnegative-vector argument gives the matching lower bound for projection.

Finally at fixed height one without clones, regularity forces every finite score to be one. The integral matrix \(I+qA\) has determinant \(1\bmod q\), hence only the constant density qualifies. The constrained limit therefore has domain \(\{1\}\), even though all the above circle densities bind everywhere. Below the optimum any fixed floor \(t<1\) is recovered by mixing a vanishing fraction of the constant density into the recovery sequence. Indeed a deficit \(e_L\to0\) is removed with fraction \(e_L/(1-\tau-t+e_L)\) for large \(L\). Convexity and zero energy of constants preserve the recovery bound. \(\square\)

## 5. Substitution of variational problems and coincidence sets

### 5.1. Fields, fluxes and laws

Let \(G\) have adjacency \(A\) on a finite index set. Put normalized child spaces \((X_i,\mu_i)\) of positive masses \(\alpha_i\), \(\sum_i\alpha_i=1\), in disjoint union. A finite child uses its uniform probability, normalized energy and local score (4.2). A continuum child uses (4.1). For an ordinary finite substitution take \(\alpha_i=|H_i|/\sum_j|H_j|\). In the mixed model a finite child retains its atomic self-credit. Use the child kernel within a block and \(A_{ij}\) across blocks. Any short return crossing blocks compresses by deleting stationary steps, so substitution preserves freeness. On a field \(u=(u_i)\) write \(\nu_i=(u_i)_*\mu_i\) for its value distribution and \(c_i=\alpha_i\int u_i\) for its mass. Define
\[
 C_p(\nu_i,\nu_j)=\iint (y-x)_+^p\,d\nu_i(x)d\nu_j(y).
\]
Then
\[
 \begin{split}
 E_p(u)&=\sum_i\alpha_i^2 E_{p,i}(u_i)
      +\sum_{i\to j}\alpha_i\alpha_j C_p(\nu_i,\nu_j),\\
 E_\infty(u)&=\max\left\{\max_i E_{\infty,i}(u_i),\
   \max_{i\to j}(\operatorname{ess\,sup}u_j-\operatorname{ess\,inf}u_i)_+\right\},\\
 (Su)|_i&=\alpha_i S_i u_i+q(Ac)_i,\qquad
 \nu=\sum_i\alpha_i\nu_i .                                          \tag{5.1}
 \end{split}
\]
The transpose score uses \(S_i^*,A^t\). The same formulas with a blockwise penalty give, for every nonnegative measurable \(\Phi\) even taking the value infinity,
\[
 \int\Phi(t-Su)=
 \sum_i\alpha_i\int_{X_i}\Phi\big(t-q(Ac)_i-\alpha_i S_i u_i\big)\,d\mu_i. \tag{5.2}
\]
Indeed split the square into rectangles and integrate separately. For the supremum take products of positive-measure near-extreme sets. For the score the integral of each external block is its entire mass, and the internal cell credit in a finite graph scales by \(\alpha_i/|H_i|\). Thus (5.1)–(5.2) are identities before minimization. For repeated substitutions each pair is charged at its first separating node, or internally at its common leaf. Products of relative masses give absolute masses and mixtures of distributions associate. This proves independence of parentheses including singleton units for finite substitutions.

For \(1<p<\infty\) the derivative of \(E_p/p\) on block \(i\), measured against global probability, equals the child's derivative against \(\mu_i\) multiplied by \(\alpha_i\), plus the following function of \(x=u_i\):
\[
 \sum_{j\to i}\alpha_j\int(x-y)_+^{p-1}\,d\nu_j(y)
 -
 \sum_{i\to j}\alpha_j\int(y-x)_+^{p-1}\,d\nu_j(y).                 \tag{5.3}
\]
Differentiate on each rectangle. For a variation \(h\) domination follows from \((|Du|+|Dh|)^{p-1}|Dh|\) being integrable by Hölder. This exhibits the extra state required to substitute an energy even when the score needs only block masses.

### 5.2. Substituting limits

**Theorem 5.1.** On the fixed finite product of child function spaces, let the masses \(\alpha_{i,\ell}\to\alpha_i>0\). If child energies converge in the Mosco sense, so do the substituted energies, with limit (5.1). The same assertion holds for strong \(\Gamma\)-convergence. At infinity use the \(L^2\) topology and child graph or kernel energies on spaces closed under clipping to intervals. For joint convergence with the free-height obstacles (4.3) it suffices in addition that on each child

1. the local scores converge weakly on weakly converging inputs, and
2. there are common strong energy recoveries \(u_{i,\ell}\) with \(S_{i,\ell}u_{i,\ell}\to S_i u_i\) uniformly, preserving nonnegativity and any imposed interval bounds.

For strong \(\Gamma\)-convergence only strongly convergent inputs are needed in the first condition. For a pure obstacle use the same hypotheses with energy omitted. All combinations of the limits of §4 satisfy these hypotheses, with either score orientation. A fixed finite child may be kept unchanged.

**Proof.** On a finite product weak or strong convergence is componentwise. Each cross term in (5.1) for finite \(p\) is continuous in the strong topology by the triangle inequality for its \(p\)-th root, and weakly lower semicontinuous by convexity. The supremum cross term is weakly lower semicontinuous since every sublevel at height \(s\ge0\) imposes the closed convex constraint \(u_j(y)-u_i(x)\le s\) almost everywhere on the rectangle. Multiply by converging positive coefficients and add the child lower bounds, or take maxima.

Independent child recoveries suffice at finite \(p\). At infinity clip each to the interval between the essential extremes of its limit, allowing unbounded ends. This preserves strong convergence, only decreases one-sided increments, and bounds every cross term by its limit. For joint recovery the common recoveries can be required in these same intervals by hypothesis 2. In §4 the averaging maps preserve all such intervals, including for signed inputs. The weak lower bounds for the obstacles follow from (5.1) and the closed convex sublevels used in §4. For common recovery the block masses converge, so the full score converges uniformly. If the total recovered density mass differs from one, divide by it. The factor tends to one, so uniform score convergence and the homogeneous energy estimates persist. If the normalized maximum exceeds a cap \(B>1\) by at most \(e_\ell=o(1)\), mix with the constant one in proportion \(e_\ell/(B-1+e_\ell)\). Constant scores are uniformly bounded by \(q\), and energy does not increase. For cap one use the constant directly. Finally move the common height by the maximum block score error in the feasible direction. These steps prove joint recovery. \(\square\)

If a block has vanishing ambient mass, the exact identities (5.1) still apply at each finite stage. One cannot simply discard its hard obstacle in the limit. For instance take an independent two-vertex base, one isolated singleton and one tight interval of growing size. The two block optima are one. Their optimal common floor is \(1/2\) since the two block masses sum to one, whereas the surviving circle alone has floor one. The next formula treats arbitrary finite sizes even in this regime.

### 5.3. Which blocks actually touch?

For a probability density \(u\), when \(c_i>0\) put \(g_i=\alpha_i u_i/c_i\). Its conditional child mass is one. Write \(v_i=\sup_g\operatorname{ess\,inf} S_i g\) over all child probability densities, with no caps. Set \(B=qA+\operatorname{diag}(v_i)\). For an upper obstacle the dual block reduction uses the corresponding infimum of essential suprema for \(S_i^*\). When both values agree, as in the finite case, use \(B^t\).

**Theorem 5.2 (contact propagation).** The optimum lower score is \(v(B)=\max_{c\in\Delta}\min_i(Bc)_i\). At a feasible height \(t\), put
\[
 \ell_i=q(Ac)_i,\quad s_i=(Bc)_i-t,\quad
 \delta_i=v_i-\operatorname{ess\,inf} S_i g_i\quad(c_i>0).
\]
Then the essential lower slack on block \(i\) is \(s_i-c_i\delta_i\), taking the product zero for a massless block. The coincidence set inside the block is exactly
\[
 \begin{cases}
 \{S_i g_i=v_i-s_i/c_i\},& c_i>0,\\
 X_i,&c_i=0,\ \ell_i=t,\\
 \varnothing,&c_i=0,\ \ell_i>t .
 \end{cases}                                                        \tag{5.4}
\]
All sets are understood modulo null sets. For a row density of block masses \(r_i\), conditional laws \(h_i\), and common child values, replace \(s_i\) by \(s'_i=t-(B^t r)_i\), \(\delta_i\) by \(\operatorname{ess\,sup}S_i^*h_i-v_i\), and the contact level by \(v_i+s'_i/r_i\). A massless block touches throughout precisely at \(q(A^t r)_i=t\).

**Proof.** The score restricted to block \(i\) is \(\ell_i+c_i S_i g_i\), with internal term zero when \(c_i=0\). Maximizing the lower floor at fixed masses can be done independently to arbitrary precision in each child. Taking the maximum over the compact simplex gives the formula for the value, also when the supremum over full densities is unattained. Subtracting \(t\) gives the slack and (5.4). Subtract the transpose score from \(t\) for the dual statement. \(\square\)

In particular, suppose a full saddle exists with common child values. Its masses form a saddle of \(B\), since both reduced families of slacks are nonnegative at the common value. Conversely a reduced saddle lifts by any conditionals with \(c_i\delta_i\le s_i\) and \(r_i\delta'_i\le s'_i\). The two reduced nonnegative slack sums against opposite laws add to zero, so \(r_i s_i=c_i s'_i=0\). Wherever both masses are positive, both conditional laws must be optimal and the full contact sets there are exactly the two child contact sets. A reduced slack block can still touch if the associated conditional deficit consumes its slack. In the continuum even equality of essential floors need not give a positive-measure contact set. Formula (5.4) keeps that distinction.

## 6. The two obstacles and their stability

### 6.1. Finite contacts

Write \(s=Mw,\ l=M^\top r\). For every test pair \((u,z)\in\Delta^2\) impose
\[
 \langle Mw,u-r\rangle-\langle M^\top r,z-w\rangle\ge0 .           \tag{6.1}
\]
The linear field in \((r,w)\) is skew, hence monotone. Testing pure deviations separately shows that (6.1) is equivalent to
\[
 s\ge v\mathbf1,\quad l\le v\mathbf1,\qquad
 r_i(s_i-v)=w_j(v-l_j)=0\quad\text{for all }i,j .                   \tag{6.2}
\]
Indeed \(r^\top Mw\) bounds all deviations in the requisite directions and must be \(v\) by (1.1). Conversely (6.2) implies (6.1). The coincidence sets are \(R=\{s=v\}, C=\{l=v\}\). The two multipliers live on them. Take their boundaries to be arcs with exactly one endpoint in the set. For kernels use the two measurable crossing rectangles. No metric regularity is presumed.

Use entrywise error \(\eta=\max|M'_{ij}-M_{ij}|\), write \(L=\max|M_{ij}|\), and use primes for perturbed optima. Then
\[
 |v'-v|\le\eta,\qquad
 \sum_i r'_i(s_i-v)\le 2\eta,\qquad
 \sum_j w'_j(v-l_j)\le 2\eta .                                      \tag{6.3}
\]
The first bound follows by testing any law and is sharp for constant shifts. For the second, \(r'^\top Mw\le v'+\eta\), and for the third use \(r^\top Mw'\ge v'-\eta\). Thus each region of slack at least \(\gamma>0\) carries at most \(2\eta/\gamma\) of the new opposite law. An \(\epsilon\)-optimal pair adds at most \(\epsilon\) to each numerator.

**Theorem 6.1 (both boundaries).** Suppose \(R,C\) are exactly the supports of \(r,w\), have the same size \(k\), and
\[
 B=\begin{pmatrix}M[R,C]&-\mathbf1\\ \mathbf1^\top&0\end{pmatrix}
                                                                    \tag{6.4}
\]
is invertible. Let \(K\) be the larger maximum absolute row sum of \(B^{-1}\) and the analogous inverse with the upper left block transposed. The latter exists by transposition and sign changes. Let \(\mu\) be the least positive mass of either law, \(\gamma\) the least exterior gap on either side (empty minimum \(+\infty\)). Assume
\[
 D_\eta=\frac{K\eta}{1-Kk\eta},
 \qquad Kk\eta<1,\qquad D_\eta<\mu,\qquad
 \eta+(1+kL)D_\eta<\gamma .                                         \tag{6.5}
\]
Then both coincidence sets and both supports persist. Each law and the value change by at most \(D_\eta\) in maximum norm. Both optima are unique. Along \(M+tF\) the value has derivative \(r^\top Fw\) at zero.

*Proof.* The block equations have right side \((0,1)^\top\), with first block zero. For either law the old solution has new residual at most \(\eta\) since the law has mass one. Factoring out the old matrix and summing the geometric inverse series bounds the new inverse norm by \(K/(1-Kk\eta)\). This proves positivity and the coordinate estimates. The local values agree by pairing the normalized solutions. An exterior score changes by at most \(\eta+kLD_\eta\). Thus the gap condition gives exactly the old contact sets. Pair any optimum against the opposite solution just constructed. Strict gaps kill exterior mass and positivity forces the same binding equations, proving uniqueness. Differentiability follows from the inverse series. Differentiate the row equations and pair with \(r\). The term involving the derivative of \(w\) vanishes because it has sum zero on \(C\). \(\square\)

At a fixed obstacle, suppose the row upper bound and column lower bound are within \(\epsilon\) of \(v\). Exterior mass is at most \(\epsilon/\gamma\) by pairing with the old laws. On \(R\) each score error is at least \(-\epsilon\) and its \(r\)-average is nonpositive, so each is at most \(\epsilon/\mu\). The analogous estimate holds on \(C\). Removing exterior coordinates changes each score by at most \(L\epsilon/\gamma\) and the mass equation by at most \(\epsilon/\gamma\). Applying (6.4) gives maximum interior error at most \(K\epsilon(1/\mu+(L+1)/\gamma)\).

### 6.2. A continuum multiplier, including loss of attainment

Put \(S=qT_W,\ \mathcal P=\{f\in L^1:f\ge0,\int f=1\}\), and \(v=\sup_{\mathcal P}\operatorname*{ess\,inf}Sf\). A state is a positive real linear functional on \(L^\infty\) with \(\Lambda(1)=1\). Its adjoint score \(b_\Lambda\) is the unique bounded function satisfying \(\int b_\Lambda f=\Lambda(Sf)\) for every \(f\in L^1\). Indeed the functional restricted to \(L^2\) has norm at most \(q\). For a nonzero functional the vectors where it equals one have a unique vector \(u\) of smallest norm. A minimizing sequence is Cauchy by the parallelogram identity applied to midpoints. Differentiating along the kernel shows that \(u/\|u\|^2\) represents the functional. Testing indicators bounds the representative between zero and \(q\), and truncation extends the identity to \(L^1\). The zero case is immediate.

**Theorem 6.2.** There is an attained dual and an exact gap formula
\[
 \begin{split}
 v&=\min_{\Lambda\ \mathrm{state}}\operatorname*{ess\,sup} b_\Lambda ,\\
 \Lambda(Sf-t)+\int (a-b_\Lambda) f&=a-t
 \qquad (Sf\ge t,\ b_\Lambda\le a,\ f\in\mathcal P).
 \end{split}                                                        \tag{6.6}
\]
If the primal is attained, (6.1) holds with row laws replaced by states and column laws by densities. At optimality \(f\) is carried on \(\{b_\Lambda=v\}\) and \(\Lambda([Sf\ge v+\gamma])=0\) for every \(\gamma>0\). For normal states \(\Lambda(h)=\int rh\) these are exactly the two almost-everywhere complementary conditions, with \(b_\Lambda=S^*r\).

*Proof.* The open convex set \(U=v1+\{h:\operatorname*{ess\,inf}h>0\}-S\mathcal P\) misses zero. Choose \(u\in U\). The gauge \(P(x)=\inf\{t>0:x\in t(U-u)\}\) is finite, sublinear by convexity, bounded above by a constant times the norm since the set contains a ball, and \(\{P<1\}=U-u\) by openness. In particular \(P(-u)\ge1\). Extend the functional taking \(-u\) to one, dominated by \(P\), from this line to the whole space. On adding a direction \(y\) to a domain \(H\) with functional \(F\), choose its value between \(\sup_{x\in H}(F(x)-P(x-y))\) and \(\inf_{x\in H}(P(x+y)-F(x))\). Subadditivity orders the endpoints and homogeneity gives domination. Unions along chains preserve the property, so a maximal extension has full domain. Its negative is strictly positive on \(U\), nonnegative on the positive cone since \(U\) is closed under addition of that cone, and nonzero. Its value on one is positive by order bounds. Normalize to a state. Taking \(h=\epsilon1\) and letting \(\epsilon\downarrow0\) gives \(\Lambda(Sf)\le v\) for every density. Normalized indicators show \(b_\Lambda\le v\). Pairing proves the reverse inequality and expansion gives the gap identity. Both terms there are nonnegative. Their vanishing gives the assertions, since the first bounds \(\gamma\Lambda([Sf\ge t+\gamma])\). Normalized indicator tests and evaluation against all states equivalently express the inequalities. \(\square\)

The value is \(q\)-Lipschitz in \(\|W-W'\|_\infty\) by direct testing. With an attained old pair, (6.3) holds for the new state and new density with \(\eta=q\|W-W'\|_\infty\), replacing sums by the corresponding evaluations. For a new \(\epsilon\)-optimal density the extra cost is \(\epsilon\). Thus on a region of gap at least \(c\,d^\alpha>0\) the opposite mass is at most \((2\eta+\epsilon)/(c\,d^\alpha)\). This implication requires the stated growth of the gap. For normal laws, new binding points lie within the old score band of width \(2\eta+q\|f'-f\|_1\) by the triangle inequality, and likewise for the adjoint with the row densities.

**Two obstructions.** Split into \(g\) equal cells in a cycle, use only joins to the next cell and let \(h\) be the local affine coordinate increasing from \(c\) to one, \(0<c<1\). Projection proves (1.2). With join weight \(h(y)\) every density gives total over the \(g\) row values strictly less than \(q\). Equal masses concentrating near upper endpoints approach \(q/g\) as floor. There is no maximizing density. With join weight \(h(x)\), equal masses attain \(qc/g\), optimal by minimizing the next cell mass. Every normal row law gives a sum of column values strictly above \(qc\), so no such law is dual optimal. The latter example has no positive-measure row coincidence at the equal-mass optimum.

## 7. Smooth lower obstacles and their duals

Use the **unnormalized** inverse norm. For \(p>0,\ \beta>0\) set
\[
 H_p(s)=\left(\sum s_i^{-p}\right)^{-1/p},\qquad
 L_\beta(s)=-\beta^{-1}\log\sum e^{-\beta s_i},\qquad
 \alpha=\frac p{p+1}.                                               \tag{7.1}
\]
Take \(H_p=0\) on the boundary of the nonnegative orthant. The two optimal values \(v_{q,p}\) and \(u_\beta\) maximize these functions at \(s=Mw\). With \(a(r)=\max_j (M^\top r)_j\) and \(\mathsf H(r)=-\sum r_i\log r_i\), \(0\log0=0\), their exact duals are
\[
 \begin{aligned}
 H_p(s)&=\inf_{\substack{y\ge0\\\sum y_i^\alpha\ge1}} y^\top s ,
 & v_{q,p}&=\min_{r\in\Delta}\frac{a(r)}{(\sum r_i^\alpha)^{1/\alpha}},\\
 L_\beta(s)&=\min_{r\in\Delta}\big(r^\top s-\mathsf H(r)/\beta\big),
 & u_\beta&=\min_{r\in\Delta}\big(a(r)-\mathsf H(r)/\beta\big).
 \end{aligned}                                                       \tag{7.2}
\]
In concave Fenchel convention \(\inf_s(y^\top s-F(s))\), the first conjugate is zero on the indicated set and \(-\infty\) off it, using \(s\ge0\). The second is \(\mathsf H(y)/\beta\) on the simplex and \(-\infty\) off it, using all real \(s\).

*Proof.* For positive \(s\), Hölder on \((y_i s_i)^\alpha s_i^{-\alpha}\) gives \(\sum y_i^\alpha\le(y^\top s)^\alpha(\sum s_i^{-p})^{1-\alpha}\).
Equality with the left side one occurs at \(y_i=H_p(s)^{p+1}s_i^{-p-1}\), the gradient. A unit vector at a zero score handles the boundary. For the conjugate a negative coordinate is detected along its axis. For nonnegative nonzero \(y\) below threshold take \(s_i=(y_i+\epsilon)^{-1/(p+1)}\). The ratio \(y^\top s/H_p(s)\) tends to \((\sum y_i^\alpha)^{1/\alpha}<1\). Scaling gives the claimed infinity, also immediate for \(y=0\). For the exponential formula set \(z_i=e^{-\beta s_i}/\sum e^{-\beta s_j}\). The excess over \(L_\beta\) is \(\sum r_i\log(r_i/z_i)/\beta\ge0\) by \(\log t\le t-1\), with equality at \(z\), again the gradient. Approximate boundary laws by positive ones for the conjugate. Translations detect wrong mass and sending one coordinate to \(+\infty\) detects a negative entry on a mass-one vector.

Both functions are concave as infima of affine functions. The inverse optimum has all scores positive by the uniform trial. At either maximizing input the gradient pairs nonpositively with every feasible score displacement by differentiation. Hence its linear form is maximized at that input, yielding the duals without an interchange assumption. Normalizing the first gradient by total mass gives the denominator in (7.2). Conversely any dual trial bounds the primal by the pointwise formulas. \(\square\)

**Theorem 7.1 (rates and selection).** Both values increase to \(v\), strictly for \(n>1\), and
\[
 n^{-1/p}v\le v_{q,p}\le v,\qquad v-(\log n)/\beta\le u_\beta\le v .   \tag{7.3}
\]
The lower estimates are sharp on every tight interval and its equal-child powers. Let \(H_*\) be the largest entropy on the convex set \(\{r:a(r)=v\}\) of optimal laws. Then
\[
 \lim_{p\to\infty}p\log(v/v_{q,p})=H_*,
 \qquad \lim_{\beta\to\infty}\beta(v-u_\beta)=H_* .                \tag{7.4}
\]
Both normalized minimizing laws tend to the same entropy maximizer.

*Proof.* Compare with the least score. Strict increase of the inverse functional at positive scores follows by dividing the reciprocal vector by its old norm. Every entry then lies strictly between zero and one for \(n>1\). For \(L_\beta\) use the pointwise dual at its positive minimizer for the larger parameter. Entropy is strictly positive there and at most \(\log n\) by comparison with the uniform law. Testing old maximizers gives strict increase. Constant row and column sums give both lower equalities via the uniform input and uniform dual.

For the first limit,
\[
 p\log\left((\sum r_i^\alpha)^{1/\alpha}\right)
   = \frac{\log\sum r_i^\alpha}{1-\alpha}.
\]
This converges to entropy uniformly, since differentiation in \(\alpha\) gives a continuous derivative of the numerator on the compact simplex times \([1/2,1]\), taking \(0^a\log0=0\) there. Thus the first scaled deficit maximizes this quotient minus \(p\log(a(r)/v)\), and the second maximizes \(\mathsf H(r)-\beta(a(r)-v)\). Here \(v\ge1/n>0\). Testing an entropy maximizer on the optimal set gives the lower limits. Boundedness forces any cluster point onto this set. Dropping the nonnegative penalties gives the upper limits and entropy maximality. Strict concavity of entropy on a convex set gives uniqueness. \(\square\)

These gradients resolve contacts. At scores with minimum \(m>0\), each normalized inverse multiplier at gap \(b>0\) is at most \((m/(m+b))^{p+1}\), and the exponential counterpart is at most \(e^{-\beta b}\), by retaining a minimal coordinate in the denominator. The estimates in (7.3) use counting measure. Normalizing the sum by \(n\) would reverse the side of approximation.

### 7.1. A change of support under smoothing

Take the disjoint union of a singleton and \(I(m,(m-1)/q)\), \(m>1,\ m\equiv1\bmod q\). At interval mass \(u\) the interval scores have mean \(u\), and the singleton scores \(1-u\). Averaging the input over interval rotations does not decrease either concave objective and gives a constant interval score. Thus \(v=1/2\). For the inverse regularization minimize \(m u^{-p}+(1-u)^{-p}\). Differentiation, strict convexity and divergence at the ends give, for \(c=m^{1/(p+1)}\),
\[
 u=\frac{c}{1+c},\qquad v_{q,p}=(1+c)^{-(p+1)/p}.
\]
For the exponential minimize \(m e^{-\beta u}+e^{-\beta(1-u)}\). Its derivative is increasing and vanishes at \((1+\log(m)/\beta)/2\). Clipping this point to the interval gives
\[
 u_\beta=
 \begin{cases}
 -\log(1+m e^{-\beta})/\beta,&\beta\le\log m,\\
 1/2-\log(2\sqrt m)/\beta,&\beta\ge\log m .
 \end{cases}                                                        \tag{7.5}
\]
Thus the singleton receives zero input up to the transition. Above it the two aggregate dual masses are equal by the derivative equation, just as for the normalized inverse gradient. For the unsmoothed game both masses must be \(1/2\) since the two lower floors are bounded by their respective masses, and dually the two upper loads are at least the masses. Equal weights within the interval attain these bounds. This row law maximizes entropy by concavity, giving \(H_*=\log(2\sqrt m)\) in (7.4).

## 8. Two variational sufficient conditions

Each test chooses a set, then solves a forced boundary value problem. The second also checks a scalar interval. Neither optimizes a distribution over the score inequalities. We state them on a strong digraph. A test on a terminal strong component suffices on an arbitrary graph by extending the law by zero, since there are no outgoing arcs to other components. A terminal singleton works by itself. The equality statements below refer to the graph on which the test is run.

Let \(\varnothing\ne X\subseteq V,\ Z=V\setminus X\). A single subscript on a matrix denotes principal restriction. Here \(Bf=(f_j-f_i)_{i\to j}\), \(\partial=B^\top\) and \(1<p<\infty,\ p'=p/(p-1)\).

### 8.1. Interior Dirichlet torsion and a directed evaluation norm

Assume \(D[X]\) strong. Choose the unique minimizer
\[
 r=\underset{u\in\Delta,\ u_Z=0}{\arg\min}\ 
     \frac1p\sum_{i\to j}(u_i-u_j)_+^p .                           \tag{8.1}
\]
Use the falling gradient here. For \(X=V\) this gives the uniform law since all drops must vanish. Otherwise the minimum is positive by strength. Call the gradient \(G\). Transferring mass shows \(G_i=c\) on positive sites and \(G_i\ge c\) on zero sites in \(X\), where \(c=r^\top G=\sum_{i\to j}(r_i-r_j)_+^p>0\). A zero site has \(G_i\le0\), impossible. Hence the equation is
\[
 \sum_{j\in O_i}(r_i-r_j)_+^{p-1}
 -\sum_{j\in I_i}(r_j-r_i)_+^{p-1}=c\quad(i\in X),\qquad r_Z=0 .    \tag{8.2}
\]
Conversely this equation at a positive normalized vector on \(X\) proves minimality by convexity. From each interior vertex follow a positive drop, possible by (8.2), until reaching \(Z\). Two minimizers agree on every positive drop by equality in the midpoint convexity inequality on each edge. Indeed \(t_+^p\) is strictly convex between distinct arguments when at least one is positive. Summing back from zero proves uniqueness. Rescaling by \(c^{-1/(p-1)}\) gives unit forcing, the Dirichlet torsion problem.

For the interior adjoint score \(l=M_X^\top r_X\), define a directed norm of evaluation
\[
 T_j=\min\{\|z\|_{p'}:z\ge0,\ \partial_X z=e_j-r_X\},\quad
 T=\max_{j\in X}T_j,\qquad U=r_X^\top l+T E_{p,X}(l)^{1/p}.          \tag{8.3}
\]
Here \(E_{p,X}\) uses **rises** on internal arrows and \(\partial_X\) uses the same arrows. Routing each mass to \(j\) proves feasibility. A bounded minimizing sequence gives attainment.

**Theorem 8.1 (interior test).** It suffices for \(v\le1\) that
\[
 U\le1,\qquad q\,r(I_z)<1\quad(z\in Z).                             \tag{8.4}
\]
The coefficient \(T\) is best possible for bounding the maximum of an arbitrary interior field from its \(r\)-mean and its one-sided energy.

*Proof.* For a field \(f\) and a feasible flow,
\[
 f_j-r_X^\top f=z^\top B_X f\le\|z\|_{p'} E_{p,X}(f)^{1/p}.
\]
Apply this to \(l\), then use (1.1). For sharpness a singleton needs zero. Otherwise put \(b=e_j-r_X\). Maximize \(b^\top f-E_{p,X}(f)/p\) with one coordinate pinned to zero. Along a path from a minimum to a maximum, Hölder bounds oscillation by \((|X|-1)^{1/p'} E_{p,X}^{1/p}\), so a maximum exists. Its gradient equation holds even at the pinned coordinate by zero total. Thus \(z=(B_X f)_+^{p-1}\) has divergence \(b\), and equality holds in both inequalities at a nonconstant \(f\). This realizes \(T_j\). Take a maximizing \(j\). \(\square\)

### 8.2. Exterior sources and the reaction of a lower obstacle

For this test \(D[X]\) need not be strong. Solve on the opposite side of the boundary with the rising gradient. Write
\[
 u=\underset{f_X=0,\ f_Z\ge0}{\arg\min}
       \left\{\frac{E_p(f)}p-\sum_{z\in Z} f_z\right\},
 \qquad J_{ij}=(u_j-u_i)_+^{p-1},\qquad
 \tau_i=\sum_{j\in O_i}J_{ij}\quad(i\in X).                        \tag{8.5}
\]
A path from \(X\) to a maximum bounds it by \((n-1)^{1/p'}E_p^{1/p}\), so the objective is coercive. At an exterior zero its partial derivative is at most \(-1\), impossible. The equation \((\partial J)_Z=\mathbf1\) now forces an incoming positive rise at every exterior site. Follow these backwards to \(X\). Equality of positive rises between two minimizers, as in §8.1, proves uniqueness. On \(X\) the divergence is \(-\tau\), hence \(\sum_X\tau_i=|Z|\). These data are independent of any chosen law. For \(Z=\varnothing\) they are zero.

Impose a lower obstacle \(f\ge0\) everywhere, adding \(a\sum_X f_i\) to the objective in (8.5) and releasing the pinning. Precisely when \(a>\max_X\tau_i\) the displayed solution is optimal with strictly positive reaction everywhere on \(X\), given by
\[
 b_i=a-\tau_i\ (i\in X),\quad b_Z=0,\qquad B_0=\sum b_i=a|X|-|Z|.
                                                                    \tag{8.6}
\]
Indeed the gradient is \(b\) and the first variation against every feasible displacement is nonnegative. Any other minimizer must vanish on \(X\) by strict reaction, hence is the same. Conversely strict contact there requires exactly these strict inequalities. This force is what remains after supplying the exterior sources. For example if an exterior region receives from just one core site and has no arcs to other exterior regions, summing its equations charges that site the region's entire cardinality, irrespective of its number of entrances.

**Theorem 8.2 (reaction test).** For \(j\in V\) form
\[
 d_j=\sum_{i\in X} M_{ij}-|X|,\qquad
 e_j=\sum_{i\in X} M_{ij}\tau_i-|Z| .
\]
Intersect the open ray \(a>\max_X\tau_i\) with the half-lines
\[
             a d_j\le e_j\ (j\in X),\qquad
             a d_j< e_j\ (j\in Z).                                 \tag{8.7}
\]
A nonempty intersection implies \(v\le1\). One may simply compare the largest lower endpoint with the least upper endpoint after testing the constant inequalities at \(d_j=0\), keeping the indicated open ends.

*Proof.* Subtract \(B_0\) from the load of the unnormalized reaction in column \(j\). The result is \(ad_j-e_j\). Thus \(r=b/B_0\) is a law with all loads at most one and all exterior loads strictly below one. Pair against every input. \(\square\)

Both procedures are explicit. At exponent two they can use rational linear algebra alone. Enumerate active rise or drop sets, solve the pinned linear equations there and check all signs, allowing zero on ties. The active paths just proved connect each component to a pin in the proper-boundary problems, so the pinned system is nonsingular by summing squared differences. For (8.3) one can enumerate flow supports, find the minimum squared norm on each affine divergence space by orthogonal projection and retain the nonnegative solutions. The true optimum is stationary on its own positive support, which proves completeness. For \(U\) first check the sign of the available margin and then square.

### 8.3. Rigidity and positive equality

**Theorem 8.3.** For either successful test, positive equality on its contact set occurs precisely under the following conditions, and these are equivalent to \(v=1\).

* In (8.4) require \(r_X^\top l=1,\ E_{p,X}(l)=0\). In (8.7) require every interior comparison to be an equality.
* In either case require
\[
 x=M_X^{-1}\mathbf1>0,\qquad q\,x(O_z\cap X)>1\quad(z\in Z).         \tag{8.8}
\]
Then the unique column law is \(x\) extended by zero, the unique row law is the one produced by the test, and both coincidence sets equal \(X\). In particular a strictly positive equality input on the entire graph requires \(X=V\). In that case either test at equality is equivalent to constant indegree \((n-1)/q\) and \(M^{-1}\mathbf1>0\). Each nonempty exterior gap at equality is at least \(1/|\det M_X|\).

*Proof.* Reduction modulo \(q\) gives \(\det M_X\equiv1\) and every numerator of \(M_X^{-1}\mathbf1\) or its transpose analogue congruent to one, by replacing a column of the identity by ones. Thus all entries exist and are nonzero. At equality strict exterior loads force the input onto \(X\), and positivity there of the row law makes the interior rows bind. The input must be \(x\) and therefore is strictly positive there. Every interior load binds, equivalent to the first condition in each test since zero rise energy on a strong set means constant. Exterior row scores are at least one. Their numerators over \(\det M_X\) are divisible by \(q\), so equality is impossible. Conversely interior loads one give \(\sum x_i=r_X^\top M_X x=1\), and (8.8) completes feasibility. Both strict gaps force all optima onto \(X\) and the binding systems give uniqueness. The same divisibility argument for the row law gives the gap estimate on both sides. For \(X=V\) both constructions give uniform rows. Finally (6.4) is invertible here since its homogeneous equations give \(y=t x\) and \(\sum y=0\), whence \(t=0\). Thus Theorem 6.1 quantifies the persistence of these equality contacts under payoff perturbations. \(\square\)

## 9. Separating entrances from total discharge

We give two infinite families at every cutoff. One can alter how many vertices receive directly from a given site without altering the total source mass discharged there. That distinction is the reason for the two different outcomes.

### 9.1. Construction and saddle

Choose an integer \(L\ge2\), and for this section put
\[
 b=q-1,\quad \delta=qb,\quad h=1+\delta,\quad
 n=1+L\delta,\quad N=n+\delta,\quad K=N+b\delta .
                                                                    \tag{9.1}
\]
Use a core \(X=I(h,b)[X_i]\), \(X_i=I(n_i,d_i)\), where \(n_0=N\), all other \(n_i=n\), and \(d_i=(n_i-1)/q\). Write \(P\) for the \(b\) base predecessors of zero. For every \(x=(i,t)\in X_i\) add a private interval \(Z_x=I(m_i,(m_i-1)/q)\). Its vertices have labels \(0,\ldots,m_i-1\). The parameters \(k_i\) count the arrows from \(x\) into \(Z_x\).

| Family | \(m_i\) | \(k_0\) | \(k_i,\ i\in P\) | \(k_i,\ i\notin P\cup\{0\}\) |
|---|---:|---:|---:|---:|
| A | \(K\) | \(K\) | \(n-\delta\) | \(n\) |
| B | \(n_i\) | \(1\) | \(1\) | \(1\) |

The first \(k_i\) labels receive from \(x\). Each vertex of \(Z_x\) sends to the next \(d_i+1\) core labels after \(t\) in \(X_i\), and to every core vertex in every base successor cell of \(i\). Label zero additionally sends to \((i,t+d_i+2)\). All cell indices and labels are cyclic in their own sets. There are no other arrows. Here \(m_i\equiv1\bmod q,\ 1\le k_i\le m_i\), and \(d_i\ge2\).

**Theorem 9.1.** All these graphs are strong, prime, irregular in both directions, nonnormal and in \(\mathrm{QFree}(q)\). Their unique saddle pair at value one has
\[
 w_x=r_x=\frac1{h n_i}\quad(x\in X_i),\qquad w_z=r_z=0\quad(z\notin X).
                                                                    \tag{9.2}
\]

*Proof.* Each private interval is strong, is entered and has exits to the strong core. A return crossing base cells advances at most \(b\) per step and must advance by at least \(h\). Inside one cell a return wholly in a private interval is long enough. Otherwise start at a core site. Replace a passage through a private interval by its positive advance from the parent, at most \(d_i+2\le2d_i\) in at least two steps. The sum of advances of a return of length at most \(q\) is positive and at most \(qd_i<n_i\), impossible. In some private interval \(0<k_i<m_i\), so indegrees there differ. Label zero has one extra exit. At each private vertex the number of external exits exceeds its number of external entrances, and internal degrees agree. Thus \(AA^\top\) and \(A^\top A\) have different diagonal entries.

For primeness, any interval \(I(qs+1,s)\) is prime. A proper nonempty module has an outside predecessor by strength, hence lies in a window of \(s\) consecutive positions. Lift the window to the integers. If \(u\) is the first included position, \(u-s\) is outside and hits only \(u\) in the module because \(2s<qs+1\). This proves the assertion.

Intersect a module with the core. Its occupied cells form a base module by testing missed cells. If it meets all cells it contains all core points, since any omitted one sees a successor and a predecessor cell differently. Every private vertex then belongs too, since it sees the core nonuniformly. If just one cell is met, its intersection is either a point or the cell by interval primeness. No private vertex can join it, as a preceding core cell hits all the included points whereas at most one core point hits that private vertex. The entire cell by itself is split by the entrance into label zero at any one parent. If only private vertices occur, their outgoing core sets must coincide. These sets determine the parent cell by the unique partial cell, and then the parent label by the start of the consecutive proper segment, since \(d_i+2\le2d_i<n_i\). Hence only one private interval occurs. Its primeness and the extra exit at zero rule out a nonsingleton module.

The core masses per cell are \(1/h\). On both sides the internal score is \(1/h\) and the external contribution is \(qb/h\). At a private vertex of label \(j\) the score and load respectively are
\[
 1+\frac{q-1+q[j=0]}{h n_i},\qquad
 \frac{q[j<k_i]}{h n_i}.                                            \tag{9.3}
\]
The former exceeds one and the latter is below one. Thus (6.2) holds. These margins force all optimal laws onto \(X\), and the positive core entries force both binding systems. Invertibility modulo \(q\) proves uniqueness as in Theorem 8.3. \(\square\)

### 9.2. Incomparability, including reselection of the contact set

**Theorem 9.2.** The two tests have the following outcomes. A negative entry rules out every proposed support and all allowed exponents or scalar parameters of the indicated test.

| Family | Interior (8.4) | Reaction (8.7) | Uniform on any subset | Scaling \(L_-\ge1\) | Vertex cycle loads | Localized DH moments |
|---|---|---|---|---|---|---|
| A | Yes at \(p=2\) | No | No | No | No | No |
| B | No | Yes for all \(1<p<\infty\) | No | No | No | No |

*Proof of the first two columns.* Any successful test must produce exactly (9.2) by uniqueness, so its proposed support is \(X\). In A evaluate (8.2) at \(p=2\) on the unnormalized field \(1/n_i\), zero outside. Multiplication of its left side by \(n_i\) gives
\[
 k_i+\sum_{i\to j\ \mathrm{in\ base}}(n_j-n_i)_+
       -\sum_{j\to i\ \mathrm{in\ base}}(n_i-n_j)_+=n_i.           \tag{9.4}
\]
Indeed the only adjustments are \(+\delta\) at predecessors of zero and \(-b\delta\) at zero. Thus the field has unit forcing. Its normalization gives (9.2), so the interior score has zero energy and (8.4) holds. In B, with just one exit per core site into the exterior, the constant field one on \(X\) and zero off it solves (8.2) with unit forcing at **every** exponent. Its normalization is wrong.

For (8.5) the only potentially positive fluxes on the boundary of \(Z_x\) come from \(x\), since all core sites have potential zero. Sum the divergence equations over \(Z_x\) to obtain \(\tau_x=m_i\). In A this gives constant reaction on \(X\) for every allowable \(a\), again wrong. In B take \(a=n+N\). Then \(a-m_i=nN/n_i\), so the normalized reaction is (9.2) and (8.7) holds. The finite theorem needs no numerical solution of the individual exterior potentials. Increasing \(L\) strictly increases the orders in both constructions.

**The individual potentials at exponent two.** On a private interval of size \(m\), step \(s=(m-1)/q\), and \(k\) entrance labels, (8.5) reduces to minimizing
\[
 \tfrac12 E_{2,I(m,s)}(u)+\tfrac12\sum_{j<k} u_j^2-\sum_j u_j
 \quad(u\ge0).
\]
Indeed the exits to the zero core have no rises. Sorting in increasing order reduces the internal energy by the proof of Theorem 3.2, puts the smallest entries on the entrance labels, and preserves the last sum. Hence the unique solution is sorted. Its equation is
\[
 \left(L(P_m^s)+\operatorname{diag}([j<k])\right)u=\mathbf1,
 \qquad \sum_{j<k}u_j=m .                                           \tag{9.5}
\]
At a sorted vector the differential of the circle energy agrees with that of the ordinary path power, including at ties since the derivative of a squared positive part is zero there. Positivity removes the inequality constraints. The matrix is positive definite by its sum of squares and the connected path with at least one pin. Summing its equations gives the second identity. This supplies an independent rational computation of the reaction.

### 9.3. Why the other tests fail

**Uniform and scaling.** No uniform law on a subset is (9.2). For the local Schrödinger scaling test suppose \(S=\operatorname{diag}(u)M\operatorname{diag}(c)\) has positive factors and unit row and column sums. Then \(y_i=u_i\min_{j:M_{ij}>0}c_j>0\) and \(M^\top y\le\mathbf1\) by the column sums. Thus \(L_-=\sum_i y_i\ge1\) would give a full-support optimal law upon normalization. This contradicts (9.2). Scaling exists here. Indeed every supported entry lies on a permutation diagonal, using a directed cycle through an arrow and fixing remaining sites, or using the identity. Average these permutation matrices to get a doubly stochastic table positive throughout the support. Minimize \(\sum S_{ij}\log(S_{ij}/M_{ij})\) there over all doubly stochastic tables supported by \(M\), setting \(0\log0=0\). Compactness gives a minimum, and mixing toward the positive table has derivative \(-\infty\) if any supported entry is missing. At an interior minimum the gradient annihilates all zero-margin variations. It is therefore a sum of row and column potentials by orthogonal complementation of the kernel of the margin map. Exponentiation gives the asserted scaling. We exclude this bound, without excluding the full bridge minimax identity.

**Vertex cycle modulus.** Let the full order be \(s\). Every core cell and every private interval admits a fractional cover by \(g\)-cycles with load one at every site. In an interval of step size \(e\) translate the cycle with \(q\) steps \(e\) and one step one by every shift, giving each translate weight \(1/g\). Each site occurs \(g\) times, counting multiplicities. The pieces partition the vertices. At exponent one any feasible nonnegative packing with vertex loads at most one has total cycle weight at most \(s/g\) by summing loads, since every cycle has length at least \(g\). Our packing attains this bound, forcing every optimal packing to saturate all vertices. For \(1<p<\infty\) any nonnegative density \(\xi\) of sum at least one on every cycle satisfies \(\sum\xi\ge s/g\) by this same cover. Strict convexity gives \(\sum \xi_i^p\ge s/g^p\), with equality exactly at \(\xi_i=1/g\), feasible by girth. Thus Pillar 41 (22), using normalized optimal loads at one or normalized \(\xi^{p-1}\) above one, always uses the full uniform law. Its column condition is just \(M^\top r\le\mathbf1\), which fails. This also excludes the limit of those normalized laws. It makes no claim about arbitrary nonoptimal cycle mixtures.

**Localized Duistermaat–Heckman moments.** Recall the actual test on a support \(Y\). Project orthogonally onto \(\ker(A_Y-A_Y^\top)\) and normalize the diagonal of this projection to mass one. The test requires a positive law on \(Y\), extended by zero. For each nonempty part \(Y,V\setminus Y\), let \(\ell\) be its load vector of length \(s\), \(a\) its mean and \(b=\sum(\ell_i-a)^2/[s(s+1)]\). The bound is \(a+\sqrt{(s^2-1)b}\le1\), strict on the exterior. These are the mean and variance of the linear form at a uniform simplex point. Indeed for \(s>1\) the tail of one coordinate at \(t\) is \((1-t)^{s-1}\) by dilation. Integrating \(2t\) times the tail gives second moment \(2/[s(s+1)]\), and squaring the sum gives mixed moment \(1/[s(s+1)]\). The singleton case is constant. Projecting a coordinate vector off the constants gives length \(\sqrt{1-1/s}\), so Cauchy–Schwarz bounds the maximum load by the displayed expression. Thus success would force \(Y=X\) and the law (9.2).

In an interval \(I(qe+1,e)\) the alternating matrix has constant kernel line when \(\gcd(e+1,q-1)=1\). Indeed the vectors \((z^i)_i\) for \(z^{qe+1}=1\) form a basis by geometric-sum orthogonality. At \(z\ne1\) the eigenvalue multiplied by \(z^e\) is \((z^{e+1}-1)\sum_{j=0}^{e-1}z^j\), nonzero because \(\gcd(e,qe+1)=1\) and \(\gcd(e+1,qe+1)=\gcd(e+1,q-1)\). This applies to the base and every core cell by (9.1). In a core kernel vector the internal alternating image in each cell is constant by the complete joins. It sums to zero by regularity, hence vanishes. Each restriction is constant and the cell totals lie in the base kernel, so all totals coincide. Consequently the projection is onto the line of (9.2). Its diagonal normalizes the **squares** of those coordinates, which differ after normalization from the original nonconstant positive law. This excludes every support and completes Theorem 9.2. \(\square\)

## 10. One free-boundary multiplier invisible to every energy limit

The distinction here is between a continuum functional and the exceptional rows of its finite approximants. The value loss will stay bounded away from zero even between two sequences with identical finite Cheeger constants and identical finite infinity eigenvalues.

### 10.1. Deleting all but one exit at exceptional rows

**Theorem 10.1.** Fix \(q\ge2\). Choose \(k\ge2q+1\) coprime to \(q\), and for every \(d\ge(4k+2)q\) put \(n=qd+1\). In \(\mathbb Z/n\) define
\[
 S=\{\lfloor jn/k\rfloor:0\le j<k\},\qquad T=S-1 .
 \tag{10.1}
\]
Obtain \(D_k(d)\) from \(I(n,d)\) by retaining just step one at tails in \(T\). Every graph is strong and \(q\)-free. For distinct allowed \(k\) at common \(d\) the graphs are neither isomorphic nor opposite-isomorphic. Their invariants in counting conventions are
\[
 \lambda_1=1,\qquad \rho_\infty=\frac{2}{q+1},\qquad
 v_q(D_k(d))=\frac qk,\qquad
 (w_*,r_*)=(\mathbf1_S/k,\mathbf1_T/k).
 \tag{10.2}
\]
Both laws are unique. For fixed \(k\), as \(d\to\infty\), all the rescaled directed energies have the same strong \(\Gamma\)-limits as those of the undeleted interval, simultaneously for every \(1\le p\le\infty\) in the respective topologies of §4.

**Proof of structure and the free boundaries.** Step one survives, and deletion cannot create a short return. The arc count \(nd-k(d-1)\) distinguishes the graphs even after reversal. Consecutive gaps of \(S\), including the wrap, are either \(\lfloor n/k\rfloor\) or \(\lceil n/k\rceil\). The lower bound is at least two and twice the upper bound is at most \(d\), since \((k-2q)d\ge2k+2\). Thus \(S,T\) are disjoint. At the proposed column law a tail in \(T\) scores \(q/k\). Every other tail sees the next two distinct sites of \(S\) and scores at least \(2q/k\). The proposed row law gives loads \(q/k\) on \(S\), \(1/k\) on \(T\) and zero elsewhere. Pairing proves the value. Both strict margins force every saddle to be supported on the indicated sets. For each \(t\in T\), feasibility then requires \(q w_{t+1}\ge q/k\) and \(q r_t\le q/k\). Summing proves uniqueness.

**Proof of the finite endpoints.** A singleton in \(T\) gives the Cheeger upper bound. For a nonempty proper \(U\) write \(s=\min(|U|,|U^c|)\). If \(2s\le d+1\) and \(U\) is the small side, one ordinary tail in \(U\) already gives at least \(d-s+1\ge s\) exits. If \(U\subseteq T\) all its step-one arcs leave. If \(U^c\) is the small side, each head there has at least \(d-k-s+1\ge1\) predecessors in \(U\).

For larger \(s\), let \(F(a)=|\{i\in U:i+a\notin U\}|\). A crossing by \(a+b\) forces a crossing in one of the two steps, so \(F(a+b)\le F(a)+F(b)\) by translation. For \(a=qb+r\), \(0\le r<q\), use \(q-r\) steps \(b\) and \(r\) steps \(b+1\). Summing gives
\[
 s(n-s)=\sum_{a=0}^{qd}F(a)\le q^2\sum_{b=1}^d F(b).
 \tag{10.3}
\]
Indeed the coefficient of an interior \(F(b)\) is \(\sum_{r=0}^{q-1}(q-r+r)=q^2\), the last coefficient is no larger and \(F(0)=0\). The last sum of crossings counts the undeleted cut. At most \(kd\) arcs were lost, so the remaining cut is at least \(sd/(2q)-kd\ge s\), using \(2s>d\) and \(d\ge(4k+2)q\). This proves \(\lambda_1=1\).

From \(t\in T\) to \(t-1\), the maximum advance in \(q\) moves is \(1+(q-1)d<n-1\). Conversely from an ordinary vertex take steps \(d\) or \(d-1\), avoiding \(T\), while the remaining forward distance exceeds \(d\). This is possible as \(T\) has no consecutive sites. At most \(q\) such steps suffice before the final move, since \(q(d-1)+d\ge qd\). From \(t\in T\) first move to \(s_0=t+1\). None of \(s_0+jd\), \(1\le j<q\), belongs to \(T\). Otherwise a forward difference of sites in \(S\) is \(jd+1\), hence differs from \(\ell n/k\) by less than one for some \(1\le\ell<k\), by extending the floor sequence periodically with increment \(n\). But then
\[
 |(\ell q-jk)d| < k+|k-\ell| < 2k ,
\]
impossible since \(\gcd(k,q)=1\) and \(d>2k\). Thus from \(s_0\) one can take steps \(d\) and a final residual step to any target in at most \(q\) moves. The diameter is \(q+1\), proving the infinity formula by (2.6).

**Proof of the common limit.** Use equal cells \(J_i=[i/n,(i+1)/n)\) and step adjacency \(K_k\). Write \(W_q(x,y)=[0<(y-x)\bmod 1<1/q]\) and \(Df(x,y)=f(y)-f(x)\). The undeleted step kernel can disagree with \(W_q\) only at forward displacement at most \(1/n\) or within \(1/n\) of \(1/q\), up to null sets. Each deletion costs one cell square, giving
\[
 \|K_k-W_q\|_1\le 3/n+k(d-1)/n^2 .
 \tag{10.4}
\]
For \(1\le p<\infty\), strong \(L^p\) convergence \(f_d\to f\) of cell functions implies \((Df_d)_+\to(Df)_+\) in \(L^p\) by the triangle inequality. Multiplying by \(K_k\) preserves convergence to \(W_q(Df)_+\), since the integral of the fixed integrable \(|Df|^p\) over the shrinking disagreement set tends to zero. Taking \(p\)-th powers of the norms proves energy convergence. Cell averages give a recovery sequence, as averaging is contractive and converges on continuous functions by uniform continuity, hence on \(L^p\) by density. Extending the finite functionals by \(+\infty\) away from cell functions therefore gives the asserted strong \(\Gamma\)-limit.

At infinity use \(L^2\) convergence. Along a subsequence attaining a finite lower limit \(L\) of the energies, \(K_k(Df_d)_+\to W_q(Df)_+\) in \(L^2\) as above. The latter function is at most \(L\) almost everywhere, since the norm of its excess over \(L\) is bounded by the approximation error plus the positive excess of the finite energy over \(L\). For recovery suppose \(E_{\infty,W_q}(f)=B<\infty\). For almost every \(a\in(0,1/q)\) we have \(f(x+a)-f(x)\le B\) for almost every \(x\), by integrating in the displacement variable. The inequality extends to every such \(a\), since translations are continuous in \(L^2\) (approximate by continuous functions and use isometry) and this order constraint is closed. Integrate at \(a=j/n,\ 1\le j\le d\), over each \(J_i\). The two cell means then differ in the forward direction by at most \(B\), even before any deletions. This proves the limsup, vacuous for infinite \(B\), and finishes the proof. \(\square\)

### 10.2. A minimal observation

**Corollary 10.2 (recovery with one observation).** Even with \(q,n\), both finite endpoint values and the entire list of limiting directed energies, the value is undetermined. Yet the multiplier of the one fixed row \(n-1\) suffices. For example the following rows have the same limit at every exponent.

| Family | Counting Cheeger constant | Counting infinity quotient | Mark \(a=(r_*)_{n-1}\) | Value |
|---|---:|---:|---:|---:|
| \(D_{2q+1}(d)\) | \(1\) | \(2/(q+1)\) | \(1/(2q+1)\) | \(q/(2q+1)\) |
| \(D_{3q+1}(d)\) | \(1\) | \(2/(q+1)\) | \(1/(3q+1)\) | \(q/(3q+1)\) |

**Proof.** The gap is \(q^2/((2q+1)(3q+1))>1/9\), since \(3q^2-5q-1>0\) for every integer \(q\ge2\). By (10.1) the marked row always lies in \(T\), so \(v_q=q a\). Zero additional coordinates cannot distinguish the two rows of the table. If the undeleted interval is admitted too, use \(v_q=1\) when \(a=1/n\), otherwise \(v_q=q a\). Indeed the undeleted uniform saddle is unique since its strictly positive laws force every constraint to bind and \(\det(I+qA)\equiv1\bmod q\). Here \(n>k\), so there is no ambiguity. For a prescribed list of \(m\) admissible distinct defect counts take common \(d\) large enough. The exact worst-case number of binary answers in this observation model is \(\lceil\log_2 m\rceil\). Depth \(b\) gives at most \(2^b\) possible transcripts in a binary decision tree, and balanced threshold comparisons on the ordered multiplier values attain that bound by repeated halving. \(\square\)

Only the stated data are being compared. The finite edge count alone also identifies \(k\) in this model. In particular the result concerns equality of all energy **limits** and the two specified finite endpoints. The optimal row laws concentrate on sets of measure \(k/n\), so a fixed density cap on these laws alone eventually excludes the unique optimum. No convergence of the unrestricted worst-row payoff follows from (10.4).

**A finite distinction.** For any single \(1<p<\infty\), even the unnormalized, labelled functional determines the arrows. Fix distinct \(i,j\), put \(x=2e_j\) and form
\[
 E_p(x+e_i+e_j)-E_p(x+e_i)-E_p(x+e_j)+E_p(x)
   =(2\cdot 2^p-1-3^p)[i\to j].
 \tag{10.5}
\]
Terms missing one index cancel, and \(j\to i\) is inactive at all four arguments. The coefficient is strictly negative by strict convexity. Thus there can be no such blindness for the full finite labelled functional at this exponent. At infinity on a strong graph, the supremum of \(f(j)-f(i)\) subject to \(E_\infty(f)\le1\) is the directed distance from \(i\) to \(j\), by summing along a shortest path and testing \(f(x)=\operatorname{dist}(i,x)\). Distance one recovers the arrows again.

### 10.3. Equality of an entire finite endpoint functional

**Proposition 10.3.** There are also strong \(q\)-free pairs on the same labelled vertex set with *identical functions* \(E_1\), identical \(\rho_\infty\), and different \(v_q\). A single bit indicating positivity of one marked column weight is sufficient and necessary on this pair.

**Proof.** In one cell of the directed \(g\)-cycle substitute \(H_+\) or \(H_-\), leaving the other cells singletons. Each child has a cycle on \(0,\ldots,q\), respectively with step \(+1\) or \(-1\), and just two additional vertices and arrows \(y\to1,\ 0\to x\). Both full graphs are strong by the complete joins around the base, and free by compression. The diameter in both is \(g\). Different cells are at distance at most \(q\), one base turn suffices within the child, and any path from its internal sink \(x\) to another vertex inside that same cell must make a whole turn. The only changed terms of \(E_1\) are on the internal cycle, and their difference telescopes by \(s_+-(-s)_+=s\). The Cheeger constants therefore coincide too.

To compute scores, let \(a_0=0,\ a_{j+1}=(1-a_j)/q\), so \(a_j=(1-(-1/q)^j)/(q+1)\). The minimum mass of a nonnegative column covering the child at height one is
\[
 C_+=1+\sum_{j=1}^{q+1}a_j,\qquad
 C_-=1+\sum_{j=1}^{q-2}a_j+a_1+a_2 .                               \tag{10.6}
\]
Indeed the sink needs weight at least one, so the row at zero is automatic. For any path of \(s\) arrows whose constraints are \(u_j+qu_{j+1}\ge1\) for \(0\le j<s\), the unique minimum-mass column has weights \(a_0,\ldots,a_s\). Multiply the inequalities by \(a_s,\ldots,a_1\), respectively. The combined coefficients are one after the first vertex and strictly below one there, so equality forces zero initial weight and every inequality tight. The stated weights attain the bound. This includes the trivial path. For \(H_+\) take the path \(y,1,\ldots,q,0\). For \(H_-\) take disjoint paths \(q,q-1,\ldots,2\) (a singleton when the endpoints coincide) and \(y,1,0\). The omitted arrow \(2\to1\) is covered because the weight at \(1\) is \(1/q\). This gives (10.6), including uniqueness. Now \(C_+-C_-=a_{q-1}+a_q+a_{q+1}-a_1-a_2>2a_2-a_1=(q-2)/q^2\), since \(a_j\ge a_2\) for \(j\ge1\), strictly for odd \(j\).

Set \(t_0=1/C_\pm\) and \(t_i=1\) in the other base cells. By the reduction in Theorem 5.2 and scaling, the full value and the positive unnormalized cell weights are given exactly by
\[
 v_q=\left(\sum_i z_i\right)^{-1},\qquad
 z_{i+1}=(1-t_i z_i)/q\quad(i\bmod g).                              \tag{10.7}
\]
In fact these affine maps preserve \([0,1/q]\), have strictly positive image there and their composition has absolute slope at most \(q^{-g}<1\). The composite has a unique fixed point by the opposite weak signs of its displacement at the endpoints. Traverse the base backwards for the transpose equations. Pairing the two systems shows that their solution masses agree, so normalization gives strictly positive equalizing laws, necessarily unique by the recurrences and binding. The value is strictly increasing in \(t_0\), since pairing the normalized row at the larger diagonal with the column at the smaller diagonal gives an increase equal to the diagonal change times the product of their positive zeroth entries. Thus \(v_+<v_-\). The plus graph is isomorphic to its own opposite by reversing base indices about the exceptional cell, exchanging \(x,y\) and sending internal cycle label \(i\) to \(1-i\bmod g\). Consequently the two graphs are neither isomorphic nor opposite-isomorphic.

Both reduced masses at the exceptional cell are positive. Its conditional law must therefore be its unique optimum. At the marked child label \(q\) the column has positive mass in the plus case and zero in the minus case by the path formulas. This bit determines which expression (10.7) to use. Without it the common endpoint data do not decide the value. \(\square\)

## 11. Exact verification and scope

The [standalone verifier](verify_astra_datg78.py) uses only integer and rational arithmetic in the Python standard library. Run from the repository root with assertions enabled.

```bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg78_directed_variational_gamma_convergence_free_boundary_allq/verify_astra_datg78.py
```

| Part | Finite checks in the recorded run |
|---|---|
| §§2–3 | 53,811 three-class arrangements, 112,315 tower cut profiles, 11,489 independent representative tuples and 48 reducible graph/exponent checks. Additional checks cover weighted flux identities, extension envelopes, optimal grid quotients and the path determinant recurrence. |
| §§4–5 | 66 circle grids with rational cell integrals, the Fourier multiplier identity after clearing the geometric sum, 18 tower and clone configurations, and 14 heterogeneous substitutions with both obstacle orientations. |
| §§6–7 | 11 perturbed contact systems with both margins, the derivative and the inverse norm estimate. The verifier also checks the directed flow norm, rational Gibbs weights, cleared powers and 84 two-component smoothing examples. |
| §§8–9 | Both constructions for \(2\le q\le20,\ 2\le L\le6\), giving 190 exact parameter checks. Full graphs are built throughout this range up to order 3,500. The 13 resulting orders run from 116 to 3,104. |
| §10 | Both exceptional-row graphs and the undeleted interval for each \(2\le q\le8\), with common \(d=(4(3q+1)+2)q\). The finite one-energy pair is checked for \(2\le q\le12\). |

On the full graphs of §9 the program constructs both adjacency lists, checks reachability and returns, implements the interval module argument and verifies the exterior distinctions. It also closes every pair under outside distinguishers for full orders at most 200. Such closure computes the smallest module containing the pair, since each distinguisher must join every containing module, and at termination every remaining outsider has uniform incidence. It checks both saddle systems, (9.4), the actual solutions of (9.5), the translated cycle covers and the exclusion of the projection law. A nonzero skew cofactor modulo 1009 proves the rational rank lower bound, while the common saddle law gives a null vector. Scaling failure follows from strict exterior margins and uniqueness, so no approximation of scaling factors is required.

For the single-arc test in Proposition 3.4a, with isolates, take values \(-1,1\) at the tail and head and zero elsewhere. Its divergence is \(2^{p-1}\phi_p(x)\) by the one rise, whereas a nonconstant field supported on an isolate has zero energy. For §6.1 the perturbed contact block is \(qI\) from §10 with the first diagonal increased by \(\eta=1/(100k^3q)\). Its equalizing weights are proportional to the reciprocal diagonals, by the binding equations. The program tests all exterior inequalities as well. For (7.5) it uses \(m=(q+1)^{p+1}\) so the root is integral, and evaluates the exponential identities before taking logarithms. At the finite one-energy pair, equality of the unoriented edges and of every signed degree difference certifies equality on **all** fields by \(2t_+=|t|+t\).

The recorded run with GNU time returned **exit 0**, **8.88 seconds wall time** and **32,776 KiB peak RSS**. Standard error was empty with warnings treated as errors. The output directory contained no bytecode cache or bytecode files.

The parameter ranges describe independent checks of the formulas. The proofs supply the unbounded quantifiers and the analytic limits. The intermediate real-exponent tower answer is a convergent expression with an explicit error bound and can be expensive in the graph order. The blindness statement at all exponents concerns limiting energies. Its recovery threshold refers to the specified family and observation model. The two certificates prove weighted CH on their respective classes. The unrestricted conjecture remains open.
