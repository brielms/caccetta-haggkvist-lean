# Directed cuts, return distances and the weighted girth problem

**Directed Algebraic and Topological Graph Theory · Pillar 42 · All integers \(q\ge2\)**

## Abstract

A directed cut remembers a potential. This excludes the shortest-path distance of every nontrivial strong \(q\)-free graph from the oriented cut cone, even after truncation at any radius greater than one. The least stretch of a tight interval is \(q\). Independent substitution can increase it, and on a cycle with two enlarged cells an integer hypermetric gives a strict, exactly computable gap between cut and squared-Euclidean stretch on the full vertex set.

We compute two different concurrent flow problems on tight intervals. The common dual price is forward displacement. The resulting reversal gap can exceed the cut distortion of the ordinary graph distance. We give composition formulas, a two-hit version of the feedback problem, and exact values on a prime nonnormal family. Directed hierarchies with the maximum triangle inequality have logarithmic expected stretch on the intervals, in contrast with the linear stretch of directed trees.

For weighted Caccetta–Häggkvist we use one cut metric per root and charge a vertex for entering it. The local geometric relaxation is exact, up through the entire quasimetric cone. The simultaneous flow condition strictly extends a common-measure return test. At positive equality every discount vanishes. Finally, two graphs can agree simultaneously in their labelled round trips, directed distance histogram, cut stretch, both flow and cut optima and both feedback numbers, yet have distinct game values.

The results below give conditional criteria and obstructions. They leave the unrestricted conjecture open. Exact programs for arbitrary inputs and closed formulas on particular families are distinguished throughout.

## 1. The obstruction and its polar

### 1.1 Conventions and inputs

All graphs are finite, simple and loopless. Write \(A_{xy}=[x\to y]\), \(O(x),I(x)\) for successors and predecessors, \(n=|V|\), \(g=q+1\), and \(D\) for a graph with no directed cycle of length below \(g\). Distances are finite on the strong graphs of order at least two used in the metric and routing problems. A child in a substitution may have infinite internal distances. We use the girth and distance facts of [Pillar 7, §§1, 4, 7](../astra_datg7_directed_ricci_curvature_and_magnitude_allq/report.md). In particular \(d_D\) has zero diagonal, satisfies directed triangles and
\[
 d_D(x,y)+d_D(y,x)\ge g\quad(x\ne y).
\]
Proper segments of a shortest cycle are geodesic. For \(I(n,d)\) the steps are \(1,\ldots,d\) modulo \(n\). At \(n=qd+1\) the distance of offset \(j\in[1,n-1]\) is \(\lceil j/d\rceil\), the girth is \(g\), and the diameter is \(q\).

Let \(\Delta\) be the probability simplex and \(M=I+qA\). We use the binary graph convention of [Pillar 19, §§1, 3–4](../astra_datg19_polyhedral_tropical_ehrhart_lorentzian_allq/report.md) and [Pillar 28, §1](../astra_datg28_directed_optimal_transport_sinkhorn_schrodinger_allq/report.md),
\[
 v_q(D)=\max_{w\in\Delta}\min_x(Mw)_x
       =\min_{p\in\Delta}\max_y(M^\top p)_y .
\]
Thus weighted CH means \(v_q(D)\le1\), equivalent by homogeneity to the stated inequality at every nonnegative input. Unit input gives \(n\ge q\delta^++1\). A dual law on a sink component extends by zero. A singleton sink suffices. For complete directed substitution \(G[H_i]\) we use [Pillar 15, §§1–2](../astra_datg15_operadic_substitution_and_grand_allq_unification/report.md). Freeness is componentwise and the reduced game matrix is \(\operatorname{diag}(v_q(H_i))+qA_G\). Positive row and column laws attaining one on a tight interval are uniform by regularity and invertibility of \(M\) modulo \(q\).

Write \(\mathrm{QMET}\) for nonnegative arrays with zero diagonal and directed triangles, allowing zeros between distinct points. Put \(\delta_S(x,y)=[x\in S,y\notin S]\) and \(\mathrm{DCUT}=\operatorname{cone}\{\delta_S\}\). A coordinate \((f(x)-f(y))_+\) splits into the cuts of its superlevel sets with weights the successive level differences. Conversely each cut uses one coordinate. We use the two-shore convention of [Charikar, Makarychev and Makarychev, §§2–4 and Appendix A](https://konstantin.makarychev.net/pdf/directedmetrics.pdf) and the oriented cuts of [Deza, Grishukhin and Deza](https://arxiv.org/abs/1201.1099). Ordered multiway cuts and arbitrary \(0,1\) quasimetrics generate different problems.

For a cone \(K\), stretch means the infimum of \(L\ge1\) admitting \(d\le f\le Ld,\ f\in K\). Denote cut stretch by \(c_1\). Write \(c_2\) for stretch in the rooted squared-Euclidean model
\[
 f(x,y)=\tfrac12\big(\|u_x-u_y\|^2+\|u_x-u_o\|^2-\|u_y-u_o\|^2\big),
\]
where squared distances including the auxiliary root satisfy the triangle inequalities. Binary cut coordinates with root zero realize all of \(\mathrm{DCUT}\) after square-root weighting. Both models have
\[
 f(x,y)=m(x,y)+P_x-P_y,\qquad m=(f+f^\top)/2.                    \tag{1}
\]
The symmetric part is of negative type, meaning \(z^\top m z\le0\) for \(\sum z=0\), by expanding squared distances. For cuts it also satisfies
\[
 \sum_{i<j}b_i b_j m(i,j)\le0\qquad(b\in\mathbb Z^V,\ \sum b_i=1). \tag{2}
\]
Indeed a symmetric cut contributes \(b(S)(1-b(S))\le0\) per unit weight. We use the term hypermetric for (2). A rooted version applies the same inequality before projection, including the root in the undirected cut representation.

### 1.2 Theorem 1. Cycle obstruction, truncation and exact prices

For a positive off-diagonal quasimetric \(d\), write \(\langle a,d\rangle=\sum_{x\ne y}a_{xy}d(x,y)\). Then
\[
 c_1(d)=\max_{\alpha,\beta\ge0}
 \left\{\langle\beta,d\rangle:
 \langle\alpha,d\rangle=1,\quad
 \langle\alpha-\beta,\delta_S\rangle\ge0\ \text{for all }S\right\}. \tag{3}
\]
For \(d_R=\min(d_D,R)\), \(R>0\), on every nontrivial strong graph above,
\[
 d_R\in\mathrm{DCUT}\ \Longleftrightarrow\ R\le1,\qquad
 c_1(d_R)=c_2(d_R)=\max(1,\min(R,q))\quad(0<R\le q).
\]
On diameter-\(q\) graphs the formula holds for every \(R\), including infinity. In general, for \(R\ge1\),
\[
 \max_{C}\frac1{|C|}\sum_{x\to y\in C}d_R(y,x)
 \ \le\ c_2(d_R)\ \le\ c_1(d_R)\ \le\ \min(R,\operatorname{diam}D). \tag{4}
\]
For every graph the remaining cut stretch curve \(c_1(d_R)\) is the upper envelope of a finite, explicitly determined set of ratios of piecewise linear functions of \(R\).

*Proof.* The primal minimizes \(L\) subject to \(d\le\sum s_S\delta_S\le Ld,\ s_S\ge0\). Taking \(L\) free gives (3) by finite LP duality. Feasibility follows from a sufficiently large constant off the diagonal, obtained by summing singleton cuts. The full polar is the system of cut tests in (3). Equations (1) and inequalities (2) give useful particular witnesses, with no assumption that hypermetrics exhaust this polar. For the curve, enumerate extreme rays of the fixed cone in (3) before normalization, by taking independent active rows of codimension one and retaining feasible signs. It is pointed, and every nonzero ray has \(\alpha\ne0\) by testing singleton cuts. Evaluate \(\langle\beta,d_R\rangle/\langle\alpha,d_R\rangle\) on these rays. This is also an exact finite formula at arbitrary real truncation radii. At \(R=0\) the zero array belongs to the cone.

Truncation preserves directed triangles by subadditivity. Summing (1) around a cycle equates the two orientations. Domination on reverse arcs and the upper bound on forward arcs give (4), with the upper witness again constant. Each reverse distance is at least \(q\). For \(R\le1\) the array is constant off the diagonal. These observations prove the assertions. At stretch \(q\) for the untruncated distance all arcs in a strong graph must have both approximating lengths exactly \(q\) and original reverse distance \(q\), since each belongs to a cycle. In particular \(P\) is constant. \(\square\)

There is a stronger obstruction to the proposed global CH hypothesis. Suppose \(d\) has (1), costs at most one on arcs and has pair sums at least \(g\). Then each arc has reverse cost at least \(q\), excluding **every** directed cycle. Conversely, on an acyclic graph take a topological numbering \(t\) with distinct integer values. The cut coordinate \(g(t(x)-t(y))_+\) works. A small positive constant off the diagonal can be added for strict positivity. Thus existence is equivalent to acyclicity, even if the cut cone is relaxed to potential skew alone. A sink proves weighted CH, with equality at a strictly positive input precisely for order one. Moreover, by [Pillar 22, Theorem 7.2](../astra_datg22_multicover_trace_hypergraphs_and_minimal_rigidity_allq/report.md) a globally smallest hypothetical failure has diameter \(q\). A universal proof from \(c_1=q\) alone would therefore already solve the problem.

## 2. Substitution and an integer obstruction beyond negative type

### 2.1 Theorem 2. An exact composition rule

Let \(G\) be strong of order at least two, \(V_i=V(H_i)\), \(r_i=|V_i|\), and \(\gamma_i=\min_{i\to j}(1+d_G(j,i))\). At truncation \(R>0\) the data for the product are
\[
 U_i=\min(d_{H_i},\gamma_i,R),\qquad U_{ij}=\min(d_G(i,j),R)\quad(i\ne j). \tag{5}
\]
This is the external shortcut rule of Pillar 7. All minima of arrays are entrywise. Use a permutation group \(\mathcal G_i\) preserving \(U_i\), for instance its full isometry group. List representatives \(S\) for its orbits on subsets. Store the following two arrays at each representative,
\[
 a_i^S(x)=\Pr[x\in \sigma S],\qquad
 B_i^S(x,y)=\Pr[x\in\sigma S,\ y\notin\sigma S],
\]
with uniform \(\sigma\in\mathcal G_i\). Include the empty and full sets.

Form a column for each tuple \((S_i)\), with diagonal blocks \(B_i^{S_i}\) and off-diagonal blocks \(a_i^{S_i}(1-a_j^{S_j})^\top\) where \(1\) denotes the all-ones vector. Write \(T\) for the matrix of flattened columns, omitting the two trivial tuples. For the flattened target \(U\) in (5), the exact tests are
\[
 U\in\mathrm{DCUT}\iff Ts=U\ (s\ge0)\text{ is feasible},\qquad
 c_1(U)^{-1}=\max\{t:tU\le Ts\le U,\ s\ge0\}.                    \tag{6}
\]
This works as well for other block-constant cross distances. For unrestricted children the tuple coefficients must be **joint** weights. Separate local decompositions need not extend. On independent children there are at most \(\prod_i(r_i+1)-2\) columns. Their entries for \(k_i=|S_i|\) are \(k_i(r_i-k_i)/(r_i(r_i-1))\) within a nonsingleton cell off the diagonal and \(k_i(r_j-k_j)/(r_i r_j)\) across cells.

*Proof.* Average any feasible cut solution over the independent product of the groups. The target and both inequalities are invariant. Within one cell this gives its two-point marginal, across two cells independence gives the product shown. Conversely expand each column by these same independent permutations. Scaling a noncontracting solution by its reciprocal stretch proves (6). The displayed special entries follow by sampling without replacement inside a cell. The argument applies also at each node of an iterated substitution, retaining the subset data at each interface. \(\square\)

In particular for nontrivial strong free products membership itself still has the sharp threshold \(R=1\). When the base has one vertex use the child alone. If a child need not be transitive, even the trivial group in (6) is valid. The worst-case formula is exponential.

### 2.2 An explicit transition for equal independent cells

Suppose the base has diameter \(q\) and each vertex lies on a \(g\)-cycle. Give every cell \(r\) independent points. For \(R\ge1\) put \(b=\min(R,g)\). Then
\[
                  c_1=c_2=\max\{\min(R,q),\,b(1-1/r)\}.             \tag{7}
\]
In particular an independent cell of size greater than \(g\) increases untruncated stretch although its internal capped metric is a constant cut metric.

*Proof.* Let \(\mu_i\) be uniform on cell \(i\). Apply negative type to \(\mu_i-\mu_j\). The mean symmetric distance between cells is at least the mean of the two within-cell expectations, hence at least \(b(1-1/r)\). Around any base cycle (1) cancels the differences of average potentials. The sum of forward means therefore equals the sum of symmetric means, giving the second lower bound. The first is (4). For the upper bound choose one uniform point independently per cell as a single directed cut of total weight \(br\). Its expected distances are \(b\) within and \(b(1-1/r)\) across. Increase the latter to the displayed maximum by adding cuts of whole cells. The target across cells is at most \(\min(R,q)\), and the smallest distance there is one. For \(r=1\) the vacuous first cut can be discarded. \(\square\)

This distinguishes two kinds of separation already on the input arrays. The untruncated interval has constant round trips \(g\) off the diagonal, so its symmetric part is a sum of symmetric cuts. No symmetric negative-type or hypermetric test detects the violation of (1). In contrast, for the uniform independent enlargement of \(C_g\) the symmetric cross distance is \(g/2\), and the within-cell distance is \(g\). For \(r>2\), the two-cell negative-type test just used fails already on this input, since \(g/2<g(1-1/r)\).

### 2.3 A strict gap on the full vertex set

An integer hypermetric on two consecutive cells separates the two distortion optima even though both cones satisfy the same cycle identity.

**Theorem 3.** Put
\[
 h=4q+3,\qquad a=6q+5,\qquad b=3q+2.
\]
Replace consecutive vertices \(0,1\) of \(C_h\) by independent sets \(A,B\) of sizes \(a,b\), with all permissible cross arcs. Leave vertices \(2,\ldots,h-1\) single. The resulting strong graph has girth \(h\), and its full shortest-path distance satisfies
\[
 c_2(d_D)=h-1,\qquad c_1(d_D)=h-1+\frac1{a(h+1)}.
\]

*Proof.* Between distinct phases the distance is the positive forward offset. Between distinct points in a single phase it is \(h\). Every arc belongs to an \(h\)-cycle, giving the common lower bound \(h-1\) by cancellation of the skew.

**Squared-Euclidean realization.** Take regular simplices on \(A\) and \(B\) with squared edge length \(h\) and squared radii
\[
 r=\frac{h(a-1)}{2a},\qquad t=\frac{h(b-1)}{2b}.
\]
Use mutually orthogonal centered spans. Place the center of \(A\) at the origin and the center of \(B\) in a fresh direction at squared distance
\[
 s=h-1-r-t=\frac{q+1}{2ab}>0.
\]
Set \(u=h-1-r\). In another orthogonal space give the singletons, starting at phase \(2\), alternating squared norms \(r,u,r,u,\ldots\), changing the last squared norm to \(u\). The final two thus both have squared norm \(u\). Their inner product is \(u-(h-1)/2\), and all other distinct singleton inner products vanish. This Gram matrix is positive definite since \(|u-(h-1)/2|<u\).

Squared distances between neighbors are \(h-1\), including the last two and the closing pair. Every squared distance between distinct points lies in \([h-2,h]\), since \(r+u=h-1\) and \(h-2<2u<2r<h\). These lengths satisfy the triangles and lie between \(d_D\) and \((h-1)d_D\). The points are affinely independent by the independent center offset and the positive definite singleton Gram matrix. Take a root equidistant from them at their circumcenter, adding a perpendicular component to ensure the triangles through the root. Scaling all coordinates by \(\sqrt{2}\) implements the normalization with the factor \(1/2\) in the directed SDP formula.

**Integral obstruction.** Write \(m=(f+f^\top)/2\) for a cut approximation \(d_D\le f\le c d_D\). For any \(A\to B\) arc, the sum of reverse lengths on an \(h\)-cycle through it is at most \(hc\) by potential cancellation. All the other reverse lengths are at least \(h-1\). Thus
\[
 m(x,y)\le\frac{(h+1)c-(h-1)^2}{2}\qquad(x\in A,\ y\in B).
\]
Use hypermetric coefficients \(1\) on \(A\), \(-2\) on \(B\) and zero elsewhere. Their sum is \(a-2b=1\). Since within-group lengths are at least \(h\), the mean cross distance is at least
\[
 X=\frac{h\left(\binom a2+4\binom b2\right)}{2ab}
 =h-1+\frac1{2a}.
\]
Combining the bounds yields the claimed cut lower bound.

**A matching system of cuts.** Write \(e=1/[2a(h+1)]\), \(M=h-1+e\) and \(c=h-1+2e\). We first specify symmetric cuts for \(m\), with one stated weight paid in either direction when separated. Distribute total weight \(bh/2\) equally on all triples consisting of two members of \(A\) and one of \(B\). Distribute weight \(h\) equally on the singletons of \(A\). The total weights of sets containing a given point in \(A,B\) are respectively
\[
 R_0=h/2+h/(2a),\qquad R_1=h/2.
\]
For two distinct points in \(A\) the common weight is \((bh/2)\,2/[a(a-1)]\), for two in \(B\) it is zero and across the two groups it is \((bh/2)\,2/(ab)\). Subtracting twice each common weight from the sum of the membership weights gives within-group distance \(h\) and cross distance \(X\).

Prescribe the singleton phase membership weights by
\[
 R_2=M-R_1,\qquad R_{h-1}=M-R_0,\qquad
 R_i=(h+1)/2\quad(3\le i\le h-2).
\]
Give each pair \(\{i,i+1\}\) for \(2\le i\le h-2\) weight \((R_i+R_{i+1}-M)/2\), then fill the remaining membership weight by individual singleton cuts. Pair weights lie in \([0,1]\), so each singleton phase has residual weight at least \(h/2-7/2\ge2\). All neighboring distances except \(AB\) are now \(M\).

For a point in phase \(i\) prescribe the potential
\[
 P_0=-(h-1)e,\qquad P_1=0,\qquad P_i=-(i-1)e\quad(i\ge2).
\]
For each vertex \(x\) replace its symmetric singleton weight \(w\) by weights \(w+P_i,w-P_i\) on the singleton and its complement. They are nonnegative, using \(w=h/a\) on \(A\) and \(P_1=0\) on \(B\). This adds \(P_i-P_j\) in direction \(i\to j\). Since \(X=h-1+(h+1)e\), all forward arcs now have length \(c\) and all reverse arcs have length at least \(h-1\). Within-group distances remain \(h\). For nonneighboring phases the symmetric length is \(R_i+R_j\), at least \(h-3/2\) except for the pair \(2,h-1\). That pair has length \(h-2-h/(2a)+2e\) and both offsets are at most \(h-3\). As \(|P_i-P_j|<1/(2a)\), all directed distances dominate \(d_D\). The upper bound \(c d_D\) follows along shortest paths from the arc lengths. This proves both optima. \(\square\)

**The separating inequality is a facet.** More generally take \(a=2b+1,\ b\ge2\), the same coefficients \(1,-2\) on \(A,B\), and any number of zero coefficients. We prove that (2) cuts out a facet relative to the span of the oriented cut cone. Let \(\beta\) denote this coefficient vector. A tight shore has \(\beta(S)\in\{0,1\}\), and so does its complement.

On generators any linear functional can be written
\[
                   \sum_{i<j}w_{ij}|s_i-s_j|+\sum_i u_i s_i,\qquad
                 s=\mathbf1_S,\quad \sum_i u_i=0,
\]
by splitting the two orientations into sum and difference. Suppose it vanishes on the tight shores. Comparing complements gives \(u(S)=0\) there. Singletons in \(A\) and the zero set, then triples with two positives and one negative, force \(u=0\). Extend \(w\) symmetrically and write \(d_i=\sum_{j\ne i}w_{ij}\). Tightness says \(\sum_{i\in S}d_i=2\sum_{i<j\in S}w_{ij}\). Thus \(d_i=0\) off \(B\). Tight pairs containing a zero and either another zero or a positive have weight zero. Adding a zero to a tight triple now kills its edge to the negative also.

For \(k\in B\) and distinct \(i,j,l\in A\), subtract the equation on \(\{k,i,j\}\) from that on \(\{k,i,j,l\}\). This gives \(w_{kl}+w_{il}+w_{jl}=0\). Varying \(i,j\) makes each positive column constant on other positives, and symmetry makes the common value \(c\) independent of the column. Thus \(w_{kl}=-2c\), and the triple equation gives \(d_k=-6c\). Two negatives with four positives form a tight shore, forcing the edge between those negatives to have weight \(4c\). We have obtained exactly \(w_{ij}=c\beta_i\beta_j\). Since the inequality is strict on a negative singleton, the annihilator of the tight generators on the span is one-dimensional, as claimed.

There is a third sharp value here. For distributions of dominating **symmetric ultrametrics** the optimum expected stretch is \(h-1/a\). In any sample the relation “distance below \(h\)” is an equivalence, and the points of \(A\) have distinct classes. At most one member of \(A\) can share a given \(B\)-point's class, and even that distance is at least \(h-1\) by symmetry. Average over \(A\). Conversely inject the points in each phase uniformly into \(a\) colors, independently across phases. Give distinct points of equal color distance \(h-1\), others \(h\). This dominates and gives mean \(h-1/a\) on arcs. The triangle inequality propagates the upper bound to all pairs.

## 3. Flow, cuts and composition

### 3.1 Which relaxation?

Use positive arc capacities \(c\) and nonnegative demands \(R_{xy}\), with zero diagonal and at least one positive entry, on a strong graph. Capacities default to one. Let \(\lambda\) be the largest common rate at which \(\lambda R_{xy}\) units can be routed along directed paths simultaneously. Let \(\phi\) be the minimum outgoing capacity divided by outgoing demand on a cut with positive denominator. The gap is \(\phi/\lambda\). Then
\[
 \lambda=\min_{\rho\in\mathrm{QMET}}\frac{\langle c,\rho\rangle}{\langle R,\rho\rangle},
 \qquad
 \phi=\min_{\rho\in\mathrm{DCUT}}\frac{\langle c,\rho\rangle}{\langle R,\rho\rangle}.
                                                                    \tag{8}
\]
All ratios discard zero denominators. For the first identity assign nonnegative LP prices to capacities and to the lower bounds on delivered amounts. Each demand price is bounded by the sum of arc prices on every corresponding simple path, and its demand-weighted total must be at least one. Thus the best demand prices at fixed arc prices are shortest-path lengths. Replacing arc prices by these distances cannot increase the objective. Conversely every quasimetric gives valid path bounds by triangles. Strong duality proves the identity. For the second, sum the integral cut inequalities with the decomposition weights. This proof concerns **bipartite** directed sparsity. Removing arbitrary arcs and charging every disconnected pair is a different integral problem.

If \(\rho\) minimizes the first ratio, sandwiching it by a cut metric proves \(\phi/\lambda\le c_1(\rho)\) whenever the latter is finite, with the same sandwich definition allowing zeros. Using the unpriced graph distance here requires a separate optimality proof. Conversely for any strictly positive \(d\), an optimizer in (3) supplies capacities and demands on the complete pair set whose cut ratios are at least one and whose quasimetric ratio at \(d\) is \(1/c_1(d)\). These capacities may vanish. This is the fixed-array form of the cone duality in the cited paper of Charikar, Makarychev and Makarychev.

### 3.2 Theorem 4. Exact gap under substitution

For a product with a strong base of order at least two, here are finite interface formulas for both halves of the gap. They allow arbitrary capacities, demands and internal structure. Partition both arrays into blocks \(c_{ij},R_{ij}\) on \(V_i\times V_j\), extending capacities by zero. Let \(s_i\) range over the binary columns on \(V_i\). Then
\[
 \phi=\min_{(s_i)}\frac{\sum_{ij}s_i^\top c_{ij}(1-s_j)}
                            {\sum_{ij}s_i^\top R_{ij}(1-s_j)}.       \tag{9}
\]
For \(\lambda\), use off-diagonal nonnegative price matrices \(X_{ij}\) between different cells. Put \(X_{ii}=Y_i\). For each cell keep its internal quasimetric \(Y_i\), constrained by the following interface bounds for \(x,y\in V_i\),
\[
 \begin{split}
 L_i(x,y)&=\max_{z\notin V_i}\{0,X(x,z)-X(y,z),X(z,y)-X(z,x)\},\\
 H_i(x,y)&=\min_{z\notin V_i}\big(X(x,z)+X(z,y)\big).
 \end{split}
\]
Here \(X\) denotes the assembled array. Require all triangles involving three distinct cells on the off-diagonal matrices. For fixed \(X_{ij}, i\ne j\), set
\[
 F_i(t;X)=\min_{Y_i\in\mathrm{QMET},\,L_i\le Y_i\le H_i}
              \langle c_{ii}-tR_{ii},Y_i\rangle .
\]
Exclude interfaces with an infeasible child. The exact rate is the largest \(t\ge0\) for which
\[
 \min_X\left[\sum_{i\ne j}\langle c_{ij}-tR_{ij},X_{ij}\rangle+
                 \sum_i F_i(t;X)\right]\ge0.                        \tag{10}
\]
Normalize the sum of the cross-cell entries to one. Thus (9) divided by (10)'s threshold gives the exact gap. The threshold can equivalently be evaluated in one LP by using the displayed linear triangle bounds and normalizing total demand cost to one in (8).

For unit capacities and either \(R=A^\top\) or \(R=J-I\), store at each child the attainable triples
\[
 (k_i,o_i,b_i)=(|S_i|,|\partial^+_{H_i} S_i|,|\partial^-_{H_i} S_i|).
\]
The boundaries here count arcs. In (9) the numerator becomes \(\sum o_i+\sum_{i\to j}k_i(r_j-k_j)\). The reversal denominator is \(\sum b_i+\sum_{i\to j}(r_i-k_i)k_j\), the all-pairs one \(k(n-k)\), \(k=\sum k_i\).

If the data are invariant under independent transitive groups within the cells, let \(C_{ij},D_{ij}\) be the sums of the capacity and demand blocks for \(i\ne j\). Then (10) reduces to
\[
 \min_{X\in\mathrm{QMET}(G),\ \sum_{i\ne j}X_{ij}=1}
 \left[\sum_{i\ne j}(C_{ij}-tD_{ij})X_{ij}
       +\sum_i h_i(X) f_i(t)\right]\ge0,                            \tag{11}
\]
where \(X\) is now on base **vertices**, \(h_i=\min_{j\ne i}(X_{ij}+X_{ji})\), and \(f_i\) is the internal minimum with \(0\le Y_i\le1\). In particular every \(f_i(t)\le0\). For independent children \(f_i(t)=-t\sum R_{ii}\) when the sum refers to all entries of that block.

*Proof.* A shore restricts independently to the children, proving (9). A triangle meeting two cells has its internal side either on the left, giving \(H_i\), or on the right, giving one of the two differences in \(L_i\). These exhaust the coupling conditions. If all cross entries vanish then every internal entry vanishes through another cell. Homogeneity now permits the normalization, and the upper bounds make the feasible set compact. For fixed cross prices the internal minimizations separate, proving (10) by (8). Group averaging preserves the linear objective, triangles and normalization. Transitivity makes every cross block constant, so the lower bounds vanish and the upper bounds are \(h_i\). Scaling proves (11), including \(h_i=0\). The constant internal array one off the diagonal attains the independent-child formula. \(\square\)

**Closed cycle evaluation.** For independent cells of arbitrary sizes on \(C_m\), \(m>q\), put
\[
 c_i=r_i r_{i+1},\quad c_*=\min c_i,\quad C=\sum c_i,\quad
 W=\sum_{i<j}r_i r_j,\quad Z=\sum_i r_i(r_i-1).
\]
Then
\[
 \lambda_{\rm rev}=\frac{c_*}{C-c_*},\quad
 \phi_{\rm rev}=\frac{c_*}{\max c_i},\quad
 \lambda_{\rm all}=\frac{c_*}{W+Z},\quad
 \phi_{\rm all}=\min_{0<k<n}\frac{\sum_i k_i(r_{i+1}-k_{i+1})}{k(n-k)},   \tag{12}
\]
where \(0\le k_i\le r_i\) are integers summing to \(k\) in the last minimum. The latter is a finite scalar computation even for unbounded cell sizes. For example, fixing \(k_0\), start at cost zero with subtotal \(k_0\) and last entry \(k_0\). Appending \(v\) to \(u\) adds \(u(r_{i+1}-v)\) and increases the subtotal by \(v\). Keep the least cost for each subtotal and last entry, then add the closing term. This computes the exact all-pairs gap without subset enumeration.

Indeed the unit-rate reversal load forced on bundle \(i\) is \(C-c_i\). An unordered cross-cell pair in both directions forces one crossing of every bundle, and each ordered internal demand forces one full lap. Divergence at a cut, or simply projection to the ring, gives the lower loads. Route along those intervals and choose every intermediate point independently uniformly. Summed over endpoints each bundle load is uniform on its arcs, proving the flow formulas. For a reversal cut set \(\alpha_i=k_i/r_i\). The unweighted cyclic sums of \(\alpha_i(1-\alpha_{i+1})\) and \((1-\alpha_i)\alpha_{i+1}\) coincide by telescoping. Multiply by the extreme bundle sizes for the lower ratio and take a block interval entering at a largest and leaving at a smallest bundle for equality. In the constant case use any proper block interval. The last formula follows from (9).

**A cyclic child changes the answer.** Enlarge just phase zero of \(C_m\) to \(C_m\) itself. Now \(n=2m-1\), \(C=3m-2\), \(W=m(m-1)+\binom{m-1}2\). The two rates are \(1/(C-1)\) and \(1/W\), and the cuts are \(1/m\) and \(1/((m-2)(m+1))\), respectively. The external lower loads are unchanged, while internal routing costs \(m-1\) and \(m(m-1)/2\) per internal arc at unit rate, both affordable. Internal cuts add equally to the two reversal boundaries. For all pairs, a shore with one exit cannot split the child, since then there is an internal exit as well as a cross exit by strength of the cross graph. Hence it is a block interval ending at a unit bundle. The smaller cardinality is at most \(m-2\), since the only division into sizes \(m-1,m\) by whole blocks separates the child from all the singletons, with \(m\) exits in either direction. The interval \(1,\ldots,m-2\) attains the asserted ratio. Two or more exits cost at least \(2/[m(m-1)]\), which is larger. Thus a balanced cardinality alone does not determine the optimizing cut.

## 4. Exact circulant flows and feedback

### 4.1 Theorem 5. Two optima with the same prices

On \(I(qd+1,d)\), write \(n=qd+1\), \(B=d(d+1)/2\) and \(H=\lfloor n^2/4\rfloor\). Then

| Unit demands | Concurrent rate \(\lambda\) | Cut \(\phi\) | Gap |
|---|---:|---:|---:|
| Reversal | \(B/(nd-B)\) | \(1\) | \((nd-B)/B\) |
| All ordered distinct pairs | \(2B/[n(n-1)]\) | \(B/H\) | \(n(n-1)/(2H)\) |

More generally demand one unit from each start for each offset \(kd+t\), \(1\le t\le d,\ k\in K\ne\varnothing\), where \(K\subseteq\{0,\ldots,q-1\}\). The rate is
\[
                 \frac{B}{\sum_{k\in K}(kd^2+B)}.                   \tag{13}
\]

*Proof.* Price a step by its positive displacement. The induced distance is forward offset since no walk can advance less, and unit steps suffice. This proves the upper bound. Route \(kd+t\) by step \(t\) and \(k\) advances of size \(d\). Split each advance into \(j,d-j\) with \(j\) uniform on \(0,\ldots,d\), omitting zeros. Each positive step type occurs in expectation \(2/(d+1)\) times per split. Translating all starts gives unit-rate load \(1+2kd/(d+1)\) on every arc per block. This matches the price. Reversal uses just \(k=q-1\), and all pairs use every block. Balance gives the reversal cut.

For clarity we give the extremal shore argument for all pairs. On the regular \(n\)-gon, the kernel of being at cyclic distance at most \(d\) is nonincreasing in chord length. Its sum over ordered pairs of a shore of size \(k\) equals \(k\) plus twice its internal arc count, since \(2d<n\). Fix a generic pole on the circle with distinct vertex distances. Reflect by \(i\mapsto a-i\), moving a lone occupied point of each exchanged pair to the side of the pole. For two points on that side their mutual distance is at most the distance to each other's reflection. Thus the two-by-two contribution cannot decrease by sorting both occupancies in the same direction. Fixed points and within-pair contributions are unchanged. If a nearer unoccupied and farther occupied point exist, choose the reflection interchanging them. The sum of occupied distance ranks strictly decreases. At termination the nearest \(k\) form an interval. This is the one-set polarization used also in [Pillar 11, §7](../astra_datg11_directed_flag_algebras_limits_and_digraphons_allq/report.md).

By balance take \(k\le n/2\). The least boundary is \(kd-\binom k2\) for \(k\le d\) and \(B\) for \(k\ge d\), by counting exits of the interval. In the first range the ratio \((2d+1-k)/(2(n-k))\) is nonincreasing because \(n\ge2d+1\). In the second it is minimized at \(\lfloor n/2\rfloor\). This proves the table. \(\square\)

For \(d>1\) the reversal gap exceeds \(q\) by \((q-1)(d-1)/(d+1)\). In fact the priced forward-offset metric has stretch \(n-1\) by (4) on the unit-step cycle. Even when a graph metric has constant round-trip distance, its priced dual geometry matters.

### 4.2 Cycle packing and two-hit removal

For capacities interpreted as deletion costs, let \(\tau\) be minimum feedback arc cost, and \(\tau^*\) the minimum of \(\sum c_e z_e\) over \(z\ge0,\ z(C)\ge1\) on all directed cycles. Its LP dual packs directed cycles under the edge capacities. With unit costs, writing \(m_E=|E|\),
\[
 \frac{m_E\lambda_{\rm rev}}{1+\lambda_{\rm rev}}
 \le \tau^*\le \min(\tau,m_E/g).                                   \tag{14}
\]
Close each simple return path by its marked arc, then divide the resulting packing by \(1+\lambda_{\rm rev}\). This proves the lower bound. The vector \(1/g\) proves the last upper bound. At equality with \(m_E/g\) an optimal packing saturates every edge and uses only \(g\)-cycles, and conversely. Such a packing gives rate \(1/(g-1)\) by using each cycle for every marked arc on it and dividing by \(g-1\). Conversely this rate forces equality by (14). In particular the graph must be balanced. These statements are fractional LP duality. They do not assume an integral min–max theorem for arbitrary digraphs.

On the interval, (14) gives \(B\), and deleting the wrapping arcs costs \(B\), so \(\tau^*=\tau=B\). The integral seam was obtained in [Pillar 10, §2](../astra_datg10_directed_quantum_walks_and_nonhermitian_topology_allq/report.md). The fractional witness is also explicit, \(z_e=t/n\) on steps \(t\).

Both feedback numbers satisfy a simple composition law for unit costs,
\[
 \tau^{(\ast)}(G[H_i])=\sum_i\tau^{(\ast)}(H_i)
               +\tau^{(\ast)}(G;\ c_{ij}=r_i r_j).                  \tag{15}
\]
For the fractional lower bound restrict to the children and to a random transversal, choosing one vertex independently uniformly in each cell. The expected cross price is feasible on the base and its weighted cost is the total cross cost. For the integral lower bound each realization gives an integral feasible base deletion, whose expected weighted cost is that same cross count. For the reverse inequalities lift the base price or deletion uniformly on each bundle. A cycle meeting several cells projects to a positive closed walk and contains a base cycle after compression. Add the internal solutions.

**A strict integrality gap at every cutoff.** Take \(t\ge3\) private arcs \(x_i\to y_i\). For \(i\ne j\) give \(y_i\to x_j\) its own path of \(q+1\) arcs, with all interiors disjoint. This strong graph has girth \(2(q+2)\). Then
\[
                \tau^*=t/2,\qquad \tau=t-1,\qquad \nu=\lfloor t/2\rfloor ,
\]
where \(\nu\) is maximum edge-disjoint cycle count. Half on each private arc covers all cycles. Packing each two-index cycle with mass \(1/(t-1)\) matches it. If \(k\) private arcs survive, at least one link must be hit per surviving unordered pair, costing at least \(t-k+\binom k2\ge t-1\). Deleting all but one private arc suffices. A disjoint packing uses at least two private arcs per cycle, and pairing attains the bound. The graph itself satisfies weighted CH by averaging \(x_i\) and the \(q\) interior vertices of one link from \(y_i\). Their singleton successor sets are disjoint.

**Reversal multicut.** Require disconnection of every original reverse pair, even if its forward arc is removed. This is exactly hitting every cycle twice. In fact a simple return path and its marked arc form a cycle, so the fractional constraints are \(z(C\setminus\{e\})\ge1\) for every \(e\in C\). Denote the two minima by \(\mu,\mu^*\). On the interval
\[
                \mu^*=\frac{nB}{n-d},\qquad B+d\le\mu\le2B.          \tag{16}
\]
Steps priced \(t/(n-d)\) cover every return. To pack paths use only the marked step \(d\). Split the offset \(n-d=(d+1)+(q-2)d\) into \(j,d+1-j\) for \(j\) uniform on \(1,\ldots,d\), and split the remaining advances as in (13). The expected count of each step is \(2/d+2(q-2)/(d+1)=(n-d)/B\). Translate and scale by \(B/(n-d)\) to match the price.

Two seams \(d\) apart have disjoint wrapping arc sets and suffice. For the lower bound no retained walk can advance \(n-d\) or more, since the first such prefix would advance between \(n-d\) and \(n-1\), a forbidden return. Let \(h_i\) be the greatest remaining advancement ending at \(i\). Then \(0\le h_i\le n-d-1\) and \(h_{i+t}-h_i\ge t\) on retained steps. If \(f_t\) steps of type \(t\) were removed, summing around the ring gives \(0\ge(n-f_t)t-f_t(n-d-1)\), so \(f_t>t\). Summation proves (16), exact integrally in particular for \(d=1\).

## 5. A prime calculation and two feedback certificates for CH

A module is a set whose members have identical incoming and outgoing relations to every outside vertex. A graph is prime if no proper module has size at least two. Nonnormality here refers to the adjacency matrix.

### 5.1 The chorded cycle

For \(n\ge q+2\), add just \(0\to2\) to \(C_n\), obtaining \(D_n\). Put \(L=n-2,\ H=\lfloor n^2/4\rfloor,\ K=L+2/n\). This graph is strong of girth \(n-1\), prime and nonnormal. Its exact data are
\[
\begin{array}{c|ccc}
 &\lambda&\phi&\phi/\lambda\\ \hline
 \mathrm{rev}&1/n&1/2&n/2\\
 \mathrm{all}&2/[n(n-1)]&1/H&n(n-1)/(2H)
\end{array}
\quad
 c_1=c_2=K,\qquad \tau^*=\tau=1.                                   \tag{17}
\]
The game value is
\[
 v_q(D_n)=\left(\frac{n-1}{q+1}
          +\frac{1-(-1/q)^{n-1}}{(q+1)^2}\right)^{-1}<1 .           \tag{18}
\]

*Proof.* Any module of size at least two containing zero forces its predecessor and then all predecessors through vertex one, by their unique exits. Otherwise its largest member \(k\ge2\) forces \(1,\ldots,k\). The outside vertex zero forces \(k\le2\), and vertex three distinguishes \(1,2\). Unequal degrees at zero give unequal diagonals of \(AA^\top,A^\top A\).

The sole wrapping arc is a feedback set. It must carry all decreasing ordered pairs, by the increasing order after deletion. For reversal their number is \(n\), for all pairs it is \(n(n-1)/2\). Route on the original cycle. Every arc gets \(n-1\) ordinary reversals and the extra return adds at most one. All-pairs load is constant. Cut imbalance in either direction is at most one by the single added arc. Every proper nonempty shore has an exit, so reversal sparsity is at least \(1/2\), attained on \(\{2\}\). A half-sized interval missing zero attains the all-pairs lower bound.

The average reverse length on the original cycle is \(K\), since the reverse of each of its first two arcs costs \(n-1\), and the other \(n-2\) reverses cost \(n-2\). For an upper certificate put \(a_0=0,\ a_i=1-i/n\) for \(i>0\). Give singleton \(i\) weight \(a_i\) and its complement weight \(K-a_{i-1}\), cyclically. The resulting length off the diagonal is \(K+a_i-a_{j-1}\). All original arcs get \(K\), the chord gets \(K-a_1\ge1\), and reverse original arcs have their exact distances by substitution. All remaining lengths exceed \(L-1\). A remaining pair of distance \(L\) must have offset \(n-2\) avoiding the shortcut, hence start at \(1,2,3\), where \(a_i-a_{i-3}\ge0\). This proves domination, and the arc prices imply the upper stretch along paths.

Row zero dominates row one coordinatewise, hence can be removed by the minimizer. Column two dominates column one and the maximizer can discard column one. In rows \(1,\ldots,n-1\) and columns \(2,\ldots,n-1,0\) the remaining matrix is \(qI\) with subdiagonal ones. Its inverse on \(\mathbf1\) has entries \(x_i=(1-(-1/q)^i)/(q+1)\) for \(1\le i<n\), and the transpose solution is the reversed list. Normalize both by \(\sum x_i\) to obtain (18). \(\square\)

### 5.2 A score bound from an order

For a probability \(w\), let \(\tau_w\) be minimum feedback cost with arc price \(w_xw_y\) and put \(s(w)=\min_x(Mw)_x\). Then
\[
                 s(w)^2\le \sum_x w_x^2+2q^2\tau_w .                \tag{19}
\]
In particular it suffices to bound the right side by one on maximizing inputs. A graph-wide version is to cover the simplex by regions on each of which some order has backward weight at most \((1-\sum w_x^2)/(2q^2)\). This stronger sufficient test can fail even on a cycle.

*Proof.* A least-cost deletion admits a topological order, and the backward arcs of any order are a feedback set. Choose a minimizing order and replace each \(x\) by \(I(qk_x+1,k_x)\) with \(k_x=\lfloor Nw_x/q\rfloor\), allowing singletons. The minimum outdegree \(\delta_N\) is at least \(Ns(w)/q-O(1)\). Order by whole blocks, using the linear seam internally. The backward arc count is \(N^2(\tau_w+\sum w_x^2/(2q^2))+O(N)\). In any order the last \(\delta_N\) vertices contribute at least \(1+\cdots+\delta_N\) backward arcs. Divide by \(N^2\) and pass to the limit. For the warning, at uniform input on \(C_g\) the right side is \(1/g+2q^2/g^2>1\) for \(q>1\). \(\square\)

**A direct structural test.** Fix \(z\) in a strong graph and let \(L_i=\{x:d_D(x,z)=i\}\). Suppose for every \(1\le i\le q\) the induced graph on \(\bigcup_{j\ge i}L_j\) has a sink. This holds in particular if deleting \(z\) breaks every cycle, hence when \(\tau=1\). Weighted CH holds, and equality at a strictly positive input occurs exactly on \(C_g\) with constant input.

Indeed the suffixes are nonempty by the reverse distance of an exit of \(z\). A chosen sink \(u_i\) belongs to \(L_i\) and has all its exits in \(L_{i-1}\) by the distance inequality and strength. The exits of \(z\) are in levels at least \(q\). These \(g\) rows therefore have pairwise disjoint open successor sets. Their uniform law is feasible, strictly so in each unchosen column. A positive equality forces \(n=g\). A shortest cycle then spans the graph and every additional arc would give a shorter cycle. The equal row equations on that cycle have the unique normalized constant solution. For \(D_{q+2}\) this test works while the uniform law on all vertices overcharges column two.

## 6. Trees, maximum triangles and expansion

### 6.1 Theorem 6. Expected stretch on the interval

A stochastic embedding here is a distribution of arrays dominating \(d_D\) **in each sample**. Its cost is the maximum pointwise ratio of the mean to \(d_D\). For shortest-path distances the maximum may be taken on arcs, by triangles. A directed tree has two nonnegative lengths per undirected edge, read along the unique path, with Steiner vertices allowed. A one-way arborescence with unreachable reverse paths cannot give finite distortion on two distinct terminals. A quasi-ultrametric \(U\) has zero diagonal and satisfies
\[
                 U(x,z)\le\max\{U(x,y),U(y,z)\}.
\]
It can be asymmetric. Its strict sublevel relations are transitive. For symmetric ultrametrics these relations are partitions.

On \(I(qd+1,d)\) the optimal expected tree stretch and symmetric ultrametric stretch are both \(q\), as is deterministic rooted squared-Euclidean stretch. For the asymmetric maximum triangle let \(T\) denote optimal expected stretch. Define \(F(0)=0\) and \(F(m)=\sum_{j=1}^m(1+\lfloor\log_2 j\rfloor)\). Then
\[
 \frac{q+F(q)}{q+1}\ \le\ T\ \le\
 \min\left(q,1+\frac{d(q+F(q))}{qd+1}\right),\qquad
 T(C_g)=\frac{q+F(q)}{q+1}.                                       \tag{20}
\]
In particular \(T=\log_2 q+O(1)\) uniformly in \(d\).

*Proof.* Each tree edge contributes two oriented cuts. The mean is still in the closed cut cone, so (4) applies. A symmetric constant \(q\) is a star and an ultrametric. For symmetric arrays alone, reverse domination already gives the lower bound on each arc.

On a line of \(m\) arcs require that every consecutive \(k\)-window contain a weight at least \(k\). The minimum total is
\[
 F(m)=m+\min_{a+b=m-1}(F(a)+F(b)).
\]
Split at a maximum for necessity and insert weight \(m\) between optimal halves for sufficiency. The stated sum solves the recurrence by induction. Its increments are nondecreasing, so optimal halves can be chosen to differ by at most one, and the increments at indices \(2j,2j+1\) equal one plus the increment at \(j\). On \(C_g\) the same constraints hold on every proper interval by domination and maximum triangles. Removing a maximum of at least \(q\) leaves a line of length \(q\). Conversely place weight \(q\) at that arc and use the optimal line on the rest. The maximum on the forward path defines a dominating quasi-ultrametric, since a concatenation contains the forward path. Random rotation balances the arc loads. A shortest \(g\)-cycle in the interval has the same induced distances, giving the lower bound there.

For an upper bound mark positions \(0,d,\ldots,qd\) on the unit-step cycle, indexing arcs by tails. Put weight one on every arc, adding the above optimal ring weights to the marks in order. An interval of \(j\le qd\) unit arcs contains at least \(\lfloor j/d\rfloor\) consecutive marks since the gaps are at most \(d\). Thus its maximum is at least \(\lceil j/d\rceil\), using just \(q\) marks if necessary. Rotate uniformly. On an arc of step at most \(d\) each mark occurs with probability at most \(d/n\), so the maximum is bounded in expectation by one plus \(d/n\) times the total extra weight. This proves (20). \(\square\)

**An exact finite formula when the bounds differ.** Put \(D_0=\operatorname{diam}D\). List integer profiles \(b:E\to\{1,\ldots,D_0\}\) such that reachability using \(b<r\) implies \(d_D<r\) for each integer \(1\le r\le D_0+1\). Then
\[
                     T=\max_{\pi\in\Delta(E)}\min_b \sum_e\pi_e b_e .\tag{21}
\]
Flooring and capping the arc values of a dominating sample preserves the reachability test by integral graph distances. Conversely the least bottleneck over all paths gives a dominating quasi-ultrametric with arc values at most the profile. Finite minimax now proves (21). Averaging the maximizing law over rotations leaves only \(d\) step masses on the interval. This is an evaluation by a finite game, with no claim of polynomial size.


There is a companion finite LP for the expected tree optimum. Enumerate unrooted tree shapes with labelled terminals, allowing them at internal vertices, and with unlabelled vertices of degree at least three. There are at most \(n-2\) such additional vertices, by the degree sum. Prune unlabelled leaves and suppress unlabelled degree-two vertices by adding lengths in each direction to get this list. Write \(Q_T\) for the ordered terminal-path incidence matrix on the two directions of each edge. With one mass \(\theta_T\) and a vector \(z_T\) of mass-weighted lengths per shape, the exact answer minimizes \(L\) under
\[
 \theta_T,z_T\ge0,\qquad \sum_T\theta_T=1,\qquad
 Q_Tz_T\ge\theta_T d_D,\qquad
 \sum_T (Q_Tz_T)_e\le L\quad(e\in E).
\]
Indeed one can first cap lengths by the diameter without losing domination. Conditional means then give the LP. Conversely discard length vectors of zero mass, which only helps the upper inequalities, and divide the others by their masses. This proves attainment with finite support. For symmetric ultrametrics the analogous formula is (21) with symmetric nested partitions, or simply a distribution on the finite set of integral symmetric maximum-triangle arrays between \(d_D\) and the diameter. Flooring and capping entries proves the latter reduction.

### 6.2 Prime nonnormal expanders

Let \(D\) have in- and outdegree \(k\ge2\), and let \(\eta>0\) be the spectral gap at the top of \((A+A^\top)/(2k)\) on constants' orthogonal complement. Write \(B_r=1+k+\cdots+k^{r-1}\). For \(B_r\le n/4\) one has
\[
\begin{split}
 c_{\rm tree}\ \ge\ c_1\ \ge\ c_2
   &\ge \max\{q,\eta n^{-2}\sum_{x,y}d_D(x,y)\}
    \ \ge\ \max\{q,\eta r(1-B_r/n)\},\\
 T&\ge 3\eta r/16,\\
 \max(c_{\rm tree},c_1,c_2,T,c_{\rm sym\,ultra})
   &\le\operatorname{diam}D
   \le 2\left(1+\left\lfloor\log_{1+\eta/2}(n/2)\right\rfloor\right).
                                                                    \tag{22}
\end{split}
\]
The tree and hierarchy costs use per-sample domination.

*Proof.* Apply the spectral inequality to the centered coordinates of \(u\) in (1). The average of \(m\) on directed arcs is at least \(\eta\) times its ordered uniform pair average, by expanding both sums of squared differences. Balance cancels the potential in the arc average, and uniform pairs cancel it too. At most \(B_r\) points per root are at distance less than \(r\). The indicator version gives \(|\partial^+ S|\ge\eta k |S|(1-|S|/n)\). Forward and backward balls of size at most half thus grow by a factor at least \(1+\eta/2\), since each new vertex can receive at most \(k\) crossing arcs. Intersect balls of size greater than half. The constant star gives the upper bounds.

For a dominating quasi-ultrametric keep arcs with \(U<r\). Each strong component has size at most \(B_r\), by the maximum triangle and domination. Accumulate sink components, removing them successively until the union has size between \(n/4\) and \(n/2\). No retained arc leaves it, so at least \(3\eta kn/16\) arcs cost at least \(r\). Average over arcs and samples. \(\square\)

For every fixed \(q,k\) the construction in [Pillar 18, proof of Corollary 2.4](../astra_datg18_directed_expanders_mixing_cutoff_allq/report.md) permits exclusion of undirected cycles through length \(\max(q,4)\), with \(\eta\to1-\sqrt{2k-1}/k>0\). We use that existence result, including its random permutation input. A nonsingleton proper module would have a common outside predecessor and successor by strength, distinct by orientation, giving an undirected four-cycle. Two distinct successors of one vertex share a predecessor and cannot share a successor, so \(A^\top A\ne AA^\top\). Thus (22) gives matching logarithmic orders on prime nonnormal expanders by taking \(r\) of order \(\log_k n\). This concerns the additive gap. The distinction from eigenvalue mixing alone is essential in [Pillar 18, §7](../astra_datg18_directed_expanders_mixing_cutoff_allq/report.md).

## 7. A rooted cut threshold and simultaneous reversal flows

The global obstruction in §1 suggests keeping the origin of each return. We use split vertices to price visits, the distance potentials of Pillar 19, and the rooted flow construction of [Pillar 4, §3](../astra_datg4_beyond_hamidoune_submodular_isoperimetry_allq/report.md). [Pillar 9, Theorem 8.1](../astra_datg9_directed_sheaves_and_gammoids_allq/report.md) already treats a common measure with unit visit charges. The change here is to permit discounts while keeping a geometric lower bound on **every** return. The feasibility test below includes a strict separation from that earlier criterion.

### 7.1 Theorem 7. Exact local relaxation, weighted criterion and rigidity

Fix a strong graph of order at least two. Give vertex \(z\) a price \(0\le a_z\le1\). For each root \(y\) split every \(z\ne y\) into \(z^-,z^+\) with gate \(z^-\to z^+\) of length \(a_z\). Use one unsplit source \(y\). Keep zero-length transit arcs from exits to entrances for every original arc except those entering \(y\). Identify the exit of \(y\) with the source. The targets are \(x^+\) for \(x\in I(y)\). Write
\[
 L_y(a)=\min_{C\ni y}\sum_{z\in C\setminus\{y\}}a_z .
\]
Then for **every** intermediate class \(\mathrm{DCUT}\subseteq K\subseteq\mathrm{QMET}\) on this split set,
\[
 L_y(a)=\max_{h\in K}\left\{\min_{x\in I(y)}h(y,x^+):
          h(e)\le\ell_e\text{ on gates and transits}\right\}.       \tag{23}
\]
This includes the rooted squared-Euclidean class and the relaxation by (1), (2) and directed triangles. In particular the threshold \(a_y+L_y\ge g\) for every \(y\) is exactly the weighted cycle cover \(\sum_{z\in C}a_z\ge g\). Equivalently the quasimetric with entrance costs \(a_z\) on \(D\) has all round trips at least \(g\). It costs at most one on arcs.

Take a common probability \(p\). In a separate copy at each \(y\), send \(p_x\) units from \(y\) to each \(x^+\), \(x\in I(y)\). Each gate \(z\ne y\) has capacity \(p_z/a_z\), taken as infinite for \(a_z=0\), even if \(p_z=0\). Transits are unrestricted. Define \(\kappa_y\) as the largest factor on these demands, with infinity for zero demand or unbounded rate. Equivalently
\[
 \kappa_y=\min_{T\subseteq I(y),\ p(T)>0}
       \frac{\min_{C\in\mathcal S_y(T)}\sum_{z\in C}p_z/a_z}{p(T)},  \tag{24}
\]
where \(\mathcal S_y(T)\) consists of vertex separators from \(y\) to all members of \(T\), allowing removal of targets and excluding the source. An equivalent formula is
\[
\kappa_y=\min_{S\ni y}
 \frac{\sum_{e\in\partial^+ S} c_e}
      {\sum_{x\in I(y),\,x^+\notin S}p_x}.                          \tag{25}
\]
Here \(S\) is a shore of the split network and only positive denominators count. These are ordinary directed cut ratios with a common source.

If the cycle cover holds and \(\kappa_y\ge1\) at all roots, then weighted CH holds. More quantitatively, for \(p(I(y))>0\) and \(L_y>0,\ \kappa_y>0\),
\[
             p_y+q p(I(y))\le p_y+
                \frac{q(1-p_y)}{L_y\kappa_y}.                       \tag{26}
\]
Hence the weaker tests \(L_y>0\) and \(L_y\kappa_y\ge q\) on demanded roots also suffice. These inequalities allow a deficit in one rate to be paid by extra return distance at that same root. For fixed \(a\) the stronger unit-rate test is linear feasibility in \(p\) and the flows, with free gates omitted.

Under the cycle cover and unit-rate hypotheses, equality at a positive probability input holds **if and only if**
\[
                       p_y+q p(I(y))=1\quad\text{for all }y .        \tag{27}
\]
Then \(a\equiv1,\ p>0\), the positive equality input is uniquely \(p\), and every pair of distinct vertices has round trip \(g\). For each \(y\) the \(q\) nonzero forward distance layers all have mass \(p(I(y))\). Consecutive layers admit couplings of their restricted masses supported on arcs.

*Proof.* Every path to a target bounds its price by triangles. A shortest path to any target closes to a cycle upon adding its marked arc, and a cycle through \(y\) gives such a path. For the converse in (23) let \(f\) be distance from \(y\) in the split network, capped at \(L_y\), assigning the cap at inaccessible points. The single directed cut coordinate \((f(v)-f(u))_+\) in direction \(u\to v\) attains the bound. Concatenating two weighted shortest paths or splitting a cycle proves the round-trip equivalence. This argument keeps the marked endpoint paired with its path, as in the distinction studied in [Pillar 28, §5](../astra_datg28_directed_optimal_transport_sinkhorn_schrodinger_allq/report.md).

To obtain (25) connect targets to a new sink with capacities equal to their scaled demands. Requiring each cut to pay at least the total scaled demand gives exactly (25), by max-flow/min-cut. A finite cut separates the excluded targets by its cut gates, and removing a separator gives a reachable shore missing at least the specified targets, with no larger cost. This proves (24). Infinite capacities may be replaced for each fixed rate by any number greater than the total sought. For a feasible rate, the charged sum of visits is at least \(L_y\) times the delivered mass and at most \(\sum_{z\ne y}p_z\). This proves (26) and gives \(M^\top p\le\mathbf1\) under the hypotheses.

For a unit routing write \(b_z^y\) for the gate load after discarding cycles, and \(f_P\) for the path amounts. Put \(a(P)=\sum_{z\in P\setminus\{y\}}a_z\) on the unsplit path. The exact slack is
\[
 1-p_y-q p(I(y))=
 \sum_{z\ne y}(p_z-a_z b_z^y)
 +\sum_P f_P(a(P)-L_y)+(L_y-q)p(I(y)).                             \tag{28}
\]
All terms are nonnegative since \(L_y\ge g-a_y\). A positive equality input forces (27) by pairing. Because \(M^\top\equiv I\bmod q\), its determinant and every coordinate of \(\operatorname{adj}(M^\top)\mathbf1\) are \(1\bmod q\). Thus (27) implies \(p>0\). Every root has a predecessor, so (28) forces \(L_y=q,\ a_y=1\). Each used path now has exactly \(q\) steps and every exterior vertex is saturated. Closing gives shortest allowed cycles covering every exterior vertex. Each such path visits layer \(j\) at step \(j\), so the layer masses and couplings follow. In particular \(p(O(y))=p(I(y))\). Hence \(Mp=\mathbf1\), proving sufficiency, and any equality input must solve the same system by positivity of the dual law. Invertibility gives uniqueness. \(\square\)


**Equivalent shared-capacity formulation.** For each probability \(w\) put all reversal commodities on a single split graph. From \(y^+\) to \(x^+\) demand \(w_y p_x\) for \(x\to y\). Keep all transits free and assign the shared gate at \(z\) capacity
\[
                         c_z(w)=p_z(1-w_z)/a_z ,
\]
again infinite at zero price. Unit concurrency for every \(w\) is equivalent to the separate unit-rate tests. For sufficiency add the root routings multiplied by \(w_y\). Root \(z\) uses no gate at \(z\), leaving the displayed budget. Necessity follows by testing point masses and removing loops from paths. In particular this robust multicommodity problem has no gap between the universal cut test and universal flow feasibility. The implication from cuts follows by taking point masses in (25), and cut necessity is automatic. This assertion concerns the full family of demands and capacities together.

There is also a certificate at a **single input**, with no universal routing assumption. If the cycle cover holds and these shared demands are routable at \(w\), then
\[
 \min_x(Mw)_x\le p^\top Mw
        \le p^\top w+\sum_{z:a_z>0}a_z c_z(w)\le1 .
\]
Indeed every routed unit starting at \(y\) pays at least \(L_y\ge q\), and the total demanded mass is \(p^\top A w\). A positive input attaining one forces every gate with positive \(p_z\) to have positive price and be saturated when \(n>1\). Every used route must cost exactly \(q\). This version allows genuinely shared congestion at the specified input.

### 7.2 A prime separation and a tight family

Set \(m=2q+1\). Use the bipartite graph of [Pillar 9, Theorem 8.3](../astra_datg9_directed_sheaves_and_gammoids_allq/report.md), with indices modulo \(m\),
\[
                  A_i\to B_i,B_{i+1},\qquad B_i\to A_{i+1}.
\]
The ordinary alternating rim spans the graph. Any proper module has a common outside predecessor, hence lies on one side. The outgoing sets on that side are distinct and external, so the graph is prime. It is irregular and nonnormal by the degrees. Give price zero to side \(A\) and one to side \(B\). Each two-step advance adds one or two to the index, so a cycle visits at least \(\lceil m/2\rceil=g\) vertices of \(B\). Give the whole law uniformly to \(B\). Only \(A_i\) has demand, of size \(1/m\) to \(B_{i-1}\). The ordinary rim reaches it without repeating a paid vertex. Thus the discounted test passes, whereas the cited theorem proves that no common law works with unit prices. This shows that the enlargement of the feasible class is strict. The exact value is
\[
                       v_q=\frac{2q^2-1}{m(3q-2)} .
\]
Indeed use uniform conditional laws on both sides, with maximizing side masses proportional to \((2q-1,q-1)\) and minimizing masses reversed. Multiplication of the reduced matrix \(\left(\begin{smallmatrix}1&2q\\q&1\end{smallmatrix}\right)/m\) makes all rows and columns tight.

For equality on \(I(qd+1,d)\) use unit prices and uniform \(p\). For a root \(y\), route along the \(d\) paths with offsets
\[
                     0,t,d+t,\ldots,(q-1)d+t,\quad 1\le t\le d .
\]
They partition the other vertices, ending exactly at the predecessors. The criterion is also tight on arbitrary iterated substitutions of these intervals with singleton leaves, using uniform child masses at each split by [Pillar 9, Proposition 8.2](../astra_datg9_directed_sheaves_and_gammoids_allq/report.md). In particular the equality conclusion concerns the law at a vertex, which need not be uniform over all vertices.

### 7.3 What the relaxation decides

The cut array in (23) depends on \(y\). Its transit inequalities need hold only in the network with that particular source. Requiring one array on the original vertices for every reverse pair would encounter Theorem 1. Conversely allowing arbitrary quasimetrics in each channel gives exactly the same price threshold as cuts by (23). Equations (24)–(25) are necessary as well as sufficient for the chosen routings. The shared original arc capacities of (8) play a different role. The next theorem shows why their optimal scalar values cannot recover the game.

## 8. Simultaneous blindness

### Theorem 8. Two identical collections of optima and different scores

Choose \(L\ge2\) with \(m=12L>g\). On the base cycle \(C_m\) mark four positions using one of
\[
 T_A=L\{0,1,4,6\},\qquad T_B=L\{0,1,3,7\}.
\]
Substitute \(C_m\) at each marked position and leave all other cells single. Write \(X_A,X_B\) for the results, of order \(n=5m-4\). These are strong graphs of girth \(m\). Let \(r_i\) denote their cell sizes, \(C=9m-8\) and \(W=\sum_{i<j}r_i r_j\), independent of the pattern. The following data agree.

| Invariant | Common value |
|---|---|
| Labelled round-trip matrix | \(m(J-I)\) under every bijection |
| Multiset of ordered distances | Identical at each offset |
| \(c_1,c_2\) | \(m-1\) |
| Reversal \((\lambda,\phi)\) | \((1/(C-1),1/m)\) |
| All-pairs \((\lambda,\phi)\) | \((1/W,4/n^2)\) |
| \(\tau^*,\tau\) | \(5,5\) |

Nevertheless put \(t=g/m,\ s=-1/q,\ z=s^L,\ S_U=1/v_q(X_U)\). Then
\[
 S_A-S_B=
 \frac{(t-1)^3s z^3(1-z)(1-z^2)(t z^3-1)}
      {q(1-s)^2(1-s^m t^4)}\ne0 .                                  \tag{29}
\]
Both games have strictly positive rational optimal laws and value less than one.

*Proof of the common data.* Distinct cells have distance the forward offset, and the internal cycle distance is unchanged by (5). This gives the round trips and diameter, and a base transversal cycle certifies stretch \(m-1\). For offset \(j\ne0\) the number of cross pairs is \(\sum_i r_i r_{i+j}\). On expanding \(r_i=1+(m-1)[i\in T]\), only the marked difference counts matter. In units of \(L\) the six unordered circular distances are \(1,2,3,4,5,6\) once each in both patterns. This gives the same ordered counts, including the two orientations at the antipode. Internal histograms agree separately.

The bundle sizes \(c_i=r_i r_{i+1}\) are \(1\) and \(m\), with eight of the latter. The cross demands give the forced loads in (12), now \(C-c_i\) and \(W\). Internal demands can stay on their own cycles, with unit-rate arc loads \(m-1\) and \(m(m-1)/2\), respectively, below the external bottlenecks \(C-1,W\). The uniform splitting in (12) still applies. For reversal each internal cut adds equal amounts to numerator and denominator, so \(1/m\) remains optimal. The block interval \([2L,8L)\) contains exactly two marks in each pattern, has size \(n/2\), and exits by a single arc. Strength and the maximum shore product prove optimality for all pairs. Finally a unit bundle and one edge on each child cycle give a feedback set of size five, matched by four internal cycles and a transversal cycle, all edge-disjoint. \(\square\)

*Proof of the score difference.* The reduced game is \(N=\operatorname{diag}(a_i)+qA(C_m)\) with \(a_i=t\) on \(T\) and one otherwise. Solve \(Nx=\mathbf1\) by
\[
                         x_{i+1}=1/q+s a_i x_i .
\]
The maps preserve \([(q-1)/q^2,1/q]\), and one turn is an affine contraction with multiplier \(s^m t^4\). This gives a unique positive rational solution. The reverse iteration gives the transpose solution. Their sums agree by pairing. Dividing by this sum and lifting uniformly inside each child gives the two optimal laws. The sum \(S=\sum_i x_i\) exceeds one because \((q+1)S=m+\sum(1-a_i)x_i>m>q+1\).

Iterating once around the circle and summing gives
\[
 q(1-s^m t^4)S=\sum_{k=0}^{m-1}s^k\sum_i\prod_{j=0}^{k-1}
                          (1+(t-1)[i+j\in T]).
\]
In the polynomial in \(t-1\) on the right the first three coefficients agree by the difference counts. For a fixed nonempty subset of marks, the number of length-\(k\) windows containing it is \(\sum_d (k-m+d)_+\), over the cyclic gaps \(d\) of the subset. Indeed the omitted nonempty interval must fit strictly inside one gap. Write
\[
 \Phi(d)=\sum_{k=0}^{m-1}s^k(k-m+d)_+
      =\frac{s^{m-d+1}-d s^m+(d-1)s^{m+1}}{(1-s)^2},
 \qquad \Phi_j=\Phi(jL).
\]
The four gaps in the two patterns are \((1,3,2,6)\) and \((1,2,4,5)\) in units of \(L\). Thus the quartic coefficient difference is
\[
 P=\Phi_3+\Phi_6-\Phi_4-\Phi_5
   =s z^6(1-z)(1-z^2)/(1-s)^2.
\]
Deleting one mark retains each gap twice across the four choices and merges each adjacent pair once. The cubic coefficient difference is therefore
\[
 2P+\Phi_4+\Phi_5+\Phi_8+\Phi_7-\Phi_3-2\Phi_6-\Phi_9
 =s(z^6-z^3)(1-z)(1-z^2)/(1-s)^2 .
\]
Combining the two terms proves (29). All factors are nonzero since \(0<t<1,\ 0<|z|<1\). \(\square\)

The loss is sharp in one elementary reconstruction sense. The full labelled array determines \(A_{xy}=[d_D(x,y)=1]\) off the diagonal, and so does any labelled truncation at \(R>1\). At \(R\le1\) every strong graph of the same order gives the same array. An even shorter contrast is \(C_n,D_n\) from (17), with identical all-pairs cut, flow and feedback numbers and different scores by (18).

## 9. Verification and scope

The companion [verify_astra_datg42.py](verify_astra_datg42.py) runs with the Python standard library. From the repository root use

```bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg42_directed_quasimetrics_cut_cones_flow_cut_allq/verify_astra_datg42.py
```

All decisive computations use integers or rational numbers. The simplex starts with a slack basis, uses Bland's rule, reads dual multipliers from the objective row and checks primal feasibility, dual feasibility and equal objective values against the original arrays. The cut solver maximizes reciprocal stretch, expands the orbit coefficients into actual shores and checks the polar on every shore of its small instances. The path solver uses simple paths, recovers arc prices and checks shortest-path closure. A third LP normalizes the two packing and covering solutions to rational game strategies. Larger examples use explicit certificates in place of enumeration.

| Calculation | Finite replay |
|---|---|
| Truncations, substitutions and nonuniform demands | Full cut and path LPs on small graphs, permutation reduction, exhaustive integral shores, external caps on a nontransitive child |
| Interval and chord formulas | 30 interval parameter pairs and 18 chorded graphs, including step loads, displacement prices, fractional return cuts, exact cut metrics and saddles |
| Integer facet and squared distances | Four full separating graphs, simplex radii and Gram signs, orbit weights and entrywise sandwiches, tight-shore ranks on 7, 12 and 34 vertices |
| Hierarchies and growth | 64 path minima, 15 interval rotation tests and five prime nonnormal line graphs with rational gap lower bounds |
| Feedback and weighted CH | Nine private-arc examples, weighted order tests, separate and shared gate loads, cut thresholds, layer saturation, discounted prime examples and exact minimax |
| Simultaneous blindness | Five pairs at cutoffs \(2,5,11,23,31\), both parities of \(L\), including full distance arrays, rational lifts, two cuts, bundle loads, disjoint cycles, deletions and (29) |

For the rank check the augmented row \((s_i,s_i s_j)_{i,\ i<j}\) maps to the directed cut by taking \(s_i-s_i s_j\). The kernel is the one-dimensional span of the augmented full shore. Including that row, elimination modulo \(101\) exhibits a nonzero integer minor of order \(n+\binom n2-1\). Inequality (2) supplies the matching upper bound on the rational rank of the tight rows. For the line graphs the verifier uses fraction-free leading minors of a shifted symmetric matrix. These finite examples test (22). The existence of infinite expander sequences comes from the cited result of Pillar 18.

The finite tests check instances of the proofs and are neither a search for a cutoff exception nor a Lean formalization. The general substitution programs and the finite hierarchy games may grow exponentially. Formula (20) gives closed bounds for general step width and a closed optimum for the single-step cycle. Formula (16) leaves the general integral two-hit optimum between its two bounds. The rooted criterion supplies sufficient hypotheses. No argument here guarantees the requisite routings on every free digraph, and equality of the scalar invariants in §8 cannot replace them.

