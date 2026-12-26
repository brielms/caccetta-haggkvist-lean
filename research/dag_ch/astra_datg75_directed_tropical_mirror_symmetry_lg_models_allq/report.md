# Directed Laurent potentials and the weighted girth game

**Pure DATG · Pillar 75 · All integers \(q\ge2\)**

## Abstract

Assign the character \(x_j/x_i\) to the arc \(i\to j\). Its exponent is a column of the incidence matrix. Three operations on this matrix give quite different information. A positive critical point balances the arc coefficients by diagonal similarity. The normalized Newton volume counts a selected set of spanning trees. A constant term counts integral circulations, with a last-exit correction if the desired objects are walks.

We compute mixed volumes of logarithmic partials, give formulas for intervals and heterogeneous substitutions, and compute the critical algebra separately, including bad characteristic and infinite length. We describe the positive non-Archimedean lift by balancing **every cut**. We give gluing rules for periods, twisted differential complexes and matrix factorizations, and distinguish jumps of specified analytic integrals from formal period identities.

Two weighted girth tests use Hessian energies of incoming sets and an exponential moment of marked shortest returns. Each succeeds at equality on strong prime graphs where the other fails for every admissible support. Independently reversing children preserves the entire unmarked period and the positive critical value. Even together these data can miss strict inequality in the game. We give sharp recovery thresholds with specified classes of marks.

The results are sufficient conditions for weighted Caccetta–Häggkvist. The unrestricted conjecture remains open here. No choice of a symplectic target, compactification or distinguished system of vanishing paths is implicit in a digraph. The mirror correspondence below specifies the counting problem, differential equations and analytic contours it identifies.

| Section | Main output |
|---|---|
| 1–2 | Game, positive critical locus, circulation marginals and tropical critical point |
| 3 | Newton and mixed volumes, Ehrhart series and Frobenius |
| 4 | Jacobian algebras, interval recurrence and zero-current obstruction |
| 5–6 | Periods and jumps, twisted complexes, factorizations and residues |
| 7–8 | Two tests, equality and strict separations |
| 9–10 | Blindness, recovery and verification |

## 1. Conventions and the marked potential

Let \(D\) be finite, nonempty, simple and loopless on \(V\), with \(n=|V|\), arcs \(E\), adjacency \(A\) in tail rows, incoming and outgoing sets \(I(j),O(j)\), and \(L=q+1\). The predicate \(\mathrm{QFree}(q)\) forbids positive closed walks of length at most \(q\). Equivalently the girth is at least \(L\), since a shortest closed subwalk is a simple cycle. In particular there are no digons. Put \(b_{ij}=e_j-e_i\), \(B=(b_e)_{e\in E}\), \(\Lambda=\mathbf1^\perp\cap\mathbb Z^V\). The torus \(T=(\mathbb G_m)^V/\mathbb G_m\) has character lattice \(\Lambda\). Setting one coordinate to one gives global coordinates. Write \(\mathcal P_V\) for probabilities. With \(M=I+qA\) set
\[
 v=v_q(D)=\max_{w\in\mathcal P_V}\min_i(Mw)_i
 =\min_{p\in\mathcal P_V}\max_j(M^tp)_j,\qquad
 Y=\{p\ge0:M^tp\le\mathbf1\}.
 \tag{1.1}
\]
Indeed the column hull is disjoint from the open orthant strictly above the first maximum. A separating linear functional has nonnegative coefficients by unboundedness, and normalizing their sum gives the reverse bound to elementary averaging. Compactness gives the optima. Thus \(v\le1\) iff \(Y\) contains a probability. Equivalently every nonnegative weight has some row score at most its total. Uniform input then gives \(1+q\delta^+\le n\). Each principal submatrix of \(M\) has determinant one modulo \(q\), and its adjugate row and column sums are one modulo \(q\). In particular no coordinate of either inverse applied to ones vanishes.

In \(G[H_i]\) retain the children and join every vertex of \(H_i\) to every vertex of \(H_j\) on \(i\to j\). A walk leaving a child and returning projects, after deletion of internal steps, to a positive closed base walk. Each base cycle lifts on representatives. Hence freeness holds precisely for free constituents, and substitution is associative since the first separating node determines an arc. For the matrix game in (1.1),
\[
 v_q(G[H_i])=v\big(\operatorname{diag}(v_q(H_i))+q A_G\big).
 \tag{1.2}
\]
Indeed for fixed column masses on the children the external scores are constant in each child and each internal minimum can be optimized independently, scaling by its mass, including mass zero. The interval \(I(n,d)\) has steps \(1,\ldots,d\) modulo \(n=qd+1\), \(d\ge1\). No \(q\) steps wrap, and \(q\) full steps followed by one unit do. Both uniform laws have all scores one since \(1+qd=n\).

For an arc matrix \(C\) supported on \(D\), positive on arcs when using real convexity, set
\[
 W_C=\sum_{ij} C_{ij}x_j/x_i,\qquad
 W_{D,q}(x;p,h,t)=\sum_{ij} p_i h_j
 \left[I+qC+\sum_{a=2}^{q}t_a C^a\right]_{ij}x_j/x_i .
 \tag{1.3}
\]
We write \(W_D\) for unit arc coefficients unless specified. Equation (1.3) fixes the convention for a marked step regularization. With nonnegative real step parameters and positive \(p,h\), it retains every original arc. The only constant comes from the explicit identity since \((C^a)_{ii}=0\) through \(q\). One can keep each walk separately, since its character telescopes. For substituted powers use blocks \(K^{(0)}_{ij}=\delta_{ij}I\) and \(K^{(a+1)}_{ij}=\sum_s K^{(a)}_{is}C_{sj}\), where \(C_{sj}\) here denotes a full block. This partitions walks by their final step. The diagonal term shifts values and has zero logarithmic differential. With \(C=A,t=0,x=h=\mathbf1\), the vector of derivatives in the head marks \(h_j\) is precisely \(M^tp\). Thus the score polytope concerns one end of an arc. Differentiation in \(\log x\) takes the **difference** of the two ends.

## 2. The positive and tropical critical loci

### 2.1. Balancing and entropy

Allow an additive constant \(c_0\) and omit zero coefficients. On log coordinates \(u\) put \(f_e=c_e\exp(b_e^tu)\). Then
\[
 \nabla W=Bf,\qquad H=\nabla^2 W=B\operatorname{diag}(f)B^t,\qquad
 a^tHa=\sum_{i\to j} f_{ij}(a_j-a_i)^2.
 \tag{2.1}
\]
This is the energy of a symmetrized weighted Laplacian. The integer directed firing operator and score group of [Pillar 12](../astra_datg12_tropical_geometry_chip_firing_and_directed_sandpiles_allq/report.md) concern different quotients. Here the Hessian acts on potentials and the Jacobian in §4 is an algebra of functions.

**Theorem 2.1.** A positive real critical point exists iff each weak component is strong, including isolated vertices, iff \(\ker B\) contains a vector positive on all arcs. In this case the only freedom is independent scaling of components. Thus on the quotient there is a unique point exactly for a strong graph. The same assertions hold for positive path regularizations retaining the arcs, and for the transpose, whose point is obtained by inversion with transposed coefficients.

**Proof.** A positive critical point gives the circulation by (2.1). A nonnegative circulation has equal totals across every cut. The vertices reachable by positive arcs from the head of a positive arc therefore contain its tail, since no flow leaves them. Conversely sum a return cycle for each arc. On a strong component of order at least two fix one log coordinate. An unbounded range forces an increment at least the range divided by \(n-1\) along some simple path from a minimum to a maximum. Thus the function tends to infinity, has a minimum, and (2.1) gives strict convexity on the pinned space. Isolates have no variables after pinning. Path augmentation preserves reachability and \(W_{C^t}(x)=W_C(x^{-1})\). \(\square\)

Write \(\mathcal F=\{F\ge0:BF=0,\sum F_e=1\}\) and \(H_c(F)=\sum F_e\log(c_e/F_e)\), with zero terms omitted. For nonempty arc support,
\[
 \log\inf_u(W-c_0)=\max_{F\in\mathcal F}H_c(F),\qquad
 F^*_e=f_e/\sum f_e\quad\text{at a positive saddle}.
 \tag{2.2}
\]
The empty maximum and \(\log 0\) mean minus infinity. For any probability \(F\), the gap between log-sum-exp and \(H_c(F)+u^tBF\) is relative entropy against the normalized \(f\), nonnegative by \(\log s\le s-1\) and zero precisely at that law. For strong components connected by one-way arcs, order the components so arcs go forward, by removing sources successively. Subtract a large multiple of the order from their log scales. All cross terms tend to zero, and no circulation uses them by the cut argument. Normalize the internal minimizers together to attain the bound whenever a cycle exists. This proves (2.2). In particular \(F^*\) is unique. The local masses \(p_i=\sum_j F^*_{ij}=\sum_j F^*_{ji}\) are endogenous. A bridge as in [Pillar 28](../astra_datg28_directed_optimal_transport_sinkhorn_schrodinger_allq/report.md) fixes both marginals in advance.

**Proposition 2.2 (which score laws can occur).** A probability \(p\) occurs as normalized marginal at a saddle for *some* positive arc coefficients iff there is \(\epsilon>0\) with both \(r_i=p_i-\epsilon d_i^+\), \(s_i=p_i-\epsilon d_i^-\) nonnegative and
\[
                 r(J)\le s(O(J))\quad(J\subseteq V).
 \tag{2.3}
\]
Here \(O(J)\) is the union of outgoing sets. Intersection with \(Y\) adds exactly the head inequalities of (1.3). For **fixed** coefficients one must in addition be able to choose the resulting positive table \(F\) so that \(\log(F/c)\in\operatorname{im}B^t+\mathbb R\mathbf1\). With positive diagonal arcs allowed, every strictly positive \(p\) is realizable on a strong support by some coefficients.

**Proof.** Reserve \(\epsilon\) per arc. A residual table implies (2.3). For sufficiency maximize its total subject to the two lists of upper bounds, a compact problem. From all unfilled rows follow allowed arcs to columns and positive entries back to rows. A reached unsaturated column would give an augmenting alternating path of positive capacity. Thus all reached columns are saturated and receive only from reached rows. Unless full, the reached rows then violate (2.3), since row and column totals agree. Restore the reserves and use \(c=F,x=1\). The logarithmic condition is precisely the similarity formula divided by a common normalizer. For the diagonal assertion use a sufficiently small positive circulation on the original arcs, filling remaining margins by loops. \(\square\)

### 2.2. Heterogeneous gluing

Write \(x_{ia}=z_i y_{ia}\), one \(y\) pinned per child and one \(z\) pinned globally. Let \(C^{ij}\) be the cross coefficients and
\[
 K_{ij}(y)=\sum_{a,b}C^{ij}_{ab}y_{jb}/y_{ia},\qquad
 W=\sum_i W_i(y_i)+\sum_{i\to j}K_{ij}(y)z_j/z_i.
 \tag{2.4}
\]
For unit joins \(K_{ij}=V_i U_j\), with \(V_i=\sum_a y_{ia}^{-1}\), \(U_j=\sum_b y_{jb}\). For strong base of order at least two the minimum is exactly
\[
 \min_y\left[\sum_i W_i(y_i)+\min_z W_{K(y)}(z)\right].
 \tag{2.5}
\]
For fixed \(y\) take the unique base saddle. If its flow is \(g_{ij}\), assign each cross arc \(g_{ij}C^{ij}_{ab}y_{jb}/(y_{ia} K_{ij})\). The child equation is internal divergence plus these incoming minus outgoing margins equal to zero. This is necessary and sufficient by (2.1), since the equations at the omitted child vertices follow by summing on each block. Conversely the full graph is strong by lifting paths, using a base return between two vertices in the same child, so (2.5) has a unique minimizing pair. This proves the formulas even with children lacking internal saddles. For arbitrary base use infima and Theorem 2.1 for attainment. The one-child identity is immediate. Differentiation of the log of the nonconstant critical value in log arc coefficients yields \(F^*\), since the coordinate derivative vanishes. The pinned Hessian is invertible, so the critical vector varies differentiably by the implicit function theorem.

For unit joins on \(C_L[H_i]\) let \(n_i=|H_i|\). At fixed child shapes the cross minimum is \(L(\prod_i U_i V_i)^{1/L}\), because the cross terms have that fixed geometric mean and the ratios \(z_{i+1}/z_i\) can equalize them. If every child is Eulerian, the point \(y=1\) minimizes all terms by (2.1) and \(U_iV_i\ge n_i^2\) by Cauchy. Thus the total value is \(\sum_i|E_i|+L(\prod_i n_i^2)^{1/L}\), with each join carrying the same total equally split among its arcs. On a unit interval the solution is \(x=1\) with value \(nd\). This also describes the leading real saddle in §5.

### 2.3. Conjugacy, cuts and the valued lift

Use **max** tropical coordinates \(a_e=-\operatorname{val}c_e\), \(u_i=-\operatorname{val}x_i\). The sign converts back to the min convention. For a nonempty list let
\[
 T_a(u)=\max_e(a_e+b_e^tu),\qquad
 T_a^*(y)=\min_{F\ge0,\ \sum F=1,\ BF=y} -a^tF .
 \tag{2.6}
\]
An empty minimum is infinite. Indeed \(T_a\) is the supremum of \(u^ty+a^tF\) over the indicated simplex. The lower hull with coordinates \((BF,-a^tF)\), plus the upward ray, is closed and convex. A point strictly below it at a feasible \(y\) can be strictly separated, and the coefficient of height must be nonzero since the same \(y\) occurs. Normalizing gives the converse conjugacy inequality. A separating direction from the compact projected hull gives infinity outside. Replacing \(-a^tF\) by \(-H_c(F)\) gives the conjugate of real log-sum-exp by the identical argument and the entropy identity. These are continuous cost problems. The integral minimum in §3 drops the unit-mass constraint, the distinction relevant to the integer boundary flows of [Pillar 49](../astra_datg49_discrete_convex_analysis_murota_submodular_flows_allq/report.md).

In (2.4) take the maximum of all child tropicalizations and the base expression with cross height \(\max_{ab}(a^{ij}_{ab}+u_{jb}-u_{ia})\) in child log shapes. For the conjugate split unit mass into masses on children and individual joins, add their divergences to \(y\), and minimize the sum of mass times each local conjugate at its divergence divided by mass. A zero part must have zero divergence and costs zero. Splitting and reassembling \(F\) proves the rule. For the entropy dual one additionally pays \(\sum m\log m\) for the part masses \(m\). With positive leading coefficients, valuation introduces no cancellation. A diagonal constant adds a horizontal term. A path term adds the heights along the path plus its mark heights. These rules apply before taking any face.

**Theorem 2.3 (all cuts).** On a strong graph of order at least two, \(\min T_a\) is the largest mean height on a directed cycle. Its minimizers are the potentials with all adjusted heights at most that mean. A unique point modulo constants satisfies the stronger condition
\[
 \max_{i\in J,j\notin J}(a_{ij}+u_j-u_i)
 =\max_{i\notin J,j\in J}(a_{ij}+u_j-u_i)
 \quad(\varnothing\ne J\subsetneq V),
 \tag{2.7}
\]
where maxima run over arcs. For rational heights this is the negative valuation of the unique positive Puiseux critical point for coefficients with positive leading terms. Here Puiseux series are formal real Laurent series in a common fractional power of the parameter, ordered by leading coefficient.

**Proof.** Summing along a cycle proves the lower bound for the minimum. For the maximal mean \(m\), lengths \(m-a_e\) have no negative cycles. Shortest distances from a root, attained on simple paths after removing cycles, give the required upper bounds. This is the zero-divergence dual in (2.6) since every probability circulation splits into normalized cycles by repeated subtraction of the least flow along a positive cycle.

For existence in (2.7) balance the real coefficients \(\exp(s a_e)\) and divide the pinned minimizing logs by \(s\), for \(s\to+\infty\). Comparison with zero bounds each adjusted height by \(\max a+\log(|E|)/s\). Paths both ways bound all pinned potentials. At any limit, equality of the two flow sums on a cut gives (2.7) by bounding each sum between the largest term and \(|E|\) times it. If two answers differ, take the proper set maximizing their difference. On that cut every exiting adjustment strictly decreases and every entering one strictly increases, impossible. Each weak component of the graph of arcs at or above any height is strong, since any cut crossed in one direction is crossed in the other by (2.7). In particular a maximal arc is on a cycle of maximal arcs, proving minimality. The unique pinned answer is rational for rational data since choosing one maximizing arc on either side of every cut gives a rational linear system of equalities and weak inequalities with this single solution. Its active constraints must span, or a small displacement in both directions is possible.

Here are the lift details. Clear denominators by writing the parameter as \(t^N\). Substitute \(x_i=t^{-N u_i}X_i\). List adjusted heights in decreasing order. At each level merge the previous connected blocks along the new arcs, starting with singletons. Inside each new block contract its old blocks. The new crossing arcs form a strong quotient by the threshold observation. Use as equations the sums of the logarithmic gradients over each old block except one per merge, multiplied by the power of \(t\) cancelling the current leading order. Higher arcs are internal to old blocks and cancel. These equations are equivalent over the Laurent field to the original equations, since parent sums and all but one child sum recover the last. Use one multiplicative scale per old block except a reference child at each merge, multiplying scales along the tree down to each leaf. These are torus coordinates modulo common scale by taking ratios of reference leaves.

At \(t=0\), the equations for a merge are precisely real positive balancing on its quotient, with coefficients incorporating the previously solved internal ratios. Higher-level scales cancel within this new block. Thus the system is triangular in merge order with invertible diagonal Jacobians by (2.1), since multiplicative and logarithmic derivatives differ by units. It has one positive leading solution. At every next power of \(t\), the new unknown coefficient enters by this same invertible matrix, while the other terms are known from earlier powers by formal multiplication and inversion of units. This gives existence and uniqueness to every order. Conversely any positive Puiseux solution obeys the cut equations by leading powers with no cancellation. Passing to a common denominator preserves the unique recursion. \(\square\)

This is a graph proof of a special case of the positive tropical critical point problem studied by [Judd and Rietsch](https://arxiv.org/abs/1911.04463). The full cut condition also applies when the highest level is a proper subgraph. The valuation proof uses positivity to exclude cancellation.

## 3. Newton bodies, mixed volumes and integral dilations

Write \(\Lambda=\{y\in\mathbb Z^V:\sum y_i=0\}\), \(r=n-1\). We use lattice measure in the chart deleting one coordinate and multiply it by \(r!\) for normalized volume. The coefficients in a support are taken after collection and deletion of zeros, also after reduction modulo a prime. Thus for full arc support
\[
 P=\Delta(W_D)=\operatorname{conv}\{b_{ij}:i\to j\},\qquad
 P_0=\operatorname{conv}(0,P),\qquad
 P_0^\circ=\{u\bmod\mathbf1:u_j-u_i\le1\ (i\to j)\}.
 \tag{3.1}
\]
The empty support has empty hull. The tree activity viewpoint is related to [Kálmán and Tóthmérész on graph polytopes](https://arxiv.org/abs/2203.17127). We prove the particular directed formula below. Each arc point is exposed by assigning \(-1,1\) at its tail and head and zero elsewhere. Maximizing the scalar product gives the last formula. Adding a nonzero constant adjoins zero. Under substitution take the convex hull of the embedded child supports and, for each outer arc \(i\to j\), the Minkowski sum \((-S_i)+S_j\) of signed coordinate simplices \(S_i=\operatorname{conv}\{e_v:v\in H_i\}\). Indeed a pair of probability vectors is realized by the product coupling. Omitting individual cross terms requires using their actual hull instead.

### 3.1. A tree sum and the supports of the derivatives

**Theorem 3.1.** Suppose \(D\) is strong, \(n\ge2\). Put \(E_D(k)=|kP\cap\Lambda|\). Order the \(m\) arcs, set \(w_e=1+2^{-e}\) with ranks \(1,\dots,m\), and use a fixed root. For each undirected spanning tree \(T\) with its given arc orientations solve \(u_j-u_i=w_{ij}\) on the tree. Retain it if \(u_j-u_i<w_{ij}\) off the tree. Write \(a(T)\) for the number of its arcs pointing towards the root along the tree. Then
\[
 \sum_{k\ge0}E_D(k)z^k=\frac{h_D(z)}{(1-z)^n},\qquad
 h_D(z)=\sum_{T\ \mathrm{retained}} z^{a(T)}
       =z^r h_D(1/z),\qquad
 \operatorname{Vol}_{\Lambda} P=h_D(1).
 \tag{3.2}
\]
The normalized mixed volume of the \(r\) Newton polytopes of the pinned logarithmic derivatives is also \(h_D(1)\), in every characteristic with full arc support.

**Proof.** Every arc lies on a directed cycle. Summing one such cycle per arc gives a strictly positive dependence, and tree columns span the lattice by leaf elimination. Hence \(0\) is interior and \(P=P_0\). Use the gauge
\[
 g(y)=\min\{\mathbf1^Tf:Bf=y,\ f\ge0\}.
 \tag{3.3}
\]
Here and below the minimum over an empty set is infinite. Membership in \(kP_0\) is exactly \(g(y)\le k\) for \(k\ge0\). An optimum for any strictly positive costs exists on the feasible cone by bounded sublevel sets. One with minimal support has independent columns, since a dependence allows a cost improvement or a tie with one fewer column by moving to a first zero. Independence means a forest, by summing signed columns around a cycle and eliminating leaves in a forest. Thus integral \(y\) admits an integral optimum whenever feasible.

For costs \(w\) and generic \(y\) the optimal forest spans, since all smaller forests lie in finitely many proper subspaces. Increasing a missing arc by a small amount and adjusting the positive tree flows forces \(u_j-u_i\le w_{ij}\). Equality would be a signed sum of distinct powers of two with nonzero signs, plus an integer, equal to zero. The absolute sum of the dyadic terms is below one and their largest exceeds the sum of the others. The same observation gives \(u^0_j-u^0_i\le1\) for the tree potential with every cost replaced by one. Conversely on a retained cone \(B_T\mathbb R_{\ge0}^r\) the tree attains the lower bound \(u\cdot y\) for perturbed cost and \(u^0\cdot y\) for ordinary cost. Strictness off the tree makes the perturbed solution unique. These cones cover by closure and overlap only on common faces. Cutting at ordinary cost one gives unimodular simplices with apex zero.

To assign boundary points displace infinitesimally in direction \(\rho\) equal to \(-r\) at the root and one elsewhere. The coordinate of \(\rho\) on a tree edge is the sum on its head side after the cut, hence negative precisely on arcs towards the root. With the original point counted, those coefficients must be strictly positive and the rest can be zero. Every lattice point belongs to one such part because no cut sum vanishes. Summing \(z^{g(y)}\) gives \(h_D(z)/(1-z)^r\), and summing all upper grades contributes \(1/(1-z)\). Reversing the displacement complements all strict sets, proving symmetry. Each full simplex has normalized volume one by the tree basis. This proof of the tree formula without the symmetry also works on the oriented path with all forward jumps of lengths \(1,\dots,d\) that fit, with \(P_0\) and the left endpoint as root. The displacement is interior to the cone because all nonempty proper suffix sums are positive, and all tree arguments apply in that cone.

For the mixed assertion define normalized mixed volume as the coefficient of \(t_1\cdots t_r\) in the **ordinary** lattice measure of \(\sum t_i P_i\). Here \(P_i\) is the hull of the arcs incident to nonroot vertex \(i\), since its log derivative has coefficients \(\pm c_e\). Ordinary partials only translate these polytopes.

We give the volume argument explicitly. For finite configurations lift their points by scalar heights, add the lifted hulls with positive factors \(t_i\), and project the lower faces. At slope \(u\) the cell is the sum of the scaled hulls of maximizers of \(u\cdot b-\text{height}\) in each list. These cells cover up to boundary and their full-dimensional interiors are disjoint, since the minimum height over a point is a piecewise affine convex function, the lower envelope of the polytope in the vertical direction. The maximizing lists are independent of the positive factors. With generic heights every list on a cell is affinely independent and the within-list differences from one chosen point per list are jointly independent. Indeed each possible dependence forces the same linear relation on the height differences, a finite set of proper hyperplanes to avoid. Each full cell is therefore a direct sum of simplices of dimensions \(d_i\) summing to \(r\), of measure
\[
 |\det C|\prod_i \frac{t_i^{d_i}}{d_i!},
 \tag{3.4}
\]
where \(C\) concatenates the difference columns. This follows by mapping the product of coordinate simplices linearly by \(C\). In particular the polynomial exists and the mixed coefficient is the sum of determinants in absolute value for the cells with every \(d_i=1\). If some subset of lists has joint direction span of dimension less than its size this coefficient vanishes. Lower-dimensional sums have zero ambient measure. These conclusions apply also to individual cells of a nongeneric lifting by repeating the generic argument on their lists.

Now use \(r\) copies of \(P\), giving height zero to points incident to the respective vertex and one to all others. Slope zero gives \(\sum t_iP_i\). For nonzero slope let \(F\) maximize \(u\cdot b\) on \(P\). If its arcs touch \(s\) vertices, at least \(s-1\) lists meet \(F\), and their maximizing points after lifting all lie in \(F\). But \(\dim F\le s-2\), since the arc span on those vertices has dimension at most \(s-1\) and the supporting value is strictly positive. Such a cell contributes zero. The coefficient for \((\sum t_i)P\) is \(r!\) times ordinary measure, proving the assertion. This argument computes the BKK mixed volume. Counting critical points of the given correlated system is a separate question. \(\square\)

**Other supports.** Formula (3.4) is a finite determinant algorithm even without strong connectivity. Enumerate pairs from each list, solve the equal-score equations for slope when the differences are independent, and require strict inequalities for the remaining points. Generic heights can be obtained by trying powers \(1,N,N^2,\ldots\) on the concatenated lists and skipping the finitely many roots of the dependence polynomials (one nonzero dependence per dependent choice). An empty derivative support gives no mixed term by convention. For volume alone use identical lists, or triangulate the actual Newton points by generic lower lifting. For a relative Ehrhart formula take each full simplex in affine dimension \(s\), cone its vertices as \(v_j=(b_j,1)\), and displace towards a common generic interior point of the cone over the polytope in its linear span. For a negative displacement coordinate in this basis impose \(0<\alpha_j\le1\), otherwise \(0\le\alpha_j<1\). Sum
\[
 \frac{\sum_{p=\sum\alpha_jv_j\ \mathrm{integral}} z^{p_{\rm last}}}{(1-z)^{s+1}}
 \tag{3.5}
\]
over the simplices. The displacement assigns each lattice point uniquely, and subtraction of nonnegative integer multiples of the rays gives exactly these half-open remainders. Their number per simplex is the determinant in its saturated span, since they represent the quotient by the ray lattice once each. Subtracting one vertex column from the others identifies that determinant with the relative normalized volume. This also handles a single point. For a singleton graph the constant-augmented body is a point.

### 3.2. The tight intervals

**Theorem 3.2.** Put \(n=qd+1\), \(d\ge1\). Let \(p_{a,d}(z)\) be the tree polynomial of (3.2) on the forward path of \(a+1\) vertices with jumps at most \(d\), with \(p_{0,d}=1\). Then
\[
 \begin{aligned}
 h_{I(n,d)}(z)
 &=\sum_{j=1}^n(-1)^{j+1}\frac nj(1-z)^{j-1}
   [x^{n-j}]\left(\sum_{a=0}^{n-1}p_{a,d}(z)x^a\right)^j,\\
 \operatorname{Vol}_{\Lambda}P&=n\,p_{n-1,d}(1).
 \end{aligned}
 \tag{3.6}
\]
In particular \(p_{a,1}=1\) and \(p_{a,2}=\sum_{b=0}^{\lfloor a/2\rfloor}\binom{a-b}{b}z^b\). Thus the volumes at widths one and two are \(n\) and \(n F_n\), respectively, with \(F_1=F_2=1\) and Fibonacci recursion.

**Proof.** The directed unit steps are the columns of the cycle incidence map \(\mathbb Z^n\to\Lambda\), onto with kernel \(\mathbb Z\mathbf1\) by the path basis and telescoping. Represent a lattice vector by its unique nonnegative unit-step heights of minimum zero. An arc is now a circular interval of one to \(d\) consecutive unit steps. We claim \(g\) equals the smallest number of such intervals covering the prescribed heights exactly. An integral optimum produces these heights plus a constant number of complete layers. Whenever all sites are covered, take an inclusion-minimal subcover of the circle. No selected interval contains another. At a common site unwrap the intervals there, which is valid since \(2d<n\). Among three through a site the leftmost and rightmost cover the middle, impossible. Hence all multiplicities are at most two. Every pairwise overlap is an interval, and each selected interval meets at most two others, since an overlap has to include one endpoint and there is no triple. Replace the subcover by all its nonempty pairwise overlaps. Their number is at most the original size by counting incidences. This removes exactly one layer without increasing cost. Iterating proves the claim.

Apply inclusion-exclusion to the events that a site has height zero. Fixing \(j\) such sites splits the heights into independent runs of lengths \(a_1,\dots,a_j\) with sum \(n-j\). No interval can cross a zero and the cost adds. Each run contributes \(p_{a,d}(z)/(1-z)^a\) by the path case of Theorem 3.1. Choosing a starting zero and then the ordered run lengths gives multiplicity \(j\) and \(n\) choices of start. Multiply the resulting cost series by \((1-z)^{n-1}\) to obtain (3.6). At one only the first term survives.

For width one each height costs itself. For width two partially order the \(a\) sites by \(i\prec j\) if \(i+2\le j\). For heights \(h_i\), set \(f_i=h_i+\max(\{0\}\cup\{f_j:j\prec i\})\). The maximum \(f_i\) is the largest chain sum by recursion, hence a lower bound on cost since each interval meets a chain at most once. Assign site \(i\) the last \(h_i\) integer colors ending at \(f_i\). Comparable sites share none, so each used color is a singleton or adjacent pair. This attains the bound. Thus height vectors of cost at most \(k\) correspond bijectively by the displayed recursion and its subtraction inverse to weakly order-preserving maps into \(\{0,\dots,k\}\). Order the sites by value breaking ties by increasing index. Each resulting linear extension is an increasing list with disjoint adjacent swaps, since only consecutive indices can invert and two overlapping inversions force an illegal third. Conversely any such swaps work. With \(b\) swaps there are \(\binom{a-b}{b}\) choices by removing the second position of each pair. The values increase strictly at those \(b\) descents and are weak elsewhere, giving \(\binom{k+a-b}{a}\) choices by subtracting preceding strict increases and counting weak sequences. Summing in \(k\) gives the stated numerator by the geometric series in \(a+1\) factors. The total swap counts satisfy Fibonacci recursion by inspecting the first site. \(\square\)

### 3.3. Arbitrary children and a closed cyclic transfer

**Theorem 3.3.** For \(D=G[H_i]\) and \(y\in\Lambda\), let \(P_i^+,P_i^-\) be the sums of the positive and absolute negative entries of \(y\) in block \(i\). Define \(c_i(k)\) to be the least sum of directed distances inside \(H_i\) matching \(k\) negative units to \(k\) positive units, respecting their multiplicities. Put \(c_i(0)=0\) and use infinity if impossible. With nonnegative integral outer arc counts \(R\) and their incoming and outgoing totals \(U_i,V_i\), the exact substitution law for (3.3) is
\[
 g_D(y)=\min_{U_i-V_i=P_i^+-P_i^-}
 \left\{\sum_{ij}R_{ij}+\sum_i c_i\big((P_i^- -V_i)_+\big)\right\}.
 \tag{3.7}
\]
For \(G=C_L\) take any integral solution \(a_{i-1}-a_i=P_i^+-P_i^-\), obtained by successive subtraction around the circle. Set \(R_{i,i+1}=a_i+b\) and minimize only over
\[
 \max_i(-a_i)\le b\le\max_i(P_i^- -a_i).
 \tag{3.8}
\]
In particular these data compute every dilation and volume of strong cyclic towers with arbitrary children by (3.2). To extract \(h_D\), for \(0\le k\le r\) count zero-sum vectors in \([-k,k]^n\) satisfying \(g_D(y)\le k\), then multiply the count series by \((1-z)^n\) through degree \(r\). The box suffices by (3.1).

**Proof.** Decompose a feasible integral flow into unit paths between signed demands and cycles by adjoining a source supplying negative entries and a sink receiving positive entries, following positive arcs and removing repeated-vertex cycles or full paths until empty. At most \(V_i\) negative units starting in the block can use paths leaving it. Thus at least \((P_i^- -V_i)_+\) must be paired internally, giving the lower bound. Conversely take exactly the indicated internal pairs. The remaining negative and positive units can be assigned to outgoing and incoming slots, respectively. The unused counts agree by balance. Put corresponding unused slots at the same arbitrary vertex of the child, and join each prescribed outer arc slot pair by completeness. This realizes exactly the claimed cost. For the cycle all solutions differ by a common shift, and beyond the upper endpoint all internal costs are zero while external cost increases. This proves (3.7)–(3.8). Even for a general outer graph the search for \(g\le k\) uses only \(\sum R_{ij}\le k\). \(\square\)

**Theorem 3.4.** For independent children of sizes \(h_i\ge1\) over \(C_L\), with cyclic indices and \([L]_z=1+z+\dots+z^{L-1}\),
\[
 h_D(z)=[L]_z\!
 \sum_{0\le j_i<h_i} z^{\sum_i j_i}
 \prod_i \binom{h_i-1}{j_i}
          \binom{h_i-1-j_i+j_{i+1}}{j_{i+1}} .
 \tag{3.9}
\]
A single enlarged class of size \(h\) gives \([L]_z(1+z)^{h-1}\) and volume \(L2^{h-1}\).

**Proof.** Let \(C_h(u,v)\) count block vectors possible with \(u\) incoming and \(v\) outgoing units. The positive and negative demands must equal \(u-s,v-s\) for some common slack \(s\ge0\). Since each signed coordinate contributes \(1+x/(1-x)+y/(1-y)\),
\[
 \sum_{u,v\ge0} C_h(u,v)x^uy^v
 =\frac{(1-xy)^{h-1}}{(1-x)^h(1-y)^h},
 \quad
 C_h(u,v)=\sum_{j=0}^{h-1}\binom{h-1}{j}\binom uj
                   \binom{v+h-1-j}{h-1-j}.
 \tag{3.10}
\]
The coefficient formula expands \(1-xy=(1-x)+x(1-y)\). The sum of \(z^{\sum_i R_i}\prod_i C_{h_i}(R_{i-1},R_i)\) over nonnegative counts on the cyclic arcs counts each vector at its minimum cost and at every further multiple of \(L\) above it, once each by (3.8) and independence. Multiply by \(1-z^L\) to obtain the cost series. After (3.10), each arc sum is
\[
 \sum_{m\ge0}\binom{m+b}{b}\binom ma z^m
 =\binom{a+b}{a}\frac{z^a}{(1-z)^{1+a+b}}
\]
by cancelling factorials, with \(b=h_i-1-j_i\), \(a=j_{i+1}\). Denominator exponents sum to \(n\). Multiplying by \((1-z)^{n-1}\) now yields (3.9). \(\square\)

| Support | Ehrhart numerator coefficients, in increasing degree | Normalized volume |
|---|---|---:|
| \(I(5,2)\) | \(1,6,11,6,1\) | 25 |
| \(I(7,3)\) | \(1,15,71,120,71,15,1\) | 294 |
| Independent cyclic classes \((2,2,1)\) | \(1,4,5,4,1\) | 15 |

### 3.4. Frobenius on the Ehrhart ring

For a strong graph as in Theorem 3.1 and a prime \(p\), use the graded subring of \(\mathbb F_p[\Lambda][T]\) spanned by \(X^yT^k\) with \(g(y)\le k\). Integral optimal flows show that \(T\) and \(X^{b_e}T\) generate it. Through grade \(q\) in a free graph the only product of these generators with exponent zero is the pure power of \(T\), since a nonzero nonnegative balanced arc multiset contains a cycle. At girth the first alternative products are exactly single shortest cycles by the same decomposition. This is a statement about the zero exponent, without asserting absence of other binomial relations.

**Proposition 3.5.** Frobenius multiplies \((y,k)\) by \(p\). The ring splits over its Frobenius image by exponent residues in \((\Lambda\oplus\mathbb Z)/p\), with the zero part exactly the image. More precisely for a residue \(\gamma\) its Hilbert series is
\[
 \sum_{T'\ \mathrm{retained}}
 \frac{z^{\sum_{j=0}^r d_j(T',\gamma)}}{(1-z^p)^{r+1}}.
 \tag{3.11}
\]
Use the basis \((0,1),(b_e,1)_{e\in T'}\) to write \(\gamma\). Choose coefficient representatives \(1,\dots,p\) on the edges pointing towards the root and \(0,\dots,p-1\) elsewhere, including the zero ray. These representatives are the \(d_j\).

**Proof.** Mixed binomial terms vanish modulo \(p\), and exponent residues are preserved by image multiplication. If all exponents are divisible, homogeneity of (3.3) allows division by \(p\), proving the assertion on the zero part. Each tree basis is unimodular by subtracting the zero ray and eliminating leaves. In the partition from Theorem 3.1 the extra coordinate is the nonnegative grade slack. Thus each allowed residue runs independently through the stated representatives plus nonnegative multiples of \(p\), proving (3.11). The same proof works with \(p^a\) for the \(a\)-fold iterate. \(\square\)

## 4. Critical algebras in arbitrary characteristic

### 4.1. Gluing before taking length

Let \(k\) be a field and \(R=k[\Lambda]\). We use the total critical length
\[
 J(W)=R/(D_iW:i\ne *),\qquad \mu_{\rm alg}=\dim_k J(W)\in\mathbb N\cup\{\infty\},
 \qquad D_i=x_i\partial_{x_i}.
 \tag{4.1}
\]
A unit ideal gives zero. Scaling derivatives by units does not change the ideal. The omitted derivative is minus the sum of the others in every characteristic. In characteristic zero for a finite scheme this convention sums the local Jacobian dimensions (Milnor numbers). In positive characteristic it counts scheme length over \(k\), including inseparability. It can differ from both the number of rational points and the BKK number. A constant shift does not change it.

For any substitution, in the coordinates of (2.4) write \(P=\sum K_{ij}z_j/z_i\). Use the following child algebra with free boundary data \(s_{ia}\), for all nonreference vertices,
\[
 \mathcal J_i=k[y_i^{\pm1},s_i]/(D_{ia}W_i+s_{ia}),\qquad
 J(W)=
 \frac{k[z^{\pm1}]\otimes_k\bigotimes_i\mathcal J_i}
 {(s_{ia}-D_{ia}P,\ D_{z_j}P\ (j\ne *))}.
 \tag{4.2}
\]
The symbols for pinned coordinates are suppressed. This is a tensor decomposition followed by identifying the boundary derivatives and imposing the base equations. Indeed the monomial coordinate change has a monomial inverse, hence gives an invertible integral transformation of logarithmic derivatives. Eliminating the \(s\)'s gives exactly (4.1). Iteration agrees with flattening, by eliminating the intermediate variables in either order. This works for all cross coefficients. In particular a zero unforced child algebra need not annihilate the composite. A single arrow has unit log derivative. Substituting it at one vertex of a strong cycle still gives a strong graph and a real critical point.

**Finite formula for all the lengths.** We give a terminating sum, also for heterogeneous cyclic towers with arbitrary internal coefficients. In (4.2) eliminate the \(s\)'s and replace every inverse by a fresh variable with the relation \(X_i X_i'-1\). One may instead use a single variable \(T\) with \(T\prod X_i=1\), replacing \(X_i^{-1}\) by \(T\prod_{j\ne i}X_j\). In the resulting polynomial list use graded reverse lexicographic order with fixed variable order (larger degree wins, at a tie the smaller last unequal exponent wins). Ignore zeros. Make polynomials monic. Repeatedly cancel a divisible leading monomial by a monomial multiple of a list member, stopping at zero or a leading monomial indivisible by the list. For each pair \(g,h\) with leading monomials \(a,b\), perform this reduction on
\[
   (\ell/a)g-(\ell/b)h,\qquad \ell=\operatorname{lcm}(a,b).
\]
Adjoin each nonzero result made monic, including its new pairs, until the queue is empty. Use the componentwise minimal exponent vectors of the resulting leading monomials as a set \(E_0\) in \(N\) variables. If \(0\in E_0\) the answer is zero. For each coordinate let \(D_i'\) be the least \(d>0\) with \(d e_i\in E_0\). If one is missing, the answer is infinity. Otherwise
\[
 \boxed{\displaystyle
 \mu_{\rm alg}=\sum_{F\subseteq E_0}(-1)^{|F|}
                   \prod_{i=1}^N(D_i'-\max_{a\in F}a_i)_+ .}
 \tag{4.3}
\]
The empty maximum here is zero. The empty-variable convention gives one for the zero ideal. For a degree filtration replace the count of the box left by each \(F\) by its polynomial enumerator \(\prod_i\sum_{j=\max_{a\in F}a_i}^{D_i'-1}z^j\). This filtration depends on the coordinates.

**Proof.** Reduction decreases a well order compatible with multiplication. An infinite sequence of new leading exponents would have no earlier member below a later one coordinatewise. In any infinite sequence of natural numbers there is an infinite nondecreasing subsequence, by taking a repeated value or successively larger values. Apply this successively to each coordinate to rule out such a sequence. Every processed pair difference has an expression with leading products strictly below \(\ell\), including the new member when needed. This property also holds for coprime leading monomials without reduction, by writing the difference as \((g-a)h-(h-b)g\). For any nonzero ideal element choose an expression as a sum of scalar monomial multiples of list members minimizing the largest leading product. If the terms at this maximum cancel, their sum is a combination of differences of two monic multiples with that product, each a monomial times a processed pair difference. Substitution lowers the maximum, impossible. Hence the leading exponent of the element dominates one in \(E_0\). Ordinary division, retaining irreducible terms and continuing, expresses each class in the monomials avoiding these upper orthants. They are independent by the leading-exponent assertion. This proves the infinite test and (4.3) by inclusion-exclusion. Graded order ensures the degree refinement.

In finite length, division gives all multiplication matrices. Over a splitting field, simultaneous generalized eigenspaces of the commuting coordinate matrices decompose the ring into local factors. Indeed use the coprime powers in one minimal polynomial at a time and Bézout projections, which are multiplication by idempotents. In each summand every coordinate differs from a scalar by a nilpotent, and these commuting nilpotents generate a nilpotent ideal by the pigeonhole principle. The residue is the field, and an element off the ideal inverts by a finite geometric sum. Thus the critical values with lengths are the eigenvalues of multiplication by \(W\) with algebraic multiplicity. On a finite field \(\mathbb F_Q\) the \(Q\)-Frobenius columns are the normal forms of \(X^{Qa}\) for the surviving monomials \(X^a\), since powering distributes over sums. This also computes its iterates. For a rational point count even in infinite length add \(X_i^Q-X_i\) before (4.3). The split simple factors of each of these polynomials give, by polynomial interpolation, one field per surviving tuple. These algorithms require only field arithmetic and zero tests on the supplied coefficients.

### 4.2. Intervals and a critical curve invisible to volume

For \(I(qd+1,d)\) let \(y_i=x_{i+1}/x_i\), indexed cyclically, with indices lifted to integers when taking consecutive products. The ring needs just \(n\) polynomial variables with the product relation. Define cut currents
\[
 R_i=\sum_{\substack{a,b\ge0\\a+b<d}}
             c_{i-a,a+b+1}\prod_{\ell=-a}^{b} y_{i+\ell},\qquad
 J=k[y_0,\ldots,y_{n-1}]/(\prod y_i-1,\ R_i-R_0\ (i\ne0)).
 \tag{4.4}
\]
Here the coefficient subscripts specify start and step length. A monomial for one step of length \(s\) traverses precisely \(s\) unit cuts. Thus the log derivative at vertex \(i\) is \(R_{i-1}-R_i\). The product relation makes each ratio a unit, and successive products reconstruct the pinned torus. This proves (4.4), so (4.3) with exactly this input is one all-\((q,d,k)\) dimension formula.

There is also a bounded-width version. For \(d\ge2\) use the initial window \(y_{1-d},\ldots,y_{d-2}\) and the common current \(t\). For \(i=0,\ldots,n-1\) solve \(R_i=t\) for \(y_{i+d-1}\). Its unique coefficient is \(c_{i,d}\prod_{\ell=0}^{d-2}y_{i+\ell}\), a unit for full support. Invert each new entry, equate the final window with the first, and impose the product relation on the first \(n\) entries. This is an exact presentation in \(2d-1\) localized variables by successive linear elimination. To apply (4.3) clear denominators and invert the product of all required numerators and denominators by one further variable. This keeps the variable count at most \(2d\) regardless of \(q\).

At width one \(J=k[t]/(t^n-\prod c_{i,1})\), \(W=nt\), so the length is \(n\). In characteristic \(p\mid n\) write \(n=p^a m\) with \(p\nmid m\). Over the algebraic closure the polynomial is a \(p^a\)-th power of a separable polynomial of degree \(m\), by differentiation, and \(W\) vanishes in the quotient. For unit coefficients and arbitrary width the constant ratios \(y_i=\alpha,\ \alpha^n=1\) give a closed subscheme with this same length \(n\) and \(W=n\sum_{s=1}^d\alpha^s\), by (4.4).

**Proposition 4.1.** The unit interval has infinite length over every field in each of the following ranges.

* \(\gcd(n,d+1)\ge4\).
* \(d=2,\ 5\mid n\).

**Proof.** Work in an extension field. In the first case put \(r=\gcd(n,d+1)\) and repeat a word of length \(r\) consisting of the roots with multiplicity of \(X^2-1\), then a transcendental scalar times the roots of \(X^{r-2}-1\). Both its sum and reciprocal sum are zero by the polynomial coefficients. Every length \(d+1\) window in the vertex coordinates \(x\) has both sums zero. Incoming and outgoing weights at a vertex are both \(-1\), by removing the self term. A coordinate ratio is transcendental.

For the second case take \(a\) transcendental and choose \(t^2=-1\). Put \(U=(1+a)(1+b)\) and choose a root \(b\) of \(abU=t(U-1)\), a quadratic with nonzero leading coefficient. None of \(b,U,U-1\) vanishes, by substitution. Repeat the following **ratio** word around the cycle,
\[
      a,\quad b,\quad -b(1+a)/(U-1),\quad -U,\quad -a(1+b)/(U-1).
 \tag{4.5}
\]
Its product is \(-[abU/(U-1)]^2=1\). The currents \(y_i(1+y_{i-1}+y_{i+1})\) all equal \(abU/(U-1)\). In the first two entries use \(U-1-a=b(1+a)\) and its interchange. At the third use \(1+b-U=-a(1+b)\), at the fifth interchange \(a,b\), and at the fourth use \(U-1-b(1+a)-a(1+b)=-ab\). This proves stationarity in all characteristics. In either construction a finite-dimensional algebra would force a polynomial relation on the transcendental ratio by linear dependence of its powers. \(\square\)

Thus even the explicit mixed volume \(n F_n\) need not count a zero-dimensional critical scheme. For another check, when \(h\ge2\) is the only nonsingleton independent class of a cycle, §3 gives \(L2^{h-1}\). The independent-class formula in §4.4 gives \(L s(h)\) instead, since there are consecutive singleton classes forcing a nonzero current.

### 4.3. Arbitrary children on a cycle

There is a smaller gluing algebra over a **single current** on the open part of the critical scheme. Use (2.4) for \(C_L[H_i]\), with nonzero constant coefficient \(a_i\) per join and \(U_i,V_i\) in the child gauges. Put \(Q_i=U_iV_i\). The log derivatives of the block scales equate the currents \(t_i=a_iV_iU_{i+1}z_{i+1}/z_i\). Call their common class \(t\). Define
\[
 \mathcal B_i=
 \frac{k[t^{\pm1},y_i^{\pm1},Q_i^{-1}]}
 {(D_{iv} W_i +t\,Q_i^{-1}D_{iv}Q_i)_{v\ne *}},
 \qquad
 J(W)[t^{-1}]=
 \frac{\bigotimes_{k[t^{\pm1}],\,i}\mathcal B_i}
      {(t^L-\prod_i a_iQ_i)} .
 \tag{4.6}
\]
Indeed inverting \(t\) makes every \(U_i,V_i\) a unit. The two joins meeting a child then contribute precisely \(t(DU_i/U_i+DV_i/V_i)\). Conversely the ratios \(z_{i+1}/z_i=t/(a_iV_i U_{i+1})\) reconstruct the pinned scales because their product is one. This proves an isomorphism of rings, including nilpotents. Two consecutive singleton classes force \(t\) invertible. In finite length the complementary factor is \(J/(t^m)\) for \(m\ge\dim J\), since the kernels of multiplication by successive powers stabilize by then, and the image and kernel of the stable power are complementary ideals. Indeed their intersection is zero by stabilization and the dimensions sum to the dimension of \(J\). On the image multiplication by \(t\) is invertible. For infinite length use (4.2)–(4.3) to avoid discarding the zero-current locus.

**An arrow inserted in a cycle.** Let every other child be a singleton, use unit coefficients, and put \(y=x_{\rm head}/x_{\rm tail}\) on the arrow. Then \(Q=(1+y)^2/y\). The equation is \(y(y+1)+t(y-1)=0\). The element \(y-1\) is invertible since \(y(y+1)\) is. Hence
\[
 J=\frac{k[y^{\pm1},(y^2-1)^{-1}]}
 {((-1)^L y^{L+1}(y+1)^{L-2}-(y-1)^L)},\qquad
 \mu_{\rm alg}=
 \begin{cases} 2L-1&\operatorname{char}k\ne2,\\
 L+1&\operatorname{char}k=2 .
 \end{cases}
 \tag{4.7}
\]
Indeed substitute the solved current into \(t^L=Q\). Away from characteristic two the displayed polynomial is nonzero at \(0,1,-1\), so division gives its full degree. In characteristic two localization cancels \((y+1)^{L-2}\), leaving \(y^{L+1}-(y+1)^2\), nonzero at zero and one. This computes the lengths even when the remaining roots are multiple.

### 4.4. Independent cyclic classes in every characteristic

Here is a closed dimension test for the unit potential on \(C_L\) with independent classes of positive sizes \(h_i\). Work over a field \(k\), with cyclic indices. Write \(A_i=\sum_v x_{iv}^{-1}\), \(B_i=\sum_v x_{iv}\), and \(W=\sum A_i B_{i+1}\). Define
\[
 s(h)=\sum_{a=0}^{h-1}\binom{h-1}a\,\mathbf1_{h-2a\ne0\ \mathrm{in}\ k},
 \qquad
 Z(h)\ :\Longleftrightarrow\ s(h)<2^{h-1}.
 \tag{J.1}
\]
Test all binary circular words \(t\) of length \(L\) with no adjacent ones. At position \(j\), if \(t_{j-1}=1\) require \(Z(h_j)\). Otherwise require that \((t_j,t_{j-2})\) belong to this list.

| Size | Allowed pairs |
|---|---|
| \(1\) | \((1,1)\) |
| \(2\) | \((0,0),(1,1)\) |
| \(\ge3\) | all four |

**Cyclic dimension formula.** If any word passes then the Jacobian algebra is infinite-dimensional. Otherwise its dimension, with all multiplicities, is
\[
 L\prod_i s(h_i).
 \tag{J.2}
\]

**Proof.** Pin one variable to one. Logarithmic differentiation gives all equations
\[
 x_{jv}^2 A_{j-1}=B_{j+1},
 \qquad A_{j-1}B_j=A_j B_{j+1}=f,
 \tag{J.3}
\]
the second set by summing the first after division by \(x_{jv}\). The omitted log derivative follows from their zero sum. At a solution with \(f=0\) in any extension field, let \(t_i\) detect \(A_i\ne0\). By (J.3) the flag of \(B_j\ne0\) is \(t_{j-2}\) and adjacent ones are impossible. Where \(t_{j-1}=1\), all entries in class \(j\) are signs times a common scalar and both sums vanish. This is exactly \(Z(h_j)\), including in characteristic two. At other classes the two flags have precisely the listed possibilities over an infinite sufficiently large extension field. For size two the sums differ by an invertible factor. In any size at least two simultaneous zeros are given by the full multiset of roots of \(X^h-1\), with multiplicity, by the first and penultimate coefficients. For size at least three impose \(\sum x_v=0\). The numerator \(\sum_v\prod_{w\ne v}x_w\) of the reciprocal sum is nonzero as a polynomial on that hyperplane, by setting one coordinate to zero and the rest nonzero summing to zero. Thus it can be nonzero with all coordinates nonzero as well. Inverting gives the other mixed pair. Both sums can be nonzero generically. Here a finite product of nonzero polynomials has a nonvanishing evaluation over an infinite field by induction on variables and the univariate root bound. An infinite extension can be obtained by adjoining an indeterminate and any required roots by successive irreducible factors.

Conversely, realize all classes where \(t_{j-1}=0\) independently, with arbitrary nonzero scale at each. Every remaining class has both neighbors among these, so choose its common scalar to square to \(B_{j+1}/A_{j-1}\), and use the balanced signs. This solves (J.3). There are at least \(\lceil L/2\rceil\ge2\) independent scales before quotient. A ratio of entries in two such classes takes infinitely many values, impossible in a finite-dimensional algebra since powers of each element would satisfy a fixed polynomial relation.

If no word passes, \(f\) is already a unit. Otherwise the proper ideal it generates lies in a maximal ideal (unions of chains of proper ideals are proper, so apply the maximal principle), giving a forbidden residue-field solution. Invertibility makes every \(A_i,B_i\) a unit. Write \(x_{iv}=r_i u_{iv}\), with the first \(u_{iv}\) in each block one, \(r_0=1\). Equations (J.3) force \(u_{iv}^2=1\) and give precisely the presentation
\[
 \sigma_i=\sum_v u_{iv}\ \text{invertible},\qquad
 f^L=\prod_i\sigma_i^2,\qquad
 r_{i+1}=f r_i/(\sigma_i\sigma_{i+1}).
 \tag{J.4}
\]
Indeed the recursion is consistent around the circle by the power relation and reconstructs all equations, since \(A_i=\sigma_i/r_i\), \(B_i=r_i\sigma_i\). Each normalized sign algebra localized at its sum has dimension \(s(h)\). Outside characteristic two this follows from the complementary idempotents \((1\pm u)/2\) in each coordinate, retaining precisely the nonzero sums. In characteristic two the algebra is the tensor product of dual numbers with variables \(u-1\), and \(\sigma^2=h\) makes localization either the whole algebra or zero, exactly as in (J.1). Adjoining \(f\) by a monic equation of degree \(L\) multiplies the dimension by \(L\) by polynomial division. This proves (J.2). \(\square\)

## 5. Periods, marked paths and analytic jumps

### 5.1. The enumerative correspondence

In §§5.1–5.3 use the arc potential without its optional constant. Pin one vertex coordinate to 1 and put \(m=n-1\). Exponents in the sum-zero lattice are written either in full or with that vertex omitted. For such an exponent \(a\) put
\[
 I_a(z)=[x^a]e^{zW}
 =\frac1{(2\pi i)^m}\int_{|x_i|=r_i}x^{-a}e^{zW}\prod_i\frac{dx_i}{x_i}
 =\sum_{u\in\mathbb N^E:\ Bu=a}\frac{z^{|u|}c^u}{\prod_e u_e!}.
 \tag{5.1}
\]
Here every \(r_i>0\). The circle integral kills every nonconstant character by direct integration. The exponential expansion is absolutely and locally uniformly convergent on that product of circles, so termwise integration proves both equalities and entireness. In particular the values at imaginary \(z\) are oscillatory periods. We call \(I_0\) the **graph I-function**, with exponential normalization. Its factorial regularization is
\[
 R(\lambda)=\operatorname{CT}(\lambda-W)^{-1}
 =\sum_{j\ge0}\operatorname{CT}(W^j)\lambda^{-j-1}
 \quad (|\lambda|>\max_{|x_i|=r_i}|W|).
 \tag{5.2}
\]
This specifies the graph mirror statement. The enumerative side counts integral flows with inverse factorial weights. A Gromov–Witten interpretation would additionally require a specified geometric target. For the distinction between Laurent periods and quantum periods of varieties see [Coates, Corti, Galkin and Kasprzyk](https://arxiv.org/abs/1303.3288).

Here are precise conversions to ordinary walks. A nonzero nonnegative integral circulation decomposes into directed simple cycles by following positive edges to the first repetition and subtracting the resulting cycle, then iterating. At imbalance \(a=e_j-e_i\), \(i\ne j\), add one edge \(j\to i\), decompose and remove this distinguished edge. Thus in degrees \(1,\ldots,q\) the zero component vanishes and the marked component counts paths from \(i\) to \(j\), with no factorial loss. No such walk repeats a vertex. In degree \(L\) the zero component is the sum of simple cycle weights, equivalently \(\operatorname{tr}(C^L)/L\) for \(C_{ij}=c_{ij}\) on arrows and zero elsewhere. This gives the first return of [Pillar 64, §2](../astra_datg64_directed_algebraic_ktheory_cyclic_homology_chern_allq/report.md). Arbitrary degrees have the following exact conversion **before** forgetting the edge marks.

For \(Bu=e_j-e_i\), allowing \(i=j\), restrict to the vertices used by the edges and the endpoints. Write \(d_v\) for the outgoing multiplicities and \(\tau_j(u)\) for the number of choices of one labeled outgoing copy at every vertex except \(j\) such that all chosen paths reach \(j\). Then
\[
 (C^k)_{ij}
 =\sum_{Bu=e_j-e_i,\ |u|=k}
 \tau_j(u)\prod_v (d_v-1+[v=j])!\,
 \frac{c^u}{\prod_e u_e!}.
 \tag{5.3}
\]
A zero tree count contributes zero. For a walk on labeled copies, the last exits away from \(j\) lead to \(j\), since their times strictly increase until arrival there. Fix these exits, order the remaining copies arbitrarily at each vertex, and take successive unused exits in order starting at \(i\). The imbalance forces the stopping vertex to be \(j\). Any leftover edges are balanced, so at any vertex with unused incoming edges some outgoing copy is unused. Following unused last exits would force an unused exit at \(j\), a contradiction. The number of lists is the displayed factorial product, and labeling the copies of each edge counts each ordinary walk \(\prod_e u_e!\) times. The empty walk uses the empty tree. Thus (5.3) holds even for disconnected supports.

### 5.2. Exact gluing and closed series

For any substitution, let \(w\) be the multiplicities on all cross edges and \(B_\times\) their incidence matrix. The full marked system satisfies
\[
 I_a^D=\sum_w \frac{z^{|w|}c_\times^w}{\prod w_e!}
      \prod_i I^{H_i}_{(a-B_\times w)|_{H_i}},
 \tag{5.4}
\]
where a component with nonzero coordinate sum is zero. This is (5.1) grouped by cross counts. It is associative since every edge has a unique first separating node, and finite in each degree.

On \(I(n,d)\), \(n=qd+1\), take unrestricted multiplicities \(u_{i,s}\ge0\) for \(2\le s\le d\). Put
\[
 h_j=\sum_{s=2}^d\sum_{b=0}^{s-1}u_{j-b,s},\qquad
 I_0=\sum_{u}\sum_{r\ge\max h_j}
 \prod_{j}\frac{(zc_{j,1})^{r-h_j}}{(r-h_j)!}
 \prod_{i\in\mathbb Z/n}\prod_{s=2}^d\frac{(zc_{i,s})^{u_{i,s}}}{u_{i,s}!}.
 \tag{5.5}
\]
Expand every long step into consecutive unit steps. The expanded flow has the same divergence and is balanced precisely when its unit counts are constant \(r\). This proves the parametrization. With unit weights the degree-\(L\) coefficient is \(n\binom{L+d-2}{d-1}/L\). A closed word of \(L\) steps wraps exactly once since \(Ld<2n\), so the deficits from step \(d\) sum to \(d-1\). Separators among \(L\) slots count these compositions, and the \(n\) choices of start count each cycle \(L\) times.

For \(C_L[H_i]\) with constant weight \(a_i\) on each complete join to the next child put \(U_i=\sum_{v\in H_i}x_v,\ V_i=\sum_{v\in H_i}x_v^{-1}\). Then
\[
 I_0=\sum_{r\ge0}\frac{(z^L\prod_i a_i)^r}{(r!)^L}
       \prod_i \operatorname{CT}_{H_i}\left((U_iV_i)^r e^{zW_{H_i}}\right).
 \tag{5.6}
\]
The total exponent in each block forces all cross powers equal. Each remaining factor has degree zero under block scaling, so one may take its child constant term. Each child contribution is explicitly a finite combination at fixed \(r\) of (5.1), with marks \(b-a\) of weights \((r!)^2/(a!b!)\) over two compositions \(|a|=|b|=r\). These formulas include arbitrarily nested and heterogeneous children. In degree \(L\) one adds the child counts and \(\prod_i(a_i |H_i|)\).

### 5.3. Differential equations, twisted complexes and reduction modulo primes

With independent parameters \(t_e=zc_e\), the period system obeys
\[
 \partial_{t_e}I_a=I_{a-b_e},\qquad
 B(t_e\partial_{t_e})_e I_a=aI_a,\qquad
 (\partial^u-\partial^v)I_a=0\quad(Bu=Bv).
 \tag{5.7}
\]
All three follow by termwise differentiation. The initial data are \(I_a(0)=[a=0]\), which with the shift equation determine every coefficient. For a single directed cycle with \(\theta=z\partial_z\),
\[
 \left((\theta/L)^L-z^L\prod_e c_e\right)I_0=0
 \tag{5.8}
\]
by (5.6). Equations (5.7)–(5.8) are period equations. The following also constructs a scalar polynomial differential equation for every specialization in characteristic zero.

Work over the coefficient field and take the Laurent polynomial module in \(x\) with polynomial coefficients in \(z\), times a formal symbol \(e^{zW}\) differentiated by the chain rule. Quotient this vector space by the sum of images of ordinary \(\partial_{x_i}\), and put \(g=e^{zW}/\prod x_i\). Suppose \(N\) of the classes \(z^a\partial_z^b g\), \(a+b\le D\), are independent. All their representatives differentiated by \(\partial_x^\alpha\), \(|\alpha|\le D\), are independent in the module. Indeed from a relation take a multi-index \(\beta\) of least total degree occurring, multiply by \(x^\beta\) and pass to the quotient. Moving the derivatives by the product rule kills every index except \(\beta\) and multiplies its terms by \((-1)^{|\beta|}\beta!\). All representatives so differentiated have \(z\)-degree at most \(2D\) and Laurent exponents in \([-1-3D,1+3D]\) in each coordinate. Thus
\[
 N\binom{D+m}{m}\le(2D+1)(6D+3)^m.
 \tag{5.9}
\]
This bounds \(N\) linearly, while there are quadratically many initial classes. The resulting nontrivial relation is a scalar equation since taking the coefficient of \(\prod x_i^{-1}\) kills ordinary derivatives. One can find a relation by increasing boxes for the orders, coefficients and polynomial primitives simultaneously and solving linear systems. The argument gives termination, without a minimality assertion.

For the chain version let \(\Omega\) be Laurent forms with basis the exterior products of \(d\log x_i\), and set
\[
 D_W=h\,d+dW\wedge,\qquad
 \nabla_s=\partial_s+h^{-1}\partial_s W,\qquad
 \nabla_h=\partial_h-W/h^2.
 \tag{5.10}
\]
Here \(s\) is any coefficient parameter and the connections invert \(h\). The complex uses polynomial \(h\), or its formal completion. The top cokernel is the Brieskorn module in this convention. Modulo \(h\) the complex is the cochain Koszul complex on the log derivatives, so reduction of the top cokernel gives the Jacobian quotient by right exactness. We make no freeness assumption. The differential squares to zero by \(d^2=0\) and antisymmetry. Multiplication by \(e^{W/h}\) formally conjugates \(D_W/h\) to \(d\) and both connections to plain partials, as is also verified by the product rule. Thus they are flat on localized cohomology. For a substitution write \(x_{iv}=y_i u_{iv}\), pin one \(u\) per block and one \(y\), and let \(P=W_\times\) be the sum of cross monomials. The unperturbed complex is the graded tensor product of the child complexes and the base form complex with differential \(h\,d_y\). Add \(dP\wedge\) to the total differential, \(h^{-1}\partial_s P\) to the coefficient connection and \(-P/h^2\) to the \(h\)-connection. This follows by the invertible monomial change and additivity of the phase. It gives a substitution formula before taking cohomology, including degenerations.

Finally put \(A_j=\operatorname{CT}W^j\) over a field of characteristic \(p\). For \(0\le b<p\),
\[
 A_{pj+b}=A_j^p A_b,\qquad
 \sum_{j\ge0} A_j T^j=
 \left(\sum_{b=0}^{p-1} A_b T^b\right)
 \left(\sum_{j\ge0} A_j T^j\right)^p .
 \tag{5.11}
\]
The exponents of \((W^j)^p\) are multiples of \(p\) and those of \(W^b\) have every coordinate of absolute value at most \(b\). Only zero pairs with zero. For \(p\le L\) the digit polynomial is 1, so every positive-degree ordinary moment vanishes. This includes the interval and tower formulas above and concerns integer moments prior to factorial division.

### 5.4. Exact jumps at the positive saddle and Fourier walls

Assume now that \(D\) is strong, \(n>1\), and the coefficients are positive. Let \(x_*\) be the positive critical point, \(p_e=c_e x_*^{b_e}\), \(\mu=\sum p_e\), \(H=\sum p_e b_e b_e^t\) in pinned coordinates. Hence \(\sum p_e b_e=0\) and \(H\) is positive definite. For unit \(u\in\mathbb R^m\) put
\[
 F_u(r)=\sum_e p_e(\exp(r b_e^tH^{-1/2}u)-1),\qquad
 B_j=\mathop{\rm avg}_{u\in S^{m-1}}
     [r^{2j}]\left(\frac{2F_u(r)}{r^2}\right)^{-m/2-j},\qquad
 K=\frac{|S^{m-1}|}{\sqrt{\det H}} .
 \tag{5.12}
\]
In particular \(B_0=1\). These are explicit algebraic coefficients for algebraic saddle weights. Indeed the average of a product of \(2k\) linear forms in \(u\) equals the sum over pairings of products of their scalar products, divided by \(m(m+2)\cdots(m+2k-2)\), and odd moments vanish. To see this, integrate the same product against the standard Gaussian. Completing the square gives generating function \(\exp(\|t\|^2/2)\), whose derivatives give the pairings. Polar coordinates and integration by parts in the radial integral give the displayed divisor. Here the scalar products are \(b_e^t H^{-1} b_f\).

For example, on the unit cycle \(C_L\), \(B_1=-(L+1)/(24L)\). Indeed the matrix \((b_e^tH^{-1} b_f)\) is the orthogonal projection onto the row space of the pinned incidence matrix, hence \(G=I-\mathbf1\mathbf1^t/L\) since the only flows are constant. For \(U_j=\sum_e (b_e^tH^{-1/2}u)^j\) and \(a=m/2+1\) the coefficient to average is \(-a U_4/12+a(a+1)U_3^2/18\). The fourth-moment pairing gives \(3\sum_e G_{ee}^2/(m(m+2))=3m/(L(m+2))\). For the sixth moment the numerator is
\(\sum_{e,f}(9G_{ee}G_{ff}G_{ef}+6G_{ef}^3)=6m(L-2)/L\)
since the rows sum to zero. Dividing by \(m(m+2)(m+4)\) and substituting proves the claim.

On the positive real log contour the density of the action \(W-\mu=t>0\) for log Lebesgue measure is
\[
 \rho(t)=\frac1{\sqrt{\det H}}\int_{S^{m-1}}
       \frac{r_u(t)^{m-1}}{F'_u(r_u(t))}\,dS(u),\qquad
 F_u(r_u(t))=t,\quad r_u(t)>0 .
 \tag{5.13}
\]
Indeed \(F_u\) is strictly convex with a minimum at zero and tends to infinity on every positive ray. The formula is the radial change of variables \(\log(x/x_*)=r H^{-1/2}u\). At zero \(F_u(r)=r^2/2+O(r^3)\) uniformly. The substitution \(s=\sqrt{2F_u(r)}=r+O(r^2)\) has a uniformly analytic inverse near zero. In the Taylor coefficient of \(s^{m-1+k}\) in \(r^{m-1}dr/ds\), change the coefficient contour back to \(r\). This gives
\([r^k](2F_u(r)/r^2)^{-(m+k)/2}\).
Odd coefficients cancel between \(u\) and \(-u\). With \(ds/dt=1/s\) we obtain the convergent germs
\[
 \rho(t)=K(2t)^{m/2-1}\sum_{j\ge0}B_j(2t)^j,\qquad
 \sigma(t)=K(2t)^{m/2-1}\sum_{j\ge0}B_j(-2t)^j .
 \tag{5.14}
\]

**Unmarked resolvent wall.** On the branch of (5.2) continued from real \(\lambda>\mu\), for sufficiently small \(t>0\),
\[
 R(\mu-t+i0)-R(\mu-t-i0)=-\frac{2\pi i}{(2\pi)^m}\,\sigma(t).
 \tag{5.15}
\]
To prove this take the integration radii \(x_*\). Equality \(W=\mu\) there forces every edge phase to be 1 by equality of real parts, hence every vertex phase is 1 by connectedness and pinning. The part off a small ball about this point is holomorphic near \(\mu\). Inside use angles \(rH^{-1/2}u\). The action deficit is \(-F_u(ir)\), and \(s=\sqrt{-2F_u(ir)}=r+O(r^2)\). In this coordinate the little radial segment can be taken along the positive real axis up to a fixed small radius. Indeed for real \(\lambda>\mu\) both poles of \(1/(\lambda-\mu+s^2/2)\) are on the imaginary axis. A connecting arc in the small sector about the positive axis stays bounded away from zero and contributes a holomorphic germ. The Taylor argument just given replaces \(B_j\) by \((-1)^j B_j\). Thus the singular part is
\((2\pi)^{-m}\int_0^\epsilon \sigma(v)\,dv/(\lambda-\mu+v)\).
Subtract the numerator at the pole and integrate the constant by logarithms to obtain (5.15). This proof also shows that the local branches are a holomorphic term plus an analytic multiple of \((\lambda-\mu)^{m/2-1}\), with an extra logarithm for even \(m\). Indeed divide each numerator power by the linear denominator, using a square-root variable for odd \(m\). The analytic series converge on a smaller disk since the input Taylor series converges on a disk larger than \(\epsilon\).

**Exponential period with a moving pole.** On the real log contour use the insertion \((W-\lambda)^{-1}\) and phase \(-W/h\), \(h>0\). Write the resulting integral as \(J(\lambda,h)\). For every \(a>0\),
\[
 \begin{aligned}
 J(\lambda,h)&=e^{-\mu/h}\int_0^\infty
     \frac{e^{-t/h}\rho(t)}{t-(\lambda-\mu)}\,dt,\\
 J(\mu+a+i0,h)-J(\mu+a-i0,h)&=2\pi i\, e^{-(\mu+a)/h}\rho(a).
 \end{aligned}\tag{5.16}
\]
The first identity follows from (5.13) off the cut, and the second from the same subtraction with the opposite sign. This is also a lateral Borel–Laplace jump. In our normalization \(t^{\nu-1+j}\) integrates to \(\Gamma(\nu+j)h^{\nu+j}\), \(\nu=m/2\), by scaling the defining gamma integral. Expand \(\rho(t)/(t-a)\) at zero after removing \(t^{\nu-1}\). Integrating a Taylor remainder on a short initial segment bounds it by a constant times the next gamma term, and the remaining contour is exponentially small. The two lateral integrals have the same formal series. The contour passing **below** the pole minus the one above gives (5.16).

For completeness, these contours may be rotated slightly off the positive ray. On compact positive action intervals the analytic inverse theorem in (5.13) is uniform by compactness. At infinity put \(b(u)=\max_e b_e^tH^{-1/2}u\). Balance, spanning and compactness give \(0<c\le b(u)\le C\). For real large \(r\), \(F_u(r)\) is bounded above and below by positive constant multiples of \(e^{b(u)r}\). The maximizing term gives the same lower bound on \(F'_u(r)\), since negative terms in the derivative are bounded. The first two derivatives on a complex unit disk about \(r\) are bounded by a constant times \(F_u(r)\). Taylor expansion therefore gives an analytic inverse on \(|t-F_u(r)|<\delta F_u(r)\) for a fixed small \(\delta>0\). Explicitly, solve for the increment by dividing by \(F'_u(r)\) and moving the quadratic remainder to the right. On a sufficiently small fixed disk this is a contraction into itself, and iteration converges uniformly to a holomorphic inverse. The overlapping inverses agree on the real ray. Together with (5.14) this gives an open sector with \(\rho(t)=O((1+\log|t|)^{m-1}/|t|)\) at infinity. Hence contour rotation and the tail estimates are justified. The pole is part of this observable. Merely replacing \(W\) by \(W-\lambda\) in (5.1) multiplies the result by \(e^{-z\lambda}\) and creates no jump in \(\lambda\).

Here are the specializations of (5.12)–(5.16) for unit weights. In the interval, \(p_e=1,\ \mu=nd\), and
\[
 \det H=\frac1n\prod_{k=1}^{n-1}
       \left(2d-2\sum_{s=1}^d\cos(2\pi ks/n)\right).
 \tag{5.17}
\]
The full Hessian is a symmetric Laplacian with kernel the constants. The vectors \((e^{2\pi i k j/n})_j\) diagonalize it by direct substitution. The pinned determinant is the product of nonzero eigenvalues divided by \(n\), since its adjugate is this product times the orthogonal projection onto constants, by diagonalization.

For \(C_L[H_i]\) with Eulerian children of sizes \(n_i\), set \(\kappa=(\prod_i n_i)^{2/L}\). Use constant block coordinates with successive ratios \(\kappa/(n_i n_{i+1})\), whose product is one. Each join carries total mass \(\kappa\) uniformly, proving balance. Write \(Q_i\) for the full unweighted child Hessian at 1. Then
\[
 \mu=\sum_i |E(H_i)|+L\kappa,\qquad
 \det H=\frac{L\kappa^{L-1}}{\prod_i n_i}
 \prod_i\det\left((Q_i+(2\kappa/n_i)I)|_{\mathbf1^\perp}\right).
 \tag{5.18}
\]
The child zero-sum spaces see precisely the shifted operators displayed. In the orthonormal block-constant basis the remaining operator is \(\kappa N^{-1/2}Q_{C_L}N^{-1/2}\), \(N=\operatorname{diag}(n_i)\). Deleting block \(i\) gives cofactor \(L\kappa^{L-1}n_i/\prod n_j\), since the tridiagonal cycle minor has determinants \(D_k=2D_{k-1}-D_{k-2}=k+1\) starting at \(1,2\). The unit kernel vector has entries \(\sqrt{n_i/n}\), so the adjugate argument gives (5.18). For arbitrary children use the balanced weights from §2 directly in (5.12). Thus the jump germs are specified to every order, even when the weights within a child vary.

**Two more unmarked walls on every tight interval.** For \(d\ge2\) put
\[
 \zeta=e^{2\pi i/n},\qquad
 \theta=\pi(d+1)/n,\qquad
 \lambda_k=\sum_{s=1}^d\zeta^{ks},\qquad
 p_{j,j+s}'=e^{-i\theta}\zeta^s .
 \tag{5.18a}
\]
Formula (5.15) holds at \(\lambda=n\lambda_1-e^{i\theta}t\) with the following replacements. Approach by \(n\lambda_1+e^{i\theta}(-t\pm i0)\) from the branch based in the exterior half-plane. Multiply the right side by \(e^{-i\theta}\) and compute \(\sigma\) with weights \(p'\), using the determinant square root continued from positive weights. Conjugating the parameters gives the corresponding formula at \(n\lambda_{n-1}\) with angle \(-\theta\) and the same upper-minus-lower convention in rotated coordinates.

On the unit torus \(W=x^*Ax\) with squared norm \(n\). The Fourier vectors are orthogonal by summing geometric progressions and diagonalize \(A\) with eigenvalues \(\lambda_k\). Hence \(W/n\) is a convex combination of these numbers. The unique maximizer of \(\Re(e^{-i\theta}\lambda_k)\) is \(k=1\). Indeed
\[
 e^{-i\theta}\lambda_1=\frac{\sin(d\pi/n)}{\sin(\pi/n)}>0.
\]
The ratio \(\sin(dx)/\sin x\) decreases strictly for \(0<x<\pi/d\), since \(x\cot x\) decreases on \((0,\pi)\) by differentiation. For \(\pi/d\le x\le\pi/2\) its absolute value is at most \(1/\sin(\pi/d)\), strictly less than its value at \(\pi/(2d)>\pi/n\). Apply this to \(x=\pi\min(k,n-k)/n\) to exclude every nonzero index other than \(\pm1\). The conjugate index has strictly smaller projection since \(0<\theta<\pi\). The zero index has projection \(d\cos\theta\), smaller term by term than \(\sum_{s=1}^d\cos(2\pi s/n-\theta)\) since each absolute angle is at most \((d-1)\pi/n<\theta\). Equality on the pinned torus therefore singles out the first Fourier vector.

Translate the angles to that vector and rotate by \(e^{-i\theta}\). The weights are balanced and have positive real parts because \(2(d-1)<n\). In the proof of (5.15) now use ordinary unit directions in the angular variables without the Hessian change. The radial change has initial derivative \(\sqrt{u^t H u}\) with argument strictly between \(-\pi/4\) and \(\pi/4\), so the contour deformation still works. The resulting coefficients are holomorphic in balanced weights with positive real parts. Indeed the angular Taylor coefficients average powers of \(u^t H u\) with the right-half-plane branch, uniformly on compact subsets. They equal (5.14) with (5.12) evaluated by the pairing rule, first for real positive weights by the two changes of radial variables and then throughout the convex domain by analytic continuation in each independent balance coordinate. The determinant cannot vanish there because the Hermitian part of \(H\) is positive definite, so its square root continues on this convex domain. The rotation of the resolvent supplies the indicated factor.

For cyclic substitutions with independent children of any sizes, multiplying the coordinates in block \(j\) by \(\omega^j\), \(\omega^L=1\), multiplies every edge character by \(\omega\). Thus \(R(\omega\lambda)=\omega^{-1}R(\lambda)\) by invariance of the circles and (5.15) rotates to all \(L\) critical rays.

### 5.5. Unmarked Stokes multipliers on cycles and heterogeneous towers

We give a separate Stokes calculation with **no moving pole**. Take unit weights on \(C_L\) with \(b\) of its children independent pairs and the other children singletons, in any cyclic order. Here \(n=L+b,\ m=n-1,\ \mu=L4^{b/L}\). The case \(b=0\) is also the interval of step bound one. Define
\[
 s=(\mu/\lambda)^L,\quad
 H_0(s)=\lambda R(\lambda),\quad
 P_b(X)=\frac{(1-X)^n}{(1-X^L)(1+X)^b},\quad
 \mu_j=\mu e^{-2\pi i j/L}.
 \tag{5.19}
\]
Use the branch at \(s=0\), and let \(v\) be its counterclockwise variation about 1, meaning the continued germ minus the original germ. Take the basepoint just to the right of 1, continuing to it above 1. At each \(\mu_i\) use the inward radial germ \(\phi_i(\lambda)=v(s)/\lambda\). These are nonzero by (5.15). The Laplace periods are
\[
 \mathcal L_i(z)=\int_{\mu_i}^{\mu_i+e^{i\theta}\infty}
                  e^{z\lambda}\phi_i(\lambda)\,d\lambda,
 \qquad \Re(ze^{i\theta})<0,
 \tag{5.20}
\]
with continuation from the inward germ as specified below.

**Chord formula.** On the ray from \(\mu_i\) through \(\mu_{i+k}\), \(1\le k<L\), take the counterclockwise detour minus the clockwise detour about the second point. Approach along the chord using the germ rotated from the inward radial direction inside the polygon's circumdisk. Use the target germ rotated inside the disk to the incoming side, then continued by the clockwise detour onto the outgoing tail. The jump of (5.20) equals \(S_k\mathcal L_{i+k}(z)\) on that tail, where
\[
 S_k=
 \begin{cases}
 (-1)^m[X^k]P_b(X),&2k<L,\\
 -[X^{L-k}]P_b(X),&2k>L .
 \end{cases}
 \qquad
 S_k=(-1)^{L-1+k}\binom Lk\quad(b=0,\ 1\le k<L).
 \tag{5.21}
\]
For \(b=0\) the last formula includes the diameter. For \(b>0\) we exclude diameters, where the ray also encounters a possible singularity at zero. These are lateral jumps of exponential periods of the unmarked scalar resolvent, with explicit choices of vanishing germs. They do not require choosing bases for a larger Gauss–Manin system.

**Proof.** The pair contribution in (5.6) is \(\sum_j\binom rj^2=\binom{2r}r\) by splitting a choice of \(r\) out of \(2r\). Hence
\[
 I_0=\sum_{r\ge0}\frac{z^{Lr}}{(r!)^L}\binom{2r}r^b,\qquad
 H_0=\sum_{r\ge0}\frac{(Lr)!}{(r!)^L}\binom{2r}r^b
                         \frac{s^r}{(L^L4^b)^r}.
 \tag{5.22}
\]
With \(D=s\,d/ds\), the quotient of successive coefficients gives
\[
 \left(D^m-s\prod_{a\in\mathcal A}(D+a)\right)H_0=0,
 \qquad \mathcal A=(1/L,\ldots,(L-1)/L,\underbrace{1/2,\ldots,1/2}_{b}).
 \tag{5.23}
\]
The equation has leading coefficient \(s^m(1-s)\), so continuation is possible along all paths avoiding \(0,1\). Indeed the equivalent first-order system on a disk avoiding these points has a fundamental matrix by successive integration from the center, its \(j\)th iterate bounded by the exponential series term \((M r)^j/j!\) for a coefficient bound \(M\) on radius \(r\). Uniqueness follows by the same bound on iterated differences. Subdivision into such disks also proves homotopy invariance.

Let \(T\) be the operator of positive continuation around 1 and \(P\) that around a circle enclosing both points counterclockwise, based at the chosen point. We establish
\[
 T=I+v\ell,\qquad
 \chi_P(x)=\frac{x^L-1}{x-1}(x+1)^b,\qquad
 \chi_{PT^{-1}}(x)=(x-1)^m .
 \tag{5.24}
\]
At 1 the coefficient of the derivative of order \(m-1\) is \(-\sum a=-m/2\). Substituting a Taylor series in \(s-1\), the coefficient multiplying its term of index \(j+m-1\) in row \(j\ge0\) is
\(- (j+m/2)(j+m-1)!/j!\).
Thus the first \(m-1\) Taylor coefficients are free. The recurrence involves only a bounded number of previous terms with bounded multipliers, since the polynomial differential coefficients have fixed degree and the divisor grows like \(j^m\). The series therefore converge by an exponential majorant. These solutions are fixed by \(T\). The remaining dimension has nonzero variation by (5.15), so \(T-I\) has rank one with image spanned by \(v\), proving the first claim.

At zero substitute \(s^t\sum_{j\ge0}a_j(t)s^j\) with \(a_0=1\) and
\(a_j/a_{j-1}=\prod_{a\in\mathcal A}(t+j-1+a)/(t+j)^m\).
The residual is \(t^m s^t\), so the first \(m\) derivatives of orders \(0,\ldots,m-1\) at zero give independent solutions, distinguished by leading log powers. Positive continuation has all eigenvalues 1. At infinity put \(w=1/s\). Up to an invertible factor the equation is
\(\prod_a(D_w-a)-wD_w^m\).
Now use ratios \((t+j-1)^m/\prod_a(t+j-a)\) and differentiate at each distinct \(a\) up to one less than its multiplicity. The initial residual is \(w^t\prod_a(t-a)\). All these series and parameter derivatives converge locally in the punctured unit disk on a chosen branch, by the ratio bound \(1+O(1/j)\) uniform near the indicated parameters. The powers and log powers distinguish the solutions. Thus \(P\) has eigenvalues \(e^{-2\pi i a}\) with the stated multiplicities. Finally the large loop is the product of two positive small loops joined by paths, as is seen by shrinking it around the two punctures with a thin connecting strip. Taking the loop at 1 adjacent to the basepoint shows that \(PT^{-1}\) is conjugate to a positive loop around zero. This proves (5.24).

Write \(d_T=\det T=(-1)^m\) by (5.24). The rank-one formula gives \(d_T=1+\ell(v)\) and \(T^{-1}=I-v\ell/d_T\), by expansion in a basis starting with \(v\). Consequently
\[
 \frac{(x-1)^m}{\chi_P(x)}
 =1+d_T^{-1}\ell((xI-P)^{-1}Pv)=P_b(1/x).
 \tag{5.25}
\]
Indeed factor out \(xI-P\) from \(xI-PT^{-1}\) and apply the same rank-one determinant. Expansion at infinity gives
\(\ell(P^jv)=d_T[X^j]P_b(X)\) for \(j>0\). Expansion at zero uses \(P_b(1/x)=d_T^{-1}P_b(x)\) and gives \(\ell(P^{-j}v)=-[X^j]P_b(X)\).

Inside the open circumdisk, away from zero, \(|s|>1\). Transport along the chord with the indicated endpoint rotations therefore acts by \(P^k\) if \(2k<L\) and by \(P^{k-L}\) if \(2k>L\). Indeed the argument of \(\lambda\) traverses the shorter angle and the argument of \(s\) traverses \(-L\) times that angle. For \(b=0\), \(P^L=I\) by the distinct eigenvalues at infinity and the pullbacks \(w^{j/L}/\lambda\) times power series are regular at zero. Either indentation of a diameter gives the same answer. The variation at the target is now \((T-I)P^r v=v\ell(P^r v)\) with the appropriate winding \(r\). This yields exactly (5.21), including the signs.

To pass to the integrals, near each endpoint (5.15) gives the varying germ as a power of exponent \(m/2-1\) times a convergent series with nonzero leading term. Every transported germ is a combination of the \(m-1\) analytic germs and the continued original solution, hence locally integrable by the same local calculation, with at most a logarithmic divergence for \(m=2\). At infinity (5.23) at \(s=0\) gives \(O((1+\log|\lambda|)^{m-1}/|\lambda|)\) on fixed rays and sectors of bounded argument. Thus the lateral contours may be deformed to the chord and the two small detours, whose own integrals vanish in the limit. Counterclockwise continuation equals a full positive loop followed by the clockwise detour. Only the outgoing difference remains, proving the jump. The initial germ expansion gives the ordinary asymptotic series times \(e^{z\mu_i}\) by exactly the gamma-integral estimate of (5.16). This identifies a Stokes jump between two exponential actions. No global unmarked Stokes matrix for every support is inferred from the local wall formula (5.15).

### 5.6. Resolvent continuation on arbitrary supports

There is also an exact series for the difference of **any two continuations of (5.2)** along specified paths in the ordinary locus. It supplies a general wall calculation even when the cycle formula (5.21) is unavailable. The construction uses only the coefficients of \(W\). Extra singularities in a nonminimal equation can be bypassed.

Here are the details so the definition of the paths and the initial germ do not presuppose a monodromy calculation. In (5.9) replace the exponential module by
\(\mathbb C[\lambda,x^{\pm1},(\lambda-W)^{-1}]\), the element \(g\) by \((\lambda-W)^{-1}/\prod x_i\), and \(z\) by \(\lambda\). Use the same quotient by ordinary coordinate derivatives. If \(N\) classes \(\lambda^a\partial_\lambda^b g\), \(a+b\le D\), are independent, the argument with \(x^\beta\) proves independence after taking all coordinate derivatives through order \(D\). Clear a common denominator \((\lambda-W)^{2D+1}\). Every term has \(\lambda\)-degree at most \(3D\) and individual Laurent exponents between \(-1-3D\) and \(-1+3D\). In fact each derivative hitting the denominator adds a derivative of \(W\) in the numerator and one denominator power, so the combined count of \(W\)-factors, including the clearing factors, is at most \(2D\). The differentiations shift each exponent by at most another \(D\). Thus
\[
 N\binom{D+m}m\le(3D+1)(6D+1)^m .
 \tag{5.26}
\]
The same quadratic-versus-linear comparison and finite-box search gives a scalar equation \(\sum_{j=0}^r a_j(\lambda)\partial_\lambda^j R=0\), \(a_r\ne0\). Integrating the derivative relation near infinity kills coordinate derivatives by single-valuedness on the circles. The order is positive since \(R\) begins with \(1/\lambda\).

Avoid the finite zero set of \(a_r\). Form the companion system \(Y'=C Y\) on the jet \(Y=(R,R',\ldots,R^{(r-1)})^t\), with shift entries one and last row \(-a_j/a_r\) in increasing order. Take a starting point \(\lambda_0\) in the domain of (5.2), outside the zero set. For a path \(\eta\) subdivide at points \(\xi_i\) so each piece lies in the disk centered at its starting point of radius strictly less than the distance to the zero set. Within a disk put
\[
 C_j=[u^j]C(\xi_i+u),\quad T_0=I,\quad
 T_{j+1}=\frac1{j+1}\sum_{b=0}^j C_bT_{j-b},\qquad
 P_\eta=\prod_{i\ {\rm last\ to\ first}}\sum_{j\ge0}
                    T_j(\xi_i)(\xi_{i+1}-\xi_i)^j .
 \tag{5.27}
\]
The empty zero set allows arbitrary finite radii. Compactness and uniform continuity give a finite subdivision. The disk existence and uniqueness proof in §5.5 applies to this rational system. Taylor comparison gives (5.27) with absolute convergence, including noncommuting factors. Hence for common endpoints the ordered jump is exactly
\[
 e_1^t(P_{\eta_+}-P_{\eta_-})
 \left(\sum_{\ell\ge0}
 \frac{(-1)^j(\ell+j)!}{\ell!}
 \frac{\operatorname{CT} W^\ell}{\lambda_0^{\ell+j+1}}\right)_{0\le j<r}.
 \tag{5.28}
\]
This follows by differentiating (5.2) on a smaller exterior domain and transporting the initial jet. For intervals and towers insert the coefficient sums (5.5) and (5.6) multiplied by \(\ell!\). In particular the formula compares two detours at any finite wall at ordinary endpoints. Equations (5.15)–(5.16) give explicit boundary limits where stated. Analytic continuation of the resolvent jet and a global basis of exponential thimbles are different data.

## 6. Matrix factorizations on the coupled torus

We work over \(\mathbb C\) in this section and set \(r=n-1\). The background for the constructions is [Orlov on singularity categories](https://arxiv.org/abs/math/0302304), [Dyckerhoff on generators](https://arxiv.org/abs/0904.4713) and [Dyckerhoff and Murfet on the residue pairing](https://arxiv.org/abs/1004.0687). We give proofs here, including the hypotheses needed for the trace calculation. All tensor signs are the super signs, so two odd operators on separate factors anticommute.

### 6.1. A gluing formula with free boundary variables

Write \(R\) for the coordinate ring in gauge \(x_n=1\), and \(f=W-\lambda\). We allow polynomial extensions and localizations of \(R\), using \(r\) for the resulting number of coordinates when applying the formulas to an extension. An object of \(\mathcal C(R,f)=\mathrm{MF}(R,f)\) is a finite \(\mathbb Z/2\)-graded projective \(P=P_0\oplus P_1\) with odd differential \(d_P^2=fI\). A morphism complex has differential
\[
  D(a)=d_Q a-(-1)^{|a|}a d_P.                                    \tag{6.1}
\]
We write \(H^0\) for the homotopy category, with parity reversal and negated differential as shift, and the usual block triangular differential on a cone. A superscript \(\natural\) permits images of idempotents. For \(f\ne0\) the following equivalence uses only the **full cross weight matrices** and the fiber potentials with vertex coordinates still attached.

For each outer edge \(i\to j\), decompose its coefficient matrix as \(\sum_s a_s b_s^t\) over the ground field, for instance by columns. With \(s\) now labeling all these terms, let
\[
 U_s=\sum_{v\in H_i}a_s(v)/x_v,\qquad
 V_s=\sum_{w\in H_j} b_s(w)x_w .
\]
Introduce four fresh variables \(P_s,Q_s,u_s,v_s\) per term. Put
\[
 F=\sum_i W_{H_i}-\lambda+
    \sum_s\left[P_sQ_s+u_s(P_s-U_s)+v_s(Q_s-V_s)\right].         \tag{6.2}
\]
Thus each fiber has only linear couplings to the auxiliary fields. For a rank-one block one pair of boundary sums suffices. The exact substitution rule is
\[
 H^0\mathcal C(R,f)^\natural \simeq
 H^0\mathcal C(R[P,Q,u,v],F)^\natural .                         \tag{6.3}
\]
The functor below is a quasi-isomorphism on morphism complexes. It also preserves Hochschild homology. Iterating (6.2) with new boundary variables works in every order. One can sum all edge terms first and then use the functor once per auxiliary pair. If \(W\) is identically zero because there are no edges, there are no cross terms and the gluing is simply the identity, even at \(\lambda=0\).

Here and below the zero category criterion is useful. Multiplication by \(f\) is null-homotopic by \(d_P/2\). For any derivation \(\partial\), multiplication by \(\partial f\) is null-homotopic by \([\nabla_\partial,d_P]\), where one differentiates in a finite free module containing \(P\) as a summand and projects back to obtain the connection \(\nabla_\partial\). The commutator is linear over \(R\), and differentiating the square proves the assertion. Thus the ideal \((f,\partial f)\) annihilates all morphism cohomology. If it is the unit ideal every object contracts.

**Proof of the categorical tools.** We first establish the singularity category formula for any nonzero nonunit \(f\) in the indicated rings. Let \(S=R/(f)\). Then
\[
 H^0\mathcal C(R,f)\longrightarrow
 D_{\rm sg}(S)=D^b(\mathrm{mod}_{\rm fg}S)/\mathrm{Perf}(S),
 \qquad P\longmapsto \mathrm{coker}(d_1:P_1\to P_0)                \tag{6.4}
\]
is an equivalence. Here are resolution-level details.

* These ambient rings are Noetherian. For polynomial extension, the ideals of possible leading coefficients in degrees at most \(j\), shifted to degree \(j\), increase and stabilize. Generators up to stabilization lift to a finite list reducing every polynomial in the ideal by leading degree. Localization and quotient preserve the finite generation property. Every ambient module has a projective resolution of length at most the number of ambient coordinates. Indeed, over \(R\otimes R\) the Koszul complex on the coordinate differences resolves the diagonal. Successive differences are non-zero-divisors after identifying earlier coordinates, since the resulting rings are localizations of polynomial rings. Exactness follows inductively by taking the cone of multiplication by the next element. As a resolution of right \(R\)-modules it splits successively from the projective quotient \(R\). Tensoring with any left module \(M\) therefore gives a resolution by finite sums of \(R\otimes_{\mathbb C}M\), free over the first factor.
* Use homological degree increasing to the left. The bounded derived category can be computed by bounded-below complexes of finite projectives with bounded homology. To see this, resolve a bounded complex \(X\) upwards by choosing finite free covers of the pairs \((x,p)\in X_i\oplus P_{i-1}\) with \(d x=\phi(p),\ d p=0\), using the two components as \(\phi_i,d_i\). Start with zero below the complex. This hits all cycles and lifts the witnesses for boundaries. Maps out of such a projective complex into an acyclic complex are null-homotopic by lifting to successive boundaries starting at the bottom. Applying this to cones gives lifting and uniqueness up to homotopy along quasi-isomorphisms. Conversely one can truncate above the homology by replacing the last retained term by its quotient by incoming boundaries.
* In the quotient by bounded projective complexes, morphisms are germs of chain maps in sufficiently high degrees, modulo eventual homotopy. Indeed, projection onto the brutal high tail has bounded projective kernel. An eventual map gives a morphism by cutting both tails at the same height and inverting the target projection. Raising the cut gives the same morphism. A homotopy lost at the cut leaves only a bottom component factoring through that bottom projective concentrated in one degree, hence zero in the quotient. Conversely passage to germs kills bounded complexes and inverts every map with perfect cone. A contraction of the cone in high degrees gives the inverse in its off-diagonal block by the equation \(dh+hd=1\). These constructions are inverse on maps and on inverted maps.
* A high tail starting in degree \(j\) resolves \(M_j=\mathrm{coker}(d_{j+1})\). The germ description therefore gives the direct limit of maps of these modules modulo projective factorizations, with transition by syzygy. In fact a module map lifts successively by projectivity, two lifts are homotopic by the same boundary argument, and a map factoring through a projective lifts through a complex concentrated at the cut. An eventual homotopy induces a map at each sufficiently high cut factoring through the preceding projective.
* Every such \(M_j\) has projective dimension at most one over \(R\) for large \(j\). In \(0\to M_{j+1}\to P_j\to M_j\to0\) the middle term is an \(S\)-projective, of ambient projective dimension at most one by \(0\to R\xrightarrow{f}R\to S\to0\) and passage to summands. Hence \(\operatorname{Ext}_R^i(M_{j+1},N)=\operatorname{Ext}_R^{i+1}(M_j,N)\) for \(i\ge2\), and iteration exceeds the ambient resolution bound. For clarity, this exact sequence of Ext groups follows by resolving the two ends and lifting the right resolution to the middle, taking at each stage the direct sum of the two chosen projective surjections and repeating on kernels. Applying Hom gives a degreewise split exact sequence of complexes and the connecting maps by lifting cycles. Vanishing of \(\operatorname{Ext}^2\) against every module makes the kernel of a finite free cover projective, since its \(\operatorname{Ext}^1\) vanishes, so a free cover of this kernel splits. In a finite projective presentation \(0\to P_1\xrightarrow{d_1}P_0\to M_j\to0\), multiplication by \(f\) factors through \(d_1\), producing \(d_0\) and both square identities by injectivity. This gives essential surjectivity up to shift.
* In any factorization both maps are injective before reduction. Modulo \(f\) they give an exact periodic resolution in positive degrees, since \(d_i a=f b=d_i d_{1-i} b\) implies \(a=d_{1-i}b\). Every map of cokernels lifts on \(P_0\), then uniquely on \(P_1\) for that lift by injectivity. The other square commutes after multiplying by the target \(d_1\), hence commutes. A lift of the zero map is null-homotopic by factoring its degree-zero part through that \(d_1\). A map through an \(S\)-projective factors through a finite free one and thus lifts through the contractible factorization \((d_1,d_0)=(f,1)\) in each coordinate. Conversely the degree-zero part of a boundary is \(d_1^Q h_0+h_1 d_0^P\). Its induced map factors through \(P_1/fP_1\). Thus stable maps are exactly homotopy classes. Taking one syzygy corresponds to shift on these periodic resolutions, so every transition in the direct limit is invertible. This proves full faithfulness. The tail of a block cone is the cone of the periodic maps in high degrees, proving exactness.

**Proof of (6.3).** It suffices to add \(uv\). Indeed write \(y=P_s-U_s, z=Q_s-V_s\). After subtracting \(U_sV_s\) the extra summand is \(y(u_s+V_s+z)+z(v_s+U_s)\), an invertible triangular change. Tensor with the rank-one factorization \(K=(u,v)\) of \(uv\) over \(\mathbb C[u,v]\). The new Hom complex is the old one tensored with \(\operatorname{End}K\). In the basis \(1,\epsilon,\iota,\epsilon\iota\) of exterior multiplication and contraction on one generator, the supercommutator differential sends \(\epsilon,\iota\) to \(u,v\) and acts by the graded product rule. This is the Koszul resolution of the constants. Tensor over a field preserves this equivalence by splitting off contractible pairs.

Put \(S'=R[u,v]/(f+uv)\). The element \(u\) is regular in \(S'\), by reducing a purported relation \(u a=(f+uv)b\) modulo \(u\) and using \(f\ne0\). Under (6.4) the tensor functor sends \(M\) to \(M[v]\) killed by \(u\). In fact its presentation matrix is
\[
 \begin{pmatrix}d_1&u\\-v&d_0\end{pmatrix}.
\]
Projecting the top row modulo \(u,d_1\) leaves a kernel isomorphic to the bottom projective \(P_1\otimes_R S'\). To check injectivity, \(d_1 a+u b=0\) implies \(a=d_0 t+u s\) by periodic exactness modulo \(u\), then \(b=v t-d_1s\) and the bottom component vanishes. The bottom projective disappears in the quotient. The operation \(M\mapsto M[v]\) is exact and carries perfect complexes to perfect complexes by the length-one resolution of \(S'/(u)\). It therefore describes the functor on objects also for complexes, since every object is a shifted high syzygy.

For any object on \(S'\), take successively cones of multiplication by \(u,v\). Both maps vanish in the singularity category by the derivative homotopies, so the object is a summand of the result. The first cone computes derived restriction to \(S'/(u)=S[v]\) followed by forgetting scalars, by the two-term resolution. The second similarly restricts to \(S\) since \(v\) is regular on \(S[v]\). Consequently the result is a bounded coherent complex \(N\) over \(S\) pushed forward with \(u=v=0\). This pushforward is itself the cone of \(v\) on \(N[v]\), hence belongs to the full image. This proves density up to summands. For a unit \(f\) the same argument uses \(S=0\) and gives the zero category. This proves the gluing rule.

### 6.2. The categorical trace of a finite critical fiber

For \(f\ne0\) let \(J=R/(\partial_1 f,\ldots,\partial_r f)\) and assume \(T=J/(f)\) is finite-dimensional. Write \(J_{(0)}\) for the part retained by inverting \(f-\alpha\) for all nonzero critical values \(\alpha\) of \(f\). Equivalently it is the summand on which \(f\) is nilpotent. With coordinate order fixed, ordinary two-periodic Hochschild homology satisfies
\[
 HH_*(\mathcal C(R,f))\simeq J_{(0)}[r].                         \tag{6.5}
\]
In particular one retains the local Jacobian rings, possibly thicker than \(T\). This trace concerns the LG category. Pillar 64 uses the truncated path algebra, whose Hochschild chains have a different differential.

**Reduction and generators.** A product of powers of finitely many linear factors in \(f\) vanishes in \(J\). Indeed the radical of the gradient ideal is a finite intersection of primes. Otherwise take a maximal counterexample among radical ideals by the ascending chain condition. If \(ab\) lies in it with neither factor in it, adjoining \(a\) and \(b\) separately and taking radicals gives two larger ideals whose intersection is the original, a contradiction. In the fraction field of each prime quotient all complex-linear derivations kill \(f\). If \(f\) were transcendental it could be included in a transcendence basis by adjoining independent elements from a finite generating set. Differentiation in \(f\) extends across each successive algebraic generator \(\xi\) with minimal polynomial \(p\) by the value \(-(\partial p)(\xi)/p'(\xi)\), since this respects the defining relation and the characteristic is zero. This contradicts the vanishing. Thus \(f\) is constant there. The product of the resulting linear factors is in the radical, as required. Coprime powers split by Bézout. Inverting the factors at all nonzero values leaves \(S\) unchanged and thus gives an equivalence by (6.4), also on both morphism parities. The remaining \(J\) is finite-dimensional by filtering by powers of \(f\), since every successive quotient is a quotient of \(T\). We work in this localization for the rest of the proof.

At each point \(p\) of the finite critical scheme take coordinates \(t_i=x_i-p_i\) and any expression \(f=\sum t_i g_i\). A point object is
\[
 K_p=\left(R\otimes\bigwedge \mathbb C^r,\
              \sum_i(t_i\iota_i+g_i\epsilon_i)\right),             \tag{6.6}
\]
where \(\iota_i,\epsilon_i\) contract and wedge. Its square is \(f\) by the exterior relations. It represents the residue field up to shift in (6.4). To verify this, let \(K_i\) be the exterior degree \(i\) over \(S\), \(d=\sum t_i\iota_i,\ h=\sum g_i\epsilon_i\). A resolution of the field has term \(\bigoplus_{i+2a=j,\ a\ge0} K_i\) in degree \(j\), with \(d\) keeping \(a\) and \(h\) decreasing \(a\) by one when \(a>0\). The square is zero. For fixed \(a\) the \(d\)-homology is the field in degrees \(i=0,1\) only, from reducing the ambient Koszul resolution modulo \(f\) using the exact sequence of multiplication by \(f\). The map \(h\) from degree zero to one induces the identity in these identifications, because \(d h(1)=f\) before reduction. Thus only the degree-zero field at \(a=0\) survives. Explicitly, for a cycle remove a boundary at its largest \(a\) whenever the leading component is \(d\)-exact. A leading class at \(i=1\) is removed using \(h\) from the next column. One at \(i=0,a>0\) cannot occur by the cycle equation in the preceding column. The high tail is precisely (6.6).

These objects generate under shifts, cones and summands. Take iterated cones of multiplication by all the derivatives on any object. By (6.1) and the homotopies, the object is a summand of the result. In (6.4) this is tensoring by their Koszul complex, whose homology on any complex is killed by those derivatives by exterior multiplication homotopies. Hence the homology modules are finite-dimensional. A commuting family of complex matrices has a common eigenline by restricting successively to eigenspaces. Induction on the quotient therefore filters the homology modules by point fields, necessarily at critical points of the fiber. Cutting a bounded complex successively at its top homology expresses it by cones of its homology modules in their degrees, proving the assertion.

**Trace calculation.** We describe the homological algebra of the calculation to specify which Hochschild theory is meant. For a small dg category \(C\) (take representatives), set \(A=C^{\rm op}\otimes C\). Use the derived tensor of the right and left diagonal modules
\[
 (P,Q)\longmapsto C(Q,P),\qquad (P,Q)\longmapsto C(P,Q)
\]
over \(A\) as the Hochschild complex. A derived tensor here is the direct-sum two-sided bar. In length \(j\) one tensors the right value at \(a_j\), the \(j\) successive arrow spaces from \(a_0\) to \(a_j\) in reverse listing, and the left value at \(a_0\), summing over objects. Use the internal differential times \((-1)^j\) and the alternating faces composing neighbors or acting on the ends, with tensor parity shifted by \(j\). Associativity cancels pairs of faces, and the internal differential commutes with each face before its length sign.

We use two elementary consequences. Objectwise quasi-isomorphisms preserve the bar tensor by filtering by length, since acyclic vector space complexes split, and every cycle has finite length. For a right representable module the augmentation to evaluation is an equivalence by inserting the representing identity as a new leftmost arrow. Its first face is the identity and all other faces cancel those of the original chain, giving the contraction of the augmented bar. The left version uses the other end. In particular, for a dg functor \(j:A\to B\) inducing quasi-isomorphisms on Hom, composition gives
\[
 B(j-,X)\otimes_A^{\mathbf L}B(Y,j-)\ \simeq\ B(Y,X)            \tag{6.7}
\]
when \(X\) belongs to the closure of the image under shifts, cones and homotopy summands. This holds first for an image by evaluation and then by those three operations. Also restriction along such a dense functor computes the same derived tensor for arbitrary modules. Indeed comparison of the restricted and unrestricted bars is an equivalence for right representables by the same argument, then for arbitrary right modules by their bar resolution. The latter replaces the left endpoint module of a two-sided bar by a representable with free endpoint, so its augmentation is an objectwise equivalence by identity insertion. Each successive length quotient is a sum of right representables tensored with vector space complexes. This proves comparison by finite truncation and union. Applying this to the two factors of the enveloping category proves the Hochschild invariance used in (6.3) and in the localization step. Closure in each variable suffices because the external representables tensor separately.

Apply (6.7) to \(C=\mathcal C(R,f)\), \(B=\mathcal C(R\otimes R,f(y)-f(x))\), with
\(j(P,Q)=P(x)^\vee\boxtimes Q(y)\). The graded dual has square \(-f\) by (6.1), and finite projectivity gives the Hom isomorphism by tensoring. The critical points for the difference are all pairs of critical points, since both factors have only critical value zero. Its Jacobian algebra is \(J\otimes J\). The objects \(K_p^\vee\boxtimes K_z\) are point objects at the pairs up to shift. Indeed the perfect exterior pairing by top coefficient identifies the dual exterior differential with a contraction and a wedge with one sign reversed, after the parity shift. More explicitly, for the functional \(F_a(b)=[\mathrm{top}]\,a\wedge b\) of parity \(|a|+r\), the dual differential gives
\(d^\vee F_a=(-1)^r F_{\sum_i(t_i\iota_i-g_i\epsilon_i)a}\).
This follows by the contraction Leibniz rule and by moving each wedge past \(a\). The tensor is the exterior construction for the concatenated list, with squared terms \(-f(x),f(y)\). Thus the generator argument applies.

Write \(t_i=y_i-x_i\) and \(f(y)-f(x)=\sum_i t_i g_i\), possible because the differences generate the diagonal ideal. Let \(\mathcal D\) be (6.6) for this list. For any \(E=j(P,Q)\), projection to exterior degree zero modulo \(t\) gives
\[
 B(E,\mathcal D)\simeq E^\vee|_{y=x}=C(Q,P),\qquad
 B(\mathcal D,E)\simeq E|_{y=x}[r]=C(P,Q)[r].                   \tag{6.8}
\]
The second projection uses top dual exterior degree. For the first projection the kernel is acyclic. In a cycle the lowest nonzero exterior component is a Koszul cycle for contraction by \(t\), and in degree zero lies in \((t)\). Remove it by the differential of a component one degree higher using Koszul exactness, then continue upwards. The other differential terms preserve or raise degree. For the dual projection use complementary degree. The projections are onto by projectivity and natural in the external factors. Consequently (6.7) with \(X=Y=\mathcal D\) identifies the Hochschild complex shifted by \(r\) with \(\operatorname{End}\mathcal D\) up to quasi-isomorphism.

To compute this endomorphism complex use the ordered products of the \(r\) wedges and \(r\) contractions as basis, by tensoring the one-coordinate basis. Their differentials are \(t_i,g_i\). Thus it is the folded Koszul complex on this list. Eliminating \(t\) first leaves the Koszul complex on the partials because \(g_i(x,x)=\partial_i f(x)\). Exactness in positive Koszul degree follows without a smoothness assumption on the critical scheme. For a finite quotient each coordinate satisfies a monic univariate polynomial \(b_i(x_i)\) in the gradient ideal, by linear dependence of its powers. The \(b_i\) have exact positive Koszul degrees by tensoring the univariate resolutions and localizing. Tensor their Koszul complex with the gradient complex. Resolving the \(b_i\) first gives no homology above degree \(r\). On the other hand each \(b_i\) acts null-homotopically on the gradient complex by its expression in the partials, so this tensor splits up to homotopy as the sum of shifts of that complex, including shift \(r\). Hence the gradient complex has no positive homology. Both eliminations here follow by filtering the bounded double complex by the other degree and removing exact extreme components. This proves (6.5).

### 6.3. The local Kapustin–Li pairing

Use fixed smooth coordinates \(z_1,\ldots,z_r\) centered at an isolated critical point of the fiber. On a torus one can take \(z_i=\log(x_i/p_i)\) as formal variables, using the formal inverse \(x_i=p_i\exp z_i\). Work over \(B=\mathbb C[[z_1,\ldots,z_r]]\), write \(g_i=\partial_{z_i} f\), and suppose \(B/(g)\) has finite length. The following residue convention fixes an overall orientation. Choose \(N\) large and \(A\) with \(u_i=z_i^N=\sum_j A_{ij}g_j\). Put
\[
 \operatorname{Res}_g(b)=[z_1^{N-1}\cdots z_r^{N-1}]\,b\det A .
                                                                    \tag{6.9}
\]
Such powers vanish in the quotient since successive multiplication by the maximal ideal on a finite-length module reaches zero. Indeed every simple quotient is killed by that ideal. The Koszul complex on \(u\) is exact in positive degrees by successive non-zero-divisors, and that on \(g\) is exact there by the double complex argument of §6.2. Two matrices \(A\) give chain maps \(K(u)\to K(g)\) lifting the same map of quotients and hence homotopic by successive projective lifting. In top degree their determinants therefore agree modulo \((u)\). Increasing the exponent can be implemented by multiplying each row by the appropriate extra coordinate power and preserves (6.9). The adjugate identity shows the functional kills \((g)\).

For classes \(a:P\to Q,\ b:Q\to P\) in morphism cohomology, take
\[
 \langle a,b\rangle_p=
 \operatorname{Res}_g\,\operatorname{str}_P
 \left(b\,\operatorname{Alt}\bigl(\partial_1 d_Q,\ldots,\partial_r d_Q\bigr)a\right).
                                                                    \tag{6.10}
\]
Here \(\operatorname{Alt}\) is the signed sum of the ordered products divided by \(r!\) and supertrace is even trace minus odd trace. The form pairs complementary parities summing to \(r\bmod2\) perfectly. At a Morse point with Hessian \(H\), this is evaluation of the numerator at the point divided by \(\det H\), by writing \(g=C(z)z\) with \(C(0)=H\) and taking \(N=1\).

**Proof of perfectness.** Finite projectives over this local ring are free. Lift a residue basis, which generates because a finite module \(L=\mathfrak mL\) vanishes by writing its generators as a matrix with entries in \(\mathfrak m\) times themselves and inverting identity minus that matrix. The free cover splits, and the kernel vanishes by the same argument. Put \(M=\operatorname{Hom}(P,Q)\) with differential \(D\). Its linear dual over \(B\) is \(\operatorname{Hom}(Q,P)\) by supertrace, as is seen on matrix units and by graded cyclicity. The odd operators \(h_i\) of left multiplication by \(\sum_j A_{ij}\partial_j d_Q\) satisfy \(Dh_i+h_iD=u_i\). Thus the two cohomologies have finite length.

Use the Čech complex with term \(B\) in degree zero and in degree \(s\) the sum of the localizations for each subset \(I\) of size \(s\), inverting all coordinates indexed by \(I\), with alternating restriction. Its only cohomology is in degree \(r\), the space \(E\) of finite sums of Laurent monomials with all exponents strictly negative. Indeed split each series by the set of negative exponents. For each proper set the subcomplex over the supersets contracts by removing a fixed missing index with its position sign. In the full set there are only finitely many terms, since exponents are bounded below. The coefficient of \(z_1^{-1}\cdots z_r^{-1}\) in multiplication identifies \(E\) with the continuous vector space dual of \(B\) for its maximal-ideal topology, by the dual monomial bases of finite truncations.

Tensor the Čech complex with \(M\) and use the total differential \(\delta+(-1)^sD\) in Čech degree \(s\). Projection to degree zero is a quasi-isomorphism because every positive column contracts internally by \(h_i/u_i\) for an inverted index. Projection of the last column onto \(E\otimes M\) with shift \(r\) is also a quasi-isomorphism. To justify the latter for periodic complexes, split each row linearly as the last cohomology plus contractible pairs for \(\delta\). In the kernel of projection, a cycle's highest Čech component is horizontally closed and can be removed by a horizontal preimage, producing only lower components. The first projection uses the reverse elimination by internal contractions.

The cohomology of \(E\otimes M\) is the complex vector space dual of the cohomology of \(M^\vee\). Here are details of the continuity issue. In a finite free power series module every submodule \(U\) is closed and its induced topology is its own maximal-ideal topology. Take finitely many elements whose lowest homogeneous terms generate the graded module of initial terms inside a polynomial free module, possible by the polynomial finite generation argument above applied to successive coordinate projections. An element in the closure of \(U\) can be reduced successively by these elements to orders tending to infinity. The coefficients converge to power series, expressing it in \(U\). If it starts at order \(j\), the coefficients have order at least \(j-c\), where \(c\) is the maximum degree of the chosen initial terms. This gives the topology assertion as well. Continuous functionals on such submodules thus extend by ordinary finite-dimensional extension after truncation. In particular dualizing the sequences for cycles and boundaries is exact. On finite-length cohomology every functional is continuous. This proves the duality claim, since \(E\otimes M\) is the continuous dual of \(M^\vee\).

For a closed \(a\) the explicit lift in the total complex has components
\[
 (-1)^{s(s-1)/2}
 \frac{h_{i_1}\cdots h_{i_s}a}{u_{i_1}\cdots u_{i_s}},
 \qquad I=\{i_1<\cdots<i_s\}.                                    \tag{6.11}
\]
The homotopy identities cancel the alternating restrictions one at a time. Any ordering of the coordinates gives the same induced class after orienting the last term by the permutation sign, since projection to degree zero is an isomorphism on cohomology. Averaging gives the alternating product, which pulls out \(\det A\) by multilinearity. Pairing its last component with \(b\) by the coefficient above yields (6.10) up to the fixed sign in (6.11). This proves both descent and nondegeneracy.

For a finite critical fiber these local calculations apply to the completed algebraic objects and give the direct sum pairing on their global Hom cohomology. To check this, the completions at the finitely many points preserve kernels and images on finite modules. In detail, for a submodule \(U\subset L\) and maximal ideal \(\mathfrak m\), the graded module \(\bigoplus_{j\ge0}(U\cap\mathfrak m^jL)t^j\) is a submodule of the finite module \(\bigoplus\mathfrak m^j L t^j\) over the Noetherian algebra generated by the finitely many \(\mathfrak m t\) generators over \(R\). A bound \(c\) for generator degrees gives \(U\cap\mathfrak m^jL\subseteq\mathfrak m^{j-c}U\) for \(j\ge c\). Thus the induced and intrinsic topologies agree. Taking compatible truncations in a short exact sequence remains exact, since the kernel truncations \(U/(U\cap\mathfrak m^j L)\) have surjective transitions, allowing successive correction of lifts. At a torus point the completed coordinate ring is the indicated series ring by Taylor expansion modulo every power. Finally a finite-dimensional module splits into its joint generalized eigenspaces by the coprime factors of the coordinate minimal polynomials. Completion at each point retains precisely its summand. This applies to Hom cohomology by the derivative homotopies and to the localized gradient quotient by §6.2.

### 6.4. Vanishing, cycles and a nonisolated acyclic example

| Potential with unit edge weights | Fiber | Categorical calculation over \(\mathbb C\) |
|---|---|---|
| A digraph with a source of outdegree one | every \(\lambda\) | zero |
| The directed cycle on \(L=q+1\) vertices | \(\lambda=L\alpha,\ \alpha^L=1\) | one Hochschild line in parity \(L-1\), residue denominator \(L\alpha^{L-1}\) in log coordinates |
| The cycle | other \(\lambda\) | zero |
| All four arrows from two sources to two sinks | \(\lambda=0\) | \(\mathbb C[c^{\pm1}]\) in each parity |
| The same acyclic graph | \(\lambda\ne0\) | zero |

For the first row the source log derivative is a negative Laurent unit. Even a gauged-away derivative is available as minus the sum of the others. On the cycle let \(z_i\) be its successive ratios, with \(\prod z_i=1\). Log stationarity equates all ratios, and the quotient \(\mathbb C[\alpha]/(\alpha^L-1)\) is reduced since the derivative is a unit there. In the independent first \(L-1\) log ratios the Hessian is \(\alpha(I+\mathbf1\mathbf1^t)\) by differentiating the last reciprocal product, with determinant \(L\alpha^{L-1}\) by the constant and zero-sum subspaces. These coordinates are unimodular relative to the vertex log gauge by successive multiplication of ratios. The assertions follow from (6.5) and (6.10).

There is an explicit nonzero open-string trace in every cycle dimension. At the critical point \(\alpha=1\), use centered independent log ratios \(t\) and write \(f=t^t C(t)t\) with \(C\) symmetric and \(C(0)=H/2\), by assigning each monomial of order at least two to a pair of its factors and symmetrizing. In (6.6) take \(g=C(t)t\). The operators \(k_i=\iota_i-\sum_j C_{ij}(t)\epsilon_j\) are closed by the exterior relations. At zero the derivatives are \(\gamma_i=\iota_i+\sum_j H_{ij}\epsilon_j/2\). The trace (6.10) with \(a=1,\ b=k_1\cdots k_r\) is
\[
 \frac{\operatorname{str}\bigl(k_1(0)\cdots k_r(0)
          \operatorname{Alt}(\gamma_1,\ldots,\gamma_r)\bigr)}{\det H}
   =(-1)^{r(r-1)/2}.                                             \tag{6.12}
\]
Indeed in a product of at most \(2r\) wedges and contractions, supertrace vanishes unless each index is both inserted and removed. An unpaired index cannot contribute to a diagonal coefficient, and for a missing index the two opposite parities cancel. Hence the trace of a product of \(2r\) linear forms is alternating by the scalar anticommutator relations. The coefficient determinant in the ordered contraction-then-wedge basis is
\(\det\left(\begin{smallmatrix}I&-H/2\\ I&H/2\end{smallmatrix}\right)=\det H\)
by block subtraction. The basis word contributes only on the empty monomial with sign \((-1)^{r(r-1)/2}\), proving the formula.

For the last graph gauge source coordinates to \(1,b\) and sink coordinates to \(c,d\). Then \(W=(1+b^{-1})(c+d)=uv\). The ring is
\(\mathbb C[c^{\pm1},u,v,(u-1)^{-1},(v-c)^{-1}]\).
Off zero the ideal \((u,v,uv-\lambda)\) is the unit ideal. At zero the rank-one factorization \((u,v)\) generates under cones, shifts and summands. In (6.4) every finite module \(N\) has the submodule \(uN\) killed by \(v\) and quotient killed by \(u\). Both quotient rings by \(u\) or \(v\) are localized polynomial rings, so their finite modules have finite projective resolutions by the dimension argument in §6.1. The two quotient rings as modules are represented by the given object and its shift. Its endomorphism algebra contains the scalar \(\mathbb C[c^{\pm1}]\) by a quasi-isomorphism, by the one-pair Koszul calculation in §6.1. The trace comparison of §6.2 reduces Hochschild homology to this Laurent algebra. Its diagonal has the two-term resolution by multiplication by \(c_2-c_1\), so tensoring with the diagonal gives zero differential and one copy in each parity. Indeed either this resolution or the free bar resolution computes the same tensor homology by projective lifting and homotopy uniqueness. There is no isolated-point residue denominator on this critical curve.

Thus acyclicity alone does not make the complex LG category vanish. In the opposite direction, at the positive saddle of a nontrivial strong graph with positive coefficients the local Hessian is nonsingular. The completed local trace pairing there uses (6.10) even if the same critical value has other, nonisolated, complex points. For a graph with no edges, \(W=0\) is constant. Away from zero everything contracts, and at zero (6.1) defines ordinary two-periodic complexes. Formula (6.4) explicitly excludes this zero polynomial.

### 6.5. Closed residues on cyclic substitutions by independent sets

Let the \(L\) classes have sizes \(h_i\ge1\) and unit cross coefficients. This time \(n=\sum h_i\). For \(\lambda\ne0\) set \(\rho=\lambda/L\). Use the normalized signs \(u_{iv}=\pm1,\ u_{i1}=1\), and put \(\sigma_i=\sum_v u_{iv}\). On this fiber the Hochschild space has only parity \(n-1\). Its dimension and each summand's log-coordinate residue denominator are
\[
 \begin{split}
 N_\lambda&=\sum_{0\le a_i<h_i}
   \left(\prod_i\binom{h_i-1}{a_i}\right)
   \mathbf1\left\{\rho^L=\prod_i(h_i-2a_i)^2\right\},\\
 \det H_u&=L\rho^{\,n-1}2^{\,n-L}
       \prod_i\prod_{v=1}^{h_i}\frac{u_{iv}}{\sigma_i}.           \tag{6.13}
 \end{split}
\]
This also applies when an extra positive-dimensional component lies on the zero fiber.

**Proof.** At stationarity the sums of arc weights across consecutive blocks are all equal by summing the derivatives in each block. Their common value on the fiber is \(\rho\). In the nonzero-current localization the normalized signs and current therefore have exactly the presentation (J.4). Over \(\mathbb C\) the signs split into points and the nonzero current roots are simple. Thus the fiber summands are reduced with one point per profile satisfying the product test. Choosing the \(a_i\) minus signs gives the first formula by (6.5).

For the second put \(p_{iv}=u_{iv}/\sigma_i\), so the entries in a block sum to one but may be signed. The weight of \(iv\to(i+1)w\) is \(\rho p_{iv}p_{i+1,w}\) by the block scalar recursion. For a log variation \(\xi\), set \(m_i=\sum_v p_{iv}\xi_{iv}\). Expansion of the edge squares gives
\[
 \rho^{-1}\xi^tH_u\xi=
 \sum_i(m_{i+1}-m_i)^2+
 2\sum_i\sum_v p_{iv}(\xi_{iv}-m_i)^2.                           \tag{6.14}
\]
Gauge \(\xi_{01}=0\) and use the coordinates \(m_i-m_0\) for \(i\ne0\) together with \(\xi_{iv}-\xi_{i1}\) for \(v>1\). The change has determinant one, by first forming internal differences and then adding linear combinations of them to the remaining anchor coordinates. The mean block is tridiagonal with diagonal two and neighboring entries minus one. Its determinant is \(L\) by the recurrence \(D_j=2D_{j-1}-D_{j-2}, D_0=1,D_1=2\). Each variance block before the factor two is \(\operatorname{diag}(p')-p'p'^t\), with the first entry omitted in \(p'\). Factoring the diagonal leaves determinant \(1-\sum p'=p_{i1}\) by multilinearity, since two columns from the rank-one term are dependent. This gives exactly (6.13), including singleton blocks by the empty determinant convention.

## 7. Two weighted girth criteria

Here all unmarked arc coefficients are **one**. The input for the first test is an induced strong support. The second uses a decomposition of an induced support and one specialization of each of several marked periods. Neither test accepts fitted arc coefficients or an arbitrary candidate law. In both tests the condition at exterior vertices is strict. This gives useful equality information and makes comparisons over *all* possible supports meaningful.

### 7.1. Common equality lemma

Suppose a probability \(p\) supported exactly on \(X\) satisfies \(M^tp\le\mathbf1\), strictly on \(V\setminus X\). Put \(M_X=I+q A_{XX}\). Then \(v\le1\), with equality iff
\[
 M_X^tp_X=\mathbf1,\qquad w_X=M_X^{-1}\mathbf1>0,\qquad
 q\,w_X(O(z)\cap X)\ge1\quad(z\notin X).
 \tag{7.1}
\]
The optimal column law in that case is unique, extended by zero. If all exterior row comparisons are strict, the row law is unique too. In particular a **positive** column law attaining one exists exactly in the equality case with \(X=V\).

Indeed pair an optimal column with the row certificate at equality. No mass can lie off \(X\), and every row in \(X\) binds. The congruence of §1 rules out zero entries in the inverse vector. Pairing again forces the column equalities on \(X\). Conversely the first two equations give unit mass by pairing, and the last completes feasibility. With strict exterior rows the same argument in the opposite direction forces any optimal row onto \(X\), where the transpose system is invertible. This proves (7.1), the support argument also used in [Pillar 64, §6](../astra_datg64_directed_algebraic_ktheory_cyclic_homology_chern_allq/report.md).

### 7.2. The Hessian test

Take a strong induced \(X\) of order at least two and its positive critical point. Use \(F=F^*\) from (2.2), \(\gamma=\max_e F_e\), and the normalized full log Hessian \(K=B_X\operatorname{diag}(F)B_X^t\). For any vertex \(j\) put \(S_j=I(j)\cap X\), \(k_j=|S_j|\), extending \(K\) by zeros. Test
\[
 \boxed{\displaystyle
 \frac{K_{jj}}2 + q\left(\frac{\mathbf1_{S_j}^t K\mathbf1_{S_j}}2+
                       \binom{k_j}2\gamma\right)\le1 }
 \quad\text{strictly for } j\notin X.
 \tag{7.2}
\]
This uses cut energies and a single extreme edge weight. At a Morse point the same normalized Hessian is obtained from the local residue denominator and quadratic derivatives of §6, since the residue of a function divided by the residue of 1 is its value at the point.

**Theorem 7.1.** Condition (7.2) implies weighted CH. Equality holds exactly when all the following are true.

1. Every interior comparison binds.
2. Every \(S_j\) for \(j\in X\) induces a tournament and every arc inside that set has weight \(\gamma\).
3. The inverse positivity and outside row conditions of (7.1) hold.

For positive attainment take \(X=V\). The laws are the inverse vectors, with row law \(K_{jj}/2\).

**Proof.** Let \(p\) be the outgoing marginal. By balance \(K_{jj}=2p_j\), and the cut energy of \(S\) equals twice the flow leaving \(S\). Hence
\[
 p(S)=\tfrac12\mathbf1_S^t K\mathbf1_S+
             \sum_{i,j\in S}F_{ij}
 \le\tfrac12\mathbf1_S^t K\mathbf1_S+\binom{|S|}2\gamma.
 \tag{7.3}
\]
Each unordered pair contributes at most one edge, by freeness. Equality in the bound requires exactly the stated tournament and maximum-weight conditions, including vacuous sets. Substituting proves dual feasibility, and (7.1) gives both directions. \(\square\)

The inequality can exclude a support even if its saddle marginal is optimal. In particular if every edge lies inside some incoming set on a successful equality support, all weights are equal, and balance forces the support to be Eulerian. More locally, on a unit potential a single full directed cycle of maximum-weight arcs forces all arcs to have that weight. Indeed the unnormalized weights telescope to product one on each cycle, and every arc is on a cycle.

### 7.3. A period test with a boundary insertion

Take a nonempty induced support \(X\) presented by a rooted substitution tree with singleton leaves. Every internal node has at least two children. Allow the one-node leaf, with its point law. At each internal node use its base graph \(G\) on the children. It must have \(N>0\) cycles of length \(L\), and each child must occur on one of them. Put
\[
 Z_G(h)=\frac{[z^L]\operatorname{CT}\exp(z\sum_{i\to j}h_i x_j/x_i)}{N}
       =\frac1N\sum_{\gamma}\prod_{i\in\gamma}h_i,\qquad
 b_i=(\partial_{h_i}Z_G)(\mathbf1).
 \tag{7.4}
\]
All cycles here are unrooted directed cycles. The equality follows from (5.1) and freeness. Thus \(Z_G\) is multiaffine, \(b_i\) is a visit probability and \(\sum b_i=L\). Use at every node the test
\[
 \boxed{\displaystyle b_j+\frac q2\, Z_G(1+\mathbf1_{I_G(j)})\le L
                 \quad(j\in G).}
 \tag{7.5}
\]
Descend with probabilities \(b_i/L\), multiplying along each root-to-leaf path. Write \(p_i\) for the resulting conditional probability law in the \(i\)-th child of the root, and \(p\) for the full law. For each exterior vertex \(z\) require the additional test on the **root** \(G\)
\[
 \boxed{\displaystyle Z_G\big((1+p_i(I(z)\cap H_i))_i\big)^q<2^L.}
 \tag{7.6}
\]
For a single leaf use \(2^{q[I(z)\cap X\ne\varnothing]}<2\), equivalently absence of every exterior exit. All tests are rational comparisons. The fixed base 2 is the one for which the supporting line through the first two positive integer arguments of the exponential passes through the origin.

**Theorem 7.2.** Conditions (7.4)–(7.6) imply weighted CH. Equality holds exactly under the inverse positivity and outside row conditions of (7.1) together with the following local requirements at **every** internal node.

* All comparisons (7.5) bind.
* For each vertex \(j\), each length-\(L\) cycle meets \(I_G(j)\) in one or two vertices.

Positive attainment is equivalent to these conditions with full support.

**Proof.** For the number \(t\) of predecessor visits in a uniformly sampled cycle, \(2^t\ge2t\) for nonnegative integers, with equality only at 1 and 2, by doubling from 2. Its mean is the sum of the \(b_i\) over predecessors. Thus (7.5) bounds the node loads of \(b/L\) by one. On substitution the load at a leaf in child \(i\) is
\[
       q\sum_{j\to i} b_j/L+(b_i/L)\,(\text{conditional child load}).
 \tag{7.7}
\]
It is at most the node load. All factors are positive, so all leaf loads are one iff all node bounds are exact with every indicated visit comparison sharp.

For an exterior head, sample one root cycle, then independently one leaf in each visited child under its conditional law. Let \(T\) count sampled predecessors. The left side before powering in (7.6) equals \(\mathbb E\,2^T\) by conditional independence, and \(\mathbb E T=L p(I(z))\). Convexity gives \(2^{\mathbb ET}\le\mathbb E2^T\), so (7.6) makes the exterior load strictly less than one. The single leaf is immediate. Apply (7.1). \(\square\)

**Tight calibration.** Both criteria give equality on \(I(qd+1,d)\). For (7.2) the weights are uniform and each incoming interval is transitive complete. For (7.5) all visits have probability \(L/n\) by rotation. Any length-\(L\) cycle wraps exactly once since \(Ld<2n\). Its gaps are at most \(d\), so it meets every interval of \(d\) consecutive vertices. Two consecutive gaps sum to at least \(d+1\), since the total deficit from all gaps being \(d\) is \(d-1\). Thus at most two vertices lie there. The identical proof applies independently at every interval node of a tower, where (7.7) and its outgoing counterpart give a positive tight pair. The first unfrozen period coefficient used here is also the first possible return degree in [Pillar 61, §4](../astra_datg61_directed_cluster_scattering_positive_geom_allq/report.md) and [Pillar 64, §2](../astra_datg64_directed_algebraic_ktheory_cyclic_homology_chern_allq/report.md). The period evaluation keeps multiplicities of visits to a specified set.

## 8. Strict separations on strong prime digraphs

A module is a set seen uniformly in each direction by each outside vertex. Prime means that every proper module has size at most one. Nonnormal means \(AA^t\ne A^t A\). For every \(q\) choose **any multiple** \(d\) of \(L\) with \(d\ge16L\), and put
\[
                  s=qd+1,\qquad h=2q+1.
 \tag{8.1}
\]
All intervals of labels below are inclusive and cyclic. Added vertices are mutually nonadjacent, with exactly the incidences specified.

**Family H.** Take \(X=I(s,d)\). Add three vertices with endpoints \(a=0,1,2\). The first two receive from \([a-d+2,a]\), the last from \(\{2\}\). Each sends to \([a+1,a+d+1]\).

**Family P.** In \(I(h,2)\) expand cell 0 to \(X_0=I(s,d)\), leaving all other cells singletons. Call this core \(X\). Add two vertices receiving respectively from \(X_1\cup(X_0\setminus\{v\})\) for \(v=0,1\) in internal labels. Both send to \(X_2\cup X_3\cup X_4\). Add one vertex receiving only from the internally labeled vertex 2 of \(X_0\) and sending to \(X_1\cup X_2\cup X_3\).

**Theorem 8.1.** Both families are strong, prime, irregular in each direction, nonnormal and free. Both have \(v=1\) with unique optimal laws. The verdicts hold over **all** admissible supports and, for the period test, all allowed decomposition trees.

| Family | Hessian (7.2) | Period (7.5)–(7.6) | Least dual denominator | Uniform dual on any subset |
|---|---|---|---:|---|
| H | yes | no | \(s\) | core only |
| P | no | yes | \(hs\) | none |

**Structure.** Both cores are strong and each added vertex has both incidences. In H each two-step passage through an added vertex advances between one and \(2d\) on the circle, and each ordinary step at most \(d\). A closed walk through such a vertex of length at most \(q\) cannot complete a turn. In P count external cell advances, ignoring steps internal to cell 0. Each passage through an added vertex advances at most four, positively, and each ordinary cross step at most two. Again \(2q<h\), while internal cycles obey freeness. These arguments apply also when several added vertices occur by starting the count at a core vertex. In both families an added vertex has indegree one and larger outdegree, proving nonnormality by diagonal entries. In H the core outdegrees include a row receiving no additional exit and one gaining an exit, since the small incoming intervals have proper union. In P an ordinary core vertex immediately preceding the expanded cell has outdegree at least \(s\), exceeding the added outdegree three. In both families other indegrees exceed one.

For primeness, first \(I(qr+1,r)\) is prime. Take a member \(u\) of a nonempty proper module with \(u+1\) outside. Every member hits \(u+1\), placing the whole set in \([u+1-r,u]\). Its earliest member \(w\) is the only one hit by the outsider \(w-r\), since \(2r<qr+1\). This proves the claim. Intersect a module with the core. In H the intersection is empty, a singleton or the core. In P its projection is a module of the base by testing vertices in missed cells. If all cells are met, an omitted core vertex sees a member in the next cell and misses one in the previous cell, impossible. In a single cell the intersection is a module there. Thus in either graph a full core intersection forces the whole graph since each added vertex distinguishes core vertices. If only one cell is met in P, a core member receives from two entire exterior core cells, while no added vertex does. In H a singleton core intersection receives from \(d\) outside core vertices, more than any added vertex. This excludes mixed proper modules. The whole expanded cell in P is distinguished by the last added vertex. Finally the added vertices have different incoming sets in the core. This proves primeness.

**The saddle laws.** In H give both players the uniform core law. In P use uniform base mass \(1/h\) split uniformly in cell 0. Core loads and scores equal one by substitution. In H each exterior row has score \(q(d+1)/s>1\), and each exterior column load is at most \(q(d-1)/s<1\). In P each exterior row scores \(3q/h>1\), and exterior loads are at most \(2q/h<1\). Hence (7.1) gives uniqueness. In particular the least denominators in the table follow from the smallest positive entries. Every successful support of either theorem must be exactly \(X\).

**The two verdicts.** In H each exterior incoming set still induces a transitive complete digraph, so (7.3) is sharp and (7.2) passes. In any presentation of the prime core by substitution the root has only singleton children, as each child is a module. At either larger exterior incoming set the period evaluation is at least \(2L(d-1)/s\) by \(2^t\ge2t\). This exceeds \(2^{L/q}\), since
\[
 L(d-1)/s=1+1/q-L^2/(qs),\qquad
 2^{1/q}\le1+2(\sqrt2-1)/q<1+5/(6q),\qquad s>6L^2.
 \tag{8.2}
\]
The middle inequality uses the convex chord on \([0,1/2]\), and the strict rational bound follows by squaring. The last inequality follows from \(s\ge16qL+1\) and \(q/L\ge2/3\). Thus (7.6) fails.

In P use the displayed interval tree. At the two larger exterior heads the sampled count is bounded by the visits to the two complete adjacent cells 0 and 1. That number takes values 1 and 2 by tight calibration, with mean \(2L/h\). Its exponential moment is \(4L/h=2+2/h<2^{L/q}\). Indeed \(2^{1/q}\ge1+(\log 2)/q>1+1/(2q)>1+1/h\), by integrating \(1/x\) on \([1,2]\). At the small head the count is at most one. Thus (7.6) passes. In contrast, every internal arc of \(X_0\) lies in the incoming set of the vertex of \(X_1\). Equality in (7.2) would make all those arcs maximal. They contain a full cycle, forcing every unnormalized weight one by §7.2. Balance is impossible since \(X_1\) has core indegree \(s+1\) and core outdegree two. This proves the separation. \(\square\)


### 8.1. Precisely which earlier tests fail

The comparisons here are at the level of the stated tests on the original graph. In particular we do not preselect a successful induced core for an earlier theorem and then add an unrestricted exterior dual check.

| Earlier hypothesis | H | P |
|---|---|---|
| Uniform dual on the whole graph | excluded | excluded |
| Pillar 28, Theorem 3, \(L_-\ge1\) | excluded | excluded |
| Pillar 49, Theorem 7, either test at budget equal to graph order | excluded | excluded |
| Same tests with arbitrary budgets and unit allowances | possible | excluded |
| Pillar 61, Theorems 8.1–8.3 | excluded | excluded |
| Pillar 64, Theorems 9 and 10, every coloring and projective | excluded | excluded |

**Proof of the comparisons.** Write \(N_D=|V|\). Every feasible probability dual is optimal since \(v=1\), and hence is the specified core law. Thus no everywhere positive dual exists. For Pillar 28 a positive doubly stochastic scaling \(S=\operatorname{diag}(u)M\operatorname{diag}(b)\) with \(m_i=\min_{j:M_{ij}>0}b_j\) gives \(p_i=u_i m_i>0\), \(M^tp\le\mathbf1\) by the column sums. If \(L_-=\sum p_i\ge1\), normalization gives a forbidden positive dual.

In [Pillar 49, Theorem 7](../astra_datg49_discrete_convex_analysis_murota_submodular_flows_allq/report.md), either test supplies integer masses \(0\le x_i\le u_i\) of total \(B\) under the chosen cell capacities. To recall why, the common flow network has cut bounds indexed by a partition into ports blocked on the first side, at their connecting edge, or on the second side, with corresponding rank, allowance and rank costs. For any cut, classify the ports whose first-side vertex is beyond the cut first, then those whose second-side vertex is before it, then the crossing ports. The two network contributions are at least the respective minimum costs of blocking those port sets. The partition bound therefore gives a flow of \(B\) by augmenting one unit at a time, since if augmentation stops the residual reachable set gives a cut of the attained capacity. In the winding version subtract \(B\) per signed wrap from arc costs. There is no negative circuit by the winding test and nonnegative original costs, so integral shortest labels from a new source give feasible prefix differences, including nonnegativity by the backward steps and total \(B\) by the wrap. In both cases the covers give \(x(I(j))\le\lfloor(B-u_j)/q\rfloor\). Thus \(x/B\) is the unique dual. Its least denominator must divide \(B\). In H, \(s<N_D=s+3<2s\). In P, \(N_D=h+s+2<hs\) by (8.1), ruling out even arbitrary allowances at every budget through \(N_D\). Unit allowances force \(B\le N_D\). For H one can take \(B=s\), allowances one everywhere and singleton cell capacities one on the core and zero elsewhere, with the uniform core placement. Indeed each incoming core count is at most \(d\), so these singleton covers meet the budget. Two identical networks with independent such port capacities and the same singleton intervals realize both tests. With arbitrary allowances and budgets **no strict exclusion from the general schema is possible**. Any rational dual \(x/B\) can be encoded by setting the allowances and singleton capacities to \(x_i\), since every singleton cover then meets the prescribed bound.

For [Pillar 61, §8](../astra_datg61_directed_cluster_scattering_positive_geom_allq/report.md) write \(k_j=|I(j)|\) on the full graph. The stable nonnegative tropical transfer \(\lambda\) must satisfy
\[
 (q-1)\lambda_j\ge1+qk_j-N_D+q\sum_{i\to j}\lambda_i,\qquad
 D_i=\sum_{i\to j}\lambda_j/k_j<1 .
\]
Thus \(h_i'=1+\lambda_i-D_i>0\) has total \(N_D\), and \(M^th'\le N_D\mathbf1\) since \(\sum_{i\to j}D_i\ge\lambda_j\) by the contributions from \(j\). This contradicts uniqueness. For the volume and derivative tests, the events on the cube used for the groups of columns are decreasing and each implies its group's load caps \(M^tu\le t\mathbf1\) on those columns. Their intersection has probability at least the product for each product density used there. In one dimension this follows by integrating the product of differences of decreasing functions over two independent arguments, then in higher dimensions by conditioning and induction. At \(v=1\) all the load caps together imply \(\sum u_i\le t\) by pairing with the optimal column law. For \(0<t<N_D\), the latter region contains a relatively open planar facet inside the open cube. It cannot equal the capped region, since the plane is not one of the finitely many load planes (coefficients \(1\) on the diagonal and \(0,q\) elsewhere). Indeed a finite union of proper hyperplanes cannot cover this facet, by the nonzero product of their restricted linear equations. The difference has positive measure by moving an excluded point slightly into the total cap. Every density in those tests is positive inside the cube. Hence the required product comparison fails. At \(t=N_D\) it would imply feasibility of the uniform dual by continuity.

For [Pillar 64, Theorem 9](../astra_datg64_directed_algebraic_ktheory_cyclic_homology_chern_allq/report.md) each selected cycle visits every color once. The test yields a feasible law giving equal mass to each of the \(L\) colors. To check the implication, on a cycle through a given head the load numerator is \(1+q=L\) by absence of chords. On a missing cycle with \(t\) marks it is \(qt\). For \(t=0,1\) the credits are \(L,1\). For \(t\ge2\) the charge there exceeds or equals \(qt-L\) since the difference is
\[
 (t-2)((q-1)(t-1)-2)/2+2\binom t3+R-1 ,
\]
where \(R\) counts runs, at least one at \(t=2\) and nonnegative otherwise. Averaging gives the asserted law. This is impossible since \(s\equiv1,\ hs\equiv-1\bmod L\), and neither denominator allows mass \(1/L\) on a subset.

For Theorem 10 there, write \(c\) for the nonnegative integer multiplicities, \(r=\sum c_i>0\). On each of their support and its complement the test uses \(a_j=(1+(M^tc)_j)/(r+1)\). It enforces mean at most one and, at sum \(T>1\) on a part of size \(l>1\), product at least \(((T-1)/(l-1))^{l-1}\), strictly on the exterior. Therefore every entry is at most one. Indeed a largest entry \(u>1\) bounds the product by \(u((T-u)/(l-1))^{l-1}\) by AM–GM, strictly decreasing above \(T/l\) by differentiation. The cases \(l=1\) and \(T\le1\) follow directly. Thus \(c/r\) must be the unique dual. Both families have exactly three exterior entries. Two are at least \(3/4\), since the unshifted loads \(q(d-1)/s\) and \(q(2s-1)/(hs)\) respectively are at least \(3/4\) by (8.1). All are at most one, and the third is at most \((1+q)/s<1/16\), since \(r\ge s\) and its unshifted load is at most \(q/s\). Hence \(T\ge3/2\) and the product is below \(1/16\le((T-1)/2)^2\), a contradiction. \(\square\)

These comparisons specify what the new conditions add. They do not exclude general minimax reformulations. The earlier corpus control CH.LevProbe.CycleCirculationDualControl concerns imposing a circulation marginal on a guarded dual. We make no assumption that a general dual admits such a representation. The Hessian test explicitly constructs a circulation on its chosen support and pays the remaining incoming costs by (7.3).


## 9. Independent reversal and the minimum marking needed for recovery

### 9.1. A period-preserving change of variables

Assume constant weights on each complete join, with arbitrary internal coefficients. Reverse any list of children, transposing their internal weights. The following data are unchanged under this operation.

1. All constant terms of powers of \(W\), even with a separate scalar per join and per child.
2. All endpoint-marked periods \(I_a\) whose exponent vanishes on the reversed children.
3. The positive critical value when the graph is strong and coefficients positive, and the entire critical scheme on the open torus set where the two sums of each switched block are nonzero, up to isomorphism respecting \(W\).

For the first two, expand by powers of joins in (2.4). In a switched child, incoming and outgoing totals must be equal, say \(r\), by total degree. Its contribution is \(\operatorname{CT}(U_iV_i)^r W_i^j\) in full child coordinates. Inversion exchanges \(U_i,V_i\) and transposes \(W_i\), preserving this coefficient. This is an all-orders identity, including every term of (5.6).

For the third use the involution on a switched child
\[
            x_v'\ =\ \frac{U_i}{V_i x_v},\qquad
 U_i=\sum_{v\in H_i}x_v,\quad V_i=\sum_{v\in H_i}x_v^{-1}.
 \tag{9.1}
\]
Both sums are unchanged, and the ratios invert. The map commutes with common scaling. It is a regular involution where defined, hence carries critical ideals into each other by the chain rule. Its real positive domain is the whole positive torus. It preserves the log volume form up to sign. Indeed on the internal log ratios its linear part is minus identity and the block scale changes by a function of ratios only, giving determinant \((-1)^{|H_i|-1}\) per switch. The positive log Hessian determinant is therefore also preserved at the critical point. No assertion at the indeterminacy locus is needed.

There is a tropical companion. On the polar of the augmented Newton body (3.1), replace each coordinate in a switched block by \(\max u_i+\min u_i-u_v\), taking extrema over that block. This involution preserves both extrema and reverses internal differences. It descends modulo constants, preserves the lattice, and commutes with positive dilation. Thus the **polar** Ehrhart functions agree for strong graphs. We distinguish this conclusion from a claim of unimodular equivalence of Newton polytopes. The independent reversal operation also appears in [Pillar 28, §8](../astra_datg28_directed_optimal_transport_sinkhorn_schrodinger_allq/report.md) for fixed-marginal data.

### 9.2. A Boolean family with exact game values

At every position on \(C_L\) put a star of \(k\ge2\) leaves, with the same labeled center at that position. Keep one position locked inward (leaves to center), and allow the other \(L-1\) positions to be independently inward or outward. Denote the graph by \(D_E\) for the set \(E\) of outward positions. Every graph is strong and free by projection, and §9.1 applies to the whole family. Write \(D^+=D_\varnothing\) and \(D^-=D_{\{0\}}\) with the locked position chosen different from zero. Their outdegrees distinguish the two graphs and also distinguish \(D^-\) from the opposite of \(D^+\). Indeed subtract the common external outdegree \(k+1\). The number of vertices of residual degree \(k\) is respectively \(0,1,L\) for \(D^+,D^-,(D^+)^{\rm op}\).

For an inward star the point masses at the center give value one. In an outward star the uniform laws on the leaves give value \(1/k\) by direct scores. Put \(a_i=1/k\) on \(E\) and 1 elsewhere. By (1.2) the following gives the exact answer, with cyclic subscripts,
\[
 x_{i+1}=(1-a_i x_i)/q,\qquad
 v_q(D_E)=\left(\sum_i x_i\right)^{-1}
         =\frac L{L+(1-1/k)\sum_{i\in E}x_i}.
 \tag{9.2}
\]
For a closed expression put \(b_j=-a_j/q\). Then
\[
 x_i=\frac{\sum_{\ell=0}^{L-1}\prod_{j=1}^{\ell} b_{i-j}}
              {q(1-\prod_j b_j)} .
 \tag{9.3}
\]
Indeed iteration gives (9.3), and the maps preserve \([0,1/q]\) with strictly positive image and composite slope of absolute value less than one. The composite has a unique fixed point there by the intermediate value theorem and the slope bound. The reverse recurrence gives the positive transpose solution. Pairing them shows equal sums, so normalization gives both optimal laws. Summing the recurrence proves the second equality in (9.2). In particular
\[
          v_q(D^+)=1>v_q(D^-).
 \tag{9.4}
\]
This difference survives identical periods in **every** order, equal positive saddle values and equal polar counting functions. In fact every nonempty \(E\) gives strict slack.

### 9.3. Three precise minimality statements

A minimum needs a specified observation model. We give three, each conditional on the unmarked data just proved common.

* **Block access on the Boolean family.** Allow arbitrarily high-order endpoint periods with marks supported on a chosen set of blocks. One must access **all \(L-1\) unlocked blocks**, even to decide equality in the worst case. Along the all-inward transcript an unaccessed block can be switched, preserving every answer by §9.1 while changing equality by (9.2). This also proves the adaptive lower bound. Conversely one degree-one coefficient \([z]I_{e_{\rm leaf}-e_{\rm center}}\) per unlocked block is its outward bit. This is sufficient by (9.2). For the pair alone the sharp count is one.
* **Order of a boundary insertion on arbitrary graphs.** In full vertex coordinates allow polynomial insertions in \(U=\sum u_i x_i,\ V=\sum v_j/x_j\), counting each linear factor as one, and take total constant terms. A nonempty monomial insertion of degree one has zero period in every order by total exponent. Degree zero is blind by (9.4). At degree two,
\[
 [z]\operatorname{CT} U V e^{zW}=\sum_{i\to j}c_{ij}u_i v_j .
 \tag{9.5}
\]
Indeed the exponent equation forces this ordered pair, since arcs are loopless. Hence bidegree \((1,1)\) recovers the entire support for nonzero coefficients and suffices universally. The insertions are considered with all formal coefficients available. This threshold is a degree in the specified boundary library.
* **A single scalar specialization.** With unit weights one fixed evaluation of (9.5) suffices at each labeled order \(n\). Number vertices from zero and use \(u_i=2^{ni}\), \(v_j=2^j\). The resulting integer has distinct binary positions \(ni+j\), so it recovers all arrows by division with remainder. Zero additional scalars are insufficient by (9.4). This last observation is a count of scalars with unrestricted precision and makes no claim of bit compression.

These conclusions also show why a marked endpoint can matter before any unmarked return exists. From the recovered support one may evaluate (1.1) exactly by intersecting the finitely many bounding hyperplanes for \(w\) and the minimum score variable, with \(0\le v\le q\). Indeed an optimum of the resulting compact polytope has an optimal point with maximal active rank. If this rank is deficient, move in a nonzero direction annihilating the active rows. Both small signs are feasible, so the objective is constant along the direction. Continuing to the first new face increases the rank, impossible. Thus ordinary rational elimination suffices.

## 10. Verification and scope

The [standalone verifier](verify_astra_datg75.py) uses Python integers, finite-field residues, exact polynomial dictionaries and rational numbers. It reads no project files. Run from the repository root with assertions enabled.

```bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg75_directed_tropical_mirror_symmetry_lg_models_allq/verify_astra_datg75.py
```

| Calculation | Independent checks in the script |
|---|---|
| Critical geometry | Two cycles sharing a vertex at distinct valued heights, all nontrivial cuts through \(q=6\), residual supply inequalities, heterogeneous potentials and weighted path expansion through \(q=8\). |
| Newton bodies | The §3 table, enumerated trees versus gap sums and transfer coefficients, direct small dilations, independent mixed cells of the actual derivative supports, matching costs versus direct flows, and residue classes for (3.11). |
| Critical schemes | Leading ideals and monomial counts in characteristic zero and finite characteristic, recurrence reconstruction, the two positive-dimensional constructions, normalized sign algebras through size five, and exhaustive small tori. The two identities in (4.5) after clearing denominators have degree at most ten in each parameter. The full eleven-by-eleven grid proves those polynomial identities by successive univariate interpolation. |
| Cyclic gluing | Polynomial localization in (4.7) for \(3\le L\le14\) over primes \(2,3,5,7\), compared with direct torus solutions whenever \((p-1)^L\le10000\). The binary-word test is checked against the observed zero-current patterns, with equality on the listed samples over \(\mathbb F_7\). |
| Periods and walls | Full Laurent powers versus last-exit trees, winding and join sums, digit congruences, Hessian minors, formal radial inversion, Fourier exponents, Taylor transport, hypergeometric recurrence and both expansions of the rank-one variation for \(3\le L\le11,\ 0\le b\le L\). |
| Factorizations | Auxiliary polynomial and tensor squares, the acyclic critical curve, cycle inverses and exterior-algebra traces through rank eight, and signed Hessian determinants against direct integer minors. |
| Separations | Exact inequalities for \(2\le q\le40\), \(d=16L,19L\). Both full graphs at \(d=16L\) for \(2\le q\le6\), both saddle inequalities, marked cycle sums by deficit recursion, and 248,963 unordered pair closures across the two families at \(q\in\{2,5\}\). The closure adds vertices distinguishing a pair and stops early only upon containing a pair already proved to force the entire graph. Every module containing the original pair must contain its closure. |
| Recovery | All switch patterns with one locked position for \(2\le q\le8\) and \(k\in\{2,4\}\), totaling 1,016 expanded graphs. Both lifted laws, degree profiles and decoding are tested. Separate checks compare child moments, full small Laurent powers through degree six, endpoint insertions, the positive involution and its polar counterpart. |

**Recorded run.** GNU time measured **7.52 seconds** elapsed and **19,736 KiB** peak resident memory for the command above. Exit status was **0**, standard error was empty, and the destination contained **zero** bytecode caches or compiled Python files. A separate syntax-tree check found no floating-point or complex constants and no true-division operators. The timings describe this run only.

The finite tests check coefficients and instances. The proofs carry the quantifiers, the analytic continuations and the categorical equivalences. Formula (4.3) for general inputs is an exact terminating computation, with no assertion of a small running time. The mirror here is the enumerative correspondence (5.1)–(5.7). The positive wall, interval Fourier walls, specified Laplace jumps and continuation rule have different domains. In particular the closed scalar chord multipliers of §5.5 cover cycles and the indicated independent-pair substitutions, with the diameter qualification there. We do not deduce a global unmarked Stokes matrix for arbitrary children, or identify the graph periods with the Gromov–Witten theory of an unspecified variety. The two sufficient conditions in §7 are separated from the named tests in §8. No claim of bibliographic priority or proof of unrestricted CH is made.
