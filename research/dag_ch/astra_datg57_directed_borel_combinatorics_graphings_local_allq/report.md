# Directed Borel combinatorics and the local limits of the girth game

**Directed Algebraic and Topological Graph Theory · Pillar 57 · Every integer \(q\ge2\)**

## Abstract

A probability on the rows of a finite digraph has two useful infinite analogues. One is a probability on the component of a specified root. The other is a density of feasible packing mass per vertex. The first admits a bounded-radius Borel construction on every infinite locally finite component. Making these probabilities nearly independent of the root along edges characterizes measured hyperfiniteness. The second satisfies exact measurable duality and is continuous under locally finite Benjamini–Schramm convergence. At bounded degree its worst possible ambiguity at radius \(r\) is of order \(1/r\), even among strong prime digraphs. We give matching examples with a common kernel rule and equal minimum feedback counts.

At fixed cutoff the unscaled game has a different behavior. A component of diameter \(D\) in a graph of value \(v\) consumes **strictly more** than \((D+1)v/(2q)\) of any maximizing probability. Thus sufficiently large balls recognize equality with one. No growing sequence with locally finite limit can retain that value. We give a moving-cutoff separation and distinguish the information carried by exact balls, finite lists of motifs and stable color refinement.

Two finite packing criteria use the ranks of independent labels at competing tails and the propagation of forced zero coordinates across a partition. A third uses the spacing of returns to an external vertex. On the descriptive side a single decoration of the shift realizes simultaneous sharp gaps for dichromatic colorings and quasi-kernels, with explicit feedback costs and fractional optima. Throughout, **unrestricted Caccetta–Häggkvist remains open**.

## 1. Three normalizations

Write \(O(x),I(x)\) for the open successor and predecessor sets, \(A_{xy}=1_{x\to y}\), \(M=I+qA\) with identity matrix \(I\), and \(g=q+1\). All digraphs are simple, loopless and nonempty. The condition \(\mathrm{QFree}(q)\) excludes closed directed walks of lengths \(1,\ldots,q\), equivalently directed cycles of those lengths by shortening at a repetition. It implies orientation. Balls and components use the underlying undirected graph and keep the full induced directed relation. A strong graph has directed paths in both directions between every pair. A module is a set whose members have identical incoming and outgoing incidences with every outside point. A prime graph has no proper module of size at least two.

For a finite graph of order \(n\), set
\[
 v_q=\max_{w\in\Delta}\min_x(Mw)_x
     =\min_{p\in\Delta}\max_y(M^\top p)_y,\qquad
 a_q=\frac{1}{n v_q}.
 \tag{1}
\]
Here \(\Delta\) denotes the probability simplex. For the equality, if the convex hull of the rows misses the lower box of vectors bounded above by \(t\), take a closest pair. The difference from the box to the hull is nonnegative by projection and strictly separates by differentiating squared distance along segments. Divide by its coordinate sum to obtain a column probability with every score \(>t\). The opposite implication follows by averaging. The value is positive by the diagonal. Consequently the maximum mass of a packing \(M^\top p\le1,\ p\ge0\) and the minimum mass of a cover \(Mw\ge1,\ w\ge0\) are both \(1/v_q\), by scaling. Both searches may be confined to the unit cube, since a cover coordinate above one may be clipped. A **unit packing** below means column capacities one, with no prescribed total. A **packet** means a unit packing of total one. Equality of feasible cover and packing masses proves optimality by pairing.

Weighted CH is the existence of a packet. The uniform column probability then gives \(n\ge1+q\delta^+\), the contrapositive of [LiteralAllQCH](../../../LeanCH/DATG/Core.lean#L318). Conversely, a strict weighted failure can be perturbed to a positive rational law. Clearing denominators gives positive integers \(b_i\) with \(Mb\ge(1+\sum b_i)\mathbf1\). Replace vertex \(i\) by the cyclic interval \(I(qLb_i+1,Lb_i)\), with positive steps up to \(Lb_i\), and use complete joins along old arcs. Short internal walks have insufficient displacement, and mixed ones project after collapsing the internal steps. The order is \(n+qL\sum b_i\) and minimum degree at least \(L(1+\sum b_i)\). Take \(qL>n\). The equivalence is universal at each cutoff.

A Borel digraph has a standard Borel vertex space and Borel arc relation. We use locally finite graphs unless indicated, and bounded undirected degree \(\Delta_0\) for uniform estimates. Finite outdegree alone need not give finite undirected balls. A p.m.p. graphing carries a probability \(\mu\) invariant under Borel partial bijections along the component relation. Equivalently we use the mass-transport identity
\[
 \int\sum_{y\in[x]} F(x,y)\,d\mu(x)
  =\int\sum_{y\in[x]}F(y,x)\,d\mu(x),\qquad
 \langle f,Mh\rangle=\langle M^*f,h\rangle,\quad
 M^*f(y)=f(y)+q\sum_{x\to y}f(x).
 \tag{2}
\]
Here \([x]\) is the component, \(F\) is nonnegative Borel, and the pairing holds for nonnegative inputs or absolutely convergent integrals. Decompose the relation into disjoint partial bijections and sum, or test their graphs for the converse. We use the standard [Lusin–Novikov enumeration theorem for countable sections](https://www.math.mcgill.ca/atserunyan/Courses/2022F.Math595.DST/Lectures/Lecture%2022%20-%202022.11.21.pdf) in this decomposition and in forming finite neighborhoods. Enumerating in both directions and recording the two indices gives the partial bijections. For graphings presented by countably many partial bijections one can just list words and omit repeated pairs. A null set has null saturation by (2). A **unimodular law** on rooted locally finite connected graphs satisfies the first identity in expectation for every isomorphism-invariant nonnegative doubly rooted test. The same arguments below apply to measurable functions of rooted graphs by rerooting the graph at each neighbor.

The three normalizations should be kept separate.

* A rooted packet \(P_x\) is a probability on \([x]\) satisfying the column inequalities there. The root may matter.
* A packing density is \(0\le p\le1,\ M^*p\le1\) with objective \(\int p\,d\mu\). Its optimum is \(a_q\) in (1) for normalized counting measure. A component of finite order \(n\) requires average at least \(1/n\) for CH.
* On an atomless space a locally finite adjacency relation has product measure zero by Fubini. Dense kernels instead use \(T_W f(x)=\int W(x,y)f(y)\,d\mu(y)\). This is the setting of [Pillar 26, (1)–(4)](../astra_datg26_continuum_extremizer_u0_and_variational_allq_strike/report.md). For a row-regular extremizer \(U_0\) of degree \(\alpha_q\), the uniform input gives dense score \(q\alpha_q\). Its bound by one is precisely the outstanding floor problem there.

In particular demanding \(\int p=1\) and \(M^*p\le1\) forces \(p=1\) almost everywhere and zero arc mass. Even a directed rotation refutes such a proposal. Conversely a zero density would make an unnormalized feasibility question empty of content.

## 2. Local duality and the return law

### Theorem 1. Exact measurable duality and quantitative local convergence

On a locally finite p.m.p. graphing, or for a unimodular law, the two optima
\[
 a_q=\max_{0\le p\le1,\ M^*p\le1}\int p
     =\min_{0\le w\le1,\ Mw\ge1}\int w
 \tag{3}
\]
are attained and positive. At degree at most \(\Delta_0\), put \(L=1+q\Delta_0\). For every integer \(T\ge1\), anonymous rules of radius at most \(2T+2\) give a feasible pair whose mean gap is at most \(L/T\). The rules are rational on finite balls. In particular \(a_q\) is continuous along every locally finite Benjamini–Schramm limit, even without a common degree bound. This statement holds with or without short-cycle exclusion.

**Proof.** Weak duality is (2). First assume bounded degree. Cauchy–Schwarz on each row followed by (2) gives \(\|M\|_{2\to2},\|M^*\|_{2\to2}\le L\), since both row and column sums are at most \(L\). On the product of two unit boxes in \(L^2\) use
\[
 H(p,w)=\int(p+w)-\langle p,Mw\rangle,\quad
 G(p,w)=(Mw-1,1-M^*p),\quad
 y_t=\Pi(z_t-Gz_t/L),\quad z_{t+1}=\Pi(z_t-Gy_t/L).
 \tag{4}
\]
Start at zero. Projection \(\Pi\) clips each coordinate. This is the Euclidean extragradient method, a special case of the [prox method for saddle points](https://doi.org/10.1137/S1052623403425629). We include the estimate and the conversion to pointwise feasibility.

Write \(z,y,z'\) for one step and \(\eta=1/L\). The inequality \(\langle s-\Pi s,u-\Pi s\rangle\le0\) for box points follows coordinatewise. Apply it at \(z-\eta Gy\) with test \(u\), and at \(z-\eta Gz\) with test \(z'\). Expanding squares gives
\[
 2\eta\langle Gy,y-u\rangle\le
 \|z-u\|^2-\|z'-u\|^2-\|z-y\|^2-\|y-z'\|^2
       +2\eta\langle Gy-Gz,y-z'\rangle .
 \tag{5}
\]
The last three terms sum to at most zero by Lipschitz continuity. For \(u=(b,c)\) the left pairing before multiplication is \(H(b,y_w)-H(y_p,c)\). Sum and average, writing \((p,w)=T^{-1}\sum_{t<T}y_t\). Since \(\|u\|^2\le2\), one obtains \(\sup_b H(b,w)-\inf_c H(p,c)\le L/T\).

Put \(d=M^*p\). Repair the two coordinates by
\[
 W=w+(1-Mw)_+,\qquad
 P(x)=\frac{p(x)}{\max(\{1\}\cup\{d(y):y\in O(x)\cup\{x\}\})}.
 \tag{6}
\]
The diagonal gives \(W\le1,\ MW\ge1\). Every contribution to an overloaded column is divided by at least its load. The loss at a row is at most the sum over its nonzero columns of \(M_{xy}p(x)(1-1/d(y))_+\), with zero summand at zero load. Indeed the maximizing column already suffices since \(M_{xy}\ge1\) there. Integrating gives loss at most \(\int(d-1)_+\). Thus \(\int W=\sup_b H(b,w)\) and \(\int P\ge\inf_c H(p,c)\). Each step uses two neighbor queries and the repair at most two. These formulas prove the asserted gap and locality.

For unbounded degree remove \(S=\{x:\deg x>K\}\), retaining the original measure on the rest. Restriction of a packing loses at most \(\mu S\). Extend a packing of the remainder by zero on \(S\) and its predecessors, losing at most the mass of the latter outside \(S\). Extend a cover by one on \(S\). These estimates, or the bounded-degree feasible pair extended in both directions, give a gap tending to zero since \(\mu(S\cup I(S))\to0\). Weak sequential compactness of the two \(L^2\) boxes gives attaining limits. To see closure, test each inequality against nonnegative bounded functions supported where both degrees are at most \(K\). The adjoint test can be made bounded as well by restricting the test to roots whose neighbors also have degrees at most \(K\), then letting \(K\) increase. These sets exhaust the space. Equivalently take convex combinations converging strongly and pass to a pointwise subsequence off a saturated null set. Positivity follows from the feasible function \(\min_{y\in O[x]}(1+q|I(y)|)^{-1}>0\), where \(O[x]=O(x)\cup\{x\}\).

Local convergence means convergence in distribution of every induced rooted ball. At bounded degree the integrals of the local pair therefore converge. With truncation, discovering the deleted vertices costs one extra round and the error is bounded by \(\Pr(|B_2|>K)\), uniformly small along a converging sequence. The finite-radius laws on a countable discrete space converge in total variation, by first taking a finite set of large limiting mass. This proves continuity. The optima depend only on the rooted law, even when arbitrary measurable marks on the graphing are allowed in (3), since the bracketing functions require none. \(\square\)

At bounded degree identical radius-\((2T+2)\) laws give \(|a_q-a'_q|\le L/T\) and \(|nv_q-n'v'_q|\le L^3/T\) for finite graphs, since \(a_q\ge1/L\). The algebra of the iteration also shows directly why stable directed 1-WL suffices at fixed order in [Pillar 35, Theorem 5](../astra_datg35_directed_model_theory_twin_width_wl_ultraproducts_allq/report.md). Starting from constants, neighbor sums in both directions and maxima remain constant on every stable cell. Taking the limit recovers (1). An internal probability in that pillar's ultraproduct can concentrate on a set of vanishing counting measure. Here the dominating box bound applies to **unit packings**, before division by their total.

### Rooted limits and returns

The uniform root of a finite graph obeys (2) by exchanging two sums. A locally finite limit obeys it as well. For a test supported on pairs at distance at most \(r\), first restrict both radius-\(r\) ball sizes to at most \(K\). Bounded cylinder tests then pass to the limit with sums bounded by \(K\) times their supremum. Cylinder sets generate the doubly rooted Borel structure, so the finite measures agree on all Borel sets by the monotone class argument. Increase \(K,r\) and truncate the test. A forbidden closed walk through a root is local, and (2) propagates a root-null exception to its whole component. Thus short-cycle exclusion passes to the limit. Conversely, given a finite approximation to a unimodular free law, delete every vertex on a forbidden cycle, or isolate it to retain order. Each fixed-radius neighborhood changes only near those cycles, an event detected within \(r+q\) with limiting probability zero. This is the exact converse **within the finitely approximable laws**. See [Aldous–Lyons](https://arxiv.org/abs/math/0603062) for the general framework and [Bowen, Chapman, Lubotzky and Vidick](https://arxiv.org/abs/2408.00110) for the obstruction to an unrestricted converse for networks.

For a doubly stochastic walk \(K\) supported on arcs, let \(\tau_x^+\) be the first positive return and \(\tau_x\) the hitting time including zero. Reversing each finite path from \(x\) with no subsequent visit through time \(t\) gives
\[
 \Pr_x(\tau_x^+>t)=\sum_y\Pr_y^{K^\top}(\tau_x=t),\qquad
 \mathbb E_x\tau_x^+=\sum_y\Pr_y^{K^\top}(\tau_x<\infty).
 \tag{7}
\]
The sums include \(t=0\). All terms are nonnegative, so this also holds integrated over roots. Freeness makes the first \(q+1\) survival terms one. On a finite irreducible component the reverse chain hits surely, since some bounded-length trial has a positive minimum success probability over starts. The expectation is the order. On an infinite irreducible component it is infinite. Otherwise expected occupations before return form a finite nonzero invariant measure by shifting the visit sum by one time step. Its mass function attains a positive maximum, and column stochasticity forces that maximum at every predecessor by averaging, contradicting summability. The diagonal traces \(\int K^j(x,x)\,d\mu=0\) for \(1\le j\le q\) follow directly. Finite horizons pass under local convergence of the transition marks. No interchange with an unbounded expectation is needed.


## 3. What an exact neighborhood can conceal

### Theorem 2. Diameter and the sharp order of local ambiguity

Every weak component \(C\) of a finite oriented graph, of undirected diameter \(D_C\), satisfies for any maximizing \(w\)
\[
                 (D_C+1)v_q < 2q\,w(C).
 \tag{8}
\]
Consequently a connected graph of value at least one is determined up to isomorphism by its **probability** law of balls of radius \(2q-1\), among connected graphs. No sequence of orders tending to infinity with a locally finite limit has positive limiting upper value at fixed \(q\).

For every \(r\ge1\) there are nevertheless equal-order strong prime free graphs of maximum undirected degree at most seven with identical radius-\(r\) laws and
\[
              |a_q-a'_q|=\frac{1}{q(4N+2)},\qquad
       N=2k,\quad k=6\left(1+\left\lfloor\frac{\max(4r+1,q)}6\right\rfloor\right).
 \tag{9}
\]
They have dichromatic number two, kernels and minimum feedback count four. Their common local limit is acyclic and admits an intrinsic Borel kernel. Thus the order \(1/r\) in Theorem 1 is optimal for fixed \(q\).

**Proof of the diameter estimate.** Layer \(C\) by distance from a diameter endpoint. For a layer \(i\) of mass \(s_i\) use its conditional law, choosing any probability there when \(s_i=0\). Let \(a_{ij}\) be the probability of an arc from an independent draw in \(i\) to one in \(j\). Only adjacent layers interact externally and \(a_{ij}+a_{ji}\le1\). Internally the conditional mean score contribution is at most \(qs_i/2\), since the diagonal has coefficient one and each unordered distinct pair contributes at most \(q\) times its product. With \(v=v_q,\ z_i=qs_i/v\), define
\[
 R(x)=(1-x/2)_+,\qquad f(x)=\frac{1}{1-\min(x,1)/2},\qquad
 R(z_i)\le\sum_{j:\,|i-j|=1}a_{ij}z_j .
 \tag{10}
\]
For \(x\ge y\ge0,\ 0\le a\le1\) the following edge estimate accounts for the two ends jointly.
\[
 f(x)\min\{R(x),ay\}+f(y)\min\{R(y),(1-a)x\}
       \le\min(x,1)+\min(y,1).
 \tag{11}
\]
For \(x\le1\), dropping both caps gives a convex combination of \(f(x)y,f(y)x\), each at most \(x+y\) by \(x+y\le2\), with strict inequality for positive \(x,y\) unless both are one. For \(y\ge1\) each capped term is at most one. In the mixed range \(x\ge1\ge y\), if \(x+y\ge2\) the caps give at most \((2-x)_++1\le1+y\). Otherwise drop the first cap. The maximum is at \(a=1-R(y)/x\) because \(f(y)x\ge2y\), which follows from \(x\ge1\ge y(2-y)\). The result is \(1+2y-y(2-y)/x\le1+y\).

Cap each summand of (10) at the required residual, which preserves the inequality. Sum (11) on the layer path to get
\[
 D_C+1-\sum_i(z_i-1)_+\ \le\ \sum_i f(z_i)R(z_i)
 \ \le\ 2\sum_i\min(z_i,1).
 \tag{12}
\]
This implies the weak form of (8). Equality would require \(z_i\le1\) throughout. Every positive layer needs a positive neighbor by (10), so equality in (11) forces all positive layers to have \(z_i=1\). On every edge between two such layers both cross probabilities must be \(1/2\) to attain the two caps. Equality in the summed residual bound then gives each positive layer exactly one positive neighbor. Thus its conditional average score is at most \(v\), forcing score \(v\) on the positive support. On that support \(S\) inside \(C\), we have \((I+qA_S)(w_S/v)=\mathbf1\). The determinant is one modulo \(q\), hence all denominators divide an integer coprime to \(q\). A positive layer would have sum \(1/q\) in this vector, a contradiction. This proves strictness.

When \(v\ge1\), every root sees its whole component with no vertex at distance \(2q-1\). The same must be true of a graph with matching law. Connectedness then gives the assertion, sharpening the radius \(3q-1\) in [Pillar 35, §6](../astra_datg35_directed_model_theory_twin_width_wl_ultraproducts_allq/report.md). Without connectedness, duplicating a graph leaves the probability law unchanged and divides its value by the multiplicity. The growing-order assertion follows from (1) and positivity and continuity in Theorem 1.

**Construction for (9).** Index sites modulo \(N\). At each site put \(b_i,u_i,r_i,h_i\), adding \(t_i\) just at the marked sites \(0,j\). Use exactly
\[
 \begin{array}{ll}
 b_i\to b_{i+1},u_i, & u_i\to b_{i+1},b_{i+2},r_i,\ \text{and }t_i\text{ when present},\\
 r_i\to h_i,h_{i+1}, & h_i\to b_{i+1},b_{i+2},\qquad t_i\to h_i .
 \end{array}
 \tag{13}
\]
Compare \(j=k\) and \(j=k-1\). Strength follows from the \(b\)-cycle. Each step advances zero, one or two sites, the zero steps are acyclic, and \(N>2q\). The degree bound follows by inspection. A module meets the \(b\)-cycle in a module of that cycle. A proper nonsingleton subset of a directed cycle has a predecessor outside distinguishing its members. If all \(b\)'s occur, all \(u,h\) are forced and then \(r,t\). With only \(b_i\), the only possible companion hit by \(b_{i-1}\) is \(u_{i-1}\), distinguished by \(h_{i-1}\). A disjoint module cannot mix \(u\) or \(h\) with other vertices because their incidences with the cycle identify them individually. Among \(r,t\) the tails \(u_i\) identify the site and \(h_{i+1}\) distinguishes the two. This proves primality.

A step changes cyclic position by at most two in absolute value in the undirected metric. A root consults only the marked positions in its window of offsets \([-2r,2r]\). The marks are more than \(4r\) apart. Every single-mark offset occurs with equal multiplicity in both graphs, as does the empty window. Translation on the window preserves all induced edges and the vertex tag. This proves exact agreement, including the extra roots.

Put packing and cover mass \(1/g\) on each \(b_i\). At each mark put packing \(1/q\) on \(t_i\) and cover \(1/q\) on \(h_i\). In each path of unmarked sites pair consecutive positions from the left, leaving the final site out if necessary. For each pair put packing \(1/q\) on its first \(r\) and cover \(1/q\) on its second \(h\). All other entries vanish. Each \(r\) sees a chosen \(h\) among its two positions, including at the right mark. The \(t\)'s see their marked \(h\), and \(u,h\) see two \(b\)'s. On the packing side each \(h\) is charged at most once by a selected \(r\) or \(t\), each \(u\) only by its \(b\), and the \(b\)-cycle binds. The other columns get at most their diagonal. The common total is
\[
 \frac1{v_q}=\frac N g+
 \frac{2+\lfloor(j-1)/2\rfloor+\lfloor(N-j-1)/2\rfloor}{q}.
 \tag{14}
\]
The numerator in the second term is \(k\) and \(k+1\), respectively, proving (9).

Color the sites in two consecutive halves. No cycle can stay in one half. All \(u,h\) form a kernel. Delete \(b_{N-1}\to b_0\) and the three exits \(b_i\to u_i\) at the final three sites. Every remaining excursion from a \(b\) to the next \(b\) advances strictly without wrapping. Conversely there are four edge-disjoint cycles, the backbone and one in each residue class modulo three following \(b_i,u_i,r_i,h_{i+1},b_{i+3}\). The deletion count is therefore exact. In the limit (13) has no marks and is indexed by the integers, rooted uniformly among four tags. The tags \(u,h\) are recognized by their ordered in/out degrees \((1,3),(2,2)\). Choosing them gives a radius-one kernel on the limit. The two limits may be realized by the very same p.m.p. shift with four tags, hence also have the same cost, computed below. \(\square\)

Independent labels cannot improve exact agreement for a rule of fixed radius when comparing **root output distributions**. Condition on the ball and integrate over its finite product of labels. The same conclusion for a joint output ball of radius \(s\) needs agreement through \(r+s\). This does not give equality of global success probabilities or of the outputs of an unbounded-radius factor.

There is a genuine equality-versus-gap example if the cutoff can grow. The strong prime cycles \(C_g,C_{3g}\) have values \(1,1/3\), identical rooted laws for \(2r+1<g\), equal parity and thus identical kernel thresholds, dichromatic number two and feedback count one. Their common limit as \(q\to\infty\) is the directed line. At fixed \(q\), [Pillar 31, §7](../astra_datg31_directed_stability_supersaturation_flag_limits_allq/report.md) and [Pillar 44, §7.1](../astra_datg44_directed_additive_combinatorics_plunnecke_bsg_gowers_allq/report.md) concern a bounded list or size of patterns. A single ball can reveal arbitrarily many tested pairs. Formula (8) explains why a motif separation at the threshold cannot simply be made into a fixed-cutoff ball separation.


## 4. Local laws, measurable choice and amenability

### Theorem 3. Packets on balls and the boundary of hyperfiniteness

On a locally finite Borel digraph in \(\mathrm{QFree}(q)\), packets exist at every root by a single Borel rule of radius at most \(2q+1\) if and only if each finite component satisfies weighted CH. The rule is continuous in the local topology on finite ball data, including a marked destination for a packet coordinate. On infinite components it can be chosen with maximum load at most \(2q/(2q+1)\). More generally at eccentricity at least \(R\) rows in \(B_R(x)\) alone give maximum load at most \(2q/(R+1)\) for a probability there.

On a bounded-degree p.m.p. graphing with feasible finite components almost everywhere, the following are equivalent.

1. The component relation is hyperfinite modulo null sets, meaning an increasing union of finite measurable equivalence relations on a conull invariant set.
2. On a conull invariant set there are measurable unit packets \(P_x^{(n)}\), each family supported within a uniform finite distance of its root, such that
\[
 \mathcal E(P^{(n)})=\frac12\int\sum_{y\sim x}
       \|P_x^{(n)}-P_y^{(n)}\|_{\rm TV}\,d\mu(x)\longrightarrow0 .
 \tag{15}
\]
Here \(\sim\) denotes undirected adjacency, and total variation of probabilities is half the \(\ell^1\) distance. Dropping the packing inequalities in 2 gives the same condition.

**Proof.** In the finite rectangular game on rows \(B_R(x)\) and columns \(B_{R+1}(x)\) repeat (10)–(12) at layers zero through \(R\). The last layer's missing neighbor contributes at most \(2z_{R+1}\) to the right side after weighting. The resulting \(R+1\le2\sum_{i=0}^{R+1}z_i\) proves the bound by the separation argument in (1). Other columns have zero load. Use \(R=2q\). If there is no such last layer the full component is visible and the finite LP decides feasibility. To obtain a canonical probability, average the vertices of the optimal face of the polytope of probabilities minimizing the maximum load. It is a finite rational construction invariant under rooted isomorphism. The reverse implication follows by testing roots in a finite component. Averaging the packets over a finite component of known order yields a common normalized dual, collected in at most \(4q+1\) rounds with the ball convention here. This complements the separated-geodesic construction and the order-\(q\) lower bound of [Pillar 37, §7](../astra_datg37_proof_complexity_sos_certification_barriers_allq/report.md). Without order advice a coordinate of a common normalized law is a different task.

For 1 implies 2, start with the uniform laws on the finite classes of an exhaustion. Adjacent points eventually have the same law. At stage \(n\) choose a distance bound sufficiently large that the class fails to lie in the root ball with probability at most \(1/n\), and replace the offending laws by root point masses. Bounded degree and (2) bound the added energy by \(\Delta_0/n\). Compose these probabilities \(Q_x\) with the first part's packets, using \(\sum_z Q_x(z)P_z\). Convexity preserves all inequalities, the radii add, and the triangle inequality gives contraction of total variation.

Conversely suppose only the probabilities in 2 are given, at radius \(s\). Color the distance-\((2s+1)\) graph properly by countably many Borel colors. For this, take a countable separating family of Borel sets and use the first finite membership string distinguishing a point from every neighbor, including its length. Assign one independent mean-one exponential variable to each color. At a root choose the candidate \(z\) minimizing its variable divided by \(Q_x(z)>0\), breaking ties by a fixed Borel linear order. The candidates of two adjacent roots jointly have distinct colors for distinct points. For laws \(a,b\) there, the chance of a common choice of \(i\) with both weights positive is
\[
 \left(\sum_j\max(a_j/a_i,b_j/b_i)\right)^{-1}
 \ \ge\ \frac{\min(a_i,b_i)}{1+\|a-b\|_{\rm TV}} .
 \tag{16}
\]
Condition on the exponential at \(i\) and integrate the product of the other survival probabilities. Summing gives disagreement at most \(2\|a-b\|_{\rm TV}\). Fibers of the choice map are finite since they lie in a ball about the chosen point. By averaging, finite measurable partitions within components exist with cut edge mass arbitrarily small. Choose a sequence with summable cut masses. Almost every vertex is incident to a cut only finitely often by summability. Discard the saturation of the exceptional set. The intersections of all partition relations from stage \(n\) onward are finite and increasing in \(n\), and eventually contain each edge. This proves 1. \(\square\)

A *common* component probability on infinite classes cannot be measurable on a positive invariant part. Every root would send one unit according to that law, and each target would receive zero or infinity. This contradicts (2) on that part. Thus (15) is an actual relaxation. On a line even the unmarked rooted law with an orientation admits no translation-invariant summable probability.

**Why a linear number of rounds is necessary.** For a self-contained lower bound, replace one vertex of \(C_g\) by \(I(2q+1,2)\) with complete joins. Compare the result with \(C_{3q+1}\) of the same order. The substituted graph is free. Both probability laws giving mass \(1/g\) per slot, uniform within slots, equalize every constraint at one. Both are strictly positive, so the determinant argument in Theorem 2 forces uniqueness. The other graph has value \(g/(3q+1)<1/2\). Among the \(q\) consecutive singleton slots the middle \(q-2\) have the same incident degrees as the long cycle. Whenever \(2r+1\le q-2\), a radius-\(r\) view there can be made identical to that at any specified point of the long cycle, matching ports and distinct identifiers. This prevents common decision even with success probability \(2/3\). For normalized construction, on any fixed labeled long cycle the expected number of outputs equal to \(1/g\) would be at least \(2(3q+1)/3\) by the same marginal comparison. On simultaneous success at most \(g\) outputs can equal that amount, and otherwise at most \(3q+1\), a contradiction since \(3q+1>2g\). This proves the order-\(q\) lower bound as \(q\) grows. For common decision, seeing distance \(2q-1\) certifies strictness by (8), and otherwise the entire graph is visible. With unknown order and fixed radius, even cycles of two different sufficiently large lengths have identical uniform-root view distributions when their identifiers are sampled without replacement from a common pool. An exact normalized output would have two different required expectations.

### Finite pieces and the Følner estimate

If a measurable partition into finite pieces within components deletes crossing arcs, let \(B\) be their tails and \(a_{\rm int}\) the resulting density. Then
\[
 0\le a_{\rm int}-a_q\le\mu(B),\qquad
 a_{\rm int}=\int\frac{1}{|C_x|v_q(D[C_x])}\,d\mu(x),
 \tag{17}
\]
where \(C_x\) is the piece. Deletion relaxes packing. Zero the packing at the crossing tails to extend in the other direction. The second formula follows by (2), averaging over each class, and choosing canonical finite optima. For nested finite pieces exhausting the relation the cost tends to zero by dominated convergence. This applies also to finite decompositions with small boundary at a specified scale. For a finite window \(F\) in a directed \(d\)-in, \(d\)-out regular graph, constant packing \(1/(1+qd)\) and the same cover raised to one on the outgoing boundary give
\[
 \frac1{1+qd}\ \le\ \frac1{|F|v_q(D[F])}
 \ \le\ \frac1{1+qd}+\frac{|\partial^+F|}{|F|}.
 \tag{18}
\]
Thus every such window with \(|F|\ge1+qd\) satisfies weighted CH. Along Følner sets the normalized value tends to \(1+qd\). For positive generators of \(\mathbb Z^d\), the side-\(l\) box has boundary fraction \(1-(1-1/l)^d\). Translating a common finite Følner law in a free action and composing with the rooted rule proves (15) directly, with edge errors bounded by the corresponding symmetric differences divided by twice the size. These assertions require no CH premise on small induced windows. Hyperfiniteness alone cannot settle the latter, since every finite graph, and also its atomless product with an identity parameter, has finite classes.

On the \(2d\)-regular tree for \(d\ge2\), every finite vertex set has at least \((2d-2)|F|+2\) outgoing **undirected** boundary edges when nonempty, by counting forest edges. In any finite partition (2) therefore bounds the cut mass from below by \(d-1\). By (16) the energy of any family as in (15) is at least \((d-1)/2\). More generally the same proof gives \(h/4\) for undirected edge expansion \(h\). An infinite group with Kazhdan property (T) has such expansion for a finite symmetric generating set. Indeed the left regular representation has no nonzero invariant vector, so normalized indicators of finite sets cannot be almost invariant on generators, by the defining property and telescoping along words. Their squared displacements are normalized symmetric differences. To realize the cutoff without assuming any positive-word girth, use the group times \(\mathbb Z/g\), steps \((s,1)\) for all generators and \((e,1)\). Positive length has to reach \(g\) to close. The original generators at height zero are products of two underlying steps, so absence of almost invariant indicators follows by the same telescoping, also by summing the original boundary inequalities over height slices. The constant regular packing still attains (3). The boundary concerns (15), not the existence of packets.

### Treeings, cost and entropy

For a p.m.p. equivalence relation the cost is the infimum of the sums of domain measures of generating partial bijections, or equivalently half the mean degree of a simple generating undirected graphing. Split oriented edges into partial bijections for one direction and discard duplicates for the other. Infinite classes have cost at least one. In any finite-cost generating graphing discard the saturation of infinite-degree points. Greedily choose maximal markers at mutual distance at least \(2l\) using the countable coloring argument above in the appropriate graph power. Assign points to a nearest marker, breaking ties by a fixed order. Cells are connected by shortest paths, finite by maximality and local finiteness, and contain the marker's radius-\((l-1)\) ball, hence at least \(l\) points. Averaging internal edge counts gives cost at least \(1-1/l\). Let \(l\) increase. The four-tag model in (13) over an aperiodic shift is generated by a line on the \(b\)'s and three attachment edges per site, giving cost exactly one.

For a free p.m.p. action of \(\mathbb F_d\) with the positive basis as arcs, positive words never close. Its displayed treeing has cost \(d\), while (3) is \(1/(1+qd)\). The identification of the **infimum** with the cost of this treeing is the classical [Gaboriau treeing theorem](https://perso.ens-lyon.fr/gaboriau/Travaux-Publi/Cout/Cout.pdf), included for context. The numerical distinction from entropy is direct. For a finite Bernoulli base of entropy \(H\), the coordinate partition over a word ball \(B\) has entropy \(|B|H\). The expression defining [Bowen's \(f\)-invariant](https://arxiv.org/abs/0802.4294) on these refinements is
\[
 (1-2d)|B|H+\sum_{s\ {\rm positive}}|B\cup sB|H=H .
 \tag{19}
\]
Indeed the sum of overlap sizes counts the \(|B|-1\) internal tree edges once. The infimum over balls is thus \(H\), freely variable while the rooted digraph and (3) stay fixed. For finite connected actions throughout this paper, the finite relation has cost \(1-1/n\) by a spanning tree and the matching edge lower bound. Cost and Borel solvability concern presentations of the relation. An unmarked local law alone need not specify a presentation.


### What LOCAL and the local lemma transfer

A fixed-radius output rule that is Borel in its labeled ball is Borel by enumeration. For discrete outputs it is continuous if the relevant labeled ball data are locally constant. Here is the deterministic identifier argument of [Bernshteyn, Theorems 2.10 and 2.13](https://arxiv.org/pdf/2004.04905#page=8). Suppose validity is checked in radius \(t\), a deterministic protocol on \(n\) vertices takes \(s\) rounds, \(R=s+t\), and each structured \(R\)-ball is realizable in an allowed \(n\)-vertex input. Suppose \(|B_{2R}|\le n\) everywhere. Color the distance-\(2R\) graph with \(n\) colors by first using countably many independent classes as above and then greedily taking the first unused color from earlier classes. Each \(R\)-ball has distinct identifiers extendible to the finite input. Every local check therefore passes. For a zero-dimensional Polish presentation where clopen markings have locally constant marked balls, the initial classes can be clopen. Use the first clopen basic set containing the point and no neighbor in the power graph. Each greedy step on a clopen class is continuous by finite inspection. For bounded degree and \(s=O(\log^* n)\) or fixed \(O(q)\) the numerical size condition holds for sufficiently large \(n\), still subject to realizability.

For precision, the following are **external transfer theorems**, not assumptions in the proofs of the numbered results. [Bernshteyn, Theorems 2.14 and 2.20](https://arxiv.org/pdf/2004.04905#page=9) gives separate measurable and Baire-measurable solutions for the finite-alphabet bounded-arity Borel constraint problem with bad probability \(p_0\) and overlap degree \(D\) when \(p_0(D+1)^8\le2^{-15}\). For randomized LOCAL with failure at most \(1/n\), the corresponding local realizability and \(|B_{2R}|\le n^{1/8}/4\) suffice. The subexponential-growth Borel conclusion for randomized LOCAL uses \(|B_{2R}|\le n/e\) in his Theorem 2.15. The [Moser–Tardos resampling theorem](https://arxiv.org/abs/0903.0544) for finite independent variables has the different symmetric sufficient condition \(p_0\le x(1-x)^D\), \(0<x<1\), and expectation at most \(x/(1-x)\) resamplings per event. Finite expected work alone gives no everywhere Borel termination statement.

For an application with a genuine normalization condition, let a finite alphabet specify a nonnegative transfer \(K(x,y)\) supported at distance at most \(s\), of outgoing sum one at every root. Put \(u(y)=\sum_x K(x,y)\). The checks \(M^*u\le c\) have radius at most \(s+1\) for a table at each source with named destinations. Failure events with disjoint input balls are independent under independent input letters, so \(D+1\le\sup |B_{2s+2}|\) for one event per center. Any transferred solution satisfies \(\int u=1\) by (2). On an \(n\)-point component \(u/n\) gives a packet for \(c\le n\), and loads at most \(1+\varepsilon\) for \(c\le n(1+\varepsilon)\). The same argument for variable \(n\) requires the size as an allowed local mark or another certified scale. A bare simplex constraint on outputs is global.

For an explicit finite-alphabet calculation on a directed line, send one's unit forward at bit one and keep it otherwise. Three consecutive bits \(x,y,z\) give last-column load \(1-z+y+q(1-y+x)\). Exceeding \(2q\) is exactly the pattern \(100\). With independent bits of bias \(b=2^{-35}\) the bad probability is \(b(1-b)^2\), the overlap degree is at most four, and both \(5^8 b(1-b)^2\le2^{-15}\) and \(b(1-b)^2\le(1/5)(4/5)^4\) hold. The bias is realizable with a uniform finite alphabet. The test gives an everywhere load bound on lines and on cyclic quotients of order at least \(g\), and the normalized conclusion when \(n\ge2q\). This is an illustration of the local condition only, since keeping every unit already works on these regular graphs.

There is a direct convex alternative for densities. If a radius-\(s\) random rule gives \(0\le p\le1\) and \(\Pr(M^*p(y)>1)\le\beta\) at every column, first apply (6), then integrate over the finite labels in each radius-\((s+2)\) ball. Joint expectations on overlapping balls agree by product marginals. The resulting Borel rule satisfies the capacity exactly and loses at most \((L-1)\beta\) in mean by (2) and the loss calculation in Theorem 1. A finite graph with expected original mass at least \(1+n(L-1)\beta\) therefore has a packet. This implication uses no local lemma. An exactly feasible measurable maximizer in (3) also has a Borel representative made feasible everywhere by setting it to zero on the saturation of exceptional points. Thus a strict Borel gap for this mean objective would be impossible. Integral choices behave differently in §7.

## 5. Three ways to certify the weighted bound

The next statements apply inside a component of a graphing as well as to finite graphs. A finite supported packet at a root makes \(\inf_i(Mw)_i\le1\) for every summable probability \(w\) on the component by pairing. A prescribed finite Borel set per root, or a witness chosen among finitely many sets in a marked ball, gives a Borel packet by the displayed formulas. In an infinite component, a Borel search in increasing finite balls suffices if a witness is promised somewhere. For a density assertion we give the scale explicitly.

### Theorem 4. Open out-neighborhoods and local ranks

Make a simple graph \(H\) on tails by joining distinct tails with a common successor. For \(k\ge1\) set
\[
 \rho_x=\min\{1,k/(1+\deg_H x)\},\qquad Z_k=\sum_x\rho_x.
 \tag{20}
\]
On a finite free graph, \(v_q\le(qk+1)/Z_k\), and \(Z_k>qk\) suffices for weighted CH. In the range \(Z_k\ge qk+1\), equality \(v_q=1\) occurs **exactly** for \(k=1,\ D=C_g\). On a graphing the function \(\rho/(qk+1)\) is an everywhere feasible radius-two packing, so \(a_q\ge\int\rho/(qk+1)\). Both statements allow restriction to a Borel set of candidate tails, computing \(H\) on those tails while retaining all targets, with the equality classification asserted only for the full set.

**Proof.** Give each vertex an independent continuous priority and retain it if fewer than \(k\) neighbors in \(H\) precede it. The rank in its closed \(H\)-neighborhood is uniform. Each \(I(y)\) is a clique, hence at most \(k\) of its members survive. The diagonal costs at most one extra. Taking expectations proves the pointwise bound. On finite graphs some realization has at least \(\lceil Z_k\rceil\) survivors, yielding the integer improvement by normalizing the indicator. The deterministic marginals require no global realization of independent labels.

At equality in the stated range \(Z_k=qk+1\). Since \(\rho\) is positive, an optimal column law \(w\) has \(Mw=\mathbf1\). No coordinate is one, since that would give other rows score zero or \(q\). Every row therefore sees a positive target. For every \(y\) in the support, its expected load attains \(qk+1\), so every ordering selects \(y\) and exactly \(k\) members of \(C=I(y)\). In particular \(\deg_H y<k\). The clique \(C\) is a component of \(H\). If \(x\in C\) has an outside neighbor, list \(k-1\) other members of \(C\), then that neighbor, then \(x\), then the rest of \(C\). Only the first \(k-1\) members can survive. This contradiction proves the assertion. Such cliques cover every row and each has size at least \(k\). Each contributes \(k\) to \(Z_k\), forcing \(k\mid qk+1\), hence \(k=1\). The supported vertices are now singleton components. Each sees a supported successor and thus the support contains a directed cycle of length at least \(g\). This uses all \(g\) components. A chord of a \(g\)-cycle would make a shorter cycle, proving necessity. The bare cycle gives sufficiency. \(\square\)

**A strong prime obstruction to uniform packing.** On \(C_n,\ n\ge q+3\), add \(i\to0\) for \(q\le i\le n-2\). Every cycle uses the first \(q\) steps from 0. A proper nonsingleton module has an entering cycle edge, hence would be a pair \(\{0,i+1\}\) of exits of a branching tail, distinguished by 1. The conflict graph is \(K_{n-q}\) and \(q\) isolated points, giving \(Z_1=g\). The uniform load at zero is \((1+q(n-q))/n>1\). This also defeats the particular reversible comparison obtained by adding both directions to each underlying edge and minimizing the sum of squared vertex weights subject to weight at least one on every cycle. The Hamiltonian digons force mean at least \(1/2\), so the unique optimum is constant \(1/2\) by squares. Its normalized law is uniform. No claim about all reversible arguments is needed.

In fact write \(c_0=0,\ c_j=(1-c_{j-1})/q=(1-(-1/q)^j)/g\). Put cover \(c_{i+1}\) on \(0\le i\le q\) and packing \(c_{q-i}\) on \(0\le i<q\), together with \(c_g\) at \(n-1\). All unlisted entries vanish. The recurrence gives the ordinary tight rows and columns. Later rows see \(c_1=1/q\) at zero, the zero column binds by \(c_q+qc_g=1\), and the final diagonal alone is harmless. Hence
\[
                   1/v_q=\sum_{j=1}^g c_j=1+(1-(-1/q)^g)/g^2 .
 \tag{21}
\]
The direct open-rank test allows the diagonal of one selected tail to meet the open footprint of another. On \(C_g\) a packing by disjoint closed footprints can select only \(\lfloor g/2\rfloor\) tails. This distinguishes the test from [Pillar 44, §2.3](../astra_datg44_directed_additive_combinatorics_plunnecke_bsg_gowers_allq/report.md).

### Theorem 5. Forced zeros at a partition and spacing along a shortest return

Let \(S\) consist of \(q\) nonempty disjoint finite classes \(S_i\). Suppose each vertex of \(S\) has at most one predecessor in \(S\), and the predecessors in \(S\) of each outside vertex lie in a single class. Start with every member live. Whenever a class has just one live member, erase all its live successors in \(S\). Continue to stability or an empty class.

There exists a packet supported on \(S\) with mass \(1/q\) in every class if and only if no class empties. If each class has an outside target hit by all its members, the mass condition follows automatically for packets on \(S\). When all original class sizes are at least two, equality \(v_q=1\) requires a column probability supported on the outside targets hit by an entire class, with total \(1/q\) on each class's full targets and score at least one at all outside vertices. This condition is also sufficient on finite graphs. In particular at most \(q\) full targets force strictness.

Independently, a finite free graph with underlying undirected girth at least \(q+2\) satisfies weighted CH. It suffices that a shortest directed cycle of length \(l\) have the following local spacing property. For every outside target hit twice or more from the cycle, successive hitting positions around it are at least \(q\) apart. A sink is a separate sufficient condition.

**Proof.** A sole survivor must carry \(1/q\) and forces its successors to zero, proving necessity at every stage. Conversely split each class mass equally among its survivors. A live internal target receives from at most one live predecessor, which cannot be a sole survivor. Its load is at most \(1/q+1/2\le1\). A dead target costs at most one, and an outside target receives from at most one class. The full targets give the \(q\) separate mass upper bounds, hence equality in all of them. If the original sizes are at least two, no erasure occurs. Every internal column has load at most \(1/(2q)+1/2<1\), so the binding columns are exactly the full targets. Pairing forces the asserted support and, from the tight scores of each class, its mass. The converse follows by pairing the exhibited laws. A support of size at most \(q\) induces an acyclic graph. A sink there scores at most \(1/q\) under the required class masses. This proves strictness.

For spacing, take the uniform law on the shortest cycle. It is chordless, so internal loads are \(g/l\le1\). Each outside target is hit at most \(\lfloor l/q\rfloor\) times by spacing, also true for a single hit. A gap shorter than \(q\) between distinct hitters would make an undirected cycle of length at most \(q+1\) through the target. In the acyclic finite case take a sink point mass. On an oriented forest one can use the same sink rule or on a directed ray take \(g\) consecutive vertices, whose induced edges are oriented along the ray when it is directed. No two of them have a common outside successor, so the directed ray packet works. At a root from which there is no directed path of length \(q\), a longest such path ends at a sink. This proves a radius-\(q\) rule for forests by averaging all eligible choices of longest paths capped at \(q\). \(\square\)

**Separation from all the expectations (20).** Use consecutive intervals of lengths \(s_i\ge2\) on a directed cycle, one for each of \(q\) classes. Add a hub \(y_i\) receiving from its full interval and sending to every member of the next interval. There are no other arcs. The graph is strong. Every step stays in its class (including the hub) or advances one class. Internal arcs are acyclic. A walk closing in at most \(q\) steps would have to advance at every step. It cannot visit a hub since entry is internal, and advancing along the original cycle lands at a first position that cannot immediately advance. A proper nonsingleton module containing a proper nonempty subset of the cycle must be the two exits of an entering cycle tail. If the successor is internal to the same interval, the second point of the next interval distinguishes it from the hub. If it is the first point of the next interval, its own hub distinguishes it. All cycle vertices force all hubs, and hubs alone are distinguished by their incoming intervals. Thus these graphs are prime.

In \(H\) every interval is a clique. Each nonfinal tail conflicts also with the previous hub, and each final tail with its own hub. The previous hub conflicts with all but the final tail of this interval and the final tail of the previous interval. Thus the \(s_i\) tails and the previous hub all have closed degree \(s_i+1\). Consequently \(Z_k=\sum_i\min(k,s_i+1)\le qk\) for **every** rank. Theorem 5 proves strictness. Explicitly add \(\epsilon=(q-1)/(2q^2)\) at each hub to the equally split packet and divide by \(1+\epsilon\). Hub loads before division are \(1+\epsilon\), and internal loads at most \(1/(2q)+1/2+q\epsilon=1\). The new mass is \((1+q\epsilon)/(1+\epsilon)>1\). With lengths \(6,2,\ldots,2\) the large hub defeats the uniform probability since \(1+6q>3q+4\).

**An irregular equality example.** Take \(g\) cyclic layers \(\{X_i,Y_i\}\), with \(X_i\) sending to both next points, \(Y_i\) to \(X_i,X_{i+1}\), and \(Y_0\) also to \(Y_1\). The layer advance proves freeness, and the \(X\)-cycle gives strength. A module meeting two layers forces \(X_{i-1}\) for every touched layer \(i\), since this tail hits the entire layer and no other. This forces all \(X\)'s and then every \(Y_i\) by its partial incidence. A single-layer pair is distinguished by \(Y_{i-1}\) if the preceding extra link is absent, and by \(Y_{i+1}\) if the following one is absent. At least one is absent. The vertices of indegree three are exactly the \(X\)'s. Put \(1/g\) on each of them on both sides. Every \(Y\)-row scores \(2q/g>1\) and every \(Y\)-column costs \(q/g<1\). The resulting radius-one strategies are unique, since both supports are forced and \(I+qA_{C_g}\) is invertible modulo every prime dividing \(q\). This is a strong prime tight graph with nonconstant degrees and a failing uniform dual.


## 6. Descriptive invariants and substitution

Fix a compatible Polish topology when category or continuity is involved. For \(\mathcal R\) equal to arbitrary, Borel, Baire measurable, completed \(\mu\)-measurable or continuous, write \(\vec\chi_{\mathcal R}\) for the least finite number of colors with acyclic color classes, infinity if none. Write \(\kappa_{\mathcal R}\) for the least \(k\ge1\) for which an independent set in that class absorbs every vertex by a directed path of length at most \(k\), infinity if none. The indicator takes discrete values. These conventions give \(\vec\chi_B,\vec\chi_{\rm BM},\vec\chi_\mu,\vec\chi_c\) and parallel kernel indices. Unless specified otherwise the requirements hold everywhere. In the completed and Baire classes one can extend arbitrarily across invariant null or meager remainders if ordinary solutions there exist. For both indices the arbitrary value is at most each of the measurable and Baire values, each is at most the Borel value, and the latter is at most the continuous value. None of these comparisons uses an inclusion between category and measure.

For a set of arcs \(F\) use cost \(\int |F(x)|\,d\mu(x)\), outgoing arcs per vertex. Let \(\mathrm{del}_{\mathcal R}\) and \(\mathrm{rev}_{\mathcal R}\) be the infimal costs to delete or reverse arcs to make the graph acyclic. The latter is the distance to an acyclic orientation of the underlying graph. For a measure cost require the set also to be edge-measurable, including when asking for Baire regularity. One may instead require a pointwise bound on the number of outgoing changes and take the least such bound. Deleting reversed edges always suffices. On finite graphs sorting a remaining DAG topologically and reversing precisely the original backward edges proves equality of the two costs. Any Borel injection into the reals orders a standard Borel space, so an unrestricted Borel acyclic reorientation always exists. Its cost can matter. In topological statements arc tests are continuous on the arc space with its relative topology.

### Theorem 6. Substitution with a measurable base

Let \(B\) be a locally finite Borel base. Replace \(x\) by a finite nonempty labeled digraph \(H_x\) of size \(s_x\), joining fibers completely in the direction of each base arc. Assume Borel fiber data, locally constant for continuous statements. For a p.m.p. base assume \(\bar s=\int s_x\,d\mu<\infty\) and give the extension measure \(d\mu(x)\) times counting on the fiber divided by \(\bar s\). The extension is p.m.p., and free exactly when the base and every fiber are free. Give the extension the disjoint labeled-sheet topology in topological statements. The following formulas hold.

1. A dichromatic \(l\)-coloring exists precisely when one can assign palettes \(L_x\subseteq[l]\) of size \(\vec\chi(H_x)\) such that every \(\{x:i\in L_x\}\) is acyclic in the base.
2. A radius-\(k\) quasi-kernel exists precisely when the occupied base set \(S\) is independent and absorbs in \(k\) steps, and each occupied fiber admits a radius-\(k\) quasi-kernel internally **or** lies over a point with a positive base walk of length at most \(k\) to \(S\), possibly returning to its starting point.
3. For deletion or reversal, write \(f(H)\) for the finite minimum **count**, and \(F\) for a base correction of the same kind. For Borel and completed measurable corrections,
\[
 \mathrm{cost}_{\rm ext}=
  \frac{\int f(H_x)\,d\mu(x)+
       \inf_F\int\sum_{x\to y\ {\rm in}\ F} s_xs_y\,d\mu(x)}{\bar s}.
 \tag{22}
\]
4. For the measurable packing density put \(b_x=v_q(H_x)\). Then
\[
 a_q({\rm ext})=\bar s^{-1}\sup\left\{\int t\,d\mu:
    t\ge0,\quad b_xt_x+q\sum_{y\to x}t_y\le1\right\}.
 \tag{23}
\]
In 1 and 2 selections have the requested regularity.

**Proof.** Base partial bijections restricted according to the available labels, with arbitrary changes of fiber label, preserve the displayed counting lift. This proves the graphing claim. A mixed cycle projects to a positive closed walk on deleting constant runs. Conversely one can lift any base cycle by arbitrary representatives. Applying this to a color shows that its occupied fibers must be acyclic in the base, and that this condition plus internal acyclicity suffices. Trim each palette to its required size in label order and choose a fixed least internal coloring. This proves 1. For 2, complete joins force independence between occupied fibers. From an unoccupied fiber the shortest distance is exactly that to the occupied base set. Within an occupied fiber any external path ending in a chosen point projects to a positive walk to the occupied set, and such a walk can land at any chosen point in its terminal fiber. Use a least internal solution when one exists, and a singleton otherwise. In the latter case the required external walk is guaranteed. Finite label searches and the clopen decomposition by fiber type preserve the stated regularities.

For (22) internal corrections are necessary. Choose one uniform representative in every fiber, independently for adjacent base points, by using a countable proper Borel coloring and one independent uniform random variable per color. Restriction gives an acyclic corrected base graph at every realization. Each changed cross arc from \(x\) to \(y\) contributes \(1/(s_xs_y)\) to the probability of changing that base edge. Integrate with weight \(s_xs_y\) and apply Tonelli. For completions, remove a saturated null set before taking representatives, using the original correction on the exceptional fibers for the restriction. This gives the lower bound. Conversely correct all joins in a chosen base correction and solve each fiber optimally. Projection of cycles proves the upper bound even when only an infimum is available.

For (23) take \(t_x\) to be total packing mass in the fiber. The maximum internal column load is at least \(b_xt_x\) and external contributions are constant on each fiber. Conversely use \(t_x\) times an optimal internal probability, selected from the countable list of labeled finite graphs. This proves both inequalities and the formula. For finite graphs the equivalent compressed game has diagonal \(b_x\) and off-diagonal matrix \(qA_B\). The cover side follows by distributing each fiber mass according to an optimal internal column law, or directly by (1). \(\square\)

## 7. Aperiodic shifts and exact separations

### Theorem 7. A phase criterion for the directed line and its powers

Let \(T\) be an aperiodic Borel automorphism, a homeomorphism for category and continuity, with p.m.p. law when measure is under discussion. Use arcs \(x\to T^j x\) for \(1\le j\le d\). All such graphs are acyclic and free, with dichromatic number one, zero deletion and reversal costs, and \(a_q=1/(1+qd)\) in the p.m.p. case. The kernel index is one exactly when there is a phase of the requested regularity
\[
              c(Tx)=c(x)+1\pmod {d+1}.
 \tag{24}
\]
It is otherwise two in the Borel, Baire and measurable classes, and also in the continuous class of zero-dimensional Polish homeomorphisms. On a connected space with \(T\) a homeomorphism the continuous index is infinite.

For an irrational rotation on the circle the three Borel, Baire and Haar indices are two. For an infinite odometer \(X=\varprojlim\mathbb Z/n_j\), \(n_j\mid n_{j+1}\), with translation by one, all four indices are one if \(d+1\) divides some \(n_j\), and two otherwise. In particular the same unmarked rooted line can have different measurable kernel indices.

**Proof.** Positive displacements preclude cycles. The constant density is both a packing and a cover. On each orbit independent successive marks have gaps at least \(d+1\). Absorption within \(k\) forces marks unbounded in both directions and gaps at most \(kd+1\), by testing the point just after a mark. These conditions also suffice by splitting any positive displacement up to \(kd\) into at most \(k\) steps. At \(k=1\) the gaps equal \(d+1\), giving the phase by distance from the preceding mark. Conversely use phase zero. A maximal independent set in the undirected \(d\)-power has gaps at most \(2d+1\). Construct it greedily on countably many independent Borel classes. In the zero-dimensional case use the clopen classes of §4. The chosen set is open as a union of clopen stages, and the complement is open because it is covered by neighbors of chosen points. On a connected space the only continuous binary functions are constant.

For irrational rotation every positive power has dense orbits. Haar ergodicity follows by invariance under the dense translation subgroup and continuity in \(L^1\) of translations, first on continuous functions and then by approximation. A set invariant under all translations modulo null sets has measure zero or one by integrating the overlap. For category, an invariant Baire set that is nonmeager is comeager in some open set, and translates of that open set cover the space. Thus a phase partition into \(d+1\) cyclically permuted invariant sets for \(T^{d+1}\) is impossible. A Borel phase would in particular be measurable.

For the odometer put \(h=d+1\). The closure of \(h\mathbb Z\) has index \(e=\lim_j\gcd(h,n_j)\). Indeed these divisors stabilize and the finite projections of the subgroup are precisely the multiples of those divisors. Its \(e\) cosets are clopen and \(T^h\) has dense orbits on each. The same measure and category arguments give at most \(e\) nonnull or nonmeager phase classes, whereas cyclic permutation requires \(h\). If \(e=h\), projection gives a continuous phase. This proves the classification. \(\square\)

On the free part of a Bernoulli \(\mathbb Z^d\)-shift the single-generator version of (24) fails for product measure and category by mixing of the corresponding powers. Cylinder events become independent at large displacement and cylinders form a base. For the full positive-generator graph the coordinate-sum height on each orbit proves acyclicity, gives an ordinary parity kernel, and the constant optimum is \(1/(1+qd)\). The same observations use word-sum height on the positive \(\mathbb F_d\) graph. A multi-exit kernel need not be parity, so the single-generator obstruction alone gives no nonexistence theorem for that different problem.

### Theorem 8. A simultaneous dichromatic and kernel obstruction with full support

For every \(q\) an aperiodic shift admits the following finite decoration \(\mathcal D_q(T)\) of its orbits. In each of the four regularity classes, on zero-dimensional Polish shift spaces, the two indices are
\[
 (\vec\chi_{\mathcal R},\kappa_{\mathcal R})=
 \begin{cases}
 (2,1)&\text{if a parity phase exists in }\mathcal R,\\
 (3,2)&\text{otherwise}.
 \end{cases}
 \tag{25}
\]
The arbitrary pair is always \((2,1)\). There are full-support p.m.p. examples realizing both measurable and Baire phases without a Borel phase, either of the former two without the other, and a Borel phase without a continuous phase. Write \(m=g,\ b=m(m-2),\ h=1+2b\). With counting lift on the \(h\) tags,
\[
  \mathrm{del}=\mathrm{rev}=\frac{m-1}{h},\qquad
  a_q=\frac{b+1/m}{h}.
 \tag{26}
\]
The feedback optima are attained continuously. On a finite cyclic base of length \(n\ge m\) the minimum feedback count is \((n+1)(m-1)\), the game value is \(1/[n(b+1/m)]\), and the two indices depend on parity as in (25).

**Proof.** For each edge \(x\to Tx\) keep the two endpoints as successive singleton layers of a directed \(m\)-cycle of layers. The other \(m-2\) layers are fresh directed \(m\)-cycles. Consecutive layers have complete forward joins, ending back at \(x\). Give every fresh vertex its own new sink and an arc to it. The tags are clopen copies of the base. On a line all simple cycles are confined to one decoration, since adjacent decorations meet at cut vertices. In one decoration a cycle is internal or traverses every layer. On a finite cyclic base a simple cycle traversing more than one decoration must go around the base and thus has length at least \(n\). These observations prove freeness.

Both colors must occur on every internal cycle in a two-coloring. Equal endpoint colors would give a monochromatic transversal. Conversely alternate the singleton colors and use a fixed nonconstant binary coloring in each internal cycle. Any cycle going around the base visits all the singletons. Three colors suffice by putting color three on the singletons, changing one of them to color one on a finite odd base, with both colors one and two internally. The sinks are arbitrary. A kernel must include every sink and hence no internal vertex. At a singleton its only possible chosen successor is the next singleton, so the bits alternate. The sinks alone absorb in two steps, using the first internal layer of the preceding decoration. The equivalences preserve regularity by restriction to clopen tags and the explicit extensions.

Each decoration requires one change in each internal cycle and one along a transversal, all edge-disjoint. Delete or reverse the singleton join and one closing edge of each internal cycle. After correction all inter-singleton travel goes backwards along the line, with no internal cycle. On a finite ring keep one exceptional singleton join and instead cut its \(m\) outgoing joins from the second singleton to the first internal layer of that decoration. This breaks the reverse ring, and reversing those same arcs also leaves a DAG. For the lower bound take the internal cycles and one transversal per decoration using label zero. In addition, for each other label take a reverse trip around the ring through that label in every internal layer. These \(m-1\) extra cycles are disjoint in edges from each other and from the preceding cycles. Finally put packing and cover one at every sink, \(1/m\) at each singleton, zero elsewhere. Singleton scores and loads are one, internal rows see their sinks, internal columns receive at most \(q/m\), and sink columns bind. This proves (26) and its finite version.

**The shifts.** In each shift use the free part, obtained by removing the countable union of closed periodic point sets. The following measures give it full mass. Ordinary phase choice uses one representative per orbit.

* In the binary full shift with fair product law, \(T^2\) is mixing by disjoint cylinders, hence ergodic by approximation, and topologically mixing. A nonmeager invariant Baire set is comeager on an open set whose translates have dense open union. Thus there is neither a measurable nor a Baire parity. Replace the law by the equal mixture of independent coordinates with alternating biases \(1/3,2/3\) and its shifted phase. Almost surely the frequencies on the two parities distinguish the phase. For completeness, the variances of the empirical means on the square subsequence are summable, so Chebyshev and summability give convergence there, and adjacent squares have relative gap tending to zero. Extend on the exceptional invariant null set by choice. Category still forbids a phase.
* In the alphabet \(\{0,1,\#\}\) require every two markers \(\#\) to be at even distance. The constraint is closed. The open set with some marker is dense, since any allowed finite word can be extended aperiodically with a marker. It has a continuous parity determined by any marker position. Choose a uniform parity and independently use all three symbols with positive probabilities on that parity and fair binary symbols on the other. The resulting invariant law has full support and sees a marker almost surely. Arbitrary orbitwise extension gives both Baire and completed measurable parity. The closed markerless layer contains the free binary shift, so no Borel parity exists. Giving half the measure instead to the fair binary shift keeps full support and the Baire solution, and precludes a measurable phase.
* Keep the marked points and only those markerless points with one \(1\) or with two \(1\)'s at odd distance. This is a Polish subspace, since the excluded markerless sets are a countable union of closed sets witnessing zero ones, at least three ones, or an even-distance pair. The marked probability still has full support. The leftmost \(1\) gives a Borel parity on the remainder. Points with ones at \(0\) and odd \(l\to\infty\), and their translates by \(l\) moving the latter one to zero, both converge to the same single-one point. Their colors must differ, ruling out continuity.

All arbitrary extensions used here are on invariant meager or null sets for the regularity claimed. This proves the separations. \(\square\)

The dichromatic construction also works on each oriented basis edge of a free-group tree. Every simple cycle stays within one decoration, so two colors require and suffice for a parity coloring of the whole tree. On a Bernoulli action the square of even one generator is mixing, ruling out measurable parity. Three colors work as above. This argument needs no determinacy theorem.


## 8. Two compact limits of tight intervals

### Theorem 9. The circle and the first differing digit

Use Haar probability. For a Borel digraph with possibly uncountable sections define the dense credited score of a probability \(\nu\) to be
\[
                 S_\nu(x)=\nu\{x\}+q\nu(O(x)).
 \tag{27}
\]
In this section the value is \(\sup_\nu\inf_x S_\nu(x)\) over Borel probabilities. The dense feedback cost is product measure of the arcs changed. These dense objects are outside the locally finite setting.

1. On the circle take \(x\to y\) when \(0<(y-x)\bmod1<1/q\). The value is one. The maximizing laws are exactly the atomless probabilities invariant under translation by \(1/q\). The Borel, Baire and Haar dichromatic numbers are two and their kernel indices one. Both feedback minima are \(1/(2q^2)\). No continuous finite coloring or continuous quasi-kernel exists.
2. Fix \(m=qd+1\), \(d\ge1\). On the inverse limit of digit strings in \(\{0,\ldots,m-1\}^{\mathbb N}\), orient distinct strings by the first differing digit according to \(I(m,d)\). The value is one, with **unique** maximizing law Haar. Even countably many ordinary acyclic classes cannot cover the space. In the Borel, Baire and Haar classes the kernel index is one if \(d+1\mid q-1\), two otherwise. There is no continuous quasi-kernel. Both feedback minima, attained by continuous arc tests, equal
\[
                         \frac{d(d+1)}{2m(m-1)} .
 \tag{28}
\]

**Proof. Finite intervals.** In \(I(n,d)\) with \(n=qd+1\), a closed walk through \(q\) or fewer steps cannot wind once. Uniform laws attain one and are unique by invertibility of \(I+qA\) modulo \(q\) and tightness of every row and column. Cutting the cyclic order deletes \(d(d+1)/2\) backward arcs by summing the counts for steps \(1,\ldots,d\). In any acyclic remainder, the last \(d\) vertices in a topological order lose at least \(d,d-1,\ldots,1\) outgoing arcs respectively, counted from the end. This gives both minima. Splitting the order into consecutive pieces of sizes \(d,n-d\) gives two acyclic classes since no step can wrap within either piece. There is a cycle. A quasi-kernel has successive cyclic gaps in \([d+1,kd+1]\), by the proof of Theorem 7, counting the full circle as the gap of a singleton. Thus radius one is possible exactly if \(d+1\mid n\), or \(d+1\mid q-1\). At radius two put \(l=\lceil n/(2d+1)\rceil\). If \(l\ge2\), then \(n\ge(l-1)(2d+1)+1\ge l(d+1)\), so distribute the excess among \(l\) gaps up to \(2d+1\). For \(l=1\) one gap works.

**Circle.** The finite intervals converge in the dense sense by dividing the circle into \(n\) equal consecutive cells. The finite step kernel differs from the circle relation only within distance \(2/n\) of the two displacement endpoints. The open endpoint prevents a length-\(q\) return even pointwise. Incoming and outgoing Haar masses are \(a=1/q\), so Haar attains one and Haar averaging of (27) gives one for any input, by Fubini. At equality \(x\mapsto\nu((x,x+a))\) equals \(a\) almost everywhere, since there are only countably many atoms. Integrating against the derivative of a smooth periodic test \(\phi\) gives
\[
                  0=\int(\phi(y)-\phi(y-a))\,d\nu(y).
 \tag{29}
\]
Hence \(\nu\) is translation invariant under this step by uniform approximation. Its half-open intervals of length \(a\) all have mass \(a\), since \(q\) translates partition the circle. An atom at \(x\) would give \(S_\nu(x)=1-(q-1)\nu\{x\}<1\). Conversely every atomless invariant law works everywhere. If one uses essential infimum with respect to Haar, the exceptional atomic points are invisible and every such invariant law works.

Two consecutive half-circles are acyclic, and the equally spaced \(g\)-cycle supplies the lower bound. The \(q\) points at multiples of \(a\) are independent and absorb, by the strict endpoint convention. Connectedness rules out nonconstant continuous discrete labels, and neither the empty nor the full set is a target. The linear cut deletes or reverses area \(\int_0^a t\,dt=a^2/2\). For the lower bound take \(n\) independent Haar points. Conditional on a given source, its outdegree is binomial with mean \((n-1)a\). The fourth centered moment is at most \(4n^2\), since only a quadruple repetition or two equal pairs survive expansion. By a union bound the minimum degree is at least \((n-1)a-\epsilon n\) with probability tending to one for each \(\epsilon>0\). The last-vertices argument then forces at least \(\delta(\delta+1)/2\) changes for minimum degree \(\delta\). Expected changes equal \(n(n-1)\) times the measured cost. Divide, pass to the limit and let \(\epsilon\downarrow0\). In the continuous arc category the circle arc space is connected, parameterized by the source and displacement in \((0,a)\). Only total deletion succeeds, and even total reversal keeps cycles.

**Digit limit.** Regard digit strings as the compact group of \(m\)-adic integers with the least significant digit first. Equal initial digits give identical carries under translation, so the first differing digit difference is unchanged. This is the inverse system of digit spaces for **lexicographic powers** with truncation of coordinates. Its finite kernels disagree with the limit only on pairs with identical prefixes, of probability \(m^{-l}\) at depth \(l\). It is distinct from projecting the growing step intervals along cyclic quotient maps, which need not preserve arcs. Every finite short cycle would appear on a sufficiently deep finite quotient. Each Haar row and column has mass \(\sum_{j\ge1}d/m^j=1/q\). The same averaging upper bound applies. For any maximizing law the score equals one Haar-almost everywhere. Average it conditionally in each prefix cylinder at level \(l\). The internal Haar column mass relative to the cylinder is \(1/q\), exterior joins are complete, and the diagonal averages to zero. The vector of cylinder probabilities therefore solves \((I+qA_l)b=\mathbf1\) for the finite power \(A_l\). Its uniform solution is unique by reduction modulo \(q\). This holds for every depth and cylinders determine the law.

An acyclic set misses at least one child inside each cylinder, since otherwise representatives of a digit cycle give a cycle. It is nowhere dense and has outer measure at most \(((m-1)/m)^l\) at each depth by covering with the surviving cylinders. Thus even countably many do not suffice. A kernel projects to a kernel at the first level by independence and absorption. Conversely the infinite product of a finite radius-\(k\) quasi-kernel with itself is closed and independent. At the first digit outside the chosen set lift an absorbing path, keeping the previous digits fixed and ending with any allowed suffix. This proves the index assertion. Every nonempty open set contains a cylinder, hence an arc, excluding continuous independent targets.

For feedback, within each cylinder sample independent uniform representatives in its \(m\) children. The expected number of changed cross arcs is at least \(d(d+1)/2\) by the finite result. At depth \(j\) the resulting total area lower bound is \(m^j m^{-2j-2}d(d+1)/2\). Sum over first-difference levels, which are disjoint. The lexicographic cut attains the sum in (28), and is continuous on distinct pairs. \(\square\)

The two compact examples attain the floor \(1/q\). Calling either an unconditional global extremizer would assume precisely the unresolved comparison with \(\alpha_q\) of Pillar 26. The sparse odometer of Theorem 7 has finite degree and sees a different normalization even on the same compact space.


## 9. Exact finite verification and remaining questions

The proofs above are uniform in the cutoff. The [standalone verifier](verify_astra_datg57.py) checks finite instances with \(q\in\{2,3,5,7\}\). A pair of feasible vectors of equal total certifies each claimed LP optimum by (1). A feasible packing of mass strictly greater than one suffices where only strictness is claimed. All arithmetic on weights, loads, probabilities and bounds uses integers or rational fractions. The script uses no numerical optimizer, random samples or external data.

| Calculation | Finite checks |
|---|---|
| Duality and transport | Nonconstant tests of (2), repaired pairs for \(T=1,3,8\), root comparisons after truncating to radius \(2T+2\), and reversed hitting and survival sums through \(q+4\). |
| Diameter and ambiguity | The breakpoints of (11) on the grid \(0,1/12,\ldots,3\), the diameter bound on small optimal pairs, and 12 pairs from (13) at radii \(1,2,5\). The histograms contain translated vertex sets and all induced arcs. Equality of these more detailed histograms implies unmarked equality. Both LP totals, kernels, colors, four disjoint cycles and a four-edge cut are checked. |
| Local packets | Rectangular packing and cover on every radius-\(2q\) ball of \(C_{8q+1}\), separated centers on \(C_{7q}\), total variation contraction and (16) for translated windows, the equal-order LOCAL lower bound, and the eight local bit patterns in §4. |
| Finite pieces and actions | Exact internal and extended laws on paths cut from a ring, square Følner windows on directed tori, and four finite Schreier models. The latter complete the two partial right translations of a free word ball to permutations, adding a label coordinate and a height modulo \(g\). The check concerns the designated tree ball through depth three and the full finite graph's girth and LP, without a claim of global tree structure. |
| Weighted criteria | Open ranks with explicit permutation enumeration up to order seven, the fan equalizers, rank sums through eight on the unequal intervals, the forced erasure rule with both outcomes, a shortest cycle with a saturated outside target, and the irregular tight two-point layers. Pair closure tests primality of the fan, partition and equality families and of the marked pairs with \(k\le6\). |
| Substitution and compact models | Twelve tight intervals and twelve two-level powers, unequal and independent fibers, two-color palettes, an external absorption path, product targets, feedback counts, finite cyclic phases, and the loss of the diagonal at an atom on a circle grid. |
| Descriptive obstructions | Eight decorated cyclic quotients of lengths \(g,g+1\), including all singleton choices for kernels, the radius-two set, acyclic colorings, disjoint cycle lower bounds, acyclicity after both corrections and exact packing and cover masses. Finite marked words also test the phase rule. |

Run from the repository root.

~~~bash
/usr/bin/time -v env OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg57_directed_borel_combinatorics_graphings_local_allq/verify_astra_datg57.py
~~~

The measured run took **1.85 seconds** elapsed and **19,184 KiB** peak resident memory. Exit status was **0**, with zero warnings and no Python bytecode files or cache directories in the pillar directory. Finite periodic tests cannot establish nonexistence of a Borel selector, mixing, weak compactness or any universal inequality. Those conclusions use the proofs above.

### Questions left by the estimates

1. **The finite obstruction.** By (8) any weighted counterexample at cutoff \(q\) has every component of diameter at most \(2q-2\). Can the equality and slack information in (10)–(12) force a rank certificate or a feasible partition after passing to a smallest counterexample? A sufficient argument must also handle heavily overlapping predecessor sets outside the selected rows.
2. **Exact recognition.** What is the least ball radius determining the predicate \(v_q=1\) from the probability histogram on connected free digraphs? The two cycle lengths give a lower bound linear in \(q\) without order information. What is the optimal leading constant, and how much does supplying order change it?
3. **Optimal measurable laws.** Formula (6) gives finite-radius feasible laws arbitrarily close in mean. For which compact zero-dimensional graphings is the exact optimum attained by a continuous law? How does the answer change if one requires a single law optimal simultaneously for every invariant probability on a given presentation?
4. **Quantitative amenability.** At a prescribed radius, how close is the optimal energy in (15) to the least edge mass cut by finite classes of comparable diameter? The proof loses a factor in rounding and an additive radius when converting probabilities into packets. Determine the optimal tradeoff for positive grid actions and regular trees.
5. **Sparse and dense limits.** Which additional marks on growing-degree finite models retain enough information to transfer the diagonal credit in (27) and the essential degree floor of \(U_0\) simultaneously? Neither the unmarked locally finite limit nor the product-measure kernel of a sparse graphing does this.

The results settle the stated packing and separation problems under their explicit hypotheses. **Unrestricted all-\(q\) Caccetta–Häggkvist remains open.**

