# Minimum boundaries, descent and two-sided ball constraints

**DATG · Pillar 38 · All integers \(q\ge 2\)**

## Abstract

For a rooted minimum boundary, charging a marked arc to its head exchanges the two marginal measures. We compute the resulting signed term, construct a measurable descent order, and give quantitative cut and path tests for the charge that remains. At a hypothetical supercritical regular maximum, every sufficiently small lower part of this order must export a prescribed mass of marked arcs that do not descend.

The sharp supremum of \(|D|/(\int L+\int C/(q-1))\) over finite strong digraphs is **\(q-1\)**, with either uniform or arbitrary positive vertex masses. The bound is strict in finite order and attained in an atomless model. The stronger inequality \(|D|\le\int L\) fails even for strong digraphs regular in both directions. We compute the exact deficit of the earlier out-regular corridor.

For one law the forward and backward minimizing lattices are dual. For two laws, overlapping least sets force a reversal of the relative prices of two disjoint pieces of their boundaries. Pinning forward and backward balls gives a supermodular array of minimum cuts. We characterize exactly when a fixed average of the resulting bounds works for **every** positive change of vertex law. The characterization uses the positions on returns of length \(q+1\) and yields weighted CH certificates without a symmetry assumption.

The sharp ratio concerns unrestricted **average** degree. It does not determine the sharp ratio under out-regularity. The comparison needed at a general regular maximum, and hence unrestricted Caccetta–Häggkvist (CH), remains open here.

## 1. Conventions and the question

Let \(S\) be binary on a standard probability space. Our basic models are atomless spaces and finite spaces of positive masses. Write \(O_x,I_x\) for the outgoing and incoming sections and \(T\) for integration against the outgoing row. The kernel is \(q\)-free if the integrals of the cyclic products of \(S\) of lengths \(2,\ldots,q\) vanish. We exclude loops at atoms. Equivalently in a finite graph there is no positive closed walk of length at most \(q\). In particular \(S+S^\top\le1\) almost everywhere. A kernel with values in \([0,1]\) may be replaced by its positive support for upper bounds on the outdegree floor. All support and set assertions below use the relevant null sets.

Use the positive-length balls
\[
 N(F)=\{v:\textstyle\int_F S(u,v)\,d\mu(u)>0\},\quad
 G_x(F)=F\cup O_x\cup N(F),\quad B_0(x)=\varnothing,\quad
 B_{j+1}(x)=G_x(B_j(x)).
\]
Write \(B_j^-\) for balls in the transpose. Thus \(B_r\cap B_s^-=\varnothing\) at almost every root for \(r+s\le q\), by integrating the two paths with their endpoints identified. In finite graphs \(x\notin B_q(x)\). Put
\[
 a_x=\mu\{x\},\qquad d_x=\mu O_x,\qquad d_x^-=\mu I_x,\qquad e=\int d\,d\mu.
\]
The finite target at a law \(\mu\) is \(\min_x(a_x+q d_x)\le1\). For all laws this is \(v_q=\max_{w\in\Delta}\min_i((I+qA)w)_i\le1\), with adjacency in tail rows. Uniform weights give \(n\ge1+q\delta^+\). The atomless target is \(\operatorname{ess\,inf}d\le1/q\). We retain the original \(C\) in the ratio and use \(C-a\) for the sharper finite score.

For context, if \(\alpha\) is the supremum of the atomless floors, then \(q\alpha=\sup v_q\) over finite \(q\)-free graphs. Indeed, sampling independent points gives a \(q\)-free graph almost surely. Conditional binomial concentration and a union bound approximate a positive floor from below. Conversely, use cells of masses \(w_i\), complete joins along \(A\) and a forward circular interval of relative length \(1/q\) inside each positive cell. A crossing cycle compresses to a closed walk, and the inner rows have score \(q d=w_i+q(Aw)_i\). Zero cells may be dropped. The forward circle itself gives \(\alpha\ge1/q\). In particular a finite literal violation with \(q\delta^+=n\) already gives a strict continuum violation. For the converse implication from an excessive continuum floor use the same sampling argument.

We use the existence and description of the regular maximum \(U_0\) and the bilateral realization only as inputs from [Pillar 26, §§1, 7–9](../astra_datg26_continuum_extremizer_u0_and_variational_allq_strike/report.md). All implications concerning those models below are conditional on the stated properties. One elementary property used repeatedly is
\[
 \operatorname{ess\,inf}_{u\in F}\mu(O_u\cap F)\le\alpha\mu F
 \quad(\mu F>0) .                                                     \tag{1}
\]
This follows by restriction and normalization on any atomless model.

The finite antecedents are the marked-arc argument in [Pillar 2, §2.1](../astra_datg2_nonnormal_operator_resolvent_lovasz_allq/report.md) and the rooted return cut and two endpoint bound in [Pillar 4, §3](../astra_datg4_beyond_hamidoune_submodular_isoperimetry_allq/report.md). The indexed control `CH.StrictCorrection.MoserStationaryMinimumControl` already warns that averaging ordinary minima under a stationary law can lose surplus. We will distinguish a change of averaging law from a change of the cut costs.

## 2. Two measures and one charge

Call \(F\) admissible at \(x\) if it avoids \(I_x\). Minimize \(c_x(F)=\mu(G_x(F)\setminus F)\) on these sets. Write \(K_x,U_x\) for the least and greatest minimizers, \(\kappa_x\) for their cost, \(k_x=\mu K_x\), and \(\partial_x=G_x(K_x)\setminus K_x\). At a finite root the least set **omits** \(x\). Deleting it does not increase the cost, since \(O_x\) is pinned and no member can send to \(x\). Adding it back gives the rooted-set convention of Pillar 4. The greatest set includes it.

Use the following relations and row masses.
\[
\begin{aligned}
 M(x,y)&=1_{O_x\cap K_x}(y),&
 D(x,y)&=M(x,y)1_{\{x\notin N(K_y)\}},& R&=M-D,\\
 m&=M1,& b&=D1,& r&=R1,\qquad r'=R^*1,\\
 L_x&=\mu\big(\partial_x\setminus[(O_x\setminus K_x)\cup R^x]\big),&
 R^x&=\{u:R(u,x)=1\},\\
 g_x&=d_x-\kappa_x,& C_x&=1-d_x-(q-1)\kappa_x,\qquad C_x^0=C_x-a_x .
\end{aligned}                                                        \tag{2}
\]
An operator without an explicit measure uses \(\mu\). A relation in an integral denotes its indicator. We write \(|D|=\int D\,d\mu^2\) and \(\bar h=\int h\,d\mu\).

### Theorem 1. Decoupled excess and variation of the cost

All the sets above have jointly measurable versions. One has \(g,L,C^0\ge0\) and
\[
 g+L=m-r'=b+r-r'.                                                   \tag{3}
\]
For a probability law \(\nu\ll\mu\) put \([E]_{\nu,\mu}=\int E\,d\nu\,d\mu\) in tail, head order. Then
\[
\begin{aligned}
 \int(a+qd-1)\,d\nu
  &=(q-1)\left([D]_{\nu,\mu}+[R]_{\nu,\mu}-[R]_{\mu,\nu}
                     -\int L\,d\nu\right)-\int C^0\,d\nu .            \tag{4}
\end{aligned}
\]
For any integrable real \(f\), define \(\mathcal J_f(E)=\int_E(f(x)-f(y))\,d\mu^2\). The two interchangeable versions of the charge are
\[
 \boxed{\ \int f(g+L)\,d\mu
   =\int_D f(x)\,d\mu^2+\mathcal J_f(R)
   =\int_D f(y)\,d\mu^2+\mathcal J_f(M).\ }                          \tag{5}
\]
These formulas also work with arbitrary, possibly singular, row and cost laws in (4) if the common ambient support convention below is used.

For a bounded mean-zero \(h\), change the cost law itself to \((1+t h)\mu\) for small \(t\). At a fixed root the right derivative of \(\kappa_x(t)\) at zero is
\[
 \min_{F:\ c_x(F)=\kappa_x,\ F\ \mathrm{admissible}}
          \int_{G_x(F)\setminus F}h\,d\mu .                           \tag{6}
\]
The left derivative is the maximum. In particular choosing the least set alone in this derivative is generally unjustified.

**Proof.** We give details of the optimization because later we add pins and allow zero prices. In the weakly compact metrizable product of two \(L^2\) unit balls impose
\[
 0\le u\le v\le1,\quad u(z)\le v(y)\text{ a.e. on }S(z,y)=1,
 \quad u|_{I_x}=0,\quad v|_{O_x}=1 .
\]
The constraints are convex and norm closed by subsequence convergence. Minimize \(\int(v-u)\), breaking ties by minimizing \(\int u\). For a common level \(t\in(0,1)\), \(F_t=\{u>t\}\) is admissible and \(G_x(F_t)\subseteq\{v>t\}\) modulo null sets by Fubini. Indicator pairs are feasible. Integration over \(t\) proves equality of the primary minima and attainment by sets. Since \(G_x\) preserves unions and sends intersections into intersections, the cost is submodular. Intersections and unions of minimizers minimize. A minimizer of smallest mass is therefore contained in all the others. Almost all levels of the lexicographic optimum must give the same least set and its exact expansion, so the optimal pair is unique. Maximizing the secondary mass gives the greatest set.

Here and below, extra lower and upper pins on \(u\) work identically. For measurability take the pin indicators as strong \(L^2\) parameters. The pin constraints have closed graph by strong-weak pairing. On any weakly closed subset of the compact pair space the minimum of primary cost plus \(t\) times secondary cost is lower semicontinuous in the pins, by compact projection, with empty value \(+\infty\). On feasible parameters the right derivative at zero is the least secondary value on the primary face. Testing an optimizer of that face gives one bound, and a convergent subsequence of perturbed optimizers gives the other. Thus both lexicographic values are Borel. Equality of the two restricted values to the unrestricted ones tests membership of the unique optimizer in each closed subset. Weak and strong Borel structures agree by separability. Approximation by simple \(L^2\)-valued maps and a subsequence converging on the product give joint versions. The same derivative argument for secondary cost \(\int h(v-u)\), followed by coarea on the optimal face, proves (6). For example on a uniformly weighted directed cycle every cut stopping at a single other vertex minimizes. The derivative selects the cheapest perturbation among those vertices.

The empty set gives \(g\ge0\). For \(R(u,x)=1\), \(u\in I_x\cap N(K_x)\), so \(u\in\partial_x\) and \(u\notin O_x\). Disjoint counting gives (3). The first ball increment is \(d_x\) and the next \(q-1\) increments are costs of admissible sets. The ball misses the root at atoms, proving \(C^0\ge0\). Now \(a+qd-1=(q-1)g-C^0\). Integrating (3) exchanges the marginals on the incoming term and proves (4)–(5).

For singular laws take \(\rho=(\mu+\nu)/2\), assume freeness under \(\rho\), and define all pins, images and null sets using \(\rho\). Minimize with cost \(\mu\), breaking ties by **least \(\rho\)-mass**. In the preceding proof use \(L^2(\rho)\) and primary density \(d\mu/d\rho\le2\). At zero prices the expansion variable \(v\) need not be unique. The \(u\) variable is still unique by intersection and coarea, so test closed subsets in that coordinate alone and reconstruct the expansion from the set. Removing all zero-price vertices from a least set cannot raise cost. The counting proof now holds under \(\rho\), including (4). A kernel specified only up to \(\mu^2\)-null sets has no intrinsic values at singular rows. The common representative and freeness hypothesis address precisely this issue. \(\square\)

Taking \(f=1\) and restoring \(C\) gives
\[
 |D|-\bar L=\bar g,\qquad qe-1=(q-1)(|D|-\bar L)-\bar C.           \tag{7}
\]
In particular \(|D|\le\bar L\) would force **every** minimum to equal its outgoing cost almost everywhere. Moreover \(\int f(g+L)\ge0\) for \(f\ge0\). A positive tilt cannot make the net amount \(\int f g\) negative. At a regular atomless maximum of degree \(\alpha>1/q\) put
\[
 \Delta=(q\alpha-1)/(q-1).
 \qquad g_x=\Delta+C_x/(q-1)\ge\Delta.                              \tag{8}
\]
Every probability tilt sees the same score excess. In particular \(T^*\pi=\alpha\pi\) implies \(\mathcal J_\pi(S)=0\), and \(T^*p_n\to\alpha1\) in \(L^1\) controls full incoming columns. Neither relation replaces \(R\) by \(S\) in (5). For example \(\mathcal J_\pi(R)=-\mathcal J_\pi(S-R)\) under stationarity. No limit of \(\int p_n k\) or of the marked columns is needed in (4).


## 3. The order and the price of leaving its lower sets

### Theorem 2. A measurable order and a delayed boundary charge

For almost every \((x,y)\in D\),
\[
 K_y\subsetneq K_x,\qquad G_y(K_y)\subseteq G_x(K_x).               \tag{9}
\]
Thus \(k+\theta\kappa\) decreases strictly for every \(0\le\theta<1\). There is a Borel version of \(D\), obtained by discarding a null set of pairs, whose ordinary transitive closure is a Borel strict partial order and coincides with the union of its positive path supports. Almost every descendant of \(x\) belongs to \(K_x\).

Let \(h\) be any real measurable height strictly decreasing on \(D\), and \(F_<(t)=\mu\{h<t\}\). Then
\[
 |D|\le\int\min(d_x,k_x,F_<(h_x))\,d\mu(x)
       \le \tfrac12\left(1-\sum_t\mu\{h=t\}^2\right).               \tag{10}
\]
For \(j\) edges the path integral for almost every fixed initial point is at most \(F_<(h_x)^j/j!\), and the unrestricted integral is at most \(1/(j+1)!\). If the height has at most \(s\) levels there are no paths of \(s\) edges after null modification. For finite masses at least \(\eta\), a path from \(x\) has at most \(k_x/\eta\) edges.

There is an additional lower bound involving the part of the boundary at a predecessor,
\[
 k_x\ \ge\ m_x+(q-2)\mu(\partial_x\cap I_x)
      \ \ge\ g_x+L_x+(q-1)r'_x .                                  \tag{11}
\]
Consequently \(\bar k\ge |D|+(q-1)|R|\). At a regular maximum, \(g_x/\alpha\le k_x\le1-d_x^-\).

**Proof.** Almost every \(y\in K_x\) has \(O_y\subseteq N(K_x)\) by Fubini. On \(D\), \(K_y\) avoids \(I_x\). The union \(K_x\cup K_y\) is admissible at \(x\), the intersection at \(y\). Their expansions are contained in the union and intersection of the old expansions, respectively. Addition of costs forces both minima, so leastness gives \(K_y\subseteq K_x\) and then the expansion inclusion.

For strictness, equality on independent pairs need only be checked at the countably many atoms \(K\) of the \(L^2\) law of the indicator. Write \(E=\{x:K_x=K\}\). There is no edge mass from \(K\) to \(E\), by admissibility. If \(F=K\cap E\) has positive mass, then for almost every \(y\in F\), both \(O_y\) and \(N(K)\) miss \(F\). Deleting \(F\) at \(y\) cannot raise the cost, contradicting leastness. Hence no such equality contributes to \(M\). The height assertion follows by taking a convex combination of the masses in (9).

We detail the representative issue. Start with Borel versions and let \(E\) now denote the union over positive lengths of the supports of the integrated paths of \(D\), including \(D\) itself. For almost every \((y,z)\in D\) one has \(E^y\subseteq E^z\) modulo null sets, where superscripts denote incoming sections. Indeed for each length integrate the paths to \(y\) followed by this last arc over triples with zero next path integral. The result is zero by Tonelli. Fix refining finite Borel partitions generating the space modulo null sets, and take densities to be zero on null cells. Discard arcs failing (9), the preceding section inclusion, or either of the following two conditions on an arc \((x,y)\). The density of \(D_x\) in the cells at \(y\) must tend to one, and that of \(D^y\) in the cells at \(x\) must tend to one. These are Borel conditions holding almost everywhere on the arcs by conditional expectation convergence and Fubini.

Call the retained relation \(D_*\) and its union of positive path supports \(E_*\). Then \(E_*=E\) almost everywhere on the square, by the path integrals. Restrict vertices further to a conull Borel set where both section equalities hold modulo null sets. This does not affect any positive-length integral between retained endpoints with at least one intermediate vertex. Two consecutive retained arcs \(x\to y\to z\) give \(\mu(D_x\cap D^z)>0\) by the two density conditions at \(y\). Along any further retained arcs the incoming \(E\)-sections increase. Thus a retained path of length at least two from \(x\) to \(v\) gives \(\mu(E_x\cap E^v)>0\). Replace the sections by those of \(E_*\) and use countability of the lengths and composition of path integrals. Some path integral of the retained relation from \(x\) to \(v\) is positive. The converse is immediate. This proves the Borel assertion, with irreflexivity from (9). Successive use of \(D_x\subseteq K_x\), (9) and Fubini gives the descendant inclusion. No assertion about the literal closure of an arbitrary null modification is necessary.

The rank bound follows from section containment. For the path estimates the sampled heights must be in one prescribed strict order. Permuting independent samples gives the factorial bounds even with ties. Every strict finite inclusion costs at least one atom of mass \(\eta\).

For (11) grow the sets \(A_0=\varnothing,\ A_{j+1}=K_x\cap G_x(A_j)\). They increase, lie in \(B_{j+1}\) at step \(j+1\), and are admissible. The first mass is \(m_x\). For \(1\le j\le q-2\), every exit from \(A_j\) outside \(K_x\) lies in \(\partial_x\setminus I_x\), since \(B_{j+1}\) misses \(I_x\). The total cost is at least \(\kappa_x\). Hence at least \(\mu(\partial_x\cap I_x)\) enters the next internal layer. Sum, then use (3) and \(R^x\subseteq\partial_x\cap I_x\). Finally the internal rows of \(K_x\) at a regular maximum have at least \(\alpha-\kappa_x=g_x\) inside. Apply (1) if \(k_x>0\), and use \(g_x\le m_x\) otherwise. \(\square\)

### Theorem 3. Optimal monotone tests and the two types of path

Let \(P_x\) be any proved lower bound with \(0\le P_x\le C_x^0\). Section 6 supplies one from minimum cuts alone. For measurable \(A\) put
\[
 \mathcal F_P(A)=
 |D\cap(A\times X)|+R(A,A^c)-R(A^c,A)
                 -\int_A(L+P/(q-1))\,d\mu,                         \tag{12}
\]
where \(R(A,B)=\int_{A\times B}R\). The best upper bound on the minimum score minus one, divided by \(q-1\), from normalized nonnegative decreasing functions of \(h\) in (5) with \(C^0\) replaced by \(P\), is
\[
 \inf_{\mu A>0}\mathcal F_P(A)/\mu A
 \quad\text{over } A=\{h<t\},\ \{h\le t\},\ X .                     \tag{13}
\]
Increasing functions give the analogous upper sets. The infimum is unchanged for strictly positive tests. One may replace the first term of (12) on a lower set of mass \(u\) by the upper bound
\[
 \tfrac12\left(u^2-\sum_t\mu(A\cap\{h=t\})^2\right),               \tag{14}
\]
or integrate the row cap in (10) on \(A\). Nonpositivity even as an infimum after either replacement suffices for CH at this law. A test valid for all positive costs yields finite weighted CH by continuity. For example, it suffices that the flux \(R(A,A^c)-R(A^c,A)\) be nonpositive on arbitrarily small positive lower sets, or on a positive lowest level. This includes constant height and permits positive descent elsewhere.

At a regular maximum as in (8), every lower set satisfies
\[
 R(A,A^c)-R(A^c,A)\ \ge\
 \Delta u+\int_A(L+C/(q-1))\,d\mu
       -\tfrac12\left(u^2-\sum_t\mu(A\cap\{h=t\})^2\right).         \tag{15}
\]
Here and in (14) one may split the final level of the lower set arbitrarily. In particular \(|R|\ge\Delta^2/2\). If \(d=\alpha\) is constant then \(|D|\le\alpha-\alpha^2/2\).

There is also a path constraint. Whenever \(g\ge\epsilon>0\), set \(P_D=D/m,\ P_R=R/m\), dividing in the tail coordinate. For \(j\ge1\),
\[
 \|P_D^j1\|_\infty\le\frac{1}{j!\epsilon^j},\qquad
 (P_R^*)^jm\le(1-\epsilon)^j m,\qquad
 m=\sum_{j\ge0}(P_R^*)^j(g+L).                                     \tag{16}
\]
Both \(\sum_{j\ge0}P_D^jP_R\) and \(\sum_{j\ge0}P_R^jP_D\) are probability kernels almost everywhere. Thus a marked walk cannot continue indefinitely on either type alone under a uniform positive deficit.

**Proof.** Formula (5) says exactly that \(\mathcal F_P(A)=\int_A(g-P/(q-1))\). The layer sets of any permitted test are among the displayed cuts, up to endpoints. Layer cake makes its normalized bound a weighted average of their bounds. Indicators, perturbed by a positive constant and normalized, give the reverse inequality. This also explains why using the entire \(C^0\) merely optimizes the actual score over these cuts. In a lower set all descending arcs stay inside and pairs at equal height contribute nothing. This proves (14), and (8) yields (15). Split a quantile at mass \(\Delta\) in the atomless space. Dropping nonnegative terms gives the stated lower bound on \(|R|\). To see the upper bound on \(|D|\), break ties by a uniform auxiliary rank. The resulting rank is uniform on \([0,1]\) and dominates \(F_<(h)\). Integrate \(\min(\alpha,t)\).

For (16), \(m\ge g\ge\epsilon\) and the first estimate is Theorem 2. By (3), \(P_R^*m=r'=m-g-L\le(1-\epsilon)m\), since \(m\le1\). Iterate this inequality and the exact recursion. The two exit sums telescope on \(1\) because \((P_D+P_R)1=1\). For the second sum use \(\int m P_R^j1\le(1-\epsilon)^j\int m\) and monotone decrease of \(P_R^j1\). \(\square\)

**Both signs really occur.** On the directed cycle of length \(q+2\) give consecutive labels raw masses \(1,H,2,3,\ldots,3\), with \(H>3\). A least set is the consecutive run after the root ending just before the first cheapest other label. Indeed a cut must pay for its first omitted label, and the indicated prefix attains the smallest possible price. At 0 the least set is \(\{1\}\), at 1 it consists of labels \(2,\ldots,q+1\), and every later root stops before 0. The only paid arc is \(0\to1\). The sign of \(\mathcal J_k(R)\) is the sign of \(H-(2+3(q-1))\). Thus increasing tests give both signs, and decreasing tests reverse them. For an increasing test \(\mathcal J_f(D)\ge0\), but this alone says nothing about the sign on \(R\).


**Relation to symmetry.** In particular, with \(h=k\) constant the full-space test has zero rank bound in (14). Hence \(g=0\) almost everywhere, since \(g\ge0\). This recovers the mass hypothesis of Pillar 26, Theorem 2. For finite transitive graphs use the uniform law. Every root then has \(\kappa=d\), and the degree is constant in both directions, so uniform row averaging proves the shifted inequality at every vertex law. More generally, when \(R=0\) there is no need for constant height. At the bottom of the order either there is a positive lowest level or there are arbitrarily small positive lower sets. Theorem 3 applies in both cases. The ordered layers in §8 realize this extension with irregular rows and \(|D|>0\). Theorem 7 gives a separate way of obtaining the conclusion for all laws on one support.

### Stationary and dual tilts on the same regular support

Here is a stronger test of the proposed cancellation. There is a strong out-regular family with positive densities \(\pi,p\) satisfying
\[
 T^*\pi=\alpha_0\pi,\qquad T^*p=\alpha_0 1,\qquad
 \mathcal J_\pi(R)>0,\qquad \mathcal J_p(R)>0,\qquad \pi\ne p .
\]
The degree \(\alpha_0\) here is the degree of the example. No extremality is assumed.

Set \(l=q+2,\ d_0=2q+1\). Take \(l\) cyclic layers of integer sizes \(n_0=d_0-2,\ n_2=d_0-1\), all others \(d_0\), with complete joins to the next layer. In layer \(i\) use the first \(u_i=d_0-n_{i+1}\) forward cyclic steps. All indices on layers are cyclic. Only layers \(1,l-1\) have internal steps, respectively one and two, on \(d_0\) labels. The step sum and the length of the outer cycle prove freeness. The total order is \(N=l d_0-3\), the law uniform and \(\alpha_0=d_0/N\). The ordinary walk is even aperiodic, since the last layer has cycles of lengths \(d_0\) and \(d_0-1\).

For a root in layer \(i\) the raw cut cost is \(u_i+\min_{j\ne i}n_j\). Indeed the first untouched layer after \(i\) costs its entire size and exists by the forbidden preceding layer. Within the root layer a cost of at least \(u_i\) is required. In coordinates starting at the root, take the largest index of an included label or the root. The last \(u_i\) labels are forbidden, so the next \(u_i\) indices are distinct boundary points. The consecutive whole layers up to but excluding the first cheapest other layer attain the sum, with empty root-layer part. They are least because every earlier touched layer is fully in the expansion and any omission there costs extra.

Consequently roots in layer 0 have just layer 1 as their least set. For \(i\ge1\) the least set consists of layers \(i+1,\ldots,l-1\). Thus \(R\) is exactly the rectangle from 0 to 1. With densities constant on layers take
\[
 \pi_i=\frac{c}{n_i n_{i+1}},\qquad p_i=\frac{n_{i+2}}{n_i},
\]
where \(c\) normalizes \(\pi\). The second density has mean one by summation. For either function \(f\), the raw incoming column sum in layer \(i\) is \(n_{i-1}f_{i-1}+u_i f_i\). For \(\pi\) this is \(d_0\pi_i\). For \(p\) it equals \(n_{i+1}+u_i p_i=d_0\) since \(p_i=1\) whenever \(u_i>0\). The densities differ, for instance \(\pi_1\ne\pi_{l-1}\) while \(p_1=p_{l-1}=1\). Both ratios \(f_0/f_1\) equal \((d_0-1)/(d_0-2)>1\), proving both flux signs. Equal independent atomless cells give the same computations. Indeed on a touched cell all its outgoing joins are active, and any partially included cell in the expansion can be filled at a strict saving whenever it receives from the pin or a touched predecessor. A partial cell receiving from neither can be deleted at no increase, hence cannot occur at leastness.

The exact shifted game value is \((1+qd_0)/N\). Uniform columns give the lower bound. For a matching row law solve
\[
 z_{i-1}=1-\frac{1+q u_i}{q n_i}z_i .
\]
All slopes have absolute value less than one. The composition around the cycle is an affine contraction taking \([0,1]\) into itself, with a positive fixed point. Assign \(z_i/(q n_i)\) per vertex of layer \(i\). Each column of the shifted game then has load one. Summing loads and using constant row sums gives total assigned mass \(N/(1+qd_0)\). Normalize to finish.

## 4. One cost law in both directions

Use \(+\) for \(S\) and \(-\) for \(S^\top\). Write \(D^{-\,\top}(x,y)=D^-(y,x)\), and similarly for other reversed relations.

### Theorem 4. Dual lattices, common descent and the exact ratio denominator

At almost every root the map \(F\mapsto X\setminus G_x^+(F)\) interchanges the two minimizing lattices in reverse order and preserves their boundary sets. In particular \(\kappa^+=\kappa^-=\kappa\). Put
\[
 W_x=\mu(U_x^+\setminus K_x^+)=\mu(U_x^-\setminus K_x^-)
       =1-\kappa_x-k_x^+-k_x^- .
\]
Then \(\mu(\partial_x^+\triangle\partial_x^-)\le2W_x\). On an arc \(x\to y\) one has
\[
\begin{array}{ll}
 D^+(x,y)=1 &\Longleftrightarrow y\in K_x^+,\ x\in U_y^-,\\
 D^-(y,x)=1 &\Longleftrightarrow x\in K_y^-,\ y\in U_x^+ .
\end{array}                                                        \tag{17}
\]
Their intersection \(J_D\) is exactly \(M^+\cap M^{-\,\top}\). Both one-sided differences from \(J_D\) have mass at most \(\bar W\). On \(J_D\) the forward mass decreases strictly and the backward mass increases strictly.

With \(H=1-d-d^--(q-2)\kappa\) one has \(H\ge a\) and
\[
\begin{aligned}
 |D^+|-\bar L^+ = |D^-|-\bar L^-
   &=\tfrac12\|d-d^-\|_1+\int(\min(d,d^-)-\kappa)\,d\mu,\\
 C^+ &= H+d^--\kappa,\qquad C^-=H+d-\kappa,\\
 (q-1)\bar L^\pm+\bar C^\pm
   &= |D^\pm|+(q-2)\bar L^\pm+\bar H .                             \tag{18}
\end{aligned}
\]
Thus \(|\bar L^+-\bar L^-|\le\bar W\). A degree imbalance forces strict descent in both directions.

**Proof.** If \(F\) avoids \(I_x\), its exterior \(E=X\setminus G_x^+(F)\) avoids \(O_x\), and no edge mass goes from \(F\) to \(E\). Hence \(G_x^-(E)\subseteq X\setminus F\) and \(\partial_x^-(E)\subseteq\partial_x^+(F)\), writing boundaries here at the indicated sets. Reversing proves equality of the minima. At a minimum equality holds in both inclusions, so the two exterior maps are inverse. In particular \(U_x^-=X\setminus G_x^+(K_x^+)\) and conversely. The two least shores are disjoint and both boundaries lie in their common complement of mass \(\kappa_x+W_x\). This proves the width formulas.

On \(x\to y\), \(x\) lies in neither \(K_y^+\) nor \(O_y\). Thus \(x\notin N(K_y^+)\) means exactly \(x\in U_y^-\). This proves (17) and its reverse. The missed part of \(D^+\) requires \(x\in U_y^-\setminus K_y^-\), and similarly in reverse. Apply (9) twice. Finally \(B_{q-1}\) misses \(I_x\) and the root atom, while gaining at least \(d+(q-2)\kappa\). This gives \(H\ge a\). Integrate (3), use \(\bar d=\overline{d^-}\) and \(\kappa\le\min(d,d^-)\), and substitute into \(C^\pm\). \(\square\)

At a **doubly regular** atomless maximum, (1) in both directions gives
\[
 (2-\alpha)\kappa_x\ge\alpha(1+W_x).
\]
Indeed \(k_x^\pm\ge1-\kappa_x/\alpha\). If it is supercritical, then with \(h=k^+-k^-\) we obtain the simultaneous obstruction
\[
 \Delta+\max_{\pm}\{\bar L^\pm+\bar C^\pm/(q-1)\}-\bar W
 \ \le |J_D|\ \le
 \min\left\{\alpha-\alpha^2/2,\ 
       \tfrac12(1-\textstyle\sum_t\mu\{h=t\}^2)\right\}.            \tag{19}
\]
The upper bounds use the height on the intersection, and the lower bound uses (7) and (17). Uniqueness of the minimizing set almost everywhere makes \(W=0\). Out-regularity by itself does not identify the two degrees.

## 5. Different laws in the two directions

Let \(p,r\) denote probability **measures** and let \(\rho=(p+r)/2\). Assume freeness under \(\rho\). Use the ambient convention of Theorem 1. In this section \(r\) is a price law, superseding the row symbol of (2). Forward prices are \(p\), backward prices \(r\). A forward least set lives on \(\{dp/d\rho>0\}\) modulo null sets. Its cost equals the native one there. The same is true backwards. Indeed one may remove the zero-price part from any competitor, and on the retained support the measures have the same null sets.

### Theorem 5. Opposite price inequalities and the bilateral excess

Take \(F=K_{x,p}^+\), \(E=K_{y,r}^-\), \(A=\partial_{x,p}^+\), \(B=\partial_{y,r}^-\). Assume \(O_x\cap E=I_y\cap F=\varnothing\), automatic for \(x=y\). Set
\[
 X_0=A\cap E,\quad Y_0=B\cap F,\qquad
 s=p(Y_0)-p(X_0),\qquad t=r(X_0)-r(Y_0).
\]
Then \(s,t\ge0\), and \(s+t\le2\,\mathrm{TV}(p,r)\), where \(\mathrm{TV}=\sup_Z|p(Z)-r(Z)|\). The first inequality is strict if \(F\cap(E\cup B)\) has positive \(\rho\)-mass, the second if \(E\cap(F\cup A)\) does. In particular an overlap of the least sets forces both strict inequalities. For equivalent laws this implies a strictly larger average of \(dp/dr\) on \(Y_0\) than on \(X_0\), with averages relative to \(r\).

Suppose now the space is atomless and satisfies the bilateral equations
\[
 p(O_x)=r(I_x)=\alpha\qquad(\rho\text{-a.e. }x),                     \tag{20}
\]
where \(\alpha\) is the optimal floor. Let \(\Omega=r\otimes p\), \(\Omega'=p\otimes r\), in the original arc coordinates. Use the quantities of (2) with their respective prices. Then
\[
\begin{aligned}
 &\Omega(D^+)+\Omega(D^{-\,\top})
  +\int (R^++R^{-\,\top})\,d(\Omega-\Omega')\\
 &\hspace{7mm}=2\Delta+
   \int (L^++C^+/(q-1))\,dr+\int(L^-+C^-/(q-1))\,dp .            \tag{21}
\end{aligned}
\]
For the same root in both directions put \(v=\mathrm{TV}(p,r)\), \(u=\max(dp/d\rho,dr/d\rho)\), \(\kappa_p=p(A)\), \(\kappa_r=r(B)\). Then
\[
 [\alpha-\kappa_p-s]_+ + [\alpha-\kappa_r-t]_+
 \le\alpha\left(1+v-\int_{A\cup B}u\,d\rho\right).                  \tag{22}
\]
In the supercritical case each native law separately satisfies (8), (11), (15) and (16) in its own direction. In (22) the left side is at least \(2\Delta-2v\).

**Proof.** Prune \(F\) to \(F_0=F\setminus(E\cup B)\). It has no edge mass to \(E\), because every predecessor of \(E\) outside \(E\) is in \(B\). The outgoing pin misses \(E\) by assumption. The new boundary lies in \((A\setminus E)\cup Y_0\). It costs at most \(p(A)+s\), and any genuine pruning strictly raises cost by leastness. Interchange directions and prices for \(E_0=E\setminus(F\cup A)\). This proves the strictness statements. The two price differences are on disjoint pieces, giving the variation bound. If both are strict, \(p(Y_0)>p(X_0)\) and \(r(X_0)>r(Y_0)\), giving the asserted average comparison in the equivalent case.

For (21) apply (4) forward with row law \(r\) and backward with row law \(p\), and transpose the latter integral. Each score excess is \(q\alpha-1\). These measures legitimately see all relevant roots by (20). The signed term measures the change on exchanging the two product laws.

If \(\alpha-\kappa_p-s>0\), the pin at \(x\) forces \(p(F_0)>0\). Almost every row inside \(F_0\) has at least \(\alpha-\kappa_p-s\) of \(p\)-mass inside. Apply (1) under \(p\) to get \(\alpha p(F_0)\ge[\alpha-\kappa_p-s]_+\), including the trivial nonpositive case. The reverse argument under \(r\) gives the other term. The two pruned sets are disjoint and both miss \(A\cup B\). Bound their combined masses with \(u\), of integral \(1+v\). Finally (8) and the variation bound give the stated lower estimate. \(\square\)

Equations (20) do not guarantee equivalent prices. In particular the single-law complement identity must not be applied across these two optimizations. The common-law case of (22) also retains the actual union of the two separators.


## 6. A triangular array of two-sided minimum cuts

For \(j\ge0,\ s\ge1,\ j+s\le q\) put
\[
 \lambda_{j,s}(x)=\min\{c_x(F):B_j(x)\subseteq F\subseteq X\setminus B_s^-(x)\},
 \qquad \lambda_j=\lambda_{j,q-j}.
\]
The corner \(\lambda_{0,1}\) is \(\kappa\). Write \(K_{j,s},U_{j,s}\) for the extremal minimizers. The feasibility and measurability follow from freeness and Theorem 1. Here the two pins are ball constraints on a one-step expansion. This choice keeps the original charging identity available.

### Theorem 6. Supermodularity, duality and exact improvement

The values are nondecreasing in each index. Whenever \(j\le j'\), \(s\le s'\) and \(j'+s'\le q\),
\[
 \lambda_{j,s}+\lambda_{j',s'}\ \ge\
 \lambda_{j,s'}+\lambda_{j',s}.                                     \tag{23}
\]
The least and greatest sets increase with \(j\) and decrease with \(s\). In particular the sets \(K_{j,q-j}\) form a chain. The exterior map of Theorem 4 exchanges the optimizing lattices for
\[
 \lambda^+_{j,s}=\lambda^-_{s-1,j+1}.                               \tag{24}
\]
Let \(b_i=\mu(B_i\setminus B_{i-1})\) in this section. Then \(b_{j+1}\ge\lambda_j\), and the two gains
\[
 P_1=\sum_{j=1}^{q-1}(\lambda_j-\kappa),\qquad
 P_2=(d^--\kappa)+\sum_{j=1}^{q-2}(\lambda_j-\kappa)
\]
satisfy \(0\le P_1\le P_2\le C^0\). Empty sums are zero. In fact
\[
\begin{aligned}
 C^0-P_1 &= 1-a-\mu B_q+\sum_{j=1}^{q-1}(b_{j+1}-\lambda_j),\\
 C^0-P_2 &= 1-a-d^--\mu B_{q-1}
                   +\sum_{j=1}^{q-2}(b_{j+1}-\lambda_j)=:Z .        \tag{25}
\end{aligned}
\]
Both \(Z\) and \(P_2-(d^--\kappa)\) are invariant under reversal. For every row test \(f\) the refined excess is
\[
\begin{aligned}
 \int f(a+qd-1)
  &=(q-1)\left(\int_D f(x)+\mathcal J_f(R)-\int fL\right)
    -\int fP_2-\int fZ .                                            \tag{26}
\end{aligned}
\]
Here and below pair integrals with omitted measures use \(\mu^2\), and single integrals use \(\mu\). At an atomless regular maximum, the exact obstruction is
\[
 |D|=\Delta+\bar L+(\bar P_2+\bar Z)/(q-1).
\]
In particular (12)–(15) can use either explicit gain without computing the residual shell costs.

**Proof.** Restriction gives monotonicity of values. Intersect and unite minimizers at \((j,s),(j',s')\). These are feasible at \((j,s'),(j',s)\), respectively, so submodularity gives (23). If one lower pin grows and the forbidden pin shrinks, intersection is feasible for the earlier problem and union for the later one. Both must minimize. Leastness on the earlier side or greatestness on the later side gives the asserted nesting.

For a feasible \(F\), \(G_x^+(F)\) contains \(B_{j+1}\) and misses \(B_{s-1}^-\). The latter follows because \(F\) misses \(B_s^-\) and \(O_x\) misses \(B_{s-1}^-\). Its exterior therefore satisfies the reversed pins. Reverse once more and use the boundary comparison of Theorem 4 to obtain (24), including the inverse maps at equality.

The cut \(F=B_j\) proves the shell estimate. At the last pin \(F=X\setminus I_x\) is feasible and costs at most \(d^-\). Hence the second gain dominates the first. Telescoping the shells proves (25), with nonnegative remainders by the ball exclusions. The middle indices \(1,\ldots,q-2\) are permuted by \(j\mapsto q-1-j\) under (24). In particular \(Z=1-a-d-d^--\sum_{j=1}^{q-2}\lambda_j\) is symmetric. Substitution into (4) gives (26). \(\square\)

There is a useful exact test at a single law. If some root has \(\sum_{j=1}^{q-1}\lambda_j\ge(q-1)d\), or \(d^-+\sum_{j=1}^{q-2}\lambda_j\ge(q-1)d\), its score is at most one. In the continuum one can use essential infimum zero of the positive deficit. The next result removes the quantifier over costs for any fixed average of these tests.

## 7. A criterion uniform over the boundary law

Keep the support and a row probability \(\nu\ll\mu\) fixed. For \(1\le j<q\) define
\[
 Q_j(x)=B_{j+1}(x)\cap B_{q-j}^-(x).
\]
Membership means that the two paths have lengths exactly \(j+1,q-j\), since shorter total length is forbidden. Thus the sets are disjoint positions on returns of length \(q+1\), with the first position omitted. Define
\[
 V_1(x,y)=\sum_{j=1}^{q-1}1_{Q_j(x)}(y),\qquad
 V_2(x,y)=\sum_{j=1}^{q-2}1_{Q_j(x)}(y)+1_{I_x}(y).
\]
For a probability density \(w>0\) use superscript \(w\) for costs measured with \(w\mu\), and put
\[
 A_1^w=\sum_{j=1}^{q-1}\lambda_j^w,\qquad
 A_2^w=d^{-,w}+\sum_{j=1}^{q-2}\lambda_j^w.
\]

### Theorem 7. Exact worst cost for a fixed row law

For either \(i=1,2\),
\[
 \boxed{\quad
 \inf_{w>0,\ \int w=1}\int [A_i^w-(q-1)d^w]\,d\nu
  = \operatorname{ess\,inf}_{y\sim\mu}
        \int [V_i(x,y)-(q-1)S(x,y)]\,d\nu(x).\quad}                  \tag{27}
\]
In particular the nonnegative column inequalities on the right suffice for weighted CH at every positive density. In finite order this implies \(v_q\le1\). They are necessary for this particular fixed average of the cut bounds to work at every density. The analogous right side for \((q-1)\kappa^w\) in place of \(A_i^w\) uses the **zero** kernel in place of \(V_i\). Thus no fixed row law on a finite graph without sinks can certify all weights by averaging the original minima alone.

**Proof.** For the pins \(j,s\) write \(P=B_{j+1}(x)\), \(Q=B_s^-(x)\). Any feasible expansion contains \(P\), and \(F\) misses \(Q\). Conversely the cuts \(B_j\) and \(X\setminus Q\) have boundaries contained in \(P\) and \(Q\), respectively. With \(w(E)=\int_E w\,d\mu\) this gives
\[
 w(P\cap Q)\le\lambda_{j,s}^w(x)\le\min\{w(P),w(Q)\}.              \tag{28}
\]
The left side proves one inequality in (27). In finite order concentrate on a single column, approaching the point mass by positive laws. The two bounds agree at that limit for every pin at once.

For the general case take refining finite partitions in the column coordinate generating the space modulo null sets. At \(y\) use the normalized restriction to its cell. The averages of \(1_P,1_Q\) converge to their indicators for \(\nu\otimes\mu\)-almost every \((x,y)\) by conditional expectation convergence. The same holds for the arc and incoming indicators. For almost every \(y\), integrate the upper bound in (28) over \(x\) and apply bounded convergence. Its limit is the column expression because the minimum of two indicators is their product. Mix each cell law with a vanishing positive fraction of \(\mu\) to keep the support fixed. This changes every test cost by at most that fraction per term, uniformly in \(x\). Taking the essential infimum proves (27). Arbitrary integrable positive prices present no selection difficulty, since truncation gives uniform error at most the \(L^1\) cost error. Finally \(P\cap Q=O_x\cap I_x=\varnothing\) at \((0,1)\). The last assertion follows by integrating the resulting negative column loads. \(\square\)

**An irregular class.** Take \(q+1\) cyclic nonempty layers, with a designated vertex \(z_i\) in each. Assume \(z_i\) sends to precisely the next layer, and every vertex of layer \(i\) sends to \(z_{i+1}\). Other arcs are allowed subject to these conditions and freeness. Use equal row masses on the designated vertices. For \(y\) in layer \(i\), each of the \(q-1\) designated vertices lying \(2,\ldots,q\) steps before that layer has \(y\) at the corresponding position on a return through designated vertices. Exactly one designated row sends directly to \(y\). Thus (27) applies. In an atomless version use a positive designated subset of each layer with the same complete incidences and the mixture of its normalized restrictions. Paths through designated sets have positive integrated mass. Nonuniform ordered layers in §8 give strong examples with descent and without ergodic symmetry. For unequal layer masses the average of \(\kappa\) over the last vertices of the ordered layers can be strictly insufficient, while the tower is exact there.

**An irregular class with a uniform row test.** Set \(e_0=q+1,\ d_0=2e_0+1,\ n=qd_0+1=e_0(2q+1)\). On \(\mathbb Z/n\) take forward steps \(1,\ldots,d_0\) and delete the step \(e_0\) at labels divisible by \(e_0\). Step one gives strong connectivity, and the step sum excludes short returns. The forward and backward two-balls are the full respective intervals of length \(2d_0\). Even deleting step \(e_0\) everywhere retains the missing offsets \(e_0=1+(e_0-1)\) and \(d_0+e_0=(d_0-1)+(e_0+1)\). The other offsets use a single step or \(d_0\) followed by a step. Retaining \(d_0\) gives full intervals of length \(j d_0\) for \(2\le j\le q\) by induction.

For \(1\le j\le q-2\) the forced intersection is precisely the interval of offsets \(jd_0+1,\ldots,(j+1)d_0\). The full first \(jd_0\) offsets are a feasible cut with boundary there. At \(j=q-1\) the forced intersection is \(I_x\), also achieved by the complementary cut. At a column \(y\), the last term counts the roots receiving from \(y\), hence the outdegree of \(y\). The deleted arcs permute the residue-zero class, so this equals its indegree. Consequently the sum of \(V_1\) over roots is \((q-2)d_0+d_y^-\) in counting units. This is at least \((q-1)d_y^-\), the required column inequality. Giving one retained successor almost all the mass creates \(d_x>\kappa_x\) by \(\kappa_x\le d_x^-\), so \(|D|>\bar L\). These graphs are also subgraphs of the full circulant. Their role here is to exhibit the exact improvement in the cut test.


The deleted-step family also has an explicit strictly subunit game value. Let \(t=1/e_0,\ h=-1/q,\ \beta=t/[1-(1+h)h^q]\), and put
\[
 x_0=t+h^q\beta,\qquad x_i=t+h^{i-1}\beta\quad(1\le i<e_0),
 \qquad X_0=\sum_i x_i .
\]
The entries are positive since \(|h|\le1/2\) and \(\beta\le4t/3\). Write \(P x(i)=x_{i+1\bmod e_0}\) and \(E_{00}\) for the unit diagonal entry at 0. Direct substitution gives \((I+qP-qE_{00})x=1\). In particular \(X_0=1+q x_0/(q+1)>1\). Each residue class modulo \(e_0\) has \(2q+1\) vertices. The outgoing steps cover each class twice and the next class once more before deletion. Hence the shifted matrix on class-constant vectors is \(2q\mathbf1\mathbf1^\top+I+qP-qE_{00}\). The transpose acts by the transposed matrix since the classes have equal size and the joins are translation invariant under addition of \(e_0\). Assign per-vertex probabilities \(x_i/((2q+1)X_0)\) to the columns and reflected probabilities \(x_{-i}/((2q+1)X_0)\) to the rows. These equalize all scores and loads at
\[
 v_q=\frac{2q+1/X_0}{2q+1}<1 .
\]

## 8. Sharpness and separation

### Theorem 8. The sharp ratio and three regularity tests

For the original \(C\) of (2), define \(\mathcal R=|D|/(\bar L+\bar C/(q-1))\) whenever the denominator is positive.

1. The supremum of \(\mathcal R\) over finite strong \(q\)-free digraphs is \(q-1\), separately for uniform and genuinely nonuniform positive laws. No finite input attains it. A strongly connected atomless example attains it.
2. In the out-regular corridor of Pillar 26 with total raw mass \(N=3q+2\), one has
\[
 N^2|D|=6q-2,\qquad N^2\bar L=3q-1,\qquad N^2\bar C=6q^2+4q+5 .     \tag{29}
\]
   This holds for the weighted labels and for the ordinary unweighted graph obtained by splitting the mass-two labels.
3. There are strong doubly regular simple digraphs with \(N=m(2q+1)\) vertices for every \(m\ge2\), with
\[
 N^2|D^\pm|=2m,\qquad N^2\bar L^\pm=m,\qquad
 N^2\bar C^\pm=N(N-2q)+(q-1)m,\qquad v_q=1/m.                       \tag{30}
\]
4. At a root of a strong out-regular family with both incident degrees two, both one-step minima equal one in counting units, yet every later diagonal pin costs exactly two. The gains over \(d+(q-1)\kappa\) and over \(d+d^-+(q-2)\kappa\) in the order bound are \(q-1\) and \(q-2\), respectively.

**Proof of 1.** By (18)
\[
 \mathcal R=\frac{(q-1)|D|}{|D|+(q-2)\bar L+\bar H},
 \qquad \bar H\ge\int a\,d\mu=\sum_x a_x^2.                        \tag{31}
\]
The sum is over atoms. This gives the bound and finite strictness, including zero numerator.

Take \(q+1\) cyclic layers of mass \(b=1/(q+1)\) each, with complete joins to the next layer. Inside each layer put the complete increasing order on finitely many labels of positive masses or on an interval with uniform continuous mass. A closed walk either stays in an order, which is impossible, or takes at least \(q+1\) crossing steps. Complete joins give strong connectivity, also in the sense of positive path integrals between almost every ordered pair in the atomless example.

At \(x\) the least forward set is the strict suffix of its layer. In fact the next layer is pinned and the preceding one forbidden. The first layer of zero intersection mass with any admissible \(F\), starting from the next layer and ending at the preceding one, is paid in full. If the strict suffix is not included, its omitted part costs extra. The suffix alone attains \(b\). Thus \(\kappa=b\), the reverse least set is the strict prefix, and all internal arcs are marked and descend. There is no leftover boundary. For \(\sigma=\sum_x a_x^2\),
\[
 |D|=(b-\sigma)/2,\qquad \bar L=0,\qquad
 \bar C=(b+\sigma)/2,\qquad
 \mathcal R=(q-1)\frac{b-\sigma}{b+\sigma}.                         \tag{32}
\]
Indeed \(C_x\) is the weak prefix mass. With \(t\) equal labels per layer the last fraction is \((t-1)/(t+1)\). With masses proportional to \(1,\ldots,t\) in each layer it also tends to one. In the interval case \(\sigma=0\). The internal descent chains in this model attain the factorial count on each layer, and the finite unit-mass chains attain the length bound. For the finite graph both players placing equal mass on the last labels certify \(v_q=1\). Every row gets at least one, and every column receives at most one. The atomless floor is \(b\). In particular excess of the **average** at \(q>2\) is compatible with CH.

**Proof of 2.** Use a directed cycle \(A\) of \(q+1\) unit labels, all also sending to a unit hub \(z\). Send \(z\) successively through \(q\) layers \(T_1,\ldots,T_q\) of mass two each by complete joins. The last layer sends to a fixed two-element set \(P\subset A\). Put \(U=A\setminus P\). The graph is strong. A return using the corridor has more than \(q\) steps, and the only cycle staying on \(A\) has length \(q+1\). Every row has raw degree two. Use raw units until the final normalization.

At a root of \(P\), the cycle path to its forbidden predecessor and a disjoint path through \(z\) to the forbidden last layer each require a boundary point. At \(z\) take two disjoint routes through the layers to the two forbidden selected labels, splitting each mass-two layer into clones. Equivalently, in weighted labels the first omitted layer costs two, or both selected labels are charged. The empty set minimizes at these three roots, with cost two.

For \(i\in U\) let \(p(i)\) be the last selected label before \(i\) in cyclic order. The least set is
\[
 K_i=(i,p(i))_{\rm cyclic}\ \cup\ \{z\}\ \cup\ \bigcup_{j=1}^q T_j,
 \qquad \partial_i=\{p(i)\}.
\]
The cycle path to the forbidden predecessor already costs at least one. At cost one the hub and all layers must consequently be included. Both selected labels are then in the expansion. The first omitted cycle label after \(i\) cannot come before \(p(i)\). Otherwise \(p(i)\) is another omission in the expansion, or it is included and forces a later omission by the forbidden predecessor. The displayed prefix is feasible and attains one. This argument uses the **last selected** label, which need not be the predecessor.

For \(x\in T_j\) the least set is \(A\cup\bigcup_{s>j}T_s\), of boundary \(\{z\}\). It attains one, and strong connectivity gives the lower bound. At cost one the later layers cannot have a first completely missed layer, and at least one selected label must be included. From a touched cycle label the path through the hub towards the forbidden predecessor layer (the hub itself for \(j=1\)) requires a boundary point outside the cycle and the later layers. Hence all those later layers and every cycle label must be included. This argument also excludes partial layers in the clone version.

All outgoing arcs of \(U\) and of all \(T_j\) are marked. They descend. For an arc of \(U\) to another unselected label, the latter's displayed prefix stops before the previous selected label, so its image misses the tail. For other marked arcs this follows directly from the empty sets or the corridor formula. Thus \(R=0\). The total raw mass of deficient roots is \(q-1+2q=3q-1\). At each of them \(L=1\) and \(C=2q+1\), while the remaining three have \(L=0\) and \(C=q+2\). This gives (29), in particular
\[
 \bar L-|D|=-\frac{3q-1}{(3q+2)^2},\qquad
 \frac{\bar C}{q-1}=\frac{6q^2+4q+5}{(q-1)(3q+2)^2}.
\]
Even a positive stationary row tilt retains a strictly positive mean \(g\). For weighted CH on the entire graph take the row strategy assigning \(1/(q+1)\) to each of the hub and the \(q\) layers, divided evenly among clones. Every column load is at most one. Thus the separation is independent of the validity of CH on this family.

**Proof of 3.** Arrange \(m\) copies of the circulant on \(2q+1\) labels with steps \(1,2\) in a ring. In copy \(i\) split label zero into a source \(z_i\) and a sink \(z_{i+1}\), with indices modulo \(m\). Retain every other arc, including \(2q\to1\) inside the copy. There are \(2q\) interior vertices per copy and \(m\) connectors. All in- and outdegrees are two. The step-one edges give a spanning cycle. Projection modulo \(2q+1\) proves freeness.

At \(z_i\) the whole next interior is feasible with boundary \(z_{i+1}\). The odd and even paths from \(z_i\) to \(z_{i+1}\) have disjoint interiors covering that block. If \(z_{i+1}\) is excluded, a boundary of size one must hit both paths there, forcing both interiors into the set. If it is included, continuation through the rest of the ring to a forbidden predecessor already costs one outside the block. Again both interiors are forced. The least set is exactly that interior.

For an interior root, in the unsplit circulant the offsets \(1,3,\ldots,2q-1\) and \(2,4,\ldots,2q\) from the root give two internally disjoint returns. Exactly one uses label zero. On that return insert the path around the other blocks from \(z_{i+1}\) to \(z_i\). The two returns are still internally disjoint, and each forces a boundary vertex by its last predecessor. Thus cost two is optimal and the least set is empty. Reversal gives the analogous statement by reflecting the ring and the offsets. Only the connectors mark, both marks descend, and one unit of \(L\) remains per connector. Summing \(C\) gives (30). Uniform strategies are matching since the two degrees are constant.

**Proof of 4.** In the corridor of part 2 change the last targets to the hub and one fixed cycle label. The new cycle through the hub and the layers has length \(q+1\). The other short-return exclusions, strong connectivity and outgoing degrees persist. At \(x\in T_q\) both degrees are two and \(A\) is a feasible cut of cost one. Strong connectivity and Theorem 4 give both minima. For \(1\le j\le q-1\), a cut with pins \(j,q-j\) includes the hub and excludes \(T_{q-1}\). Two disjoint routes after the hub through those layers require two units of capacity. Conversely
\[
 A\cup\{z\}\cup T_1\cup\cdots\cup T_{j-1}
\]
contains \(B_j(x)\), misses \(B_{q-j}^-(x)\) by the remaining distance to \(x\), and has boundary \(T_j\). This gives all the asserted costs, including the case of an empty list of middle indices. At this root the tower recovers \(1+2q\) in the counting order bound even though both one-step costs fall short. \(\square\)

### Which ratio problem remains?

On any out-regular law of degree \(d\), (7) gives
\[
 \bar L+\bar C/(q-1)-|D|=(1-qd)/(q-1).
\]
On finite **uniform** strong out-regular inputs a bound \(\mathcal R\le1\) for all orders is itself equivalent to literal CH at this cutoff. Indeed a violating graph of minimum degree \(D_0\) may be thinned to \(D_0\) outgoing arcs per vertex. Restrict to a terminal strong component of order \(n'\le qD_0\). Strict inequality gives a ratio above one. In the equality case substitute a copy of the component inside each vertex of itself, with complete joins. This strong \(q\)-free graph has order \(n'^2\) and degree \(n'D_0+D_0>n'^2/q\). The reverse implication is immediate. Thus (31) resolves the unrestricted strong ratio question, and transferring the desired sign to the regular class would require a further argument. Neither (19) nor (22) gives that argument here.


## 9. Exact finite verification

Run [the standalone verifier](verify_astra_datg38.py) from the repository root.

```bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg38_continuum_descent_poset_and_bilateral_moser_allq/verify_astra_datg38.py
```

The requested command returned **exit 0**, without warnings. A second invocation under GNU time took **7.07 seconds** with peak RSS **39,352 KiB**. The program writes no files, and the directory contained no Python bytecode cache. All mathematical decisions use integers and standard-library rational arithmetic.

The run covers \(2\le q\le8\), with **116 inputs** receiving the full two-direction audit and **70 distinct graph games** receiving exact matching strategies. The laws on one graph can vary without changing its shifted game. The finite range is a regression test. The proofs of the families above use \(q\) as a parameter.

| Test | Recorded count | Independent checks |
|---|---:|---|
| Cut endpoints | 95,050 | Feasibility and cost of each extremal set from the residual network |
| Exhaustive comparisons | 8,424 | Intersection and union of all optimum sets among 298,632 admissible subsets in small problems |
| Complement duality | 19,664 | Forward and transposed flows computed separately, with both extreme sets checked |
| Pin rectangles | 10,864 | Adjacent supermodular differences, with nesting checked separately |
| Tilted equalities | 2,438 | Both endpoint charges, signed fluxes, lower sets and the atomic correction |
| Mixed prices | 2,982 | Compatible pairs of roots, including 308 strict pruning comparisons |
| Point prices | 6,944 | Diagonal pin costs at single columns, plus 1,120 original-cut comparisons |
| Shifted games | 70 | 60 rational simplex solves, seven regular-layer formulas and seven deleted-step formulas, with four overlaps |

For the cut computation the split variables \(G_i,F_i\) are on the source side when true. The arc \(G_i\to F_i\) costs \(w_i\). The arcs \(F_i\to G_i\) and \(F_i\to G_j\) for \(i\to j\) cost more than total mass, as do violations of the pins. Integer augmentations stop when there is no residual source-to-sink path. The source-reachable set and complement of the sink-coreachable set then give extreme optimal cuts. Indeed every minimum cut is closed under residual successors by saturation across it, and the two indicated cuts are themselves closed. Projecting to the \(F_i\) gives the extremal sets because every admissible set permits its exact expansion. This also works at point prices.

For \(B=I+qA\) the simplex routine maximizes \(\mathbf1^\top z\) subject to \(B^\top z\le\mathbf1,\ z\ge0\). The reciprocal optimum is the game value. The code normalizes the solution and the dual slack prices, checks positivity in the weak sense and unit sums, then evaluates both extremal scores on the original adjacency. The formula checks likewise verify the actual columns and rows. On the stationary example one cut per orbit suffices by independent cyclic translations. The deleted-step family has its column cover and game formula checked throughout the run, with the larger cut calculations and simplex cross-check through \(q=5\). The weighted corridor and its clone expansion have separate game calculations, since splitting a vertex changes the diagonal of the shifted game.

The order construction, compactness of the cut problem and limiting assertion (27) are analytic proofs. Finite computations do not verify those passages. The unresolved inequality is the sign of (26) at the unrestricted regular maximum.

