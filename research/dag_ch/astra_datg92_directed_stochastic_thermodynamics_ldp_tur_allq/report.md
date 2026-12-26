# Irreversible currents and the weighted directed girth game

**Pure DATG · Pillar 92 · Every integer \(q\ge2\)**

## Abstract

A stationary walk on an oriented graph can have finite empirical-flow cost and infinite relative entropy against time reversal. The first measurement leads to a test for weighted Caccetta–Häggkvist by retaining a prescribed fraction of traffic in a balanced flow. A second test uses the variance of compensated counts and a nonnegative circulation constraint. Both have potential formulations with no unknown probability law in the test. On a family of prime graphs the decisive quantities involve a geometric mean in the first experiment and a harmonic mean in the second. The tests separate in both directions for every cutoff.

We give exact current and passage inequalities, a composition calculus with interior source terms, and an observation problem. Even marked cycle statistics can miss the game value. We specify when a single local reading suffices and when a whole row must be distinguished. Two qualifications matter throughout. Directed girth constrains positive cycle decompositions, while a signed forest basis can have short circuits. A lower bound on the number of jumps in a return cannot by itself give the proposed lower bound on relative time variance.

## 1. Graphs, clocks and equality

Let \(D=(V,E)\) be a nonempty finite simple digraph with adjacency \(A_{xy}=[x\to y]\), order \(n\), successors \(O(x)\) and predecessors \(I_y\). Put \(g=q+1\). Write \(\mathrm{QFree}(q)\) when every directed cycle has length at least \(g\). Equivalently there is no positive closed walk of length at most \(q\), by extracting a shortest closed subwalk. Thus \(A\circ A^\top=0\) for entrywise multiplication. Any \(g\) consecutive sites of an arc walk are distinct. We use physical time for exponential holding times and jump time for the embedded discrete chain. One unit of rate per arc and one unit per site can give different answers.

Write \(\Delta\) for the simplex, use columns for game vectors and use a law on the left of a kernel as a row. Set
\[
 M=I+qA,\qquad v=v_q(D)=\max_{w\in\Delta}\min_x (Mw)_x
 =\min_{p\in\Delta}\max_y(M^\top p)_y,\qquad
 \mathcal P=\{p\in\Delta:M^\top p\le\mathbf1\}.                  \tag{1.1}
\]
For minimax take the compact convex set \(M^\top\Delta\). If it misses the box \((-\infty,b]^n\), take a closest pair by coordinatewise projection and compactness. Their difference, image point minus box point, is nonnegative, nonzero and supported at upper faces of the box. Its pairing with any image point is at least the pairing with the closest image point by differentiating squared distance along a segment. Normalizing the difference gives \(w\) with all scores strictly above \(b\). Taking every \(b\) below the right side proves the result, since the other inequality follows by averaging. The proof works for any nonempty compact convex set of row laws, with the minimum pairing over that set on the left.

Thus weighted CH means \(\mathcal P\ne\varnothing\), or \(v\le1\). Uniform input gives \(1+q\delta^+\le n\) in that case. A sink certifies the bound by its point mass. Conversely a violation admits a strictly positive input with all scores above one by continuity. Replace each vertex by a class of size \(n_x=q\lfloor T w_x\rfloor+1\) with internal cyclic steps \(1,\ldots,\lfloor T w_x\rfloor\) and full joins along arcs. A short closed walk would project to a short base closed walk after suppressing internal steps or would wrap inside a class, both impossible. Then \(1+q d^+(x)=n_x+q\sum_{y\in O(x)}n_y>\sum n_y\) for all sufficiently large \(T\) by the strict gap. Integrality gives \(q\delta^+\ge\sum n_y\).

**Lemma 1.1 (rigidity).** For \(p\in\mathcal P\), put \(S=\operatorname{supp}p\), \(Y=\{y:(M^\top p)_y=1\}\). Equality \(v=1\) holds precisely when there is a nonnegative \(w\) supported in \(Y\) with scores one on \(S\) and at least one elsewhere. These are exactly the optimal inputs at equality. A strictly positive input attaining one exists precisely when
\[
 p_*=M^{-\top}\mathbf1>0,\qquad w_*=M^{-1}\mathbf1>0,
 \qquad \mathbf1^\top p_*=1.                                      \tag{1.2}
\]
Both laws are then unique and the unnormalized positive equality inputs form the ray through \(w_*\).

*Proof.* For normalized \(w\) and \(a=\min Mw\),
\[
 1-a=w^\top(\mathbf1-M^\top p)+p^\top(Mw-a\mathbf1).               \tag{1.3}
\]
Both terms are nonnegative. The support conditions themselves imply normalization since \(\sum w_y=p^\top Mw=1\). Positive input forces every column to bind. Every principal score matrix has determinant one modulo \(q\), and every coordinate of its adjugate applied to ones, also for the transpose, is one modulo \(q\). This follows by reduction to the identity. Hence the forced law \(p_*\) has no zero coordinates, all rows bind and \(w=w_*\). The two inverse sums coincide by transposition. Conversely these laws give equality and force each other for every optimum by (1.3). \(\square\)

### Scope and interfaces

The [zeta and renewal study in Pillar 8](../astra_datg8_directed_zeta_functions_and_dynamical_entropy_allq/report.md) counts closed walks. Here we also mark completed cycles, clock time and one-way empirical currents. [Pillar 29](../astra_datg29_directed_markov_semigroups_bakry_emery_mlsi_allq/report.md) studies decay of density entropy. A stationary density has zero such decay even when the path law fails absolute continuity against reversal. We compare the precise scaling, potential, boundary and control tests of [28](../astra_datg28_directed_optimal_transport_sinkhorn_schrodinger_allq/report.md), [41](../astra_datg41_directed_potential_theory_kemeny_capacity_modulus_allq/report.md), [63](../astra_datg63_directed_random_walks_martin_poisson_boundaries_allq/report.md) and [82](../astra_datg82_directed_stochastic_control_hjb_mfg_allq/report.md) in §8. The new results concern the two traffic tests, their prices, graph families and observation problems in this program. We do not prove weighted CH for every free graph or claim priority for classical probabilistic identities.

## 2. The joint law of occupation and one-way current

### 2.1. Path measures and a finite spectral lemma

Use rates \(k_{xy}>0\) on the arcs, zero elsewhere, and write
\[
 r_x=\sum_y k_{xy},\qquad Lh(x)=\sum_y k_{xy}(h_y-h_x),\qquad
 \mu_t(x)=t^{-1}\int_0^t1_{X_s=x}\,ds,\quad J_t(x,y)=N_{xy}(t)/t .
 \tag{2.1}
\]
Here \(N_{xy}\) counts jumps. The holding time at \(x\) is exponential of rate \(r_x\), followed independently by a choice with probabilities \(k_{xy}/r_x\). Zero rate gives an absorbing site. One can generate the same process by taking Poisson proposals at rate \(R>\max r_x\), accepting each destination with probability \(k_{xy}/R\) and otherwise staying. Indeed the probability of no accepted jump before \(s\) is \(e^{-r_x s}\) by the exponential series, and thinning gives the stated choices. This proves nonexplosion and bounds all fixed-time exponential moments of the count. Since the original support is oriented, the net antisymmetric current on a forward arc is exactly \(J_t(x,y)\). We count each such arc once.

For another positive rate table \(b\) on the same support and the same initial law,
\[
 Z_t(b)=\exp\left\{\sum_{xy}N_{xy}(t)\log(b_{xy}/k_{xy})
        -\int_0^t \sum_y (b_{X_s y}-k_{X_s y})\,ds\right\}
 \tag{2.2}
\]
is a mean-one martingale. Multiplying exponential survival factors and jump densities, including survival after the last jump, gives precisely the likelihood of the new path divided by that of the old path. Integrating out any future segment proves the conditional assertion. The argument includes bounded time-dependent rates with the same support and bounded log ratios on compact time intervals, evaluating jump factors at their jump times. The identity \(E Z_\tau=1\) holds at bounded stopping times by rounding up on finer finite grids, summing the conditional identity there, and using the Poisson exponential bound for domination. For arbitrary almost surely finite stopping times Fatou gives at most one.

For real marks \(c_{xy}\), differentiate (2.2) twice at \(b_{xy}=k_{xy}e^{u c_{xy}},\ u=0\), allowed by the same bound. The processes
\[
 M_c(t)=\sum c_{xy}N_{xy}(t)-\int_0^t\sum_y k_{X_s y}c_{X_s y}\,ds,
 \qquad M_c(t)^2-\int_0^t\sum_y k_{X_s y}c_{X_s y}^2\,ds
 \tag{2.3}
\]
are martingales. Polarization gives the cross terms.

We record why the spectral tools below work. For an irreducible real matrix \(B\) with nonnegative off-diagonal entries, \(P=e^B\) is positive entrywise by shifting the diagonal and using paths in the exponential series. Maximize \(a\) subject to \(Px\ge ax\) for a probability column \(x\). The maximum exists by compactness and the column-sum bound. Any nonzero slack would give strict slack in every coordinate after applying \(P\), increasing the quotient for the positive vector \(Px\). Thus \(Px=ax\), with \(x>0\). In the norm \(\max_i |v_i|/x_i\), the operator \(P/a\) is a contraction in the weak sense. Equality for an eigenvector of modulus-one eigenvalue forces every coordinate of \(v_i/x_i\) to have the same modulus and argument by positivity and triangle equality at a maximizing row. Thus the only peripheral eigenspace is the constant ratio line. Power boundedness excludes a nontrivial Jordan block there. Commutation puts \(Bx=\beta x\) with \(\beta=\log a\). Applying the exponential to each Jordan block proves a strict real-part gap for \(B\), with simple top eigenvalue \(\beta\). Transposition gives a positive left vector. For \(B=L\) this proves the existence and uniqueness of the stationary law \(\pi\) on a strong graph. Put
\[
 f_{xy}=\pi_x k_{xy},\qquad \mathcal A=\sum_{xy} f_{xy}=\pi r .
 \tag{2.4}
\]
Thus \(f\) is a circulation. Under any initial law, \(\mu_t\to\pi\) and \(J_t\to f\) in probability. Indeed (2.3) gives \(J_t(x,y)-\mu_t(x)k_{xy}\to0\) in mean square. Net outflow minus inflow at \(x\) is \((1_{X_0=x}-1_{X_t=x})/t\). Compactness of the simplex and uniqueness of the stationary law now force convergence, since on each closed set excluding a neighborhood of \(\pi\) the norm of \(\mu L\) has a positive minimum.

### 2.2. Level 2.5 including inaccessible faces

The background is the [empirical flow theorem of Bertini, Faggionato and Gabrielli](https://arxiv.org/abs/1210.2004) and their [current and cycle formulation](https://arxiv.org/abs/1408.5477). We give the finite proof and specify the initial-law restriction.

**Theorem 2.1.** For a fixed initial law, \((\mu_t,J_t)\) satisfies a good large-deviation principle of speed \(t\) with
\[
 \begin{split}
 \Phi(a,b)&=a\log(a/b)-a+b,\quad \Phi(0,b)=b,\quad \Phi(a,0)=+\infty\ (a>0),\\
 I_{2.5}(\mu,J)&=\sum_{xy\in E}\Phi(J_{xy},\mu_x k_{xy}).
 \end{split}                                                        \tag{2.5}
\]
The domain requires a probability \(\mu\), a nonnegative circulation \(J\) on the arcs, and a path in the condensation DAG starting in an initially possible component and visiting every component charged by \(\mu\). Else the rate is infinite. On a strong graph the rate is convex with unique zero \((\pi,f)\). For example two isolated sites with positive initial probabilities have zero rate at each pure occupation, and infinite rate at any strict mixture. Here a good large-deviation principle means compact sublevels and the bounds
\[
 \limsup_{t\to\infty}t^{-1}\log\Pr((\mu_t,J_t)\in F)\le-\inf_F I_{2.5},
 \qquad
 \liminf_{t\to\infty}t^{-1}\log\Pr((\mu_t,J_t)\in O)\ge-\inf_O I_{2.5}
\]
for every closed \(F\) and open \(O\) in the usual finite-dimensional topology.

*Proof.* The scalar formula
\[
 \Phi(a,b)=\sup_{u\in\mathbb R}\{au-b(e^u-1)\}                     \tag{2.6}
\]
follows by maximization or a one-sided limit, giving convexity, lower semicontinuity and strict positivity off \(a=b\). The domain conditions are closed, the itinerary restriction being a finite union of faces. Taking all \(u=1\) bounds total flow on sublevels, proving goodness.

For a closed set \(F\) and any finite \(h<\inf_F I_{2.5}\), restrict first to total flow at most \(K\). Every point there in \(F\) violating an itinerary or circulation condition has a neighborhood eventually impossible by the path property and endpoint identity. At every other admissible point (2.6) supplies edge marks for which the continuous expression \(\sum J_{xy}u_{xy}-\sum\mu_x k_{xy}(e^{u_{xy}}-1)\) exceeds \(h\) on a neighborhood. By (2.2) the probability of each such neighborhood is at most \(e^{-th}\). A finite cover suffices. The discarded tail is bounded by \(\exp(t[R(e-1)-K])\) by the proposal count. Taking \(K\) large and increasing \(h\) gives the closed-set upper bound, including infinite infima.

On a strong graph at a strictly positive finite-rate pair set \(b_{xy}=J_{xy}/\mu_x\). Conservation makes \(\mu\) stationary for \(b\). Under that law any given open neighborhood has probability tending to one, and \(t^{-1}\log Z_t(b)\to I_{2.5}(\mu,J)\) in probability by the preceding convergence. Restrict to the event where the log likelihood per time is at most the limit plus \(\delta>0\), then change back to obtain the open-set lower exponent \(-I_{2.5}(\mu,J)-\delta\). Mixing the target pair with a vanishing fraction of \((\pi,f)\) handles zero coordinates by convexity and lower semicontinuity. The one-site case with no arcs is deterministic.

For a general itinerary, conservation forces zero cross-component flow by successively deleting sources of the DAG. For each charged component \(S\), divide its restrictions of \(\mu,J\) by \(a_S=\mu(S)\). Run the preceding lower-bound argument for its internal rates only, over time \(a_S(t-O(1))\). In the original chain the extra survival factor is exactly
\(\exp(-\int r^{\rm out}_{X_s}\,ds)\), where \(r^{\rm out}\) sums rates leaving the component. On shrinking neighborhoods this adds cost \(\sum_{x\in S}\mu_x r_x^{\rm out}\) per total time, the missing outgoing terms of (2.5). Use one fixed unit of time for each required connecting segment, including any initial approach. From any endpoint one can follow an internal path and the prescribed connecting arcs to a fixed entry, with no further jump in that unit. These finitely many prescribed events have a positive common lower probability by the jump densities, and make bounded contributions to all counts. End in the last charged component. The Markov property multiplies the bounds and homogeneity of \(\Phi\) adds them to (2.5). This proves the lower bound at every finite-rate point and hence on open sets. Uniqueness of the zero in the strong case follows from stationarity. \(\square\)

Continuous observations have rate given by minimizing (2.5) over their fibers, directly by inverse images of open and closed sets and compact sublevels. In particular, for the bidirectional regularization below the contribution at fixed density and signed current \(j\) on a pair with reference flows \(b,d\) is
\[
 \Phi\left(\frac{\sqrt{j^2+4bd}+j}{2},b\right)+
 \Phi\left(\frac{\sqrt{j^2+4bd}-j}{2},d\right).                   \tag{2.7}
\]
Indeed the two flows have difference \(j\) and product \(bd\) at the interior minimum by differentiation, with boundary values forced by zero reference rates. For \(d\downarrow0\) and \(b>0\) this tends to the one-way cost for \(j\ge0\) and infinity for \(j<0\), by the formula or by testing the feasible pair \((j,0)\) and using lower semicontinuity.

### 2.3. Tilted generators and the variational identity

For jump marks \(c\) and site potential \(V\), define \(B_{xy}=k_{xy}e^{c_{xy}}\) off the diagonal, \(B_{xx}=V_x-r_x\). The exact transform against terminal column \(h\) is
\[
 E_x\!\left[e^{t(\mu_t V+\langle J_t,c\rangle)}h(X_t)\right]
 =(e^{tB}h)_x,\qquad
 \Lambda(V,c)=\sup_{\mu,J}\{\mu V+\langle J,c\rangle-I_{2.5}(\mu,J)\}.
 \tag{2.8}
\]
Here \(\Lambda\) denotes the limiting log moment per time for \(h=\mathbf1\). A scalar tilt replaces marks and potential by their multiples by \(\lambda\). Conditioning on the initial short interval gives the differential equation with matrix \(B\) and initial column \(h\), proving the first identity. On a strong graph the spectral lemma gives limit \(\beta\). For its positive right eigenvector \(u\) define \(b_{xy}=k_{xy}e^{c_{xy}}u_y/u_x\). Its exit rate is \(r_x+\beta-V_x\). Subtracting the same rate functional with reference \(b\) from (2.5) gives
\[
 I_k(\mu,J)= I_b(\mu,J)+\langle J,c\rangle+\mu V-\beta,           \tag{2.9}
\]
since the gradient sums to zero. The unique maximizer in (2.8) is the stationary pair for \(b\). For a reducible graph take the largest top eigenvalue among reachable diagonal blocks, retaining the full exit penalties. Indeed the Jordan expansion on the reachable set gives the upper exponent, and entering any chosen block in one unit and staying inside gives the lower exponent by positivity. In the variational problem each charged block contributes its mass times its normalized objective with potential \(V-r^{\rm out}\), so the same maximum follows.

For analytic real tilts the strong-graph limit is real analytic. To see this locally, isolate the simple leading eigenvalue by a small circle in the complex plane and integrate \((zI-B)^{-1}\,dz/(2\pi i)\) around it. The inverse has a convergent local power series by the geometric series uniformly on the circle. On Jordan blocks the integral selects precisely the enclosed blocks by the coefficients of \((z-\beta)^{-1}\). Its trace, a continuous integer, stays one. The trace after multiplication by \(B\) gives the analytic eigenvalue. The same integration with factor \(e^{tz}\) gives the enclosed part of \(e^{tB}\) by Taylor expansion. Enclose the remaining spectrum in finitely many disjoint circles strictly to the left, still separated in a small complex parameter neighborhood. Their total contribution is exponentially smaller there. For probability initial law and terminal ones the leading coefficient is positive at the real center and stays nonzero locally. Taking a local logarithm after factoring out \(e^{t\beta}\) therefore gives convergence of every fixed derivative after division by \(t\), by the power-series coefficient integral. Thus these derivatives compute limiting cumulants per time.

## 3. Cycle flux, housekeeping and a singular reverse experiment

### 3.1. Two different cycle descriptions

Write \(\partial J\) for outflow minus inflow and \(Z_1(D)=\ker\partial\) over the reals. Fix a spanning forest of the underlying undirected graph. For each nonforest arc \(e=x\to y\), follow it by the unique forest path from \(y\) to \(x\), recording \(+1\) along a forward traversal and \(-1\) along a backward traversal. Denote this vector by \(z^e\). For every \(J\in Z_1(D)\) and every edge force \(a\),
\[
 J=\sum_{e\ \mathrm{off\ forest}}J_e z^e,\qquad
 \langle a,J\rangle=\sum_{e\ \mathrm{off\ forest}}J_e\,\mathfrak a_e,
 \qquad\mathfrak a_e=\langle a,z^e\rangle .                         \tag{3.1}
\]
These are the fundamental currents and affinities of the [Schnakenberg network formalism](https://journals.aps.org/rmp/abstract/10.1103/RevModPhys.48.571). Subtract the displayed combination. The remainder is a circulation supported on a forest, hence zero by deleting leaves. The chord coordinates give independence and dimension \(|E|-|V|+\#\{\text{weak components}\}\). Forces differing by a gradient yield the same affinities. Conversely integrate the difference along forest paths from a root of each tree. Vanishing chord affinities make that potential work on all arcs. The rate in fundamental coordinates is exactly (2.5) with \(J=\sum j_e z^e\), including the constraints \(J\ge0\). This also describes the empirical chord LDP by contraction, even though the empirical flow itself has an endpoint defect.

The girth condition applies to **directed** cycles. A transitive orientation of a triangle is acyclic and has a signed triangular circuit, so there is no corresponding growing girth guarantee for the forest basis. Even strong examples occur in the intervals of §4. For \(J\ge0\) in \(Z_1(D)\) there is a second decomposition
\[
 J=\sum_C \gamma_C 1_C,\qquad
 \sum_e J_e=\sum_C |C|\gamma_C\ge(q+1)\sum_C\gamma_C,
 \qquad \gamma_C\ge0,                                             \tag{3.2}
\]
over simple directed cycles. Start on a positive arc and continue along positive arcs by conservation until a repetition. Subtract the minimum flow on the resulting simple cycle. At least one positive arc disappears and induction proves the formula. Equality holds precisely when all cycles used have length \(q+1\), allowing the zero case. This decomposition can depend on the choices. On a strong graph these directed cycles also span the signed space, since one can add a large multiple of a positive circulation to any signed circulation and subtract it again. The strictly positive circulation is obtained by closing every arc by a directed path and summing. Thus a basis can be selected among long directed cycles, though a fixed forest need not supply it.

### 3.2. The reverse channel and its limit

Assume a strong graph with at least two sites. At stationarity the reversed chain has rates \(k^*_{xy}=\pi_y k_{yx}/\pi_x\), by transposing the stationary two-time probabilities at infinitesimal time. Its exits are \(r_x\). A path with a jump in the forward support has zero reversed probability, while no-jump paths have identical probabilities. Thus the relative entropy against reversal is infinite at every positive time. In particular a fluctuation relation requiring finite log ratios on the one-way support has no literal meaning there.

Add reverse channels with rates \(\varepsilon k^*\), \(0<\varepsilon<1\), keeping the original forward rates. This regularization leaves the graph class for the duration of the reverse experiment. It preserves \(\pi\), has exits \((1+\varepsilon)r_x\) and on each original arc has stationary forward and backward flows \(f_e,\varepsilon f_e\). Put \(a_\varepsilon=\log(1/\varepsilon)\). The housekeeping entropy \(H_t\), in dimensionless units, is the sum at jumps of log stationary forward flux divided by stationary reverse flux. Its full steady-state budget is
\[
 \begin{aligned}
 H_t&=a_\varepsilon(N_+(t)-N_-(t)),&
 \mathcal A_\varepsilon&=(1+\varepsilon)\mathcal A,\\
 \sigma_\varepsilon=E_\pi H_t/t
 &=(1-\varepsilon)a_\varepsilon\mathcal A
 =(1-\varepsilon)a_\varepsilon\sum_C |C|\gamma_C,
 & \mathfrak a_e&=a_\varepsilon\sum_b z^e_b ,
 \end{aligned}                                                     \tag{3.3}
\]
where (3.2) decomposes \(f\), and \(+\) and \(-\) count jumps with and against the original orientation. This follows by summing the flux ratios and applying (3.1)–(3.2). In particular the leading logarithmic coefficient is the activity, with no cancellation on a directed cycle. Under this normalization it is also the only coefficient after division by \(1-\varepsilon\).

For any bidirectional table \(b\) with invariant law \(\nu>0\), let \(a_{xy}=\log(\nu_x b_{xy}/(\nu_y b_{yx}))\). Replacing \(b\) by its stationary adjoint in (2.2) cancels the waiting terms. Thus \(e^{-H_t}\) is a mean-one martingale under \(b\) for any initial law. This also holds for a deterministic protocol of such tables with their instantaneous invariant laws under the bounds of §2.1. It gives \(P(\inf_{s\le t}H_s\le-u)\le e^{-u}\) for \(u>0\) by stopping at the first crossing or \(t\). For constant rates the tilted operators satisfy
\[
 B(0,-(1-\theta)a)=D_\nu^{-1}B(0,-\theta a)^\top D_\nu,\qquad
 \Lambda(0,-\theta a)=\Lambda(0,-(1-\theta)a),                      \tag{3.4}
\]
where \(D_\nu=\operatorname{diag}\nu\) and the limit uses a strong support. Entrywise substitution proves the similarity. At fixed density the cost at current \(-j\) minus that at \(j\), when both are finite and the density is positive, is \(\langle a,j\rangle\). Indeed interchange the two flows in (2.7) and cancel the gradient of \(\log(\mu/\nu)\) by conservation. This is the regularized Gallavotti–Cohen symmetry.

For a raw mirror of rate \(\varepsilon k_{xy}\) on \(y\to x\) the stationary law \(\nu^\varepsilon\) can change. The forces on original arcs become \(a_\varepsilon+\log(\nu_x^\varepsilon/\nu_y^\varepsilon)\), so the cycle affinities stay the same and the entropy rate is
\[
 a_\varepsilon\sum_{x\to y} k_{xy}(\nu_x^\varepsilon-\varepsilon\nu_y^\varepsilon)
 =a_\varepsilon(\mathcal A+O(\varepsilon)).
 \tag{3.5}
\]
The stationary system augmented by normalization has a nonsingular square subsystem at zero by §2.1, hence a rational solution regular there by determinants. This proves the estimate. The two regulators coincide for uniform \(\pi\).

For the adjoint regulator the singularity can be observed pathwise. Couple the original jumps to added reverse proposals of total dominating rate \(\varepsilon R\). With probability tending to one there is no such proposal on a bounded time interval. At fixed \(t>0\), \(H_t/a_\varepsilon\) therefore converges in probability to the original count and \(e^{-H_t}\) to the indicator of no jumps. Its limiting mean is \(\sum_x P(X_0=x)e^{-r_xt}<1\). The exponential martingales lose uniform integrability in this limit.

### 3.3. Finite one-way costs and the Hatano–Sasa functional

There are finite dissipation observables even with no reverse arc. For any positive comparison rates \(b\) with the **same** support, put \(K_t=-\log Z_t(b)\). Then
\[
 E_\pi K_t/t=\sum_x\pi_x\sum_y\Phi(k_{xy},b_{xy})\ge0,\qquad
 K_t-\int_0^t\sum_y\Phi(k_{X_s y},b_{X_s y})\,ds
 =M_{\log(k/b)}(t).                                               \tag{3.6}
\]
Both identities follow from (2.2)–(2.3), with equality of the mean cost to zero only at the reference chain itself. This is kinetic relative entropy against a specified dynamics. Under time rescaling \(b=\alpha k\) its rate is \(\mathcal A(\alpha-1-\log\alpha)\). Applied on the bidirectional regularized support with its adjoint as comparison, the same likelihood gives housekeeping. These conventions agree with the likelihood interpretation in [Chétrite, Gupta, Neri and Roldán](https://arxiv.org/abs/1810.09584).

The excess term associated to driving is different. Let \(L_s\) be a continuously varying strong one-way generator with differentiable positive instantaneous stationary law \(\pi_s\) having continuous derivative. Start at \(\pi_0\) and put
\[
 Y_t=-\int_0^t\partial_s\log\pi_s(X_s)\,ds,\qquad
 E[e^{-Y_t}1_{X_t=x}]=\pi_t(x),\qquad E Y_t\ge0 .                  \tag{3.7}
\]
Indeed the weighted row \(u_s\) solves \(u'_s=u_s L_s+u_s\operatorname{diag}(\partial_s\log\pi_s)\) by conditioning over a short interval. The row \(\pi_s\) solves the same system with the same initial value. Uniqueness follows by iterating the integral equation for the difference, whose \(m\)-fold bound on a bounded interval is a constant times \((Ct)^m/m!\). Summation and \(e^{-y}\ge1-y\) prove the last assertion. At a protocol switch multiply the weight by \(\pi_{\rm new}(X)/\pi_{\rm old}(X)\), which transfers the weighted row exactly. This finite [Hatano–Sasa identity](https://arxiv.org/abs/cond-mat/0010405) does not assert a martingale in \(t\). At a deterministic switch the multiplier is known from the pre-switch state almost surely and can be nonconstant. The exact martingale for a fixed terminal time \(T\) is
\[
 e^{-Y_s}h_s(X_s),\qquad h_s(x)=E_{s,x}\exp(-(Y_T-Y_s)),\quad 0\le s\le T. \tag{3.8}
\]
It is the conditional expectation of \(e^{-Y_T}\) by the Markov property, so its expectation at every stopping time bounded by \(T\) is one. The weights and functions are bounded on this horizon for a smooth protocol with finitely many switches. Right continuity and the grid argument of §2 justify stopping. At a switch the backward factor compensates the known jump in the weight.

## 4. Two tight models solved by jump type

Write \(g=q+1\). The interval \(I(n,d)\), \(n=qd+1,\ d\ge1\), has steps \(1,\ldots,d\) modulo \(n\). An interval walk of positive length at most \(q\) steps advances by an integer strictly between \(0\) and \(n\). The tower \(C_g^{\circ m}\), \(m\ge1\), has words of length \(m\) in \(\mathbb Z/g\). At the first differing digit the destination must increase by one modulo \(g\), with arbitrary suffix. In a closed walk crossing first-digit blocks the number of crossings is a positive multiple of \(g\). Otherwise descend one level. This proves freeness. Both graphs contain the directed Hamilton cycle in numerical order with wrap, using base \(g\) for the words. They are regular in both directions, so uniform input and uniform dual give value one since \(1+qD=n\) for their common in- and out-degree \(D\).

| Model | Order \(n\) | Type \(i\) | Forward choices \(b_i\) per site | \(D\) |
|---|---:|---|---:|---:|
| Interval | \(qd+1\) | step \(s=1,\ldots,d\) | \(1\) | \(d\) |
| Tower | \(g^m\) | suffix length \(h=0,\ldots,m-1\) | \(g^h\) | \((g^m-1)/(g-1)\) |

### 4.1. Marked spectra and phase behavior

Take unit rates per forward arc, optionally adding rate \(\varepsilon\) in reverse. Use \(\varepsilon=0\) for the native graph. Give the two directions of each type factors \(z_i^+,z_i^->0\) (the exponentials of their marks). Set \(R=(1+\varepsilon)D\). Then
\[
 \Lambda=\sum_i b_i(z_i^++\varepsilon z_i^-)-R.                    \tag{4.1}
\]
Indeed the tilted matrix has this common row sum and the terminal column is constant, giving the transform \(e^{t\Lambda}\) at **every** time. Equivalently the type counts are independent Poisson variables with means \(tb_i,t\varepsilon b_i\), as seen by expanding the probability generating function. This includes step displacement, level currents and arbitrary combinations of them. Arbitrary edge-specific marks are covered by (2.8), with the largest real root of \(\det(\xi I-B)=0\) as an exact algebraic specification in the factors and rates.

In the interval, for \(\omega=e^{2\pi i/n}\), the entire spectrum indexed by \(l\in\mathbb Z/n\) is
\[
 -R+\sum_{s=1}^d(z_s^+\omega^{ls}+\varepsilon z_s^-\omega^{-ls}).  \tag{4.2}
\]
In the tower enumerate coordinates from the right starting at zero. Write \(\zeta=e^{2\pi i/g}\). For each frequency word \(\ell\in(\mathbb Z/g)^m\) the eigenvalue is
\[
 -R+\sum_{h=0}^{m-1} g^h\,1_{\ell_0=\dots=\ell_{h-1}=0}
        (z_h^+\zeta^{\ell_h}+\varepsilon z_h^-\zeta^{-\ell_h}).     \tag{4.3}
\]
The condition for \(h=0\) is empty. To prove both formulas apply the matrix to a character \(x\mapsto\omega^{lx}\) or \(x\mapsto\zeta^{\ell\cdot x}\). Summing over free suffixes gives exactly the displayed indicator by geometric summation. The characters form a basis by the same orthogonality identity.

For total activity take all factors \(e^\lambda\). For signed total current take \(e^{\pm\lambda}\). For housekeeping take \(e^{\mp\theta a_\varepsilon}\) with the minus tilt of (3.4). The respective answers are
\[
 R(e^\lambda-1),\qquad
 D(e^\lambda+\varepsilon e^{-\lambda}-1-\varepsilon),\qquad
 D(\varepsilon^\theta+\varepsilon^{1-\theta}-1-\varepsilon).      \tag{4.4}
\]
The activity rate at \(u\ge0\) is \(\Phi(u,R)\). Indeed (2.6) with common mark gives that lower bound on cost, and uniform density and flows scaled from stationarity by \(u/R\) attain it. As \(\varepsilon\downarrow0\) the last transform tends to \(-D\) on \(0<\theta<1\), to zero at the endpoints and to infinity outside. This singular limit is distinct from an activity phase transition. There is **no finite real activity singularity** on either model or on any finite strong graph by §2.3. Even per unit of activity the model answer is the same analytic function for all sizes. If strong connectivity is dropped, the disjoint union of \(C_g\) and \(I(2q+1,2)\) with positive initial mass in both components and native rates has the maximum of \(e^\lambda-1\) and \(2(e^\lambda-1)\), with left and right slopes one and two at zero. This follows by summing the two weighted exponentials.

### 4.2. Cycle-affinity spectra with multiplicity

Take the spanning tree of consecutive edges \(x\to x+1\) in numerical order \(0,\ldots,n-1\), omitting wrap. In units \(a_\varepsilon\), the fundamental affinity of a chord \(x\to y\) is \(1+x-y\), since the tree return has signed length \(x-y\). Let \(P(z)\) count the multiset of these integers by Laurent monomials. Write \(S_b(z)=\sum_{u=0}^{b-1}z^u\). The answers are
\[
 \begin{aligned}
 P_I(z)&=\sum_{s=1}^d\big((n-s)z^{1-s}+sz^{1+n-s}\big)-(n-1),\\
 P_T(z)&=\sum_{h=0}^{m-1}g^{m-h-1}S_b(z)S_b(z^{-1})
       \big((g-1)z^{1-b}+z^{1+(g-1)b}\big)-(n-1),
       \qquad b=g^h\ \text{in each summand}.
 \end{aligned}                                                     \tag{4.5}
\]
For the interval split each step into ordinary and wrapping occurrences. In the tower choose the prefix, then a nonwrapping or wrapping digit, then two suffixes \(u,v\). Their contribution to the exponent is \(u-v\). Both counts include all tree arcs with exponent zero, giving the subtraction. For instance step two without wrap has a signed triangular fundamental circuit and affinity \(-a_\varepsilon\) whenever \(d\ge2\).

For the basis-independent **directed simple-cycle** spectrum, every affinity is \(l a_\varepsilon\) with \(g\le l\le n\), and every such length occurs. In the interval write \(n\) as a sum of \(l\) positive steps at most \(d\). This is possible since \(l\le n\le ld\), by distributing the excess above ones. Partial sums are strictly increasing up to \(n\). In the tower distribute \(l\) vertices among the \(g\) outer blocks, between one and \(g^{m-1}\) in each. Follow the corresponding initial segments of their numerical Hamilton paths and join them cyclically.

Here are exact integer multiplicities \(B_l\). For the interval let \(\mathcal W_l\) be words of \(l\) steps in \([1,d]\) with sum a multiple of \(n\) and distinct partial sums modulo \(n\) at times \(0,\ldots,l-1\). For the tower use \(A[S]\), the induced adjacency matrix on a vertex subset \(S\). Then
\[
 B_l^I=\frac n l|\mathcal W_l|,\qquad
 B_l^T=\frac1l\sum_{S\subseteq V,\ |S|\le l}
 (-1)^{l-|S|}\binom{n-|S|}{l-|S|}\operatorname{tr}(A[S]^l).
 \tag{4.6}
\]
The first count chooses a starting point and divides by the number of roots on a cycle. For the second, fix an \(l\)-set and use inclusion-exclusion to require every one of its vertices to occur on a closed \(l\)-walk. Each must then occur exactly once before return. Summing over the containing \(l\)-sets yields (4.6). The second formula works on either support. For the shortest cycles these simplify to
\[
 B_g^I=\frac n g\binom{d+g-2}{g-1},\qquad
 B_g^T(m)=g B_g^T(m-1)+(g^{m-1})^g,\qquad B_g^T(0)=0.              \tag{4.7}
\]
Indeed \(gd<2n\), so the step deficits from \(d\) sum to \(d-1\), counted by inserting \(g-1\) separators. In the tower a shortest cycle either lies in one block or chooses one vertex per block, necessarily in cyclic order. If cycles of the **regularized** graph are desired, use (4.6)'s trace formula with \(zA+z^{-1}A^\top\) in place of \(A\). A term \(z^j\) records signed affinity \(j a_\varepsilon\), including zero for every length-two backtrack.

### 4.3. What a cycle-length tilt means

One can tilt the length of every simple cycle emitted by chronological loop erasure. Start a stack at a fixed site. A new site appends to the stack, a revisit erases the suffix after the earlier occurrence and emits the resulting simple cycle of length \(l\). Let \(W(\mathbf z)\) on simple paths from the fixed start have entries obtained by adding the jump rate for each such transition, multiplied by \(z_l\) if it emits a cycle. With native rates on either model the full joint length-count log transform per time is
\[
 \Lambda_{\rm erase}(\mathbf z)=
 \max\{\xi\in\mathbb R:\det((\xi+D)I-W(\mathbf z))=0\},
 \qquad
 \Lambda_{\rm erase}((e^{\lambda l})_l)=D(e^\lambda-1).            \tag{4.8}
\]
The stack is a finite strong chain, since a path back to the start resets it and any simple path can then be followed. The first formula follows by conditioning as in (2.8). Total emitted length is the jump count minus the current stack length in edges, differing by at most \(n-1\). This proves the second formula. Equivalently, for \(z_l=z^l\), the column \(z^{\text{stack length}}\) is a positive eigenvector of \(W\) with eigenvalue \(zD\).

A different observation is the first return to a specified vertex after departure. Write \(L_0^+\) for its length in jumps and \(T_0^+\) for its elapsed time. If \(\rho_j\) are the eigenvalues in (4.2) or (4.3) at unit forward factors, \(\varepsilon=0\), **plus \(D\)** to undo the diagonal shift, then
\[
 E[z^{L_0^+}e^{-sT_0^+}]
 =1-\left(\frac1n\sum_{j=1}^n\frac1{1-z\rho_j/(D+s)}\right)^{-1}
 \quad (s\ge0,\ |z|<1).                                          \tag{4.9}
\]
Each jump contributes \(zA/(D+s)\) after integrating the holding time. Summing powers gives the rooted closed-walk series, whose diagonal is constant by translation symmetry and so equals the average spectral sum. Splitting at the first return makes this series one plus the displayed first-return transform times the series itself. This proves (4.9), with boundary values by limits. The walk returns almost surely since a prescribed short return route has a positive lower probability from every site on a fixed block scale. Equations (4.6), (4.8) and (4.9) distinguish a static cycle count, emitted cycles and rooted excursions.

## 5. Which uncertainty bound survives one-way motion?

Here the chain is stationary on a nonsingleton strong support, except at explicitly specified starts. Write \(Lh(x)=\sum_y k_{xy}(h_y-h_x)\), \(\nabla h_{xy}=h_y-h_x\), \(f_{xy}=\pi_x k_{xy}\), \(\mathcal A=\sum f_{xy}\). For real arc marks \(c\), let \(J_c(t)\) be their sum at jumps through time \(t\), \(j=\sum f_{xy}c_{xy}\) and \(D_c=\lim_{t\to\infty}t^{-1}\operatorname{Var}J_c(t)\), with no factor of two. On oriented support every mark extends to an antisymmetric mark by giving the absent reverse the negative value.

The [kinetic uncertainty relation](https://arxiv.org/abs/1809.06410), [mixed one-way TUR](https://arxiv.org/abs/2008.06953), [first-passage KUR](https://arxiv.org/abs/2102.06398) and [optimal clock bound](https://arxiv.org/abs/2406.19450) are background. We derive the versions needed here, including the terms that resolve cycles and the defect along a loop-erased passage.

### 5.1. Stationary perturbations and finite time

Use the compensated sum and quadratic martingales (2.3). These identities also hold in expectation up to a stopping time with an exponential tail. First stop at a bounded time by rounding it up on a deterministic grid and telescope there. Then use dominated convergence, since the jump count to the stop has an exponential tail by splitting at a small constant times the count and using the dominating clock.

**Theorem 5.1.** For any real circulation \(z\) on the arcs and signed vector \(u\) of total zero, set
\[
 \mathcal F_t(u,z)=\sum_x u_x^2/\pi_x+
 t\sum_{xy}\frac{(z_{xy}-u_x k_{xy})^2}{f_{xy}}.
\]
All sums with a flow in the denominator run over supported arcs. For \(t>0\),
\[
 \operatorname{Var}J_c(t)\,\mathcal F_t(u,z)\ \ge\ t^2\langle c,z\rangle^2.
 \tag{5.1}
\]
In particular, for any directed simple-cycle decomposition \(f=\sum_C\beta_C\mathbf1_C\), \(\beta_C>0\), put \(\ell_C=|C|\) and \(c(C)=\sum_{e\in C}c_e\). Then
\[
 \frac{\operatorname{Var}J_c(t)}t
 \ge \min_h\sum_{xy} f_{xy}(c_{xy}+\nabla h_{xy})^2
 \ge\sum_C\beta_C\frac{c(C)^2}{\ell_C}
 \ge\frac{j^2}{\mathcal A}.
 \tag{5.2}
\]
A second finite-time bound, with \(s_t=\sum_x\pi_x/(1+t r_x)\), is
\[
 \frac{\operatorname{Var}J_c(t)}t\ge j^2\frac{t s_t}{1-s_t}
 \ge \frac{j^2}{\mathcal A}.
 \tag{5.3}
\]

**Proof.** Perturb the stationary law and stationary flow to \(\pi+\theta u, f+\theta z\). Both remain positive on their supports for small \(|\theta|\), and their rowwise quotient gives stationary rates by flow conservation. Differentiating the initial density, jump factors and no-jump factors gives the log likelihood derivative
\[
 S= u_{X_0}/\pi_{X_0}+M_b(t),\qquad b_{xy}=z_{xy}/f_{xy}-u_x/\pi_x .
\]
Differentiation under the integral is valid since likelihood ratios and their first derivatives in a small fixed neighborhood are bounded by a constant times \((1+N_t)e^{aN_t}\) at fixed time, with \(N_t\) the jump count and \(a\) finite. Thus \(ES=0\), \(ES^2=\mathcal F_t\) by the compensated identities, and \(E[J_c(t)S]=t\langle c,z\rangle\) by differentiating the stationary mean. Cauchy–Schwarz proves (5.1), with equality for positive information exactly when the centered observable is a scalar multiple of the score almost surely.

For \(u=0\), optimize over \(z\). Every gradient pairs to zero with \(z\), giving the minimum in (5.2) as an upper bound on the optimized quotient. At a minimizer, which exists by projection onto the finite-dimensional gradient space, the normal equations say \(z=f(c+\nabla h)\) entrywise is a circulation. It gives the matching quotient unless the minimum vanishes, in which case all pairings vanish. Cauchy–Schwarz around each cycle and then with weights \(\beta_C\ell_C\) gives the remaining inequalities because \(\sum_C\beta_C\ell_C=\mathcal A\). The two losses vanish respectively for constant corrected marks on each contributing cycle and equal cycle averages across cycles. For (5.3) use \(z=f\), \(u_x=\pi_x(1-a_x)\), \(\sum\pi_xa_x=1\). The information is \(\sum\pi_x(1+t r_x)a_x^2-1\), minimized at \(a_x=1/[(1+t r_x)s_t]\) by Cauchy–Schwarz. Convexity of \(1/(1+t r)\) gives the last inequality. With equal exit rates and mark one the count is Poisson, attaining both chains of bounds. \(\square\)

For an antisymmetric mark on a support also admitting reciprocal pairs, orient each unordered pair once and denote its two flows by \(a,b\), with \(a+b>0\). Use \(u=0\) and on that pair set the forward and backward components of \(z\) to \(a(a-b)/(a+b),-b(a-b)/(a+b)\). Their difference is \(a-b\), so this is a circulation and \(\langle c,z\rangle=j\). Therefore
\[
 \frac{\operatorname{Var}J_c(t)}t\,
 \left[\sum_{ab=0}(a+b)+\sum_{ab>0}\frac{(a-b)^2}{a+b}\right]\ge j^2.
 \tag{5.4}
\]
The second sum is at most half the reciprocal entropy production \(\sum_{ab>0}(a-b)\log(a/b)\), since \(\log x-2(x-1)/(x+1)\) vanishes at one and has nonnegative derivative for \(x>0\). This proves a mixed thermodynamic and kinetic inequality. On the one-way support the bracket is precisely \(\mathcal A\). The reciprocal entropy term alone has no force there.

### 5.2. The sharp long-time constant and its cycle defect

Put \(B=\sum_x\pi_x/r_x\), \(b(C)=\sum_{x\in C}1/r_x\). Solve
\[
 Lh(x)=j-\sum_y k_{xy}c_{xy},\qquad
 d_{xy}=c_{xy}+\nabla h_{xy},\qquad e_{xy}=d_{xy}-j/r_x.
\]
The equation is solvable because the right side has zero stationary mean and the kernel consists of constants by the maximum principle. The compensated martingale is \(M_d(t)=J_c(t)-jt+h(X_t)-h(X_0)\). Its second moment is \(t\sum f d^2\). Removing the bounded endpoint changes the variance by at most \(O(1+\sqrt t)\) by Cauchy–Schwarz. Since \(\sum_y k_{xy}e_{xy}=0\), rowwise expansion and then cyclewise expansion give the identity
\[
 \begin{aligned}
 D_c&=\sum_{xy} f_{xy}d_{xy}^2=j^2 B+\sum_{xy} f_{xy}e_{xy}^2\\
 &= j^2 B+\sum_C\beta_C\frac{(c(C)-j b(C))^2}{\ell_C}
 +\sum_C\beta_C\sum_{xy\in C}
 \left(e_{xy}-\frac{c(C)-j b(C)}{\ell_C}\right)^2 .
 \end{aligned}\tag{5.5}
\]
In particular \(B\ge1/\mathcal A\) by Cauchy–Schwarz, and \(B\) is the exact infimum of \(D_c/j^2\) at nonzero mean on this fixed clock. Equality holds precisely for \(c_{xy}=j/r_x-\nabla h_{xy}\), including the choice \(c_{xy}=1/r_x\) with \(j=1\). Equality at \(1/\mathcal A\) also requires constant exit rates. Formula (5.5) retains cycle lengths and the accumulated mean holding times even when the optimal clock bound is strict.

For the actual discrete jump chain \(P_{xy}=k_{xy}/r_x\), the invariant law is \(\rho_x=\pi_x r_x/\mathcal A\). Set \(j_P=\sum_{xy}\rho_xP_{xy}c_{xy}\), solve \((P-I)h=j_P\mathbf1-(\sum_yP_{xy}c_{xy})_x\), and write \(a=c+\nabla h-j_P\). Its conditional row means are zero, so successive marks \(a\) have zero cross moments. Removing the bounded endpoint as above gives the variance per step
\[
 D_c^{\rm step}=\sum_{xy}\rho_xP_{xy}a_{xy}^2
 \ge\sum_C\frac{\beta_C}{\mathcal A}\frac{(c(C)-\ell_C j_P)^2}{\ell_C}.
 \tag{5.6}
\]
The lower bound follows by expanding around the cycle means. A constant mark has zero variance at fixed step count. No positive universal relative floor for that clock follows from an exponential waiting-time bound.

### 5.3. First passage and the direction of the girth inequality

Consider a positive jump index \(N\) selected by the visited vertices, including a first crossing of a current threshold. Assume \(EN^2<\infty\) and write \(T\) for the elapsed time. Conditional on the jump path the holding times are independent exponentials with means \(m_i=1/r_{X_{i-1}}\), where the subscript here numbers the jumps. Thus for \(S=\sum_{i=1}^N m_i\)
\[
 ET=ES,\qquad \operatorname{Var}T=E\sum_{i=1}^N m_i^2+\operatorname{Var} S,
 \qquad \frac{\operatorname{Var}T}{(ET)^2}\ge\frac1{EN}.
 \tag{5.7}
\]
Indeed \((ES)^2\le EN\,E\sum m_i^2\) by Cauchy–Schwarz on the measure counting all pre-stop visits. Equality requires a common holding mean on all such visits and deterministic \(N\), which also suffice.

**Theorem 5.2 (pathwise refinement).** For first entrance to a nonempty target from a fixed exterior state, let \(P_*\) be the simple path remaining after chronological loop erasure. For first positive return to \(x\), keep the final copy of \(x\) as a separate absorbing state, so \(P_*\) becomes a simple directed cycle through \(x\) upon identification. With \(\ell=|P_*|\), counted in edges, and \(L_*\) the maximum possible such length,
\[
 \frac{\operatorname{Var}T}{(ET)^2}\ge E\frac1\ell\ge\frac1{L_*}.
 \tag{5.8}
\]
In particular the return floor is at least \(1/n\) and is at least \(1/g\) when all simple cycles through the root have length \(g=q+1\).

**Proof.** On the stopped state space write \(H(v)\) for the expected remaining time and set it to zero at absorption. The number of jumps to absorption has a geometric tail on a fixed block scale since a path to absorption from each transient state has uniformly bounded length and uniformly positive probability. Holding rates have a positive minimum, so a small exponential moment of the elapsed time is finite by conditioning on the path. First-step conditioning gives \(LH=-1\) before absorption. Consequently the compensated sum with increments \(\nabla H\) at absorption is \(T-ET\). Its second moment equals \(E\sum_{i\le N}\delta_i^2\), where \(\delta_i\) is the drop in \(H\) at the jump. This uses the quadratic identity and the compensated identity for marks \((\nabla H)^2\). Erasing a segment between successive occurrences of the same vertex deletes drops of total zero. The retained drops sum to \(ET\), giving the exact defect
\[
 \operatorname{Var}T-(ET)^2 E(1/\ell)
 =E\left[\sum_{i\ \mathrm{erased}}\delta_i^2+
 \sum_{i\ \mathrm{retained}}(\delta_i-ET/\ell)^2\right].
 \tag{5.9}
\]
This proves the claim with equality precisely when the erased drops vanish and the retained drops are equal on almost every path. Equality in the last step additionally requires \(\ell=L_*\) almost surely. A uniform-rate simple directed tour attains the bound. \(\square\)

For the mark \(c_{uv}=[v=x]\) counting returns, \(j=\pi_x r_x\) and
\[
 ET=1/j,\qquad EN=\mathcal A/j,\qquad
 D_c/j=\operatorname{Var}T/(ET)^2.
 \tag{5.10}
\]
Indeed the expected occupation vector in one return is stationary up to scale, by integrating the generator of each vertex indicator up to the identical endpoints. Its multiple of \(\pi\) is fixed by the mean initial holding time \(1/r_x\) at \(x\). Integrate the jump intensity for \(EN\). The stopped martingale in (5.5) equals \(1-jT\), with second moment \(D_c/j\) by the same occupation formula. This proves (5.10) without an asymptotic renewal approximation.

Girth gives \(\ell\ge g\), hence \(1/\ell\le1/g\). A longer uniform tour already disproves a universal \(1/g\) floor. Even fixing the **actual girth** at \(g\) does not salvage it. Join two directed cycles of lengths \(g,g+1\) only at \(x\), use total rate one everywhere and choose the two branches equiprobably at \(x\). The graph is strong and the only simple cycles are the two branches. Then
\[
 ET=g+\tfrac12,\qquad \operatorname{Var}T=g+\tfrac34,
 \qquad (ET)^2-g\operatorname{Var}T=(g+1)/4>0.
 \tag{5.11}
\]
These are (5.7) with \(N\) uniform on the two lengths. More generally a longer second branch of length \(L>g\), chosen with probability tending to one, gives a ratio tending to \(1/L\) while retaining full support and girth \(g\). Thus the reciprocal longest length in (5.8) is sharp even as an infimum with prescribed smaller girth.

The failure persists with **unit rate per arc** at actual girth \(g\). Use those two cycles with lengths \(g,L=g^2\) and start at a private vertex of the long cycle. Before the long branch is taken, the number \(K\) of short laps has law \(2^{-k-1}\) for \(k\ge0\), with mean one and variance two by differentiating the geometric series. Conditional on \(K\) there are \(L-1+K(g-1)\) rate-one holds and \(K+1\) rate-two holds at the common vertex. Hence
\[
 ET=L+g-1,\qquad \operatorname{Var}T=L+2g^2-g-1,\qquad
 (ET)^2-g\operatorname{Var}T=(g-1)(g^3-1)>0.                     \tag{5.12}
\]
Indeed the conditional mean has slope \(g-1/2\) in \(K\), so its variance adds \(2(g-1/2)^2\) to the mean conditional variance \(L-1+g-1+1/2\).

## 6. Substitution with arbitrary entrance laws and exit rates

Let \(D=G[H_1,\ldots,H_m]\). Write \(V_i\) for a nonempty child, and put all edges from \(V_i\) to \(V_j\) when \(i\to j\) in \(G\). Rates on all these arcs may vary independently. A mixed closed walk projects, on deleting internal steps, to a nonempty closed walk of the base. Conversely a base cycle lifts by choosing one vertex per cell. Together with the internal cycles this proves that freeness is equivalent to freeness of the base and all children. We give composition rules that retain the source and destination of each cross jump. In particular a switch between cells need not be a Markov process on the cell labels.

### 6.1. Joint rate and activity

Write \(\rho_i=\mu(V_i)\) and \(\nu_i=\mu|_{V_i}/\rho_i\) when positive. Let \(J^{ij}\) be the rectangular flow block from \(V_i\) to \(V_j\), \(F_{ij}=\sum J^{ij}\) for \(i\ne j\), and let \(\operatorname{div}\) mean outflow minus inflow. The exact constraints are
\[
 \operatorname{div}F=0,\qquad
 \operatorname{div}J^{ii}(u)=\sum_{j\ne i}\left(\sum_{v\in V_j}J^{ji}_{vu}
                      -\sum_{v\in V_j}J^{ij}_{uv}\right).
 \tag{6.1}
\]
The first follows by summing the second. Retain also the support, positivity and initial itinerary conditions of (2.5). For cross blocks set
\[
 R_{ij}=\sum_{u\in V_i,v\in V_j}\nu_i(u)k_{uv},\qquad
 p_{ij}(u,v)=\nu_i(u)k_{uv}/R_{ij},\qquad Q_{ij}=J^{ij}/F_{ij}
\]
when the denominators are positive. With \(H(Q\mid p)=\sum Q\log(Q/p)\) and the conventions of (2.5),
\[
 \begin{split}
 I_{2.5}(\mu,J)
 ={}&\sum_i\rho_i\sum_{uv\in E(H_i)}
   \Phi\big(J^{ii}_{uv}/\rho_i,\nu_i(u)k_{uv}\big)\\
 &+\sum_{i\to j}\big\{\Phi(F_{ij},\rho_i R_{ij})+
                      F_{ij}H(Q_{ij}\mid p_{ij})\big\}.
 \end{split}\tag{6.2}
\]
Zero mass cells require zero outgoing flow and contribute zero. An entropy term at zero \(F_{ij}\) vanishes. For positive \(F_{ij}\) with zero reference mass the block cost is infinite. The internal terms can have boundary divergence, so replacing them by closed-child rate functions would discard admissible histories.

Indeed (6.1) is vertex conservation and (6.2) follows from homogeneity and splitting the logarithm into a mass ratio and a conditional ratio. The coarse rate for \((\rho,F)\) is the minimum over all compatible refinements, with empty minimum infinite. Applying the two large-deviation bounds to inverse images proves this claim since the projection is continuous and compact sublevels ensure attainment at finite cost. Iterated grouping gives the same result in any parenthesization because the mass ratios telescope and successive minima range over exactly the same full refinements.

At stationarity use \(\mu=\pi,J=f\). The activity becomes
\[
 \mathcal A=\sum_i\rho_i\sum_{u\in V_i}\nu_i(u) r^{\rm int}_u
       +\sum_{i\to j}\rho_i R_{ij},\qquad
 r^{\rm int}_u=\sum_{v\in V_i}k_{uv}.
 \tag{6.3}
\]
Here the conditional laws are determined by the full chain. For a strong base of order at least two put \(K_{ij}=(k_{uv})_{u\in V_i,v\in V_j}\), \(k_{uu}=0\), \(B_i=\operatorname{diag}(r|_{V_i})-K_{ii}\). Then
\[
 \pi_i=\left(\sum_{j\ne i}\pi_j K_{ji}\right)B_i^{-1},
 \qquad \sum_i\pi_i\mathbf1=1,\qquad \pi_i=\pi|_{V_i}.
 \tag{6.4}
\]
Each cell has positive exit rate from each vertex. After dividing by \(r_u\), the internal jump matrix has row sums strictly below one, so the inverse exists by geometric series. These equations are precisely stationarity, proving uniqueness by irreducibility. Without that hypothesis the undivided block equations \(\pi_i B_i=\sum_{j\ne i}\pi_j K_{ji}\) always work for stationary laws, including closed cells. For unit rates per arc the cross rates simplify to \(R_{ij}=|V_j|\) on base arcs, irrespective of \(\nu_i\).

### 6.2. Fundamental currents, internal imbalance and the quotient

Here all cycle spaces are real kernels of signed incidence matrices. In each child choose a spanning forest \(T_i\) of its underlying undirected graph. Contract its components to vertices in a multigraph \(W\), keeping exactly the cross arcs with their individual labels and orientations. Write \(p\) for the operation that retains these cross coordinates and \(P\) for their further sum on each base arc. Then
\[
 Z_1(D)\simeq\bigoplus_i Z_1(H_i)\ \oplus\ Z_1(W),\qquad
 Z_1(W)\simeq Z_1(G)\ \oplus\ \ker(P|_{Z_1(W)}).
 \tag{6.5}
\]
These are explicit splittings even for disconnected children.

**Proof.** For each \(z\in Z_1(W)\), put its cross flows on their original arcs. On each component the required compensating internal divergence has sum zero. Assign the unique signed flow on its tree with that divergence by fixing the flow at a leaf, adjusting the required divergence at its neighbor and removing the leaf until one vertex remains. This linear lift \(s\) satisfies \(ps=I\). The residual \(J-s(pJ)\) consists of independent internal circulations. For the second splitting choose one anchor vertex in each child. Lift a base arc to the cross arc between the anchors, then contract the forests. This defines a circulation lift \(l\) with \(Pl=I\), giving the residual \(z-lPz\).

To compute Schnakenberg coordinates, extend the lifted copy of an undirected spanning forest of \(G\) to a spanning forest of \(W\). Its union before contraction with the \(T_i\) is a spanning forest of \(D\), since contraction preserves connectedness and any added cycle would project to a cycle in the forest or lie inside a tree. The internal fundamental cycles stay internal. The cross fundamental cycles are exactly the lifts by \(s\) of the fundamental cycles of \(W\), by uniqueness on the tree edges. In \(W\), lifted base chords have the lifted base fundamental cycles because the anchor forest already connects their endpoints. From each other fundamental cycle \(z\) subtract \(lPz\) to obtain a basis of the last kernel in (6.5). This is a triangular change by the base vectors. The coefficients in the original fundamental basis are the signed chord currents. Any affinity covector pairs with these lifts by summing with their signs, so the dual transformation follows by linearity. \(\square\)

For positive directed cycles the exact rule is to record a cyclic list of internal directed paths (possibly zero-length at a single vertex) joined by specified cross arcs. The cell list is a closed base walk and may revisit a cell. Require the internal vertex lists to have no repeats, including between visits. Concatenation gives a simple mixed cycle and cutting at every cross arc recovers the list up to cyclic rotation. Length and affinity add over its constituent paths and joining edges. Decomposing a nonnegative circulation first into directed cycles and then splitting projected closed walks at repeats realizes its base flow by positive base cycles. The signed decomposition in (6.5) additionally records which endpoints must be joined internally.

### 6.3. Joint first-passage cumulants, including stopped martingales

For first entrance to a target \(A_0\) almost surely from the states under consideration, retain all reachable transient states \(U\) and split them by their cells. For first return split off the absorbing copy as in §5. Take vector rewards
\[
 Y=\sum_{\text{jumps through }T} c_{uv}+\int_0^T b_{X_s}\,ds .
\]
Time uses \(b=1,c=0\). A compensated current uses \(b_u=-\sum_v k_{uv}c_{uv}\). This includes joint cumulants with passage time, several currents and their compensated sums. For parameters \(\theta\) near zero write
\[
 W_{uv}(\theta)=\frac{k_{uv}e^{\langle\theta,c_{uv}\rangle}}
                        {r_u-\langle\theta,b_u\rangle},
 \quad a_u=\sum_{v\in A_0}W_{uv},\qquad
 H_u=E_u e^{\langle\theta,Y\rangle}.
\]
Use \(W_{ij}\) for its transient cell blocks, \(D_i=(I-W_{ii})^{-1}\), and put \(R_{ii}=0,\ R_{ij}=D_iW_{ij}\) for \(i\ne j\), reusing \(R\) locally. The exact recursion is
\[
 H_i=D_i a_i+\sum_{j\ne i}R_{ij}H_j,\qquad
 H=(I-R)^{-1}(D_i a_i)_i .
 \tag{6.6}
\]
For any initial law \(\eta\) on \(U\), the joint cumulants are the derivatives of \(\log(\eta H)\) at zero. Concretely for nonzero multi-index \(\alpha\), \(d=|\alpha|\),
\[
 \kappa_\alpha=\alpha!\,[\theta^\alpha]
   \sum_{h=1}^{d}(-1)^{h-1}(\eta H-1)^h/h .
 \tag{6.7}
\]
All inverses can be taken in truncated series by the recursion
\(Z_0=A_0'{}^{-1}\), \(Z_\alpha=-Z_0\sum_{0<\gamma\le\alpha}A'_\gamma Z_{\alpha-\gamma}\)
for \(Z=(A')^{-1}\), where subscripts denote coefficients of a matrix series \(A'\).

**Proof.** Integrating the exponential density of the first holding time jointly with its destination gives \(W\), hence \(H=a+W_{UU}H\). The geometric block tail from §5 gives convergence near the origin, since the marks are bounded per jump and per unit time. At zero the internal and full transient inverses exist by summing the jump series. They persist near zero by continuity. Inverting the diagonal blocks gives (6.6), so \(I-R\) is invertible as a product of invertible matrices. The coefficient recursion follows by multiplying series, and the logarithm series proves (6.7). Each term \(D_i\) sums exactly the possible internal segments before a first exit or absorption. Nested substitutions eliminate the same linear equations in different orders, and uniqueness makes the result associative. This extends the unmarked resolvent method of Pillar 41 to the joint stopped marks and all their cumulants. \(\square\)

The same rule allows a finite memory updated on each jump, by using pairs of vertices and memory states in their original cells. For a threshold with infinitely many reachable partial currents there is still a path-sum law. Sum products of the above \(W\) over all finite first-crossing paths, grouping by maximal runs in each cell and carrying the partial current to the next run. This follows by conditioning on each word. For nonnegative real weights regrouping is valid even at infinite sum, and near zero it is absolutely convergent whenever the crossing index has an exponential tail. For a fixed upper threshold and \(j>0\), this tail follows directly from (5.6). The discrete adjusted increments \(a\) there have mean zero conditionally and are uniformly bounded, so their conditional negative exponential moment is at most \(1+C\delta^2\) for small \(\delta>0\) by Taylor's formula. If no crossing occurs by step \(m\), their sum is at most a fixed constant minus \(m j_P\), with \(j_P=j/\mathcal A>0\). Iteration and the exponential Markov inequality give a bound of the form \(C'[(1+C\delta^2)e^{-\delta j_P}]^m\), geometric for small enough \(\delta\). Thus (6.7) still applies to the grouped sum. No finite-state quotient or finite unconditional passage cumulants are assumed for non-hitting thresholds.

## 7. Two traffic criteria for the score game

### 7.1. The unrestricted barrier and stopped score

Use arbitrary positive rates on the arcs. In this section \(I^0(p,J)\) means (2.5) with only density, nonnegativity and balance constraints. It is the actual rate for a strong graph. On a general graph it is the cost for independent component experiments with prescribed time shares, including suppression of exits. Indeed every circulation splits across components and the normalized costs with exit penalties add by homogeneity, as in §2. It need not describe a single trajectory with an incompatible itinerary. For \(a\in\mathbb R\) put
\[
 C(a)=\inf_{M^\top p\le a\mathbf1,\,J} I^0(p,J),\qquad
 v=\min\{a:C(a)<\infty\}
   =\lim_{s\to\infty}\max_{w\in\Delta}\frac{-\Lambda(-sMw,0)}s .       \tag{7.1}
\]
Take a fully supported start. In fact \(C(a)\) is infinite below \(v\) and at most \(r_{\max}\) from \(v\) onwards. For any law one can set \(J=0\) at cost \(p^\top r\). This proves the first assertion by (1.1). With a fully supported start (2.8) is unchanged by using \(I^0\), since every component can be used by itself and mixtures cannot raise the maximum. Choosing a point mass and zero flow at a minimum score shows the expression before maximization lies in \([\min Mw,\min Mw+r_{\max}/s]\). This proves the limit including uniform convergence in \(w\).

There is also an exact finite-parameter transform
\[
 C(a)=\sup_{\eta\ge0}\{-a\mathbf1^\top\eta-\Lambda(-M\eta,0)\}.       \tag{7.2}
\]
The image of \((p,J)\) under \((M^\top p-a\mathbf1,I^0)\) enlarged upwards in every coordinate is convex and closed by (2.6) and compact sublevels. Separate a point \((0,b)\) strictly below it by the closest-point normal as in §1. The normal is nonnegative by upward closure. A zero last coordinate can be replaced by a sufficiently small positive one since costs are nonnegative. Divide by this coordinate and minimize the resulting linear pairing using (2.8). This gives a value above \(b\), and every feasible pair gives the reverse bound. This also proves (7.2) when \(C(a)=\infty\).

For a stopping formulation take \(w>0\) in the simplex, \(a_x=(Mw)_x\), \(h_x=1/a_x\), \(Y_t=\int_0^t a_{X_s}\,ds\), and \(T_b=\inf\{t:Y_t=b\}\) for \(b>0\). Then
\[
 \begin{split}
 F_x(b,w)&=E_x T_b-
  E_x\int_0^{T_b}(b-Y_s)Lh(X_s)\,ds=b/a_x,\\
 v^{-1}&=\inf_{w>0,\,w\in\Delta}\max_x F_x(b,w)/b
  =\lim_{b\downarrow0}\inf_{w>0,\,w\in\Delta}\max_x E_x T_b/b .        \tag{7.3}
 \end{split}
\]
For the first line apply the compensated identity to \((b-Y_t)h(X_t)\) up to \(T_b\le b/\min a\). Between jumps its derivative is \(-1\), and jump drift is \((b-Y_t)Lh(X_t)\). The predictable factor is justified by left step approximations, bounded up to the stop, using the integrable jump count. The reciprocal game follows by density. To justify the last limit even near zero weights, start at a minimum \(m=\min a\) and stop at the earlier of the first jump and \(b/m\). Hence
\[
 \frac{1-e^{-r_{\max}b/v}}{r_{\max} b}
 \le \inf_{w>0,\,w\in\Delta}\max_x E_xT_b/b\le 1/v
\]
with continuous interpretation at zero rate. The left bound uses \(m\le v\), the right \(T_b\le b/m\). Thus weighted CH is equivalent to a corrected expected passage of at least \(b\) from some start for every positive input. Under CH the positive equality case of the corrected test is exactly (1.2).

### 7.2. Which fraction of the available traffic can circulate?

Suppose now that there is no sink. At a trial density \(p\) let \(b_e=p_x k_{xy}\) for \(e=xy\), \(R=\sum b_e\), \(B_e=b_e/R\). Denote by \(\mathcal Z\) the nonnegative unit-mass circulations and by \(\mathcal Z_b\) those supported where \(b>0\). Define
\[
 \begin{split}
 E_k(p)&=\exp\left(-\min_{z\in\mathcal Z_b}\sum_e z_e\log(z_e/B_e)\right),\\
 K_k(p)&=\left(\min_{z\in\mathcal Z_b}\sum_e z_e^2/B_e\right)^{-1}.
 \end{split}                                                        \tag{7.4}
\]
Empty sets give zero fractions. Zero summands are omitted. These optimize over directed cycles with **length weighting**. By (3.2) the unit circulations are the convex hull of \(\mathbf1_C/|C|\) for simple directed cycles, each of length at least \(g\). The coefficients in this convex hull are \(|C|\gamma_C\). Both fractions belong to \([0,1]\), with one exactly for balanced \(b\), by strict convexity or expansion of the square. For the same rates \(K_k\le E_k\) by Jensen applied to \(\log(z_e/B_e)\) under \(z\). Changing the reference clock will be essential.

**Theorem 7.1 (balance, cost and precision).** With \(\nabla u_{xy}=u_y-u_x\) and \(t_+=\max(t,0)\),
\[
 \begin{aligned}
 R E_k(p)&=R-\min_J I^0(p,J)
           =\inf_u\sum_e b_e\exp(\nabla u_e),\\
 R K_k(p)&=R-\min_{\partial J=0,\,J\ge0}\sum_e(J_e-b_e)^2/b_e
           =\inf_u\sum_e b_e(1+\nabla u_e)_+^2 .
 \end{aligned}                                                       \tag{7.5}
\]
At zero exposure require \(J_e=0\). In either minimization the unique optimum has mass exactly \(R\) times the corresponding fraction.

*Proof.* Write \(J=t z\) with \(t>0\). The costs are respectively
\[
 R+t\{\log(t/R)-1+D(z\Vert B)\},\qquad
 R-2t+(t^2/R)\sum z_e^2/B_e .
\]
Minimize in \(t\), including the option \(t=0\). This gives the first equalities, the masses and uniqueness by strict convexity. To prove the second equalities add \(\langle J,\nabla u\rangle=0\) in the first maximization of saved cost, twice this term in the second. Dropping balance yields the potential expressions by scalar maximization, with optimizers \(b_e e^{\nabla u_e}\) and \(b_e(1+\nabla u_e)_+\). On each strongly connected component of the positive-exposure support these expressions attain a minimum after fixing one potential. Indeed a path from minimum to maximum contains a positive increment at least the oscillation divided by the component size. Differentiating at a minimum gives balance for the indicated optimizers, including at the differentiable squared hinge. A singleton needs no minimization. No balanced nonnegative flow uses cross-component edges. Sending the component offsets downwards along a topological order in arbitrarily large steps removes their potential contributions. This proves equality also on faces. \(\square\)

The kinetic fraction has a direct martingale meaning. Start with law \(p\). A nonnegative jump mark \(c\) has instantaneous mean current \(\sum b_e c_e\). Require its expected marked traffic \(b_e c_e\) to be balanced. Equivalently its response to every gradient of vertex prices is zero, since \(\sum b_e c_e\nabla u_e=-u^\top\partial(bc)\). Then
\[
 \sup_c\lim_{t\downarrow0}
 \frac{(E_p J_c(t))^2}{t\operatorname{Var}_p J_c(t)}=R K_k(p).         \tag{7.6}
\]
Use positive instantaneous mean and take the empty supremum as zero. Indeed the mean is \(t\sum b c+O(t^2)\) and variance \(t\sum b c^2+O(t^2)\) by the one-jump expansion and the dominating clock. The second coefficient is also the instantaneous quadratic variation rate in (2.3). Normalizing \(bc\) to mass one gives exactly (7.4). Equivalently the minimizing sum of squares in (7.5) is the minimum information per unit time of a rate perturbation \(k_{xy}(1+\theta(J_e/b_e-1))\) on exposed rows. This follows by differentiating (2.2) at zero and using (2.3) at short time. These are transient experiments. Imposing stationarity of \(p\) for the original rates would make both fractions one.

### 7.3. Two tests with no prescribed witness

Fix the following reference choices once. Write \(d_x=|O(x)|\).

| Test | \(k_{xy}\) on an arc | \(\phi(t)\) | Fraction \(H(p)\) |
|---|---:|---|---|
| E, empirical-flow cost | \(1\) | \(e^t\) | \(E_k(p)\) |
| K, instantaneous precision | \(1/d_x\) | \((1+t)_+^2\) | \(K_k(p)\) |

For either row put \(G_x(u)=\sum_{y\in O(x)} k_{xy}\phi(u_y-u_x)\). We give the exact cutoff curve so the budget is explicit. For the two named tests take \(\beta=1/(2g)\), a common comparison level equivalent to allowing a factor \(2g\) loss of traffic or precision. We choose this budget for comparison. Girth alone has not been shown to supply it.

**Theorem 7.2 (E and K).** Each row independently gives the following sufficient criterion for weighted CH. For every \(u\in\mathbb R^V\) and every \(\eta\in[0,\infty)^V\) require
\[
 \boxed{\qquad
 \max_x\left\{ G_x(u)-\beta r_x+\sum_y\eta_y-(M\eta)_x\right\}\ge0 .
 \qquad}                                                             \tag{7.7}
\]
For E one may use the positive variables \(h_x=e^{u_x}\), replacing exponentials by ratios. Both are tests of infeasibility of an explicit system of strict inequalities. Equivalently (7.7) holds precisely when
\[
 \exists p\in\mathcal P:\ H(p)\ge\beta .
 \qquad
 \beta_{\max}=\max_{p\in\mathcal P} H(p)                              \tag{7.8}
\]
when \(\mathcal P\) is nonempty. No cutoff works for an empty feasible set. In particular E has the alternative spectral test
\[
 \Lambda\big((1-\beta)r+(\mathbf1^\top\eta)\mathbf1-M\eta,0\big)\ge0
 \quad\text{for all }\eta\ge0.                                       \tag{7.9}
\]
A success in E means a cost at most \((1-\beta)R\) per unit time. A success in K means a balanced current of unit instantaneous mean with instantaneous variance rate at most \(2g\) at the named cutoff.

*Proof.* A single witness in (7.8) gives (7.7) by averaging and (7.5). Conversely intersect the simplex with all halfspaces \(p^\top(G(u)-\beta r)\ge0\) and \(p^\top M_{\cdot y}\le1\). If the intersection is empty, compactness gives a finite inconsistent list. The vector of left slacks as \(p\) varies is a compact convex set missing the nonnegative orthant. As in §1 a nonnegative linear combination of slacks is then strictly negative at every site. If necessary add a sufficiently small positive multiple of the \(u=0\) slack. Normalize the potential coefficients to sum to one. Convexity of \(\phi\) lets their weighted mean potential replace the average of their contributions, only decreasing it. The other coefficients are precisely \(\eta\) in (7.7), a contradiction. This proves the equivalence. The fractions attain their maxima by upper semicontinuity in (7.5) and \(R>0\).

For E, at fixed \(\eta\) the infimum of the maximum in (7.7) equals the largest real block eigenvalue of the tilted matrix in (7.9). Indeed the entries inside the maximum are \((Bh)_x/h_x\). Pair a block with its positive left eigenvector for the lower bound, keeping the nonnegative cross terms. For the upper bound take the separate positive block eigenvectors and multiply by scales decreasing along the condensation order to make every cross ratio tend to zero. Apply (2.8). The two budget statements follow from (7.5) and (7.6). \(\square\)

**Equality and loss.** On a graph passing either test every equality input is described by Lemma 1.1, applied to any witness of (7.8). In particular simultaneous success and positive equality are equivalent to (1.2) and \(H(p_*)\ge\beta\). The extremizing traffic at this unique law is forced by (7.5). If the cutoff is attained exactly there, every certifying flow for the corresponding cost bound in (7.5) is that optimum. In K the mean-one mark is then uniquely \(J_e/(b_e R K_k)\) on exposed arcs. On a strong support the minimizing potentials exist and the exponential one is unique modulo constants by strict convexity along edge differences. For the squared hinge it is the positive part of each corrected increment that is forced, by uniqueness of the flow. At a minimizing potential \(u\) and any \(\eta\) making the maximum in (7.7) zero, all sites bind when \(p_*>0\), since the \(p_*\)-average is nonnegative. These are the extra traffic equalities beyond (1.3). Both tests have cutoff one on the tight models of §4, since the uniform law balances both clocks.

A useful direct version admits a single trial unit circulation \(z\) in (7.4). For E it suffices to exhibit a feasible law and \(D(z\Vert B)\le\log(2g)\). For K use \(\sum z_e^2/B_e\le2g\). The potential versions optimize over all such witnesses. The current margin of \(z\) is free to differ from the time law \(p\), a distinction used below.

**An exact stopped experiment for K.** For the unit-per-site clock start with any law \(p\) and stop at the first jump \(T\). Its edge \(e\) has law \(b\), independently of \(T\sim\mathrm{Exp}(1)\). Among nonnegative edge payments \(c\) with \(bc\) balanced and \(E c_e=1\), one has
\[
 \min E(c_e-T)^2=\min E M_c(T)^2=1/K_k(p).                           \tag{7.10}
\]
Indeed the first loss is \(E c_e^2-2+2=E c_e^2\). For the second let \(m_x=\sum_y k_{xy}c_{xy}\). Conditional on the start the stopped compensator is \(m_x T\), and the mixed and last terms cancel as \(-2m_x^2+2m_x^2=0\). Minimizing the remaining second moment is (7.4), including infinite cost for an empty constraint set, with the convention \(1/0=+\infty\). If independently restarted after each jump, the errors \(c_e-T\) are independent centered variables. Their sum through any fixed number of jumps has variance exactly that number times the one-trial loss. Thus the K test at the chosen cutoff is equally a variance-budget test on completed passages, without a short-time approximation.


## 8. Prime families that separate the two clocks

### 8.1. Construction and forced equality face

Choose \(s\ge g,\ L\ge g^2\), both one modulo \(q\). Set
\[
 n_0=s,\quad n_1=Ls,\quad n_2=\cdots=n_{g-1}=B=L^2s,\qquad
 d_i=(n_i-1)/q,\quad a_i=d_i+n_{i+1}.                              \tag{8.1}
\]
Use cyclic block indices. Write \(\overline{b}=g^{-1}\sum_i b_i\) for block averages, \(D=\overline d\), and \(N=\sum n_i\). The core \(S\) has intervals \(H_i=I(n_i,d_i)\) joined completely to the next interval. For each \(x\in H_i\) make a private directed ring of \(h_i+q\) new vertices \(z(x,1),\ldots,z(x,h_i+q)\) in this order, with \(h_i\ge3\). Include the following additional arcs and no others.

* \(x\) points to the first \(h_i-1\) vertices of its ring and the first vertex of the ring of its cyclic successor within \(H_i\).
* \(z(x,j)\) points to every vertex in the next \(\min(g,2+(j-h_i)_+)\) core blocks starting at \(H_{i+1}\).

Put \(R_i=a_i+h_i\), the degree at each old site in \(H_i\). The use of private paths attached to a tight core has precedents in [Pillar 63, §11](../astra_datg63_directed_random_walks_martin_poisson_boundaries_allq/report.md) and [Pillar 82, §7](../astra_datg82_directed_stochastic_control_hjb_mfg_allq/report.md). Here the entrance multiplicities can be set independently of the core sizes, and every private part can trap a passive path for arbitrarily many steps.

**Theorem 8.1.** These graphs are strong, prime under substitution, irregular on both sides, nonnormal and of directed girth \(g\). Their game value is one with the same unique row and input law
\[
 p_x=w_x=\begin{cases}1/(g n_i)&x\in H_i,\\0&x\notin S.\end{cases}   \tag{8.2}
\]
Deleting any arc within \(S\) strictly lowers the value, even with other deletions.

*Proof.* Each ring is accessible and has exits to the strong core. Any closed walk within a ring has length at least \(g\). On a closed walk visiting the core, each complete excursion with \(k\) ring steps advances the block index by an integer from one to at most \(k+2\), at cost \(k+2\). Indeed the starting ring index is at most \(h_i\) and the final index is at most \(h_i+k\), even with wraps. An internal core step advances zero, a cross step one. A walk of at most \(q\) steps cannot close with positive total advance modulo \(g\). Zero advance reduces to an internal interval. A transversal cycle gives girth \(g\).

A module is a set on which every outside vertex has constant incidence in each direction separately. Suppose a nonsingleton module meets two core blocks. In a missed block immediately preceding a met block, each old vertex points to members of that next block and misses the members in another met block. Hence all blocks are met. Any omitted old vertex points to members of the next block and misses the previous block, impossible. With all old vertices present, an outside ring vertex with an incoming arc from the module would have to receive from every old vertex, but it has at most two old predecessors. Induction around each ring forces all vertices into the module.

If just one core block is met, a ring vertex cannot belong since every site of the preceding block points to the old intersection, and at most two point to that ring vertex. Two old members alone are distinguished by the second vertex of a private ring. If the module has only ring vertices, each member forces its ring predecessor into the module, since that predecessor has only one ring successor. A full ring is distinguished by its parent, which points to a proper nonempty portion. This exhausts the possibilities. The ring indegrees include one and two. The first and last vertices on a ring have different outdegrees. A ring vertex has outdegree at least \(1+2s\) and indegree at most three, giving different diagonal entries of \(AA^\top\) and \(A^\top A\).

Each block in (8.2) has mass \(1/g\), so on old sites both scores are \(1/g+q/g=1\). At a ring site the row score is at least \(2q/g>1\) and the column load is at most \(2q/(gs)<1\). Pairing with the two laws forces every optimal strategy to vanish off \(S\), and all core equations to bind by positivity there. Invertibility modulo \(q\) on \(S\) proves uniqueness. Every input attaining one after deletions would attain one before them, so it must be (8.2), which loses strictly at the tail of a deleted core arc. \(\square\)

### 8.2. Exact prices and strict incomparability

Put \(G=(\prod_i n_i)^{1/g}\), \(H=(\overline{1/n})^{-1}\). Under (8.2) the maximal cutoffs in (7.8) are
\[
 \boxed{\displaystyle
 \beta_E=\frac{D+G}{\overline R},\qquad
 \beta_K=\overline{d_i/R_i}+
            \frac1{\overline{R_i/n_{i+1}}}.}                          \tag{8.3}
\]

*Proof.* No exposed balanced traffic uses a ring, since its vertices have zero outgoing exposure. Internal arcs with exposure \(b\) already balance within each interval. The total balanced cross traffic must be the same on each join by conservation in each cell. In (7.5), for E take a potential constant within blocks with exponential increments \(G/n_{i+1}\) on the joins. It exists since their product is one. The tilted flow has cross mass \(G/g\) per join, with uniform endpoints, so is balanced at every site. Internal exposures contribute \(D\). The denominator is \(\overline R\). For K take increments
\[
 \nabla u_i=\frac{R_i/n_{i+1}}{\overline{R_j/n_{j+1}}}-1 .
\]
They sum to zero and give positive hinge arguments, making cross mass \(1/(g\overline{R_j/n_{j+1}})\) on each join. The internal mass is \(\overline{d_i/R_i}\) and the total reference rate is one. The potential proof of (7.5), sending ring potentials down to suppress the exits, proves optimality. This gives both formulas. \(\square\)

**Theorem 8.2.** The following choices give strict separations at \(\beta=1/(2g)\). The order is unbounded for each fixed \(q\).

| Family | Choice of entrance counts | E | K | Uniform dual | Pillar 82 A and B |
|---|---|---|---|---|---|
| \(\mathcal E\) | \(h_i=2g(D+gs)-a_i\) | passes strictly | fails | fails | both fail |
| \(\mathcal K\) | \(h_0=4g^2B,\ h_i=a_i\) for \(i\ne0\) | fails | passes strictly | fails | both fail |

*Proof.* In \(\mathcal E\) the common total \(R_*=2g(D+gs)\) is integral. With \(b=(B-1)/q\) one has \(a_i\le B+d_1+(g-3)b\). Indeed an arc of the block cycle with both sizes \(B\) requires at least two such blocks, and a last-to-first join has \(b+s\le B\). Subtracting this bound from \(R_*\) leaves at least \(2d_0+d_1+2g^2s-1>3\), using \((g-1)b=B-1\). Now
\[
 H<gs<G=sL^{(2g-3)/g}
\]
by the first term of the harmonic denominator and \(L\ge g^2\). Thus the common denominator \(R_*\) places the cutoff strictly between \((D+H)/R_*\) and \((D+G)/R_*\).

In \(\mathcal K\), \(\overline R>4gB\) and \(D+G<2B\), proving failure of E. Retain only the last two internal terms in K. They give
\[
 \beta_K\ \ge\ \frac1{2g}
 \left(\frac{d_{g-2}}{d_{g-2}+B}+\frac{b}{b+s}\right)>\frac1{2g}.
\]
The strict inequality is \(d_{g-2}b>Bs\). Indeed
\((Ls-1)(B-1)/(Bs)\ge (L-1)(1-1/B)>q^2\)
since \(B>L\) and \(L\ge(q+1)^2\). In this family every entrance count is at least three since each internal interval has a positive degree and the next cell has size at least three. The uniform dual fails by uniqueness. The control comparisons follow below. \(\square\)

The change of clock in the table admits an elementary interpretation. The first loss measures suppression of every outgoing arc at its own rate. The second measures a unit total rate at each site. Large multiplicity at one entrance can dominate the first cost while the last two intervals alone still supply the required precision. On the other family there is no row-rate heterogeneity on the core, and the strict distinction is the geometric versus harmonic mean of the available cross rates.

**Explicit rejecting potentials.** The negative decisions also have rational witnesses in (7.7), using ratios for E. For the failure of K on \(\mathcal E\) take the core increments from (8.3) and put every ring at one less than the smallest core potential. For E on \(\mathcal K\) set \(e^u=1\) throughout the core and \(e^u=1/(8g)\) on every ring. Let \(t_i=G_x(u)-\beta r_x\) on \(H_i\). In both cases \(\overline t<0\). For K this is precisely \(\beta_K-\beta\) since the hinge suppresses every exit. For E,
\[
 \overline t=\overline a+\overline h/(8g)-\overline R/(2g)
 < (1+1/q)B-3\overline R/(8g)<0
\]
by \(\overline R>4gB\). Solve \(z_i+qz_{i+1}=t_i\) cyclically, possible by reduction modulo \(q\). Put \(\eta_x=z_i/n_i\) on the core and zero elsewhere. The expression in (7.7) on every old row is \(\sum_i z_i=\overline t\). Add \(Cw\) to \(\eta\) with \(w\) from (8.2). This leaves the old rows unchanged, makes \(\eta\ge0\) and makes all exterior expressions negative for sufficiently large \(C\), by their strict score gap. Concretely if \(U\) bounds \(G_x(u)\) outside, one may take
\[
 C=1+g\max_i|z_i|+\frac{U+(q+1)\sum_i|z_i|}{2q/g-1}.
\]
One can use \(U=1+8gN\) for E and \(U=(2+\max_S u-\min_S u)^2\) for K by the row formulas. This proves strict rejection using just a finite list of row types.

### 8.3. Which earlier tests fail?

The comparisons use the whole enlarged graph. Cutting away the rings first would change the questions.

**Bridge scaling (28, Theorem 3).** For positive diagonal factors with \(\operatorname{diag}(u)M\operatorname{diag}(b)\) doubly stochastic, the local lower estimate is \(L_-=\sum_x u_x\min_{y:M_{xy}>0}b_y\). Such factors exist. Pin one coordinate of \(t\) and minimize \(\sum_x\log\sum_y M_{xy}\exp(t_y-t_x)\). Each term is nonnegative by the diagonal. Along a simple path from minimum to maximum their sum dominates the oscillation, so a minimum exists. With \(b=e^t,\ u=1/(Mb)\) entrywise the derivatives are column sums minus one, vanishing also at the pinned coordinate by translation invariance. The vector defining \(L_-\) is positive with column loads at most one by the column sums. If \(L_-\ge1\), normalization would give a positive feasible law, impossible by (8.2). The uniform-row geometric-mean bound also fails because \(Mw\) in (8.2) has all entries at least one and some strictly larger. Approximation gives the same strict failure with positive inputs.

For comparison, the fully optimized bridge objective is exact. Fix a row law \(p\) and maximize \(\mathbb E\log M_{XY}-I(X;Y)\) over all supported joint tables with that row law, with mutual information the divergence to the product of marginals. This equals \(\sup_{w>0,\,w\in\Delta}\sum_xp_x\log(Mw)_x\). Indeed subtract the divergence of each conditional row to \(M_{xy}w_y/(Mw)_x\) to expand the logarithm as a maximum of expected log weight plus conditional entropy. For any resulting output law the supremum of its average \(\log w\) is minus its entropy, by nonnegative divergence and approximation. Minimizing over \(p\) gives \(\log v\) by approaching an optimal input for the lower bound and using Jensen at a minimizing law for the upper bound. A strict separation from this identity is impossible.

**Kemeny and Green corrections (41, §8.1).** No full-support arc walk \(P\) has a feasible invariant law \(\pi\), since every such law is positive. To check the implication used here, take jump time from \(y\) to its first positive return \(T\), and let \(U\) count predecessor visits before that return. Expected occupations are \(\pi/\pi_y\), by shifting the itinerary one step and using the single initial visit at \(y\). Write \(m=ET\) and \(D_y\) for one plus the earliest possible time of a second predecessor visit before return. Then \(U-1\le(T-D_y+1)_+\). With \(a=m-D_y+1,\ b=(m-g)/q\), the variance test \(b\ge a,\ \operatorname{Var}T\le4b(b-a)\) gives
\(E(U-1)\le(a+\sqrt{a^2+\operatorname{Var}T})/2\le b\)
by Cauchy–Schwarz. This holds also if the second visit is impossible, or under the spacing exemption \(T\ge g+q(U-1)\). Thus passing all columns would give \(1+qEU\le m\), exactly feasibility of \(\pi\).

For the scalar version let \(Z=(I-P+\mathbf1\pi)^{-1}\), \(G^\#=Z-\mathbf1\pi\). The inverse exists by the maximum principle and the invariant decomposition. The diagonal of \((I-zP)^{-1}\) equals \(\pi_y/(1-z)+G^\#_{yy}+O(1-z)\) by splitting off constants. Splitting paths at return gives the same diagonal as \(1/(1-Ez^T)\). Expanding at one, justified by geometric tails, gives \(\pi_y^2\operatorname{Var}T=2G^\#_{yy}-1+\pi_y\). Summing gives the upper budget \(2\operatorname{tr}G^\#-n+1\) for each nonnegative term. Thus the Kemeny replacement also fails. A difference of two rows of \(G^\#\) times \(I-P\) has just one negative entry, whenever the rows are distinct. But \(p^\top(I-P)\) in (8.2) is negative at every ring site with an old entrance. Even a sum of fewer than \(\sum n_i(h_i-1)\) scaled differences added to \(\pi\) fails.

**Vertex cycle modulus (41, §8.3).** For exponent \(a>1\) the row tested is proportional to \(\rho^{a-1}\) for a minimum of \(\sum_x\rho_x^a\) over nonnegative densities with sum at least one on each simple directed cycle. It cannot vanish on entire rings. At exponent one the test uses loads of an optimal nonnegative packing of cycles of unit vertex capacities, normalized to sum one. If those loads vanished off the core one could add an entire ring with weight one, contradicting optimality. Thus every exponent in this test fails.

**Risk and stopping (82, §6).** Use its uniform successor kernel \(P\). The risk budget permits stationary unit arc tables with common margin in \(\mathcal P\) at average conditional relative entropy at most \(\log(q/(q-1))\) against \(P\). Every such table would have to stay in \(S\). Conditioning each old row on staying there costs at least
\[
 \overline{\log(R_i/a_i)}>\log 2\ \ge\log(q/(q-1)).                  \tag{8.4}
\]
Indeed the remaining divergence to the conditioned row is nonnegative. In \(\mathcal E\) use Jensen and \(R_*>2\overline a=2(gD+1)\). In \(\mathcal K\) every ratio is at least two and the exceptional one strictly larger.

Here is also a direct verification for its optimized spectral version. For any row potential \(V\), \(\log\rho(\operatorname{diag}(e^V)P)=\max_F(p^\top V-J(F))\) over stationary probability tables \(F\) with margins \(p\), where \(J\) is the above entropy cost. A positive eigenvector exists by §2.1 applied to the nonnegative matrix itself, and its positive eigenvalue equals the radius by the weighted maximum norm. Divide the tilted rows after multiplying by the eigenvector by the eigenvalue times the current coordinate. This makes a Markov kernel. Subtracting the conditional divergence to it gives the claimed bound, with eigenvector logs cancelling by balance and equality at its stationary table. To impose all columns take the infimum of this log radius over \(V=(\mathbf1^\top\eta)\mathbf1-M\eta,\ \eta\ge0\). This gives exactly minus the minimum cost subject to \(p\in\mathcal P\), by the separation proof of (7.2). Its hypotheses hold since the table set is compact and \(J\) is continuous by entropy expansion and convex by the perspective formula for \(t\log t\). Thus (8.4) defeats the fully optimized test at that budget. For stopping from the uniform law there is positive probability of starting on a ring and following it through any finite deadline. On this event every exercise pays strictly over one against (8.2), and on every other event at least one. The finite-horizon stopping test therefore fails for every deadline including \(q\).

### 8.4. A capacity comparison with a sharp number of electrodes

For two disjoint nonempty sets \(U,V'\), a last exit has probabilities proportional to
\[
 b_x=[x\in U]\pi_x\,\Pr_x(\tau_{V'}<\tau_U^+) .                       \tag{8.5}
\]
Here \(\tau\) denotes hitting in jump time and \(+\) requires a positive time. The numerator bound of [41, (21)] for \(T\subset U\) uses the success rate for \(T\) against \(V'\) less the successes whose first step is into \(U\setminus T\). It dominates \(\sum_{x\in T}b_x\) since every success from \(T\) against all of \(U\) is still counted. Thus passing that bound requires feasibility of the corresponding mixture of normalized laws (8.5). Singleton \(U\) gives its point mass and the bound is exact. Unrestricted mixtures are equivalent to (1.1).

**Proposition 8.3.** For an explicit full-support walk on either family exactly \(N=|S|\) electrode pairs are necessary and sufficient, even with exact success laws. The lower bound uses a variant of the rare-excursion construction of [63, §11.3].

*Proof.* Number the core sites \(x_0,\ldots,x_{N-1}\). A block for this proof consists of a core site followed by its own full ring in index order. A reference walk \(P_0\) traverses each block deterministically. At its end every block except zero goes to \(x_0\). Block zero goes to \(x_i\) with probability \(t^i\) for \(i>0\), otherwise to \(x_0\), with \(t=1/(100gB)\). These transitions exist since the last ring site sees all core blocks. The reference chain is irreducible. Regard the visits to \(U,V'\) as a word in two letters. A success is the origin of a consecutive \(U,V'\) pair in this word.

Suppose (8.5) is supported on \(S\). Every possible success must occur at a block's first site. We show that after normalization one site has mass at least \(1-4t\). Rates can be counted per traversal of block zero since the stationary visit frequency of every site in block \(i>0\) is \(t^i\) times the hub frequency by the balance equations.

* If block zero itself contains a switch \(U,V'\), it supplies one per traversal and all leaves together supply at most \(t/(1-t)\). If it contains both letters only in reverse order then immediately repeating this block makes an impossible success from a later site.
* If zero has only \(V'\) marks, a leaf with \(U\) supplies one switch, necessarily at its start. If zero has only \(U\) marks, each leaf containing \(V'\) yields one switch, starting in zero if its first mark is \(V'\), in the leaf otherwise. A further switch starting later in that leaf is forbidden. In both cases the leading contributing monomial has fraction at least \(1-t\).
* If zero has no marks, discard empty words. Nonempty leaf words occur independently with probabilities proportional to \(t^i\), since draws at the hub are independent. If none starts with \(V'\), only internal switches occur, again dominated by one leaf. Otherwise every word ending in \(U\) must have its last \(U\) at its first site since a \(V'\)-first word can follow. Words with internal switches must start with the switching \(U\) and have only \(V'\) thereafter. Thus the three types are a lone \(U\), only \(V'\), and an internal switch. Call their sums of monomials \(a,b,c\). In common units the switch rates are
\[
 c,\qquad ab/(a+b+c).                                                \tag{8.6}
\]
The latter starts in a lone-\(U\) leaf and is distributed proportionally to the weights of that type. Each nonempty contribution puts fraction at least \(1-t\) on one site. If both occur and \(c\) has the leading monomial, the second divided by the first is at most \((t/(1-t))^2\). If \(a\) leads, the second lies between \((1-t)b\) and \(b\). The leading monomials of \(b,c\) differ by at least a factor \(1/t\), and either sum is at most its leading term divided by \(1-t\). Thus the smaller rate divided by the larger is at most \(t/(1-t)^2\). Interchanging \(a,b\) covers a leading \(b\). These estimates give \(1-4t\) in all cases.

For an explicit perturbation let \(n\) now denote the total order, \(D_0=t^{-(N-1)}\), and set
\[
 \delta=\frac{t}{10n^2(n!)^2 D_0^{2n}},\qquad P=(1-\delta)P_0+\delta P_{\rm unif}. \tag{8.7}
\]
If a success law for \(P\) vanishes off \(S\), so does that for \(P_0\), by inclusion of all finite paths. Here is a uniform continuity estimate even for rare electrodes. Put \(T=V(D)\setminus(U\cup V')\). Up to common normalization the successful weights on \(U\) are the products of the principal cofactor at \(x\) of \(I-P\) and
\[
 \det\begin{pmatrix}P_{x,V'}\mathbf1&P_{x,T}\\
                     -P_{T,V'}\mathbf1&I-P_{T,T}\end{pmatrix}.       \tag{8.8}
\]
Indeed the cofactors are proportional to the stationary row by the adjugate identity and the one-dimensional kernel. They are positive since the killed matrices have geometric tails as in §5, so the determinant of identity minus their multiple stays nonzero from multiplier zero to one. First-step conditioning gives the success probability as the Schur complement in (8.8). This also handles empty \(T\).

At \(P_0\) the sum of these nonnegative products is at least \(D_0^{-2n}\) by the common denominator and existence of a success path. Each determinant is bounded by \(n!\) and changes by at most \(n n!\delta\) by telescoping permutation products, including entries aggregated into \(V'\). The vector changes in \(\ell^1\) by at most \(2n^2(n!)^2\delta\). Normalization changes the distance bound by at most twice the reciprocal of the original sum by the triangle inequality. Thus the normalized law moves by less than \(t\). Each eligible law puts at least \(1-5t\) on one site. Fewer than \(N\) such laws leave some old site unchosen, with mixture mass at most \(5t<1/(gB)\), contradicting (8.2). Positive mixture weights cannot use a law charging the rings. The singleton construction on \(S\) attains \(N\). \(\square\)

### 8.5. Martin characters and harmonic measure

**Uniform launches, even with unbounded heights.** In [63, §9] give each positive launch mark the same probability, one mark per active vertex, and an arbitrary positive integral height \(k_x\). The descending character \(r\in(0,1)\) weights it by \([k_x]_r=1+r+\cdots+r^{k_x-1}\). The polynomial test there is exactly feasibility of the normalized weights since expanding the powers counts each vertex in the layers \(0,\ldots,k_x-1\). No such weights work on either family, even if the character is free. This strengthens the obstruction from a bounded height ratio.

Indeed (8.2) forces three heights \(a>b>c\) with
\[
 [a]_r=L[b]_r,\qquad [b]_r=L[c]_r.                                 \tag{8.9}
\]
Since the average of the first \(a\) powers is strictly smaller than that of the first \(b\), we have \(a>Lb\). The first equation makes \(r\) a root of a monic integer polynomial. Every root \(z\) of its monic minimal polynomial over the rationals satisfies both equations, by polynomial division. If \(|z|>1\), then
\[
 |z|^{a-b}\le L+(L-1)|z|^{-b}<2L,\qquad
 |z|^b<(2L)^{1/(L-1)}<2 .
\]
The last inequality follows from \(2L<2^{L-1}\) for \(L\ge9\) by induction. Hence for all roots, including those with modulus at most one,
\[
 |1-z^c|=|1-z^b|/L<3/L<1 .
\]
The product of \(1-z^c\) over these roots is a nonzero integer, a contradiction. For completeness the minimal polynomial has integer coefficients since clearing denominators gives primitive factors of a monic integer polynomial, and the product of primitive integer polynomials is primitive by reduction modulo every prime. Their leading coefficients must therefore be units. The product is the determinant of identity minus the \(c\)-th power of the integer companion matrix, and is nonzero since a common root with \(X^c-1\) would force \(r^c=1\) by irreducibility. This proves the obstruction without any height cap.

Allowing arbitrary launch probabilities defeats that comparison. In the polynomial test assign unit heights, positive probabilities proportional to (8.2) with total \(a\in(0,1/2)\), and negative probability \(ar\). The character equation and positive drift then hold and the weights recover (8.2). This statement concerns the free probability test, without requiring a particular physical realization of the launches.

**Harmonic partitions.** In [63, §10] part masses must form a feasible law. Indeed at target \(y\) the incoming images are disjoint off its part and have masses at least \(q\) times the respective origin masses. Summing gives the column bound. Thus the specific interval placement of §10.2, which permits at most one old predecessor at each extra target, cannot apply even after relabeling. Its positive parts would have to be exactly \(S\), whereas \(z(x,1)\) has two old predecessors. This is a statement about the prescribed hypothesis. There is a stronger arithmetic separation for the following entire class of boundary tests.

Fix **any** bound \(b\ge g\) on the valences of uniform reduced-word end spaces. Allow any finite product, arbitrarily deep cylinders, and arbitrary clopen parts and valid image maps. In both families take the infinite subfamily \(s=1+q b!j,\ j\ge1\). A depth-\(k\) cylinder at valence \(d\le b\) has mass \(1/[d(d-1)^{k-1}]\) for \(k\ge1\), by uniform initial choice and then uniform choice excluding the previous letter. These are also the harmonic probabilities of isotropic escape on the regular tree. To see this for \(d\ge3\), the distance chain away from zero has down probability \(1/d\). The chance of hitting zero before level \(m\) from \(i\) is \(((d-1)^{-i}-(d-1)^{-m})/(1-(d-1)^{-m})\) by the two-boundary recurrence, whose unique solution follows by the maximum principle. Letting \(m\) increase gives return probability \(1/(d-1)<1\) from one. Each vertex is thus visited finitely often almost surely by restarting after visits, giving a limiting end whose cylinder probabilities follow by rooted symmetry. Clopen parts are finite unions of cylinders by compactness, also seen by recursively choosing a prefix with no finite subcover if one existed. Refinement to a common depth shows that their reduced denominators have no prime divisor greater than \(b\). But \(s>1\) is coprime to \(b!\), and the required mass \(1/(gs)\) has a larger prime divisor. This excludes the whole class independently of the number of factors. Taking \(b\) unbounded across the sequence gives an unbounded required valence.

For arbitrary measurable parts and arbitrary measurable injections with the stated integrated Jacobian bounds, this denominator obstruction disappears. On a uniform end space of valence at least three, order the letters and then the allowed next letters. Subdivide the unit interval successively into equal subintervals for the allowed letters. Nested intervals shrink to points and cylinder masses equal their lengths, giving a measure-preserving identification modulo countably many endpoints (interval approximation proves preservation on Borel sets). Partition by lengths \(p_x\) for any feasible law. Inside the complement of each target interval place disjoint pieces of lengths \(q p_x\) for its predecessors, using the column inequality, and map each origin there in order at slope \(q\), splitting at a gap if necessary. This realizes the abstract measurable inequalities modulo null sets. Thus an unrestricted comparison of that kind reduces to the game itself. It need not be a prescribed deck action. The strict results above specify which actual restrictions cost information.

| Earlier sufficient test | Failure on \(\mathcal E,\mathcal K\) |
|---|---|
| Uniform dual, positive scaling estimate and uniform geometric mean | Forced zeros and strict exterior scores |
| Kemeny, return variance, one Green difference | Positive stationary mass or insufficiently many negative divergences |
| Capacity with a bounded number of pairs | Exactly \(N\) pairs needed for (8.7) |
| Unit-cost vertex cycle modulus for all finite exponents at least one | Private directed rings |
| Uniform positive Martin marks with any one height per vertex | Two consecutive integer ratios in (8.9) |
| Prescribed one-predecessor tiling, bounded-valence clopen harmonic tests | Double entrances, and the indicated factorial subfamilies |
| Risk at the stated budget, stopping at any finite jump deadline | (8.4) and positive ring survival |


## 9. What an entire cycle experiment can miss

Here rates are one **per arc**. Even with these fixed rates there is blindness at three consecutive cycle lengths. The experiment retains the jump times themselves. We give the full score, a one-current recovery rule and two sharp lower bounds with explicit observation models.

### 9.1. A family with a common reset

Write \(L=q+1,\ r=q-2\). Choose integers \(d\ge1,\ N\ge\max(6,q+1,d+3)\), and let \(h=\lfloor N/3\rfloor\). The vertices and **all** transitions are as follows. Identify \(y_r=x\), including when \(r=0\).

| Vertex | Successors |
|---|---|
| \(x\) | All \(N\) vertices of a set \(B\) |
| \(a\in B\) | One of \(v_1,v_2\) and \(d-1\) distinct vertices of a set \(R\) |
| \(v_1,v_2\) | \(t\) |
| \(t\) | \(y_0,u\) |
| \(u\) and every member of \(R\) | \(y_0\) |
| \(y_i,\ 0\le i<r\) | \(y_{i+1}\) |

Precisely the members of \(H\subset B\) choose \(v_1\), where \(1\le m=|H|\le h\). Fix a distinguished \(a_*\in B\). Partition \(R\) into \(N-1\) blocks of size \(d-1\), one for each other member of \(B\), which uses that block. The distinguished member chooses **any** \(d-1\) sites of \(R\). When \(d=1\) omit \(R\) altogether. There are
\[
 n=N+q+3+(N-1)(d-1)                                                     \tag{9.1}
\]
vertices. Every site is reached from \(x\) and leads back to it. Deleting \(x\) leaves an acyclic graph. Hence every simple cycle is a lap from \(x\) to its first return. The lengths, multiplicities and probabilities per lap are

| Route | Length | Number | Probability |
|---|---:|---:|---:|
| Through \(R\) | \(L\) | \(N(d-1)\) | \((d-1)/d\) |
| Through \(t\) directly to \(y_0\) | \(L+1\) | \(N\) | \(1/(2d)\) |
| Through \(t,u\) | \(L+2\) | \(N\) | \(1/(2d)\) |

This proves freeness. For \(d\ge2\), exactly \(N+2\) vertices have outdegree at least two, whereas at most \(d+3\) have indegree at least two, among \(v_1,v_2,t,y_0\) and the \(d-1\) doubled sites of \(R\). For \(d=1\) the maximum indegree is less than \(N\) and the maximum outdegree equals \(N\). Thus no two realizations at fixed parameters can be opposites.

### 9.2. Identical paths after forgetting the branch labels

**Theorem 9.1.** Fix \(q,d,N\). Collapse \(B\), \(V=\{v_1,v_2\}\) and, when present, \(R\) separately to three observable states, keeping every other site distinct. The entire observed continuous-time path law is common for any common initial observed law, including stationarity. So are the joint scaled cumulant generating functions of total jumps and the separate counts of simple cycles of each length, the stationary exit-rate histogram and the global uncertainty bounds of §5.

**Proof.** On each observed state the rates into each other state are constant across its members. For example each \(B\)-site has rates \(1,d-1\) into \(V,R\). There are no internal jumps. Conditioning on each next exponential holding time and its destination proves the assertion by iteration. The mean duration and the mean jump count per lap are
\[
 \tau=1/N+r+1+2/d,\qquad b=L+3/(2d),\qquad \mathcal A=b/\tau .           \tag{9.2}
\]
Indeed the expected times per lap at \(x,B,V,R,t,u\) are respectively \(1/N,1/d,1/d,1-1/d,1/(2d),1/(2d)\), with one additional unit at each \(y_i\) for \(i<r\). To see the stationary formula directly, put the expected occupation times divided by \(\tau\) at the individual sites. Multiplying by the exit rates gives the expected departure counts divided by \(\tau\), equal to the corresponding arrival counts because a lap closes. This proves stationarity and (9.2). In particular the sharp variance-rate coefficient \(\sum_i\pi_i/r_i\), where \(r_i\) is the exit rate, is
\[
 \frac{N^{-2}+r+1-1/d+d^{-2}+7/(4d)}{\tau}.                            \tag{9.3}
\]
The same histogram gives the finite-time kinetic bounds. Any bound using only the lap durations, lengths and their joint fluctuations also agrees.

More explicitly, use a fugacity \(z>0\) per jump and \(w_j>0\) per simple cycle of length \(L+j\), \(0\le j\le2\). The joint scaled cumulant generating function in their logarithms is the unique \(s>-1\) solving
\[
 1=\frac{N}{N+s}\frac{d}{d+s}(1+s)^{-r}
 \left[
 \frac{(d-1)z^L w_0}{d(1+s)}
 +\frac{z^{L+1} w_1}{d(1+s)(2+s)}
 +\frac{z^{L+2} w_2}{d(1+s)^2(2+s)}
 \right].                                                            \tag{9.4}
\]
Mark the three transitions \(B\to R,t\to y_0,t\to u\) by \(w_0,w_1,w_2\) respectively. Each cycle contains precisely its own mark. If a walk is split by successively erasing simple cycles whenever a vertex repeats, only a simple residual path remains. Its mark counts are bounded by \(n\), so using actual erased cycles instead gives exactly the same scaled limit, even for arbitrary starts. The right side of (9.4) is the expectation of the lap weight times \(e^{-sT}\) by independent exponential holding times, with \(T\) the lap duration. It decreases continuously from infinity to zero. At the solution set the right eigenfunction equal to one at \(x\) and elsewhere to the analogous weighted transform up to hitting \(x\). These finite positive quantities satisfy the tilted eigen-equation by conditioning on the first jump, including at \(x\) by (9.4). Comparing the vector of ones above and below with multiples of this eigenfunction in the positive tilted semigroup proves the claimed growth rate. Thus one may retain nonlinear marks of length, the entire lap transform and the joint count of every length.

Even the stationary-adjoint regularization has the same observed law. In detail, add rate \(\varepsilon\pi_j k_{ji}/\pi_i\) from \(i\) to \(j\), where \(k\) denotes the original rates and \(\pi\) the original stationary law. Stationarity persists by balance, and each exit rate becomes \((1+\varepsilon)r_i\). Each nonsingleton observed state has a single predecessor state, so the reverse rates also give a common observed chain. For singleton states the reverse totals follow from the common stationary fluxes between observed states. The phase path therefore retains even the signs of jumps, since the observed graph is oriented. Every original forward arc carries stationary log flux ratio \(\log(1/\varepsilon)\). The full entropy production rate is \((1-\varepsilon)\mathcal A\log(1/\varepsilon)\) and a forward lap of length \(k\) has affinity \(k\log(1/\varepsilon)\). This matches the corresponding scalar dissipation bounds at every \(0<\varepsilon<1\). The assertion concerns the global bounds and these observations. Arbitrary separately labeled edge tilts would disclose more information. \(\square\)

**The exact finite-time envelope.** Start at stationarity. For each time \(T>0\) the infimum of \(\operatorname{Var}J_c(T)\) at unit mean over *all* directed marks is the same across the family, and so is the infimum over antisymmetric marks for the adjoint regularization with \(0<\varepsilon<1\). More generally this holds for the expectation of any fixed convex loss of the current for which the comparison is finite.

To prove it, write \(K\) for the rates in use and \(C,D\) for observed states. Set \(F_{CD}=\sum_{i\in C,j\in D}\pi_i K_{ij}\). On an observed jump \(C\to D\), the conditional mean mark given the *whole observed path* is
\[
 \bar c_{CD}=F_{CD}^{-1}\sum_{i\in C,j\in D}\pi_i K_{ij}c_{ij}.
                                                                         \tag{9.4a}
\]
Indeed the conditional site law initially in \(C\) is proportional to \(\pi_i\) there. The observed holding time does not change it, since exit rates are constant in the state. The joint site pair at the next specified transition thus has weights proportional to \(\pi_i K_{ij}\). Summing over \(i\in C\) gives a multiple of \(\pi_j\) on \(D\), by constancy of the reverse total back to \(C\). This proves the induction, and subsequent observed data give no further information about the pair since the future observed law depends only on \(D\). In the regularized model the opposite fluxes are in constant ratio on each observed pair, so antisymmetry descends. Consequently the observed current with marks (9.4a) is the conditional expectation of the original current. Conditional Jensen bounds its loss from above by the original loss, with the mean preserved. Conversely every observed mark lifts simply by assigning it to each arc of that transition. The two infima therefore equal the infima on the common observed chain. This proves equality even of the optimal global finite-time envelopes without equating the full labeled covariance matrices.

### 9.3. Exact scores behind the same experiment

**Theorem 9.2.** Define \(f(a)=(1-a)/q\), \(c_i=f^{i+1}(0)\) for \(0\le i\le r\), and \(b_0=f(c_r)\). Then
\[
 \boxed{\quad
 Z_m=\frac1{v_q(D_m)}
   =\sum_{i=0}^r c_i+b_0+\frac2q+
            \left(1-\frac1q\right)\frac{1-b_0/m}{q}.
 \quad}                                                               \tag{9.5}
\]
In particular \(D^+=D_1\) and \(D^-=D_h\) are nonisomorphic and non-opposite with strictly different scores. Any two different indices already separate.

**Proof.** Give the following two unnormalized nonnegative vectors \(w,p\). Entries not specified are zero. Use \(P=(q-1)/(q^2m)\) and \(a_0=f(b_0/m)\).

| Site | \(w\) | \(p\) |
|---|---:|---:|
| \(y_i\), including \(x=y_r\) | \(c_i\) | \(p_x=f(P)\), then \(p_{y_i}=f(p_{y_{i+1}})\) backwards for \(i<r\) |
| \(H\) per site | \(b_0/m\) | \(P\) |
| \(B\setminus H\) per site | \(0\) | \(1/[q(N-m)]\) |
| \(v_1\) | \(a_0\) | \(1/q\) |
| \(v_2\) | \(1/q\) | \(0\) |
| \(t\) | \(f(a_0)\) | \(0\) |
| \(u\) | \(0\) | \(f(p_{y_0})\) |

The recursion stays in \((0,1/q]\). For \(M=I+qA\), the rows of \(Mw\) equal one on the path, at \(B,v_1,u,R\) by the recursions, and exceed one at \(v_2,t\), since \(a_0<1/q\) and \(qc_0=1\). The loads \(M^\top p\) equal one on the path, on \(H\), on both \(v_i\) and at \(t\). Indeed the two incoming contributions at the \(v_i\) are \((q-1)/q,1\), and the predecessor of \(y_0\) with positive price is just \(u\). The load at \(u\) is at most one. On \(B\setminus H\) use \(1/[q(N-m)]\le P\) from \(N-m\ge2m\). At a site of \(R\) there are at most two incoming prices. For \(m\ge2\) their total times \(q\) is at most \(2qP\le1\). For \(m=1\) it is at most \((q-1)/q+1/(N-1)\le1\), since there is only one exceptional row and \(N-1\ge q\).

All positive coordinates pair with equality on the opposite side. Thus \(\sum p=p^\top Mw=\sum w\), giving (9.5) by normalization and summation. As \(b_0>0\), \(Z_m\) strictly increases with \(m\). This proves all claims. \(\square\)

### 9.4. Precisely how much local information suffices?

**One current.** With the family parameters and the named site \(v_1\) known, a single stationary directed edge current suffices. In each lap the probability of traversing \(v_1\to t\) is \(m/(Nd)\), so
\[
 m=Nd\tau\,J_{v_1t}.                                                   \tag{9.6}
\]
For regularized net current divide additionally by \(1-\varepsilon\). The common observations alone cannot distinguish the \(h\) scores. A statistic of this current suffices exactly when injective on its \(h\) possible values. Thus the worst-case number of binary threshold probes of this current is \(\lceil\log_2 h\rceil\) by leaf counting and bisection. Measuring only the stationary affinity on that edge fails even at every regularization level.

**Normalized currents.** If instruments report just one normalized outgoing current vector per queried vertex, the exact worst-case number of adaptive queries is \(N\), even given the entire labeled template except \(H\), with the spare choices fixed. Indeed the vector at \(i\) has entries \(J_{ij}/\sum_kJ_{ik}=A_{ij}/r_i\) before regularization. Only rows of \(B\) reveal membership, one bit each. Answer yes at the first distinct queried member and no at the next \(N-2\) distinct members. Either answer at the final one is possible since \(h\ge2\), and the scores differ. Querying all of \(B\) attains this bound.

**Rowwise coding on arbitrary labeled graphs.** More generally the positive supports of the outgoing stationary one-way currents always suffice on strong graphs, as they give \(A\) and hence the score game. At order (9.1), any scheme encoding normalized outgoing currents independently by row, with a rule depending only on the row label and \(q,d,N\), must distinguish *every* two distinct \(d\)-element supports off that row to recover the score on all labeled realizations. Even providing the decoder with the common observed experiment and the state partition does not change this.

To prove necessity let \(U,W\) be two such supports. Place the row at \(a_*\), label \(v_1\) by an element of \(U\setminus W\) and \(v_2\) by one of \(W\setminus U\). The remaining elements of the two sets fit simultaneously in \(R\), since there are at most \(2(d-1)\). Complete a common labeling and common blocks arbitrarily. Send just one of the other rows to \(v_1\), all the others to \(v_2\). Choosing \(U\) or \(W\) at \(a_*\) gives indices two and one, the same observed path law and identical normalized currents at every other row. Identifying the two supports would identify different scores. This proves the lower bound for every row and every indicated support size. The observation model matters here. A single unnormalized flux in the known family and a separate encoding of each local conditional law solve different recovery problems.

## 10. Reproduction and limits

The [standalone verifier](verify_astra_datg92.py) uses integers and standard-library fractions. It checks logarithmic identities by equalities of arguments with matching rational coefficients, spectra by character sums and walk counts, and positive radical comparisons after clearing powers. It never approximates a transcendental value. The proofs, including the infinite-family arguments, are in §§1–9. The finite checks serve as independent arithmetic and incidence checks on them.

| Topic | Deterministic coverage |
|---|---|
| Models and regulators | \(2\le q\le8\), interval degrees 1 through 4, towers of depths 1 and 2, also depth 3 up to order 27. In total 43 models, with complete signed simple-cycle and erasure-stack enumeration in 20 models of order at most 9. Nonconstant rates test both reverse conventions, the tilted eigenvector and the change of stationary law. |
| Passage and substitution | Two-branch experiments for \(2\le q\le16\), including the unit-arc counterexample. For \(2\le q\le8\) a heterogeneous substitution with a disconnected child tests source balance, logarithmic splitting, forest lifts, activity and stopped series through degree four. |
| The two criteria | At every \(2\le q\le16\), take \(j=1,2\), \(L=g^2+(j-1)q\), and both \(s=1+qj\) and \(s=1+qj(g+j)!\). The two families give 120 checks. They include the power comparison for E, exact variance and stopped compensation for K, explicit rejecting potentials, risk products, and the arithmetic obstructions in §8.5. |
| Incidence and capacity | The large families use exact multiplicities of interval steps, joins and ring positions with the same incidences. For orders at most 100,000 the script additionally builds each ring vertex and its core-neighbor bit sets, totaling 116,250 vertices. For (8.6) it enumerates the 225 assignments with a positive success rate on four leaves including the empty-word option. The perturbation estimate is checked after cancelling the common factorial and denominator powers. |
| Blindness | \(2\le q\le12,\ 1\le d\le5,\ N=\max(6,q+1,d+3)\). Every index \(1\le m\le\lfloor N/3\rfloor\) and every possible overlap size for the changed row are covered, 255 graphs in all. The checks enumerate laps and holding-rate signatures, solve the primal and dual by substitution, test the tilted equation at an exact normalized tilt, and verify observed forward and reverse rates, conditional probabilities and recovery. |

From the project root run

~~~bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg92_directed_stochastic_thermodynamics_ldp_tur_allq/verify_astra_datg92.py
~~~

The measured run used GNU time around that interpreter invocation with the indicated environment. It exited **0** in **2.76 seconds** wall time with **27,508 KiB** peak RSS, zero bytes on standard error, zero warnings and no bytecode files or cache directories in the output folder. The verifier SHA-256 was
~~~text
7d9c81ee68f8fa8c04c543ef560898c8e045ca24e6076b9826bd54af2caa3564
~~~

The cutoff in (7.7) is a chosen comparison budget. Neither test at that budget is necessary for weighted CH, by the opposite row of Theorem 8.2. The tests do not separate from versions of earlier problems already equivalent to row feasibility. The blindness statement fixes the observations, initial regime and clock, and the recovery lower bounds fix the class of instruments. The directed girth hypothesis alone gives neither a finite entropy against literal reversal on a moving stationary component nor a \(1/g\) relative-variance floor for arbitrary returns.

