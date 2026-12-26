# Cycle gases, acyclic arc sets and the weighted directed girth problem

**Directed Algebraic and Topological Graph Theory · Pillar 45**

## Abstract

For every integer \(q\ge2\) we study four partition functions of directed graphs of girth greater than \(q\). Two are signs of the same gas of simple cycles. Its domain of absolute convergence has an exact spectral boundary. We give critical equations for the optimized polymer tests and identify when cancellation extends the positive gas beyond that boundary.

On the circulant with steps \(1,\ldots,d\) and order \(qd+1\), the two cycle gases and acyclic arc sets have a transition at activity of order \(1/d\). We compute the positive gas pressure, the subcritical analytic limits and the limiting distribution of the zeros of the acyclic arc polynomial. The latter is uniform on \(|1+\lambda|=1\). A separate argument produces individual zeros at the positive critical point in rescaled coordinates. Closed out-neighborhood packings have a finite limiting polynomial on this scale.

For weighted Caccetta–Häggkvist we prove that every maximizer of a spectral relaxation is supported on an induced graph in which every pair lies on a common simple directed cycle. This gives a Shearer criterion with equality rigidity. A second criterion uses the sink distribution under acyclic conditioning. Finally we construct **strong prime** graphs on \(3(q+1)\) vertices with identical data in all four models, including the labeled conflict graphs after identification, whose game values are \(1\) and \(1-1/(2(q+1))\).

The two criteria give sufficient conditions for the weighted graph inequality. The unrestricted conjecture remains open. The results below are paper proofs with [exact finite audits](verify_astra_datg45.py).

## 1. Conventions and scope

All digraphs are finite, simple and loopless. Except in elementary identities we assume \(q\)-freeness, meaning that there is no directed cycle of length at most \(q\). This also excludes positive closed walks of those lengths. Write \(g=q+1\), \(A_{ij}=[i\to j]\), \(O(i)\) and \(I(i)\) for successors and predecessors, \(n=|V|\), \(m=|E|\). Put \(T_d=I(qd+1,d)\) on the cyclic group with steps \(1,\ldots,d\), and write \(C_s\) for the directed \(s\)-cycle. Unqualified limits on \(T_d\) fix \(q\) and send \(d\) to infinity. All cells of a lexicographic substitution are nonempty. Its intercell rectangles are complete on base arcs and empty otherwise.

On a nonempty graph write \(M=I+qA\). We use finite minimax in the form
\[
 v_q(D)=\max_{w\in\Delta_V}\min_i(Mw)_i
       =\min_{p\in\Delta_V}\max_j(M^\top p)_j.                         \tag{1}
\]
Here \(\Delta_V\) is the probability simplex and includes its boundary. The weighted graph assertion \(v_q\le1\) gives \(n\ge q\delta^++1\) by uniform input. This is the graph formulation in the question. The repository's [literal declaration](../../../LeanCH/DATG/Core.lean#L318) uses the contrapositive. Its [weighted Lean declaration](../../../LeanCH/DATG/Core.lean#L401) quantifies over soft kernels with trace hypotheses. We make no claim to verify that declaration.

We use [Pillar 8, Proposition 1, (5) and Theorem 3](../astra_datg8_directed_zeta_functions_and_dynamical_entropy_allq/report.md) for the trace, interval and determinant substitution formulas, and [Pillar 14, §8.2](../astra_datg14_graph_cstar_algebras_kms_and_free_prob_allq/report.md) for the unscaled symbol. The comparison points for the CH results are [Pillar 8, §6](../astra_datg8_directed_zeta_functions_and_dynamical_entropy_allq/report.md), [Pillar 34, Theorems 6–8](../astra_datg34_directed_incidence_hopf_algebras_and_chromatic_symmetric_allq/report.md) and [Pillar 37, §§6–7](../astra_datg37_proof_complexity_sos_certification_barriers_allq/report.md). The tests here can require exponentially many subsets. They imply no bounded-denominator or bounded-radius implementation.

For an undirected graph \(H\) let
\[
 P_H(x)=\sum_{S\ {\rm independent}}\prod_{i\in S}x_i,\qquad
 Q_U(p)=P_{H[U]}(-p),\qquad B_i=N_H[i].
\]
An empty product or partition function on the empty graph is one. The two conflict graphs will be \(H_c\) on simple directed cycles, adjacent when they meet at a vertex, and \(H_o\) on roots, adjacent when \(O[i]=\{i\}\cup O(i)\) intersect. We always use this one-step definition for \(I_{\rm out}=P_{H_o}\). A different family of footprints gives a different graph.

## 2. Absolute convergence and the optimized tests

Write \(\mathcal C\) for unrooted simple directed cycles, with different cyclic orders distinguished. The permutation expansion gives
\[
 Z_-(z)=\det(I-zA)=P_{H_c}((-z^{|C|})_C),\qquad
 Z_+(z)=\operatorname{per}(I+zA)=P_{H_c}((z^{|C|})_C).                 \tag{2}
\]
Each nontrivial cycle of a permutation costs one minus sign in the first formula. Every polymer has size at least \(g\).

### Theorem 1. Critical equations and the effect of signs

Use radii \(p_i=b_i r^{s_i}\), \(b_i>0,\ s_i\) positive integers, on any finite conflict graph. Coordinates of zero activity may simply be deleted. For the following three tests define \(R_F\) as the supremum of \(r\) admitting finite positive \(\mu_i\) with \(p_i F_i(\mu)\le\mu_i\).
\[
 \begin{array}{c|c}
 \text{test}&F_i(\mu)\\ \hline
 {\rm KP}&\exp(\sum_{j\in B_i}\mu_j)\\
 {\rm D}&\prod_{j\in B_i}(1+\mu_j)\\
 {\rm FP}&P_{H[B_i]}(\mu)
 \end{array}                                                        \tag{3}
\]
The self term is included throughout. D denotes the Dobrushin **polymer** test. For a connected component, except for D on a singleton and FP on a clique, its threshold is the unique positive critical solution
\[
 \mu_i=b_i r^{s_i}F_i(\mu),\qquad
 \rho\left(\left[\frac{\mu_j\partial_j F_i(\mu)}{F_i(\mu)}\right]_{ij}\right)=1.
                                                                         \tag{4}
\]
In the exceptions solve \(\sum_i b_i r^{s_i}=1\) for the supremum. The endpoint then admits no finite supersolution. Take the minimum over components, with empty minimum infinity. These equations, including the Perron condition, are exact finite determinations of the optimized radii.

The Shearer threshold \(R_S\) is the **first positive root** of \(Q_{V(H)}(p(r))\), with the same infinity convention. For a connected graph with an edge,
\[
 R_{\rm KP}<R_{\rm D}<R_{\rm FP}\le R_S,
\]
with the last equality precisely for a clique. For a singleton \(R_{\rm D}=R_{\rm FP}=R_S\). On \(H_c\) with \(b_C=1,\ s_C=|C|\), both gases have absolute Mayer radius \(R_S=1/\rho(A)\). This is also the Taylor radius of \(\log Z_-\). The Taylor radius of \(\log Z_+\) equals it on a cyclic graph exactly when some strongly connected component of maximal spectral radius admits an angle \(\theta\) with
\[
                    e^{i|C|\theta}=-1\quad\text{for every cycle in that component}.       \tag{5}
\]

**Proof.** The [Shearer–Scott–Sokal theorem](https://arxiv.org/abs/cond-mat/0309352) says that all \(Q_U(p)>0\) are equivalent to zero-freeness in the closed polydisk of radii \(p\), and to guaranteed positive avoidance for events of probabilities bounded by \(p\) with dependency graph \(H\). Its closure is all \(Q_U\ge0\). For the latter observation shrink each radius independently. Multiaffinity expresses each shrunk value as an average of subset values including the empty one with positive probability. On a connected graph at the first boundary with all radii positive, every proper subset has positive value. Indeed, for a minimal zero set \(U\) and an adjacent \(j\) outside,
\[
 Q_{U+j}=Q_U-p_j Q_{U\setminus B_j}<0.
\]
Thus the first boundary is a full zero. Decreasing even one positive coordinate there strictly increases the full value and gives interior membership.

For an ordered list \(\boldsymbol i=(i_1,\ldots,i_k)\) form the graph \(L\) on positions with an edge for equal or conflicting types. Define
\[
 \phi(\boldsymbol i)=\sum_{\substack{F\subseteq E(L)\\ ([k],F)\ {\rm connected}}}(-1)^{|F|},
 \qquad
 \log P_H(x)=\sum_{k\ge1}\frac1{k!}\sum_{\boldsymbol i}
                    \phi(\boldsymbol i)\prod_a x_{i_a}.                  \tag{6}
\]
Expanding the product of \(1-[\text{incompatible}]\) on labeled positions and splitting into components proves the formal identity, including repetitions. The sum is the linear coefficient of the chromatic polynomial of \(L\) by edge inclusion-exclusion. Deletion-contraction, starting from a tree and deleting a nonbridge on any cycle, gives sign \((-1)^{k-1}\) for connected \(L\), and zero for disconnected \(L\). Thus the absolute series is \(-\log P_H(-p)\). It converges up to the first positive zero, excluded, by polydisk nonvanishing and divergence there. For cycle monomials, (2) and Perron–Frobenius give the asserted radius. This argument distinguishes absolute convergence before collecting equal degrees from convergence after collection.

For a connected graph at its first boundary, uniqueness of the boundary phase follows from the deletion ratio. On a proper induced set \(T\), for \(i\in T\),
\[
 \frac{P_T(x)}{P_{T-i}(x)}
    =1+x_i\frac{P_{T\setminus B_i}(x)}{P_{T-i}(x)} .
\]
Here \(P_T\) abbreviates the polynomial of the induced graph. Factoring the reciprocal of the last quotient by adding neighbors one at a time proves by induction that the left modulus is at least \(Q_T/Q_{T-i}>0\). Equality forces the left ratio to be positive real by equality in the triangle bound. At a full zero every such factor in the neighbor product for each \(i\) must attain equality, so \(x_i=-p_i\). Components of \(H_c\) are precisely the collections of cycles in cyclic strong components. Every internal arc lies on a cycle and incident arcs have meeting cycles. This proves (5).

For (3) we use the [Fernández–Procacci theorem and its tree bound](https://arxiv.org/abs/math-ph/0605041). In our conventions a supersolution bounds the absolute rooted series \(p_i\partial_{p_i}[-\log P_H(-p)]\) by \(\mu_i\). This is the only cluster convergence theorem needed. In particular any finite supersolution lies in the interior, since an absolute log series diverges at the first zero. The three functions in (3) are pointwise decreasing down the table.

Here are details that turn the tests into critical equations. Iteration from zero of \(T_i=p_i F_i\) is increasing and bounded exactly when a finite supersolution exists. Its limit is the least fixed point. On a connected graph at \(r\) bounded away from zero all supersolutions have each coordinate bounded below and comparable to each other, since \(\mu_i\ge p_i\mu_j\) on edges in either direction. KP has an upper bound from \(\mu_i\ge p_i e^{\mu_i}\). For D with an edge, or FP with an induced two-edge path, there is a quadratic monomial at one vertex. Comparability then gives a uniform upper bound. Every connected nonclique contains such a path. Compactness gives attainment. The exceptional cases have \(F_i=1+\sum\mu_j\) throughout the component and are immediate by summation.

If any inequality is slack, iteration downward from the supersolution propagates a strict decrease along edges and self terms. After a finite number of steps all inequalities are slack, allowing an increase of \(r\). Thus at the optimum all are equalities. In variables \(x_i=\log\mu_i\), \(\log F_i(e^x)\) is convex and strictly convex in the coordinates of \(B_i\). For FP this follows from the covariance of the exponent vectors, which include zero and every unit vector there. For D and KP it follows termwise. Two different optima would give slack at their midpoint. The Jacobian of \(T\) at a fixed point is diagonally similar to the matrix in (4). A Perron root below one permits a small increase along a positive right eigenvector giving strict feasibility, and a root above one permits a small decrease. At root one the positive left eigenvector in log coordinates, applied to the supporting-plane inequalities for the convex functions, excludes every larger \(r\). This proves (4), including uniqueness. Strict comparison follows by inserting the preceding optimizer in the next test. The product strictly improves on the exponential and dropping the terms containing the center and a neighbor strictly improves on the product. The exceptional endpoint calculation completes the proof. \(\square\)

For prescribed multivariate radii these statements give both the subset test and an exact monotone iteration test, including endpoint conventions. FP and D feasibility are finite polynomial inequalities. For KP one can bracket the critical point by rational strict supersolutions and lower iterations with rational exponential bounds. Above criticality some iterate exceeds the a priori bound from the self term. For exact equality use (4). If \(H\) has symmetries preserving the ray, iteration or convex averaging reduces (4) to one coordinate per orbit.

### A dual formula for the three thresholds

There is an alternative finite entropy optimization. It removes the exponential constraints from KP and supplies witnesses on the upper-bound side of the radius problem. For \(\pi\in\Delta_{V(H)}\) put \(m_j=\pi(B_j)\), \(\bar s=\sum_i\pi_i s_i\) and \(H_2(x)=-x\log x-(1-x)\log(1-x)\). With the continuous zero conventions,
\[
 \begin{aligned}
 -\log R_{\rm KP}
 &=\max_\pi\frac{1+\sum_j\pi_j\log(b_jm_j/\pi_j)}{\bar s},\\
 -\log R_{\rm D}
 &=\max_\pi\frac{\sum_j\pi_j\log b_j+\sum_j m_j H_2(\pi_j/m_j)}{\bar s},\\
 -\log R_{\rm FP}
 &=\max_{\pi,\nu}\frac{\sum_i\pi_i(\log b_i+H(\nu_i))}{\bar s}.
 \end{aligned}                                                            \tag{6a}
\]
In the last line \(\nu_i\) is a law on independent subsets of \(B_i\), \(H\) in the numerator denotes Shannon entropy with natural logarithms, and the constraints are
\(\sum_i\pi_i\Pr_{\nu_i}(j\text{ selected})=\pi_j\) for every \(j\).
These formulas concern a nonempty conflict graph, allowing isolated vertices.

**Proof.** Take logs of (3), multiply by \(\pi_i\), and sum. The part after \(\sum_i\pi_i\log b_i\) in the lower bound for \(-\bar s\log r\) is
\[
                 \sum_i\pi_i\log F_i(\mu)-\sum_j\pi_j\log\mu_j.
\]
For KP minimize each \(m_j\mu_j-\pi_j\log\mu_j\) at \(\mu_j=\pi_j/m_j\), using limits at zero. For D minimize \(m_j\log(1+\mu_j)-\pi_j\log\mu_j\) at \(\mu_j/(1+\mu_j)=\pi_j/m_j\), also allowing the limiting ratio one. For FP use the log-sum inequality with \(\nu_i\) on the independent monomials. The linear terms in \(\log\mu\) cancel by the constraints. This proves the upper bounds on \(r\).

On an attaining component take \(\pi\) to be the normalized left Perron vector in (4), extended by zero. Its eigenvector equations are exactly the stated coordinate minima for KP and D. For FP choose the local Gibbs laws proportional to the monomials at the optimizer. Their inclusion probabilities are the entries of (4), so the equations are exactly the balance constraints and the log-sum bound is tight. In the FP clique exception take \(\pi_i=b_iR_{\rm FP}^{s_i}\) on that component and let every local law select a singleton according to \(\pi\). In the D singleton exception concentrate \(\pi\) there. Choosing a component of least threshold proves (6a). \(\square\)

**An inhomogeneous critical law.** Take a central \(k\)-circle, \(k=g\), and attach one further \(k\)-circle at each vertex, meeting the rest just there. A simple cycle cannot traverse two pieces because it would repeat an attachment vertex. The cycle conflict graph is the star with \(k\) leaves. For
\[
 c=\frac2{k-2},\qquad p_0=\frac{c}{2^k+c},\qquad p_j=\frac1{2+c}\quad(1\le j\le k),
\]
the FP threshold along \(rp\) is exactly \(r=1\). In fact \(\mu=(c,1,\ldots,1)\) solves the fixed-point equation. On vectors constant on the leaves the log Jacobian acts by
\[
 \begin{pmatrix}
 c/(2^k+c)& k2^{k-1}/(2^k+c)\\
 c/(2+c)&1/(2+c)
 \end{pmatrix}.
\]
Its positive Perron eigenvalue is one, since the determinant after subtracting the identity vanishes by \(2(1+c)=kc\) and both diagonal entries are below one. The full positive eigenvector is obtained by repeating the leaf value. The exact Shearer boundary on the same ray solves \((1-rp_1)^k=rp_0\) before the first leaf zero. This example keeps all lengths equal and isolates the contribution of intersections.

**Positive Gibbs influence.** Delete sites of zero fugacity. For \(a_i>0\) the single-site conditional occupation is \(a_i/(1+a_i)\) when every neighbor is empty, zero otherwise. Its sharp matrix of one-site variations is \(K_{ij}=1_{ij\in E(H)}a_i/(1+a_i)\), attained with other sites empty. The ordinary Dobrushin test is \(\max_i\sum_j K_{ij}<1\), and its optimally weighted version is exactly \(\rho(K)<1\). Indeed \(Ku<u\) for some \(u>0\) is equivalent by the geometric series and the weighted sup norm. These are contraction tests, in the sense of [Dobrushin comparison and coupling](https://www.ias.edu/sites/default/files/math/csdm/04-05/dweitz_combinatorial_criteria_for_uniqueness.pdf). On a finite graph the normalized Gibbs law is unique for every finite nonnegative fugacity. There is no finite loss-of-uniqueness threshold. Along \(a_i=b_i r^{s_i}\) the weighted test first fails at the unique root \(\rho(K(r))=1\) on any connected component of adjacency radius greater than one. This follows by strict Perron monotonicity and the limit \(K(\infty)=A_H\) on that component. Components of adjacency radius at most one never fail at finite \(r\).

## 3. Finite evaluation and substitution

### Theorem 2. Four composition rules

Let \(X=G[H_1,\ldots,H_b]\), \(n_i=|H_i|\), \(N=\sum n_i\), and use \(G,H_i\) also for their adjacency matrices. The girth and game composition rules are those of [Pillar 8, §3.2](../astra_datg8_directed_zeta_functions_and_dynamical_entropy_allq/report.md). For \(N>0\) the following data determine the polynomials and hence all univariate cluster coefficients.

1. Put \(d_i=\det(I-zH_i)\), \(c_i=\mathbf1^\top\operatorname{adj}(I-zH_i)\mathbf1\). The signed answer is
\[
     Z_-^X=\det(\operatorname{diag}(d_i)-z\operatorname{diag}(c_i)G).          \tag{7}
\]
This is the cited determinant theorem, valid even at a child zero.

2. Let \(L_i(k)\) be the sum of all permanents of \((n_i-k)\)-row by \((n_i-k)\)-column submatrices of \(I+zH_i\), counting each pair of sets once. Allow the empty minor. Sum over nonnegative integer flows \(f_{ij}\) on base arcs, with equal outgoing and incoming totals \(k_i\le n_i\) at each cell. Then
\[
 Z_+^X=\sum_f z^{\sum_i k_i}
 \frac{\prod_i(k_i!)^2}{\prod_{ij} f_{ij}!}\prod_i L_i(k_i).               \tag{8}
\]

3. For the closed out-neighborhood graph,
\[
 I_{\rm out}^X(x)=P_{H_o(G)}(y),\qquad
 y_i=\begin{cases}
       \sum_{u\in H_i}x_u,&O_G(i)\ne\varnothing,\\
       I_{\rm out}^{H_i}(x)-1,&O_G(i)=\varnothing.
      \end{cases}                                                         \tag{9}
\]

4. Write \(\mathcal D_X(\lambda)=Z_{\rm DAG}(X;\lambda)\), \(w=1+\lambda\). For \(1\le k\le N\) and a weak composition \(\alpha\) of \(n_i\) into \(k\) parts, set
\[
 U_i(\alpha;w)=\sum_{\substack{f:V(H_i)\to[k]\\ |f^{-1}(a)|=\alpha_a}}
                 w^{\#\{u\to v\text{ internal}: f(u)<f(v)\}}.
\]
Then
\[
 \mathcal D_X(w-1)=\sum_{k=1}^N(-1)^{N-k}\!
 \sum_{\substack{\alpha_1,\ldots,\alpha_b\\\sum_i\alpha_{ia}>0\ \forall a}}
    w^{\sum_{i\to j}\sum_{a<c}\alpha_{ia}\alpha_{jc}}\prod_i U_i(\alpha_i;w).     \tag{10}
\]
If \(M_D=\deg \mathcal D_D\) denotes the maximum number of forward arcs in a total order, then
\[
 M_X=\sum_i M_{H_i}+\max_{\pi}\sum_{\substack{i\to j\\\pi(i)<\pi(j)}}n_i n_j.  \tag{11}
\]

**Proof.** To obtain (8), choose the internal partial bijections. There remain \(k_i\) sources and \(k_i\) targets in cell \(i\). Distribute the sources among destination cells in \(\prod_i k_i!/\prod f_{ij}!\) ways, and match incoming sources to the available targets in \(\prod_i k_i!\) ways. In (9) any two roots of a nonsink cell share a whole successor cell. Different cells conflict completely exactly when the base closed neighborhoods meet, since an internal closed set is nonempty. This also handles sinks.

For an induced set \(S\) on any graph let \(L_S(w)=\mathcal D_{D[S]}(w-1)\). Inclusion-exclusion on nonempty sets of sources of an acyclic subgraph gives
\[
 L_\varnothing=1,\qquad
 L_S=\sum_{\varnothing\ne R\subseteq S}(-1)^{|R|-1}
      w^{|E(R,S\setminus R)|} L_{S\setminus R}.                            \tag{12}
\]
All incoming arcs into \(R\) are absent and departures are free. Iteration sums over ordered partitions \(\pi\) with weight \((-1)^{n-|\pi|}w^{f(\pi)}\), where \(f\) counts strictly forward arcs. Sorting by cell profiles yields (10). This is also an ordered-color specialization of the [Awan–Bernardi directed Tutte polynomial](https://arxiv.org/abs/1610.01839). Any acyclic edge set has a topological order. Conversely all forward arcs can be kept. For (11) choose one independent uniform representative per cell of an arbitrary interleaved order. The expected weighted forward score on the representatives equals the number of forward cross arcs. Concatenating optimal internal orders attains the upper bound. \(\square\)

**Actual cycles and interval coefficients.** On \(T_d\) take words \(a_1,\ldots,a_\ell\in[1,d]\) of sum divisible by \(n\), with the partial sums at times \(0,\ldots,\ell-1\) distinct modulo \(n\). Translate the partial sums and retain the unique rooting at the least vertex. This lists the conflict graph with no multiplicities lost. Equivalently the number of cycles of length \(\ell\) is \(n/\ell\) times the number of these words before translation. For a substitution one can generate mixed cycles by a rooted closed base walk with each visit decorated by a simple path (a single vertex is allowed) in the visited cell, disjoint across visits there. Quotient by rotations of the visit list. Cutting at every crossing recovers precisely this representation. Add the internal cycles separately. These lists with (3)–(6) give finite exact multivariate thresholds and Ursell functions even when a base vertex occurs repeatedly.

In particular the KP and FP equations on \(T_d\) can be compressed as follows. Index the translation orbits of the cycles just listed by \(a\), pick \(C_a\), and let \(m_{ab}\) count members of orbit \(b\) meeting \(C_a\). Include \(C_a\) itself. Form
\[
 F_a^{\rm KP}=\exp\Big(\sum_b m_{ab}u_b\Big),\qquad
 F_a^{\rm FP}=\sum_{\mathcal S}\prod_{C\in\mathcal S}u_{[C]},                \tag{13}
\]
where the sum uses disjoint subfamilies of cycles each meeting \(C_a\). For D take \(\prod_b(1+u_b)^{m_{ab}}\). Use (4) on these functions with \(s_a=|C_a|,\ b_a=1\). The positive Perron vector is orbit constant by uniqueness and symmetry. The graph is connected. If \(n<2g\) it is a clique. For \(d\ge3\) the even and odd alternating steps around the circle can be chosen as two disjoint cycles by taking the even and odd labels separately in cyclic order. Closing gaps are at most three. Thus FP is then strictly below \(1/d\). In the clique case, with \(B(r)=\sum_C r^{|C|}\), KP solves \(B(r)=e^{-1}\) by maximizing \(x e^{-x}\), and FP solves \(B(r)=1\). In particular for \(d=1\) the radii are \(e^{-1/g}\) and \(1\). The implicit critical system for larger \(d\) avoids imposing a single size penalty on inequivalent cycles.

For \(\sigma=\pm1\) let \(c_j^\sigma=[z^j]Z_\sigma\). Write \(l_m^\sigma=[z^m]\log Z_\sigma\). Its exact order \(m\) coefficient is (6) with \(\sum |C_i|=m\), multiplied termwise by \(\sigma^k\). An alternative useful after (7)–(8) is
\[
 l_m^\sigma=c_m^\sigma-\frac1m\sum_{j=1}^{m-1}j l_j^\sigma c_{m-j}^\sigma.
                                                                             \tag{14}
\]
It follows by differentiation. For the signed gas on \(T_d\), [Pillar 8, (5)](../astra_datg8_directed_zeta_functions_and_dynamical_entropy_allq/report.md) gives
\[
 l_m^-=-\frac{n}{m}\sum_{h\ge1}[X^{hn}](X+\cdots+X^d)^m,\qquad
 l_g^\pm=\pm\frac n g\binom{q+d-1}{q}.                                       \tag{15}
\]
For the positive gas one may also use \(c_j^+=\sum_{|S|=j}\operatorname{per}A[S]\). No signed trace substitution in (15) accounts for all intersecting clusters in the positive gas.

**Exact disks and sectors.** For a polynomial \(P(0)=1\) of degree \(a>0\), let \(L\) be the companion matrix of \(x^aP(1/x)\). The maximal open disk about zero and the maximal symmetric open sector about the positive ray (half-angle in \([0,\pi]\)) have parameters
\[
 R(P)=\sqrt{\min\{t>0:\det(I-t L\otimes L)=0\}},\qquad
 \Theta(P)=\arccos\max_{P(x+iy)=0}\frac{x}{\sqrt{x^2+y^2}} .                \tag{16}
\]
Use real \(x,y\), and real coefficients. For a constant take infinite radius and half-angle \(\pi\). Indeed every reciprocal root pairs with its conjugate, and every product is bounded by the square of the largest modulus. The angular formula is a finite real-algebraic computation of its cosine. For example isolate the largest \(c\in[-1,1]\) admitting \(\Re P=\Im P=0,\ x=cu,\ u^2=x^2+y^2,\ u>0\) by real quantifier elimination. A positive real zero gives angle zero. Equations (7)–(13), (16) specify exact, possibly expensive answers for all finite substitutions and intervals. For the DAG disk use the first positive root in (16) after (12) and \(w=1+\lambda\). There is also a simple guaranteed DAG sector \(|\arg\lambda|<\pi/M_D\) for \(M_D>0\), by rotating all terms into an open half-plane. For \(C_g\), \(\mathcal D_{C_g}=(1+\lambda)^g-\lambda^g\) has zeros \(1/(\zeta-1)\) for \(\zeta^g=1,\ \zeta\ne1\), giving \(R=[2\sin(\pi\lfloor g/2\rfloor/g)]^{-1}\) and \(\Theta=\pi/2+\pi/g\).

## 4. Packing and dependency

### Theorem 3. Packing radii and the interval limit

The graph \(H_o(T_d)\) is the \(d\)-th power of the undirected \(n\)-cycle. Its uniform polynomial and limit are
\[
 J_d(x)=1+\sum_{1\le k\le n/(d+1)}
       \frac n{n-dk}\binom{n-dk}{k}x^k,\qquad
 J_d(t/d)\ \longrightarrow\
 J_\infty(t)=1+\sum_{k=1}^{q-1}\frac{q(q-k)^{k-1}}{k!}t^k .                \tag{17}
\]
Every zero is negative real. The uniform Shearer threshold is the least positive zero of \(J_d(-r)\). The half-angle is \(\pi\). The rescaled zeros converge with multiplicities to those of \(J_\infty\). For \(a=2d+1\) and \(b=\sum_{i,j=1}^d[d<i+j<n-d]\), the uniform thresholds are
\[
 R_{\rm KP}=\frac1{ea},\qquad R_{\rm D}=\frac{(a-1)^{a-1}}{a^a},\qquad
 R_{\rm FP}=\frac1{a+2\sqrt b},\qquad R_{\rm influence}=\frac1{2d-1}.      \tag{18}
\]
For arbitrary nonnegative radii on this interval an explicit multivariate Shearer test is
\[
 \operatorname{tr}\prod_{i=0}^{n-1} T(-p_i[ i\in U])>0
                       \quad\text{for each }U\subseteq V,                  \tag{19}
\]
where \(T(x)\) has indices \(0,\ldots,d\), entries \(T_{00}=1,\ T_{0d}=x,\ T_{j,j-1}=1\) for \(j>0\), and zeros elsewhere.

**Proof.** Two forward intervals of length \(d+1\) intersect exactly at cyclic distances at most \(d\). A marked packing of size \(k\) is a starting vertex and \(k\) gaps summing to \(n\), each at least \(d+1\). Divide by \(k\) for the mark. The two sides of a root in its neighborhood are cliques, so the graph is claw-free. Apply [Chudnovsky–Seymour](https://www.ias.edu/sites/default/files/math/csdm/03-04/mchudnovsky_the_roots_of_the_stable_set.pdf) and positivity. The coefficients at fixed \(k\) give (17), with eventual degree \(q-1\) and nonzero limiting leading term. Continuity of the root multiset proves the assertion. The transfer state counts remaining forbidden positions. Every nonempty cyclic packing fixes its states uniquely and the empty one uses state zero. This proves (19).

By transitivity the witness in (3) can be constant. The closed neighborhood polynomials are \(e^{au},(1+u)^a,1+au+bu^2\), respectively. In the last one an independent pair must be on different sides with the stated distance bounds. Maximize \(u/F(u)\), including the limit \(u\to\infty\) when \(b=0\). The influence matrix has constant row sum \(2dx/(1+x)\). This proves (18). \(\square\)

In (9) the exact multivariate Shearer test first requires the internal tests for the sink cells. Then use base radii \(\sum_{v\in H_i}p_v\) on nonsinks and \(1-P_{H_o(H_i)}(-p)\) on sinks. Necessity follows by taking whole cells or deleting them. Sufficiency follows because deleting individual vertices only decreases these radii, by the deletion identity and positivity on subsets. For uniform child size \(s\) over \(T_d\) the packing zeros are exactly those of \(J_d\) divided by \(s\), independent of the internal orientations. KP and FP also combine true twins by summing the radii since their closed neighborhoods are identical and independent sets use at most one twin. D uses the unreduced product in (3). For arbitrary substitutions (9) specifies the graph for \(K\) as well. In a nonsink cell use a clique, in a sink its internal graph, and between neighboring base cells complete joins.

**Two local lemmas.** For events read from independent vertex variables on \(O[i]\), (19) or its general subset version gives the sharp dependency-only guarantee of simultaneous avoidance. The corresponding Shearer law on independent sets has
\[
 \Pr(S=J)=\Big(\prod_{j\in J}p_j\Big)Q_{V\setminus N[J]}(p)
\]
for independent \(J\), zero otherwise. Inclusion-exclusion gives these masses from \(\Pr(J\subseteq S)=\prod_{j\in J}p_j\) for independent \(J\). This works on the closure. Every receiver clique \(\{j\}\cup I(j)\) meets \(S\) at most once. With \(s=\sum p_i>0\), this gives the quantitative packing test
\[
 v_q\le\frac{\max_j\{q\,\Pr(S\cap(\{j\}\cup I(j))\ne\varnothing)-(q-1)p_j\}}s
 \le \frac{q-(q-1)\min p_j}{s}.                                           \tag{20}
\]
The diagonal correction is essential. The conflict graph alone does not identify the receiver cliques with their marked vertices.

For independent arc retentions \(t_e\), the event of retaining \(C\) has probability \(\prod_{e\in C}t_e\). Vertex conflict is a valid, possibly conservative, dependency graph. If \(B_{ij}=t_{ij}A_{ij}\), Shearer membership for all cycles is exactly \(\rho(B)<1\). Scale every arc by \(r\) and use (2) with edge weights and Theorem 1, deleting zero activities. The resulting lower bound for acyclicity is \(\det(I-B)\). Indeed the usual induction on avoided sets bounds successive conditional avoidance factors below by the ratios of the corresponding \(Q\)'s, by discarding neighboring avoidance constraints in the numerator of a conditional bad probability and using independence from all nonneighbors. Multiplication telescopes. Restricting the cycle list gives the corresponding cutoff test. For independent uniform colors from \(k\) colors the monochromatic events have radii \(k^{1-|C|}\) and avoidance gives acyclic color classes. In the retention application the independence bound can be strict because meeting cycles may occur simultaneously. In particular, the sparse conditioning and alteration estimates of [Pillar 33, Theorem 5](../astra_datg33_directed_random_matrix_theory_girko_and_typical_qfree_allq/report.md) concern actual conditional laws. A failed sufficient test does not estimate those laws.

## 5. Limits of the two cycle gases

### Theorem 4. Two scales and the permanent pressure

Put \(S_q(X)=1+X+\cdots+X^{q-1}\). On \(T_d\) the signed zero multiset is
\[
 \{1/d\}\ \uplus\ \{-S_q(\zeta):\zeta^n=1,\ \zeta\ne1\}.                    \tag{21}
\]
Its entire finite accumulation set is \(-S_q(\mathbb T)\), and the probability counting measure tends to the pushforward of normalized arc length. The exact signed radius is \(1/d\). For \(d>1\) the positive Taylor radius is strictly greater. Nevertheless
\[
 d R_{\rm KP},\quad d R_{\rm D},\quad d R_{\rm FP},\quad d R(Z_+)
                \ \longrightarrow\ 1                                                  \tag{22}
\]
for the cycle activities of (2). With \(t\ge0\) the positive pressure is
\[
 \lim_{d\to\infty}\frac1n\log Z_+(t/d)=
 \begin{cases}
 0,&t\le1,\\
 \log t-1+1/t,&t>1 .
 \end{cases}                                                               \tag{23}
\]
In particular complex zeros in the \(t\)-plane approach \(1\).

For the subcritical analytic limit put
\[
 \gamma_k=\int_0^1 e^{2\pi i k x/q}\,dx,\quad
 K_j=\sum_{k\in\mathbb Z}\gamma_k^j\quad(j\ge2),\quad K_1=0,
 \quad
 F(t)=\prod_{k\in\mathbb Z}(1-t\gamma_k)e^{t\gamma_k}.                    \tag{24}
\]
The signed polynomials \(Z_-(t/d)\) converge locally uniformly on the entire plane to \(F\). The positive gas polynomials converge locally uniformly on \(|t|<1\) to \(1/F\). In particular the finite rescaled signed zero limits, counted locally with multiplicities, are exactly \(1/\gamma_k\) for nonzero \(\gamma_k\). The first zero at \(1\) is simple.

**Proof.** Equation (21) is the reciprocal form of [Pillar 14, (28)](../astra_datg14_graph_cstar_algebras_kms_and_free_prob_allq/report.md). The image includes zero, by a nontrivial \(q\)-th root of unity. Density and Riemann sums give both unscaled assertions. For \(d>1\) the integer \(n\) is a sum of \(g\) steps and also of \(g+1\) steps between one and \(d\). Positive partial sums before the last are below \(n\), hence both lengths occur as simple cycles. Their consecutive lengths rule out (5).

For a fixed vertex, at most \(d^{j-1}\) simple \(j\)-cycles contain it, by rooting there and forcing the last step. This also holds at maximum outdegree \(d\). Set \(\mu_C=(r e^\alpha)^{|C|}\). Then
\[
 \sum_{C'\cap C\ne\varnothing}\mu_{C'}
     \le |C|\,\frac{(dr e^\alpha)^g}{d(1-dr e^\alpha)} .
\]
For \(d>1\) choose \(\alpha=1/\sqrt d\), \(dr=(1-\alpha)e^{-\alpha}\). The last fraction is at most \(\alpha\), so KP holds. Theorem 1 supplies the matching upper bound for all three tests.

Index the modes of \(A/d\) by centered residue representatives \(k\), with eigenvalues
\(\gamma_{k,d}=d^{-1}\sum_{j=1}^d e^{2\pi i k j/n}\).
They tend separately to \(\gamma_k\), and the geometric sum and \(\sin(\pi |k|/n)\ge 2|k|/n\) give \(|\gamma_{k,d}|\le\min(1,(q+1)/(2|k|))\) off zero. The squared tail is uniformly summable. Since \(\operatorname{tr} A=0\), the finite product may be regularized as in (24) without changing it. The uniform quadratic tail bound on \((1-z)e^z-1\) proves local uniform convergence. Thus \(K_j=\lim\operatorname{tr}(A/d)^j\), vanishing through \(q\), and
\[
 F(t)=\exp\Big(-\sum_{j\ge1}K_jt^j/j\Big)\quad (|t|<1).
\]
All nonconstant modes have modulus bounded by a common \(\eta_q<1\) in the limit, and for all sufficiently large \(d\) upon enlarging \(\eta_q\). In particular \(K_j=1+O_q(\eta_q^{j-2})\) for \(j\ge2\). The zero statements follow by the product and the argument principle.

For each fixed total length \(j\), nonsimple closed words and tuples involving a shared vertex use at most \(j-1\) distinct vertices, hence give \(O_j(n^{j-1})\) choices. The term of (6) with one polymer in the positive log therefore has limit \(K_j/j\) after scaling, and terms with two or more give zero. Uniform domination follows from the absolute series and \(\operatorname{tr}(A/d)^j\le n/d\) by forcing the last step. This proves the positive analytic limit.

To prove (23) partition the cyclic order into \(B\) consecutive bins of sizes \(s_i\) differing by at most one. Fix \(B>3q\) and then take \(d\) large. Each vertex can move into at most \(R_+=\lceil B/q\rceil+2\) bins, and all arcs into the next \(R_-=\lfloor B/q\rfloor-2\) bins exist. These bounds follow by comparing the lengths of consecutive bins with \(d\), allowing both endpoint bins. A permutation contributing to the permanent has \(y_i\) movers per bin. Choose them, assign each a destination bin and biject the arriving vertices to the moving positions there. Dropping consistency restrictions gives the upper bound
\[
    \prod_i\sum_{y=0}^{s_i}\binom{s_i}{y}y!(tR_+/d)^y .
\]
For the lower bound use \(s=\min s_i\) positions per bin and exactly \(y=R_-\ell\) movers in each. Send \(\ell\) movers to each of the next \(R_-\) bins. This contributes
\[
       \left[\binom{s}{y}\frac{(y!)^2}{(\ell!)^{R_-}}(t/d)^y\right]^B.
\]
For \(t>0\), Stirling's formula with uniform \(O(\log(s+2))\) error in each factorial gives upper and lower limiting bounds equal to the maximum on \(0\le x\le1\) of
\[
       -(1-x)\log(1-x)-x+x\log(tqR_\pm/B),
\]
respectively. There are at most \(s_i+1\) terms in each upper sum, and the lower fractions \(R_-\ell/s\) approximate any \(x\). Let \(B\to\infty\). The maximizer is zero up to one and \(1-1/t\) thereafter. At \(t=0\) the assertion is immediate.

We record the analytic argument used twice here. If a subsequence of the polynomials were zero-free on a disk about \(1\), choose the log real at a positive point below \(1\) inside the disk. Its normalized real part is bounded above locally by \(\log(1+|t|)\), by the product of the absolute row sums. The values at the chosen point are bounded. Borel–Carathéodory and normal families then give a locally convergent subsequence on a smaller disk still crossing \(1\) (one may center it just below \(1\)). The limit vanishes on a real interval below \(1\) and hence identically, contrary to (23) above one. This proves pinching and completes (22). \(\square\)

For a fixed common child \(H\) of order \(s\), (7) factors over the base eigenvalues \(\xi\) as \(\prod_\xi(d_H-zc_H\xi)\). Thus over \(T_d\) the nonconstant factors have the same zeros as \(S_q(\zeta)d_H(z)+zc_H(z)\). After taking a subsequence of the modes, any convergent sequence of their zeros has a limiting factor with \(\zeta\in\mathbb T\). Conversely each isolated zero of a limiting factor attracts zeros by local uniform convergence. No limiting factor is identically zero since \(d_H(0)=1,\ c_H(0)=s\). The constant-mode factor divided by \(d\) tends to \(-zc_H(z)\), giving its extra limits too. In the \(t/d\) window the limit is \(F(st)\) by \(d_H(t/d)^n\to1\) and \(c_H/d_H\to s\). The bin proof gives (23) with \(t\) replaced by \(st\) and normalization by total order, since whole cells may be kept together and internal arcs affect only the endpoint bins. For arbitrary unequal cells (7)–(11) apply without a convergence hypothesis. A sequence of substitutions needs a specified growth regime to have a limiting law.

## 6. The acyclic arc polynomial

### Theorem 5. A circle of zeros and a critical point on a finer scale

For any sequence of strong graphs with \(m/(n\log n)\to\infty\), the probability measure on the zeros of \(\mathcal D_D(\lambda)\), counted with multiplicity, tends weakly to the uniform measure on \(|1+\lambda|=1\). In particular every point of that circle is an accumulation point. On \(T_d\),
\[
 M_{T_d}=nd-\binom{d+1}{2},\qquad
 \mathcal D_{T_d}(w-1)=(-1)^{n-1}+o(1)\quad
       \text{uniformly for }|w|\le\exp(-C_q\log n/d)                       \tag{25}
\]
for sufficiently large \(C_q\). For real \(w>1\), \(M_{T_d}^{-1}\log \mathcal D_{T_d}(w-1)\to\log w\).

For the fine scale define
\[
 \mathcal B_D(p)=(1-p)^m\mathcal D_D(p/(1-p)).
\]
This is a polynomial and for real \(p\in[0,1]\) it is the probability of an acyclic Bernoulli subgraph. On \(T_d\),
\[
 \lim_{d\to\infty}\mathcal B_{T_d}(t/d)=
 \begin{cases}F(t),&0\le t<1,\\0,&t\ge1.\end{cases}                       \tag{26}
\]
For complex \(t\) convergence to \(F\) holds locally uniformly in the disk
\[
                (e^{|t|}-1)\exp(e^{-|t|})<1 .                            \tag{27}
\]
Zeros of \(\mathcal D_{T_d}(t/d)\) approach \(t=1\), so the optimal half-angle tends to zero. Thus, writing \(c_*\) for the unique positive equality point in (27),
\[
 c_*\le\liminf_d dR(\mathcal D_{T_d})\le\limsup_d dR(\mathcal D_{T_d})\le1.                 \tag{28}
\]
The circle assertion describes the bulk. Equations (25) and (28) give additional information about individual zeros. We do not identify the whole exceptional exterior set or assert equality at either bound in (28).

#### Proof of the circle law

In (12) a strong graph has \(f(\pi)>0\) for every ordered partition with more than one part, by the cut after its first part. Thus \(P(w)=\mathcal D_D(w-1)\) has constant coefficient \((-1)^{n-1}\), degree \(M=M_D\ge m/2\) by a random order, and integral leading coefficient at least one. The sum of absolute coefficients is at most \(\sum_{k=1}^n k^n\le n^{n+1}\). Put \(L=(n+1)\log n\) and write its roots \(r_j e^{i\theta_j}\). Jensen's formula on the unit circle, for \(P\) and the reversed polynomial, gives
\[
 \sum_j|\log r_j|\le2L,\qquad
 \int_{\mathbb T}|\log|P||\,dm_{\mathbb T}\le2L.
\]
The second estimate uses the upper bound \(L\) and the nonnegative mean. For \(k\ge1\) the \(k\)-th Fourier coefficient of \(\log|P|\) is
\(-\sum_j e^{-ik\theta_j}\min(r_j,1/r_j)^k/(2k)\), by the log series, with the integrable unit-root case obtained by a radial limit. Removing the radial factors costs at most \(k\sum_j|\log r_j|\). Consequently \(|\sum_j e^{-ik\theta_j}|\le6kL\). Divide by \(M\), approximate continuous angular tests by trigonometric polynomials, and use the radial bound. This proves weak convergence. Arcs between strong components give independent factors \(w\), so disconnected or nonstrong sequences can also have an atom at \(\lambda=-1\). The remaining factors are the strong-component polynomials. In particular the circle law applies to dense strong substitutions satisfying the displayed growth condition.

On \(T_d\) the first \(d\) positions of any order require at least \(d,d-1,\ldots,1\) backward arcs into them. The natural order attains that count. On the positive ray \(w>1\) one order contributes \(w^M\) and a union over orders gives an upper bound \(n!w^M\). This proves the pressure assertion.

For the interior estimate take an ordered partition with largest part \(n-s\), \(s>0\). A prefix nearest size \(n/2\) leaves at least \(s/2\) vertices on each side. For a set \(S\) of size \(a\), subtract the mean from its indicator and apply the nonconstant Fourier norm bound in Theorem 4 to obtain
\[
 |E(S,S^c)|\ge d(1-\eta_q)a(n-a)/n .
\]
Thus \(f(\pi)\ge(1-\eta_q)ds/4\). There are at most \(\binom ns(s+1)^{s+1}\) choices, by marking a largest part and ordering the other vertices with that part treated as one object. The resulting geometric majorant over \(s\ge1\) tends to zero on the disk in (25). This proves the estimate.

#### Proof of the complex disk

We first derive an exact expansion. Let \(\kappa(U)\) count weak components of \((V,U)\), including isolated vertices. Then
\[
 \mathcal B_D(p)=\sum_{\substack{U\subseteq E\\\text{every arc of }U\text{ lies on a cycle of }U}}
              (-1)^{|U|-n+\kappa(U)}p^{|U|}.                              \tag{29}
\]
Indeed in distinct edge variables the coefficient on \(U\) is \((-1)^{|U|}\mathcal D_{(V,U)}(-1)\). Intercomponent arcs give a factor zero, while each strong component contributes its constant term from (12). This proves (29) and avoids any independence assumption for overlapping cycles.

Here are details of a normal convergence bound for (29). Write \(h=|t|>0,\ \beta=1-e^{-h}\). For \(v\) nonisolated vertices \(W\), retain only the requirement of positive in- and outdegrees. Mark one outgoing arc \(i\to f(i)\) at each vertex. Divide by the multiplicity \(\prod_i d_U^+(i)\) by integrating \(\prod_i y_i^{d_U^+(i)-1}\) on the unit cube. Thus marked arcs have weight \(h/d\), extra arcs \(hy_i/d\). Group the latter by head \(j\). If the unrestricted product at that head is \(P_j=\prod_i(1+hy_i/d)\) over allowed extra arcs into \(j\), a missing head \(j\notin{\rm im}\, f\) needs \(P_j-1\le\beta P_j\), since \(P_j\le e^h\). Also \(\prod_j P_j\le\exp(h\sum_i y_i)\). Integrating bounds the contribution of a fixed embedded map by
\[
                   ((e^h-1)/d)^v\,\beta^{v-|{\rm im}\, f|}.
\]
For a labeled map on \([v]\) with \(c(f)\) weak components there are at most \(n^{c(f)}d^{v-c(f)}\) embeddings. Choose roots and expose a spanning tree in each component, using both degree bounds. Divide by \(v!\) for the labels and majorize \(n/d\) by \(q+1\). It remains to sum
\[
 \sum_{v\ge0}\frac{(e^h-1)^v}{v!}
    \sum_{f:[v]\to[v]}(q+1)^{c(f)}\,\beta^{v-|{\rm im}\, f|}.              \tag{30}
\]
Without the component factor, the inner sum divided by \(v!\) equals
\([x^v](e^x-e^{-h})^v\) by the indegree counts, bounded by \(((e^u-e^{-h})/u)^v\) for \(u>0\). This bounds the connected terms as well. The series (30) is the exponential of \(q+1\) times the connected series, by decomposition into labeled components. Taking \(u=e^{-h}\) makes the geometric ratio \((1-u)(e^u-u)/u^2\). It is less than one exactly when \((1-u)e^u<u\), giving (27). The left side there is strictly increasing from zero to infinity. The majorant at any larger admissible radius bounds a compact subdisk.

For fixed \(v\), terms with more than \(v\) arcs vanish in the limit, by \(O_v(n^v)\) choices and the extra inverse power of \(d\). Terms with exactly \(v\) arcs consist of disjoint cycles, with the sign of (2). Hence the coefficient limits are those of \(F\), proving (27). Substituting \(p=\lambda/(1+\lambda)\) transfers compact zero-free subdisks to the \(\lambda=t/d\) scale, since \(F\) has no zero there. This gives the lower bound in (28).

#### Proof of the real transition and pinching

For any fixed length cutoff \(K\), the numbers of retained cycles of lengths \(j\le K\) converge jointly to independent Poisson variables of means \(K_j t^j/j\). Indeed the simple word counts follow from Theorem 4. In any fixed joint factorial moment the disjoint tuples contribute the product of the means up to \(o(1)\). An intersecting tuple of distinct cycles has more arcs than vertices in at least one component, since equality would force a single directed circuit there. Each such pattern therefore costs \(O(1/d)\). This proves convergence by factorial moments, or by applying the two finite Bonferroni bounds to the total count and then increasing the truncation. For \(0\le t<1\) the expected remaining count is at most \((q+1)\sum_{j>K}t^j/j\). For \(t\ge1\) the sum of limiting means diverges as \(K\to\infty\), since \(K_j\to1\). This proves (26).

Pinching needs control on the exponential scale. Fix \(t>1\), choose \(c>1,\ b>0\) with \(c+b<t\), and expose independent rounds with probabilities \(c/d,b/d\). Their union is dominated by the original graph at \(t/d\). With failure probability at most \(\exp(-\Omega_t(d))\), the first round contains a directed simple path with \(\Omega_t(d)\) vertices. To see this, run directed depth-first search, always querying arcs into undiscovered vertices, restarting at a fresh vertex when the stack empties. Stop at \(a=\lfloor\epsilon d\rfloor\) discoveries. If the stack has fewer than \(\delta a\) vertices, at least \((1-\delta)a\) vertices have finished and each has queried at least \(d-a\) arcs. There were at most \(a\) successes. The stream of answers to fresh adaptive queries is independent Bernoulli, extended by unused independent bits if needed. Choose \(\epsilon,\delta>0\) so that \(c(1-\delta)(1-\epsilon)>1\). A binomial lower-tail bound on the first \(\lfloor(1-\delta)a(d-a)\rfloor\) queries proves the assertion.

Partition the circle into \(4q\) consecutive bins as equal as possible. All arcs between each bin and its successor exist for large \(d\). The last and first thirds of the path each have a linear number of vertices in some bin, respectively \(U,V\). In the second round follow successive bins from \(U\) to \(V\), taking one full lap if equal. At an intermediate step a linear reachable set hits each vertex in the next bin independently with probability bounded below by a positive constant. Chernoff's inequality keeps a linear set at each of the boundedly many steps, except with exponentially small probability. On the last step the chance to miss the prescribed linear target set is exponentially small. The rectangles queried are distinct. A return from the last third to the first closes a positive walk even if the new path revisits an old vertex. Hence
\[
                      \mathcal B_{T_d}(t/d)\le e^{-c_{q,t}d}
\]
for some \(c_{q,t}>0\) and all large \(d\). On compact complex \(t\)-sets the triangle bound
\(|\mathcal B_{T_d}(t/d)|\le(|t/d|+|1-t/d|)^{nd}\) is \(\exp(O_q(d))\), with the constant depending on the compact set. Apply the normal-family argument of Theorem 4 to \(d^{-1}\log \mathcal B_{T_d}(t/d)\). It would vanish in the limit below one by (26), contradicting the strictly negative upper bound above one. Thus every fixed disk about one contains a zero for all sufficiently large \(d\). Returning to \(\lambda=p/(1-p)\) proves (28). \(\square\)

For a fixed common child of size \(s\) over \(T_d\) the same argument works with \(d\) replaced by \(sd\) in the activity scale. The maximum degree on each side is at most \(sd+s-1\), the minimum outdegree at least \(sd\), and the bin rectangles are still complete. In fixed trace powers any walk using an internal step contributes \(O_j(d^{j-1})\) choices for \(j\ge2\), since two consecutive labels have the same base vertex. Walks with only crossings lift in \(s^j\) ways. Thus the limiting \(K_j\)'s are unchanged. In (30) use the degree bound \(sd+s-1\) and rescale its argument by \(1+O_s(1/d)\). The interior exclusion in (25) also persists with adjusted constants. For a cut with fractions \(x_i\) of the \(s\) children on its first side, the cross contribution is \(s^2\langle x,A(\mathbf1-x)\rangle\). On writing \(x=\bar x\mathbf1+y\), it is at least \(s^2dn(1-\eta_q)\bar x(1-\bar x)\) by \(\|y\|^2\le n\bar x(1-\bar x)\). The ordered-partition argument applies unchanged.

**Truncation.** For a polynomial with constant coefficient one, degree \(a\) and disk \(R\), expansion of its linear factors gives the [Barvinok interpolation](https://simons.berkeley.edu/sites/default/files/docs/11170/barvinok.pdf) remainder
\[
 \left|\log P(z)-[\log P]_{\le q}(z)\right|
       \le\frac{a(|z|/R)^{q+1}}{(q+1)(1-|z|/R)}\qquad(|z|<R).
\]
If \(b_g\) counts \(g\)-cycles, (2) gives zero for both cycle-log truncations and first omitted coefficients \(\pm b_g\). The DAG log truncation is \(m\sum_{j=1}^q(-1)^{j-1}\lambda^j/j\), with next coefficient \(m(-1)^{g-1}/g-b_g\), by (29). In particular the first \(q\) terms of the normalized log in \(p\) vanish. At the CH evaluation \(Z_-(-q)=\det M\equiv1\bmod q\), yet \(|-q|>R(Z_-)\) whenever \(D\) has a cycle, since then \(\rho(A)\ge1\). The congruence ensures invertibility and says nothing about the accuracy of this truncation there. For an acyclic graph both cycle gases are one.

## 7. Weighted CH from the cycle conflict graph

### Theorem 6. Support of the maximum and a Shearer certificate

For a probability \(w\) with no coordinate one define
\[
 B(w)=A\operatorname{diag}\left(\frac{q w_i}{1-w_i}\right),\qquad
 \mathcal R(D)=\max_{w\in\Delta_V}\rho(B(w)),
\]
assigning value zero at point masses. Call a set \(U\) of at least two vertices **pair-covered** if every two distinct members lie on a common simple directed cycle in \(D[U]\).

* If \(D\) has a cycle, every maximizing support for \(\mathcal R(D)\) is pair-covered.
* In every pair-covered \(U\), take the cycle conflict graph of \(D[U]\) and set
\[
                         h_C=\left(\frac q{|C|-1}\right)^{|C|}.             \tag{31}
\]
If these vectors belong to the **closed** Shearer regions, then \(\mathcal R(D)\le1\) and \(v_q(D)\le1\). It suffices to test the full graph at (31), or to certify the required restrictions by (3). A sunflower refinement is given below.
* Under the stated subset test, the inputs attaining minimum score one are exactly the following. A point mass works at a vertex receiving an arc from every other vertex. Otherwise the law is uniform on an induced \(C_g\) with no outgoing arc to its complement, and every outside vertex has at least two successors on that cycle. For a strong graph of order greater than one, equality holds exactly for \(C_g\).

**Proof of the support assertion.** The transfer matrix is the one used in [Pillar 8, Theorem 9](../astra_datg8_directed_zeta_functions_and_dynamical_entropy_allq/report.md). A cycle product in \(B(w)\) tends to zero at a point mass. If the dominant coordinate is \(1-\epsilon\), a cycle through it has product \(O(\epsilon^{|C|-2})\), and all other cycles cost \(O(\epsilon^{|C|})\). Here the exclusion of digons is used. By (2) every nonleading characteristic coefficient tends to zero, proving continuity of the extended radius and existence of a maximizer. On a cyclic graph its maximum \(R\) is positive. A maximizing support must induce a strong graph. Otherwise renormalize the mass on a cyclic Perron component. All its positive column factors strictly increase, contradicting maximality.

Restrict to that support. Every proper principal minor of \(I-B(w)/R\) is positive, since deleting a vertex strictly decreases the radius of an irreducible nonnegative matrix. Suppose \(i,j\) lie on no common simple cycle there. Keep \(s=w_i+w_j<1\) fixed and put \(f(x)=x/(1-x)\). Along the transfer segment the determinant has the form
\[
 \Delta=D_0-a f(w_i)-b f(w_j)+c f(w_i) f(w_j),
 \qquad a,b>0,\quad c\ge0.                                                  \tag{32}
\]
Indeed a cycle through \(i\) avoiding \(j\) leaves the complementary determinant with \(j\) deleted. Its coefficient after removing \(f(w_i)\) is positive in \(a\). Such a cycle exists by strength. The same holds for \(j\). Terms using both vertices require two disjoint cycles, with positive sign times a proper complementary determinant. All these minors are independent of the two varying coordinates. Now
\[
 (2-s)f(w_i)f(w_j)=s-(1-s)(f(w_i)+f(w_j)).
\]
Consequently \(\Delta\) is strictly concave in \(w_i\) on \([0,s]\). Its endpoint values are nonnegative since the radius on either endpoint is at most \(R\), by maximality. It cannot vanish at the interior maximum of the radius. This contradiction proves the first assertion. In particular the reduction concerns the actual maximum, without assuming CH or an optimizer of the game.

**Proof of the test.** Work on a maximizing support \(U\). The magnitudes of cycle activities in \(\det(I-B(w))\) satisfy
\[
 r_C=\prod_{i\in C}\frac{qw_i}{1-w_i}
     \le \left(\frac q{|C|-1}\right)^{|C|}=h_C .                           \tag{33}
\]
For each \(i\) bound \(1-w_i\) below by \(\sum_{j\in C-i}w_j\) and then use AM–GM. Equality requires \(C\) to contain the whole support and all weights to be equal, since \(|C|\ge3\). If \(R>1\), the activities \(r_C R^{-|C|}\) are strictly below all \(h_C\) and yield a determinant zero, impossible by Theorem 1. If \(R=1\), connectedness of the cycle graph implies \(r=h\) on every cycle. All cycles are spanning, so the support is a bare circle. Indeed any extra arc on a spanning circle creates a shorter cycle. Its radius at uniform mass is \(q/(|U|-1)\), forcing \(|U|=g\).

A strict violation of (1) can be perturbed to a strictly positive one when \(n>1\). The matrix similar to \(B(w)\) obtained by placing the denominators on the rows then has all row sums \(qw(O(i))/(1-w_i)>1\). This contradicts \(\mathcal R\le1\). The same argument restricted to the support of any nonsingleton attaining input gives radius at least one. It therefore maximizes and is uniform on a bare \(C_g\). Alternatively, at such an input let each support vertex independently choose one successor proportionally to \(w\). The events of forming prescribed cycles have probabilities \(\prod_{i\in C}w_i/w(O(i))\le r_C\). Meeting cycles are mutually exclusive and disjoint cycles are independent. The random mapping always contains a cycle, so its avoidance polynomial vanishes exactly. This explains why the boundary of the local lemma is relevant.

For an outside vertex to score at least one requires two successors on the circle since \(q/g<1\). If \(i\) on the circle points outside to \(y\), return lengths force those successors to be among \(i+1,i+2\) in circle order. Indeed \(i\to y\to i+k\) closes in \(2+g-k\) steps for \(1\le k<g\), and \(k=0\) is forbidden. Both heads are thus present. Inserting \(y\) after \(i\) produces a spanning cycle on \(U\cup\{y\}\). This set is pair-covered, but its original \(g\)-cycle has activity one and conflicts with the larger cycle of positive activity. The two-coordinate Shearer polynomial is negative, impossible. Thus the circle is terminal. The singleton case follows directly from (1) and orientation. Conversely the listed laws score at least one everywhere with equality on their supports. Acyclic graphs have zero spectral maximum and admit only the singleton alternative. \(\square\)

### Grouping cycles before the local lemma

There is a second way to address overlapping shortest cycles. Partition the list of cycles into bags. A nonsingleton bag consists of supports \(K\cup P_C\), where \(K\ne\varnothing\) is common and the nonempty petals \(P_C\) are disjoint. A singleton is unrestricted. Make two bags adjacent when their unions meet. In (31) use one activity \(\max_{C\ {\rm in\ bag}}h_C\) per bag. Closed Shearer membership again suffices for \(\mathcal R\le1\). This version can be applied on all of \(D\) or separately on each pair-covered support.

Indeed put \(X=1-w(K)\), \(x_C=w(P_C)\). For a positive product, dilate the weights on \(P_C\) by \(X/x_C\), retain the core and discard all else. Each petal factor increases by at least \(X/x_C\). Applying (33) to the new probability yields
\[
 \sum_{C\ {\rm in\ bag}} r_C
       \le \max_C h_C\sum_C(x_C/X)^{|P_C|}\le\max_C h_C.                    \tag{34}
\]
Zero products can be dropped and the case \(X=0\) is immediate for a nonsingleton input. To justify the extra conflicts between bags, let a vector dominated by the bag bounds be strictly interior on the bag graph. Replace each bag by a clique of true twins with radii summing to its coordinate. The subset test follows by adding radii. Deleting excess edges can only enlarge the Shearer region, by the dependency-graph characterization (fewer edges impose stronger independence requirements). Thus the original graph passes at every strict radial shrink, which suffices for the spectral conclusion. For a single sunflower with several petals and positive weights on its entire union, (34) is strict because the petal denominators strictly decrease on dilation. This construction can certify a region where the raw vector (31) already fails on two coordinates.

### Two families testing the hypotheses

A bouquet of \(k\ge2\) directed \(g\)-cycles meeting at exactly one common vertex fails the raw full-graph test because two activities are one. All its pair-covered sets are individual circles, and it also passes (34). Its game is strictly below one. It is strong, irregular, and nonnormal since two distinct last vertices have a common successor and no common predecessor. It is prime, meaning that no proper set of size at least two is seen uniformly in both directions from outside. In any strong oriented graph a proper nontrivial module has an exterior predecessor and an exterior successor, producing two directed two-step paths with the same ordered endpoints. In the bouquet only the center branches and the next vertices on its different branches are distinct even after two steps.

Here is a separation of the full Shearer test from both a scalar activity sum and KP. Put \(L=4q+1\). At each of \(L\) sites take a directed \((q+2)\)-circle with labels starting at \(0\), and add a fresh parallel path \(0\to a\to b\to3\) beside \(0\to1\to2\to3\). Join the zeros in a directed \(L\)-cycle. A simple cycle visiting more than one site must use only the ring, since a local detour returns to the same zero. The conflict graph consists of \(L\) separate edges and one universal vertex. The graph is strong and prime by the two-step argument, since only zeros branch and the successors of their different children are disjoint. At vertex \(3\) indegree two differs from outdegree one, implying nonnormality.

Local and ring activities are \(h=(q/(q+1))^{q+2}\) and \(b=4^{-L}\). We have \(16/81\le h<e^{-1}<3/8\). The log of \(h\) increases to \(-1\) since its derivative is \(-\log(1+1/q)+(q+2)/(q(q+1))>0\). Bounds on \(e\) here follow from its positive Taylor sum. The worst avoidance polynomial containing the center is \((1-2h)^L-b>0\), and the other subsets are positive too. Yet \(2Lh>1\) and even one local edge fails KP because \(2h>1/e\). This proves strict weighted CH via full Shearer membership, while the two weaker tests on the same activities fail.

## 8. Acyclic conditioning as a source of dual probabilities

### Theorem 7. A feedback-arc condition with strictness

For \(0<t<1\) give each arc an independent Bernoulli bit of mean \(t\), and condition on the retained graph being acyclic. Set
\[
 s_i(t)=(1-t)^{d_i^+} \mathcal B_{D-i}(t)
       =(1-t)^m(1+\lambda)^{d_i^-}\mathcal D_{D-i}(\lambda),
 \qquad \lambda=t/(1-t).                                                  \tag{35}
\]
Then \(s_i/\mathcal B_D(t)\) is the conditional probability that \(i\) is a sink. With \(S=\sum_i s_i\),
\[
 v_q(D)\le \max_j\frac{s_j+q\sum_{i\to j}s_i}{S}.                           \tag{36}
\]
If any one column is strictly below the displayed maximum, the inequality is strict.

Here is a structural sufficient condition using just the leading feedback data. Join a nonempty block \(B\) with a distinguished vertex \(b\) to a directed path
\(u_1\to\cdots\to u_\ell\to b\), where \(\ell\ge q\). The only other arcs outside \(B\) are exits from vertices of \(B\) to \(u_1\). Assume the resulting graph is strong, \(B\) is \(q\)-free, and \(b\) has no internal predecessor. For a graph \(Y\) let \(\tau(Y)\) be its minimum feedback arc set size and \(a(Y)\) the number of minimum feedback arc sets. Define
\[
 e_x=d_D^+(x)-1+\tau(D-x)-\tau(B),\quad x\in B.
\]
If \(|B|>1\) and
\[
        e_x\ge0\ (\forall x\in B),\qquad
        \sum_{x\in B:\ e_x=0}a(D-x)<a(B),                                  \tag{37}
\]
then \(v_q(D)<(q+1)/(\ell+1)\le1\). For \(|B|=1\) the value is \((q+1)/(\ell+1)\), with equality at one exactly for \(\ell=q\).

**Proof.** A sink has all exits absent and can belong to no cycle. Its incoming arcs are free. This gives (35) and normalization gives (36) by (1). For an entropy interpretation, on acyclic arc sets \(\mathcal A(Y)\),
\[
 \log \mathcal D_Y(\lambda)=\max_\nu\{H(\nu)+\mathbb E_\nu |F|\log\lambda\},
 \qquad H(\nu)=-\sum_{F\in\mathcal A(Y)}\nu(F)\log\nu(F).
\]
Subtracting the objective from the left side gives relative entropy against the law proportional to \(\lambda^{|F|}\), proving the identity. Formula (35) uses the deletion free energies and the incoming energy factors. The latter keep track of direction.

The probability in (36) has full support. If equality holds, every row against a maximizing input \(w\) must equal the value \(v>0\), by averaging. Thus \(w=vM^{-1}\mathbf1\). The congruence \(M\equiv I\bmod q\) gives \(\operatorname{adj}(M)\mathbf1\equiv\mathbf1\bmod q\) as in [Pillar 3](../astra_datg3_quiver_path_algebra_nullstellensatz_modq_allq/report.md). Hence no coordinate vanishes. Averaging the column loads against \(w\) forces every column tight. This proves strictness.

Every mixed cycle contains the whole path, so the construction is \(q\)-free. Divide (35) by \((1-t) \mathcal B_B(t)\). Deleting any path vertex leaves exactly the cycles internal to \(B\), so the new weights on the path are one. In \(B\) they are
\[
             z_x(t)=(1-t)^{d_D^+(x)-1}\frac{\mathcal B_{D-x}(t)}{\mathcal B_B(t)} .             \tag{38}
\]
At zero their sum is \(|B|\). As \(t\uparrow1\), \(\mathcal B_Y(t)\sim a(Y)(1-t)^{\tau(Y)}\) by summing over deleted sets. Therefore (37) makes the limiting sum strictly less than one. At some \(0<t<1\) the block weights sum to exactly one. Each receiver has predecessors within the block or a single path predecessor. Its own weight is at most one. Thus the unnormalized loads are at most \(q+1\), with strict inequality at \(b\) because \(z_b<1\). If the maximum is \(q+1\), apply the strictness assertion of (36). Otherwise the result is immediate. The single-vertex block gives a circle, equalized by the uniform law. \(\square\)

**An acyclic block.** If \(B\) is acyclic it suffices that each vertex of full outdegree one can be avoided by some \(b\)-to-\(u_1\) path. Each such deletion leaves a cycle, so all \(e_x\) are positive. The sum in (38) then decreases strictly from \(|B|\) to zero. For vertices of higher degree the power is strictly decreasing, and the remaining probabilities are positive and nonincreasing. For outdegree one the surviving cycle makes the avoidance probability strictly decreasing by coupling with common uniform random variables.

Take \(B\) a directed chain of \(k\ge2\) vertices starting at \(b\), with every vertex exiting to \(u_1\) and \(\ell=q\). The direct exit bypasses all vertices except \(b\), which has outdegree two. The uniform dual strategy has maximum load \((1+qk)/(q+k)>1\) tending to \(q\) for fixed \(q\). This graph is prime. Its reverse, after cyclic relabeling, is a circle with added arcs from \(0\) to an initial interval of successors. In a proposed nontrivial module omitting \(0\), the successor of its largest label is outside and distinguishes that label from every other one. A module containing \(0\) and another label must contain the last vertex, which points only to \(0\), and then all vertices by backward induction. Reversal preserves modules. The indegree and outdegree at \(u_1\) differ. Consecutive chain vertices give length-two alternatives to direct exits, so whenever \(\lceil q/2\rceil\ge2\) the no-short-alternative hypothesis of Pillar 8 fails.

**A cyclic block separating the tests.** Fix \(h\ge g\), \(\ell=q\). Take a directed \(h\)-circle \(W\), a vertex \(b\) pointing to every member of \(W\), and no other internal arcs. Let \(b\) and all of \(W\) except one vertex \(x_0\) exit to \(u_1\). This is strong and \(q\)-free. We have \(\tau(B)=1,\ a(B)=h\). Deleting \(b\) leaves the internal circle. Deleting any \(x\in W\) leaves the direct cycle through \(b\) and the path, and every remaining cycle uses every path arc. Thus \(\tau(D-x)=1\) and only \(x_0\) has \(e_x=0\). The common arcs of all cycles after deleting \(x_0\) are exactly the \(q\) path arcs, since the direct exit can also be bypassed through another vertex of \(W\). Hence \(a(D-x_0)=q<h\), verifying (37).

The graph is prime. In any nontrivial module containing a path vertex the next vertex is forced, since it has that path vertex as unique predecessor. This forces \(b\), and a module containing \(b\) forces the entire path by single successors backwards. Every member of \(W\) must then join it, since \(b\) points to that member and the path vertices do not. Inside \(W\) a directed circle has no proper nontrivial module by the single-successor argument, and \(u_1\) distinguishes \(x_0\) from all other members. The graph is irregular and nonnormal at \(b\).

There is a spanning cycle by entering \(W\) just after some exiting vertex and traversing the entire circle up to that vertex. Thus the full set is pair-covered. The direct \(g\)-cycle of activity one conflicts with the spanning cycle, excluding the raw criterion of Theorem 6. There is no homomorphism to any \(T_e\), \(e\ge1\), since the common predecessor \(b\) would put the whole directed circle in a forward interval of \(e\) vertices, which induces an acyclic graph. Thus [Pillar 34, Theorem 7](../astra_datg34_directed_incidence_hopf_algebras_and_chromatic_symmetric_allq/report.md) cannot certify this family by its one-sheet target evaluation. There are also length-two alternatives \(b\to x\to x^+\) to \(b\to x^+\). The argument uses minimum feedback counts of vertex deletions and applies at every cutoff.

## 9. Simultaneous blindness

### Theorem 8. An equality graph and a strict graph with the same four models

For every \(q\ge2\) there are strong, irregular, nonnormal, prime \(q\)-free graphs \(D,\widehat D\) on \(3g\) vertices with \(10g\) arcs such that
\[
 \begin{split}
 Z_-^D=Z_-^{\widehat D},\qquad Z_+^D=Z_+^{\widehat D},\qquad
 \mathcal D_D=\mathcal D_{\widehat D},\qquad I_{\rm out}^D=I_{\rm out}^{\widehat D},\\
 v_q(D)=1,\qquad v_q(\widehat D)=\frac{q+1/2}{q+1}<1 .
 \end{split}                                                               \tag{39}
\]
The first three identities hold with individual edge variables matched by reversal. The packing identity holds in individual root variables under the identity map. All multivariate cycle Ursell coefficients, dependency tests on both graphs of conflicts, and the univariate zero multisets therefore agree.

**Proof.** Index triples \((c_i,u_i,v_i)\) cyclically modulo \(g\). Inside the triple put \(u_i,v_i\to c_i\). Put every arc from triple \(i\) to triple \(i+1\) except \(c_i\to v_{i+1}\). Take \(\widehat D=D^{op}\). The complete joins from leaves and the steps \(c_i\to u_{i+1}\) give strength. Any cycle advances through a positive multiple of \(g\) triples, so the girth is \(g\). At \(u_i\) the indegree is three and outdegree four. This gives nonnormality and the degrees also vary.

Suppose a module touches at least two triples. For every touched \(i\) it must touch \(i-1\). Otherwise \(u_{i-1}\) sees the entire triple \(i\) and no other touched triple. Hence all triples are touched. An outside leaf sees the next triple and no vertex of the preceding one, impossible. With all leaves included, an outside center sees the next \(u\) and no preceding leaf. Thus the module is the entire graph. Within one triple the preceding center distinguishes the leaves and the remaining leaf distinguishes a center–leaf pair. This proves primality in both orientations.

Reversal bijects simple cycles with their vertex sets and intersections intact. It bijects acyclic edge sets by the same edge map. This is the reversal mechanism of [Pillar 34, Theorem 8](../astra_datg34_directed_incidence_hopf_algebras_and_chromatic_symmetric_allq/report.md), here with a prime construction attaining equality on one side. For \(D\), every closed out-set in triple \(i\) contains \(c_i,c_{i+1}\) and lies in triples \(i,i+1\). For \(\widehat D\) every such set contains both preceding leaves and at least one current leaf, and lies in triples \(i-1,i\). Both conflict graphs are the undirected \(g\)-circle with each vertex replaced by a triangle and adjacent triangles completely joined. In particular their common uniform packing polynomial is
\[
                 \sum_{k=0}^{\lfloor g/2\rfloor}\frac g{g-k}\binom{g-k}k(3x)^k .
\]

On \(D\) put uniform mass on the \(g\) centers for both players. The center rows and columns score one. Leaf rows score \(2q/g\) and leaf columns at most \(q/g\). On \(\widehat D\) put uniform mass on the \(2g\) leaves on both sides. Every leaf row and column scores \((q+1/2)/g\). A center row scores \(2q/g\) and a center column at most \(q/g\). These are matching certificates in (1), proving (39). \(\square\)

The distinction is between recognizing equality and recognizing the truth of the inequality. Both graphs satisfy weighted CH. Even the two full labeled graphs of conflicts forget the roles of tail and receiver in (1). Marking sink probabilities as in (35) restores information absent from unmarked acyclic edge counts.

## 10. Exact checks and remaining questions

The [standalone verifier](verify_astra_datg45.py) uses integers and rational numbers. Its finite ranges are regression tests. No extrapolation in \(q\) enters the proofs.

* It enumerates simple cycles, packs them by vertex deletion, and independently sums signed and unsigned permutations. It computes the connected sums (6) on multisets, and compares logarithms through order 64 by formal powers and trace or derivative recurrences.
* It checks the ordered-partition recursion against arc subsets, including the totally cyclic expansion. It evaluates (7) and (8) on more integer nodes than their degree and compares (9) and (10) with direct computations, including a base with a sink.
* It checks rational brackets for the exponential, product and independence-polynomial bounds, and verifies the balance equations of (6a) on the inhomogeneous stars. For a nonclique it rounds FP iterates downward and proves infeasibility from a quadratic term. A universal cycle \(u\) and disjoint neighbors \(i,j\) force \(\mu_u\le1/(p_up_ip_j)\). Sturm variations count real roots, and Schur recursion on the reciprocal and a Routh array after a disk-to-half-plane transformation check complex disks independently.
* It checks the spectral transfer, cycle-event probabilities, the separation from scalar and KP bounds, and the feedback and deletion witnesses. It closes pairs under outside distinguishers to test primality. Rational simplex pivots recover optimal strategies on representative graphs of §§7–8, checked directly on both sides of (1). On the smallest prime reversal instances it also computes all four polynomials in both orientations.

The finite tests leave some asymptotic and structural questions. The circle law of Theorem 5 permits a vanishing fraction of exterior outliers. The gap in (28) is a complex convergence problem even though the positive transition is known. The pair-covered reduction does not show that every such support satisfies the Shearer hypotheses. The failure on the cyclic block of §8 shows why the raw test cannot give a universal proof. No general CH conclusion follows from equality of partition functions.
