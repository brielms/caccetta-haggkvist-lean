# Coherent successors, joint certificates and the remaining directed girth problem

**Directed Algebraic and Topological Graph Theory · Pillar 60 · Synthesis of 1–50 and 52**

## Abstract

Off-diagonal coherence breaks the proposed entropy threshold at **every** integer cutoff \(q\ge2\). We give a finite real symmetric Hamiltonian with two coordinates at each vertex on a graph satisfying weighted Caccetta–Häggkvist (CH) hereditarily. The proof isolates a four-dimensional compression inequality and corrects its mean surplus by a scalar equalizer. The separation persists on strong prime irregular nonnormal graphs at equality and at strict slack. It rules out the proposed universal inequality for each block dimension at least two. The single-coordinate problem remains.

Two joint sufficient conditions use, respectively, minimum cuts and random acyclic sets on equitable cells, and reverse distance ranks and shortest returns at individual targets. Each has an exact equality criterion and a strong prime separation from both of its constituents. At an induced-minimal weighted failure a proper-shore optimization strictly reduces the previous upper bound on the margin. At a least-order, least-arc failure it imposes positive losses on every nonsingleton proper shore. Stable colors give further restrictions on the denominator and on two-cell quotients.

Several comparisons require care about quantifiers. The unrestricted head-cover and auxiliary quandle tests and the unrestricted whole-cell diagonal test describe the same graph class. The triple-cover estimate by itself is a local integer bound. A joint list containing the stable directed color quotient already determines the score. We give an exact orientation ambiguity theorem for a specified collection of coarser data. The unrestricted weighted and literal conjectures remain open.

## 1. The score and the scope of comparison

Fix \(q\ge2\) and put \(g=q+1\). All digraphs are finite, nonempty and simple. Freeness means no closed directed walk of lengths \(1,\ldots,q\), equivalently no such cycle by shortening a walk. Thus a free digraph is oriented. Use tail-row adjacency \(A\), successors \(O_i\), predecessors \(I_i\), \(C_i=V\setminus\{i\}\), \(J=\mathbf1\mathbf1^\top\) and the probability simplex \(\Delta\). In sections using balls, \(B_j\) excludes the length-zero walk. Write
\[
 M=I+qA,\qquad v=v_q(D)=\max_{w\in\Delta}\min_i(Mw)_i
       =\min_{p\in\Delta}\max_j(M^\top p)_j,\qquad
 \mathcal W:\ v\le1.                                              \tag{1}
\]
For the equality, separate the convex hull of the columns of \(M\) from the open orthant strictly above the first value. The separating normal is nonnegative by unboundedness and normalizes to a row law. The converse follows by pairing. All linear programs with rational data used here have rational optima when feasible and bounded, by elimination or the vertex theorem. In particular \(M\equiv I\bmod q\) implies invertibility and no coordinate of \(M^{-1}\mathbf1\) or \(M^{-\top}\mathbf1\) vanishes, by the same congruence on adjugates. If a primal or dual law is positive at value one, pairing forces the opposite equalizer, which is then positive as well.

A sink proves \(\mathcal W\). The entropy and packing comparisons assume sinklessness. Uniform \(w\) proves \(n\ge q\delta^++1\) from \(\mathcal W\). Section 7 proves equivalence of the universal statements at each fixed cutoff by changing the graph. Throughout, **prime** excludes proper nonsingleton modules, where all members of a module have identical incidence with each exterior vertex in both directions. **Nonnormal** means \(AA^\top\ne A^\top A\). The directed cycle of length \(g\) is prime and normal, since a proper module must fit into one outside predecessor’s singleton exit set and the adjacency is a permutation. For the converse, doubling one vertex of that cycle into independent twins produces a module and unequal incident degrees at its predecessor.

Numbered sources below are the sibling reports indexed by the [leads ledger](../LEADS_LEDGER.md). The table classifies mechanisms and references existing results. In particular it does not treat a representation of the original optimization as an independently sufficient structural hypothesis. Sections 3–8 give the proofs of the new claims.

## 2. Which information supplies a certificate?

### 2.1. A mechanism index for all 51 reports

The links in the first column identify the reports, including those whose main results are obstructions. The numbers refer to the original pillar numbering, with 52 following 50 in this selection. Multiple methods can occur in one report. The last column specifies the operation relevant here.

| Reports | Mathematical data | How they enter the score problem |
|---|---|---|
| [1](../astra_datg1_glmy_path_homology_and_directed_hodge_allq/report.md), [6](../astra_datg6_first_return_cohomology_and_positive_cocycles_allq/report.md), [13](../astra_datg13_directed_persistance_magnitude_homology_and_spectral_sequences_allq/report.md), [16](../astra_datg16_directed_persistent_homology_bifiltrations_allq/report.md), [20](../astra_datg20_directed_homotopy_dspaces_fundamental_cat_allq/report.md), [24](../astra_datg24_directed_discrete_morse_and_nonarchimedean_allq/report.md), [25](../astra_datg25_directed_hypergraphs_tensors_and_higher_spectral_allq/report.md) | Path chains, shortcuts, magnitude, persistence, path categories, critical cells and rooted tensors | A path with disjoint successor rows pays for \(q\) steps. Ordered labels, return regions or marked ranks produce such controls. Forgetting the initial vertex changes what a tensor or homology class can certify. |
| [4](../astra_datg4_beyond_hamidoune_submodular_isoperimetry_allq/report.md), [9](../astra_datg9_directed_sheaves_and_gammoids_allq/report.md), [19](../astra_datg19_polyhedral_tropical_ehrhart_lorentzian_allq/report.md), [22](../astra_datg22_multicover_trace_hypergraphs_and_minimal_rigidity_allq/report.md), [23](../astra_datg23_one_protected_maximum_and_bilateral_coupling_allq/report.md), [30](../astra_datg30_directed_greedoids_arborescences_oriented_matroids_allq/report.md) | Boundary minimizers, gammoids, distance polytopes, trace covers and branching | Head capacities are simultaneous across chosen rows. Integer covers at bounded demand, fractional packing, pooled sets and protection of one maximum have different quantifiers. The one-protected-maximum conjecture of 15 is refuted in 23. |
| [5](../astra_datg5_dowker_nerve_equivariant_topology_allq/report.md), [32](../astra_datg32_derived_directed_sheaves_and_categorified_allq/report.md), [48](../astra_datg48_directed_coloring_dichromatic_sperner_netcoding_allq/report.md) | Common-successor nerves, ordered sheaves, acyclic covers and coding | Circular or Leray hypotheses, a positive cone on a cyclic sequence of sets, or roots with low omission probabilities constrain the possible successors. A bare sheaf or a scalar capacity need not supply the required markings. |
| [2](../astra_datg2_nonnormal_operator_resolvent_lovasz_allq/report.md), [7](../astra_datg7_directed_ricci_curvature_and_magnitude_allq/report.md), [10](../astra_datg10_directed_quantum_walks_and_nonhermitian_topology_allq/report.md), [14](../astra_datg14_graph_cstar_algebras_kms_and_free_prob_allq/report.md), [17](../astra_datg17_quantum_digraphs_noncommutative_allq/report.md), [18](../astra_datg18_directed_expanders_mixing_cutoff_allq/report.md) | Intertwiners, distance inverses, voltage walks, graph algebras, operator spaces and expansion | Symmetry can make a counting bound uniform. Positive passage or translated incoming states yield row laws. The quantum-relation density failure in 17 concerns a different normalization from (1) and (A1). |
| [3](../astra_datg3_quiver_path_algebra_nullstellensatz_modq_allq/report.md), [12](../astra_datg12_tropical_geometry_chip_firing_and_directed_sandpiles_allq/report.md), [15](../astra_datg15_operadic_substitution_and_grand_allq_unification/report.md), [27](../astra_datg27_directed_commutative_algebra_symbolic_powers_allq/report.md), [37](../astra_datg37_proof_complexity_sos_certification_barriers_allq/report.md), [40](../astra_datg40_directed_algebraic_geometry_nullstellensatz_slice_rank_allq/report.md) | Integral equalizers, marked cokernels, substitution, symbolic powers, proof size, polynomial positivity | Retaining the marked vector makes several descriptions exact. For example the enlarged cover ideal in 27 has Waldschmidt constant \(q/v\). Generation bounds can instead be sufficient. Denominator size is a different question from arithmetic bit cost. |
| [8](../astra_datg8_directed_zeta_functions_and_dynamical_entropy_allq/report.md), [11](../astra_datg11_directed_flag_algebras_limits_and_digraphons_allq/report.md), [21](../astra_datg21_channel_entropy_renyi_information_allq/report.md), [26](../astra_datg26_continuum_extremizer_u0_and_variational_allq_strike/report.md), [31](../astra_datg31_directed_stability_supersaturation_flag_limits_allq/report.md), [38](../astra_datg38_continuum_descent_poset_and_bilateral_moser_allq/report.md) | Pressure, limits, free inputs, excess, local extremality and pinned cuts | Some universal reformulations preserve the entire optimization. A fixed average of cut inequalities is a sufficient test. The excess identity concerns an average, while strict failure concerns every row. |
| [28](../astra_datg28_directed_optimal_transport_sinkhorn_schrodinger_allq/report.md), [29](../astra_datg29_directed_markov_semigroups_bakry_emery_mlsi_allq/report.md), [33](../astra_datg33_directed_random_matrix_theory_girko_and_typical_qfree_allq/report.md), [46](../astra_datg46_kippenhahn_numerical_ranges_crouzeix_allq/report.md), [47](../astra_datg47_noncommutative_geometry_connes_spectral_triples_allq/report.md) | Scaling, heat, Hermitized inverses, numerical ranges, one-sided commutators | A candidate dual or exclusion of a cyclic ball gives an upper bound. Spectra without the coordinates of the law generally lose this information. A permutation cover in 33 divides the value by its sheet number. |
| [34](../astra_datg34_directed_incidence_hopf_algebras_and_chromatic_symmetric_allq/report.md), [35](../astra_datg35_directed_model_theory_twin_width_wl_ultraproducts_allq/report.md), [36](../astra_datg36_directed_representation_theory_quivers_king_stability_allq/report.md), [39](../astra_datg39_directed_nonabelian_harmonic_analysis_uncertainty_allq/report.md), [43](../astra_datg43_total_positivity_talaska_immanants_quiver_mutation_allq/report.md) | Reverse geodesics, equitable quotients, truncated quivers, orbit products and mutation | Chains allocate distinct capacity. Color and orbit quotients retain cell counts. Representation type, the two-mask product argument and the mutation tests impose independent structural restrictions. |
| [41](../astra_datg41_directed_potential_theory_kemeny_capacity_modulus_allq/report.md), [42](../astra_datg42_directed_quasimetrics_cut_cones_flow_cut_allq/report.md), [44](../astra_datg44_directed_additive_combinatorics_plunnecke_bsg_gowers_allq/report.md), [45](../astra_datg45_directed_statistical_mechanics_cluster_leeyang_lll_allq/report.md) | Cycle modulus, return flows, sumset growth, overlap and Shearer inequalities | The modulus uses a prescribed extremal occupation measure. Discounted gates bound individual predecessor loads. Overlap controls the size of an induced obstruction. The Shearer test controls a determinant on cyclic supports. |
| [49](../astra_datg49_discrete_convex_analysis_murota_submodular_flows_allq/report.md), [50](../astra_datg50_directed_braids_yang_baxter_quandles_skew_braces_allq/report.md), [52](../astra_datg52_directed_quantum_info_nonlocal_games_npa_allq/report.md) | Submodular delivery, target-dependent group products and rack actions, coherent output states | Integral placements or translated masks encode dual loads. Extra restrictions on the network or representation matter. Compressed exponential traces can fail even where every scalar law passes. |

### 2.2. Quantified predicates and implication arrows

For precision write \(U\) for a stochastic \(P\) with \(qPA\le J-I\), and \(E\) for singleton cells in the movable-diagonal test
\[
       PM+\epsilon(I-P)\le J,\qquad 0<\epsilon\le1 .             \tag{2}
\]
We allow a nonempty closed set of active rows, with \(P\) supported there and all target columns tested. Write \(U_{\rm all}\) when every row is required in \(U\). Write \(F_i\) for version \(i=1,2\) of 38, (27), with some common row probability. Write \(Q_a\) for \(\Gamma_a\ge\log q\). Write \(R\) for the rooted DAG condition of 48 and \(L\) for mass \(q\) at every rooted fractional packing of 22, (2). For \(L\) only centers at forward distance at most \(q-1\), including the root, are allowed. Put \(K\) for the existence of the array of 52, (26), at \(t=q\). Then
\[
 \begin{array}{c}
 R,\ L\ \Longrightarrow\ U_{\rm all}\ \Longrightarrow U
    \ \Longrightarrow K\ \Longrightarrow Q_a\ \Longrightarrow\mathcal W,\\
 U\ \Longrightarrow E\ \Longrightarrow\mathcal W,\qquad
 F_1\ \Longrightarrow F_2\ \Longrightarrow\mathcal W,\qquad
 Q_{a+1}\ \Longrightarrow Q_a .
 \end{array}                                                      \tag{3}
\]
Here the first two sources each imply \(U_{\rm all}\). Detailed strict comparisons follow in §6.

**Proof.** Choose a sink of each rooted DAG. Its exits are all omitted. For \(L\), divide the packing by \(q\), using freeness to miss the root. A finite stochastic matrix admits a stationary probability \(\pi\) by Cesàro averaging. Extend by zero off the active set. In \(U\) put \(\lambda_{hi}=q\pi_hP_{hi}\). Then
\[
 \lambda_{hi}=0\ (h\in O_i),\qquad
 \sum_{i:j\in O_i}\lambda_{hi}\le\pi_h,\qquad
 \sum_h\lambda_{hi}=q\pi_i.                                      \tag{4}
\]
These are precisely \(K\). For each positive coefficient compress \(H[C_h]\) to \(O_i\). Jensen applied to each eigenvector of the smaller compression gives
\(Z_H(O_i)\le\operatorname{tr}(\Pi_{O_i} e^{H[C_h]})\), where \(\Pi\) denotes coordinate projection. Summing with (4) gives \(q\sum_i\pi_i Z_H(O_i)\le\sum_h\pi_h Z_H(C_h)\). This proves \(Q_a\). Conversely testing scalar blocks \((\log w_i)I_a\) and using continuity yields \(\mathcal W\). A strict breach persists on adding an orthogonal coordinate of sufficiently negative constant exponent, proving the dimension arrow. Taking \(\epsilon=1\) gives (2) from \(U\), and stationary averaging gives a dual from (2). Section 4 proves the two cut arrows. \(\square\)

In (4) one can allow column sums **at least** \(q\pi_i\) by trimming. Thus the unrestricted-center, variable-mass version of 22, Theorem 5.1(1), is exactly \(K\), after setting the row at \(h\) equal to \(\lambda_{h\bullet}/\pi_h\) when \(\pi_h>0\) and zero otherwise. The original ball restriction can only shrink it.

The integral triple theorem of 22 is \(\tau_3(r)\ge3q\) for \(q\ge3\), with a different minimum at the endpoint. It excludes a failing fractional cover whose denominator divides three. Indeed clearing that denominator gives an integer triple cover of cost below \(3q\). It does not assert \(L\). At \(q=2\) the minimum in 22 is five. There is no separation by **failure** of the universal triple estimate in its stated range.

### 2.3. Exact equivalences and the limits of a separation request

On each fixed graph there are the following equivalences. The existential quantifier includes every auxiliary choice indicated.
\[
 \begin{aligned}
 \mathcal W
 &\iff \text{15, (21), allowing a whole-graph cell and arbitrary internal law}\\
 &\iff \text{49, (23)–(25), allowing arbitrary grade and networks}\\
 &\iff \text{50, Theorem 7, allowing arbitrary auxiliary quandles and labels}\\
 &\iff r(D)\ge q\qquad\text{(last line for sinkless graphs).}
 \end{aligned}                                                     \tag{5}
\]
For the first line, let \(B_{ij}\) be the maximum load at a target of cell \(j\) under row law \(u_i\) of cell \(i\). Averaging \(PB+\epsilon(I-P)\le J\) over a stationary law proves sufficiency, and one cell with \(P=(1)\) realizes any dual. For 49 let an integral placement \(z\) of mass \(B\) have \(z_j\le u_j\). Covering \(I_j\) by cells whose placement mass is bounded by their price, of total price at most \(\lfloor(B-u_j)/q\rfloor\), gives \(M^\top z\le B\mathbf1\). The joined-network min-cut in 49 ensures this placement. Conversely take \(z=Bp\) by clearing a rational dual, use independent port capacities \(u_j=z_j\) on both sides and use singleton covers. All mass is deliverable. For the cyclic potential version these same capacities admit the cumulative sums of \(z\), since each forward jump pays its entire traversed mass and a backward jump pays zero.

For 50, tracing the transported diagonal loads against the invariant probability gives the dual. For the converse label \(B\) points by a multiset of counts \(z_j\). At target \(j\) make \(q\) disjoint copies of the predecessor points outside its fiber, using the original set first. Cycle corresponding copies by a permutation and fix everything else. To realize every such permutation as a positive crossing, take the disjoint union of the point set and its symmetric group. Let that group act naturally and by conjugation, respectively. Assign each point the identity and each group element itself, writing \(d(a)\) for the assigned permutation. The right translation by \(a\) acts by \(d(a)\). Equivariance gives \(R_{R_ba}=R_bR_aR_b^{-1}\), and each \(R_a\) fixes \(a\). This is a quandle, with the uniform law on the original points invariant. Label the extra points arbitrarily. The \(q\) powers of the chosen permutation prove the trace bound on that support. Finally \(r=\inf_{w>0}\max_i w(C_i)/w(O_i)\) gives the last equivalence by rearrangement and continuity.

In particular no strict graph separation among (5) is possible, even on unrestricted inputs. With a **fixed** labeling on a uniform set the trace and group tests can do no better than its pushed-forward law. For instance any bijective labeling in 50 and the unit grid \(B=n,u=\mathbf1\) in 49 both require \(1+q\Delta^-\le n\). The grid is then sufficient, and so is the unrestricted auxiliary permutation realization of that particular law. A prescribed brace can have additional product restrictions. For 50, Theorem 6, write \(S\) for the translated incoming set, \(T\) for the translated target fiber with the identity adjoined. If \(S^j\cap T=\varnothing\) for \(1\le j\le q\), the sets \(P_j=(\{1\}\cup S)^j\) grow by at least \(|S|\) at each step. Here is the short product argument. For finite \(U,W\) containing 1 with \(U\cap W^{-1}=\{1\}\), maximize the sum of their sizes and then the first size among pairs with the same property and product inside the original product. If \(x\ne1\) belongs to both, the pairs
\[
 (U\cup Ux,W\cap x^{-1}W),\qquad (U\cap Ux^{-1},W\cup xW)
\]
still qualify. In the first pair a new expression \(uxw=1\) forces \(u=xw=1\), forcing \(x^{-1}\in W\), impossible since \(x\in U\). In the second pair one obtains \(x^{-1}\in U\) with \(x\in W\). The sums change by opposite amounts and the first union strictly enlarges \(U\) since \(Ux=U\) would give \(x^{-1}\in U\) and \(x\in W\). This contradicts maximality, leaving disjointness off 1 and hence the size bound \(|UW|\ge|U|+|W|-1\). Apply this with \(P_{j-1}\) and \(\{1\}\cup S\). Counting \(P_q\cup T\) now gives the required load bound.

Across graphs it is essential to state the domain and the quantifiers on auxiliary data. We give a complete table for a specified subcollection in §6 and mark further arrows individually. A complete decision of all arrows in the broader landscape is not obtained. For example, by 22, Theorem 6.1, on strong primes the assertion that one good rooted packing suffices for \(\mathcal W\) is itself equivalent to universal CH. Nor is a list of necessary conditions on one continuum maximizer a list of sufficient conditions on each finite graph.

**The two price formulations.** For clarity, let \(r_1,r_2\) be the maximum amounts deliverable to specified port subsets in the two source networks of 49. Close all other ports. After capping first-side ports by \(u\), write \(X_1,X_2\) for the two sets of integral deliverable vectors and \(h_a(s)=\max_{x\in X_a}s^\top x\). The exact mass available to a head cover is
\[
 \max_{x\in X_1\cap X_2}\mathbf1^\top x
 =\min_{P\sqcup Q\sqcup R=V}\{r_1(P)+u(Q)+r_2(R)\}
 =\min_{s\in\mathbb Z^V}\{h_1(s)+h_2(\mathbf1-s)\}.              \tag{5a}
\]
Indeed join the first ports to the reversed second ports by arcs of capacities \(u_i\). Integral source-sink flow gives precisely common deliveries. A cut pays for ports excluded on the left, ports included on the right and the remaining crossing arcs. Indices charged by both side cuts may be assigned to just one side by monotonicity. Conversely take minimizing side shores for \(P,R\) and pay at most \(u(Q)\) on connecting arcs. This proves the first minimum. With caps absorbed on the first side the same argument gives the minimum of \(h_1(1_P)+h_2(1_{V\setminus P})\). Any integral price gives an upper bound on the mass by testing a common vector in the two maxima. This proves the last equality and shows that a binary price suffices. If delivery exceeds the required grade, discard whole path units. This is why allowing arbitrary networks in (5) and fixing the networks before testing (5a) lead to different comparisons.

## 3. Off-diagonal coherence breaks the threshold

Write \(C_i=V\setminus\{i\}\), and let \(Z_H(S)=\operatorname{tr}\exp(H[S])\), with compression **before** exponentiation and trace zero at the empty set. We use [Pillar 52, Theorem 7](../astra_datg52_directed_quantum_info_nonlocal_games_npa_allq/report.md) in its variational form
\[
 e^{\Gamma_a(D)}=\inf_{H=H^*}\max_i Z_H(C_i)/Z_H(O_i).
 \tag{A1}
\]
Each vertex has \(a\) coordinates and \(D\) is sinkless. The construction below uses only real symmetric matrices.

**Theorem A.** For every \(q\ge2\) there is a strong \(q\)-free graph with \(v_q=1\) and a finite, explicitly specified Hamiltonian of block dimension two for which
\[
                  Z_H(C_i)<qZ_H(O_i)\qquad(i\in V).
 \tag{A2}
\]
The same graph works in every block dimension \(a\ge2\).

For reference, the entropy formulation of (A1) takes states \(R_i\) supported on \(O_i\), then maximizes \(\sum\mu_i(S(Q_i)-S(R_i))\) over probabilities \(\mu\) and states \(Q_i\) on \(C_i\) with \(\sum\mu_i(Q_i-R_i)=0\), finally taking the infimum over the \(R_i\). Here \(S(\rho)=-\operatorname{tr}\rho\log\rho\). For a Hermitian \(K\) the maximum of \(S(\rho)+\operatorname{tr}K\rho\) is \(\log\operatorname{tr} e^K\), by the Gibbs law. Indeed dephasing in a \(K\)-eigenbasis weakly increases entropy by scalar concavity applied to squared eigenvector overlaps, and the scalar formula follows from \(\log t\le t-1\). The infimum of the resulting affine upper bounds on entropy is exact by using \(\log(\rho+\delta I)\) and letting \(\delta\downarrow0\). This proves concavity too. For fixed \(R\) take the hypograph of attainable gain against the mean residual \(\sum\mu_i(Q_i-R_i)\). It is closed by compactness and convex by mixing the subnormalized states. Strictly separating a point above the optimum at zero gives a positive coefficient on height, since zero residual is feasible and the hypograph extends downward. Normalizing that coefficient to one and optimizing rows gives the infimum over Hermitian \(H\) of
\[
 \max_i\{\log Z_H(C_i)-S(R_i)-\operatorname{tr}H R_i\}.
\]
Every such expression bounds the optimum by cancellation, so separation gives equality. Now take both infima together. The Gibbs choices on \(O_i\) optimize every subtracted term simultaneously, proving (A1).

### 3.1. Turning an average into strict inequalities

Suppose \(M=I+qA\) has strictly positive probability equalizers \(Mw=M^\top p=\mathbf1\). Write \(B=M-J\). The determinant of \(M\) is one modulo \(q\), so \(M\) is invertible. For any one-coordinate Hamiltonian \(H_0\), put
\[
 s_i=qZ_{H_0}(O_i)-Z_{H_0}(C_i),\qquad
 \alpha=p^\top s,\qquad
 u=M^{-1}(\alpha\mathbf1-s).
 \tag{A3}
\]
Then \(\mathbf1^\top u=p^\top Mu=0\). Hence \(Bu=\alpha\mathbf1-s\). Take \(t=1+\max_j |u_j|/w_j\), \(z=u+tw>0\). On the second coordinate place the diagonal matrix with entries \(\log z_j\). Its surplus vector is exactly \(Bz\). On the orthogonal sum, regrouped by vertex, every surplus is \(\alpha\). Thus a single strict average suffices. For \(a>2\) place \(\operatorname{diag}(\log w_j)\) on each additional coordinate, contributing zero surplus.

### 3.2. Four coordinates

Use \(c=11/10\), \(k=10000q\), \(b=\sqrt{(k^2-1)/2}\), and set
\[
 K=\begin{pmatrix}
 1&b&b&-12b/(k+1)\\
 b&0&-1&6\\
 b&-1&0&6\\
 -12b/(k+1)&6&6&0
 \end{pmatrix},
 \qquad F(T)=\operatorname{tr}c^{K[T]} .
 \tag{A4}
\]
Concatenated indices denote sets. The spectra on \(24,34\) are each \(\{6,-6\}\), and on \(234\) the spectrum is \(\{1,8,-9\}\). Indeed the antisymmetric difference of 2 and 3 has eigenvalue one, and the remaining two-by-two matrix has diagonal \((-1,0)\) and off-diagonal \(6\sqrt2\). Consequently
\[
 F(24)+F(34)-F(234)-F(4)
 =\frac{1033590273836429}{235794769100000000}>\frac1{250}.
 \tag{A5}
\]
In particular compression partition functions can violate supermodularity.

On \(123\) the symmetric two-by-two matrix has diagonal \((1,-1)\) and off-diagonal \(\sqrt2 b\), with eigenvalues \(k,-k\). Its top vector has coordinates proportional to \((1,b/(k+1),b/(k+1))\). The coupling to 4 is orthogonal both to this vector and to the antisymmetric vector. Its squared length is \(144k/(k+1)\). Thus the full eigenvalues are \(k,1,\rho,-k-\rho\), where
\[
 \rho(k+\rho)=144k/(k+1),\qquad 0<\rho<144/(k+1)<1.
 \tag{A6}
\]
In particular \(\lambda_{\max}(K)=k\) and \(\|K\|<k+1\). The estimate \(c^x\le1+x/10\) on \([0,1]\) follows from convexity. Hence
\[
 F(1234)-F(123)=c^\rho+c^{-k-\rho}-c^{-k}
 <1+\frac{144}{10(k+1)} .
 \tag{A7}
\]
The large eigenvalue cancels from this increment. Combining (A5) and (A7), using \(F(4)=1\), gives
\[
 G:=F(24)+F(34)+(q-2)F(4)-F(234)
       -(q-1)\big(F(1234)-F(123)\big)
 >\frac1{250}-\frac1{600}.
 \tag{A8}
\]

### 3.3. Realizing the calculation on a graph

Set \(d=q2^{k+20}\), \(n=qd+1\). In a directed \((q+1)\)-cycle substitute the interval \(U=I(n,d)\) at one position and leave the remaining vertices \(y_1,\ldots,y_q\) single, in that order after \(U\). The interval uses increments \(1,\ldots,d\) modulo \(n\). All joins along the cycle are complete. Internal positive walks of at most \(q\) steps have increment in \([1,qd]\), and any mixed closed walk projects to a positive closed walk on the cycle after deletion of internal steps. The graph is strong and \(q\)-free. Give every outer position mass \(1/(q+1)\), uniformly distributed in \(U\). This same law gives both \(p\) and \(w\) of (A3), since each internal row and column has degree \(d\) and \(1+qd=n\). Thus \(v_q=1\).

Mark the vertices at residues \(d,2d\) of \(U\) by labels 2 and 3. Label \(y_1\) by 4. The remaining \(m=n-2\) interval vertices form \(R\), represented collectively by label 1. For \(S\subseteq V\), define \(T(S)\) by including each of 2, 3, 4 when present and including 1 only when \(R\subseteq S\). Temporarily use the set function \(F(T(S))\). Its mean surplus multiplied by \(q+1\) is
\[
 \begin{aligned}
 G_d={}&qF(123)+\frac{qd}{n}\big(F(24)+F(34)\big)
                 +q\left(1-\frac{2d}{n}\right)F(4)\\
 &-F(123)-(q-1)F(1234)
 -\frac{(n-2)F(234)+F(134)+F(124)}n .
 \end{aligned}
 \tag{A9}
\]
Indeed only \(y_q\) sees all of \(U\). The predecessor sets of 2 and 3 within the interval are the disjoint ranges \([0,d-1]\) and \([d,2d-1]\), and no internal row sees all of \(R\). Deleting \(y_1\) leaves \(123\), deleting any other outer singleton leaves \(1234\), and deleting in \(U\) gives the last three terms in the numerator. Every \(F(T)\le4\cdot2^k\) by the Rayleigh bound on compressions. Since \(qd/n=1-1/n\),
\[
 G_d\ge G-16\cdot 2^k/n.
 \tag{A10}
\]

It remains to implement the collective label at a finite scale. Put \(N=n+q\), \(\eta=1/(qd)\), and
\[
 L=m(1+(k+1)^2/\eta+8N),\qquad
 H_0=(\log c)\big(WKW^*-L(I-WW^*)\big),
 \tag{A11}
\]
where the isometry \(W\) sends the first basis vector to \(\mathbf1_R/\sqrt m\) and the other three to their marked coordinate vectors. We claim uniformly that
\[
 0\le Z_{H_0}(S)-F(T(S))\le\frac{2}{q^2 2^{20}} .
 \tag{A12}
\]
The lower bound follows by compressing further to the retained effective coordinates and applying scalar Jensen to an eigenbasis of that compression. If \(R\) is fully present or absent, the remaining directions simply have exponent \(-L\) in base \(c\). Otherwise let \(\sigma=|S\cap R|/m\). The normalized constant vector on the retained part has diagonal entry \(\sigma-L(1-\sigma)\le1-L/m\), in the same units. Its coupling to the retained marked coordinates has norm at most \(\|K\|<k+1\). By \(2(k+1)|x|\|v\|\le\eta\|v\|^2+(k+1)^2|x|^2/\eta\), the compressed exponent matrix is bounded above in quadratic form by \(K[T(S)]+\eta I\) on the retained marked coordinates and \(-8N I\) on the rest. All orthogonal contrasts have exponent \(-L\). Ordered eigenvalues respect quadratic-form order by the min-max principle, so the trace excess is at most
\[
 4\cdot2^k(c^\eta-1)+N c^{-8N}
 \le 4\cdot2^k\eta/10+N2^{-N}\le 2/(q^2 2^{20}).
\]
Here \(c^8>2\), \(N^2\le2^N\) for \(N\ge4\) by induction, and \(qd=q^2 2^{k+20}\). This proves (A12).

Combining the estimates,
\[
 (q+1)\alpha\ge G-16\cdot2^k/n-\frac{2(q+1)^2}{q^2 2^{20}}>0,
 \tag{A13}
\]
since the two subtractions total less than \(9/2^{20}\). Applying (A3) proves Theorem A. The large order serves only to make the strict comparison explicit. No numerical optimization or limiting Hamiltonian enters the assertion. In particular this refutes the universal coherent inequality in every block dimension at least two. The case \(a=1\) and the unrestricted weighted conjecture are separate questions.

### 3.4. Why three interacting vertices do not suffice

Say \(D\) satisfies weighted CH hereditarily if every nonempty induced subgraph satisfies it. This holds in Theorem A. For any induced part of the interval, extend a probability on it by zero to the full circle. Start at a positive vertex \(i\) of maximum mass, and if every positive vertex has score greater than the total \(W\), then every positive vertex sees positive mass within \(d\) steps. Starting at \(i\), take the last positive vertex within the next \(d\) steps and iterate \(q\) times. The \(q\) outgoing windows have disjoint positive supports by the choice of last vertex. They all miss \(i\) since \(qd<n\). Their total mass is strictly greater than \(W-w_i\), a contradiction. For an induced subgraph of the substitution, a missing outer position permits using a last occupied position before a gap. Otherwise take a minimum internal score separately in every position, bounded by its own mass. Adding the \(q\)-fold next masses and averaging over the \(q+1\) positions gives the claim.

**Proposition A.** On a hereditarily weighted-CH digraph, any monotone supermodular real set function \(f\) with \(f(\varnothing)=0\) satisfies
\[
                   q f(O_i)\le f(C_i)\quad\text{for some }i .
 \tag{A14}
\]
In particular there is a single probability \(p\) satisfying
\[
         q p(R)+p(T)\le1
 \quad\text{for every nonempty }T\text{ and every }R\times T\subseteq E .
 \tag{A15}
\]

**Proof.** Choose a smallest induced graph with a strict reverse of (A14) in all rows. Split \(f\) into its singleton terms \(f(\{j\})[j\in S]\) and the residue \(f_0\). The residue is supermodular and vanishes on singletons. It is monotone since supermodularity bounds each one-element increment below by its increment from the empty set. On these \(n\) singleton indicator functions and \(f_0\) (omitting a zero residue), minimize \(h(V)\) over all nonnegative combinations \(h\) subject to
\[
       qh(O_i)+h(V)-h(C_i)\ge1\qquad(i\in V).
 \tag{A16}
\]
Scaling \(f\) by the reciprocal of its minimum left side gives cost less than one. All retained generators have positive cost, so a compact sublevel contains an optimum. Choose an optimum with fewest positive coefficients. At most \(n\) are positive, since otherwise a linear dependence among their constraint columns permits a small perturbation in both directions. Optimality forces constant cost along that direction and one can continue to the first vanishing coefficient.

If a singleton term \(j\) is absent, \(h(\{j\})=0\). On deleting \(j\), use \(h'(S)=h(S\cup\{j\})\). This is normalized, monotone and supermodular. Every remaining deletion value is unchanged and every outgoing value weakly increases. The strict reverse inequalities persist, contradicting minimality. A single vertex cannot be a failure. Thus all singleton terms occur and no residue occurs. The strict inequalities for this modular function contradict weighted CH on the chosen induced graph.

For (A15) use finite minimax with columns \(q[i\in R]+[i\in T]\). If no such probability exists, a probability distribution on the columns scores strictly above one in each row. Set \(f(S)=\Pr(T\subseteq S)\). This is normalized monotone supermodular, and \(f(O_i)\ge\Pr(i\in R)\), \(f(C_i)=1-\Pr(i\in T)\), contradicting (A14). \(\square\)

There are two consequences for Hamiltonians.

* If a change of basis within vertices makes all off-diagonal entries real and nonnegative, add a global scalar to make all entries nonnegative. This scales every partition function by the same factor. Expanding the exponential in trace powers expresses the shifted partition function as a nonnegative sum of indicators \([T\subseteq S]\), one for each closed walk's vertex support, with singleton terms at degree zero. Such indicators are supermodular. Thus (A14) applies.
* Suppose the Hamiltonian is an orthogonal sum on subspaces obtained by splitting the vertex spaces, with each summand meeting at most three vertices. A summand on three vertices has a supermodular majorant agreeing on every set of size at least two. To prove this, write its partition functions as \(x_i\) on singletons, \(x_i+x_j+a_{ij}\) on pairs and \(\sum x_i+\sum a_{ij}-e\) on the triple. Each \(a_{ij}\ge0\) by Jensen in a basis adapted to the two singleton compressions. Applying the same argument on the triple to a pair and the remaining vertex bounds \(e\) by the sum of any two of the three \(a\)'s. Moreover each pair trace is bounded by the trace of the full exponential against that pair's projection, by Jensen in a pair eigenbasis. Summing these three inequalities gives \(2e\le\sum a_{ij}\). Choose \(u_i\ge0\) with \(u_i+u_j\le a_{ij}\) and \(\sum u_i\ge e\). If the \(a\)'s satisfy the triangle inequalities, solve all three pair equations with equality, giving nonnegative half-differences \((a_{ij}+a_{ik}-a_{jk})/2\). If one side dominates the other two, set the opposite variable to zero and the others equal to their incident short sides. Put nonnegative coefficients \(x_i+u_i\) on singleton indicators, \(a_{ij}-u_i-u_j\) on pair indicators and \(\sum u_i-e\) on the triple indicator. The resulting sum agrees on all pairs and the triple, and majorizes each singleton. For components meeting one or two vertices the original function is supermodular by the same pair inequality. Adding gives a supermodular majorant on the graph, exact on every \(C_i\), which proves the desired inequality by (A14).

In particular, among hereditarily weighted-CH graphs a breach needs a summand meeting at least four vertices. The construction uses four **effective coordinates**, one of which meets many vertices. It does not claim a four-vertex example.

### 3.5. Prime examples on both sides of equality

**Theorem A′.** In Theorem A one can require primality, irregularity on both sides and nonnormality. With the same requirements there are also examples with \(v_q<1\). All pass the first version of (27) of Pillar 38.

**Proof.** In the core of §3.3 choose \(b_0\in U\). Keep it single or replace it by two independent copies, making complete joins along all its former arcs. Retain the name \(b_0\) on just one designated copy. Adjoin one vertex \(z_0\) with precisely
\[
                 b_0\to z_0,\qquad z_0\to y_1,y_2 .             \tag{A17}
\]
A return through \(z_0\) requires the entrance, one exit and at least \(q-1\) further steps to \(U\). Strength is immediate. The new vertex has degrees one and two, proving nonnormality by the corresponding diagonal entries. The large indegree at \(y_1\) and the large exit set of \(y_q\) give both irregularities.

For primality, \(I(n,d)\) is prime. A shortest cyclic gap between two members of a nonsingleton module is at most \(n/2\). If greater than one, the first point after the first member receives from that member and misses the second as an incoming neighbor. For consecutive members \(i,i+1\), the target \(i+d+1\) is forced in, then \(i+2\) is forced by its reception from \(i+1\) but not \(i+d+1\) (or is already included). Iterate. If a position inside the interval is doubled, a module meeting several interval positions projects to a module and hence meets them all. No copy can be omitted then, by its nonconstant incidence with the other positions. A module of the core meeting multiple outer positions meets them all, since an untouched successor of a touched position would distinguish two members. An omitted vertex would then distinguish the neighboring positions. Thus the only possible proper nonsingleton core modules are \(U\) and the pair of copies. The new vertex distinguishes both, and has nonconstant incidence with the whole core. A module containing \(z_0\) and a core vertex must contain a second core vertex, since each has a core predecessor other than \(b_0\) and that predecessor misses \(z_0\). The pair of copies alone cannot be its core part, as \(y_q\) sends to them and misses \(z_0\). Nor can \(U\) be that part, since \(y_2\) receives from \(z_0\) and misses all of \(U\) as incoming neighbors. This proves primality.

Use the old row law, split equally across copies and zero on \(z_0\). The new column costs at most \(q/((q+1)n)<1\), split columns have decreased diagonal costs, and all other columns still bind. Without splitting the old column law extended by zero gives the new row score \(2q/(q+1)>1\), proving equality. With splitting, equality would force zero column mass on both copies and on \(z_0\), and all core rows would bind. Merging the two zero coordinates now gives a probability solving the old equalizer equations with a zero entry. Invertibility contradicts this.

For the first test of 38, the available payment at \(y\) is the mass of vertices on a common \(g\)-cycle with \(y\), excluding \(y\) and \(I_y\). The required amount is \((q-1)p(I_y)\). Every two different outer positions occur on such a cycle, and any two points with distinct residues in \(U\) do too. Indeed the return distances for offsets \(s,n-s\) are \(\lceil s/d\rceil,\lceil(n-s)/d\rceil\), summing to \(g\). Consequently every unsplit old column has all nonpredecessor mass other than itself available. At a split copy the only further loss is the mass of its sibling. Thus the payment is \(1-1/(gn)-p(I_y)=(q-1)p(I_y)\), using the old diagonal before splitting. At \(z_0\) the cycle through \(y_2,\ldots,y_q,b_0\) supplies \((q-1)/g\), which suffices.

To transfer the Hamiltonian, first increase \(t\) in (A3) until the new row has strictly positive surplus with \(z_0\) carrying no mass. Its surplus grows at rate \(2q/g-1>0\), while all old surpluses stay fixed. In the split model isometrically embed each coordinate at \(b_0\) as the normalized sum on its two copies. Put exponent \(-P\) on their difference space and on the added vertex, leaving the embedded Hamiltonian unchanged. For sets keeping both or neither copy, the remaining extra trace tends to zero as \(P\to\infty\). For a set keeping just one copy, the retained copy has diagonal block \((H_{b_0 b_0}-PI)/2\) and bounded couplings. Its compressed trace converges to that for neither copy. Indeed for any \(\delta>0\) the cross term is bounded by \(\delta\) times the squared norm on the other coordinates plus a fixed multiple of the squared norm on the copy. Apply the quadratic-form argument of (A12), then let \(\delta\downarrow0\). The lower bound is compression to the other coordinates. Thus all old deletion and successor traces converge to their original values, including both rows at the split position. The new row sees both of its old targets unchanged. A sufficiently large positive integer \(P\) therefore preserves every strict inequality. The same argument with just the extra vertex applies without splitting. One may take the least positive integer satisfying these finitely many strict tests. The explicit finite bounds of Theorem A itself require no such choice. \(\square\)

## 4. Color classes, terminal cuts and a strict deletion margin

This section works in finite order. Its inputs are the excess accounting of [26, Theorem 1](../astra_datg26_continuum_extremizer_u0_and_variational_allq_strike/report.md), color averaging and the deletion bound of [35, Theorems 5 and 9](../astra_datg35_directed_model_theory_twin_width_wl_ultraproducts_allq/report.md), the two-sided pins of [38, Theorems 6–7](../astra_datg38_continuum_descent_poset_and_bilateral_moser_allq/report.md) and the terminal and head-cover formulations of [49, Theorems 3 and 7](../astra_datg49_discrete_convex_analysis_murota_submodular_flows_allq/report.md). We give the finite arguments needed here.

### 4.1. Exact worst costs on a partition

Let \(B_j(x)\) and \(B_j^-(x)\) consist of endpoints of walks of lengths \(1,\ldots,j\) from \(x\) in the graph and its reverse. Put \(O_x=B_1(x), I_x=B_1^-(x)\). For nonnegative vertex costs \(a\) let \(d_x=a(O_x), d_x^-=a(I_x)\), suppressing the cost argument where clear. Define
\[
\begin{aligned}
 \partial_x F&=(O_x\cup\textstyle\bigcup_{u\in F}O_u)\setminus F,\\
 \lambda_{j,s}^a(x)&=\min_{B_j(x)\subseteq F\subseteq V\setminus(B_s^-(x)\cup\{x\})}
                      a(\partial_x F)\quad (j\ge0,\ s\ge1,\ j+s\le q),\\
 \kappa_x&=\lambda_{0,1}^a(x),\qquad \lambda_j=\lambda_{j,q-j}^a(x),\\
 A_1^a(x)&=\sum_{j=1}^{q-1}\lambda_j,\qquad
 A_2^a(x)=d_x^-+\sum_{j=1}^{q-2}\lambda_j,\qquad
 f_i^a(x)=A_i^a(x)-(q-1)d_x .
\end{aligned}\tag{B1}
\]
All supports stay fixed even when prices vanish. The root is omitted since adding it would have no effect. Each shell \(B_{j+1}\setminus B_j\) costs at least \(\lambda_j\) by choosing \(F=B_j\). The final shell can instead be replaced by the disjoint set \(I_x\) after \(B_{q-1}\). Both choices avoid the root, and \(F=V\setminus(I_x\cup\{x\})\) costs at most \(d_x^-\). Hence
\[
 a(V)-(Ma)_x\ \ge\ f_2^a(x)\ \ge\ f_1^a(x).
 \tag{B2}
\]

The two pins interact supermodularly. If \(j\le j',\ s\le s',\ j'+s'\le q\), intersect and unite minimizers for \((j,s),(j',s')\). The intersection is feasible at \((j,s')\), the union at \((j',s)\). Expansion respects unions and sends an intersection into the intersection of the expansions. Subtracting the modular shore mass proves
\[
 \lambda_{j,s}+\lambda_{j',s'}\ge \lambda_{j,s'}+\lambda_{j',s}.
 \tag{B2a}
\]
Along the diagonal pins \((j,q-j)\) the same argument makes the least minimizing shores nested. At those pins the two new shores are feasible for the two original problems in order, hence both are optimal, and leastness gives the inclusion.

For clarity, each integer pin computation in (B1) is an ordinary integral flow. Split each vertex into an entrance and an exit with capacity \(a_y\) between them. Send graph arcs from exits to entrances. Connect a source to the exits of \(\{x\}\cup B_j(x)\) and the entrances of \(O_x\), and connect the exits of \(B_s^-(x)\) to the sink. Give every unspecified arc capacity \(1+a(V)\). The exits on any minimum source shore give exactly a feasible set with the root adjoined. All entrances needed by its expansion must be included. Conversely including just the entrances needed by the expansion and the shore's own vertices pays exactly the boundary. Thus the flow value is \(\lambda_{j,s}\). Integrality follows by augmenting along residual paths until the reachable shore certifies optimality. This is the two-terminal specialization of the box-TDI flow in 49.

**Theorem B.1 (partition test).** Let \(\mathcal C\) be any partition, \(u_C=1_C/|C|\) and \(\nu\) any row probability. For \(i=1,2\),
\[
 \min_{a\in\Delta,\ a\text{ constant on each }C}
     \sum_x\nu_x f_i^a(x)
 =\min_{C\in\mathcal C}\frac1{|C|}\sum_x\nu_x f_i^{1_C}(x).
 \tag{B3}
\]
If each vertex in a cell has the same number of incoming and outgoing neighbors in each cell as every other vertex in that cell, and the right side is nonnegative, then \(v_q\le1\). The coarsest such partition is the stable directed 1-WL partition starting with one color. For every fixed \(\nu\) and \(i\), this test includes the column test (27) of 38. Under a passing test with \(v_q=1\), every optimal cell-constant \(a\) makes the following equalities necessary.

* Every cell with positive mass minimizes (B3), with value zero.
* At every root with \(\nu_x>0\) the score is one, and the chosen shells, using \(I_x\) at the end for \(i=2\), exhaust the mass outside the root. Each shell priced by a pin attains its minimum separately at every positive cell's indicator price.

Conversely, under a passing test, equality of the game holds exactly when a cell-constant law exists with these conditions and all remaining rows scoring at least one.

**Proof.** The function of \(a\) on the left is concave, being a sum of minima of linear forms plus a linear form. Write \(a=\sum_C a(C)u_C\). Concavity and testing the individual \(u_C\) give (B3). For a two-sided equitable partition, averaging a law within cells makes each row score the previous mean in its cell. Indeed on a pair of cells the mean counts each target equally by incoming regularity, and the averaged row uses the same count by outgoing regularity and double counting. The optimal minimum therefore has a cell-constant maximizer. Splitting by both count vectors until stable produces the indicated partition, since no equitable refinement is ever split within one of its own cells. Equation (B2) now proves sufficiency.

For singleton colors the pin at price \(1_{\{y\}}\) is one exactly on \(B_{j+1}(x)\cap B_s^-(x)\). This intersection is forced, and the two shores \(B_j(x)\) and \(V\setminus(B_s^-(x)\cup\{x\})\) suffice to avoid any other priced vertex. This recovers (27) and restricting the cost simplex can only raise the minimum. At game equality the chain from the average of \(1-(Ma)_x\) through the pin bound and concavity to zero consists entirely of equalities. Each loss is nonnegative separately. A shell minimizing at a mixture with equality in concavity must minimize at every constituent of positive coefficient, by subtracting each individual minimum. This gives all the stated conditions, and the converse follows by testing the law. \(\square\)

**Strictness.** For \(L>2(q+1)\), take layers \(\{a_i,b_i\}\), \(i\in\mathbb Z/L\), complete forward joins from each layer to the next, and just the extra arcs \(b_i\to b_{i+2}\). A walk of length through \(q+1\) advances strictly less than one turn, so there is no such return. Complete joins give strength. Both degree sequences take values two and three. The vertices \(a_i,b_{i-1}\) have one common successor and no common predecessor, proving nonnormality.

A module containing vertices from two different layers contains a whole layer. Indeed order the layers \(i,j\) so \(j\ne i-1\). Both vertices at \(i+1\) receive from the chosen vertex at \(i\) and neither receives from the one at \(j\). Any already internal target needs no argument. A whole layer \(i\) forces \(b_{i+2}\) by its asymmetric reception and thus the whole next layer by the preceding argument on \(i,i+2\). This proves primality.

The two stable colors are the two letters since their degrees differ and each letter has fixed counts into and from both letters. At the indicator price of a color, the corner cut \(\kappa_x\) pays at least the number of successors in that color. Indeed a return through the root using only that color internally forces a priced boundary hit, and internally disjoint returns force different hits. One may follow unit steps around the layers in either chosen letter, starting and ending at the designated root. For root \(b_i\) and letter \(b\) use two returns instead, visiting respectively the odd and even offsets in \(1,\ldots,L-1\) in increasing order. The initial and final steps have size one or two. Thus all required lower bounds hold already at the corner, and both versions of (B3) pass. By contrast the singleton version for \(i=1\) fails for every \(q\), since every intersection is empty. For \(i=2\) only the incoming term remains. Summing the column inequalities would require \(\sum_x\nu_x d^-(x)\ge(q-1)\sum_x\nu_x d^+(x)\) for ordinary degrees. This is impossible for \(q>2\). At the endpoint \(q=2\) the second singleton test always passes by the skew-symmetric game on \(A^\top-A\).

### 4.2. A single certificate with cuts and acyclic sets

The next theorem permits different proofs for different target colors, keeping one law on the scoring rows. The two constituent tests are precisely [38, (27) with \(i=1\)](../astra_datg38_continuum_descent_poset_and_bilateral_moser_allq/report.md) and [48, Theorem 4(3)](../astra_datg48_directed_coloring_dichromatic_sperner_netcoding_allq/report.md). The choice of version in 38 matters because its second test is universal at the smallest cutoff.

**Theorem B.1a (cuts and acyclic sets).** Use the coarsest two-sided equitable partition and one row probability \(\nu\). For each cell \(C\), independently choose \(0\le l_x\le\nu_x\) and a nonnegative array \(t(r,U,y)\) on triples consisting of an induced acyclic set \(U\), a root \(r\in U\), and a sink \(y\) in \(D[U]\). Both the root and sink marginals of \(t\) must equal \(\nu-l\). Require
\[
 \sum_x l_x f_1^{1_C}(x)+
 \sum_{r,U,y}t(r,U,y)\bigl(|C|-1_{r\in C}-q|C\setminus U|\bigr)
 \ \ge\ 0 . \tag{B3a}
\]
Then \(v_q\le1\). The criterion includes both constituent tests. It permits arbitrary mixtures of the two kinds of witness, including convex mixtures of entire feasible systems with different row probabilities.

Under a passing test, \(v_q=1\) exactly when a cell-constant probability \(w\) exists with the following properties.

1. All rows in the support of \(\nu\) score one, and the others score at least one.
2. At every cell of positive \(w\)-mass, (B3a) is an equality. For \(l_x>0\) the first \(q\) shells exhaust \(C\setminus\{x\}\) within \(C\) and every shell after the first attains its indicated pin price at \(1_C\). Every triple of positive mass has \(C\setminus U=C\cap O_y\).

**Proof.** Subtract (B3a)'s left side from \(|C|-\nu^\top M1_C\). On the cut terms the differences are the nonnegative shell losses in (B2). On the triples the two marginals exchange the diagonal indicators of \(r\) and \(y\) in the total. The only remaining differences are \(q\,t(r,U,y)|(C\setminus U)\setminus O_y|\), since no successor of the sink belongs to \(U\). Thus averaging over any cell-constant probability gives an upper bound of one on the mean score against \(\nu\). Color averaging proves the assertion on the optimal minimum. Equality requires all active losses to vanish individually, proving the rigidity assertion with the converse immediate by testing \(w\).

Take \(l=\nu\) for the cut specialization. For the other specialization, suppose at each root a random induced DAG contains the root and omits each other vertex with probability at most \(1/q\). Choose a sink in each outcome and let the resulting transition from root to sink have stationary law \(\nu\). Such a law exists by taking a limit point of Cesàro averages of iterated laws. Take \(l=0\) and use the joint experiment with initial law \(\nu\) for every cell. Given \(r\), the expected omissions in \(C\) are at most \((|C|-1_{r\in C})/q\), as required. All the displayed constraints are linear in the data on a fixed partition. The inequality is valid on any equitable refinement, but the choice matters. For singleton cells it is equivalent to the dual test. Indeed for column \(j\) and row \(x\) take root and sink both \(x\), adding \(j\) to the singleton set precisely if \(x\) does not send to \(j\). Then (B3a) equals the actual column slack. The separation below uses two large stable cells and fails even after optimizing the two pure choices on that partition. \(\square\)

**Strictness, including failure of both pure choices on the stable partition.** Put \(L=q+2\), \(H=C_L[C_L[C_L]]\), \(s=L^3\), \(d=L^2+L+1\). In words of length three over \(\mathbb Z/L\), the first differing coordinate of an arc of \(H\) advances by one and the suffix is arbitrary. Each degree is \(d\). Take layers indexed by \(i\in\mathbb Z/L\), with vertices \(a_{i,z}, b_{i,z}\) for \(z\in V(H)\). Use a copy of \(H\) on the \(a\)'s of each layer, and add the following arcs.
\[
 a_{i,z}\to a_{i+1,z},\ b_{i+1,z},\qquad
 b_{i,z}\to a_{i+1,u}\quad\text{for every }u .
 \tag{B3b}
\]
Write \(A_*,B_*\) for the two letters. A cycle crossing layers requires at least \(L\) steps. Within \(H\) the first coordinate that changes around a closed walk must make a full turn. The graph is strong since forward matching steps reach any layer from an \(a\), and a two-step path through a \(b\) resets the word arbitrarily. Every \(b\) can be reached by a matching and has an exit to an \(a\). The in/out degree pairs are \((d+1+s,d+2)\) and \((1,s)\), respectively, so the two letters are the stable colors. They give two-sided irregularity and unequal diagonals of \(AA^\top,A^\top A\).

Here is a module proof. Two distinct \(a\)'s force their distinct matched \(b\)-targets. A mixed pair forces the matched target of its \(a\), since the \(b\) has no \(b\)-successor. If the matched target is the very \(b\) in the pair, it sends to the entire \(a\)-layer two steps past the first vertex, which the first vertex misses. Two \(b\)'s in different layers force a whole \(a\)-layer by their exits. Two in the same layer force their distinct matched predecessors. For two distinct \(a\)'s in the same layer the forward matching forces their two matched \(a\)'s in the next layer. Repeating gives members in different layers and hence \(b\)'s in different layers. Thus every nonsingleton module contains a whole \(a\)-layer. The two matchings then force the next whole layer and iteration gives every vertex.

Any induced DAG in \(H\) has size at most \((L-1)^3\), since at each level a nonempty slice must omit a child or it contains a full transversal cycle. Conversely dropping one child at every level works by projecting a putative cycle to the first level where it changes child. In particular
\[
 (q-1)L^3-q(L-1)^3=(q-2)(2q^2+7q+9)+10>0 .
 \tag{B3c}
\]
Thus every DAG omits more than \(|A_*|/q\) vertices of \(A_*\), even without the root demand. This rules out the rooted test and the all-DAG choice of (B3a).

For the all-cut choice, at price \(1_{B_*}\) each \(\lambda_j\) is zero. Use \(B_j(x)\cup(B_{j+1}(x)\cap B_*)\). It misses the forbidden pin since there are no returns through \(q+1\), and newly included \(b\)'s have only \(a\)-successors. Thus \(f_1^{1_{B_*}}\) equals \(-(q-1)\) on \(A_*\) and zero on \(B_*\). The law must be supported on \(B_*\). At any such root, at price \(1_{A_*}\) each \(\lambda_j\le s\) by taking all layers from the root's layer through the next \(j\) layers and dropping the root. The forbidden predecessors are in earlier layers, as the last step into a \(b\) crosses layers. The final pin costs at most one by the unique incoming arc. This makes \(f_1^{1_{A_*}}\le1-s<0\), an impossibility. The original singleton version of the second test of 38 also fails for \(q>2\). There are no forced intersections, and summing its columns over \(A_*\) would require a nonnegative mean of the incoming count from \(A_*\) minus \(q-1\) times the outgoing count to \(A_*\). These counts are \((d+1,d+1)\) at the first letter and \((1,s)\) at the second.

For a mixed solution take \(\nu\) uniform on \(A_*\). There use the cut term only. Each root in \(A_*\) has \(d+1\) internally disjoint returns entirely in \(A_*\). One follows the matching. For each coordinate of the root's word and each possible suffix, keep the earlier prefix fixed and run the chosen coordinate through all other symbols in forward order with that suffix, then return to the root. Different coordinates use disjoint sets by first difference from the root. Thus \(\kappa_x\ge d+1\) at this indicator price, which suffices. For the other color take the triple with root and sink both \(x\), and set \(U=\{x\}\cup(B_*\setminus O_x)\). This is acyclic since the \(b\)'s are independent and \(x\) is a sink. Exactly one \(b\) is omitted, giving strict slack \(|B_*|-q\). In fact \(v_q<1\). Equality would force all cell mass onto \(A_*\), giving score \((1+q(d+1))/(Ls)<1\) there, since \(s=1+(L-1)d\). The mixed certificate therefore separates graph classes even if each pure branch is allowed its own optimizing law.

### 4.3. Quantitative losses on induced shores

Suppose now that \(D\) is induced-minimal for \(v_q>1\). Write \(v=1+\varepsilon\), \(w\) for the optimal column law and \(m=\min w_x\). We will use \(Mw=v\mathbf1\) and \(m>0\) in both orientations, with the corresponding laws. Here is a short justification. Any strict witness for \(N=M-J\) has full support by restriction. If \(Nz\ge0\) and \(z\) has a negative entry, move a strict witness in direction \(z\) to the first zero coordinate, a contradiction. This proves invertibility by testing both signs of a kernel vector, then \(H=N^{-1}\ge0\). Normalizing \(H\mathbf1,H^\top\mathbf1\) by their common total gives positive equalizers, hence the saddle and uniqueness. The reverse is induced-minimal too. The inverse transposes, so the reverse fails. A proper induced failure there could be reduced to an induced-minimal one and reversed back by the same argument. Every vertex has an exit and a predecessor, since a sink certifies value at most one in the corresponding direction. Any proper terminal strong component would inherit strictness on restriction, so the graph is strong.

For \(\varnothing\ne S\subsetneq V\) and \(T\subseteq V\setminus S\) containing **all** exterior successors of \(S\), define
\[
 \mathcal P_S=\{\alpha\in\Delta_S:M_S^\top\alpha\le\mathbf1\},\qquad
 \eta(S,T)=|S|-1+q|T|-q\min_{\alpha\in\mathcal P_S}
                            \sum_{i\in S}\alpha_i d^+(i).
 \tag{B4}
\]
Here \(M_S\) is the principal submatrix and degrees are in the whole graph. This is an optimization over proper induced certificates. Its minimum is attained at a rational vertex, since the polytope is nonempty by minimality and rational. Equivalently one may optimize over the integral head-cover placements of 49 allowing arbitrary denominators. Indeed a placement of mass \(B\) obeying those cover bounds gives \(M_S^\top z\le B\mathbf1\) by summing the cell bounds on every incoming set. Conversely clear denominators of any rational law, use singleton allowances \(z_i=B\alpha_i\) and give the ports these separate capacities on both sides. The singleton covers meet \(\lfloor(B-z_j)/q\rfloor\), and all \(B\) units are delivered. No claim of an integral solution at a preassigned small grade is involved.

**Theorem B.2 (loss and strict margin).** For every such shore and exterior,
\[
 w(S)+q w(T)-v\ \ge\ m\,\eta(S,T)\ \ge\ 0.
 \tag{B5}
\]
For \(S=V\setminus\{x\}, T=\{x\}\) write \(\eta_x=\eta(S,T)\). Then
\[
 \eta_x>0,\qquad
 \varepsilon\le(q-1)w_x-m\eta_x,\qquad
 \varepsilon\le(q-1-\min_x\eta_x)m<(q-1)m .
 \tag{B6}
\]
For the primitive positive integer vector \(z=B w\), let \(b=\min z_x\), \(h=B\varepsilon\) and \(k=(q-1)b-h\). Then
\[
 h,k\in\mathbb Z_{>0},\quad
 k\ge\left\lceil b\max_{x:z_x=b}\eta_x\right\rceil,\quad
 k\equiv(n-2)b\pmod q,\quad
 (b,q)=1,\qquad B=nb+q\sum_x (z_x-b)/q .
 \tag{B7}
\]
Every summand \((z_x-b)/q\) is a nonnegative integer. In particular when \(n\equiv2\pmod q\) the margin loses at least \(q/B\) from \((q-1)m\).

**Proof.** For each \(\alpha\in\mathcal P_S\), pairing the row equalities gives exactly
\[
 w(S)+q w(T)-v
 =\sum_{j\in S}w_j(1-(M_S^\top\alpha)_j)
    +q\sum_{j\in T}w_j(1-\alpha(I_j\cap S)).
 \tag{B8}
\]
The coefficients are nonnegative and their sum is the objective in (B4) before maximizing the loss. This proves (B5). Equality in its first inequality holds precisely when, for a maximizing loss, every positive coefficient lies at a minimum weight. If the loss vanished on deleting \(x\), a feasible law would have \(M_S^\top\alpha=\mathbf1\) and \(\alpha(I_x)=1\). The determinant of \(M_S\) and each Cramer numerator for this right side are \(1\bmod q\), so the law would be positive everywhere in \(S\). An outneighbor of \(x\) is not in \(I_x\), a contradiction. Now take a minimum coordinate in (B5). Finally \(Mz=(B+h)\mathbf1\) gives integrality of \(h\), and every \(z_x\equiv B+h\equiv b\bmod q\). Primitivity gives coprimality. Substitution of \(B\equiv nb\bmod q\) gives the residue for \(k\). \(\square\)

### 4.4. The price of growth inside a least cut

Use costs \(a=w\) from now on unless indicated. For each root let \(K_x\) be the least corner minimizer, \(T_x=\partial_x K_x\), \(g_x=d_x-\kappa_x\), and put
\[
 P_x=A_2^w(x)-(q-1)\kappa_x,\qquad
 Z_x=1-w_x-d_x-A_2^w(x).
 \tag{B9}
\]
The least minimizer exists because union and intersection preserve eligibility, expansion respects unions and is subadditive under intersection in the sense of inclusion, and subtracting the mass of the shore preserves submodularity. Both terms in (B9) are nonnegative, by the corner lower bound on each pin and on \(d_x^-\), and by (B2).

To state the excess identity mark \((x,y)\) when \(y\in O_x\cap K_x\). Write \(R\) for the marked pairs with \(x\in\bigcup_{u\in K_y}O_u\), and \(D_0\) for the remaining marked pairs. The incoming section \(R^x\) lies in \(I_x\cap T_x\). Let \(L_x=w(T_x\setminus((O_x\setminus K_x)\cup R^x))\) and \(|D_0|=(w\otimes w)(D_0)\). Write bars for averaging in \(w\). Then
\[
 (q-1)g_x=\varepsilon+P_x+Z_x,\qquad
 (q-1)(|D_0|-\bar L)=\varepsilon+\bar P+\bar Z .
 \tag{B10}
\]
The first identity follows by substitution. For the second, \(g_x+L_x=w(O_x\cap K_x)-w(R^x)\) by disjoint counting. Averaging cancels the two marginal counts on \(R\). This is the finite excess identity, with the diagonal mass retained.

**Theorem B.3 (internal layers and the loss on each shore).** Put \(k_x=w(K_x)\) and \(\eta_x^K=\eta(K_x,T_x)\). Then
\[
 \begin{aligned}
 k_x &\ge w_x+\frac{q}{q-1}(\varepsilon+P_x+Z_x)+m\eta_x^K,\\
 \bar k &\ge \sum_x w_x^2+q(|D_0|-\bar L)+m\overline{\eta^K}.
 \end{aligned}\tag{B11}
\]
There is a simultaneous lower bound at every intermediate layer. Set \(S_1=K_x\cap O_x\), \(S_{i+1}=K_x\cap(S_i\cup\partial_x S_i)\), \(a_i=w(S_i)\), \(E_i=T_x\cap B_{i+1}(x)\), and \(T_i=(S_{i+1}\setminus S_i)\cup E_i\). Then for \(1\le i\le q-2\)
\[
 a_{i+1}-a_i\ \ge\ w(T_x\setminus E_i)
 +\max\left\{0,\frac{w_x+qg_x+m\eta(S_i,T_i)-a_i}{q}\right\}.
 \tag{B12}
\]
For a global minimum-order failure every loss \(\eta(S,T)\) in (B11)–(B12) is strictly positive whenever \(|S|\ge2\).

**Proof.** By (B10), \(g_x>0\), so \(K_x\) meets \(O_x\). Apply (B5) to \(K_x,T_x\) and use \(v=w_x+qd_x\), then average. This proves (B11). The sets \(S_i\) increase inside \(K_x\) and lie in \(B_i(x)\) by induction. Thus \(\partial_x S_i\subseteq T_i\), since all exterior hits outside \(K_x\) are in \(T_x\) and reached within \(i+1\) steps. Corner optimality yields \(a_{i+1}-a_i+w(E_i)\ge\kappa_x\). Applying (B5) to \(S_i,T_i\) yields the other term of the maximum after rearrangement. In particular (B12) includes the delayed charge for predecessors, all of which are outside \(B_{i+1}(x)\) in this range.

If a loss vanishes, (B8) and the Cramer argument show that every member of \(S\) sends to every vertex of \(T\). All members have identical exits outside \(S\). Contract \(S\) to one vertex, retaining arcs to or from the exterior whenever present. Any simple short cycle through the contraction lifts by choosing the member hit on entry, since that member has the required exit. The quotient is therefore free. At global minimum order with \(|S|\ge2\) both it and the interior are smaller and have value at most one. For any column law on the original graph, use its block masses on the quotient. Then each exterior row scores at most its quotient score and some interior row scores at most the contracted score. This contradicts failure. \(\square\)

### 4.5. A finite restriction of the worst-cost problem

The following test combines the grid in (B7) with the colors and the pinned flows. For a hypothetical induced-minimal failure write \(s_C=|C|\) for the stable color sizes, fix a minimum-weight color \(C_0\), and set \(U=(B-nb)/q\). For nonnegative integral vectors \(t\) with \(t_{C_0}=0\) and \(\sum_C s_Ct_C=U\), put
\[
 a(t)=b\mathbf1+q\sum_C t_C1_C .
 \tag{B13}
\]
Retain only vectors for which the integers \(\sum_C s_C e_C\) for \(0\le e_C\le t_C\), \(e_C\) integral, are all distinct. In particular \(\prod_C(1+t_C)\le U+1\). For each root let \(u_x\) count the vertices outside \(\{x\}\cup B_{q-1}(x)\cup I_x\). For every row probability \(\nu\) a necessary condition is
\[
 \min_{t\ {\rm retained}}\sum_x\nu_x f_2^{a(t)}(x)
 \ \le\ -h-b\sum_x\nu_x u_x.
 \tag{B14}
\]
This is an exact reduction of the minimum on the entire indicated grid. It does not say that the equalizer itself is retained.

Indeed the optimal law is constant on the stable cells by uniqueness and averaging. Its integer vector \(z\) occurs on the original grid. At that vector (B10) gives \(f_2^z(x)=-h-BZ_x\), with \(BZ_x\ge b u_x\) by the missing vertices in the shell bound. To minimize the left side on the grid select a minimizer of largest squared Euclidean norm in \(t\). Any collision between distinct subcounts \(e,e'\) writes \(t\) as the midpoint of the distinct feasible vectors \(t\pm(e-e')\). By concavity both also minimize and one has larger squared norm. This proves (B14). At most one retained coordinate can reach \(\max_C s_C\), since two such coordinates admit a collision by exchanging their respective cell sizes. For equal sizes all extra mass lies in one cell.

For example, enumerate the possible minimum colors and integer data obeying (B6)–(B7), discarding a candidate as soon as any \(\nu\) violates (B14). A finite cap is \(B\le n\cdot n!q^{n-1}\). Indeed, Cramer's rule gives \(w\) by normalizing the vector of determinants for \(M^{-1}\mathbf1\), each of absolute value at most \(n!q^{n-1}\) by expansion. The primitive denominator is at most the sum of their absolute values. Excluding every candidate excludes induced-minimal failure. To certify an arbitrary input by this exclusion one must do so on every potentially failing induced subgraph. Neither the reduced cost grid nor the strict margin proves that such exclusion always succeeds.

## 5. A second joint certificate from reverse distances and shortest returns

The tests here are [34, Theorem 6](../astra_datg34_directed_incidence_hopf_algebras_and_chromatic_symmetric_allq/report.md), which asks for a **positive** multiplicity vector carrying full reverse geodesic chains, and the first worst-cost test [38, (27)](../astra_datg38_continuum_descent_poset_and_bilateral_moser_allq/report.md), which allows zero weights. Unlike §4.2, the new criterion uses individual target columns throughout.

At target \(y\) put \(R_j=\{u:d(u,y)=j\}\), \(1\le j\le q\). Write \(W_y\) for the vertices distinct from \(y\) and outside \(I_y\) sharing a \(g\)-cycle with \(y\). The two segments along a \(g\)-cycle are shortest, since shortening either creates a forbidden return. Thus \(W_y\subseteq\bigcup_{j=2}^qR_j\). Fix a common probability \(p\).

**Theorem C (joint allocation).** For every \(y\) form a bipartite supply problem. Put \(D_y=p(I_y)\). Choose numbers \(0\le b_u\le p_u\) for \(u\in I_y\), and put \(b=\sum b_u\). The right vertices are the individual members \(v\) of ranks \(2,\ldots,q\), with capacities \(p_v\). Give the following left vertices their indicated demands and eligible right sets.

| Left vertex | Demand | Eligible right set |
|---|---:|---|
| Each \(u\in I_y\) | \(b_u\) | \(R_2\cap I_u\) |
| Each \(j=3,\ldots,q\) | \(b\) | \(R_j\) |
| One additional vertex | \((q-1)(D_y-b)\) | \(W_y\) |

If the demands can be met at every target, then \(v_q\le1\). The criterion is a linear feasibility test, including optimization over \(p\). For fixed data the exact obstruction is a collection of left vertices with total demand above the mass of the union of their eligible sets. A vertex of \(W_y\) cannot pay twice. For \(H_y=\{y\}\cup\bigcup_{j=1}^q R_j\) one has
\[
  1-p_y-qp(I_y)=p(V\setminus H_y)+
       \sum_{v\in H_y\setminus(\{y\}\cup I_y)}(p_v-\text{used capacity at }v).
                                                              \tag{C1}
\]
Equality \(v_q=1\) holds precisely when a probability \(w\) exists satisfying the following requirements.

* At each \(y\) of positive \(w_y\), all the capacities in (C1) are exhausted and \(p\) is supported within \(H_y\).
* Rows of positive \(p\)-mass score one under \(w\), and the other rows score at least one.

With \(p>0\) equality requires \(w>0\), both laws are unique, all ranks together exhaust the graph at each root and every admissible allocation exhausts the available capacities. If \(b=D_y\) everywhere, equality with \(p>0\) further implies \(p=w\) and \(d(i,j)+d(j,i)=g\) for all distinct vertices.

**Proof.** Route demands from a source through left vertices, eligible edges and right vertices to a sink. A minimum cut never severs an eligible edge if those edges have capacity larger than total demand. Minimizing over the source-side left vertices gives exactly the stated union test by max-flow min-cut. The total demand is \((q-1)D_y\). Subtraction proves (C1), and pairing with an optimal column law proves necessity and sufficiency of the equality statements. When \(p>0\), \(Mw=\mathbf1\) forces \(w>0\) by the cofactor congruence modulo \(q\). Thus also \(M^\top p=\mathbf1\), giving uniqueness and capacity exhaustion.

If only reverse demands are used, at equality \(p(R_j)=D_y\) for every \(j\), including \(j=1\). Sum \(p_i p_y(d(i,y)-g/2)\) over \(i\ne y\) and all \(y\). Each inner sum vanishes by equal rank masses. Pairing opposite terms shows every round trip costs exactly \(g\) by positivity and freeness. In particular \(R_q=O_y\), so \(Mp=M^\top p\), as required.

For a chain law of 34 use \(b_u=p_u\). The second vertices of the disjoint chains give the required matching, and every later rank carries its full demand. Here the chain condition has been relaxed after the first edge. For 38 use \(b=0\), since its condition is exactly \(p(W_y)\ge(q-1)D_y\). This proves both implications. \(\square\)

### 5.1. A prime family with both types of payment

Take internally disjoint directed paths from \(y\) to \(x\) of lengths \(q\) and \(L\ge q+2\), with interiors \(a_1,\ldots,a_{q-1}\) and \(b_1,\ldots,b_{L-1}\), respectively. Add just \(x\to y,\ x\to z,\ z\to y\). The graph is strong. Each simple cycle consists of one outward path and one return path, so there is a unique \(g\)-cycle. Both degrees vary. The pair \(x,z\) has a common successor and no common predecessor. For primality, a proper nonsingleton module has an outside predecessor by strength. Its members must therefore be the two exits of either \(x\) or \(y\). The pair \(y,z\) is distinguished by \(a_1\). The pair \(a_1,b_1\) is distinguished by \(b_2\).

Use the following unnormalized masses, dividing by their total to obtain \(p\).
\[
            p_y=p_{a_i}=2,\qquad p_x=p_z=p_{b_i}=1.            \tag{C2}
\]
At \(y\) use just the shortest-return demand. The \(q-1\) vertices \(a_i\) pay exactly \(2(q-1)\). Elsewhere use reverse demands only. At \(x\) the two incoming demands are two and one. Trace the short and long paths backwards through rank \(q\), using \(y\) as the last short-path vertex. At \(z\) the predecessor is \(x\) of mass one and the long path supplies the rest. At an internal path vertex, follow its own prefix backwards as far as \(y\) or rank \(q\). The prefix supplies the demand, two on the short path and one on the long path except at its first vertex where the demand is two. If reached within the range, \(y\) provides two, the next rank consists of \(x,z\) of total mass two, and subsequent ranks have the two incoming paths to \(x\), of total mass three. These are exact ranks since all paths entering the given prefix from outside pass through \(y\) and the shortest route from \(x\) uses its direct exit. For rank two the assigned vertices in each case point to the required predecessor. There is unused mass, for example beyond the reverse \(q\)-ball at \(x\), so the value is strictly below one by positive-law rigidity.

At \(y\), the predecessor \(z\) has no predecessor in rank two because \(I_z=\{x\}\subset I_y\). Thus even the first matching required by 34 fails for every positive law. This is a failure of the published positive-vector condition. Allowing zeros changes that comparison.

For 38, any vertex outside the unique shortest cycle forces zero mass on its incoming set. This kills \(p_x,p_y\) using \(z,b_1\), respectively. For a vertex \(v\) on the short cycle, let \(v^-\) be its previous cycle vertex and let \(T\) be the total cycle mass. Then
\[
           q p_{v^-}+p_v+(q-1)p(I_v\setminus\{v^-\})\le T.      \tag{C3}
\]
Summing forces equality throughout and kills all incoming mass from outside. The resulting equations \(qp_{v^-}+p_v=T\) force constant cycle weights by invertibility, hence zero. Together with the zero predecessor masses off the cycle this contradicts total mass one. Thus neither constituent succeeds at any cutoff. This family is distinct from the separation in §4.2.

## 6. Separations at the same cutoff

Here is a complete implication table on four graph predicates, with further comparisons to the coherent and group tests. A tick means universal implication on the promised class. A cross has strong prime two-sided irregular nonnormal counterexamples for **every** cutoff. The final predicate includes all equivalent formulations in (5).

| From \(\backslash\) to | \(U\) | \(E\) | \(F_1\) | \(\mathcal W\) |
|---|---:|---:|---:|---:|
| \(U\) | ✓ | ✓ | × | ✓ |
| \(E\) | × | ✓ | × | ✓ |
| \(F_1\) | × | × | ✓ | ✓ |
| \(\mathcal W\) | × | × | × | ✓ |

For \(a\ge2\) the following additional statements hold.
\[
 \begin{array}{c}
 U\Longrightarrow K\Longrightarrow Q_a\Longrightarrow\mathcal W,\qquad
 F_1\not\Rightarrow Q_a,\quad Q_a\not\Rightarrow F_1,\quad
 E\not\Rightarrow Q_a,\quad \mathcal W\not\Rightarrow Q_a,\\
 F_2\not\Rightarrow Q_a,\qquad
 Q_a\not\Rightarrow F_2\ \ (q>2).
 \end{array}                                                     \tag{6}
\]
In particular \(E\not\Rightarrow K\). At the endpoint \(F_2\) holds on every free graph. We do not infer either \(Q_a\Rightarrow E\) or \(Q_a\Rightarrow K\) from (6).

**Proof.** The positive arrows were proved in §§2 and 4. For the first negative family take a cycle of length \(m>2g+2\), with one extra arc \(0\to2\). Strength and freeness are immediate, and there is no \(g\)-cycle. A proper nonsingleton module could only be the two exits of 0, distinguished by the exit of 2. Vertex 0 has unequal degrees. Both degree sequences vary. Every root can follow \(q\) successive distinct tails, taking the extra arc whenever possible. The only two tails with a common head are 0 and 1. No such window includes both. Their open rows avoid the root by freeness, proving even \(L\). Thus \(U,E,K,Q_a\) hold for every \(a\). No \(F_1\) is possible since the total required amount is positive and every \(W_y\) is empty. For \(q>2\), failure of \(F_2\) with \(Q_a\) can also be seen on the balanced two-letter graph of §4.1. To verify \(U\) there, existence of a mass-\(q\) packing avoiding any specified target follows by using one \(a\)-tail from each of \(q\) distinct layers other than the layer immediately preceding the target. Their successor pairs are disjoint.

For the second negative family take Theorem A′ without splitting. It passes \(F_1,F_2\) and fails every \(Q_a,\ a\ge2\). Its unique dual is the old positive core law extended by zero. Indeed the old primal is positive on the core and scores strictly above one at the new vertex. Pairing forces any dual to vanish there and equalize every old column, which determines it by invertibility. In (2) any stationary law must therefore have this support. All old rows are active, and stationarity gives zero transitions from them to the new point. Every old column of (2) binds in every old row by averaging. Writing \(M_0,P_0\) for core restrictions and \(N_0\) for core size, one obtains
\[
       P_0(M_0-\epsilon I)=J-\epsilon I,\qquad
       M_0\mathbf1=N_0\mathbf1 .                                 \tag{7}
\]
The second equality follows since \(J-\epsilon I\) is invertible and \(P_0\mathbf1=\mathbf1\). This contradicts the different core outdegrees. Thus \(E\) fails even with arbitrarily small positive protection. The split version of A′ has strict slack, hence passes \(E\) by taking all selector rows equal to an optimal dual and \(0<\epsilon\le1-v\). It fails \(U\) since it fails \(Q_a\). This proves the table and (6).

These same two prime families admit a **local product proof** in the sense of 50, Theorem 6. Use the trivial brace with both laws addition on \(\mathbb Z_g\times\mathbb Z_n\). Label \((0,j)\) by \(j\) of the interval, using the designated copy after splitting. Label all of \((i,\cdot)\) by \(y_i\) for \(1\le i\le q\). For an interval target use center \((0,j)\), including for the unrepresented sibling. Incoming steps have first coordinate \(-1\) or are \((0,-s),\,1\le s\le d\). A sum of at most \(q\) steps using the first kind misses first coordinate zero. A nonempty sum using only the second kind has negative advance of magnitude at most \(qd<n\), missing the singleton forbidden set. At a singleton outer position all incoming steps have first coordinate \(-1\), and the forbidden fiber has first coordinate zero. At the extra point take a center of first coordinate one, so its only incoming step has first coordinate \(-1\). This proves the product hypothesis. Thus even an abelian product certificate need not give \(Q_a\), and need not give singleton \(E\). On the other hand the prime examples of 50, Theorem 8 separate **specified** group laws and common probes. Failures for a given labeling cannot be promoted to failures for all auxiliary groups.

The fixed unit grid also fails on A′ since \(y_1\) alone has indegree at least \(n\) and the total order is at most \(n+q+2<1+qn\). Arbitrary grades in 49 succeed by (5). Any bijective uniform transport test fails by the same degree inequality. This distinguishes three choices that otherwise look similar, namely a prescribed law, a law generated by prescribed transport, and the freedom to choose both. \(\square\)

### 6.1. Additional strict comparisons with specified inputs

**Return flow.** The unit-gate version of [42, Theorem 7](../astra_datg42_directed_quasimetrics_cut_cones_flow_cut_allq/report.md) passes on both A′ families. Recall that for each \(y\) separately one routes \(p_i\) from \(y\) to every \(i\in I_y\), charging capacity \(p_j\) at each visited \(j\ne y\), including endpoints. Each such path uses at least \(q\) charged vertices by freeness. Summing proves the load condition. More generally, with gate prices \(0\le a_j\le1\) paying at least \(g\) on every cycle, the same proof uses capacities \(p_j/a_j\) at positive prices, no restriction at zero prices, and counts price instead of vertices.

Use the law on the unsplit representatives from the product proof. For each represented target route the external demand around the outer cycle, choosing the uniform representative distribution whenever the interval position is encountered. Stop at the preceding position. This uses exactly the capacity of the other positions, each of mass \(1/g\). Inside the interval a represented target uses in addition the \(d\) paths at relative offsets
\[
             0,\ t,\ d+t,\ldots,(q-1)d+t,\qquad 1\le t\le d.
\]
They partition the other residues, ending at all internal predecessors. Give each mass \(1/(gn)\). At an unrepresented sibling run the same paths starting at that sibling. The extra vertex \(z_0\) routes \(1/(gn)\) via \(y_2,\ldots,y_q,b_0\). The zero-mass predecessors need nothing. Hence even undiscounted flow does not imply \(Q_a\) for \(a\ge2\), nor does it imply singleton \(E\). On the long chorded cycle, uniform mass on the cycle skipping 1 pays for every demanded predecessor by following that cycle, starting with the exit to 2 at target 1. Thus unit flow does not imply \(F_1\) either. The full positive-chain hypothesis of 34 fails on both A′ families. Indeed at target \(y_1\) the predecessor \(z_0\) has just one predecessor \(b_0\), which is already in rank one. This obstructs every positive reverse chain law.

**Modulus and Shearer tests.** In [41, §8.3](../astra_datg41_directed_potential_theory_kemeny_capacity_modulus_allq/report.md) the cycle loads of an optimal packing induce a particular probability. Summing the displayed per-cycle inequalities there is exactly testing \(M^\top p\le\mathbf1\) on that probability. For the reversible quadratic prescription, symmetrize first and minimize \(\sum \rho_i^2\) over nonnegative vertex prices paying one on every directed cycle. Consider the **unsplit A′** graph. It has a directed Hamilton cycle, given by visiting all interval positions in unit cyclic steps ending at \(b_0\), then \(z_0,y_1,\ldots,y_q\), then returning to the first interval position. Each edge of that cycle gives a digon constraint after symmetrization. Summing shows mean price at least \(1/2\), and the constant \(1/2\) is feasible and uniquely minimizes the quadratic cost. The resulting uniform law fails at \(y_1\). This distinguishes the reversible prescription from unit return flow and local products. It makes no claim about every directed modulus exponent.

The ungrouped closed Shearer subset condition of [45, Theorem 6](../astra_datg45_directed_statistical_mechanics_cluster_leeyang_lll_allq/report.md) fails on the example of §5.1. Restrict to the short path and both returns. The longer of the two cycles spans this restriction, so every pair lies on a common simple cycle. The two cycle events conflict, and the independence polynomial at negative activities equals \(1-1-(q/(q+1))^{q+2}<0\). On A′ take the induced core interval using one representative per residue. The unit-step cycle spans it. Two distinct \(g\)-cycles sharing a vertex exist by the preceding offset paths with \(d\ge2\). Their conflict already gives \(1-1-1<0\) on the two-event subfamily. Thus the new allocation and the local product test can succeed beyond this Shearer hypothesis. Grouping events changes the test.

**Overlap.** Write \(c_X\) for the cost of [44, Theorem 5](../astra_datg44_directed_additive_combinatorics_plunnecke_bsg_gowers_allq/report.md). Every antichain of open rows in one direction contained in \(X\) has size at most \(c_X\) when that direction is used. For \(s\ge2\) incomparable rows their pairwise Hamming distances sum to at least \(s(s-1)\) over unordered pairs. Each remaining row contributes at least \(s\) against them, since it differs from each or equals one and differs from the others in at least two entries. The full sum is therefore at least \(s(|X|-1)\), proving the assertion by the definition of \(c_X\). In A′ take one representative per interval residue. These \(n\) rows are incomparable in both directions already on the representatives. Intersecting this set with each cover cell and summing proves cost at least \(n\), exceeding \(g+\lceil g/2\rceil\). Thus the sufficient overlap threshold fails despite \(F_1\), unit return flows and the product certificate.

## 7. What one minimum graph would have to satisfy

### 7.1. Three different minima

Fix the cutoff. Here \(D_*\) minimizes first the order \(n\) and then the arc count \(e\) among **weighted** failures. Write \(g=q+1\). Induced minimality inside a given graph gives no minimality under quotients or safe arc changes. Literal minimality concerns a different collection of graphs.

The two universal assertions agree at fixed cutoff. Perturb a strict weighted witness to a positive rational one and clear denominators to obtain \(Ma\ge(a(V)+1)\mathbf1\) with \(a\) positive integral. Replace vertex \(i\) by the cyclic interval of order \(qLa_i+1\) and steps \(1,\ldots,La_i\), making all old joins complete. No internal short walk can wrap around, and a short return crossing cells projects to a forbidden return upon dropping stationary steps. The order is \(qLa(V)+n\) and every outdegree is at least \(L(a(V)+1)\). Take \(qL>n\). The converse uses uniform weights.

For an induced-minimal *literal* failure of minimum outdegree \(d\), deleting a vertex gives
\[
 qd-q+2\le n\le qd. \tag{P1}
\]
Each deleted vertex must have received from a minimum-degree row, else the remaining graph still fails. A proper terminal component would inherit failure. Pruning to exactly \(d\) exits per vertex preserves failure and all proper induced bounds. Thus the irregularity conclusion below cannot be imposed in this form on the literal minimum. See [35, Theorem 9](../astra_datg35_directed_model_theory_twin_width_wl_ultraproducts_allq/report.md).

### 7.2. The positive inverse and the metric

We give the common reduction from [15, Theorem 5](../astra_datg15_operadic_substitution_and_grand_allq_unification/report.md) and [22, §§7–9](../astra_datg22_multicover_trace_hypergraphs_and_minimal_rigidity_allq/report.md). Let \(N=M-J\). Every strict witness has full support by restriction. A proper terminal strong component likewise inherits strictness after normalization. If \(Nz\ge0\) and some coordinate of \(z\) is negative, moving a strict witness along \(z\) to its first zero contradicts full support. Applying this to both signs of a null vector and then to the inverse columns gives
\[
 T=N^{-1}\ge0,\quad T_{ij}>0\ (i\ne j),\quad
 \epsilon=\frac{1}{\mathbf1^\top T\mathbf1},\quad
 w=\epsilon T\mathbf1,\quad p=\epsilon T^\top\mathbf1,\quad
 Mw=M^\top p=(1+\epsilon)\mathbf1. \tag{P2}
\]
The strict off-diagonal signs follow from \(\operatorname{adj}N\equiv(1-n)I+J\pmod q\), by taking cofactors of \(I-J\). Both probabilities are positive. Pairing gives \(v=1+\epsilon\), and any optimal law equalizes all rows or all columns by positivity of its opponent. Both are unique since \(M\equiv I\pmod q\). Reversal gives another lexicographic minimum.

Every safe supergraph is a failure of the same minimum order and inherits (P2) with its own data. If \(O(x)\subseteq O(y)\) for distinct vertices, inserting \(y\to x\) if needed is safe. A return path from \(x\) to \(y\) through length \(q-1\) would already close by changing its first tail to \(y\). Now row \(y\) strictly beats row \(x\) on the new positive equalizer. Hence both open neighborhood families are antichains, using reversal. For \(x\ne y\) with \(x\not\to y\), there must be some \(z\in O(x)\setminus O(y)\) with \(d(z,y)\le q-1\). Otherwise adding every missing arc from \(y\) to \(O(x)\) is safe, since a simple cycle uses at most one, giving the forbidden inclusion. Therefore
\[
 \operatorname{diam}D_*=q,\qquad d(y,x)=q\quad(x\to y),\qquad
 \operatorname{girth}D_*=q+1. \tag{P3}
\]
In particular the diameter and girth differ by one.

Every proper nonsingleton \(U\) admits a walk through length \(q\) leaving and returning to it. Otherwise contract \(U\), retaining existential joins and dropping its internal arcs. A short simple quotient cycle through the contracted point lifts to a forbidden excursion. Both the quotient and \(D_*[U]\) satisfy the weighted bound by order. Give the contracted point the total block mass. A winning exterior row still wins, and if the contracted point wins, use a winning internal row with the same external upper bound. This contradicts failure. A module forbids such excursions by replacing the first tail with the last head. Thus \(D_*\) is prime, and closing any pair under interiors of walks through length \(q\) generates all vertices.

Only now use arc minimality. Deleting \(i\to j\) would retain a nonnegative inverse if \(qT_{ji}<1\), by adding \(qTe_i e_j^\top T/(1-qT_{ji})\) to \(T\). Such an inverse applied to \(\mathbf1\) gives a strict witness. Taking the trace in \(NT=I\) yields
\[
 qT_{ji}\ge1\quad(i\to j),\qquad
 \epsilon^{-1}=e-n+\operatorname{tr}T+
          \sum_{i\to j}(qT_{ji}-1)>e-n. \tag{P4}
\]
Equality would require \(n\equiv2\pmod q\) by a zero diagonal cofactor, and \(n\equiv1\pmod q\) by \(qT_{ji}=1\) and \(\det N\equiv1-n\pmod q\). Constant outdegree \(d\) gives \(\epsilon^{-1}=n/(1+qd-n)\le n\) by (P2), contradicting (P4) for \(d\ge2\). Degree one would give a cycle. Reverse to get irregularity on both sides. Arc saturation is a separate choice.

### 7.3. A denominator bound on the stable partition

**Proposition 7.1.** In any partition equitable for incoming and outgoing arcs, let \(m_i\) denote the cell sizes, \(B_{ij}\) the number of exits from each vertex of \(i\) into \(j\), and \(S=I+qB\). Write \(W=1/v,\ x=w/v,\ y=p/v\). Each vector is constant on cells, with respective per-vertex values \(x_i',y_i'\). For a rational vector let \(h\) denote its least common denominator. Then
\[
 \frac{h(x)\,h((m_i y_i')_i)}{h(W)}\ \bigm|\ |\det S|,\qquad
 h(W)>(e-n+1)\,h(W)(1-W). \tag{P5}
\]
One can exchange \(x,y\) in the first assertion. In particular, using the least positive residue \([\ ]_q^+\),
\[
 \prod_i(1+q\textstyle\sum_j B_{ij})\ \ge\ |\det S|\ >
 (e-n+1)\,[\operatorname{sgn}(\det S)(1-n)]_q^+. \tag{P6}
\]

*Proof.* The subspace of cell constants is invariant for both \(M\) and \(M^\top\), hence also their inverses by injectivity in finite dimension. Thus \(x'=S^{-1}\mathbf1\) and \(z=(m_i y_i')_i=S^{-\top}m\), the latter by summing the column equations over each cell. On \(\mathbb Z^k/S^\top\mathbb Z^k\), with \(k\) cells, the map \([u]\mapsto u^\top x'\bmod\mathbb Z\) has image of order \(h(x)\). The element \([m]\) of order \(h(z)\) maps to \(W\bmod\mathbb Z\), of order \(h(W)\). Its cyclic subgroup meets the kernel in order \(h(z)/h(W)\). Counting proves divisibility. The reverse quotient is diagonally similar to \(S^\top\). The second bound follows from \(1/(1-W)=1+1/\epsilon\). Now \(D=|\det S|(1-W)\) is a positive integer congruent to \(\operatorname{sgn}(\det S)(1-n)\pmod q\), since \(W=m^\top S^{-1}\mathbf1\). Apply (P4) and bound the determinant by the product of row sums via the permutation expansion. This proves (P6). \(\square\)

The bound uses the number of stable directed color classes as the matrix dimension. With singleton cells the marked divisibility recovers [3, Theorems 4–5](../astra_datg3_quiver_path_algebra_nullstellensatz_modq_allq/report.md). The separate lower bound in [15, (12)](../astra_datg15_operadic_substitution_and_grand_allq_unification/report.md) is \(h(x)\ge 1+qd+q^{\lceil g/s\rceil}\) for \(d=\delta^+\) and \(s=|\{i:d_i^+>d\}|\), and dually for \(y\). It can be exponential in \(g/s\). The exponential **feasible** grids of [37, Theorem 5 and §9](../astra_datg37_proof_complexity_sos_certification_barriers_allq/report.md) give no general exponential proof lower bound on this unknown graph.


### 7.4. Two cells at the counting residue

**Theorem 7.2.** Suppose \(n\equiv1\pmod q\). A lexicographic weighted minimum has at least three stable directed color classes unless \(q\) is odd and it is bipartite. In fact **any** two-cell equitable partition must then have independent cells, with sizes of greatest common divisor strictly greater than \(6q/5\), and obey the rounding rule (P9) below. In particular the adjacency in the two-cell case is nonnormal.

*Proof.* One cell violates irregularity. Suppose there are two, with sizes \(m,l\), internal outdegrees \(r,s\), and cross outdegrees \(a,b\), in that order. Write
\[
 d=m-1-qr,\quad f=l-1-qs,\quad X=qa-l,\quad Y=qb-m,
 \qquad K=XY-df,\qquad L=m(X+f)+l(Y+d). \tag{P7}
\]
The proper induced graphs pass at uniform weights, so \(d,f\ge0\). On cell constants \(N\) acts by the matrix with rows \((-d,X),(Y,-f)\). Applying this to the positive values of \(w\) gives the constant \(\epsilon>0\), hence \(X,Y>0\) and \(XY>df\). Invert and normalize to get
\[
 \epsilon=K/L,\quad K\equiv n-1\pmod q,\quad
 q(e-n)-L=n\big(q(r+s)-q+1\big). \tag{P8}
\]
If \(r+s\ge1\), (P4) implies \(0<K<q\). In this case even without the specified residue \(K\) is forced to be the least positive residue of \(n-1\), and the zero residue is impossible.

Suppose \(r=s=0\). The graph is bipartite so \(q\) is odd by (P3). Also \(n\ge2q+1\), since the only possible smaller order in this residue is \(g\), where a shortest cycle spans and has no chord. If \(a=1\), first-cell rows have distinct single heads by the antichain and hit the whole second cell by strength. Thus \(m=l\) and \(X=q-l<0\). The other direction is identical. By reversal all four in- and outdegrees are at least two. Hence \(e\ge2n\), and (P4) gives \(0<K<(qe-n)/(e-n)<2q\). It follows that \(K=q\).

Put \(h=\gcd(m,l)\) and \((m,l)=h(u,t)\). Equal incoming counts make \(ma/l,lb/m\) integral, hence \((a,b)=(tA,uB)\) for positive integers \(A,B\). Orientation gives \(A+B\le h\). We claim, writing \(c=A+B\), that
\[
 h=\frac{q^2utAB-q-1}{qut c-u-t},\qquad
 0<h-\frac{qAB}{c}<\frac12,\qquad A\ne B,\quad A,B\ge2.       \tag{P9}
\]
Indeed \(q=K=qut(qAB-hc)+h(u+t)-1\), giving the formula. Its denominator is positive since \(u+t\le2ut\). The difference is positive since \(n-1>q\). To prove the upper bound, multiply by \(2c(qut c-u-t)\). The difference between the proposed upper limit and the actual quantity after multiplication is
\[
 qut c^2-2qAB(u+t)+(2q+2-u-t)c
 \ \ge\ c\big[(qc/2-1)(u+t-2)+2q\big]>0,
\]
using \(4AB\le c^2\) and \(ut\ge u+t-1\). If \(A=B\), the number \(qAB/c=qA/2\) is an integer or a half-integer, both impossible. If one of \(A,B\) is one, then \(h<q+1/2\), hence \(h\le q\), while the four degree bounds \(tA,uB,uA,tB\ge2\) force \(u,t\ge2\). Then \(u+t\le ut\) and \(hc-qAB\ge1\), giving \(K\le h(u+t)-1-qut<0\). Thus \(A,B\) are distinct integers at least two and \(h>qAB/c\ge6q/5\). Normality would equate the in- and outdegrees at each vertex by looking at the diagonal of the commutator. On the first cell this would imply \(tB=tA\), a contradiction. \(\square\)

The arithmetic conditions alone do not eliminate this case. For example, for every odd \(q\ge5\), take \(u=1,\ t=3,\ A=(3q+3)/2,\ B=A+1\) and \(h=(3q^2+4q+1)/4\). Here \(h-c=(3q^2-8q-15)/4>0\), \(qA-h=(3q^2+2q-1)/4>0\), and \(hc-qAB=q+1\), so \(K=4h-1-3q(q+1)=q\). These are candidate quotient counts only. The existence of a free graph with these counts is a separate problem.

This leaves the general two-orbit question open. [39, Theorem 3](../astra_datg39_directed_nonabelian_harmonic_analysis_uncertainty_allq/report.md) excludes Abelian two-orbit actions, cross masks factoring through a common Abelian quotient, and the product-growth cases in its (7).


### 7.5. The same two laws in the local tests

The following bounds record how the failure margin enters several other tests. Put \(b=\max_i w_i\). For a root \(r\), let \(\nu_r\) be the fractional packing number of open rows centered in the closed forward ball of radius \(q-1\), with unit capacity per head. Let \(\rho_r\) be the least possible maximum omission probability off \(r\) in a random induced DAG containing \(r\). Write \(f=\vec\chi_f(D_*)\) for the minimum total weight of an induced-DAG cover with each vertex covered to weight at least one. Then
\[
 \nu_r\le\frac{q(1-w_r)}{v-b},\qquad
 \rho_r\ge\frac{v-b}{q(1-w_r)},\qquad
 f\ge\max\left\{\frac{q+1}{q-\epsilon},\
                   1+\frac{v-b}{q(1-b)}\right\}.                 \tag{P10}
\]
If \(r\) uniquely maximizes \(w\), the bound on \(\rho_r\) is strict. All assertions hold on reversal with \(p\).

*Proof.* Every eligible row misses the root by girth and has open mass \((v-w_i)/q\ge(v-b)/q\). Multiplying by the packing coefficients proves the first bound, as in [9, Proposition 10.1](../astra_datg9_directed_sheaves_and_gammoids_allq/report.md). A sampled DAG containing \(r\) has a sink \(X\). Its complement contains \(O(X)\), so the expected omitted mass is at least \((v-b)/q\) and at most \(\rho_r(1-w_r)\) for an optimal law. At equality, positivity forces the complement to equal \(O(X)\), the sink to be a maximizer, and all other vertices to have the same omission probability. If \(r\) is the unique maximizer, the complement is fixed and nonempty but misses every predecessor of \(r\), impossible.

Normalize an optimal fractional cover to a probability. The omission bound is \(\rho=1-1/f\). Conditioning on containing a specified root gives \(\rho_r\le\rho/(1-\rho)=f-1\). Also for an unconditioned sampled sink \(X\), the event \(X=i\) implies omission of a fixed successor of \(i\), hence \(\Pr(X=i)\le\rho\). No empty set is needed in an optimum. Consequently \(v=\mathbb E[w_X+q w(O(X))]\le(q+1)\rho\), giving the other bound as in [48, Theorem 4](../astra_datg48_directed_coloring_dichromatic_sperner_netcoding_allq/report.md). \(\square\)

In particular every root with \(w_r>b-\epsilon\) has a fractional obstruction and fails the rooted DAG test. At such a root the integral cover of demand \(j\) still costs at least \(jq\) for \(j=1,2,3\) by [22, Theorems 2.1–2.2](../astra_datg22_multicover_trace_hypergraphs_and_minimal_rigidity_allq/report.md). Indeed failure requires \(q>2\), since for \(q=2\) orientation gives \(w^\top Mw\le(\sum_iw_i)^2\) for every law. Clearing a rational optimal fractional cover supplies a violating demand, necessarily at least four. This is a restriction on a *rooted* denominator. It is independent of the marked denominator argument of §7.3.

For deletion of a vertex \(i\), take a dual on the remaining vertices and extend by \(u_i=0\). Then \(N^\top u=t e_i-z\) with \(z\ge0,\ z_i=0\) and \(t>0\) by pairing with \(w\). Hence simultaneously for all \(k\)
\[
 tT_{ik}\ge\sum_{j\ne i}z_jT_{jk},\qquad
 tT_{ii}=\sum_{j\ne i}z_jT_{ji}.                               \tag{P11}
\]
If \(T_{ii}=0\), off-diagonal positivity forces \(z=0\) and the normalized row of \(T\) is the unique deletion dual. Otherwise the numbers \(z_jT_{ji}/(tT_{ii})\) give the *same* probability in every complementary-minor inequality of [19, Theorem 16](../astra_datg19_polyhedral_tropical_ehrhart_lorentzian_allq/report.md). Reversal couples the second collection to the first by transposition.

### 7.6. Further simultaneous exclusions and their scope

Here are additional consequences by direct application of the cited theorems. Every sufficient weighted test in this report must fail in both orientations, since (P2) gives strict violations in both. This quantifier applies to the whole sufficient hypothesis in each case.

* **Order and width.** [22, Theorem 7.3](../astra_datg22_multicover_trace_hypergraphs_and_minimal_rigidity_allq/report.md) gives \(n\ge g+\lceil2g/3\rceil\). The number of degree-one tails is at most \(q-1\), with a private head on each such arc. Indeed antichains make degree one at either end equivalent to degree one at the other, and \(q\) private rows together with one other row would be disjoint and supply a uniform dual. [35, Theorem 2](../astra_datg35_directed_model_theory_twin_width_wl_ultraproducts_allq/report.md) gives lower bounds of two on directed twin-width, directed treewidth and the maximum directional binary cut rank minimized over subcubic decompositions, three on underlying treewidth, Kelly-width and DAG-width in its conventions, and four on maximum underlying degree. These are fixed lower bounds.
* **Paths and topology.** The common-successor nerve fails the circular representation and 1-Leray tests of [5, Theorems 3.1 and 4.1](../astra_datg5_dowker_nerve_equivariant_topology_allq/report.md). There is no strictly positive ordered functor of [20, Theorem 9](../astra_datg20_directed_homotopy_dspaces_fundamental_cat_allq/report.md). Even the subspace generated by path-minus-shortcut chains through length \(q\) contains a nonzero nonnegative circulation. Indeed a positive annihilator would give positive real lengths agreeing on each shortcut. Choosing a longest exit at each vertex gives disjoint rows on every window of \(q\) successive tails, since a repeated head would give a strictly longer shortcut. On a periodic orbit of the choices the \(q\) rows miss their starting vertex, so summing these windows supplies a dual. Separation of that subspace from the probability simplex now proves the claim, and the generators have zero boundary. The recursive positive-cone certificate of [32, Theorem 7](../astra_datg32_derived_directed_sheaves_and_categorified_allq/report.md) fails at every rank, including two. Mere existence of a flat diagram is vacuous here, since the same strictly positive stochastic rank-one projection on a two-dimensional space can be used on every arc.
* **Representation and mutation.** [36, Theorems 6–7](../astra_datg36_directed_representation_theory_quivers_king_stability_allq/report.md) forces a bypass with an external arrow into its first interior vertex, wildness of the path algebra truncated at length \(g\) over an algebraically closed field, and a proper induced subgraph with hereditary Tits form negative somewhere on nonnegative integer vectors. [43, Theorems 5 and 7](../astra_datg43_total_positivity_talaska_immanants_quiver_mutation_allq/report.md) rules out an admissible quasi-Cartan companion and finite mutation class. Any reddening word has length at least \(n+q\).
* **Cycles and spectral tests.** By (P3) and [46, Theorem 5](../astra_datg46_kippenhahn_numerical_ranges_crouzeix_allq/report.md), every \(D_*-r\) has \(0\in\Lambda_{\lfloor q/2\rfloor}(I+qA[D_*-r])\) and has \(-1/q\) in the adjacency numerical range in every positive diagonal metric. The complement of the forward ball of **positive** lengths through \(q\) is exactly \(\{r\}\). By [45, Theorem 6](../astra_datg45_directed_statistical_mechanics_cluster_leeyang_lll_allq/report.md), some induced set in which every pair belongs to a common simple directed cycle fails closed Shearer membership at activities \((q/(|C|-1))^{|C|}\). This does not assert that the whole vertex set is pair-covered.
* **Dual tests and entropy.** Every successful choice of head-cover data in [49, Theorem 7](../astra_datg49_discrete_convex_analysis_murota_submodular_flows_allq/report.md) or of the local product and trace data in [50, Theorems 6–7](../astra_datg50_directed_braids_yang_baxter_quandles_skew_braces_allq/report.md) would contradict (P2). In the notation of [21, Theorem 2.3](../astra_datg21_channel_entropy_renyi_information_allq/report.md) and [52, Theorem 7](../astra_datg52_directed_quantum_info_nonlocal_games_npa_allq/report.md), \(2\le r(D_*)<q\) and \(e^{\Gamma_a}\le r(D_*)\) for every block size. The unique optimal triple at the critical coefficient uses the equalizers at that coefficient, which need not be \(w,p\).

Finally, two-sided irregularity alone gives no commutator calculation. **If** \(A\) were normal, the diagonal of \(AA^\top=A^\top A\) would give equal in- and outdegrees vertex by vertex. Therefore \(A-A^\top\) annihilates \(\mathbf1\), and by commutation annihilates every \(A^j\mathbf1\). Its kernel would have dimension at least two by irregularity. It would also contain \(M^{-1}\mathbf1\), giving \(w=p\) by (P2). These are conditional restrictions. [2, §8](../astra_datg2_nonnormal_operator_resolvent_lovasz_allq/report.md) leaves ordinary normality open, and the transfer to strong prime nonnormal failures in [18, Theorem 7.2](../astra_datg18_directed_expanders_mixing_cutoff_allq/report.md) changes the graph. No exclusion of normality for the same minimum follows from that transfer.

### 7.7. A simultaneous simplex of deletion laws

There is a further consequence of retaining all the prices in (P11). It applies even under induced minimality. For each \(i\) choose **independently** any probability \(u^i\) in \(\mathcal P_{V\setminus\{i\}}\), extended by zero. Put these rows in \(U\). Write \(t_i=q u^i(I_i)-1\), \(D_t=\operatorname{diag}(t_i)\), and \(Z_{ij}=1-(M^\top u^i)_j\) off the diagonal, \(Z_{ii}=0\).

**Theorem P.** Every such \(U\) is invertible, with determinant of the same sign as \(\det N\). Every resulting simplex contains the **same** \(p\) in its relative interior. More precisely,
\[
 \begin{split}
 U N&=D_t-Z,\qquad
 p^\top=\gamma^\top U,\qquad
 \gamma^\top=\epsilon\mathbf1^\top(D_t-Z)^{-1},\\
 \gamma_i&\ge\epsilon/t_i\ge\epsilon/(q-1),\\
 p_j&\ge\epsilon\sum_{i\ne j}\max_{u\in\mathcal P_{V\setminus\{i\}}}
              \frac{u_j}{q u(I_i)-1}.
 \end{split}                                                     \tag{P12}
\]
In particular **any** choice of supports admits a system of distinct representatives, automatically without fixed points. These conclusions also hold after exchanging \(p,w\) and reversing all arcs.

**Proof.** The first identity is entrywise. Multiplication by \(w\) gives \(t_i w_i=\epsilon+(Zw)_i\), so \(0<t_i\le q-1\). The nonnegative matrix \(D_t^{-1}Z\), conjugated by the diagonal of \(w\) with the inverse on the left, has all row sums strictly below one. Its geometric series converges, and \(\det(I-sD_t^{-1}Z)\) remains positive for \(0\le s\le1\) since it starts positive and cannot vanish. Thus \(\det(D_t-Z)>0\) and \((D_t-Z)^{-1}\ge D_t^{-1}\) entrywise. The determinant assertion follows, and \(T=(D_t-Z)^{-1}U\) gives (P12) since \(p^\top=\epsilon\mathbf1^\top T\). The coefficients sum to one by testing on \(\mathbf1\). For each fixed \(j\) optimize the choices independently, using compactness and strict positivity of the denominators. A nonzero term of the determinant expansion supplies the representatives. \(\square\)

Thus one can use extremal singleton head-cover data from 49 on **different** deletions for each coordinate. To optimize a quotient in (P12), replace \(u\) by \(a=u/(q u(I_i)-1)\). The exact linear constraints are \(a\ge0,\ a_i=0,\ q a(I_i)-a(V)=1,\ (M^\top a)_j\le a(V)\) for \(j\ne i\), with inverse \(u=a/a(V)\). Summing (P12) over \(j\) bounds \(\epsilon^{-1}\) below by the sum of the separately optimized terms. The same construction works with any nonempty face of each deletion polytope, including the optimizing faces of (B4).

For comparison, the exact simultaneous arc and trace tests from [22, Theorems 8.1, 9.1 and 9.2](../astra_datg22_multicover_trace_hypergraphs_and_minimal_rigidity_allq/report.md) use this same \(T\). A nonnegative deletion \(0\le F\le A\) leaves a strict witness exactly when \(\rho(qTF)<1\). Indeed if \(Nw'-qFw'>0\), multiplication by \(T\) gives \(w'>qTFw'\), and otherwise the geometric series at radius below one constructs a witness from \(T\mathbf1\). For a safe insertion set \(S\) of heads in row \(i\), rank-one inversion gives
\[
 T'_{ab}=T_{ab}-
       \frac{qT_{ai}\sum_{y\in S}T_{yb}}{1+q\sum_{y\in S}T_{yi}}\ge0 .
                                                                 \tag{P13}
\]
The sign uses global minimum order. Every subset of the missing heads at reverse distance \(q\) is safe, since a simple cycle uses at most one new arc. In particular \(T_{aa}=0\) prohibits every safe insertion avoiding \(a\). For any forward and reverse feasible rooted packings \(\ell,k\) of masses \(\nu,\mu\), the unused capacities \(D=\mathbf1-A^\top\ell,\ E=\mathbf1-Ak\) are coupled by
\[
 q^2D^\top T E=
 ((q-\nu)\mathbf1+\ell-N^\top\ell)^\top T
 ((q-\mu)\mathbf1+k-Nk).                                        \tag{P14}
\]
This is obtained by substitution. At roots \(r,s\) the left side is at least \(q^2T_{rs}\) since \(D\ge e_r,E\ge e_s\). Taking optimal packings permits using all the price restrictions of (P10) at the same time.

## 8. Exactly what simultaneous orientation blindness can mean

A blanket indistinguishability theorem for **all** the data of 1–50 and 52, with different values of (1), is impossible. The stable directed color counts alone determine the value by §4.1. More explicitly, with \(B_{ij},m_i\) as in §7.3, it is the value of the matrix
\[
                (I+qB)\operatorname{diag}(1/m_i).                 \tag{8}
\]
Against cell masses this gives exactly the scores of the cell-constant law. Also the full labeled directed cut function on a known oriented shadow supplies degree imbalance, and some of the cited data contain the adjacency itself. One must specify what has been forgotten.

### 8.1. An exact ambiguity theorem

Keep the labeled undirected edge set of a strong orientation, and the family of **edge sets** of all simple directed cycles, without a direction of traversal. Put edges in the same equivalence class if linked by a sequence of such cycles with consecutive cycles sharing an edge. Write \(b\) for the number of edge classes.

**Theorem D.** Exactly \(2^b\) strong orientations have these data, obtained by independent reversal on the classes. For a shadow remaining connected after deletion of any one vertex and of order at least three, \(b=1\). In that case add **all** the following data simultaneously.

* Every symmetric cut cost on labeled edges, and the sum \(d(i,j)+d(j,i)\) for every pair, also with arbitrary common positive edge lengths.
* Every induced acyclic set, every vertex or edge cycle-modulus problem with arbitrary specified costs, and all feasible cycle-packing load vectors with coordinates indexed by vertices or undirected edges.
* On every induced restriction, all principal characteristic polynomials of the adjacency and score, their singular values and the spectra of their Hermitizations. One may insert arbitrary real edge weights and diagonal potentials shared between the orientations.
* All GLMY path-chain Hodge spectra with the ordinary path inner products, all dimensions of magnitude homology by length, and all spectra for averaged tensor ensembles of the edge projections in 52.
* Given a full-support irreducible walk with stationary law \(\pi\), its labeled stationary law, diagonal return probabilities at all times and all disjoint-set capacities, allowing the corresponding time-reversed walk in the other orientation.

These data still leave exactly two labeled possibilities. One direction bit on any edge is necessary and sufficient for orientation recovery. It can be necessary even to decide \(v=1\) versus \(v<1\) on strong prime nonnormal graphs. The separation concerns equality versus slack. Both graphs satisfy CH.

**Proof.** Every edge is on a directed cycle by strength. For the same simple cycle edge set to remain directed, all its edges must change together or none can change. Conversely any undirected simple cycle already lies in one class. To see this, orient coordinates according to the given digraph. Its signed incidence-nullspace of edge vectors is spanned by directed cycles. Indeed summing a directed cycle through each edge gives a strictly positive circulation. Add enough of it to any signed circulation to obtain a nonnegative one. Follow positive flow to a cycle and subtract the minimum along that cycle until there is none. This decomposes each nonnegative circulation. Restriction of any circulation to a class therefore remains a circulation. Apply this to the signed vector of the undirected simple cycle. A nonempty proper subset of its edges has a vertex of degree one and cannot support its restriction. Thus reversing classes preserves the entire list of directed cycles without creating new ones. It preserves strength since the shadow is connected and every edge still has a directed return. This proves the count. In a shadow without a cut vertex any two incident edges lie on a common undirected cycle by connecting their other endpoints away from the shared vertex. Connectivity now gives one class.

For a single class the two orientations are transposes. Paths reverse, cuts with no preferred direction agree, and all cycle load conditions are literally the same inequalities. Transposition preserves the characteristic polynomial and singular values, and interchanging the two halves conjugates a Hermitization to the reversed one. Path reversal in degree \(k\) with sign \((-1)^{k(k+1)/2}\) intertwines the alternating deletion boundaries, since the order of the \(k+1\) faces reverses. It preserves irregular paths and carries the subspace of allowed chains with allowed boundary onto its counterpart. It is isometric, so it intertwines the adjoints and Laplacians. The same argument works for the length-preserving differential of magnitude chains, because reversed distances agree with the original in opposite order. The projection onto \((e_x+\mathrm i e_y)/\sqrt2\) becomes its complex conjugate after reversal. Tensor products and their real probability mixtures transform by one global conjugation and have identical spectra.

For a stochastic transition matrix \(P\), reverse with \(\widehat P_{ij}=\pi_jP_{ji}/\pi_i\). Stationary path weights agree on reversal by cancellation. This gives the diagonal return assertion. Define the \(S,T\) capacity as the stationary mass of paths starting in \(S\) whose next visit at positive time to \(S\cup T\) is in \(T\), for disjoint nonempty sets. Reversing these paths gives the opposite capacity for the reversed walk. The two directions of capacity agree in each walk, since successive visits to \(S\cup T\) switch sides in alternating directions. More explicitly their counts in a finite trajectory differ by at most one, and ignoring the last unfinished excursion changes a count by at most one. Divide expectations by trajectory length and use stationarity.

For sharpness take the example of [52, Theorem 9](../astra_datg52_directed_quantum_info_nonlocal_games_npa_allq/report.md), with subscripts modulo \(g\),
\[
 O(c_i)=\{c_{i+1},a_{i+1}\},\quad
 O(a_i)=\{c_i,c_{i+1},b_{i+1}\},\quad O(b_i)=\{c_i,c_{i+1}\}.       \tag{9}
\]
The centers form a cycle reaching and reachable from all vertices. Only acyclic moves stay in a phase and all other moves advance one. The shadow has no cut vertex since each noncenter attaches to two consecutive centers. The degrees of \(b_i\) differ. A proper nonsingleton module has a common outside predecessor and successor. Consecutive centers have no common successor. The remaining possible pairs from a single row are \((c_{i+1},a_{i+1}),(c_{i+1},b_{i+1}),(c_i,b_{i+1})\), distinguished respectively by \(b_i,c_i,b_i\) as outside predecessors. Reversal preserves primality. On the three types the matrix of (8), multiplied by \(g\), is
\[
                 \begin{pmatrix}g&q&0\\2q&1&q\\2q&0&1\end{pmatrix}.
\]
The first unit vector works on both sides at value \(g\) before division. For its transpose the column and row laws \((q-1,q,0)/(2q-1)\) and \((0,q,q-1)/(2q-1)\) give opposing bounds \(q^2/(2q-1)\) by multiplication. The values are therefore \(1\) and \(q^2/((2q-1)g)<1\). On this pair the ambiguity persists for the combined information above. \(\square\)

A directed cut with its sign retained is different. The difference between outgoing and incoming cut size equals the sum of outdegree minus indegree on the shore, by canceling internal arcs. A single unbalanced vertex therefore selects the orientation when \(b=1\). On an Eulerian orientation neither signed cut size separates its reversal, because each equals half the undirected size. This identifies the missing datum for this particular list without attributing the loss to every cut method.

## 9. Three questions with exact failure tests

1. **One coordinate.** On graphs satisfying weighted CH hereditarily, is \(Q_1\) true? A negative answer requires a Hermitian matrix on the original vertices, with no second coordinate for (A3). A positive answer on this domain would characterize a boundary of the quantum method. It would not alone establish CH on graphs outside the domain.
2. **Two equitable cells.** Is there no free strong digraph with two independent equitable cells, both neighborhood antichains, diameter \(q\), and the integer conditions (P7)–(P9) with \(K=q\)? Such a graph would itself violate weighted CH by the positive two-cell solution. A proof of exclusion would finish Theorem 7.2 at the remaining residue. The arithmetic family following (P9) tests where an argument using only those counts stops.
3. **A deletion at minimum weight.** Suppose a strong free graph of order greater than one has both open antichains, diameter \(q\), weighted CH on proper induced subgraphs and positive probability equalizers on both sides of (1) at a common value \(v\ge1\). Is it true in at least one orientation that some minimum-weight vertex \(x\) of the column equalizer admits
   \[
      \alpha\in\mathcal P_{V\setminus\{x\}},\qquad
      q\sum_i\alpha_i d^+(i)\le n-1\ ?                            \tag{10}
   \]
   In the opposite orientation use its own column equalizer. This asks for \(\eta_x\ge q-1\) on one specified deletion. By (B8) a positive answer would exclude every minimum weighted failure. Tight regular intervals attain the proposed degree threshold exactly. A negative instance at equality would refute this route without refuting CH.

## 10. Verification and status

The accompanying [exact verifier](verify_astra_datg60.py) uses only integers and rational numbers for the mathematics. It checks the characteristic-polynomial factorizations, the rational gap, the finite compression error budget and the interval incidence counts separately. It never builds the exponentially large graph of Theorem A or evaluates a transcendental exponential numerically. The reduction from those calculations to a strict finite Hamiltonian is the proof in §3. Small models of the same incidence pattern test the prime lifting, both saddle comparisons and the correction solve. Further checks cover the two joint certificates, directed distances and module closures, integer cut grids, the deletion simplex identities, arithmetic restrictions on the two-cell quotient and the joint orientation example. Deliberately nonfree controls used for deletion algebra are kept separate from free examples. Finite loops establish no unbounded theorem.

The finite coverage is as follows.

| Calculation | Exact instances |
|---|---|
| (A4)–(A13) | All cutoffs 2 through 64. Five evaluations for each characteristic polynomial, using a rational similarity. |
| (A3), (A9), (A17) | Cutoffs 2 through 9 with interval degrees 2, 3 and 5. The correction solve uses degree 2 and a rational test surplus. |
| (5a), (B1)–(B3) | Partition networks of orders 3 through 6 and full shore enumeration on cycles with two extra arcs for cutoffs 2 through 9. |
| (B3a)–(B3c) | Polynomial identities through cutoff 64. Graphs on 512 and 4802 vertices, including module closure from both vertex orbits in the smaller graph. |
| (B7), (B14), (P12) | Deletion algebra on deliberately nonfree cycles, the discrete cost reduction on three grids at cutoffs 5 through 10, and coordinatewise choices of deletion laws at cutoffs 5 through 10. |
| (C1)–(C3), (6) | Two choices of long path and the long chorded cycle at every cutoff 2 through 13. |
| (P7)–(P9), Theorem D | Bounded arithmetic tuples through cutoff 17, the odd arithmetic family through 201, the two orientation laws through cutoff 12 and all 64 orientations of two triangles sharing a vertex. |

From the repository root run

~~~bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg60_grand_50pillar_synthesis_and_allq_strike3/verify_astra_datg60.py
~~~

**Status.** The coherent sufficient condition fails for every \(q\ge2\) and every block dimension at least two, including on weighted-CH graphs. The proof does not decide the unrestricted single-coordinate inequality. The exact equivalences and the separation table concern specified predicates. Several other implications remain undecided. No simultaneous blindness claim applies to data that already determine the game. **Unrestricted weighted and literal all-\(q\) Caccetta–Häggkvist remain open.**
