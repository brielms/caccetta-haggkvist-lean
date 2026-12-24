# DATG Lean Theorem Catalog (`namespace DATG.Capstone`)

Stage 2 modularization of the 36,408-line monolith `LeanCH/DATG/Capstone.lean` (`592de07`) into **12 zero-`sorry`, zero-warning reusable library modules** plus a **251-line thin `Capstone.lean`**, adding Carbon's `DATG v10-HR` half-radius module `HalfRadius.lean` (`§5.15`) and the **4 modular Wave 10 leaf modules** (`§5.16`: `AutoReversalL02.lean`, `MEQC2AndLinialShoshani.lean`, `SkewPencilAndDeletion.lean`, `MultiRootBounds.lean`).

All declaration names remain verbatim in `namespace DATG.Capstone` (100% backwards-compatible; 16 internal helper declarations had `private` removed solely for cross-module visibility).

## Module Inventory & Compile Verification

| # | Module | Lines | Source Range / Origin | Direct Imports | Compile Status | Time | External `.olean` |
|---:|---|---:|---|---|---|---:|---:|
| 1 | [`Core.lean`](Core.lean) | 4,096 | `§§1–4` (lines `1–4095` minus `import OAI`) | `Mathlib` | `rc=0`, 0 warnings | `276s` | `22.42 MB` |
| 2 | [`HodgeAndFredholm.lean`](HodgeAndFredholm.lean) | 7,217 | `§§5.1–5.5` (lines `4096–11298`, unused `push_cast` removed) | `LeanCH.DATG.Core` | `rc=0`, 0 warnings | `83s` | `33.35 MB` |
| 3 | [`OAIAndMinimalCE.lean`](OAIAndMinimalCE.lean) | 4,037 | `§§5.6–5.8` (lines `11299–15320`) | `LeanCH.DATG.HodgeAndFredholm`, `OAI.Combinatorics.SecondNeighborhood.Main` | `rc=0`, 0 warnings | `68s` | `14.01 MB` |
| 4 | [`GapComplex.lean`](GapComplex.lean) | 7,443 | `§§5.9–5.11` (lines `15321–22749`) | `LeanCH.DATG.OAIAndMinimalCE` | `rc=0`, 0 warnings | `70s` | `25.99 MB` |
| 5 | [`AllQTower.lean`](AllQTower.lean) | 5,388 | `§5.12` (lines `22750–28123`) | `LeanCH.DATG.GapComplex` | `rc=0`, 0 warnings | `54s` | `21.43 MB` |
| 6 | [`AllQOAIAndL02.lean`](AllQOAIAndL02.lean) | 3,233 | `§5.13` (lines `28124–31342`) | `LeanCH.DATG.AllQTower` | `rc=0`, 0 warnings | `39s` | `7.45 MB` |
| 7 | [`CayleyPBAndL03.lean`](CayleyPBAndL03.lean) | 4,916 | `§5.14` (lines `31343–36244`) | `LeanCH.DATG.AllQOAIAndL02` | `rc=0`, 0 warnings | `38s` | `15.46 MB` |
| 8 | [`HalfRadius.lean`](HalfRadius.lean) | 1,263 | `§5.15` *(Carbon `DATG v10-HR`)* | `LeanCH.DATG.AllQOAIAndL02` | `rc=0`, 0 warnings | `30s` | `2.72 MB` |
| 9 | [`AutoReversalL02.lean`](AutoReversalL02.lean) | 1,586 | `§5.16` *(NEW — Wave 10 auto-reversal `L02(q)`)* | `LeanCH.DATG.CayleyPBAndL03` | `rc=0`, 0 warnings | `46s` | `4.75 MB` |
| 10 | [`MEQC2AndLinialShoshani.lean`](MEQC2AndLinialShoshani.lean) | 2,428 | `§5.16` *(NEW — Wave 10 `EQC(2)` & `E_{1/2}`)* | `LeanCH.DATG.HalfRadius` | `rc=0`, 0 warnings | `45s` | `8.71 MB` |
| 11 | [`SkewPencilAndDeletion.lean`](SkewPencilAndDeletion.lean) | 2,082 | `§5.16` *(NEW — Wave 10 2D pencil & deletion)* | `LeanCH.DATG.HalfRadius`, `LeanCH.DATG.CayleyPBAndL03`, `LeanCH.DATG.MEQC2AndLinialShoshani` | `rc=0`, 0 warnings | `30s` | `5.52 MB` |
| 12 | [`MultiRootBounds.lean`](MultiRootBounds.lean) | 2,322 | `§5.16` *(NEW — Wave 10 `MR-1`–`MR-6`)* | `LeanCH.DATG.CayleyPBAndL03` | `rc=0`, 0 warnings | `63s` | `14.72 MB` |
| — | [`Capstone.lean`](Capstone.lean) | 251 | `§6` (6 prior + 1 new `done` open goal) | All 12 modules above | `rc=1` (7 exact `done` errors, 0 warnings) | `23s` | — |

> Verification standards: zero `sorry`, zero `admit`, zero `native_decide`, zero custom `axiom`, zero `maxHeartbeats` overrides across all 13 files. All 29 theorems/lemmas in `HalfRadius.lean` and all **80 public theorems/lemmas** across the 4 new Wave 10 modules (`AutoReversalL02`: 24, `MEQC2AndLinialShoshani`: 17, `SkewPencilAndDeletion`: 16, `MultiRootBounds`: 23) are verified via `#print axioms` strictly within `[propext, Classical.choice, Quot.sound]`. *(Pre-existing `Try this: ring_nf` info messages appear in `Core`, `HodgeAndFredholm`, and `GapComplex` with zero warnings.)*

## Import DAG

```mermaid
flowchart TD
  Mathlib["Mathlib"] --> Core["Core.lean (§§1–4)"]
  Core --> HF["HodgeAndFredholm.lean (§§5.1–5.5)"]
  HF --> OAI["OAIAndMinimalCE.lean (§§5.6–5.8)"]
  OAIVendor["OAI.Combinatorics.SecondNeighborhood.Main"] --> OAI
  OAI --> GC["GapComplex.lean (§§5.9–5.11)"]
  GC --> AQT["AllQTower.lean (§5.12)"]
  AQT --> AQO["AllQOAIAndL02.lean (§5.13)"]
  AQO --> CPB["CayleyPBAndL03.lean (§5.14)"]
  AQO --> HR["HalfRadius.lean (§5.15)"]
  CPB --> ARL["AutoReversalL02.lean (§5.16 NEW)"]
  HR --> MEQ["MEQC2AndLinialShoshani.lean (§5.16 NEW)"]
  HR --> SPD["SkewPencilAndDeletion.lean (§5.16 NEW)"]
  CPB --> SPD
  MEQ --> SPD
  CPB --> MRB["MultiRootBounds.lean (§5.16 NEW)"]
  CPB --> Cap["Capstone.lean (§6 Open Goals 1–7)"]
  HR --> Cap
  ARL --> Cap
  MEQ --> Cap
  SPD --> Cap
  MRB --> Cap
```

## Public Theorem & Definition Highlights by Module

### 1. `Core.lean` (45 defs, 16 theorems)
Canonical foundations (`OrientedDigraph`, `LiteralCH3`, `LiteralAllQCH`, `SoftKernel`, `WeightedCH3`, `WeightedAllQCH`, `SharpCubicHolds`, `FredholmBinomialHolds`, `cutObjective`, `PureCutUniformDescent`), Master Closure Bridges (`fredholm_q3_iff_sharp_cubic`, `fredholm_binomial_implies_weighted_allQCH`, `sharp_cubic_zeroDiag_implies_strict_CH3`, `sharp_cubic_implies_literal_CH3`, `fredholm_binomial_zeroDiag_implies_strict_allQCH`, `fredholm_binomial_implies_literal_allQCH`, `fredholm_appell_derivative`, `fredholm_binomial_rank1_allQ`), Turn 56 engine (`exact_pointwise_price_cap`, `uniform_reverse_degree_law`, `interacting_block_copositivity`, `interacting_pair_beats_independent`, `allQ_scalar_transfer`, `allQ_tight_substitution_repulsion`), and `DATG_CH3_MasterFrontier`.

### 2. `HodgeAndFredholm.lean` (42 defs, 55 theorems)
Minimal weighted `CH(3)` CE definitions & bridges (`OrientedDigraph.secondOutNbrs`, `WeightedCH3CE`, `MinimalWeightedCH3CE`, `no_minimal_weighted_CE_implies_literal_CH3`, `minimal_weighted_CE_second_nbr_and_eight_ninths`, `weighted_second_nbr_closes_literal_CH3`, `p_weighted_second_nbr_closes_literal_CH3`), Hodge/sharp-cubic walls (`hodge_theorem1_identities`, `sharp_cubic_of_gap_triple_zero`, `sharp_cubic_of_high_gap_var`, `sharp_cubic_of_symmetric_le_third`, `weighted_bochner_weitzenbock`), Fredholm 5-cutoff equivalence (`fredholm_five_cutoff_equiv`, `fredholm_five_cutoff_supercritical_allQ`), pure cut-game descent bridges (`pure_cut_descent_implies_weighted_allQCH`, `pure_cut_descent_implies_strict_allQCH`), `sharp_cubic_residual_implies_literal_CH3`, `sharp_cubic_rowScaledBinary_s54_implies_literal_CH3`, and universal resolvent accretivity (`universal_resolvent_accretivity`, `universal_resolvent_accretivity_z3`, `universal_resolvent_accretivity_z4`).

### 3. `OAIAndMinimalCE.lean` (13 defs, 38 theorems)
Direct vendored `OAI` Seymour bridge (`weighted_seymour_second_neighborhood`, `weighted_oai_triangle_free_row_le_one`, `weighted_eulerian_ch3_closed_via_OAI`, `regular_ch3_closed_via_OAI`), equalizer split & unified coffee drop (`ctOp`, `phiUSC`, `phiUSCVec`, `phiUSCVecPlus`, `neon_thm61_equalizer_split_and_lifted_energy`, `phiUSC_eq_two_T3_sub_sq_of_rowEqualized`, `phiUSCVec_nonneg_of_gap_ge_third`, `phiUSCVec_nonneg_of_psd_gap`, `phiUSCVec_spectral_shift_bound`, `curl_interpolation_exact_identity`), saturated-prime-minimal `CH(3)` CE reduction (`IsSaturatedTF`, `IsPrimeDigraph`, `HasNoSinkCut`, `no_saturated_prime_minimal_CH3_CE_implies_literal_CH3`, `minimal_weighted_CE_strict_irregularity`, `isSaturatedTF_secondOutNbrs_eq_gapNbrs`, `saturated_prime_minimal_CE_strict_gap_product`), and signless-Laplacian defect bounds (`astra3_bilateral_lock_identity`, `astra3_bilinear_directed_cubic_identity`, `signless_laplacian_exact_residual`, `sl_defect_two_thirds_bound`).

### 4. `GapComplex.lean` (35 defs, 63 theorems)
Ordered gap predicates (`OrientedDigraph.isGap`, `gapCount`, `OrientedDigraph.gapMat`), block-matrix cochain complex (`BlockMat`, `stackedGapMap`, `stackedGapMap4`, `gapComplexH1`, `sandwich_double_factorization`, `abstract_half_codomain_kernel_bound`, `deterministic_half_codomain_kernel_bound`, `four_vector_gap_complex_exact_cohomology`, `four_vector_gap_complex_hall_deficit_bound`), bilateral equalizer & coupling-cone congruence (`bilateral_equalizer_quad_identity`, `coupling_cone_congruence_one`, `minimal_weighted_CE_exists_bilateral_equalizer`, `minimal_weighted_CE_exists_nonneg_coupling`, `minimal_weighted_CE_delta_lt_0023880349`, `coupling_cut_cardinality_bound`), and median-order laws (`exists_weighted_median_order`, `median_left_move_ineq`).

### 5. `AllQTower.lean` (25 defs, 31 theorems)
Distance strata (`OrientedDigraph.hasWalkBool`, `OrientedDigraph.distStratum`, `OrientedDigraph.cumBall`, `OrientedDigraph.farGap`, `OrientedDigraph.twoStepGap`), abstract 4-partite relation complex (`four_partite_relation_complex_exact_cohomology`, `shrunk_N2_codomain_four_vector_complex`, `four_partite_hall_deficit_bound`), Carbon's all-`q` homological tower (`allQ_distance_strata_tower_bound`, `allQ_bilateral_equalizer_tower_identity`), balanced middle-gap bounds, and all-`q` coupling cone (`WeightedAllQCHCE`, `MinimalWeightedAllQCHCE`, `coupling_cone_congruence_allQ`, `minimal_weighted_allQ_CE_exists_nonneg_coupling`, `det_one_add_m_adjMat_ne_zero`).

### 6. `AllQOAIAndL02.lean` (29 defs, 25 theorems)
Generic walk/ball relations (`HasWalkRel`, `NoCycleLeRel`, `relImage`, `relBall`, `relShellUnion`, `OrientedDigraph.kOutBall`, `OrientedDigraph.kStrictBall`, `OrientedDigraph.kInBall`, `OrientedDigraph.kOutImage`, `OrientedDigraph.kInImage`, `OrientedDigraph.kOutShellUnion`, `SubsetDeficitK`, `StrictSubsetGrowthK`), all-`k` `OAI(k)` reduction (`L16-T4`: `oaiK_implies_weightedCH_k`, `oaiK_implies_weightedEulerianCH_succ`, `weighted_oaiK_ce_exists_unweighted_minimal_subsetDeficitK`, `subsetDeficitK_implies_transitiveBlowup_strictSubsetGrowthK`, `no_strictSubsetGrowthK_implies_literalAllQCH`, `no_strictSubsetGrowth3_implies_literalCH3`), dyadic `OAI-Pow` (`dyadic_oai_pow_bound`, `ttFree_outRegular_weighted_CH4`, `ttFree_regular_weighted_CH5`), and all-`q` `L02(q)` theorems (`l02_allQ_iff_all_scaling_matrix_game`, `l02_allQ_mutual_information_identity`, `l02_allQ_matrix_packing_closure`).

### 7. `CayleyPBAndL03.lean` (19 defs, 29 theorems)
Shift-symmetric Abelian Cayley closure (`iterSumset`, `sumsetUnion`, `shiftSym_abelian_cayley_l02_and_weighted_CH_allQ`, `universal_kl_B_eq_I_and_pi`), `QFree(m)`-preserving `OAI(k)` reduction & Wave 9 structure (`oaiK_reduction_preserves_qfree`, `qfree4_no_strictSubsetGrowth3_implies_weightedEulerianCH4`, `dyadic_weighted_oai_strictSubsetGrowth`, `minimal_oaiK_ce_hall_circuit`, `allK_sliding_window_concavity`, `qfree4_oaiPow_diam3_exclusion`, `qfree4_two_sided_arc_seeded_oai_invariant`, `mersenne_collapse_tower_allQ`, `pruning_vm_conservation_law`), `PB(2)` (`weighted_pb2_and_sullivan1_all_tournaments`, `pb2_adom_decomposition_and_adomFree_closure`, `vertexTransitive_weighted_pb_pow2_and_lexSub`, `exact_weighted_two_path_bilinear_identity`, `two_relation_commuting_square_pruning`), and `L03(q)`.

### 8. `HalfRadius.lean` (9 defs, 20 theorems — NEW, Carbon `DATG v10-HR`)
| Theorem / Definition | Summary |
|---|---|
| `OrientedDigraph.twoBallMat`, `twoStepGapMat`, `mAvg3Mat`, `b3Mat`, `twoBallCount`, `IsEulerian` | Canonical `H_2`, `N_2`, `M_avg^(3) = 2A - Aᵀ - ½(N_2 + N_2ᵀ)`, `B_3 = I + 3A`, `|H_2|`, and unweighted Eulerian predicates |
| `WeightedEQC2`, `UnweightedEulerianEQC2`, `indepBlowup` | `EQC(2)` predicates on `QFree(m)` and independent-set blowup `D[K̄_{m_1}, …, K̄_{m_s}]` |
| `qfree4_half_radius_matrix_bound` (`v10-B1`) | On `QFree(4)`, `H_2(i,j) + H_2(j,i) ≤ 1` for `i ≠ j` |
| `qfree4_half_radius_quadratic_bound` (`v10-B1`) | On `QFree(4)` and `x ∈ Δ_n`, `∑ x_i² + 2 xᵀ H_2 x ≤ 1` |
| `qfree4_weighted_eqc2_implies_weightedEulerianCH4` (`v10-B1`) | Weighted `EQC(2)` ⇒ `∑ x_i² + 4 xᵀ A x ≤ 1` |
| `qfree4_weighted_eqc2_implies_row_le_one` | Derives `∃ i, 0 < x_i ∧ x_i + 4 x(O_i) ≤ 1` |
| `qfree4_eqc2_implies_regular_bound` | Doubly regular `QFree(4)` + `EQC(2)` ⇒ `4 d + 1 ≤ n` |
| `rat_ker_dense_in_real_ker` | Elementary elimination proof that `ker_ℚ(A)` is `ℓ_∞`-dense in `ker_ℝ(A)` |
| `rat_eulerian_dense_in_real_eulerian` | Rational probability solutions dense in `{x ∈ Δ_n : A x = Aᵀ x}` |
| `indepBlowup_not_hasDirectedCycleLe` | Independent-set blowup preserves `QFree(q_len)` |
| `unweighted_eulerian_eqc2_implies_rat_eqc2` (`v10-B2`) | Support restriction + denominator clearing + blowup reduces rational `EQC(2)` to `2|A| ≤ |H_2|` |
| `unweighted_eulerian_eqc2_implies_weighted_eqc2` (`v10-B2`) | Continuity + rational density lifts to full real Weighted-Eulerian `EQC(2)` for all `m ≥ 2` |
| `unweighted_eulerian_eqc2_implies_weightedEulerianCH4` | Chains `v10-B2` + `v10-B1`: unweighted Eulerian `2|A| ≤ |H_2|` on `QFree(4)` ⇒ Weighted-Eulerian `CH(4)` |
| `mavg3_eq_sym_add_skew`, `qfree3_mavg3_quad_eq_eqc2`, `qfree3_b3_sub_one_le_mavg3` | `M_avg^(3) = E + (3/2)(A - Aᵀ)`, `xᵀ M_avg^(3) x = xᵀ(2A - H_2)x` on `QFree(3)`, entrywise `B_3 - J ≤ M_avg^(3)` |
| `qfree3_mavg3_dual_implies_y_row_le_one`, `qfree3_mavg3_dual_implies_row_le_one`, `qfree3_mavg3_primal_implies_row_le_one` | Primal & dual `M_avg^(3)` row consequences |
| `qfree3_mavg3_le_zero_implies_weightedCH3`, `qfree3_mavg3_le_zero_implies_literalCH3`, `qfree3_mavg3_dual_le_zero_implies_literalCH3` | Closes `¬WeightedCH3CE ∧ ¬WeightedAllQCHCE 3` and unrestricted `LiteralCH3` |

### 9. `AutoReversalL02.lean` (3 defs, 24 theorems/lemmas — NEW, Wave 10 `§5.16`)
| Theorem / Definition | Summary |
|---|---|
| `HasAutoReversal`, `WeightedL02`, `WeightedCHAt` | Zero-group-theory auto-reversal (`σ` with `D.adj x u = D.adj u (σ x)`), weighted `L02(q)`, and vertex-weighted `CH(q)` predicates |
| `isAut_of_autoReversal`, `autoReversal_outNbrs_symm`, `autoReversal_rev`, `HasAutoReversal.rev`, `shiftSym_cayley_hasAutoReversal`, `autoReversal_shell_translate` | Automorphism & reversal closure, shift-symmetric Cayley embedding, and shell translation |
| `exists_stationary_dist`, `autoReversal_integral_gap_packing_allQ` (`Thm 4`) | All-`q` integral gap-packing theorem on auto-reversal `QFree(q)` digraphs (zero group theory!) |
| `autoReversal_weighted_l02_allQ`, `weighted_ch_of_l02_at_vertex`, `autoReversal_weighted_CH_allQ`, `autoReversal_WeightedL02` | Weighted `L02(q)` and weighted `CH(q)` closure for all auto-reversal `QFree(q)` digraphs |
| `lexSub_nbr_sum_decomp`, `weightedL02_lexSub_closure`, `weightedCH_lexSub_closure`, `l02_packing_lexSub_indep_closure` | Iterated `lexSub` blowup closure for weighted `L02(q)` and `CH(q)` via `P26` |
| `uniform_averaging_weighted_CH_allQ`, `vertexTransitive_isDoublyRegular`, `vertexTransitive_weighted_CH_of_order_ge`, `vertexTransitive_qfree3_weighted_CH3`, `abelianCayley_isVertexTransitive`, `abelianCayley_weighted_CH_of_order_ge` (`Thm 5a`) | Uniform-averaging weighted `CH(q)` closure for vertex-transitive & Abelian Cayley `QFree(q)` digraphs |
| `autoReversal_thm2_algebraic_immunity_ineq`, `symmetric_zeroHole_density_ceiling` (`Thm 2`) | Algebraic immunity inequality `(n - 2)² / (q(n - 2) - 2) < (n - 1) / q` (`q ≥ 3, n ≥ 5`) & zero-hole density ceiling |

### 10. `MEQC2AndLinialShoshani.lean` (7 defs, 17 theorems/lemmas — NEW, Wave 10 `§5.16`)
| Theorem / Definition | Summary |
|---|---|
| `OrientedDigraph.meqc2Psi`, `MEQC2`, `WeightedMEQC2`, `OrientedDigraph.IsAcyclic`, `OrientedDigraph.delArcs`, `OrientedDigraph.IsTransitive`, `OrientedDigraph.IsTTFree`, `OrientedDigraph.symCoreMat`, `OrientedDigraph.eLambdaMat` | `M-EQC2` deficit `ψ`, weighted/unweighted `M-EQC2`, acyclicity, arc deletion, transitivity, `TT`-free, and pure-skew symmetric-ball pencil `E_λ = E + λ(A - Aᵀ)` |
| `meqc2Psi_eq_two_arc_sub_twoBall_sub_imbal`, `meqc2_cyclic_block_embedding`, `unweighted_eulerian_eqc2_iff_meqc2`, `unweighted_eulerian_eqc2_implies_dag_meqc2`, `meqc2_implies_weightedEulerianCH4` (`E1`) | Exact finite cyclic-block equivalence `EQC(2) ⇔ M-EQC2` and Weighted-Eulerian `CH(4)` bridge via `HalfRadius` |
| `meqc2_deficit_sub_arcs`, `meqc2_L_DEL1`, `linial_shoshani_poset_large_cut`, `weighted_linial_shoshani_poset_cut` (`E2`) | `L-DEL1` arc-minimal deletion law, 6-line proof of Linial–Shoshani (2025) poset cut theorem, and weighted poset lift |
| `ttFree_weighted_eqc2`, `ttFree_qfree4_weightedEulerianCH4`, `maxDeg2_eulerian_eqc2`, `exists_cycle_of_min_outdeg_pos`, `dRegular_qfree_pred_eqc2`, `five_regular_CH4_unconditional` (`E3`) | Infinite-family closures: all `TT`-free Weighted-Eulerian `CH(4)`, `Δ ≤ 2` Eulerian `EQC(2)`, `d`-regular `QFree(d - 1)` `EQC(2)` (`d ≥ 3`), and unconditional `5`-regular `CH(4)` (`n ≥ 21`) |
| `qfree4_two_eHalf_ge`, `qfree4_eHalf_implies_ch4_and_ch3` (`E4`) | On `QFree(4)`, `2 E_{1/2} ≥ I + 3A + Aᵀ - J`, so `v(E_{1/2}) ≤ 0` simultaneously implies Weighted-Eulerian `CH(4)` and unrestricted `CH(3)` on `QFree(4)` |

### 11. `SkewPencilAndDeletion.lean` (2 defs, 16 theorems/lemmas — NEW, Wave 10 `§5.16`)
| Theorem / Definition | Summary |
|---|---|
| `OrientedDigraph.pencilMat2D`, `IsDoubleDomArc`, `IsDoubleDomClass` | 2D pencil `M(c, s) = E + cU + s(H_2 - H_2ᵀ)` and double-dominating arc/class predicates |
| `pencilMat2D_zero_eq_eLambdaMat`, `pencilMat2D_apply`, `pencilMat2D_three_halves_zero_eq_mAvg3`, `pencilMat2D_one_half_eq_pb2`, `pencilMat2D_one_neg_half_eq_oai2` | Exact specializations recovering `E_λ`, `M_avg^(3)`, `PB(2)`, and `OAI(2)` |
| `hr_t1_midpoint_schur`, `hr_t1_large_c_eqc2_bound` (`HR-T1`) | Midpoint Schur identities and exact large-`c` upper bound (`WeightedEQC2 → ∀ ε > 0, ∃ c₀, ∀ c ≥ c₀, ∀ x ∈ Δ_n, ∃ i, ((E + cU) x)_i ≤ ε`) |
| `cdd_fisher_strip_master_theorem`, `pb2_double_dom_row_elim` (`HR-T2`) | Unified `C_DD` Fisher dual theorem across the full strip `s ∈ [-1/2, 1/2], c + s ≥ 1/2`, plus Fisher-free `PB(2)` row elimination |
| `ttFree_mC_nonpos`, `vertexTransitive_mC_nonpos`, `copositive_E_mC_nonpos`, `lexSub_mC_dual_closure` (`HR-T3`) | Weighted `v(M(c)) ≤ 0` (`∀ c ≥ 1/2`) on `TT`-free, vertex-transitive, copositive-`E`, and exact `lexSub` dual closure |
| `hr_t4_arbitrary_arc_subset_deletion`, `hr_t4_unsaturated_oai_pi_contraction`, `hr_t4_maxDegOut2_closure` (`HR-T4`) | Arbitrary arc-subset deletion law (`M(c)(D) - M(c)(D \ F) ≤ (c + 1) 1_F` for `c ≥ 1`), unsaturated `OAI × Π` skew-contraction, and unweighted `Δ⁺ ≤ 2` `QFree(2)` closure |

### 12. `MultiRootBounds.lean` (1 def, 23 theorems/lemmas — NEW, Wave 10 `§5.16`)
| Theorem / Definition | Summary |
|---|---|
| `closedOutBall`, `closedOutBall_zero`, `closedOutBall_step_subset`, `closedOutBall_outNbrs_subset`, `OrientedDigraph.powerDigraph` | Closed multi-step out-balls and `m`-th power digraph `H_m(D)` |
| `mr1_strong_hall_circuit_upgrade`, `mr1_return_avoidance_allK`, `mr1_kills_minimal_non_qfree_tower` (`MR-1`) | All-`k` geometric ball expansion, return-avoidance, and arithmetic kill of `C_{d(k-1)+1}^{1..d}` |
| `mr2_acyclic_sink_tower_floor`, `mr2_power_digraph_qfree`, `mr2_composite_divisor_descent`, `mr2_composite_divisor_descent_of_literalAllQCH`, `mr2_oaiK_min_outdeg_floor` (`MR-2`) | Acyclic sink-tower floor, `m ∣ q` composite-ratio power-descent `(s, q) ↦ (ms, q/m)`, and `OAI(k)` minimum out-degree floor |
| `qfree2r_shells_nonempty`, `mr5_shell_lyapunov_step_allK`, `oaiPow_shell_sum_le`, `mr5_qfree4_oai3_exact_floor`, `mr5_jacobsthal_qfree_2r_oai3_floor`, `mr5_allK_quadratic_girth_degree_oaiK` (`MR-5`) | Shell Lyapunov step, exact all-`r` Jacobsthal floor, `QFree(4)` `OAI(3)` floor (`d_1 ≥ 9, n ≥ 39`), and all-`k` quadratic girth-degree law |
| `exists_minimal_oaiK_ce_with_max_outDeg`, `qfree4_unweighted_oai3_closed_le_38`, `regular_CH4_closed_d_le_9`, `regular_CH6_closed_d_le_4`, `regular_CH8_closed_d_le_3` | Unconditional `QFree(4)` `OAI(3)` (`n ≤ 38 ∨ Δ⁺ ≤ 8`), Regular `CH(4)` (`d ≤ 9`), Regular `CH(6)` (`d ≤ 4`), and Regular `CH(8)` (`d ≤ 3`) closures |
| `mr6_supermodular_deficit` (`MR-6`) | Supermodularity of `k|X| - |Φ_{k-1}(X)|` and irredundant multi-root deficit bound |

### 13. `Capstone.lean` (§6 Live Open Goals — 7 exact `done` lines)
1. `LiteralCH3_via_SharpCubicWall` (original §6 Goal 1)
2. `LiteralCH3_via_MinimalWeightedCE` (original §6 Goal 2)
3. `LiteralAllQCH_via_FredholmBinomial` (original §6 Goal 3)
4. `LiteralAllQCH_via_StrictSubsetGrowthK` (original §6 Goal 4)
5. `WeightedEulerianCH4_via_UnweightedEQC2` *(reduces Weighted-Eulerian & Regular `CH(4)` to unweighted Eulerian `2|A| ≤ |H_2|` on `QFree(4)`)*
6. `LiteralCH3_via_Mavg3` *(reduces unrestricted `LiteralCH3` to `∀ D : QFree(3), ∀ x ∈ Δ_n, ∃ i, (M_avg^(3) x)_i ≤ 0`)*
7. `WeightedEulerianCH4_and_CH3_QFree4_via_Ehalf` *(NEW §5.16 — reduces both Weighted-Eulerian `CH(4)` and unrestricted `CH(3)` on `QFree(4)` to `v(E_{1/2}) ≤ 0`)*

## Local External-`.olean` Verification Recipe (Zero `.olean` in OneDrive)

On Windows Git Bash (strictly **one** `lean` process at a time, `;`-separated Windows `LEAN_PATH`):

```bash
export PATH="$HOME/.elan/bin:$PATH"
mkdir -p /c/Users/briel/ch-datg-oleans/LeanCH/DATG
for MOD in Core HodgeAndFredholm OAIAndMinimalCE GapComplex AllQTower AllQOAIAndL02 CayleyPBAndL03 HalfRadius AutoReversalL02 MEQC2AndLinialShoshani SkewPencilAndDeletion MultiRootBounds; do
  lake env bash -c "export LEAN_PATH=\"C:/Users/briel/ch-datg-oleans;\${LEAN_PATH}\"; lean -R . -o \"C:/Users/briel/ch-datg-oleans/LeanCH/DATG/${MOD}.olean\" \"LeanCH/DATG/${MOD}.lean\""
done
# Verify §6 open goals (fails strictly at the 7 `done` lines):
lake env bash -c 'export LEAN_PATH="C:/Users/briel/ch-datg-oleans;${LEAN_PATH}"; lean -R . "LeanCH/DATG/Capstone.lean"'
```
