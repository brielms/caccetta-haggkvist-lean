import checkpoints.shen_extension.CatalogRuleRegistration
import checkpoints.fisher_ssnc.AllQGrowth
import checkpoints.fisher_ssnc.OutdegreeGrowth
import checkpoints.fisher_ssnc.NashQClasses
import checkpoints.fisher_ssnc.MatchingCancellation
import checkpoints.fisher_ssnc.InRound
import checkpoints.fisher_ssnc.SeymourHomotopy
import checkpoints.fisher_ssnc.ForkSupport
import checkpoints.fisher_ssnc.ForkMissingStar
import checkpoints.fisher_ssnc.FisherInduction
import checkpoints.fisher_ssnc.EndpointCone
import checkpoints.fisher_ssnc.EndpointCuts
import checkpoints.shen_extension.TwoSeymourVertices
import checkpoints.shen_extension.CatalogSyncEndpoint
import checkpoints.shen_extension.CHFamilyDeclarations

-- AllQGrowth
ch_catalog_forward LeanCH.Fisher.Growth.all_q_ball [hq, free, hw]
ch_catalog_forward LeanCH.Fisher.Growth.all_q_matrix [hq, free]
ch_catalog_forward LeanCH.Fisher.Growth.shortFree_of_qfree [free]
ch_catalog_forward LeanCH.Fisher.Growth.qfree_weighted_growth [hq, hn, free, hw]
ch_catalog_forward LeanCH.Fisher.Growth.qfree_weighted_growth_at_radius [hL, Lq, hn, free, hw]
ch_catalog_forward LeanCH.Fisher.Growth.qfree_generalized_seymour [hq, hn, free]
ch_catalog_forward LeanCH.Fisher.Growth.qfree_matrix [hq, hn, free]
ch_catalog_forward LeanCH.Fisher.Growth.qfree_degree_vertex [hq, hn, free]
ch_catalog_forward LeanCH.Fisher.Growth.qfree_semidegree [hq, hn, free, lo, li]

-- OutdegreeGrowth
ch_catalog_forward LeanCH.Fisher.Growth.full_radius_coefficient [hm]
ch_catalog_forward LeanCH.Fisher.Growth.log_lt_full_radius_coefficient [hm]
ch_catalog_forward LeanCH.Fisher.Growth.full_radius_row [hm, limit, free, hw]
ch_catalog_forward LeanCH.Fisher.Growth.full_radius_matrix [hm, limit, free]
ch_catalog_forward LeanCH.Fisher.Growth.qfree_outdegree_matrix [hq, hn, free]
ch_catalog_forward LeanCH.Fisher.Growth.qfree_outdegree_only [hq, hr, hn, free, lo]

-- NashQClasses
ch_catalog_forward LeanCH.Fisher.principal_q_of_induced_smallRow [small]
ch_catalog_forward LeanCH.Fisher.q_equalized_noOutFork [hq, free, fork, hp, eq]

-- MatchingCancellation
ch_catalog_forward LeanCH.Fisher.clique_fisher_noOutFork_matching [ori, fork, matching, anchor]
ch_catalog_forward LeanCH.Fisher.commonFisher_noOutFork_matching [ori, fork, matching]
ch_catalog_forward LeanCH.Fisher.law_noOutFork_matching [ori, fork, matching, hc]

-- InRound
ch_catalog_forward LeanCH.Fisher.commonFisher_terminal_lift [closed, child]
ch_catalog_forward LeanCH.Fisher.commonFisher_inRound [ori, ord]
ch_catalog_forward LeanCH.Fisher.commonFisher_inRound_substitution [ori, ord, blocks]
ch_catalog_forward LeanCH.Fisher.law_inRound_tournament_substitution [ori, ord, orient, complete, hc]

-- SeymourHomotopy
ch_catalog_forward LeanCH.Fisher.mixed_column_identity [ori, hp]
ch_catalog_forward LeanCH.Fisher.mixedLoad_interval [sey, ch, lo, hi]
ch_catalog_forward LeanCH.Fisher.mixed_deletion_budget [bad, good, first, second, potential]
ch_catalog_forward LeanCH.Fisher.mixedLoad_of_losing_seymour [ori, tri, hp, lose, good, ht]
ch_catalog_forward LeanCH.Fisher.mixed_row_of_law [ori, tri, law, hw]
ch_catalog_forward LeanCH.Fisher.degree_of_mixed_columns [lo, hi, hp, bound, outD, inD]
ch_catalog_forward LeanCH.Fisher.seymour_degree_vertex [ori, tri]
ch_catalog_forward LeanCH.Fisher.ch_three_of_semidegree [ori, tri, outD, inD]
ch_catalog_forward LeanCH.Fisher.ch_three_counterexample_low_indegree [ori, tri, outD, bad]
ch_catalog_forward LeanCH.Fisher.losing_mixed_equalizer_le [ori, tri, hp, lose, eq]
ch_catalog_forward LeanCH.Fisher.ch_square_le_missingCut [ori, tri, hp, lose]
ch_catalog_forward LeanCH.Fisher.qfree_three_degree_vertex [hV, hf]

-- ForkSupport
ch_catalog_forward LeanCH.Fisher.losing_support_balanced [hn, lose, pu]
ch_catalog_forward LeanCH.Fisher.forkMass_reverse_of_losing [ori, hn, lose]
ch_catalog_forward LeanCH.Fisher.no_in_fork_on_losing_support [ori, fork, hn, lose, pu, pv, pw, vu, wu, ne]

-- ForkMissingStar
ch_catalog_forward LeanCH.Fisher.clique_fisher_missing_star [ori, star, noParent]
ch_catalog_forward LeanCH.Fisher.commonFisher_noOutFork_missing_star [ori, star, fork]
ch_catalog_forward LeanCH.Fisher.law_noOutFork_missing_star [ori, star, fork, hc]

-- FisherInduction
ch_catalog_forward LeanCH.Fisher.law_of_commonFisher [joint, hc]

-- EndpointCone
ch_catalog_forward LeanCH.Fisher.deletion_cone [child, hy, strict, test]
ch_catalog_forward LeanCH.Fisher.centered_inverse_nonneg [unit, child, hy, strict]
ch_catalog_forward LeanCH.Fisher.endpoint_centered_inverse [unit, hx, hy, sums, gap]
ch_catalog_forward LeanCH.Fisher.endpoint_inverse_entry_bound [unit, hx, hy, yp, sums, low, child]
ch_catalog_forward LeanCH.Fisher.hadamard_support [nonneg, pairs, triples]
ch_catalog_forward LeanCH.Fisher.fractional_of_support [hq, bounded, hp, bound]
ch_catalog_forward LeanCH.Fisher.entry_le_one_of_hereditary_mixed [nn, loops, mixed]
ch_catalog_forward LeanCH.Fisher.fractional_counterexample_support [hc, nn, two, three, mixed, bad]
ch_catalog_forward LeanCH.Fisher.endpoint_skew_margins [hx, hy, hp, incoming, outgoing, mixed]

-- EndpointCuts
ch_catalog_forward LeanCH.Fisher.Growth.proper_rows_of_columns [hw, child]
ch_catalog_forward LeanCH.Fisher.Growth.endpoint_external_boundary [hw, hc, eq, proper, hne, sub]
ch_catalog_forward LeanCH.Fisher.Growth.endpoint_missing_cut [ori, tri, hw, eq, proper, out]
ch_catalog_forward LeanCH.Fisher.Growth.endpoint_cut_moment [ori, tri, hw, eq, proper, out]

-- TwoSeymourVertices
ch_catalog_forward LeanCH.BR.TwoSeymour.exists_two_goodVertices [hr, hsl]

namespace LeanCH.Fisher.CatalogHomotopy
variable {I : Type*} [Fintype I]

theorem equalized_at_one {A : I → I → Prop} {p : I → ℝ} {c : ℝ}
    (eq : Equalized (qLoad 3 A) p c) : Equalized (mixedLoad A 1) p c :=
  fun z positive => (mixedLoad_one A p z).trans (eq z positive)

theorem supported_skew {A : I → I → Prop} {t c : ℝ} {p : I → ℝ}
    (eq : Equalized (mixedLoad A t) p c) :
    ∀ z, 0 < p z → seyLoad A p z + t*(weight p (fun i => A i z)-weight p (A z)) = c :=
  fun z positive => (mixedLoad_skew A t p z).symm.trans (eq z positive)

ch_catalog_forward equalized_at_one [eq]
ch_catalog_forward supported_skew [eq]

end LeanCH.Fisher.CatalogHomotopy

-- A single attaining vertex creates no graph or smaller carrier.
ch_family_split_result LeanCH.Fisher.Growth.qfree_degree_vertex
