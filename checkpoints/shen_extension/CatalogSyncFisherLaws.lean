import checkpoints.shen_extension.CatalogRuleRegistration
import checkpoints.fisher_ssnc.ArcDeletion
import checkpoints.fisher_ssnc.CdfLaw
import checkpoints.fisher_ssnc.CdfMoment
import checkpoints.fisher_ssnc.CdfRoot
import checkpoints.fisher_ssnc.CdfDistFlag
import checkpoints.fisher_ssnc.CdfVarianceFlag
import checkpoints.fisher_ssnc.EndpointDistributions
import checkpoints.fisher_ssnc.EndpointInverse
import checkpoints.fisher_ssnc.EndpointLocalCuts
import checkpoints.fisher_ssnc.EndpointMixtures
import checkpoints.fisher_ssnc.Fisher
import checkpoints.fisher_ssnc.FisherInduction
import checkpoints.fisher_ssnc.ForkMatching
import checkpoints.fisher_ssnc.ForkQuantitative
import checkpoints.fisher_ssnc.ForkSupport
import checkpoints.fisher_ssnc.FourWay
import checkpoints.fisher_ssnc.FractionalStar
import checkpoints.fisher_ssnc.GeneralizedSeymour
import checkpoints.fisher_ssnc.GrowthBalls
import checkpoints.fisher_ssnc.GrowthCoefficient
import checkpoints.fisher_ssnc.GrowthDeletion
import checkpoints.fisher_ssnc.GrowthRecurrence
import checkpoints.fisher_ssnc.ImbalancedCore
import checkpoints.fisher_ssnc.LocalHeads
import checkpoints.fisher_ssnc.MixedCertificates
import checkpoints.fisher_ssnc.MixedRigidity
import checkpoints.fisher_ssnc.Nash
import checkpoints.fisher_ssnc.NashClasses
import checkpoints.fisher_ssnc.NearMatching
import checkpoints.fisher_ssnc.PrincipalNash
import checkpoints.fisher_ssnc.PruningSeeds
import checkpoints.fisher_ssnc.RelaxedDeletion
import checkpoints.fisher_ssnc.SafeCompletion
import checkpoints.fisher_ssnc.Saturation
import checkpoints.fisher_ssnc.SeymourCompatibility
import checkpoints.fisher_ssnc.Substitution
import checkpoints.fisher_ssnc.SullivanBridge
import checkpoints.fisher_ssnc.TerminalTournament

-- ArcDeletion
ch_catalog_forward LeanCH.Fisher.law_of_dominated_new_columns [child, dom]

-- CdfLaw
ch_catalog_forward LeanCH.Fisher.CdfFlags.indegree_cdf [ori, tri, hw, hout]

-- CdfMoment
ch_catalog_forward LeanCH.Fisher.CdfFlags.finite_indegree_moment [hn, hl, hd, hr, hf]

-- CdfRoot
ch_catalog_forward LeanCH.Fisher.CdfFlags.root_with_moment [hn, hl, hd, hr, hf, hc, entries, psd]

-- CdfDistFlag
ch_catalog_forward LeanCH.Fisher.CdfFlags.ch_q3_34665421_100000000 [hn, hl, hd, hr]

-- CdfVarianceFlag
ch_catalog_forward LeanCH.Fisher.CdfFlags.Variance.ch_q3_86659_250000 [hn, hl, hd, hr]

-- EndpointDistributions
ch_catalog_forward LeanCH.Fisher.endpoint_kernel_distributions [unit, hx, hy, xp, yp, sums, low, child]
ch_catalog_forward LeanCH.Fisher.endpoint_surplus_coordinates [unit, hx, hy, xp, low, hw, super]

-- EndpointLocalCuts
ch_catalog_forward LeanCH.Fisher.Growth.endpoint_escape_vertex [eq, proper, ne, small]
ch_catalog_forward LeanCH.Fisher.Growth.endpoint_neighbor_escape [ori, tri, hw, eq, proper, out]
ch_catalog_forward LeanCH.Fisher.Growth.endpoint_surplus_missing [ori, tri, hw, hr, eq, proper, out]
ch_catalog_forward LeanCH.Fisher.Growth.endpoint_surplus_moment [ori, tri, hw, hr, eq, proper, out]
ch_catalog_forward LeanCH.Fisher.Growth.endpoint_third_layer [ori, tri, eq, proper, out]
ch_catalog_forward LeanCH.Fisher.Growth.endpoint_shared_child [child, nn, load]
ch_catalog_forward LeanCH.Fisher.Growth.endpoint_shared_neighbor [ori, tri, nn, load]

-- EndpointMixtures
ch_catalog_forward LeanCH.Fisher.Growth.endpoint_mixture_cuts [ori, tri, hx, hy, xp, yp, sums, low, child, ha]

-- Fisher
ch_catalog_forward LeanCH.Fisher.fisher_cut_defect [ori, hp, hl]
ch_catalog_forward LeanCH.Fisher.fisher_square_defect [ori, hp, hl]
ch_catalog_forward LeanCH.Fisher.dual_of_clique_support [ori, hp, hl, hc]
ch_catalog_forward LeanCH.Fisher.weighted_of_clique_support [ori, hp, hl, hc, hc0, hw]
ch_catalog_forward LeanCH.Fisher.weighted_seymour_of_tournament [ori, complete, hw]
ch_catalog_forward LeanCH.Fisher.weighted_sullivan_of_tournament [ori, complete, hw]
ch_catalog_forward LeanCH.Fisher.tournament_saddle [ori, complete, hc]
ch_catalog_forward LeanCH.Fisher.second_pullback [ori, surj]
ch_catalog_forward LeanCH.Fisher.col_independent_blowup [ori, surj]
ch_catalog_forward LeanCH.Fisher.zero_extension_iff [hp, good]
ch_catalog_forward LeanCH.Fisher.dual_of_terminal_tournament [ori, complete, closed]

-- FisherInduction
ch_catalog_forward LeanCH.Fisher.joint_deletion_lift [dom, hp, lose, good]
ch_catalog_forward LeanCH.Fisher.commonFisher_substitution [ori, H, base, blocks]

-- ForkMatching
ch_catalog_forward LeanCH.Fisher.commonFisher_noOutFork_perfect_matching [ori, fork, matching]
ch_catalog_forward LeanCH.Fisher.law_noOutFork_perfect_matching [ori, fork, matching, hc]

-- ForkQuantitative
ch_catalog_forward LeanCH.Fisher.ch_square_le_forks_and_shortfall [ori, tri, hp, lose, ht]
ch_catalog_forward LeanCH.Fisher.forkMass_of_noOutFork [fork]

-- ForkSupport
ch_catalog_forward LeanCH.Fisher.forkMass_signed [ori]

-- FractionalStar
ch_catalog_forward LeanCH.Fisher.starPrice_skew [sk, h]
ch_catalog_forward LeanCH.Fisher.starPrice_row [h]
ch_catalog_forward LeanCH.Fisher.zero_on_losing_support [sk, nn, ok, hi]
ch_catalog_forward LeanCH.Fisher.starPrice_positive_center [sk, nn, pb]
ch_catalog_forward LeanCH.Fisher.starPrice_zero_center [h, pb]

-- GeneralizedSeymour
ch_catalog_forward LeanCH.Fisher.Growth.generalized_seymour_of_certificate [free, hm, powBound, Lq, window, hd, scale, cert, hw]
ch_catalog_forward LeanCH.Fisher.Growth.matrix_of_ball [free, short, growth]

-- GrowthBalls
ch_catalog_forward LeanCH.Fisher.Growth.ShortFree.mono [h, ba]
ch_catalog_forward LeanCH.Fisher.Growth.power_oriented [free, bound]
ch_catalog_forward LeanCH.Fisher.Growth.power_seymour [free, bound, hw]

-- GrowthCoefficient
ch_catalog_forward LeanCH.Fisher.Growth.root_unique [hx, hy, ex, ey]
ch_catalog_forward LeanCH.Fisher.Growth.shellRoot_spec [hq]
ch_catalog_forward LeanCH.Fisher.Growth.coefficient_scale [hq]
ch_catalog_forward LeanCH.Fisher.Growth.shellRoot_odd [hm]

-- GrowthDeletion
ch_catalog_forward LeanCH.Fisher.Growth.minimal_subgraph [bad]
ch_catalog_forward LeanCH.Fisher.Growth.ball_budget [hw, bad, least]
ch_catalog_forward LeanCH.Fisher.Growth.subset_deficit [hw, bad, least, boundary]

-- GrowthRecurrence
ch_catalog_forward LeanCH.Fisher.Growth.shell_contradiction [hm, hL, hd, scale, cert, mono, first, windows, doubling]

-- ImbalancedCore
ch_catalog_forward LeanCH.Fisher.oneParentExtension_mixed_saddle [ori, tri, hp, regular, tight, small, lo]

-- LocalHeads
ch_catalog_forward LeanCH.Fisher.dual_of_dominated_orbit [ori, edge, last]
ch_catalog_forward LeanCH.Fisher.dual_of_dominated_successors [ori, edge, last]
ch_catalog_forward LeanCH.Fisher.law_of_dominated_head [ori, heads, hc]
ch_catalog_forward LeanCH.Fisher.law_of_noOutFork_three [hV, hf, fork, hc]

-- MixedCertificates
ch_catalog_forward LeanCH.Fisher.law_of_affine_density [hp, hd, lo, hi, left, cross, right]
ch_catalog_forward LeanCH.Fisher.law_of_quadratic_density [hp, hd, he, lo, hi, left, cross₁, cross₂, right]

-- MixedRigidity
ch_catalog_forward LeanCH.Fisher.full_support_of_mixedRigidity [rigid, hp, bound]
ch_catalog_forward LeanCH.Fisher.mixedLoad_substitution [loop, H]
ch_catalog_forward LeanCH.Fisher.mixedRigidity_substitution [loop, H, base, block]

-- Nash
ch_catalog_forward LeanCH.Fisher.equalized_value [hp, eq]
ch_catalog_forward LeanCH.Fisher.equalized_support_gt [eq, bad]
ch_catalog_forward LeanCH.Fisher.sey_support_excess [ori, hp, eq, hz]
ch_catalog_forward LeanCH.Fisher.q_support_equalizer [eq, hz]
ch_catalog_forward LeanCH.Fisher.saturated_law_of_sey_nash [ori, sat, hn, bound]
ch_catalog_forward LeanCH.Fisher.saturated_law_of_sul_nash [ori, sat, hn, bound]
ch_catalog_forward LeanCH.Fisher.smallRow_of_q_nash [hn, bound]
ch_catalog_forward LeanCH.Fisher.ch_order_of_q_nash [hV, degree, hn, bound]
ch_catalog_forward LeanCH.Fisher.law_of_triangle_covered [covered, hc]
ch_catalog_forward LeanCH.Fisher.saturated_out_sey_of_nash [ori, sat, hn, bound]

-- NashClasses
ch_catalog_forward LeanCH.Fisher.sey_gain_load [ori, hp]
ch_catalog_forward LeanCH.Fisher.equalized_bounds_of_induced_laws [ori, tri, laws, hp]
ch_catalog_forward LeanCH.Fisher.equalized_bounds_noOutFork [ori, tri, fork, hp]
ch_catalog_forward LeanCH.Fisher.equalized_bounds_missing_matching [ori, tri, matching, hp]
ch_catalog_forward LeanCH.Fisher.equalized_bounds_missing_star [ori, tri, star, hp]

-- NearMatching
ch_catalog_forward LeanCH.Fisher.law_of_terminal_subgraph [closed, hc, law]
ch_catalog_forward LeanCH.Fisher.law_of_triangleFree_missing_matching [ori, tri, matching, hc]

-- PrincipalNash
ch_catalog_forward LeanCH.Fisher.supported_small_column [hered, hp]
ch_catalog_forward LeanCH.Fisher.principal_of_subtype [h]
ch_catalog_forward LeanCH.Fisher.value_le_of_principal [hered, hp, eq]

-- PruningSeeds
ch_catalog_forward LeanCH.Fisher.Seeds.left_admissible [ori, tri]
ch_catalog_forward LeanCH.Fisher.Seeds.preserves_left_seed [ok, seed, pr]
ch_catalog_forward LeanCH.Fisher.Seeds.preserves_right_seed [ok, seed, pr]
ch_catalog_forward LeanCH.Fisher.Seeds.both_seeds_iff [ori, tri]
ch_catalog_forward LeanCH.Fisher.Seeds.permutation_objective [ok]

-- RelaxedDeletion
ch_catalog_forward LeanCH.Fisher.mixedLoad_zero_extension_iff [child]
ch_catalog_forward LeanCH.Fisher.mixedLoad_terminal_extension [terminal, lo, hp, child]

-- SafeCompletion
ch_catalog_forward LeanCH.Fisher.seymour_dual_of_safe_completion [ot, ext, safe, hp, hl]
ch_catalog_forward LeanCH.Fisher.safe_direction_of_missing_star [ori, star, hm]
ch_catalog_forward LeanCH.Fisher.weighted_seymour_missing_star [ori, star]
ch_catalog_forward LeanCH.Fisher.sink_of_triangleFree_missing_star [ori, tri, star]
ch_catalog_forward LeanCH.Fisher.law_of_triangleFree_missing_star [ori, tri, star, hc]

-- Saturation
ch_catalog_forward LeanCH.Fisher.second_iff_missing_of_sat [hf, sat]
ch_catalog_forward LeanCH.Fisher.missing_weight [ori]
ch_catalog_forward LeanCH.Fisher.saturated_columns [ori, sat, hp]
ch_catalog_forward LeanCH.Fisher.payoff_nash_feasible_iff [ori, hp, upper, tight]

-- SeymourCompatibility
ch_catalog_forward LeanCH.Fisher.law_of_positive_weights [good]
ch_catalog_forward LeanCH.Fisher.weighted_seymour_from_project [ori]
ch_catalog_forward LeanCH.Fisher.sey_equalized_triangle_free [ori, tri, hp, eq]

-- Substitution
ch_catalog_forward LeanCH.Fisher.col_substitution [ori, H, hr]
ch_catalog_forward LeanCH.Fisher.law_substitution [ori, hA, hH]
ch_catalog_forward LeanCH.Fisher.law_of_permutation [long, hc]

-- SullivanBridge
ch_catalog_forward LeanCH.Fisher.smallRow_of_weighted_sullivan [hq, hf, hs]
ch_catalog_forward LeanCH.Fisher.smallRow_three_of_weighted_sullivan [hf, hs]

-- TerminalTournament
ch_catalog_forward LeanCH.Fisher.law_of_separated_missing_pairs [ori, sep, hc]

namespace LeanCH.Fisher.CatalogDeletion
variable {I : Type*} [Fintype I]
open Finset Classical
noncomputable section

theorem host_second_drop_off {A : I → I → Prop} {q : ℕ} (_free : Growth.ShortFree A q) {a b u z : I} (hu : u ≠ a) (hz : z ≠ b) :
    Second (dropArc A a b) u z ↔ Second A u z :=
  second_drop_off (A := A) hu hz

ch_catalog_forward host_second_drop_off [_free, hu, hz]

theorem host_arcCorrection_off {A : I → I → Prop} {q : ℕ} (_free : Growth.ShortFree A q) {a b u z : I} (ab : A a b)
    (c : ℝ) (hu : u ≠ a) (hz : z ≠ b) : arcCorrection A a b c u z = 0 :=
  arcCorrection_off ab c hu hz

ch_catalog_forward host_arcCorrection_off [_free, ab, hu, hz]

theorem host_drop_payoff_outer_products {A : I → I → Prop} {q : ℕ} (_free : Growth.ShortFree A q) {a b : I} (ab : A a b)
    (c : ℝ) (u z : I) :
    payoffEntry (dropArc A a b) c u z - payoffEntry A c u z =
      bit (u=a) * arcCorrection A a b c a z +
      (if u=a then 0 else arcCorrection A a b c u b) * bit (z=b) -
      c * bit (u=b) * bit (z=a) :=
  drop_payoff_outer_products ab c u z

ch_catalog_forward host_drop_payoff_outer_products [_free, ab]

end
end LeanCH.Fisher.CatalogDeletion
