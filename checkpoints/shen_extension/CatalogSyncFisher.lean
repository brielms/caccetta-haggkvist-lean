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

-- AllQGrowth (Pass 5: retired 0-consumer Cartesian spammers `all_q_ball/matrix`, `qfree_weighted_growth`, `qfree_generalized_seymour`, `qfree_matrix`)
-- Pass 7: retired `qfree_degree_vertex` (74 non-regular emits hijacking `ch_family_split_result regular_qfree_degree_vertex`).
ch_catalog_forward LeanCH.Fisher.Growth.shortFree_of_qfree [free]
ch_catalog_forward LeanCH.Fisher.Growth.qfree_weighted_growth_at_radius [hL, Lq, hn, free, hw]
ch_catalog_forward LeanCH.Fisher.Growth.qfree_semidegree [hq, hn, free, lo, li]

-- OutdegreeGrowth (Pass 5: retired 0-consumer spammers `full_radius_row/matrix`, `qfree_outdegree_matrix/only`)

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

-- SeymourHomotopy (Pass 5: retired 0-consumer/superseded `mixed_column_identity`, `seymour_degree_vertex`, `ch_three_counterexample_low_indegree`, `qfree_three_degree_vertex`)
ch_catalog_forward LeanCH.Fisher.mixedLoad_interval [sey, ch, lo, hi]
ch_catalog_forward LeanCH.Fisher.mixed_deletion_budget [bad, good, first, second, potential]
ch_catalog_forward LeanCH.Fisher.mixedLoad_of_losing_seymour [ori, tri, hp, lose, good, ht]
ch_catalog_forward LeanCH.Fisher.mixed_row_of_law [ori, tri, law, hw]
ch_catalog_forward LeanCH.Fisher.degree_of_mixed_columns [lo, hi, hp, bound, outD, inD]
ch_catalog_forward LeanCH.Fisher.ch_three_of_semidegree [ori, tri, outD, inD]
ch_catalog_forward LeanCH.Fisher.losing_mixed_equalizer_le [ori, tri, hp, lose, eq]
ch_catalog_forward LeanCH.Fisher.ch_square_le_missingCut [ori, tri, hp, lose]

-- ForkSupport (Pass 5: retired 0-consumer `forkMass_reverse_of_losing`)
ch_catalog_forward LeanCH.Fisher.losing_support_balanced [hn, lose, pu]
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

-- EndpointCuts (Pass 5: `proper_rows_of_columns` replaced by equalizer-anchored `proper_rows_of_equalizer`;
-- `endpoint_missing_cut` & `endpoint_cut_moment` superseded by all-`q` Module #33!)
ch_catalog_forward LeanCH.Fisher.Growth.endpoint_external_boundary [hw, hc, eq, proper, hne, sub]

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

/-- Pass 5 equalizer-anchored `ProperEndpointRows` (prevents `hw × child` Cartesian explosion!). -/
theorem proper_rows_of_equalizer {V : Type*} [Fintype V] [DecidableEq V]
    {A : V → V → Prop} {w : V → ℝ} {c : ℝ}
    (hw : ∀ i, 0 ≤ w i) (_eq : ∀ i, w i + c * weight w (A i) = 1)
    (child : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → ∃ p : S → ℝ, p ∈ BR.FiniteDual.simplex ∧
      ∀ z : S, p z + c * weight p (fun i : S => A i z) ≤ 1) :
    Growth.ProperEndpointRows A c w :=
  Growth.proper_rows_of_columns hw child

/-- Pass 5 `OutEq`-anchored `qfree_degree_vertex` split (`68 → ~12` splits, eliminates spurious vertices!). -/
theorem regular_qfree_degree_vertex {D : CH.Digraph} {W : Finset ℕ} {q r : ℕ}
    (hq : 3 ≤ q) (hn : W.Nonempty) (free : BR.BRq2.QFree D W q) (_reg : BR.BRq3.OutEq r D W) :
    ∃ u ∈ W, 1 + Growth.coefficient q * (BR.BRq3.outN D W u).card + (BR.BR45.inN D W u).card ≤ (W.card : ℝ) :=
  Growth.qfree_degree_vertex hq hn free

ch_catalog_forward equalized_at_one [eq]
ch_catalog_forward supported_skew [eq]
ch_catalog_forward proper_rows_of_equalizer [hw, _eq, child]
ch_catalog_forward regular_qfree_degree_vertex [hq, hn, free, _reg]
ch_family_split_result regular_qfree_degree_vertex

end LeanCH.Fisher.CatalogHomotopy
