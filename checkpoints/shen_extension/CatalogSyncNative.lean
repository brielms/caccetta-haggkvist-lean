import checkpoints.shen_extension.CatalogRuleRegistration
import checkpoints.shen_extension.CatalogSyncBridges
import checkpoints.shen_extension.CHRootExclusions
import checkpoints.graph_classes_20261130.NoOutFork
import checkpoints.shen_extension.TightCycleSuccessor
import checkpoints.shen_extension.CHFamilyDeclarations

-- CatalogSyncBridges
ch_catalog_forward LeanCH.BR.CatalogSync.source_free [X]
ch_catalog_forward LeanCH.BR.CatalogSync.source_live [X]
-- Pass 5: `source_degree` & `source_thinned_sub` ghost rules retired (rescued by `_live` in CatalogNearMissBridges).
ch_catalog_forward LeanCH.BR.CatalogSync.source_thinned_regular [X]
ch_catalog_forward LeanCH.BR.CatalogSync.source_thinned_free [X]
ch_catalog_forward LeanCH.BR.CatalogSync.model_free [X]
ch_catalog_forward LeanCH.BR.CatalogSync.model_live [X]
ch_catalog_forward LeanCH.BR.CatalogSync.bad_degree [bad]
ch_catalog_forward LeanCH.BR.CatalogSync.bad_degree_pos [bad]
ch_catalog_forward LeanCH.BR.CatalogSync.bad_live [bad]
ch_catalog_forward LeanCH.BR.CatalogSync.bad_cutoff_three [bad]
-- Pass 5: `two_of_three` & `one_of_two` replaced below by QFree-anchored versions (protects CHLinearClosure 64-hyp window).
ch_catalog_forward LeanCH.BR.CatalogSync.bad_free [bad]
ch_catalog_forward LeanCH.BR.CatalogSync.bad_cover [bad]
ch_catalog_forward LeanCH.BR.CatalogSync.bad_below [bad]
-- Pass 5: `unpack_below` retired (0 consumers).
ch_catalog_forward LeanCH.BR.CatalogSync.unpack_packing [orders, hq, time, size]
ch_catalog_forward LeanCH.BR.CatalogSync.source_below [X, cap]
ch_catalog_forward LeanCH.BR.CatalogSync.source_cover [X, order, cap]
ch_catalog_forward LeanCH.BR.CatalogSync.model_below [X, deg, cap]
ch_catalog_forward LeanCH.BR.CatalogSync.regular_lower [reg]
ch_catalog_forward LeanCH.BR.CatalogSync.source_packing [X, hq, below, time, size]
ch_catalog_forward LeanCH.BR.CatalogSync.bad_outdegree [bad]
-- Pass 5: `carrier_outdegree` (0 consumers, 156 red) and `three_free` (14,000+ event carrier doubler) retired.
ch_catalog_forward LeanCH.BR.CatalogSync.oriented [free, hq]
ch_catalog_forward LeanCH.BR.CatalogSync.carrier_three_semidegree [free, hq, ne, degree, incoming]
ch_catalog_forward LeanCH.BR.CatalogSync.subtype_noOutFork [fork]
ch_catalog_forward LeanCH.BR.CatalogSync.triangle_free [free, hq]
ch_catalog_forward LeanCH.BR.CatalogSync.fisher_equalizer [cols]
ch_catalog_forward LeanCH.BR.CatalogSync.fisher_simplex [pos, unit]
ch_catalog_forward LeanCH.BR.CatalogSync.fisher_positive [pos]
ch_catalog_forward LeanCH.BR.CatalogSync.inverse_row_positive [hq, ne, cols, high, pos, unit]
ch_catalog_forward LeanCH.BR.CatalogSync.inverse_mass_lt_one [hq, ne, cols, high, pos, unit]
-- Pass 5: `carrier_weighted_growth` & `model_weighted_growth` retired (0 consumers).
ch_catalog_forward LeanCH.BR.CatalogSync.model_modular_false [X, hq, small, clusters]
ch_catalog_forward LeanCH.BR.CatalogSync.strict_smallRow_false [small, live, pos, high]
ch_catalog_forward LeanCH.BR.CatalogSync.semidegree_false [hq, ne, free, outgoing, incoming, tooSmall]
ch_catalog_forward LeanCH.BR.CatalogSync.noOutFork_of_inRound [hq, free, ord]
ch_catalog_forward LeanCH.BR.CatalogSync.bad_noOutFork_false [bad, fork]
ch_catalog_forward LeanCH.BR.CatalogSync.bad_noInFork_false [bad, fork]
ch_catalog_forward LeanCH.BR.CatalogSync.bad_cubic_false [bad, wide, cube]
ch_catalog_forward LeanCH.BR.CatalogSync.regular_degree_vertex [reg, hu, bound]
ch_catalog_forward LeanCH.BR.CatalogSync.bad_density_three [bad, cut]
-- Pass 6: `carrier_density_*` guarded by `2 ≤ r` below (`_ge_two`) to block 21 vacuous `r = 1` inequalities from CHLinearClosure.
ch_catalog_forward LeanCH.BR.CatalogSync.bad_density_five_flag [bad, cut]
ch_catalog_forward LeanCH.BR.CatalogSync.bad_density_four [bad, cut]
ch_catalog_forward LeanCH.BR.CatalogSync.bad_density_five [bad, cut]
ch_catalog_forward LeanCH.BR.CatalogSync.bad_density_six [bad, cut]
ch_catalog_forward LeanCH.BR.CatalogSync.repair_join [marks]
ch_catalog_forward LeanCH.BR.CatalogSync.orbit_sat [geometry]
ch_catalog_forward LeanCH.BR.CatalogSync.flat_defect_omissions [X, hq, join, sat]
ch_catalog_forward LeanCH.BR.CatalogSync.repair_slack_row [X, cycles, children, pos, unit, rows, mem, slack]

ch_catalog_forward LeanCH.BR.CatalogSync.missing_star_false [free, hq, hr, degree, star]
ch_catalog_forward LeanCH.BR.CatalogSync.missing_matching_law [free, hq, ne, matching]
ch_catalog_forward LeanCH.BR.CatalogSync.smallRow_three_of_law [free, law]

ch_catalog_forward LeanCH.BR.CatalogSync.bad_density_cdf [bad, cut]
ch_catalog_forward LeanCH.BR.CatalogSync.bad_density_cdf_variance [bad, cut]

-- CHRootExclusions
ch_catalog_forward LeanCH.BR.CHRootExclusions.smallRow_of_noInFork [hq, free, fork]
ch_catalog_forward LeanCH.BR.CHRootExclusions.order_of_smallRow [small, ne, degree]
ch_catalog_forward LeanCH.BR.CHRootExclusions.growth_order [hq, ne, free, degree, incoming]

-- NoOutFork
ch_catalog_forward LeanCH.BR.OutFork.smallRow_of_noOutFork [q3, free, noFork]
ch_catalog_forward LeanCH.BR.OutFork.order_of_noOutFork [q3, free, noFork, ne, deg]
ch_catalog_forward LeanCH.BR.OutFork.strict_model_has_outFork [model, q3]

-- TightCycleSuccessor
ch_catalog_forward LeanCH.BR.ShenCycleSuccessor.regular_source [X]

ch_catalog_axioms LeanCH.BR.CatalogSync.density_order

ch_catalog_axioms LeanCH.BR.CHRuleCatalog.runFrom_sound
ch_catalog_axioms LeanCH.BR.CHRuleCatalog.run_sound
ch_catalog_axioms LeanCH.BR.CHRuleCatalog.replay_at_descendant
ch_catalog_axioms LeanCH.BR.CHRuleCatalog.remaining_from_run
ch_catalog_axioms LeanCH.BR.CHRuleCatalog.default_finished
ch_catalog_axioms LeanCH.BR.CHRuleCatalog.attachment_laws_reached
ch_catalog_axioms LeanCH.BR.CHRuleCatalog.shen_window_closes

-- Project native certificates carried by the labelled source and model.
ch_catalog_forward LeanCH.BR.CHRuleCatalog.Bad.order [self]
ch_catalog_forward LeanCH.BR.CHRuleCatalog.Bad.loopless [self]
ch_catalog_forward LeanCH.BR.CHRuleCatalog.Bad.degree [self]
ch_catalog_forward LeanCH.BR.CHRuleCatalog.Bad.missing [self]
ch_catalog_forward LeanCH.BR.ShenMinimumOrder.Source.least [self]
ch_catalog_forward LeanCH.BR.Closure.ShortestCycleWeights.Model.sat [self]
-- Pass 5: `Model.positive` ghost rule retired (rescued by `model_weights_pos_live`).
ch_catalog_forward LeanCH.BR.Closure.ShortestCycleWeights.Model.bounded [self]
ch_catalog_forward LeanCH.BR.Closure.ShortestCycleWeights.Model.strict [self]
ch_catalog_forward LeanCH.BR.Closure.ShortestCycleWeights.Model.minimal [self]
ch_catalog_forward LeanCH.BR.Closure.ShortestCycleWeights.Model.prime [self]
ch_catalog_forward LeanCH.BR.Closure.ShortestCycleWeights.Model.separated [self]

namespace LeanCH.BR.CatalogSync
open Finset ShenPrimeTransition

theorem strict_vertex_scores {q D V w} (strict : Strict q D V w) :
    ∀ i ∈ V, (∑ v ∈ V, w v) < score q D V w i := nat_strict.mp strict

ch_catalog_forward strict_vertex_scores [strict]
end LeanCH.BR.CatalogSync

namespace LeanCH.BR.CatalogSync
open Finset BRq2 BRq3

-- Literal cutoff certificates also apply when no separate numeric comparison is in scope.
theorem cutoff_from_equality {D V q k} (_free : QFree D V q) (pin : q = k) : k ≤ q := pin.ge

theorem source_positive {q r} (X : ShenMinimumOrder.Source q r) (cap : X.V.card ≤ q * r) : 0 < r := by
  by_contra! h
  have zero : r = 0 := by omega
  have product : q*r = 0 := by rw [zero, Nat.mul_zero]
  exact (card_pos.mpr X.nonempty).not_ge (cap.trans product.le)

-- Pass 5: QFree-anchored cutoff weakening (prevents `1 ≤ I.card` spam from evicting real inequalities from CHLinearClosure).
theorem two_of_three_of_qfree {D V q} (_free : QFree D V q) (cut : 3 ≤ q) : 2 ≤ q :=
  two_of_three cut

theorem one_of_two_of_qfree {D V q} (_free : QFree D V q) (cut : 2 ≤ q) : 1 ≤ q :=
  one_of_two cut

ch_catalog_forward two_of_three_of_qfree [_free, cut]
ch_catalog_forward one_of_two_of_qfree [_free, cut]
ch_catalog_forward cutoff_from_equality [_free, pin]
-- Pass 5: `source_positive` retired (0 consumers).

theorem cutoff_3_of_4 {D V q} (_free : QFree D V q) (bound : 4 ≤ q) : 3 ≤ q :=
  (by decide : 3 ≤ 4).trans bound

theorem free_3_of_4 {D V} (free : QFree D V 4) : QFree D V 3 := free.mono_bound (by decide)

ch_catalog_forward cutoff_3_of_4 [_free, bound]

theorem cutoff_4_of_5 {D V q} (_free : QFree D V q) (bound : 5 ≤ q) : 4 ≤ q :=
  (by decide : 4 ≤ 5).trans bound

theorem free_4_of_5 {D V} (free : QFree D V 5) : QFree D V 4 := free.mono_bound (by decide)

ch_catalog_forward cutoff_4_of_5 [_free, bound]

theorem cutoff_5_of_6 {D V q} (_free : QFree D V q) (bound : 6 ≤ q) : 5 ≤ q :=
  (by decide : 5 ≤ 6).trans bound

theorem free_5_of_6 {D V} (free : QFree D V 6) : QFree D V 5 := free.mono_bound (by decide)

ch_catalog_forward cutoff_5_of_6 [_free, bound]

theorem density_three_exact {D V r} (free : QFree D V 3) (ne : V.Nonempty)
    (degree : ∀ u ∈ V, r ≤ (outN D V u).card) : 49*r < 17*V.card :=
  carrier_density_three (le_refl 3) free ne degree

theorem density_five_flag_exact {D V r} (free : QFree D V 3) (ne : V.Nonempty)
    (degree : ∀ u ∈ V, r ≤ (outN D V u).card) : 500*r < 171*V.card :=
  carrier_density_five_flag (le_refl 3) free ne degree

theorem density_cdf_exact {D V r} (free : QFree D V 3) (ne : V.Nonempty)
    (degree : ∀ u ∈ V, r ≤ (outN D V u).card) : 100000000*r < 34665421*V.card :=
  carrier_density_cdf (le_refl 3) free ne degree

theorem density_cdf_variance_exact {D V r} (free : QFree D V 3) (ne : V.Nonempty)
    (degree : ∀ u ∈ V, r ≤ (outN D V u).card) : 250000*r < 86659*V.card :=
  carrier_density_cdf_variance (le_refl 3) free ne degree

theorem density_four_exact {D V r} (free : QFree D V 4) (ne : V.Nonempty)
    (degree : ∀ u ∈ V, r ≤ (outN D V u).card) : 80*r < 21*V.card :=
  carrier_density_four (le_refl 4) free ne degree

ch_catalog_forward density_four_exact [free, ne, degree]

theorem density_five_exact {D V r} (free : QFree D V 5) (ne : V.Nonempty)
    (degree : ∀ u ∈ V, r ≤ (outN D V u).card) : 200*r < 43*V.card :=
  carrier_density_five (le_refl 5) free ne degree

theorem density_six_exact {D V r} (free : QFree D V 6) (ne : V.Nonempty)
    (degree : ∀ u ∈ V, r ≤ (outN D V u).card) : 50*r < 9*V.card :=
  carrier_density_six (le_refl 6) free ne degree

-- Pass 6: `2 ≤ r`-guarded carrier density rules (blocks 21 vacuous `r = 1` inequalities from CHLinearClosure).
theorem carrier_density_three_ge_two {q r D V} (cut : 3 ≤ q) (hr : 2 ≤ r) (free : QFree D V q)
    (ne : V.Nonempty) (degree : ∀ u ∈ V, r ≤ (outN D V u).card) : 49*r < 17*V.card :=
  let _ := hr; carrier_density_three cut free ne degree

theorem carrier_density_five_flag_ge_two {q r D V} (cut : 3 ≤ q) (hr : 2 ≤ r) (free : QFree D V q)
    (ne : V.Nonempty) (degree : ∀ u ∈ V, r ≤ (outN D V u).card) : 500*r < 171*V.card :=
  let _ := hr; carrier_density_five_flag cut free ne degree

theorem carrier_density_four_ge_two {q r D V} (cut : 4 ≤ q) (hr : 2 ≤ r) (free : QFree D V q)
    (ne : V.Nonempty) (degree : ∀ u ∈ V, r ≤ (outN D V u).card) : 80*r < 21*V.card :=
  let _ := hr; carrier_density_four cut free ne degree

theorem carrier_density_five_ge_two {q r D V} (cut : 5 ≤ q) (hr : 2 ≤ r) (free : QFree D V q)
    (ne : V.Nonempty) (degree : ∀ u ∈ V, r ≤ (outN D V u).card) : 200*r < 43*V.card :=
  let _ := hr; carrier_density_five cut free ne degree

theorem carrier_density_six_ge_two {q r D V} (cut : 6 ≤ q) (hr : 2 ≤ r) (free : QFree D V q)
    (ne : V.Nonempty) (degree : ∀ u ∈ V, r ≤ (outN D V u).card) : 50*r < 9*V.card :=
  let _ := hr; carrier_density_six cut free ne degree

theorem carrier_density_cdf_ge_two {q r D V} (cut : 3 ≤ q) (hr : 2 ≤ r) (free : QFree D V q)
    (ne : V.Nonempty) (degree : ∀ u ∈ V, r ≤ (outN D V u).card) : 100000000*r < 34665421*V.card :=
  let _ := hr; carrier_density_cdf cut free ne degree

theorem carrier_density_cdf_variance_ge_two {q r D V} (cut : 3 ≤ q) (hr : 2 ≤ r) (free : QFree D V q)
    (ne : V.Nonempty) (degree : ∀ u ∈ V, r ≤ (outN D V u).card) : 250000*r < 86659*V.card :=
  let _ := hr; carrier_density_cdf_variance cut free ne degree

ch_catalog_forward carrier_density_three_ge_two [cut, hr, free, ne, degree]
ch_catalog_forward carrier_density_five_flag_ge_two [cut, hr, free, ne, degree]
ch_catalog_forward carrier_density_four_ge_two [cut, hr, free, ne, degree]
ch_catalog_forward carrier_density_five_ge_two [cut, hr, free, ne, degree]
ch_catalog_forward carrier_density_six_ge_two [cut, hr, free, ne, degree]
ch_catalog_forward carrier_density_cdf_ge_two [cut, hr, free, ne, degree]
ch_catalog_forward carrier_density_cdf_variance_ge_two [cut, hr, free, ne, degree]

end LeanCH.BR.CatalogSync
