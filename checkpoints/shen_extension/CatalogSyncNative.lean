import checkpoints.shen_extension.CatalogRuleRegistration
import checkpoints.shen_extension.CatalogSyncBridges
import checkpoints.shen_extension.CHRootExclusions
import checkpoints.graph_classes_20261130.NoOutFork
import checkpoints.shen_extension.TightCycleSuccessor
import checkpoints.shen_extension.CHFamilyDeclarations

-- CatalogSyncBridges
ch_catalog_forward LeanCH.BR.CatalogSync.source_free [X]
ch_catalog_forward LeanCH.BR.CatalogSync.source_live [X]
ch_catalog_forward LeanCH.BR.CatalogSync.source_degree [X]
ch_catalog_forward LeanCH.BR.CatalogSync.source_thinned_sub [X]
ch_catalog_forward LeanCH.BR.CatalogSync.source_thinned_regular [X]
ch_catalog_forward LeanCH.BR.CatalogSync.source_thinned_free [X]
ch_catalog_forward LeanCH.BR.CatalogSync.model_free [X]
ch_catalog_forward LeanCH.BR.CatalogSync.model_live [X]
ch_catalog_forward LeanCH.BR.CatalogSync.bad_degree [bad]
ch_catalog_forward LeanCH.BR.CatalogSync.bad_degree_pos [bad]
ch_catalog_forward LeanCH.BR.CatalogSync.bad_live [bad]
ch_catalog_forward LeanCH.BR.CatalogSync.bad_cutoff_three [bad]
ch_catalog_forward LeanCH.BR.CatalogSync.two_of_three [cut]
ch_catalog_forward LeanCH.BR.CatalogSync.one_of_two [cut]
ch_catalog_forward LeanCH.BR.CatalogSync.bad_free [bad]
ch_catalog_forward LeanCH.BR.CatalogSync.bad_cover [bad]
ch_catalog_forward LeanCH.BR.CatalogSync.bad_below [bad]
ch_catalog_forward LeanCH.BR.CatalogSync.unpack_below [orders]
ch_catalog_forward LeanCH.BR.CatalogSync.unpack_packing [orders, hq, time, size]
ch_catalog_forward LeanCH.BR.CatalogSync.source_below [X, cap]
ch_catalog_forward LeanCH.BR.CatalogSync.source_cover [X, order, cap]
ch_catalog_forward LeanCH.BR.CatalogSync.model_below [X, deg, cap]
ch_catalog_forward LeanCH.BR.CatalogSync.regular_lower [reg]
ch_catalog_forward LeanCH.BR.CatalogSync.source_packing [X, hq, below, time, size]
ch_catalog_forward LeanCH.BR.CatalogSync.bad_outdegree [bad]
ch_catalog_forward LeanCH.BR.CatalogSync.carrier_outdegree [hq, hr, ne, free, degree]
ch_catalog_forward LeanCH.BR.CatalogSync.oriented [free, hq]
ch_catalog_forward LeanCH.BR.CatalogSync.three_free [free, hq]
ch_catalog_forward LeanCH.BR.CatalogSync.carrier_three_semidegree [free, hq, ne, degree, incoming]
ch_catalog_forward LeanCH.BR.CatalogSync.subtype_noOutFork [fork]
ch_catalog_forward LeanCH.BR.CatalogSync.triangle_free [free, hq]
ch_catalog_forward LeanCH.BR.CatalogSync.fisher_equalizer [cols]
ch_catalog_forward LeanCH.BR.CatalogSync.fisher_simplex [pos, unit]
ch_catalog_forward LeanCH.BR.CatalogSync.fisher_positive [pos]
ch_catalog_forward LeanCH.BR.CatalogSync.inverse_row_positive [hq, ne, cols, high, pos, unit]
ch_catalog_forward LeanCH.BR.CatalogSync.inverse_mass_lt_one [hq, ne, cols, high, pos, unit]
ch_catalog_forward LeanCH.BR.CatalogSync.carrier_weighted_growth [hq, ne, free, pos]
ch_catalog_forward LeanCH.BR.CatalogSync.model_weighted_growth [X, hq]
ch_catalog_forward LeanCH.BR.CatalogSync.model_modular_false [X, hq, small, clusters]
ch_catalog_forward LeanCH.BR.CatalogSync.strict_smallRow_false [small, live, pos, high]
ch_catalog_forward LeanCH.BR.CatalogSync.semidegree_false [hq, ne, free, outgoing, incoming, tooSmall]
ch_catalog_forward LeanCH.BR.CatalogSync.noOutFork_of_inRound [hq, free, ord]
ch_catalog_forward LeanCH.BR.CatalogSync.bad_noOutFork_false [bad, fork]
ch_catalog_forward LeanCH.BR.CatalogSync.bad_noInFork_false [bad, fork]
ch_catalog_forward LeanCH.BR.CatalogSync.bad_cubic_false [bad, wide, cube]
ch_catalog_forward LeanCH.BR.CatalogSync.regular_degree_vertex [reg, hu, bound]
ch_catalog_forward LeanCH.BR.CatalogSync.bad_density_three [bad, cut]
ch_catalog_forward LeanCH.BR.CatalogSync.carrier_density_three [cut, free, ne, degree]
ch_catalog_forward LeanCH.BR.CatalogSync.bad_density_five_flag [bad, cut]
ch_catalog_forward LeanCH.BR.CatalogSync.carrier_density_five_flag [cut, free, ne, degree]
ch_catalog_forward LeanCH.BR.CatalogSync.bad_density_four [bad, cut]
ch_catalog_forward LeanCH.BR.CatalogSync.carrier_density_four [cut, free, ne, degree]
ch_catalog_forward LeanCH.BR.CatalogSync.bad_density_five [bad, cut]
ch_catalog_forward LeanCH.BR.CatalogSync.carrier_density_five [cut, free, ne, degree]
ch_catalog_forward LeanCH.BR.CatalogSync.bad_density_six [bad, cut]
ch_catalog_forward LeanCH.BR.CatalogSync.carrier_density_six [cut, free, ne, degree]
ch_catalog_forward LeanCH.BR.CatalogSync.repair_join [marks]
ch_catalog_forward LeanCH.BR.CatalogSync.orbit_sat [geometry]
ch_catalog_forward LeanCH.BR.CatalogSync.flat_defect_omissions [X, hq, join, sat]
ch_catalog_forward LeanCH.BR.CatalogSync.repair_slack_row [X, cycles, children, pos, unit, rows, mem, slack]

ch_catalog_forward LeanCH.BR.CatalogSync.missing_star_false [free, hq, hr, degree, star]
ch_catalog_forward LeanCH.BR.CatalogSync.missing_matching_law [free, hq, ne, matching]
ch_catalog_forward LeanCH.BR.CatalogSync.smallRow_three_of_law [free, law]

ch_catalog_forward LeanCH.BR.CatalogSync.bad_density_cdf [bad, cut]
ch_catalog_forward LeanCH.BR.CatalogSync.carrier_density_cdf [cut, free, ne, degree]
ch_catalog_forward LeanCH.BR.CatalogSync.bad_density_cdf_variance [bad, cut]
ch_catalog_forward LeanCH.BR.CatalogSync.carrier_density_cdf_variance [cut, free, ne, degree]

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
ch_catalog_forward LeanCH.BR.Closure.ShortestCycleWeights.Model.positive [self]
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
