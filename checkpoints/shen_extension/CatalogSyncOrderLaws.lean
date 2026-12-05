import checkpoints.shen_extension.CatalogRuleRegistration
import checkpoints.pair_count_20261130.PublicPairCount
import checkpoints.kernel_20261201.PublicPairBoost
import checkpoints.kernel_20261201.PublicGradedKernel
import checkpoints.laws_external_20261130.PublicShapeRegistry
import checkpoints.laws_external_20261130.PublicFrontier
import checkpoints.laws_external_20261130.PublicExcursion
import checkpoints.laws_external_20261130.PublicLevels
import checkpoints.laws_external_20261130.PublicAssembly

-- PublicPairCount
ch_catalog_forward LeanCH.Results.cubic_region_set [row, cube, ne, degree, free]
ch_catalog_forward LeanCH.Results.cubic_region [order, positive, loopless, degree, row, cube]
ch_catalog_forward LeanCH.Results.from_degree_232 [order, large, loopless, degree, row]
ch_catalog_forward LeanCH.Results.above_diagonal_32 [order, positive, loopless, degree, gap]
ch_catalog_forward LeanCH.Results.strip_frontier [row, open_case]

-- PublicPairBoost
ch_catalog_forward LeanCH.Results.cubic_region_43 [order, positive, loopless, degree, row, cube]
ch_catalog_forward LeanCH.Results.from_degree_43 [order, large, loopless, degree, row]
ch_catalog_forward LeanCH.Results.above_diagonal_2 [order, positive, loopless, degree, gap]
ch_catalog_forward LeanCH.Results.strip_frontier_43 [row, open_case]
ch_catalog_forward LeanCH.Results.cubic_region_80 [order, positive, loopless, degree, row, cube]
ch_catalog_forward LeanCH.Results.from_degree_80 [order, large, loopless, degree, row]
ch_catalog_forward LeanCH.Results.above_diagonal_10 [order, positive, loopless, degree, gap]
ch_catalog_forward LeanCH.Results.strip_frontier_80 [row, open_case]
ch_catalog_forward LeanCH.Results.cubic_region_89 [order, positive, loopless, degree, row, cube]
ch_catalog_forward LeanCH.Results.from_degree_90 [order, large, loopless, degree, row]
ch_catalog_forward LeanCH.Results.above_diagonal_13 [order, positive, loopless, degree, gap]
ch_catalog_forward LeanCH.Results.strip_frontier_90 [row, open_case]

-- PublicGradedKernel
ch_catalog_forward LeanCH.Results.abcz_harmonic_bound [hq, hfree, hne, hmin]
ch_catalog_forward LeanCH.Results.graded_linear_T_le_3 [hρ, hTq, hT3, ha, hfree, deg]
ch_catalog_forward LeanCH.Results.graded_linear_T_le_4_of_q_ge_8 [hq8, hρ, hT4, ha, hfree, deg]
ch_catalog_forward LeanCH.Results.graded_linear_of_two_rho_le [hρ, h2ρ, hTq, ha, hfree, deg]
ch_catalog_forward LeanCH.Results.graded_linear_of_T_le_half_q_sub_sqrt [hρ, hTq, hG, hquad, ha, hfree, deg]
ch_catalog_forward LeanCH.Results.graded_lipschitz_of_T_le_half_q_sub_sqrt [hf_anti, hf_lip, hf0, hTq, hG, hquad, ha, hfree, deg]
ch_catalog_forward LeanCH.Results.graded_const_of_T_le_half_q_sub_sqrt [hr, hTq, hG, hquad, ha, hfree, deg]
ch_catalog_forward LeanCH.Results.two_free_ball_sum_le [h2m, hfree]
ch_catalog_forward LeanCH.Results.two_free_layered_lower_bound [h2m, hMT, ha, hfree, hA_lb, hg_anti, hg_lb]
ch_catalog_forward LeanCH.Results.graded_linear_full_ge_sqrt_19_96 [hR, hquad, ha, hfree, deg]
ch_catalog_forward LeanCH.Results.ch_pivot_contraction_bound [hr1, hrq0, hQ0, hquad0, hq0, hne, hfree, hmin]
ch_catalog_forward LeanCH.Results.two_free_cut_ball_sum_le [h2m, hfree, hPW]
ch_catalog_forward LeanCH.Results.two_free_cut_lower_bound [h2m, hMT, ha, hfree, hA_lb, hg_anti, hg_lb]
ch_catalog_forward LeanCH.Results.two_free_cut_lower_bound_of_ge_sqrt [h2m, hMT, ha, hfree, hA_lb, hg_anti, hg_lb, hsqrt]
ch_catalog_forward LeanCH.Results.graded_linear_full_ge_65_144 [hR, hquad, ha, hfree, deg]
ch_catalog_forward LeanCH.Results.graded_noninc_T_le_3_lt_q [hf_anti, hf0, hTq, hT3, ha, hfree, deg]
ch_catalog_forward LeanCH.Results.graded_noninc_T_le_3_sharp [hf_anti, hf0, hf1, hno1, hTq, hT3, ha, hfree, deg]
ch_catalog_forward LeanCH.Results.two_free_layer_restricted_bound [h2m, hmM, hMT, ha, hfree]
ch_catalog_forward LeanCH.Results.two_free_scc_hybrid_bound [h2m, hfree]
ch_catalog_forward LeanCH.Results.open_ball_layer_growth_of_pivot_ch [hq0, hQ0, hquad0, ha, hfree, hdeg, hd1, hdq0]
ch_catalog_forward LeanCH.Results.sl0_t2_f0_eq_q_eq_f1_d1 [hq, hfree, hXsub, hXcard, hXdeg, hmin]
ch_catalog_forward LeanCH.Results.blowup_minOut_transfer [hM, hWne, hfree, hdom]
ch_catalog_forward LeanCH.Results.blowup_ch_implies_weighted_dom_gt [hCH, hM, hWne, hfree, hdom]
ch_catalog_forward LeanCH.Results.blowup_unconditional_weighted_dom_pivot [hM1, hMq0, hQ0, hquad0, hq0, hWne, hfree, hdom]
ch_catalog_forward LeanCH.Results.power_blowup_ch_implies_weighted_dom_gt [hk, hM, hCH, hWne, hfree, hdom]
ch_catalog_forward LeanCH.Results.graded_boundary_bleed_bound [hf_anti, hf_lip, hf0, hmq, hG, hquad, ha, hfree, hdeg, hA_lb]
ch_catalog_forward LeanCH.Results.graded_const_ge_mid [hr, hRT, hT2R, hTq, hG, hquad, ha, hfree, deg]
ch_catalog_forward LeanCH.Results.graded_const_full_ge_19_24 [hr, hKR, hG, hquad, ha, hfree, deg]
ch_catalog_forward LeanCH.Results.graded_noninc_T_le_2_complete [hf_anti, hf0, hTq, hT2, ha, hfree, deg]
ch_catalog_forward LeanCH.Results.graded_noninc_T_le_3_diag_f2_le_1 [hq, hf2, ha, hfree, deg0, deg1, deg2]

-- PublicShapeRegistry
ch_catalog_forward LeanCH.Results.registered_climb_sound [hq, hr, free, ne, deg]

-- PublicFrontier
ch_catalog_forward LeanCH.Results.two_unit_half_depth [free, hu, degree, hr, slack, half, root, mass]
ch_catalog_forward LeanCH.Results.one_unit_half_depth [free, hu, degree, r10, rq, strip, half, root, mass]
ch_catalog_forward LeanCH.Results.quarter_budget_half_depth [free, hu, degree, hr, x2, size, long, half, root, mass]
ch_catalog_forward LeanCH.Results.peak_before_failure [free, hu, degree, hr, x2, size, long, half, root, miss]
ch_catalog_forward LeanCH.Results.peak_before_failure_general [free, hu, degree, r3, root, time, tri, fit, slack, long, clock, miss]
ch_catalog_forward LeanCH.Results.level_of_no_residual [r2, rq, strip, half, none, prior, free, deg]
ch_catalog_forward LeanCH.Results.order_of_winding [sheets, nonempty, degree, wind, range]
ch_catalog_forward LeanCH.Results.odd_region_order [r2, rq, odd, cert, ne, degree, free]

-- PublicExcursion
ch_catalog_forward LeanCH.Results.excursion_payment [free, hu, deg, rq, short, proper]
ch_catalog_forward LeanCH.Results.history_before_all_tail_dip [free, hu, deg, rq, q3, account, root, prior, small]
ch_catalog_forward LeanCH.Results.two_unit_diagonal_fan [free, hu, deg, r10, rq, range, k2, half, flat, top, dip]
ch_catalog_forward LeanCH.Results.law_D_strip_exact_growth [growth, free, order, q2, r1, rq]
ch_catalog_forward LeanCH.Results.law_D_first_subdiagonal_exact_growth [growth, free, order, q3]
ch_catalog_forward LeanCH.Results.single_return_triangle [free, av, bv, rank, up, closed, deg, width, allReach, am, bm, back, parent, hr, time, room]
ch_catalog_forward LeanCH.Results.puncture_deficit [free, hu, time, deg, ch, ne, area]

-- PublicLevels
ch_catalog_forward LeanCH.Results.failure_pays_earlier_excess [free, hu, deg, half, time, width, np, size, safe, d2, dr, dq, win, dk, short, low, previous, terminal]
ch_catalog_forward LeanCH.Results.excursion_level_floor [cert, free, hu, reg, r3, rq, strip, k1, half, time, ind, tri, fit, slack, prices, clock, low, terminal]
ch_catalog_forward LeanCH.Results.geometric_level_floor [cert, free, hu, reg, r3, rq, strip, k1, half, time, ind, tri, fit, slack, prices, clock, low, terminal]
ch_catalog_forward LeanCH.Results.local_window_no_dip [free, hu, deg, r3, first, time, peak, tri, fit, slack, prices, clock]
ch_catalog_forward LeanCH.Results.no_dip_height_four_prices [free, hu, degree, r3, root, time, mass, tri, fit, slack, runs, clock]
ch_catalog_forward LeanCH.Results.returning_rows [free, hu, time, deg, deficit, size]
ch_catalog_forward LeanCH.Results.violation_returning_rows [free, hu, time, deg, account, bad]
ch_catalog_forward LeanCH.Results.law_D_tight_first_subdiagonal_small [cut, free, order, deg]

-- PublicAssembly
ch_catalog_forward LeanCH.Results.ch_of_successor_floors [r2, rq, succ]
ch_catalog_forward LeanCH.Results.ch_of_direct_or_joint [r3, rq, sound, cert, ind]
ch_catalog_forward LeanCH.Results.ch_of_paired_checks [r2, rq, bounded, large]
ch_catalog_forward LeanCH.Results.acyclic_shell_retained_order [free, hu, deg, kq, acyclic, hd, hpos, hsize, width, tpos, short, ch]
ch_catalog_forward LeanCH.Results.acyclic_second_shell [free, hu, deg, q3, d1, dr, first, second, acyclic, short, ch]
ch_catalog_forward LeanCH.Results.position_pair_price [free, hu, deg, half, time, width, np, size, safe, d2, dr, dq, win, dk, short, low, previous, terminal]
ch_catalog_forward LeanCH.Results.retained_suffix_order [free, hu, deg, rpos, start, span, time, clock, flat, terminal, loss, cert]
ch_catalog_forward LeanCH.Results.retained_suffix_flat_until_last_two [free, hu, deg, hr, slack, k2, time, flat, pen, top, prev, terminal, three, four]
ch_catalog_forward LeanCH.Results.joint_level_successor_floor [sound, cert, free, hu, reg, r3, rq, strip, k1, half, time, ind, tri, fit, slack, prices, clock, low, terminal]
ch_catalog_forward LeanCH.Results.all_prefix_level_floor [cert, free, hu, reg, r3, rq, strip, k1, half, time, ind, tri, fit, slack, prices, clock, low, terminal]


namespace LeanCH.BR.CatalogOrderLaws
open Finset BRq2 BRq3

theorem tight_three_ball {D V r u j} (boundary : Compose.Boundary.BoundaryRegular 3 r)
    (free : QFree D V 3) (size : V.card = 3 * r + 1) (degree : ∀ v ∈ V, r ≤ (outN D V v).card)
    (hu : u ∈ V) (time : j ≤ 3) : (ball D V u j).card = 1+j*r :=
  Results.tight_boundary_iff_exact_growth_three.mp boundary D V free size degree u hu j time

theorem fast_prefix_accepts {q r last : ℕ} {ws : List ℕ} (fast : ExtInboxPrefixFast.fast q r ws last = true) :
    ExtInboxPrefixC2.rule q r ws last = true := by
  simpa only [Results.all_prefix_fast_eq] using fast

theorem prefix_contradiction {q r u last : ℕ} {D : CH.Digraph} {V : Finset ℕ} {ws : List ℕ}
    (ind : ∀ d, 1 ≤ d → d < r → ∀ (G : CH.Digraph) (W : Finset ℕ), W.Nonempty →
      (∀ v ∈ W, d ≤ (outN G W v).card) → QFree G W q → q * d < W.card)
    (free : QFree D V q) (degree : ∀ v ∈ V, r ≤ (outN D V v).card) (hu : u ∈ V)
    (tight : (outN D V u).card = r)
    (layers : ∀ i < ws.length, (DotTwoPassShellTransport.layer D V (i + 1) u).card = ws.getD i 0)
    (lastSize : (DotTwoPassShellTransport.layer D V (ws.length + 1) u).card ≤ last)
    (accepted : ExtInboxPrefixC2.rule q r ws last = true) : False :=
  Results.all_prefix_rule_sound ind D V u ws last free degree hu tight layers lastSize accepted

theorem suffix_contradiction {q r u last : ℕ} {D : CH.Digraph} {V : Finset ℕ} {ws : List ℕ}
    (ind : ∀ d, 1 ≤ d → d < r → ∀ (G : CH.Digraph) (W : Finset ℕ), W.Nonempty →
      (∀ v ∈ W, d ≤ (outN G W v).card) → QFree G W q → q * d < W.card)
    (free : QFree D V q) (degree : ∀ v ∈ V, r ≤ (outN D V v).card) (hu : u ∈ V)
    (tight : (outN D V u).card = r)
    (layers : ∀ i < ws.length, (DotTwoPassShellTransport.layer D V (i + 1) u).card = ws.getD i 0)
    (lastSize : (DotTwoPassShellTransport.layer D V (ws.length + 1) u).card ≤ last)
    (accepted : ExtInboxFlatSuffixPattern.suffixPat q r ws last = true) : False :=
  Results.retained_suffix_pattern_sound ind D V u ws last free degree hu tight layers lastSize accepted


theorem strip_degree_bound {D V q r} (row : r ≤ q) (ne : Finset.Nonempty V)
    (degree : ∀ u ∈ V, r ≤ (outN D V u).card) (free : QFree D V q) (cap : V.card ≤ q * r) : r < 43 :=
  (Results.strip_frontier_43_finite (show (q,r) ∈ _ from ⟨row,D,V,ne,degree,free,cap⟩)).2

theorem strip_cutoff_bound {D V q r} (row : r ≤ q) (ne : Finset.Nonempty V)
    (degree : ∀ u ∈ V, r ≤ (outN D V u).card) (free : QFree D V q) (cap : V.card ≤ q * r) : q < 43 :=
  (Results.strip_frontier_43_finite (show (q,r) ∈ _ from ⟨row,D,V,ne,degree,free,cap⟩)).1

theorem strip_degree_pairCount {D V q r} (row : r ≤ q) (ne : Finset.Nonempty V)
    (degree : ∀ u ∈ V, r ≤ (outN D V u).card) (free : QFree D V q) (cap : V.card ≤ q * r) : r < 232 :=
  (Results.strip_frontier_finite (show (q,r) ∈ _ from ⟨row,D,V,ne,degree,free,cap⟩)).2

theorem strip_cutoff_pairCount {D V q r} (row : r ≤ q) (ne : Finset.Nonempty V)
    (degree : ∀ u ∈ V, r ≤ (outN D V u).card) (free : QFree D V q) (cap : V.card ≤ q * r) : q < 263 :=
  (Results.strip_frontier_finite (show (q,r) ∈ _ from ⟨row,D,V,ne,degree,free,cap⟩)).1

theorem strip_degree_pairBoost80 {D V q r} (row : r ≤ q) (ne : Finset.Nonempty V)
    (degree : ∀ u ∈ V, r ≤ (outN D V u).card) (free : QFree D V q) (cap : V.card ≤ q * r) : r < 80 :=
  (Results.strip_frontier_80_finite (show (q,r) ∈ _ from ⟨row,D,V,ne,degree,free,cap⟩)).2

theorem strip_cutoff_pairBoost80 {D V q r} (row : r ≤ q) (ne : Finset.Nonempty V)
    (degree : ∀ u ∈ V, r ≤ (outN D V u).card) (free : QFree D V q) (cap : V.card ≤ q * r) : q < 89 :=
  (Results.strip_frontier_80_finite (show (q,r) ∈ _ from ⟨row,D,V,ne,degree,free,cap⟩)).1

theorem strip_degree_pairBoost90 {D V q r} (row : r ≤ q) (ne : Finset.Nonempty V)
    (degree : ∀ u ∈ V, r ≤ (outN D V u).card) (free : QFree D V q) (cap : V.card ≤ q * r) : r < 90 :=
  (Results.strip_frontier_90_finite (show (q,r) ∈ _ from ⟨row,D,V,ne,degree,free,cap⟩)).2

theorem strip_cutoff_pairBoost90 {D V q r} (row : r ≤ q) (ne : Finset.Nonempty V)
    (degree : ∀ u ∈ V, r ≤ (outN D V u).card) (free : QFree D V q) (cap : V.card ≤ q * r) : q < 102 :=
  (Results.strip_frontier_90_finite (show (q,r) ∈ _ from ⟨row,D,V,ne,degree,free,cap⟩)).1

ch_catalog_forward tight_three_ball [boundary, free, size, degree, hu, time]
ch_catalog_forward fast_prefix_accepts [fast]
ch_catalog_forward prefix_contradiction [ind, free, degree, hu, tight, layers, lastSize, accepted]
ch_catalog_forward suffix_contradiction [ind, free, degree, hu, tight, layers, lastSize, accepted]
ch_catalog_forward strip_degree_bound [row, ne, degree, free, cap]
ch_catalog_forward strip_cutoff_bound [row, ne, degree, free, cap]

ch_catalog_forward strip_degree_pairCount [row, ne, degree, free, cap]
ch_catalog_forward strip_cutoff_pairCount [row, ne, degree, free, cap]

ch_catalog_forward strip_degree_pairBoost80 [row, ne, degree, free, cap]
ch_catalog_forward strip_cutoff_pairBoost80 [row, ne, degree, free, cap]

ch_catalog_forward strip_degree_pairBoost90 [row, ne, degree, free, cap]
ch_catalog_forward strip_cutoff_pairBoost90 [row, ne, degree, free, cap]

end LeanCH.BR.CatalogOrderLaws
