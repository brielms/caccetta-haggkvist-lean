import checkpoints.shen_extension.CatalogRuleRegistration
import checkpoints.graph_classes_20261130.ClusterNonModularity
import checkpoints.graph_classes_20261130.FlatDefectCollapse
import checkpoints.graph_classes_20261130.EntryAndSlackDefect
import checkpoints.graph_classes_20261130.CleanParentIdentities
import checkpoints.graph_classes_20261130.OutForkDefect
import checkpoints.graph_classes_20261130.RecursiveClusterTower

-- ClusterNonModularity
ch_catalog_forward LeanCH.BR.ClusterNonModularity.subset_fork_asymmetry_charge [hq, free, hceil, hs, hF, hne]
ch_catalog_forward LeanCH.BR.ClusterNonModularity.forkSet_weighted_first_moment_asymmetry [hq, free, hceil, hs, hF, μ, hμ]
ch_catalog_forward LeanCH.BR.ClusterNonModularity.forkSet_first_moment_asymmetry [hq, free, hceil, hs, hF]
-- Pass 5: retired 0-consumer `outN_mass_sq_identity` (restored `model_terminalTower_nonmodular` after Pass 5 leaf audit).
ch_catalog_forward LeanCH.BR.ClusterNonModularity.proper_cluster_exterior_asymmetry [small, free, hTV, hT2, hproper, hnn, hstrict]
ch_catalog_forward LeanCH.BR.ClusterNonModularity.cyclic_terminalCluster_exterior_asymmetry [hq, small, free, hu, hT, hT2, hnn, hstrict]
ch_catalog_forward LeanCH.BR.ClusterNonModularity.terminalTower_every_cyclic_level_nonmodular [hq, small, free, hnn, hstrict, hk1, hkd]
ch_catalog_forward LeanCH.BR.ClusterNonModularity.model_terminalTower_nonmodular [small, hnn, hstrict, hx0, hq]
ch_catalog_forward LeanCH.BR.ClusterNonModularity.dual_proper_cluster_in_asymmetry [small, free, hTV, hT2, hproper, hnn, hstrict]
ch_catalog_forward LeanCH.BR.ClusterNonModularity.dual_inCluster_exterior_asymmetry [hq, small, free, hu, hI, hI2, hnn, hstrict]
ch_catalog_forward LeanCH.BR.ClusterNonModularity.two_parent_reverse_symmDiff_floor [hq, small, free, hb, parents, hne, hpy, hyp, hnn, hmass, hhigh, hcols]
ch_catalog_forward LeanCH.BR.ClusterNonModularity.walk_sink_fork_or_cluster_exterior_defect [hq, small, free, hnn, hstrict, hwalk, hmax, hT]
ch_catalog_forward LeanCH.BR.ClusterNonModularity.equalized_walk_sink_or_exterior_defect [hq, small, free, hnn, hmass, hhigh, hrows, hwalk, hmax, hT]
ch_catalog_forward LeanCH.BR.ClusterNonModularity.smallRow_of_modular_clusters_and_twin_sinks [hq, small, free, hclass]
ch_catalog_forward LeanCH.BR.ClusterNonModularity.minOutDeg_lt_of_modular_clusters_and_twin_sinks [hq, small, free, hne, hdeg, hclass]

-- FlatDefectCollapse
ch_catalog_forward LeanCH.BR.FlatDefectCollapse.defectVerts_in_middle_block [hq, join, sat]
ch_catalog_forward LeanCH.BR.FlatDefectCollapse.defect_mark_omission_bound [hq, join, sat, ca, cb, mark]
ch_catalog_forward LeanCH.BR.FlatDefectCollapse.defect_forces_two_omissions [hq, join, sat, ca, cb, mark, hu, hv, harc, hmiss]
ch_catalog_forward LeanCH.BR.FlatDefectCollapse.singleton_omission_forces_source_eq [hq, join, sat, ca, cb, mark, small_gone]
ch_catalog_forward LeanCH.BR.FlatDefectCollapse.singleton_defect_period_two [hq, cycles, join, sat, one, hu, hv, harc, hmiss]
ch_catalog_forward LeanCH.BR.FlatDefectCollapse.defect_iso_size_lower [hq, small, join, sat, xp, strict, ca, cb, mark, sz, fix, pattern, iso]
ch_catalog_forward LeanCH.BR.FlatDefectCollapse.iso_balanced_forces_source_eq [hq, small, join, sat, xp, strict, ca, cb, mark, sz, fix, pattern, iso, half]
ch_catalog_forward LeanCH.BR.FlatDefectCollapse.flat_child_native_D_laws [hq, hsub, sat, hp, hflat, hzm, hzr, hwm, hwr, hπm, hπc]
ch_catalog_forward LeanCH.BR.FlatDefectCollapse.defect_heavy_in_out_cap [hq, small, hsub, hroom, sat, hp, hflat, hzm, hzp, hzr, hu]
ch_catalog_forward LeanCH.BR.FlatDefectCollapse.periodic_defect_on_child [hq, small, join, sat, ca, cb, mark, hu0, hv0, harc, hmiss, hc, hwn, hwm, hwr, hπn, hπm, hπc, hp, hflat, hzm, hzp, hzr]
ch_catalog_forward LeanCH.BR.FlatDefectCollapse.cycle_chain_bridge [cy, hdisj, hunion, hne₁, hne₂, P₁, P₂]
ch_catalog_forward LeanCH.BR.FlatDefectCollapse.iso_image_cycle_and_index_lock [hq, free, ca, cb, cc, hBC_ne, hBC_comp_ne, heq_sz, fix, iso, Pf, Qg, hmap, Pp, Pc]
ch_catalog_forward LeanCH.BR.FlatDefectCollapse.defect_iso_chain_bounds [hq, small, join, sat, xp, strict, ca, cb, cc, mark, sz, fix, pattern, iso, hu, hv, harc, hmiss]

-- EntryAndSlackDefect
ch_catalog_forward LeanCH.BR.EntryAndSlackDefect.tight_size_on_family [hq, hm_lo, hm_hi, cycles, count, modOne, law, tight]
ch_catalog_forward LeanCH.BR.EntryAndSlackDefect.entry_gate_defect_and_size [hq, small, cycles, sat, all_mark, modOne, hu, hv, harc, hmiss, law0, tight0]
ch_catalog_forward LeanCH.BR.EntryAndSlackDefect.flat_slack_non_iso [law_slack, hb, hslack, hzm, hzp, hzr]
ch_catalog_forward LeanCH.BR.EntryAndSlackDefect.slack_child_E_heavy_row [hsub, hxn, hxm, hrows, hlaw, hb, hslack]
ch_catalog_forward LeanCH.BR.EntryAndSlackDefect.slack_child_native_heavy_row [hsub, hwn, hwm, hrows, hlaw, hb, hslack]
ch_catalog_forward LeanCH.BR.EntryAndSlackDefect.raw_slack_strict_bill_floor [hq, ca, cm, xp, xm, rows, hp, dp, fromRaw, hb, hslack]

-- CleanParentIdentities
ch_catalog_forward LeanCH.BR.CleanParentIdentities.clean_parent_block_structure [hq, small, step, least, stop, multi, edge, no, ft, clean]
ch_catalog_forward LeanCH.BR.CleanParentIdentities.clean_parent_row_diff_H [hq, small, step, least, stop, multi, edge, no, inv, ft, clean]
ch_catalog_forward LeanCH.BR.CleanParentIdentities.clean_parent_col_diff_H [hq, small, step, least, stop, multi, edge, no, inv, ft, clean]
ch_catalog_forward LeanCH.BR.CleanParentIdentities.clean_parent_H1_col_eq_and_Htt [hq, small, step, least, stop, multi, edge, no, inv, ft, clean]
ch_catalog_forward LeanCH.BR.CleanParentIdentities.clean_parent_no_clean_head [hq, small, step, least, stop, multi, edge, no, ft, fh, clean_t, clean_h]
ch_catalog_forward LeanCH.BR.CleanParentIdentities.clean_parent_bipartite_merge_bounds [hq, small, step, least, stop, multi, edge, no, inv, ft, clean]
ch_catalog_forward LeanCH.BR.CleanParentIdentities.clean_parent_spanning_merge_bounds [hq, small, native, spans, step, least, stop, multi, edge, no, inv, ft, clean]
ch_catalog_forward LeanCH.BR.CleanParentIdentities.clean_parent_single_H1_row_dom [hq, small, step, least, stop, multi, edge, no, inv, ft, clean, hsingle]
ch_catalog_forward LeanCH.BR.CleanParentIdentities.clean_parent_H1_Y_exact_dist [hq, small, step, least, stop, multi, edge, no, ft, clean]

-- OutForkDefect
ch_catalog_forward LeanCH.BR.OutForkDefect.walk_overlap_defect [hq, free, w0, hw]
ch_catalog_forward LeanCH.BR.OutForkDefect.row_sum_defect_bound [hq, free, w0, hw, hmax]
ch_catalog_forward LeanCH.BR.OutForkDefect.order_defect_bound [hq, free, hdeg, hw]
ch_catalog_forward LeanCH.BR.OutForkDefect.independent_pair_asymmetry [hq, free, hceil, ha, hb, hne, hab, hba]
ch_catalog_forward LeanCH.BR.OutForkDefect.independent_pair_symmDiff_floor [hq, free, hceil, ha, hb, hne, hab, hba]
ch_catalog_forward LeanCH.BR.OutForkDefect.no_nonadj_outDominated [hq, free, hceil, ha, hb, hne, hab, hba, hwb, hstrict_a]
ch_catalog_forward LeanCH.BR.OutForkDefect.independent_set_asymmetry [hq, free, hceil, hIV, hI2, hind, ha]
ch_catalog_forward LeanCH.BR.OutForkDefect.forkSet_asymmetry_charge_nonempty [hq, free, hceil, hs, hne]
ch_catalog_forward LeanCH.BR.OutForkDefect.forkSet_le_asymmetry [hq, free, hceil, hs, hrow_s]
ch_catalog_forward LeanCH.BR.OutForkDefect.outFork_asymmetry_bridge [hq, free, w0, hceil, hrows, hw, hmax]
ch_catalog_forward LeanCH.BR.OutForkDefect.smallRow_of_sink_twinFork [hq, small, free, hsink]
ch_catalog_forward LeanCH.BR.OutForkDefect.model_common_exit_ceiling [X]
ch_catalog_forward LeanCH.BR.OutForkDefect.model_no_nonadj_outDominated [X, hq, ha, hb, hne, hab, hba]
ch_catalog_forward LeanCH.BR.OutForkDefect.model_outFork_asymmetry_bridge [hq, hw, hmax]
ch_catalog_forward LeanCH.BR.OutForkDefect.model_exists_fwd_or_asym_step [hq, hw, hmax]

-- RecursiveClusterTower
ch_catalog_forward LeanCH.BR.RecursiveClusterTower.strongly_connected_nonadj_card [free, hT2, hsc, hs]
ch_catalog_forward LeanCH.BR.RecursiveClusterTower.cyclic_terminalCluster_forkSet_card [free, hT, hT2, hs]
ch_catalog_forward LeanCH.BR.RecursiveClusterTower.cyclic_terminalCluster_forkSet_nonempty [hq, free, hT, hT2, hs]
ch_catalog_forward LeanCH.BR.RecursiveClusterTower.model_terminal_cluster_walk_bridge_forced_fork [X, hq]
ch_catalog_forward LeanCH.BR.RecursiveClusterTower.exists_terminalTower [hq, free, hpos, hx0, hne0]
ch_catalog_forward LeanCH.BR.RecursiveClusterTower.terminalTower_clique_ceiling [hq, free, hceil, hk1, hkd]
-- Pass 5: retired unsplit 0-consumer existential `model_exists_terminalTower`.
ch_catalog_forward LeanCH.BR.RecursiveClusterTower.exists_optimal_initial_nat_step [hq, free, hne, hpos]
ch_catalog_forward LeanCH.BR.RecursiveClusterTower.initialCluster_source_or_asymmetry_bound [hq, free, hpos, hceil, hu, hne]
ch_catalog_forward LeanCH.BR.RecursiveClusterTower.terminalTower_level_mass [hq, free, w', hk1, hkd]
ch_catalog_forward LeanCH.BR.RecursiveClusterTower.terminalTower_outN_partition [hq, free, tow, w']
ch_catalog_forward LeanCH.BR.RecursiveClusterTower.terminalTower_level_asymmetry_charge [hq, free, hceil, hkd, hne]
ch_catalog_forward LeanCH.BR.RecursiveClusterTower.terminalTower_total_asymmetry_bound [hq, free, hceil]
ch_catalog_forward LeanCH.BR.RecursiveClusterTower.terminalTower_total_asymmetry_bound_cyclic [hq, free, hceil, hex]

ch_catalog_forward LeanCH.BR.ClusterNonModularity.subForkAsym_subset_forkAsym [hF]
ch_catalog_forward LeanCH.BR.ClusterNonModularity.single_fork_pair_charge [hq, free, hceil, hs, hy]
ch_catalog_forward LeanCH.BR.FlatDefectCollapse.defectVert_switches [hq, join, sat, hw]
ch_catalog_forward LeanCH.BR.FlatDefectCollapse.defectVerts_nonempty_sides [hq, join, sat, hu, hv, harc, hmiss]
ch_catalog_forward LeanCH.BR.OutForkDefect.forkSet_eq_empty_of_noOutFork [hout, hu, hs]
ch_catalog_forward LeanCH.BR.OutForkDefect.forkAsym_eq_empty_of_forkSet_empty [he]
-- Pass 6: retired `outWalk_start_notMem_outN` (`688` events, `320` added, `0` consumers).
ch_catalog_forward LeanCH.BR.OutForkDefect.outWalk_overlap_mem [free, hw, hjm, hmq, hyj, hym]
ch_catalog_forward LeanCH.BR.OutForkDefect.hasCommonExitCeiling_of_smaller [small, free, w0, hstrict]
ch_catalog_forward LeanCH.BR.RecursiveClusterTower.bwdSet_eq_rev_outN_of_initial [hI, hs]
ch_catalog_forward LeanCH.BR.RecursiveClusterTower.terminalTower_level_fork_card [hk1, hkd]
ch_catalog_forward LeanCH.BR.RecursiveClusterTower.terminalTower_level_fork_nonempty [hq, hk1, hkd]
ch_catalog_forward LeanCH.BR.TerminalClusterDefect.fwdSet_eq_outN_of_outClosed [hT, hs]
ch_catalog_forward LeanCH.BR.TerminalClusterDefect.fwdSet_subset_erase_of_outClosed [hq, free, hT, hs]

namespace LeanCH.BR.CatalogGraphSets
open Finset BRq2 BRq3 BR45 WeightedSD OutFork CommonExitMargin
open OutForkDefect TerminalClusterDefect RecursiveClusterTower ClusterNonModularity

variable {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}

theorem strict_rows {w : ℕ → ℚ} {c : ℚ} (unit : mass V w = 1)
    (rows : ∀ u ∈ V, row q D V w u = c) (hi : 1 < c) :
    ∀ u ∈ V, mass V w < row q D V w u := fun u hu => by rwa [unit, rows u hu]

theorem weight_nonneg {w : ℕ → ℚ} (pos : ∀ u ∈ V, 0 < w u) :
    ∀ u ∈ V, 0 ≤ w u := fun u hu => (pos u hu).le

theorem native_row_cast (_free : QFree D V q) {w : ℕ → ℚ} (_unit : mass V w = 1) (v : ℕ) :
    ((row q D V w v : ℚ) : ℝ) = realRow q D V (fun i => (w i : ℝ)) v := OutFork.row_cast q D V w v

theorem native_mass_cast {w : ℕ → ℚ} (_unit : mass V w = 1) :
    ((mass V w : ℚ) : ℝ) = realMass V (fun i => (w i : ℝ)) := OutFork.mass_cast V w

-- Only an independently supplied orientation can introduce its reverse.
theorem reverse_regular {r} (free : QFree D V q) (_regular : OutEq r D V) :
    QFree (revDigraph D) V q := qfree_rev free

theorem reverse_walk (_free : QFree D V q) {a b L} (ha : a ∈ V) (p : Walk (revDigraph D) V a b L) :
    Walk D V b a L := walk_rev ha p

theorem closed_cluster_asym (_free : QFree D V q) {A T : Finset ℕ} (closed : IsOutClosed D A T)
    {x} (hx : x ∈ T) : clusterExtAsym D V T x ⊆ V \ A := clusterExtAsym_subset_sdiff_ambient closed hx

theorem partial_fork_mono {u s} (_arc : s ∈ outN D V u) {S T : Finset ℕ}
    (_first : S.Nonempty) (_last : T ⊆ forkSet D V u s) (sub : S ⊆ T) :
    subForkAsym D V s S ⊆ subForkAsym D V s T := subForkAsym_mono sub

theorem singleton_fork {u s y} (_fork : y ∈ forkSet D V u s) :
    subForkAsym D V s {y} = outN D V s \ outN D V y := subForkAsym_singleton

theorem fwdSet_on_arc {u s} (_arc : s ∈ outN D V u) :
    fwdSet D V u s ⊆ outN D V u := fwdSet_subset D V u s

theorem forkSet_on_arc {u s} (_arc : s ∈ outN D V u) :
    forkSet D V u s ⊆ outN D V u := forkSet_subset D V u s

theorem forkAsym_on_arc {u s} (_arc : s ∈ outN D V u) :
    forkAsym D V u s ⊆ outN D V s := forkAsym_subset D V u s

theorem bwdSet_on_arc {u s} (_arc : s ∈ outN D V u) :
    bwdSet D V u s ⊆ outN D V u := bwdSet_subset D V u s

theorem fork_disjoint_on_arc {u s} (_arc : s ∈ outN D V u) :
    Disjoint (fwdSet D V u s) (forkSet D V u s) := disjoint_fwdSet_forkSet D V u s

theorem prefix_at_one {u} (_walk : IsOutWalk D V q u) :
    commonOutPrefix D V u 1 = outN D V (u 0) := commonOutPrefix_one D V u

theorem prefix_at_next {u} (_walk : IsOutWalk D V q u) {k} (_hk : k < q) :
    commonOutPrefix D V u (k+1) = outN D (commonOutPrefix D V u k) (u k) := commonOutPrefix_succ D V u k

theorem towerBwd_on_walk {u} (_walk : IsOutWalk D V q u) {i k} (hi : i < k) (_hk : k < q) :
    towerBwd D V u k ⊆ bwdSet D V (u i) (u k) := towerBwd_subset_bwdSet hi

theorem towerFork_on_walk {u} (_walk : IsOutWalk D V q u) {i k} (hi : i < k) (_hk : k < q) :
    towerFork D V u k ⊆ forkSet D V (u i) (u k) := towerFork_subset_forkSet hi

theorem towerForkAsym_on_walk {u} (_walk : IsOutWalk D V q u) {i k} (hi : i < k) (_hk : k < q) :
    towerForkAsym D V u k ⊆ forkAsym D V (u i) (u k) := towerForkAsym_subset_forkAsym hi

ch_catalog_forward strict_rows [unit, rows, hi]
ch_catalog_forward weight_nonneg [pos]
-- Pass 5: retired 0-consumer cast spammers `native_row_cast` (`1,872` events) & `native_mass_cast` (`468` events).
ch_catalog_forward reverse_regular [free, _regular]
ch_catalog_forward reverse_walk [_free, ha, p]
ch_catalog_forward closed_cluster_asym [_free, closed, hx]
ch_catalog_forward partial_fork_mono [_arc, _first, _last, sub]
ch_catalog_forward singleton_fork [_fork]
ch_catalog_forward fwdSet_on_arc [_arc]
ch_catalog_forward forkSet_on_arc [_arc]
ch_catalog_forward forkAsym_on_arc [_arc]
ch_catalog_forward bwdSet_on_arc [_arc]
ch_catalog_forward fork_disjoint_on_arc [_arc]
-- Pass 6: retired `prefix_at_one` & `prefix_at_next` (`976` events, `448` added, `0` consumers).
ch_catalog_forward towerBwd_on_walk [_walk, hi, _hk]
ch_catalog_forward towerFork_on_walk [_walk, hi, _hk]
ch_catalog_forward towerForkAsym_on_walk [_walk, hi, _hk]

end LeanCH.BR.CatalogGraphSets
