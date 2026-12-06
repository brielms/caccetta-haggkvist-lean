import checkpoints.shen_extension.CatalogRuleRegistration
import checkpoints.above_diagonal.AboveDiagonalAll
import checkpoints.subdiagonal.Order
import checkpoints.subdiagonal.RowPacking
import checkpoints.subdiagonal.RetainedJump
import checkpoints.subdiagonal.Winding
import checkpoints.graph_classes_20261130.NoOutFork
import checkpoints.graph_classes_20261130.CommonExitMargin
import checkpoints.graph_classes_20261130.DominanceCycle
import checkpoints.graph_classes_20261130.TerminalClusterDefect
import checkpoints.graph_classes_20261130.GraphCover

-- AboveDiagonalAll
ch_catalog_forward LeanCH.Results.ch_of_deg_le_ceilDiv [order, positive, diag, loopless, degree]
ch_catalog_forward LeanCH.Results.ch_above_diagonal [order, positive, above, loopless, degree]

ch_catalog_forward LeanCH.AboveDiagonal.cCheckCell_sound [r10, rq, hstrip, hok, hInd]

-- Order
ch_catalog_forward LeanCH.BR.RowPacking.iterated_order [hq, hd, base, time, free, live, deg, size]
ch_catalog_forward LeanCH.Results.retained_degrees_of_lt_cutoff [limit]
ch_catalog_forward LeanCH.Results.ch_of_packing_window [hn, hq, below, time, size, window, loopless, degree]

-- RowPacking
ch_catalog_forward LeanCH.BR.RowPacking.exists_sparse [free, live, parent, size, time]
ch_catalog_forward LeanCH.BR.RowPacking.degree_after_delete [deg, sparse]

-- RetainedJump
ch_catalog_forward LeanCH.AboveDiagonal.dpMonotone_of_retained_jump [free, hz, deg, pref, jump, d2, dr, dq, known, aq]

-- Winding
ch_catalog_forward LeanCH.Results.order_of_diagonal_winding [sheets, ne, deg, wind, range]
ch_catalog_forward LeanCH.Results.binary_diagonal_window [ne, deg, wind, range]

-- NoOutFork (Pass 5: `OutFork.exists_sink` superseded by Module #33 `outFork_exists_sink_all_q`)
ch_catalog_forward LeanCH.BR.OutFork.packing_contra [hq, w0, hcon, tV, hmax, uV, ha, hd]
ch_catalog_forward LeanCH.BR.OutFork.sinkChain_row [hq, free, hsc, w0, hne]
ch_catalog_forward LeanCH.BR.OutFork.sinkChain_of_noOutFork [q3, free, noFork]

-- CommonExitMargin
ch_catalog_forward LeanCH.BR.CommonExitMargin.common_exit_ceiling [small, free, mv, two, outside, common, nn, strict]
ch_catalog_forward LeanCH.BR.CommonExitMargin.some_row_pays [small, free, mv, two, proper, outside, common, nn, strict]
ch_catalog_forward LeanCH.BR.CommonExitMargin.connected_loss_floor [small, free, mv, two, proper, targets, connected, nn, strict, scores]
ch_catalog_forward LeanCH.BR.CommonExitMargin.equalized_connected_loss [small, free, nn, high, equal, mv, two, proper, targets, connected]

-- DominanceCycle (Pass 5: retired unsplit 0-consumer existential `model_terminal_from`)
ch_catalog_forward LeanCH.BR.DominanceCycle.closed_walk_component [free, hq, positive, closed]
ch_catalog_forward LeanCH.BR.DominanceCycle.model_acyclic [X, hq]
ch_catalog_forward LeanCH.BR.DominanceCycle.model_terminal [X, hq]

-- TerminalClusterDefect
ch_catalog_forward LeanCH.BR.TerminalClusterDefect.outN_four_way_mass [hq, free, hs]
ch_catalog_forward LeanCH.BR.TerminalClusterDefect.transitive_arc_ceiling [hq, free, hceil, hu, hs]
ch_catalog_forward LeanCH.BR.TerminalClusterDefect.reverse_nbhd_excess_bound [hq, free, hceil, hu, hs]
ch_catalog_forward LeanCH.BR.TerminalClusterDefect.excess_degree_non_dominating_source [hq, free, hceil, hu, hs, hex]
ch_catalog_forward LeanCH.BR.TerminalClusterDefect.source_fork_asymmetry_bound [hq, free, hceil, hu, hs, hne]
ch_catalog_forward LeanCH.BR.TerminalClusterDefect.model_terminal_bwd_or_fork [X, hq]
ch_catalog_forward LeanCH.BR.TerminalClusterDefect.terminalCluster_dichotomy [free, hT]
ch_catalog_forward LeanCH.BR.TerminalClusterDefect.weighted_digon_free_fwd_step [hq, free, hT, hwpos]
ch_catalog_forward LeanCH.BR.TerminalClusterDefect.weighted_abcz_harmonic_bound [hq, free, hne, hpos, hsinkless]
ch_catalog_forward LeanCH.BR.TerminalClusterDefect.terminalCluster_abcz_nat_step [hq, free, hT, hsinkless, hpos]
ch_catalog_forward LeanCH.BR.TerminalClusterDefect.terminalCluster_abcz_rat_step [hq, free, hT, hsinkless, hwpos]
ch_catalog_forward LeanCH.BR.TerminalClusterDefect.exists_optimal_terminal_nat_step [hq, free, hne, hpos]
ch_catalog_forward LeanCH.BR.TerminalClusterDefect.model_terminal_cluster_walk_bridge [X, hq]

-- GraphCover
ch_catalog_forward LeanCH.BR.GraphCover.project_walk [w]
ch_catalog_forward LeanCH.BR.GraphCover.cover_free [wind]
ch_catalog_forward LeanCH.BR.GraphCover.ch_of_windable [mpos, ne, deg, wind, ch]
ch_catalog_forward LeanCH.BR.GraphCover.binary_window [free, ne, deg, window, wind]
ch_catalog_forward LeanCH.BR.GraphCover.short_trace_simple [free, tr, closed, cap]
ch_catalog_forward LeanCH.BR.GraphCover.windable_of_odd_cycles [free, odd]

namespace LeanCH.BR.CatalogStructure
open Finset BRq2 BRq3

theorem diagonal_order {D V q r} (free : QFree D V q) (ne : V.Nonempty)
    (degree : ∀ i ∈ V, r ≤ (outN D V i).card) (row : r ≤ q) : q*r < V.card :=
  Results.above_diagonal_all row D V ne degree free

theorem diagonal_host_false {D V q r} (free : QFree D V q) (ne : V.Nonempty)
    (degree : ∀ i ∈ V, r ≤ (outN D V i).card) (row : r ≤ q) (cap : V.card ≤ q * r) : False :=
  Results.noHost_of_le_cutoff row D V ne cap free degree

ch_catalog_forward diagonal_order [free, ne, degree, row]
ch_catalog_forward diagonal_host_false [free, ne, degree, row, cap]

theorem terminal_cluster {D V q} (_free : QFree D V q) (ne : V.Nonempty) :
    ∃ T, TerminalClusterDefect.IsTerminalCluster D V T :=
  TerminalClusterDefect.exists_terminalCluster D ne

theorem cover_size {D V M q} (_wind : GraphCover.Windable D V M q) : (GraphCover.vertices V M).card = M*V.card :=
  GraphCover.cover_card V M

theorem cover_minimum {D V M q r} {φ : ℕ → ℕ → ZMod M} (positive : 0 < M)
    (_winding : ∀ f n, GraphCover.Trace D V f n → f n = f 0 → 1 ≤ n → n ≤ M * q → GraphCover.voltage φ f n ≠ 0)
    (degree : ∀ x ∈ V, r ≤ (outN D V x).card) :
    ∀ x ∈ GraphCover.vertices V M, r ≤ (outN (GraphCover.cover D φ) (GraphCover.vertices V M) x).card := by
  let _ : NeZero M := ⟨positive.ne'⟩
  exact GraphCover.cover_degree φ degree

-- Pass 5: retired unsplit 0-consumer existential `terminal_cluster`.
ch_catalog_forward cover_size [_wind]
ch_catalog_forward cover_minimum [positive, _winding, degree]
end LeanCH.BR.CatalogStructure
