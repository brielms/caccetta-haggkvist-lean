import checkpoints.flag_sos_20261202.FlagSOSN6T4_17_50
import checkpoints.flag_sos_20261202.DistFlagN3_q7
import checkpoints.flag_sos_20261202.DistFlagN3_q8
import checkpoints.shen_extension.CatalogSyncBridges
import checkpoints.shen_extension.CatalogRuleRegistration
import checkpoints.fisher_ssnc.GeneralizedSeymour

namespace LeanCH.BR.IntegratedGraphRules

open Finset BRq2 BRq3 CHRuleCatalog

variable {D : CH.Digraph} {V : Finset ℕ} {q r : ℕ}

/-- Transfer the positive-degree triangle certificate to the same labelled carrier,
retaining its full predecessor-order bound. -/
theorem carrier_triangle_predecessor (cut : 3 ≤ q) (free : QFree D V q) (ne : V.Nonempty)
    (positive : 0 < r) (degree : ∀ i ∈ V, r ≤ (outN D V i).card) :
    50 * r < 17 * (V.card - 1) := by
  obtain ⟨G, loops, deg, safe⟩ := AboveDiagonal.range_host_of_qfree
    ((by decide : 1 ≤ 3).trans cut) free degree
  exact lt_of_not_ge fun ratio => AboveDiagonal.noShort_of_qfree (safe.mono_bound cut)
    (FlagSOS.triangle_17_50_pred G (card_pos.mpr ne) positive loops deg ratio)

/-- A carrier already restricted to cutoff three needs no separate cutoff inequality. -/
theorem exact_triangle_predecessor (free : QFree D V 3) (ne : V.Nonempty)
    (positive : 0 < r) (degree : ∀ i ∈ V, r ≤ (outN D V i).card) :
    50 * r < 17 * (V.card - 1) :=
  carrier_triangle_predecessor le_rfl free ne positive degree

/-- The root's positive degree and cutoff of at least three follow from badness. -/
theorem bad_triangle_predecessor {c : Input} (bad : Bad c) : 50 * c.s < 17 * (c.n - 1) := by
  simpa only [card_range] using
    carrier_triangle_predecessor (CatalogSync.bad_cutoff_three bad) (CatalogSync.bad_free bad)
      (CatalogSync.bad_live bad) bad.degree_pos (CatalogSync.bad_degree bad)

theorem carrier_density_seven (cut : 7 ≤ q) (free : QFree D V q) (ne : V.Nonempty)
    (degree : ∀ i ∈ V, r ≤ (outN D V i).card) : 1000 * r < 161 * V.card :=
  CatalogSync.density_order (@DistFlagN3.dist_flag_q7_161_1000) (by decide) cut free ne degree

theorem carrier_density_eight (cut : 8 ≤ q) (free : QFree D V q) (ne : V.Nonempty)
    (degree : ∀ i ∈ V, r ≤ (outN D V i).card) : 200 * r < 29 * V.card :=
  CatalogSync.density_order (@DistFlagN3.dist_flag_q8_29_200) (by decide) cut free ne degree

theorem exact_density_seven (free : QFree D V 7) (ne : V.Nonempty)
    (degree : ∀ i ∈ V, r ≤ (outN D V i).card) : 1000 * r < 161 * V.card :=
  carrier_density_seven le_rfl free ne degree

theorem exact_density_eight (free : QFree D V 8) (ne : V.Nonempty)
    (degree : ∀ i ∈ V, r ≤ (outN D V i).card) : 200 * r < 29 * V.card :=
  carrier_density_eight le_rfl free ne degree

theorem bad_density_seven {c : Input} (bad : Bad c) (cut : 7 ≤ cutoff c) :
    1000 * c.s < 161 * c.n := by
  simpa only [card_range] using
    carrier_density_seven cut (CatalogSync.bad_free bad) (CatalogSync.bad_live bad)
      (CatalogSync.bad_degree bad)

theorem bad_density_eight {c : Input} (bad : Bad c) (cut : 8 ≤ cutoff c) :
    200 * c.s < 29 * c.n := by
  simpa only [card_range] using
    carrier_density_eight cut (CatalogSync.bad_free bad) (CatalogSync.bad_live bad)
      (CatalogSync.bad_degree bad)

open Fisher.Growth

/-- At the largest radius permitted by the cutoff, the same weighted vertex
gains at least as much mass in the second radial interval as in the first. -/
theorem power_at_half {p : V → ℝ}
    (free : ShortFree (fun i j : V => D i j = true) q) (ne : V.Nonempty) (hw : ∀ i, 0 ≤ p i) :
    ∃ v, mass p (ball (fun i j : V => D i j = true) (q / 2) {v}) - mass p {v} ≤
      mass p (ball (fun i j : V => D i j = true) (2 * (q / 2)) {v}) -
      mass p (ball (fun i j : V => D i j = true) (q / 2) {v}) := by
  let _ : Nonempty V := ⟨⟨ne.choose, ne.choose_spec⟩⟩
  exact power_seymour free (by omega : 2 * (q / 2) ≤ q) p hw

ch_catalog_forward carrier_triangle_predecessor [cut, free, ne, positive, degree]
ch_catalog_forward exact_triangle_predecessor [free, ne, positive, degree]
ch_catalog_forward bad_triangle_predecessor [bad]
ch_catalog_forward carrier_density_seven [cut, free, ne, degree]
ch_catalog_forward carrier_density_eight [cut, free, ne, degree]
ch_catalog_forward exact_density_seven [free, ne, degree]
ch_catalog_forward exact_density_eight [free, ne, degree]
ch_catalog_forward bad_density_seven [bad, cut]
ch_catalog_forward bad_density_eight [bad, cut]
ch_catalog_forward power_at_half [free, ne, hw]

end LeanCH.BR.IntegratedGraphRules
