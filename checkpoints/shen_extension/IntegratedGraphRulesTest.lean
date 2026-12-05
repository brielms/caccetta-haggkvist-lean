import checkpoints.shen_extension.IntegratedGraphRules
import checkpoints.shen_extension.CatalogSyncFisher
import checkpoints.shen_extension.CatalogSyncFisherCarriers

namespace LeanCH.BR.IntegratedGraphRules.Test

open Finset BRq2 BRq3 CHRuleCatalog
variable {D : CH.Digraph} {V : Finset ℕ} {q r : ℕ}

/-- The actual graph and the positive degree suffice at literal cutoff three. -/
theorem triangle_carrier (free : QFree D V 3) (ne : V.Nonempty) (positive : 0 < r)
    (degree : ∀ i ∈ V, r ≤ (outN D V i).card) : 50 * r < 17 * (V.card - 1) := by
  saturate_ch_families
  assumption

/-- All three threshold inequalities refer to this root's literal order. -/
theorem bad_root {c : Input} (bad : Bad c) (seven : 7 ≤ cutoff c) (eight : 8 ≤ cutoff c) :
    50 * c.s < 17 * (c.n - 1) ∧ 1000 * c.s < 161 * c.n ∧ 200 * c.s < 29 * c.n := by
  saturate_ch_families
  exact ⟨by assumption, by assumption, by assumption⟩

/-- The symbolic cutoff preserves the same finite carrier and lower degree in each bound. -/
theorem density_carrier (three : 3 ≤ q) (seven : 7 ≤ q) (eight : 8 ≤ q)
    (free : QFree D V q) (ne : V.Nonempty) (positive : 0 < r)
    (degree : ∀ i ∈ V, r ≤ (outN D V i).card) :
    50 * r < 17 * (V.card - 1) ∧ 1000 * r < 161 * V.card ∧ 200 * r < 29 * V.card := by
  saturate_ch_families
  exact ⟨by assumption, by assumption, by assumption⟩

/-- Two carriers at literal cutoffs keep their separate vertex sets and lower degrees. -/
theorem literal_larger_carriers {E : CH.Digraph} {W : Finset ℕ} {t : ℕ}
    (seven : QFree D V 7) (vLive : V.Nonempty) (vDegree : ∀ i ∈ V, r ≤ (outN D V i).card)
    (eight : QFree E W 8) (wLive : W.Nonempty) (wDegree : ∀ i ∈ W, t ≤ (outN E W i).card) :
    1000 * r < 161 * V.card ∧ 200 * t < 29 * W.card := by
  saturate_ch_families
  exact ⟨by assumption, by assumption⟩

open Fisher.Growth

/-- Native cycle exclusion, nonemptiness, and a nonnegative weight suffice at every cutoff. -/
theorem nonnegative_half_radius {p : V → ℝ} (free : QFree D V q) (ne : V.Nonempty)
    (weight : ∀ i, 0 ≤ p i) :
    ∃ v, mass p (ball (fun i j : V => D i j = true) (q / 2) {v}) - mass p {v} ≤
      mass p (ball (fun i j : V => D i j = true) (2 * (q / 2)) {v}) -
      mass p (ball (fun i j : V => D i j = true) (q / 2) {v}) := by
  saturate_ch_families
  assumption

/-- The branch's native cycle exclusion and its own simplex weight supply the
radius rule with short-freeness and nonnegativity on exactly this subtype. -/
theorem native_half_radius {p : V → ℝ} (free : QFree D V q) (ne : V.Nonempty)
    (weight : p ∈ FiniteDual.simplex) :
    ∃ v, mass p (ball (fun i j : V => D i j = true) (q / 2) {v}) - mass p {v} ≤
      mass p (ball (fun i j : V => D i j = true) (2 * (q / 2)) {v}) -
      mass p (ball (fun i j : V => D i j = true) (q / 2) {v}) := by
  saturate_ch_families
  assumption

end LeanCH.BR.IntegratedGraphRules.Test

ch_catalog_axioms LeanCH.BR.IntegratedGraphRules.Test.triangle_carrier
ch_catalog_axioms LeanCH.BR.IntegratedGraphRules.Test.bad_root
ch_catalog_axioms LeanCH.BR.IntegratedGraphRules.Test.density_carrier
ch_catalog_axioms LeanCH.BR.IntegratedGraphRules.Test.literal_larger_carriers
ch_catalog_axioms LeanCH.BR.IntegratedGraphRules.Test.nonnegative_half_radius
ch_catalog_axioms LeanCH.BR.IntegratedGraphRules.Test.native_half_radius
