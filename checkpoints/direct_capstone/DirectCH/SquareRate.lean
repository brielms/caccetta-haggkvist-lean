import checkpoints.direct_capstone.DirectCH.PathDegree

/-! # Dividing a finite coverage cost among its sources

At each step choose the largest ratio of lost cost to removed weight.
Each source receives that ratio and keeps a record of the set on which
it was chosen. No submodularity hypothesis is needed.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareRate
open Finset PathPrune
noncomputable section

variable {V : Type*} [DecidableEq V] {X : Finset V} {w h : V → ℝ} {c : Finset V → ℝ}

structure Rates (c : Finset V → ℝ) (w : V → ℝ) (X : Finset V) (h : V → ℝ) : Prop where
  nn : ∀ i, 0 ≤ h i
  total : (∑ i ∈ X, w i * h i) = c X
  witness : ∀ i ∈ X, ∃ P ⊆ X, i ∈ P ∧
    ∀ T ⊆ P, c P - c (P \ T) ≤ h i * (∑ j ∈ T, w j)

theorem rates (c : Finset V → ℝ) (zero : c ∅ = 0) (inc : Monotone c)
    (pos : ∀ i, 0 < w i) (X : Finset V) : ∃ h, Rates c w X h := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    rcases X.eq_empty_or_nonempty with rfl | ne
    · exact ⟨fun _ => 0, fun _ => le_rfl, by simp [zero], by simp⟩
    let A := X.powerset.filter Finset.Nonempty
    let rate (T : Finset V) := (c X - c (X \ T)) / (∑ i ∈ T, w i)
    have mem (T) (st : T ⊆ X) (ht : T.Nonempty) : T ∈ A :=
      mem_filter.mpr ⟨mem_powerset.mpr st, ht⟩
    obtain ⟨T, ht, mx⟩ := exists_max_image A rate ⟨X, mem X Subset.rfl ne⟩
    obtain ⟨t, nt⟩ := mem_filter.mp ht
    have st := mem_powerset.mp t
    have sumpos (Y : Finset V) (hy : Y.Nonempty) : 0 < ∑ i ∈ Y, w i :=
      sum_pos (fun i _ => pos i) hy
    have nonneg : 0 ≤ rate T :=
      div_nonneg (sub_nonneg.mpr (inc sdiff_subset)) (sumpos T nt).le
    have exactT : rate T * (∑ i ∈ T, w i) = c X - c (X \ T) :=
      div_mul_cancel₀ _ (sumpos T nt).ne'
    obtain ⟨g, hg⟩ := ih _ (sdiff_ssubset st nt)
    let h (i) := if i ∈ T then rate T else g i
    refine ⟨h, ?_, ?_, ?_⟩
    · intro i
      dsimp [h]
      split
      · exact nonneg
      exact hg.nn i
    · have old : (∑ i ∈ X \ T, w i * h i) = c (X \ T) := by
        refine Eq.trans (sum_congr rfl fun i hi => ?_) hg.total
        simp [h, (mem_sdiff.mp hi).2]
      have add : (∑ i ∈ T, w i * h i) = rate T * (∑ i ∈ T, w i) := by
        rw [mul_sum]
        exact sum_congr rfl fun i hi => by simp [h, hi, mul_comm]
      rw [← sum_sdiff st, old, add, exactT]
      ring
    intro i hi
    by_cases ht : i ∈ T
    · refine ⟨X, Subset.rfl, hi, ?_⟩
      intro Y sy
      rw [show h i = rate T from ite_eq_left ht]
      rcases Y.eq_empty_or_nonempty with rfl | hy
      · simp
      exact (div_le_iff₀ (sumpos Y hy)).mp (mx Y (mem Y sy hy))
    obtain ⟨P, sp, ip, hp⟩ := hg.witness i (mem_sdiff.mpr ⟨hi, ht⟩)
    rw [show h i = g i from ite_eq_right ht]
    exact ⟨P, sp.trans sdiff_subset, ip, hp⟩

end
end LeanCH.DirectCapstone.SquareRate
