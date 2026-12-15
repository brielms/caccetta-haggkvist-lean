import checkpoints.direct_capstone.DirectCH.ArcProjection
import checkpoints.direct_capstone.DirectCH.BlockCovers

/-! # Sparse nonnegative representations by linearly independent rows -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

namespace Table
variable {I X : Type} [Fintype I] [Fintype X]
  {C : I → X → ℝ} {p : I → ℝ} {z : X → ℝ}

/-- Compress a positive conic representation without changing any coordinate. -/
theorem compress (C : I → X → ℝ) (p : I → ℝ) (nn : ∀ i, 0 ≤ p i) :
    ∃ (S : Finset I) (q : I → ℝ), S ⊆ univ.filter (fun i => 0 < p i) ∧
      LinearIndependent ℝ (fun i : S => C i) ∧ S.card ≤ Fintype.card X ∧
      (∀ i ∈ S, 0 < q i) ∧ ∀ x, ∑ i ∈ S, q i * C i x = blend C p x := by
  let U := univ.filter fun i => 0 < p i
  let rep (T : Finset I) := ∃ q : I → ℝ, (∀ i ∈ T, 0 < q i) ∧
    ∀ x, ∑ i ∈ T, q i * C i x = blend C p x
  have start : rep U := by
    refine ⟨p,fun i h => (mem_filter.mp h).2,fun x => sum_subset (subset_univ _) ?_⟩
    intro i _ off
    have e := le_antisymm (not_lt.mp (fun h => off (mem_filter.mpr ⟨mem_univ _,h⟩))) (nn i)
    simp [e]
  obtain ⟨S,mem,best⟩ := exists_min_image (U.powerset.filter rep) Finset.card
    ⟨U,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),start⟩⟩
  obtain ⟨sub,q,pq,mix⟩ := mem_filter.mp mem
  have su := mem_powerset.mp sub
  have ind : LinearIndependent ℝ (fun i : S => C i) := by
    by_contra dep
    obtain ⟨g,ker,a,nz⟩ := Fintype.not_linearIndependent_iff.mp dep
    let d (i : I) := if h : i ∈ S then g ⟨i,h⟩ else 0
    have zero (x : X) : ∑ i ∈ S, d i * C i x = 0 := by
      have h := congrFun ker x
      rw [Finset.sum_apply] at h
      rw [← sum_coe_sort]
      simpa [d] using h
    have pos : ∃ r : I → ℝ, (∃ i ∈ S, 0 < r i) ∧ ∀ x, ∑ i ∈ S, r i * C i x = 0 := by
      rcases lt_or_gt_of_ne (show d a ≠ 0 by simpa [d] using nz) with h|h
      · exact ⟨fun i => -d i,⟨a,a.property,neg_pos.mpr h⟩,fun x => by
          simp only [neg_mul,sum_neg_distrib,zero x,neg_zero]⟩
      exact ⟨d,⟨a,a.property,h⟩,zero⟩
    obtain ⟨r,⟨b,hb,rb⟩,zr⟩ := pos
    obtain ⟨j,hj,least⟩ := exists_min_image (S.filter fun i => 0 < r i)
      (fun i => q i / r i) ⟨b,mem_filter.mpr ⟨hb,rb⟩⟩
    obtain ⟨js,rj⟩ := mem_filter.mp hj
    let t := q j / r j
    have pt : 0 < t := div_pos (pq j js) rj
    let u (i) := q i - t * r i
    have nu (i : I) (hi : i ∈ S) : 0 ≤ u i := by
      apply sub_nonneg.mpr
      by_cases h : 0 < r i
      · exact (le_div_iff₀ h).mp (least i (mem_filter.mpr ⟨hi,h⟩))
      exact (mul_nonpos_of_nonneg_of_nonpos pt.le (le_of_not_gt h)).trans (pq i hi).le
    let T := S.filter fun i => 0 < u i
    have ts : T ⊆ S := filter_subset _ _
    have small : T.card < S.card := by
      apply card_lt_card
      refine ⟨ts,fun h => ?_⟩
      have uj : u j = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ rj.ne').symm
      exact (mem_filter.mp (h js)).2.ne uj.symm
    apply small.not_ge
    apply best T
    refine mem_filter.mpr ⟨mem_powerset.mpr (ts.trans su),u,fun i h => (mem_filter.mp h).2,?_⟩
    intro x
    calc
      _ = ∑ i ∈ S, u i * C i x := by
        refine sum_subset ts ?_
        intro i hi off
        have h : u i = 0 := le_antisymm (not_lt.mp fun h => off (mem_filter.mpr ⟨hi,h⟩)) (nu i hi)
        simp [h]
      _ = _ := by simp only [u,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum,zr,mix,mul_zero,sub_zero]
  refine ⟨S,q,su,ind,?_,pq,mix⟩
  simpa using ind.fintype_card_le_finrank

end Table

end
end LeanCH.DirectCapstone.SquareLift
