import checkpoints.direct_capstone.DirectCH.TransitFour

/-! # The exact four-block test and the literal cutoff-three implication -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

open CH3Capstone
namespace Transit.Four
variable {n : ℕ} {H : Fin n → Fin n → Prop} [DecidableRel H]

/-- Four copies with the same prices detect even a single strictly
positive weighted degree obstruction on the base. -/
theorem sharp (free : IsQFree H 3) (G : Good (c4Blowup H))
    (w : Fin n → ℝ) (pw : ∀ x, 0 < w x) :
    ∃ u, 3 * outLoad H w u + w u ≤ ∑ x, w x := by
  by_contra! fail
  have pos (u) : 0 < ∑ x, delta H u x * w x := by
    rw [test]
    exact sub_pos.mpr (by simpa [outLoad,outN,sum_filter,out] using fail u)
  obtain ⟨⟨i,u⟩,⟨j,v⟩,ij,lo⟩ := G (fun x => w x.2) (fun x => pw _)
  have s : i = j ∨ i + 1 = j := ij.imp_left And.left
  rw [← expand (isQFree_c4Blowup free),Fintype.sum_prod_type,sum_comm] at lo
  have paid : ∑ x, (delta H u x + (if i = j then 0 else delta H v x)) * w x ≤ 0 := by
    refine le_trans (sum_le_sum fun x _ => ?_) lo
    change _ ≤ ∑ l, (rate (c4Blowup H) (i,u) (j,v) (l,x) : ℝ) * w x
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (lower free i j u v x s) (pw x).le
  by_cases e : i = j
  · simp only [e, ↓reduceIte,add_zero] at paid
    exact (pos u).not_ge paid
  simp only [e, ↓reduceIte,add_mul,sum_add_distrib] at paid
  exact (add_pos (pos u) (pos v)).not_ge paid

/-- Summing the four rotations of one crossing arc adds the prices
inside each vertical copy of the same base vertex. -/
theorem iff_sharp (free : IsQFree H 3) :
    Good (c4Blowup H) ↔ ∀ w : Fin n → ℝ, (∀ x, 0 < w x) →
      ∃ u, 3 * outLoad H w u + w u ≤ ∑ x, w x := by
  refine ⟨sharp free,fun h w pw => ?_⟩
  let z (x : Fin n) := ∑ l : Fin 4, w (l,x)
  obtain ⟨u,low⟩ := h z (fun x => sum_pos (fun l _ => pw _) univ_nonempty)
  have le : ∑ x, delta H u x * z x ≤ 0 := by
    rw [test,sub_nonpos]
    simpa [outLoad,outN,sum_filter,out] using low
  by_contra! bad
  let f (i : Fin 4) := price (c4Blowup H) w (i,u) (i + 1,u)
  have hi : 0 < ∑ i, f i :=
    sum_pos (fun i _ => bad (i,u) (i + 1,u) (.inr rfl)) univ_nonempty
  have eq : (∑ i, f i) = 2 * ∑ x, delta H u x * z x := by
    simp only [f,← expand (isQFree_c4Blowup free)]
    rw [sum_comm,Fintype.sum_prod_type,sum_comm]
    simp only [← sum_mul,turn free,z,mul_sum,mul_assoc]
  rw [eq] at hi
  exact hi.not_ge (mul_nonpos_of_nonneg_of_nonpos (by norm_num) le)

end Transit.Four

end
end LeanCH.DirectCapstone.SquareLift

namespace LeanCH.DirectCapstone
open CH3Capstone SquareLift

theorem literal_CH3_of_four_transit
    (test : ∀ n (E : LeastSharpWeightedCH3 n), Transit.Good (c4Blowup E.adj)) :
    CaccettaHaggkvistFixedQ 3 := by
  apply literal_CH3_of_no_leastSharpWeighted3
  rintro n ⟨E⟩
  obtain ⟨u,le⟩ := Transit.Four.sharp E.hfree (test n E) E.w E.hw_pos
  exact E.hlam.not_ge ((E.hdeg u).trans (le.trans_eq E.hW))

end LeanCH.DirectCapstone
