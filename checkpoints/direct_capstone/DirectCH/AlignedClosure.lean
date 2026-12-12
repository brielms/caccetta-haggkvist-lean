import checkpoints.direct_capstone.DirectCH.AlignedVector
import checkpoints.direct_capstone.DirectCH.AlignedScalar

/-! # Comparing aligned vector and scalar tests

The complete vector test is sufficient for the fractional inequality
on every initial segment. At a critical core one can drop the Gram
condition altogether when testing an individual shift ratio. A failure
in any dimension then has a coordinate with a single strict sign.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone
open Finset
noncomputable section

variable {q m M : ℕ}

theorem AlignedVector.scalar {V : Type*} [Fintype V] {D : V → V → Prop}
    [DecidableRel D] (h : AlignedVector q D) : AlignedScalar q D := by
  intro w pairs l hl
  have test := h Unit (fun i _ => w i) l hl
    (fun i j ne miss rev => by simp [pairs i j ne miss rev])
  simpa only [vectorNormUsqShift, Fintype.sum_unique] using test

theorem frac_of_alignedVector (hq : 3 ≤ q)
    (test : ∀ k, 2 ≤ k → k ≤ M → ∀ D : Fin k → Fin k → Prop, ∀ [DecidableRel D],
      IsQFree D q → AlignedVector q D) :
    ∀ k, 2 ≤ k → k ≤ M → MSubFracCopos q k :=
  (frac_iff_alignedScalar hq).mpr fun k hk le D _ free => (test k hk le D free).scalar

theorem literal_CH_of_alignedScalar
    (test : ∀ q, 3 ≤ q → ∀ k, 2 ≤ k → ∀ D : Fin k → Fin k → Prop, ∀ [DecidableRel D],
      IsQFree D q → AlignedScalar q D) :
    CH.CaccettaHaggkvistConjecture := by
  apply full_ch_of_mSubFracCopos
  intro q m hq hm
  exact (frac_iff_alignedScalar (M := m) hq).mpr (fun k hk _ => test q hq k hk) m hm le_rfl

namespace PurePSDCriticalCore
variable (P : PurePSDCriticalCore q m)
include P

/-- No sign condition on the Gram entries is needed here. At a first
fractional failure, every negative coordinate of the vector form has
one strict sign on the whole support. -/
theorem vector_failure_coordinate {ι : Type*} [Fintype ι]
    (v : Fin m → ι → ℝ) (t : ι → ℝ)
    (bad : let _ := P.decAdj; vectorNormUsqShift q P.adj v t < 0) :
    let _ := P.decAdj
    ∃ k, normUsqShift q P.adj (fun i => v i k) (t k) < 0 ∧
      ((∀ i, 0 < v i k) ∨ (∀ i, v i k < 0)) := by
  let _ := P.decAdj
  have hm : 2 ≤ Fintype.card (Fin m) := by
    rw [Fintype.card_fin]
    have := P.hm
    have := P.hq
    omega
  obtain ⟨k, hk⟩ : ∃ k, normUsqShift q P.adj (fun i => v i k) (t k) < 0 := by
    by_contra! nn
    exact bad.not_ge (sum_nonneg fun j _ => nn j)
  refine ⟨k, hk, P.neg_quad_strict_sign _ ?_⟩
  rw [normUsqShift_eq_normUsqShiftR, normUsqShiftR_eq_normUsqShiftMat] at hk
  exact lt_of_le_of_lt (mSubMatFormR_le_normUsqShiftMat hm _ _ _ _) hk

/-- At any fixed real ratio on a critical core, positive scalar
nonnegativity already gives the full PSD inequality. -/
theorem vector_of_positive (l : ℝ)
    (scalar : let _ := P.decAdj
              ∀ w : Fin m → ℝ, (∀ i, 0 < w i) →
                0 ≤ normUsqShift q P.adj w (l * ∑ i, w i))
    {ι : Type*} [Fintype ι] (v : Fin m → ι → ℝ) :
    let _ := P.decAdj
    0 ≤ vectorNormUsqShift q P.adj v (fun k => l * ∑ i, v i k) := by
  let _ := P.decAdj
  dsimp only
  by_contra! bad
  obtain ⟨k, neg, sign⟩ := P.vector_failure_coordinate v _ bad
  rcases sign with pos | negs
  · exact neg.not_ge (scalar _ pos)
  have test := scalar (fun i => -1 * v i k) (fun i => by
    simpa using negs i)
  rw [← mul_sum, mul_left_comm, normUsqShift_eq_normUsqShiftR, normUsqShiftR_smul] at test
  rw [normUsqShift_eq_normUsqShiftR] at neg
  norm_num at test
  exact neg.not_ge test

end PurePSDCriticalCore
end
end LeanCH.DirectCapstone
