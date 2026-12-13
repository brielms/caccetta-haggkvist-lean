import checkpoints.direct_capstone.DirectCH.CrossSuffix
import checkpoints.direct_capstone.DirectCH.CubicExclusion

/-! # Transferring a test function through weighted neighborhood cuts -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune.Duplex
open Finset SquareRate Separation SeymourCuts
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} {h g p : V → V → ℝ} {i j k l : V} {d t : ℝ} {T : V → Finset V}


omit [Fintype V] in
theorem transfer {A B : Finset V} {a b f u : V → ℝ}
    (an : ∀ x ∈ A, 0 ≤ a x) (bn : ∀ y ∈ B, 0 ≤ b y)
    (fn : ∀ x ∈ A, 0 ≤ f x) (un : ∀ y ∈ B, 0 ≤ u y)
    (cut : ∀ S ⊆ A, ∑ x ∈ S, a x ≤ ∑ y ∈ B.filter (fun y => ∃ x ∈ S, f x ≤ u y), b y) :
    (∑ x ∈ A, a x * f x) ≤ ∑ y ∈ B, b y * u y := by
  classical
  induction A using Finset.strongInductionOn generalizing B f u with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with e|ne
    · rw [e, sum_empty]
      exact sum_nonneg fun y hy => mul_nonneg (bn y hy) (un y hy)
    obtain ⟨x, hx, low⟩ := exists_min_image A f ne
    let C := B.filter fun y => ∃ z ∈ A, f z ≤ u y
    have cb : C ⊆ B := filter_subset _ _
    have high (y) (hy : y ∈ C) : f x ≤ u y := by
      obtain ⟨_, z, hz, h⟩ := mem_filter.mp hy
      exact (low z hz).trans h
    have small := ih (A.erase x) (erase_ssubset hx)
      (B := C) (f := fun z => f z - f x) (u := fun y => u y - f x)
      (fun z hz => an z (mem_erase.mp hz).2) (fun y hy => bn y (cb hy))
      (fun z hz => sub_nonneg.mpr (low z (mem_erase.mp hz).2))
      (fun y hy => sub_nonneg.mpr (high y hy)) (by
        intro S hs
        have sub := hs.trans (erase_subset x A)
        apply (cut S sub).trans
        apply sum_le_sum_of_subset_of_nonneg
        · intro y hy
          obtain ⟨yb,z,hz,le⟩ := mem_filter.mp hy
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨yb,z,sub hz,le⟩,z,hz,sub_le_sub le le_rfl⟩
        exact fun y hy _ => bn y (cb (mem_filter.mp hy).1))
    have eq : (∑ z ∈ A.erase x, a z * (f z - f x)) =
        ∑ z ∈ A, a z * (f z - f x) := by
      rw [← sum_erase_add _ _ hx]
      simp
    rw [eq] at small
    simp only [mul_sub, sum_sub_distrib, ← sum_mul] at small
    have big : (∑ y ∈ C, b y * u y) ≤ ∑ y ∈ B, b y * u y :=
      sum_le_sum_of_subset_of_nonneg cb fun y hy _ => mul_nonneg (bn y hy) (un y hy)
    have total : (∑ z ∈ A, a z) ≤ ∑ y ∈ C, b y := cut A (Subset.refl _)
    linarith only [small, big, mul_le_mul_of_nonneg_right total (fn x hx)]

end
end LeanCH.DirectCapstone.PathPrune.Duplex
