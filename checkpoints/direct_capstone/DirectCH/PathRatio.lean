import checkpoints.direct_capstone.DirectCH.PathTags
import checkpoints.direct_capstone.DirectCH.PathClose

/-! # A variable matching ratio at cutoff three

The intermediate price may be a fraction of the endpoint price.
Lowering that fraction improves the local matching bound. In the
comparison between the total arc and gap masses the cost is quadratic.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {i j y : V} {E F S U : Finset (V × V)}

variable {u v w b : V → ℝ} {t : ℝ}

theorem arc_corners (hf : IsQFree D 3) : Corners D (arrows D) (gaps D) (gaps D) := by
  intro i j k l a b jk li
  have ij := mem_arrows.mp a
  have kl := mem_arrows.mp b
  refine ⟨mem_gaps.mpr ⟨?_, isQFree_no_tri le_rfl hf ij jk, isQFree_no_tri le_rfl hf kl li⟩,
    mem_gaps.mpr ⟨?_, isQFree_no_tri le_rfl hf li ij, isQFree_no_tri le_rfl hf jk kl⟩⟩
  · intro e
    subst k
    exact isQFree_asym (by decide) hf ij jk
  intro e
  subst l
  exact isQFree_asym (by decide) hf jk kl

theorem mixed_gaps (hf : IsQFree D 3) (nu : ∀ i, 0 ≤ u i) (nv : ∀ i, 0 ≤ v i)
    (bound : ∀ i, ∀ T ⊆ outN D i, (∑ j ∈ T, v j) ≤ (∑ j ∈ reached D i T, u j) + b i) :
    2 * crossMass u v (arrows D) ≤
      pairMass u (gaps D) + pairMass v (gaps D) + 2 * budget u b := by
  refine (arc_corners hf).two_prices ?_ nu nv ?_
  · intro i j h
    obtain ⟨ne, a, c⟩ := mem_gaps.mp h
    exact mem_gaps.mpr ⟨ne.symm, c, a⟩
  intro i T st
  exact bound i T (fun j hj => mem_outN.mpr (mem_arrows.mp (row_mem.mp (st hj))))

/-- Both masks measure ordered nonedges. Their respective costs are
one and the square of the ratio. -/
theorem ratio (hf : IsQFree D 3) (nn : ∀ i, 0 ≤ w i) (ht : 0 ≤ t)
    (bound : ∀ i, ∀ T ⊆ outN D i, t * (∑ j ∈ T, w j) ≤ (∑ j ∈ reached D i T, w j) + b i) :
    2 * t * pairMass w (arrows D) ≤ (1 + t ^ 2) * pairMass w (gaps D) + 2 * budget w b := by
  have c := mixed_gaps (v := fun j => t * w j) (b := b) hf nn
    (fun j => mul_nonneg ht (nn j)) (fun i T st => by rw [← mul_sum]; exact bound i T st)
  have eq : crossMass w (fun j => t * w j) (arrows D) = t * pairMass w (arrows D) := by
    rw [crossMass, pairMass, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    ring
  rw [eq, scale_pair] at c
  linarith only [c]

/-- Sum over pairs of distinct vertices, in both orders. -/
def distinctMass (w : V → ℝ) := ∑ i, w i * ((∑ j, w j) - w i)

omit [DecidableEq V] in
lemma distinct_nonneg (nn : ∀ i, 0 ≤ w i) : 0 ≤ distinctMass w := by
  apply sum_nonneg
  intro i _
  exact mul_nonneg (nn i)
    (sub_nonneg.mpr (single_le_sum (f := w) (fun j _ => nn j) (mem_univ i)))

theorem gap_mass (hf : IsQFree D 3) (w : V → ℝ) :
    pairMass w (gaps D) = distinctMass w - 2 * pairMass w (arrows D) := by
  have h := excess hf w
  rw [arc_rows] at h ⊢
  have each (i) :
      w i * (w i + 3 * (∑ j ∈ outN D i, w j) - ∑ j, w j) =
        3 * (w i * ∑ j ∈ outN D i, w j) - w i * ((∑ j, w j) - w i) := by ring
  simp_rw [each, sum_sub_distrib, ← mul_sum] at h
  unfold distinctMass
  linarith only [h]

theorem ratio_excess (hf : IsQFree D 3) (nn : ∀ i, 0 ≤ w i) (ht : 0 ≤ t)
    (bound : ∀ i, ∀ T ⊆ outN D i, t * (∑ j ∈ T, w j) ≤ (∑ j ∈ reached D i T, w j) + b i) :
    2 * t * (3 * pairMass w (arrows D) - distinctMass w) ≤
      (1 - t) ^ 2 * pairMass w (gaps D) + 2 * budget w b := by
  have c := ratio hf nn ht bound
  rw [gap_mass hf] at c ⊢
  linarith only [c]

end
end LeanCH.DirectCapstone.PathPrune
