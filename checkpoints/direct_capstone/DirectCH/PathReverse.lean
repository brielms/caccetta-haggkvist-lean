import checkpoints.direct_capstone.DirectCH.PathWeighted

/-! # The opposite orientation pays at least half

The best row deficits can be attained by one subrelation U of the
arcs. All gaps left unreached by U are available in the reversed
orientation. Their charges can only come from the unused arcs.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {i j y : V} {E X Y U W : Finset (V × V)}
    {w b : V → ℝ}

omit [Fintype V] [DecidableEq V] in
lemma mass_mono (nn : ∀ i, 0 ≤ w i) (sub : X ⊆ Y) : pairMass w X ≤ pairMass w Y :=
  sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => mul_nonneg (nn _) (nn _))

omit [Fintype V] in
lemma mass_diff (w : V → ℝ) (sub : X ⊆ Y) :
    pairMass w (Y \ X) + pairMass w X = pairMass w Y := sum_sdiff sub

theorem attaining (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) :
    ∃ b U, Covers D w b ∧ U ⊆ arrows D ∧
      budget w b = pairMass w U - pairMass w (second D U) := by
  let score (i) (T : Finset V) := (∑ j ∈ T, w j) - ∑ j ∈ reached D i T, w j
  have best (i) : ∃ T ⊆ outN D i, ∀ J ⊆ outN D i, score i J ≤ score i T := by
    obtain ⟨t, ht, max⟩ := exists_max_image (outN D i).powerset (score i)
      ⟨∅, mem_powerset.mpr (empty_subset _)⟩
    exact ⟨t, mem_powerset.mp ht, fun J h => max J (mem_powerset.mpr h)⟩
  choose f sf eq using best
  let U : Finset (V × V) := univ.filter fun p => p.2 ∈ f p.1
  have first (i) : rowSet U i = f i := by ext; simp [row_mem, U]
  have last (i) : rowSet (second D U) i = reached D i (f i) := by
    ext
    simp [row_mem, reach_mem, U]
  refine ⟨fun i => score i (f i), U, ?_, ?_, ?_⟩
  · intro i T ht
    exact sub_le_iff_le_add'.mp (eq _ T ht)
  · rintro ⟨i, j⟩ h
    exact mem_arrows.mpr (mem_outN.mp (sf i (mem_filter.mp h).2))
  rw [pair_rows, pair_rows, ← sum_sub_distrib, budget]
  refine sum_congr rfl fun i _ => ?_
  rw [first, last, ← mul_sub]

lemma mass_flip (w : V → ℝ) (X : Finset (V × V)) :
    pairMass w X = ∑ p : V × V, if (p.2, p.1) ∈ X then w p.1 * w p.2 else 0 := by
  rw [pair_rows, Fintype.sum_prod_type]
  simp only [rowSet, sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split <;> simp [mul_comm]

theorem unused (nn : ∀ i, 0 ≤ w i) (sub : U ⊆ arrows D) :
    pairMass w U - pairMass w (second D U) + pairMass w (gaps D) - pairMass w (arrows D) ≤
      saving (revAdj D) w (gaps D \ second D U) := by
  let Z := gaps D \ second D U
  have clean (i j) (h : (j, i) ∈ charge (revAdj D) Z) :
      (i, j) ∈ arrows D \ U := by
    obtain ⟨a, y, zy, yj⟩ := mem_charge.mp h
    have ij := mem_arrows.mp a
    refine mem_sdiff.mpr ⟨mem_arrows.mpr ij, fun e => ?_⟩
    obtain ⟨gap, no⟩ := mem_sdiff.mp zy
    exact no (mem_second.mpr ⟨gap, j, e, yj⟩)
  have cost : pairMass w (charge (revAdj D) Z) ≤ pairMass w (arrows D \ U) := by
    rw [mass_flip w (charge _ _), pair_rows, Fintype.sum_prod_type]
    simp only [rowSet, sum_filter, mul_sum, mul_ite, mul_zero]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    split
    · next h => rw [ite_eq_left (clean _ _ h)]
    split <;> [exact mul_nonneg (nn _) (nn _); exact le_rfl]
  rw [saving]
  change _ ≤ pairMass w Z - pairMass w (charge (revAdj D) Z)
  have e : pairMass w Z + pairMass w (second D U) = pairMass w (gaps D) :=
    mass_diff w second_subset
  linarith only [cost, e, mass_diff w sub]

theorem reverse_payment (hf : IsQFree D 3)
    (sx : X ⊆ gaps D) (sy : Y ⊆ gaps D) (sep : separate X Y)
    (nn : ∀ i, 0 ≤ w i) :
    ∃ Z ⊆ gaps (revAdj D), saving D w X + saving D w Y ≤ 2 * saving (revAdj D) w Z := by
  obtain ⟨b, U, bound, sub, eq⟩ := attaining D w
  have cmp := weighted_gaps hf sx sy sep nn bound
  have other := unused nn sub
  refine ⟨gaps D \ second D U, ?_, by linarith only [cmp, eq, other]⟩
  rintro ⟨i, j⟩ h
  obtain ⟨ne, no, back⟩ := mem_gaps.mp (mem_sdiff.mp h).1
  exact mem_gaps.mpr ⟨ne, back, no⟩

end
end LeanCH.DirectCapstone.PathPrune
