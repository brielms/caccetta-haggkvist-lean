import checkpoints.direct_capstone.DirectCH.TangentGame

/-! # Strict skew sign at a vanishing coordinate -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Tangent
open Finset UnitLoads Skew RowChoice
open scoped Matrix
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {s : ℝ} {x y : V → ℝ}

open TiedNeighborhoods

/-- A single positive probability solving the exact equations, with
different incoming and outgoing loads somewhere. -/
structure Uneven (D : V → V → Prop) [DecidableRel D] (s : ℝ) (x : V → ℝ) : Prop where
  positive : ∀ i, 0 < x i
  one : ∑ i, x i = 1
  flat : game D s *ᵥ x = 0
  different : turn D *ᵥ x ≠ 0

def Occurs (s : ℝ) (m : ℕ) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (_ : Nonempty U),
    Fintype.card U = m ∧ ∃ (G : U → U → Prop) (_ : DecidableRel G),
      IsQFree G 3 ∧ ∃ u, Uneven G s u

omit [Fintype V] [DecidableEq V] in
lemma turn_rev (D : V → V → Prop) [DecidableRel D] : turn (revAdj D) = -turn D := by
  ext i j
  exact (neg_sub (adjMat D i j) (adjMat D j i)).symm

lemma null_rev (ker : y ᵥ* game D s = 0) : game (revAdj D) s *ᵥ y = 0 := by
  rwa [Skew.reverse, Matrix.mulVec_transpose]

omit [DecidableEq V] in
lemma turn_load (D : V → V → Prop) [DecidableRel D] (x : V → ℝ) (i : V) :
    (turn D *ᵥ x) i = (∑ j ∈ outN D i, x j) - ∑ j ∈ inN D i, x j := by
  rw [turn, Matrix.sub_mulVec]
  change matVec (adjMat D) x i - matVec (adjMat (revAdj D)) x i = _
  rw [matVec_adjMat_eq_outN, matVec_adjMat_eq_outN]
  rfl

lemma common_of_balanced (ker : game D s *ᵥ x = 0) (eq : turn D *ᵥ x = 0) (r : ℝ) :
    game (revAdj D) r *ᵥ x = 0 := by
  have h := congrArg (fun M : Matrix V V ℝ => M *ᵥ x) (Skew.skew_part D s)
  change (game D s - (game D s)ᵀ) *ᵥ x = ((3 - 2 * s) • turn D) *ᵥ x at h
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, eq, smul_zero, ker, zero_sub, neg_eq_zero,
    ← Skew.reverse] at h
  have rev : turn (revAdj D) *ᵥ x = 0 := by rw [turn_rev, Matrix.neg_mulVec, eq, neg_zero]
  simp only [game, Matrix.sub_mulVec, Matrix.smul_mulVec, rev, smul_zero, sub_zero] at h ⊢
  exact h

theorem active_joint (hf : IsQFree D 3) (nn : ∀ i, 0 ≤ x i) (one : ∑ i, x i = 1)
    (ker : game D s *ᵥ x = 0) (miss : ∃ i, x i = 0)
    (least : ∀ m < Fintype.card V, ¬Occurs s m) : Joint (revAdj (onSupport D x)) := by
  obtain ⟨j, _, nz⟩ := exists_ne_zero_of_sum_ne_zero (one.trans_ne one_ne_zero)
  let _ : Nonempty (active x) := ⟨⟨j, mem_active.mpr ((nn j).lt_of_ne nz.symm)⟩⟩
  let z (i : active x) := x i
  have pos (i : active x) : 0 < z i := show 0 < x i.val from mem_active.mp i.property
  have total : ∑ i, z i = 1 := by simpa [one, z] using active_sum nn univ
  have a : game (onSupport D x) s *ᵥ z = 0 := restrict_null nn ker
  have b : turn (onSupport D x) *ᵥ z = 0 := by
    by_contra bad
    obtain ⟨i, hi⟩ := miss
    have sm : (active x).card < Fintype.card V := card_lt_univ_of_notMem
      (show i ∉ active x by simp [hi])
    exact least _ sm ⟨active x, inferInstance, inferInstance, inferInstance, Fintype.card_coe _,
      onSupport D x, inferInstance, isQFree_subtype hf (fun i => i ∈ active x),
      z, pos, total, a, bad⟩
  exact ⟨z, fun i => (pos i).le, total, fun i => (congrFun (common_of_balanced a b 0) i).le,
    fun i => (congrFun (common_of_balanced a b 1) i).le⟩

/-- A boundary null vector must have strictly positive skew pairing
with every positive vector, unless a smaller support already has an
unbalanced positive law at exactly the same parameter. -/
theorem boundary_sign (hf : IsQFree D 3) (lo : 0 < s) (hi : s < 1)
    (least : ∀ m < Fintype.card V, ¬Occurs s m)
    (nn : ∀ i, 0 ≤ x i) (one : ∑ i, x i = 1)
    (ker : game D s *ᵥ x = 0) (miss : ∃ i, x i = 0) (py : ∀ i, 0 < y i) :
    0 < y ⬝ᵥ (turn D *ᵥ x) := by
  obtain ⟨j, _, nz⟩ := exists_ne_zero_of_sum_ne_zero (one.trans_ne one_ne_zero)
  let _ : Nonempty (active x) := ⟨⟨j, mem_active.mpr ((nn j).lt_of_ne nz.symm)⟩⟩
  have law := interior_support (D := onSupport D x) (isQFree_subtype hf (fun i => i ∈ active x))
    (active_joint hf nn one ker miss least) lo hi (fun i => mem_active.mp i.property)
    (by simpa [one] using active_sum nn univ) (restrict_null nn ker)
  have low (i) : 0 ≤ (turn D *ᵥ x) i := by
    rw [turn_load]
    exact sub_nonneg.mpr (cut_balance hf hi nn ker law i)
  have ne : turn D *ᵥ x ≠ 0 := by
    intro eq
    have z : game D 0 *ᵥ x = 0 := by
      simp only [game, Matrix.sub_mulVec, Matrix.smul_mulVec, eq, smul_zero, sub_zero] at ker ⊢
      exact ker
    obtain ⟨i, hz⟩ := miss
    exact (full_zero nn one z i).ne' hz
  obtain ⟨i, nz⟩ : ∃ i, (turn D *ᵥ x) i ≠ 0 := by
    by_contra! no
    exact ne (funext no)
  exact sum_pos' (fun i _ => mul_nonneg (py i).le (low i))
    ⟨i, mem_univ _, mul_pos (py i) ((low i).lt_of_ne nz.symm)⟩

end
end LeanCH.DirectCapstone.Tangent
