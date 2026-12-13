import checkpoints.direct_capstone.DirectCH.DeletionFrame

/-! # Selecting a singular family by determinant signs -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.DeletionFrame
open Finset UnitLoads
noncomputable section

open scoped Matrix

open RowChoice Skew Restore

variable {V : Type} [Fintype V] [DecidableEq V]
  {Q R A : Matrix V V ℝ} {D : V → V → Prop} [DecidableRel D]

def blend (Q R : Matrix V V ℝ) (s : ℝ) := (1 - s) • Q + s • R

omit [Fintype V] [DecidableEq V] in
lemma blend_apply (Q R : Matrix V V ℝ) (s : ℝ) (i j : V) :
    blend Q R s i j = (1 - s) * Q i j + s * R i j := rfl

omit [DecidableEq V] in
lemma blend_row (Q R : Matrix V V ℝ) (s : ℝ) (i : V) (u : V → ℝ) :
    blend Q R s i ⬝ᵥ u = (1 - s) * (Q i ⬝ᵥ u) + s * (R i ⬝ᵥ u) := by
  change ((1 - s) • Q i + s • R i) ⬝ᵥ u = _
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]

omit [DecidableEq V] in
lemma Prices.blend {s : ℝ} (P : Prices Q) (L : Prices R) (t : s ∈ Set.Icc (0 : ℝ) 1) :
    Prices (DeletionFrame.blend Q R s) := by
  constructor
  · exact fun i j => add_nonneg (mul_nonneg (sub_nonneg.mpr t.2) (P.nn i j))
      (mul_nonneg t.1 (L.nn i j))
  intro i
  simp only [blend_apply, sum_add_distrib, ← mul_sum, P.one, L.one, mul_one, sub_add_cancel]

/-- The determinant may cross zero anywhere on the segment. No
simple-root or nondegeneracy condition is required. -/
theorem crossing (sign : Q.det * R.det ≤ 0) :
    ∃ s ∈ Set.Icc (0 : ℝ) 1, ¬IsUnit (blend Q R s) := by
  let f (s : ℝ) := (blend Q R s).det
  have ct : Continuous f := by unfold f blend; fun_prop
  have a : f 0 = Q.det := by simp [f, blend]
  have b : f 1 = R.det := by simp [f, blend]
  suffices h : 0 ∈ f '' Set.Icc (0 : ℝ) 1 by
    obtain ⟨s, hs, hz⟩ := h
    exact ⟨s, hs, fun u => ((Matrix.isUnit_iff_isUnit_det _).mp u).ne_zero hz⟩
  rcases (mul_nonpos_iff.mp sign) with h | h
  · apply intermediate_value_Icc' zero_le_one ct.continuousOn
    rw [a, b]
    exact ⟨h.2, h.1⟩
  · apply intermediate_value_Icc zero_le_one ct.continuousOn
    rw [a, b]
    exact ⟨h.1, h.2⟩

omit [DecidableEq V] in
theorem Keeps.pay {x a : V → ℝ} (k : Keeps Q x a)
    (ok : ∀ i, ∀ j, j ≠ i → (A *ᵥ Q i) j ≤ 0)
    (le : ∀ j, (A *ᵥ x) j ≤ 0) (j : V) :
    (A *ᵥ (a ᵥ* Q)) j ≤ 0 := by
  rw [Matrix.mulVec, dotProduct_comm]
  exact k j (A j) (fun i h => by rw [dotProduct_comm]; exact ok i j (Ne.symm h))
    (by rw [dotProduct_comm]; exact le j)

/-- An arbitrary choice of simultaneous deletion prices can be
mixed whenever the parent has a simultaneous price. -/
theorem recover_joint (P : Prices Q)
    (h : ∀ i, Child (game D 0) i (Q i)) (f : ∀ i, Child (game D 1) i (Q i))
    (J : Joint D) :
    ∃ a, Mix Q a ∧ (∀ j, (game D 0 *ᵥ (a ᵥ* Q)) j ≤ 0) ∧
      ∀ j, (game D 1 *ᵥ (a ᵥ* Q)) j ≤ 0 := by
  obtain ⟨x, _, one, lo, hi⟩ := J
  obtain ⟨a, m, k⟩ := P.recover one
  exact ⟨a, m, k.pay (fun i => (h i).2) lo, k.pay (fun i => (f i).2) hi⟩

theorem joint_of_singular (P : Prices Q)
    (h : ∀ i, Child (game D 0) i (Q i)) (f : ∀ i, Child (game D 1) i (Q i))
    (sing : ¬IsUnit Q) : Joint D := by
  obtain ⟨a, m, k⟩ := P.singular sing
  exact ⟨_, m.nonneg, m.total, k.pay (fun i => (h i).2) (by simp),
    k.pay (fun i => (f i).2) (by simp)⟩

omit [DecidableEq V] in
lemma child_blend (h : ∀ i, Child A i (Q i)) (k : ∀ i, Child A i (R i))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (i : V) : Child A i (blend Q R s i) := by
  constructor
  · simp [blend_apply, (h i).1, (k i).1]
  intro j ne
  change A j ⬝ᵥ blend Q R s i ≤ 0
  rw [dotProduct_comm, blend_row, dotProduct_comm (Q i), dotProduct_comm (R i)]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs.2) ((h i).2 j ne))
    (mul_nonpos_of_nonneg_of_nonpos hs.1 ((k i).2 j ne))

theorem joint_of_crossing (P : Prices Q) (L : Prices R)
    (h : ∀ i, Child (game D 0) i (Q i)) (f : ∀ i, Child (game D 1) i (Q i))
    (h' : ∀ i, Child (game D 0) i (R i)) (f' : ∀ i, Child (game D 1) i (R i))
    (sign : Q.det * R.det ≤ 0) : Joint D := by
  obtain ⟨s, hs, sing⟩ := crossing sign
  exact joint_of_singular (P.blend L hs) (child_blend h h' hs) (child_blend f f' hs) sing

end
end LeanCH.DirectCapstone.DeletionFrame
