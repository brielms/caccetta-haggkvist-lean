import checkpoints.direct_capstone.DirectCH.SkewStep

/-! # Opposite signs at the sum and difference of two positive equalizers -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Skew
open Finset UnitLoads
open scoped Matrix
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {t : ℝ} {x : V → ℝ}

variable {y : V → ℝ}

def energy (D : V → V → Prop) [DecidableRel D] (z : V → ℝ) :=
  z ⬝ᵥ (shiftMat D 3 *ᵥ z)

theorem mass (a : game D t *ᵥ x = 1) (b : y ᵥ* game D t = 1) :
    (∑ i, y i) = ∑ i, x i := by
  have h := Matrix.dotProduct_mulVec y (game D t) x
  rwa [a, b, dotProduct_one, one_dotProduct] at h

omit [DecidableEq V] in
lemma flip_turn (D : V → V → Prop) [DecidableRel D] (x y : V → ℝ) :
    x ⬝ᵥ (turn D *ᵥ y) = -(y ⬝ᵥ (turn D *ᵥ x)) := by
  simp only [turn, Matrix.sub_mulVec, dotProduct_sub, Matrix.dotProduct_transpose_mulVec]
  ring

theorem invariant (D : V → V → Prop) [DecidableRel D] (s : ℝ) (z : V → ℝ) :
    z ⬝ᵥ (game D s *ᵥ z) = energy D z := by
  have h : z ⬝ᵥ (turn D *ᵥ z) = 0 := by linarith only [flip_turn D z z]
  rw [game, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    h, smul_zero, sub_zero, energy]

omit [Fintype V] in
theorem skew_part (D : V → V → Prop) [DecidableRel D] (s : ℝ) :
    game D s - (game D s)ᵀ = (3 - 2 * s) • turn D := by
  ext i j
  simp only [game, Matrix.sub_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
    shiftMat_apply, turn, Matrix.of_apply]
  rw [show (if j = i then (1 : ℝ) else 0) = (if i = j then 1 else 0) by simp [eq_comm]]
  push_cast
  ring

/-- The quadratic form of the difference is independent of the
parameter. At a paired solution it measures the signed arc imbalance. -/
theorem difference (a : game D t *ᵥ x = 1) (b : y ᵥ* game D t = 1) :
    energy D (y - x) = (3 - 2 * t) * (y ⬝ᵥ (turn D *ᵥ x)) := by
  have h := congrArg (fun M : Matrix V V ℝ => y ⬝ᵥ (M *ᵥ x)) (skew_part D t)
  change y ⬝ᵥ ((game D t - (game D t)ᵀ) *ᵥ x) =
    y ⬝ᵥ (((3 - 2 * t) • turn D) *ᵥ x) at h
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.dotProduct_transpose_mulVec, a,
    dotProduct_one, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at h
  rw [← invariant D t, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub,
    dotProduct_sub, a, Matrix.dotProduct_mulVec y, b, one_dotProduct,
    dotProduct_one, dotProduct_one]
  linarith only [h, mass a b]

theorem midpoint (a : game D t *ᵥ x = 1) (b : y ᵥ* game D t = 1) :
    energy D (y + x) + energy D (y - x) = 4 * ∑ i, x i := by
  rw [← invariant D t, ← invariant D t, Matrix.mulVec_add, Matrix.mulVec_sub,
    add_dotProduct, sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_add,
    dotProduct_add, a, Matrix.dotProduct_mulVec y, b, one_dotProduct,
    dotProduct_one, dotProduct_one]
  linarith only [mass a b]

variable [Nonempty V]

/-- A single completed graph must have unbounded contrast relative to
the common mass, with both original energies strictly positive. -/
theorem First.unbounded (F : First D) (seed : Live D t) (k : ℝ) (hk : 0 ≤ k) :
    ∃ (s : ℝ) (x y : V → ℝ), t ≤ s ∧ s < 1 ∧
      (∀ i, 0 < x i) ∧ (∀ i, 0 < y i) ∧
      game D s *ᵥ x = 1 ∧ y ᵥ* game D s = 1 ∧
      k * (∑ i, x i) < energy D (y - x) ∧ energy D (y + x) < (4 - k) * ∑ i, x i := by
  obtain ⟨s, u, v, _, ts, lt, pu, pv, a, b, big⟩ := F.large_turn seed k hk
  have hi : k * (∑ i, u i) < energy D (v - u) := by
    rw [difference a b]
    exact big.trans_le (le_mul_of_one_le_left
      ((mul_nonneg hk (sum_nonneg fun i _ => (pu i).le)).trans big.le) (by linarith only [lt]))
  exact ⟨s, u, v, ts, lt, pu, pv, a, b, hi, by linarith only [hi, midpoint a b]⟩

end
end LeanCH.DirectCapstone.Skew
