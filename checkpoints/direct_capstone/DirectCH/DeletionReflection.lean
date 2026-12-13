import checkpoints.direct_capstone.DirectCH.DeletionHull

/-! # An exceptional row forcing a loss against the transposed matrix -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.DeletionFrame
open Finset UnitLoads
noncomputable section

open scoped Matrix

variable {V : Type} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} {x y : V → ℝ} {b : ℝ}

/-- A price need only have unit total and pay away from i. In particular
it can be a probability on a vertex deletion extended by zero. -/
def Away (M : Matrix V V ℝ) (i : V) (p : V → ℝ) : Prop :=
  (∑ j, p j) = 1 ∧ ∀ j, j ≠ i → (M *ᵥ p) j ≤ 0

/-- The two prices can be signed. Only the total of the second
price is bounded below. The bound need not be sharp. -/
def Reflects (M : Matrix V V ℝ) (b : ℝ) : Prop :=
  ∀ i, ∃ p z : V → ℝ, Away M i p ∧ -b ≤ ∑ j, z j ∧
    ∀ j, (M *ᵥ z) j ≤ (Mᵀ *ᵥ p) j

/-- A separate price may be chosen at every deletion for this one
test. The same conclusion applies to any vector with nonnegative image. -/
theorem transfer_test (nn : ∀ i, 0 ≤ y i) (eq : y ᵥ* M = 1)
    (pos : ∀ i, 0 ≤ (M *ᵥ x) i) (f : V → ℝ)
    (test : ∀ i, ∃ p, Away M i p ∧ -b ≤ p ⬝ᵥ f) :
    -b * (∑ i, x i) ≤ x ⬝ᵥ f := by
  choose Q h using test
  have R : BasisRows M (Matrix.of Q) := ⟨fun i => (h i).1.1, fun i => (h i).1.2⟩
  obtain ⟨c, cn, rep, total⟩ := R.transfer nn eq pos
  rw [← total, ← rep, ← Matrix.dotProduct_mulVec, mul_sum]
  exact sum_le_sum fun i _ => by
    rw [mul_comm (-b)]
    exact mul_le_mul_of_nonneg_left (h i).2 (cn i)

/-- Reflecting each child separately bounds the opposite pairing on
the original graph. No control on individual coordinates of z is used. -/
theorem Reflects.lower (R : Reflects M b) (nn : ∀ i, 0 ≤ y i)
    (eq : y ᵥ* M = 1) (pos : ∀ i, 0 ≤ (M *ᵥ x) i) :
    -b * (∑ i, x i) ≤ x ⬝ᵥ (M *ᵥ y) := by
  apply transfer_test nn eq pos
  intro i
  obtain ⟨p, z, a, bound, le⟩ := R i
  refine ⟨p, a, bound.trans ?_⟩
  have h : y ⬝ᵥ (M *ᵥ z) ≤ y ⬝ᵥ (Mᵀ *ᵥ p) :=
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (le j) (nn j)
  rwa [Matrix.dotProduct_mulVec, eq, one_dotProduct, Matrix.dotProduct_transpose_mulVec] at h

/-- If the opposite pairing is too negative there is one index
where even the best choice of the price fails the scalar test. -/
theorem forced_row (nn : ∀ i, 0 ≤ y i) (eq : y ᵥ* M = 1)
    (pos : ∀ i, 0 ≤ (M *ᵥ x) i) (loss : x ⬝ᵥ (M *ᵥ y) < -b * (∑ i, x i)) :
    ∃ i, ∀ p, Away M i p → p ⬝ᵥ (M *ᵥ y) < -b := by
  by_contra! no
  exact loss.not_ge (transfer_test nn eq pos _ no)

end
end LeanCH.DirectCapstone.DeletionFrame
