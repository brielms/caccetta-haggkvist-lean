import checkpoints.direct_capstone.DirectCH.DeletionFrame

/-! # Transfer from arbitrary signed deletion prices to the full positive cone -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.DeletionFrame
open Finset UnitLoads
noncomputable section

open scoped Matrix

variable {V : Type} [Fintype V] {M Q : Matrix V V ℝ} {y x : V → ℝ}

/-- Row i can fail the i-th inequality. Neither nonnegativity of the
prices nor a zero at the removed coordinate is needed for transfer. -/
structure BasisRows (M Q : Matrix V V ℝ) : Prop where
  total : ∀ i, ∑ j, Q i j = 1
  off : ∀ i j, j ≠ i → (M *ᵥ Q i) j ≤ 0

theorem BasisRows.mass (R : BasisRows M Q) (c : V → ℝ) :
    ∑ j, (c ᵥ* Q) j = ∑ j, c j := by
  change ∑ j, ∑ i, c i * Q i j = _
  rw [sum_comm]
  simp only [← mul_sum, R.total, mul_one]

theorem evaluate_rows (M Q : Matrix V V ℝ) (c : V → ℝ) (i : V) :
    (M *ᵥ (c ᵥ* Q)) i = ∑ j, c j * (M *ᵥ Q j) i := by
  change (M i) ⬝ᵥ (c ᵥ* Q) = _
  rw [dotProduct_comm, ← Matrix.dotProduct_mulVec]
  exact sum_congr rfl fun j _ => congrArg (c j * ·) (dotProduct_comm (Q j) (M i))

/-- Negative coefficients alone would give a nonzero positive-mass
price with no exceptional row, contradicting the left equalizer. -/
theorem BasisRows.nonneg (R : BasisRows M Q) (nn : ∀ i, 0 ≤ y i)
    (eq : y ᵥ* M = 1) {c : V → ℝ} (hi : ∀ i, 0 ≤ (M *ᵥ (c ᵥ* Q)) i) :
    ∀ i, 0 ≤ c i := by
  let b (j) := max (-c j) 0
  have low (i) : (M *ᵥ (b ᵥ* Q)) i ≤ 0 := by
    rw [evaluate_rows]
    apply clip (c := -c) (z := fun j => (M *ᵥ Q j) i) i
    · exact fun j h => R.off j i (Ne.symm h)
    rw [neg_dotProduct, neg_nonpos]
    exact (hi i).trans_eq (evaluate_rows M Q c i)
  have loss : y ⬝ᵥ (M *ᵥ (b ᵥ* Q)) ≤ 0 :=
    sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (nn i) (low i)
  rw [Matrix.dotProduct_mulVec, eq, one_dotProduct, R.mass] at loss
  intro i
  have le : b i ≤ ∑ j, b j := single_le_sum (f := b)
    (fun _ _ => le_max_right _ _) (mem_univ i)
  exact neg_nonpos.mp ((le_max_left _ _).trans (le.trans loss))

variable [DecidableEq V]

theorem BasisRows.unit (R : BasisRows M Q) (nn : ∀ i, 0 ≤ y i)
    (eq : y ᵥ* M = 1) : IsUnit Q := by
  apply Matrix.vecMul_injective_iff_isUnit.mp
  intro c d h
  have a := R.nonneg nn eq (c := c - d) (by simp [Matrix.sub_vecMul, h])
  have b := R.nonneg nn eq (c := d - c) (by simp [Matrix.sub_vecMul, h])
  exact funext fun i => le_antisymm (sub_nonneg.mp (b i)) (sub_nonneg.mp (a i))

/-- Every normalized vector in the cone lies in every such simplex.
The same coefficients work for all linear tests on the chosen rows. -/
theorem BasisRows.transfer (R : BasisRows M Q) (nn : ∀ i, 0 ≤ y i)
    (eq : y ᵥ* M = 1) (hi : ∀ i, 0 ≤ (M *ᵥ x) i) :
    ∃ c : V → ℝ, (∀ i, 0 ≤ c i) ∧ c ᵥ* Q = x ∧ ∑ i, c i = ∑ i, x i := by
  obtain ⟨c, hc⟩ := Matrix.vecMul_surjective_iff_isUnit.mpr (R.unit nn eq) x
  change c ᵥ* Q = x at hc
  exact ⟨c, R.nonneg nn eq (by rwa [hc]), hc, (R.mass c).symm.trans (by rw [hc])⟩

end
end LeanCH.DirectCapstone.DeletionFrame
