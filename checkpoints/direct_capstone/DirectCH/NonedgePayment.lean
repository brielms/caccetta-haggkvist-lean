import checkpoints.direct_capstone.DirectCH.UniformChildren

/-! # Paying the diagonal and nonedges of a deletion price at a uniform parameter -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.DeletionFrame
open Finset UnitLoads
noncomputable section

open scoped Matrix

open Skew

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {M : Matrix V V ℝ} {t ρ : ℝ} {x y : V → ℝ}

/-- The symmetric part in the test has no dependence on the
interpolation parameter. Nonedges are counted in both orientations. -/
theorem gap_load (free : IsQFree D 3) (t : ℝ) (p : V → ℝ) (j : V) :
    ((game D t + (game D t)ᵀ) *ᵥ p) j =
      (∑ k, p k) - p j - 3 * ∑ k ∈ SeymourCuts.holes D j, p k := by
  rw [← Skew.reverse, Matrix.add_mulVec, Pi.add_apply, Skew.load, Skew.load,
    show outN (revAdj D) j = inN D j from rfl,
    show inN (revAdj D) j = outN D j from rfl]
  linarith only [SeymourCuts.mass free p j]

/-- At each deletion choose an actual child probability and a
nonnegative vector on the full graph. The allowance is proportional
to the total of that vector, with an arbitrarily small rate. -/
def Pays (M : Matrix V V ℝ) (ρ : ℝ) : Prop :=
  ∀ i, ∃ p z : V → ℝ, (∀ j, 0 ≤ p j) ∧ p i = 0 ∧ Away M i p ∧
    (∀ j, 0 ≤ z j) ∧ ∀ j, (M *ᵥ z) j ≤ ((M + Mᵀ) *ᵥ p) j + ρ * ∑ k, z k

/-- At the reciprocal equalizer mass the allowance cancels exactly. -/
theorem Pays.lower (P : Pays M ρ) (rate : ρ * (∑ i, y i) = 1)
    (nn : ∀ i, 0 ≤ y i) (eq : y ᵥ* M = 1) (hi : ∀ i, 0 ≤ (M *ᵥ x) i) :
    -1 * (∑ i, x i) ≤ x ⬝ᵥ (M *ᵥ y) := by
  apply transfer_test nn eq hi
  intro i
  obtain ⟨p, z, _, _, a, _, pay⟩ := P i
  refine ⟨p, a, ?_⟩
  have cap : y ⬝ᵥ (M *ᵥ z) ≤
      y ⬝ᵥ ((M + Mᵀ) *ᵥ p) + (∑ k, y k) * (ρ * ∑ k, z k) := by
    rw [dotProduct, dotProduct, sum_mul, ← sum_add_distrib]
    apply sum_le_sum
    intro j _
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (pay j) (nn j)
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.dotProduct_transpose_mulVec,
    Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec, eq, one_dotProduct,
    one_dotProduct, a.1, ← mul_assoc, mul_comm _ ρ, rate, one_mul] at cap
  linarith only [cap]

theorem Safe.pays [Nonempty V] {n : ℕ} (safe : Safe n)
    (size : Fintype.card V ≤ n) (many : 2 ≤ Fintype.card V) (free : IsQFree D 3)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hr : 0 < ρ) : Pays (game D t) ρ := by
  obtain ⟨q, nq, one, cap⟩ := safe.price size free ht
  intro i
  obtain ⟨p, np, zero, a⟩ :=
    child_price (fun m lt => safe m (lt.le.trans size)) free ht many i
  let c := 3 / ρ
  have pos : 0 ≤ c := by unfold c; positivity
  refine ⟨p, c • q, np, zero, a, fun j => mul_nonneg pos (nq j), fun j => ?_⟩
  have price : p j ≤ 1 := (single_le_sum (f := p) (fun k _ => np k) (mem_univ j)).trans_eq a.1
  have gap : (∑ k ∈ SeymourCuts.holes D j, p k) ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _ => np k)).trans_eq a.1
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, gap_load free, a.1]
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, one, mul_one,
    show ρ * c = 3 by unfold c; field_simp]
  linarith only [price, gap, mul_nonpos_of_nonneg_of_nonpos pos (cap j)]

end
end LeanCH.DirectCapstone.DeletionFrame
