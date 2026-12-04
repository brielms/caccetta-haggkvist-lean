import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

namespace LeanCH.LabelledEqualizer

open Matrix
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The constant unit payoff on a finite zero-sum game. -/
def onePayoff (α : Type*) : Matrix α α ℝ := fun _ _ => 1

/-- For a payoff matrix with right equalizer p and left equalizer x at the
same value, removing the constant payoff adds this labelled rank-one term
to its inverse. The right weight indexes the first coordinate. -/
theorem shifted_inverse_entry (L : Matrix ι ι ℝ) (hu : IsUnit L)
    (p x : ι → ℝ) (v : ℝ) (hv : 1 < v) (hm : ∑ k, p k = 1)
    (hr : L *ᵥ p = fun _ => v) (hl : x ᵥ* L = fun _ => v) (i j : ι) :
    (L - onePayoff ι)⁻¹ i j =
      L⁻¹ i j + p i * x j / (v * (v - 1)) := by
  classical
  let J := onePayoff ι
  let U : Matrix ι ι ℝ := fun a b => p a * (x b / (v * (v - 1)))
  have hd := L.isUnit_iff_isUnit_det.mp hu
  have ne : v ≠ 0 := by linarith
  have nd : v - 1 ≠ 0 := by linarith
  have col (b : ι) : (J * L⁻¹) i b = x b / v := by
    have h := congrArg (fun w : ι → ℝ => w ᵥ* L⁻¹) hl
    rw [Matrix.vecMul_vecMul, L.mul_nonsing_inv hd, Matrix.vecMul_one] at h
    have hb := congrFun h b
    change x b = ∑ k, v * L⁻¹ k b at hb
    rw [← Finset.mul_sum] at hb
    change (∑ k, (1 : ℝ) * L⁻¹ k b) = _
    simp only [one_mul]
    apply (eq_div_iff ne).2
    simpa only [mul_comm] using hb.symm
  have lu (a b : ι) : (L * U) a b = v * (x b / (v * (v - 1))) := by
    change (∑ k, L a k * (p k * (x b / (v * (v - 1))))) = _
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul]
    exact congrArg (fun s : ℝ => s * (x b / (v * (v - 1)))) (congrFun hr a)
  have ju (a b : ι) : (J * U) a b = x b / (v * (v - 1)) := by
    change (∑ k, (1 : ℝ) * (p k * (x b / (v * (v - 1))))) = _
    simp only [one_mul, ← Finset.sum_mul, hm]
  have jl (a b : ι) : (J * L⁻¹) a b = x b / v := col b
  have prod : (L - J) * (L⁻¹ + U) = 1 := by
    rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, L.mul_nonsing_inv hd]
    ext a b
    simp only [Matrix.sub_apply, Matrix.add_apply, lu, jl, ju]
    field_simp [ne, nd]
    ring
  have entry := congrArg (fun M : Matrix ι ι ℝ => M i j) (Matrix.inv_eq_right_inv prod)
  change _ = L⁻¹ i j + p i * (x j / (v * (v - 1))) at entry
  simpa only [mul_div_assoc] using entry

/-- A bound on a particular entry of the shifted inverse translates to a
bound on the same labelled entry of the payoff inverse. -/
theorem payoff_entry_lower_bound (L : Matrix ι ι ℝ) (hu : IsUnit L)
    (p x : ι → ℝ) (v : ℝ) (hv : 1 < v) (hm : ∑ k, p k = 1)
    (hr : L *ᵥ p = fun _ => v) (hl : x ᵥ* L = fun _ => v)
    (i j : ι) (d : ℝ) (charge : d ≤ (L - onePayoff ι)⁻¹ i j) :
    d - p i * x j / (v * (v - 1)) ≤ L⁻¹ i j := by
  rw [shifted_inverse_entry L hu p x v hv hm hr hl i j] at charge
  linarith

/-- info: 'LeanCH.LabelledEqualizer.shifted_inverse_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shifted_inverse_entry

/-- info: 'LeanCH.LabelledEqualizer.payoff_entry_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms payoff_entry_lower_bound

end LeanCH.LabelledEqualizer
