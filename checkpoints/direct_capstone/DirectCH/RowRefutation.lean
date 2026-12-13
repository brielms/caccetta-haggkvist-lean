import checkpoints.direct_capstone.DirectCH.RowCoins
import checkpoints.direct_capstone.DirectCH.RowSquares

/-! # Failure of the universal row discount on a prime circulant -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.RowTop
open Finset UnitLoads
noncomputable section

open Skew RowChoice
open scoped Matrix

variable {W : Type} [Fintype W] [DecidableEq W] {D : W → W → Prop} [DecidableRel D]

/-- Separate the two branches by the same linear bound. Every vertex can
use its own decomposition, provided the price being split is common. -/
theorem not_discount_of_splits (x : W → ℝ)
    (split : ∀ i, ∃ (y z : W → ℝ) (p : ℝ), 0 ≤ p ∧ p ≤ 1 ∧
      x = p • y + (1 - p) • z ∧ (∀ j, 0 ≤ y j) ∧ (∀ j, 0 ≤ z j) ∧
      Capped D 1 1 y ∧ Capped D 1 1 z ∧
      (game D 0 *ᵥ y) i = 1 ∧ (game D 1 *ᵥ z) i = 1) : ¬ Discount D := by
  rintro ⟨R, L, B, w, c, nr, nl, cr, cl, br, bl, col, gap⟩
  have row (i) : w i ≤ (B *ᵥ x) i + c i ∧ 0 ≤ x i := by
    obtain ⟨y, z, p, lo, hi, e, ny, nz, cy, cz, hy, hz⟩ := split i
    have h := charge cy (nr i) (cr i) (br i) ny hy
    have f := charge cz (nl i) (cl i) (bl i) nz hz
    rw [e, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨?_, add_nonneg (mul_nonneg lo (ny i)) (mul_nonneg (sub_nonneg.mpr hi) (nz i))⟩
    linarith only [mul_le_mul_of_nonneg_left h lo, mul_le_mul_of_nonneg_left f (sub_nonneg.mpr hi)]
  have low : ∑ i, (B *ᵥ x) i ≤ 0 := by
    simp only [Matrix.mulVec, dotProduct]
    rw [sum_comm]
    apply sum_nonpos
    intro j _
    rw [← sum_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (col j) (row j).2
  have h := sum_le_sum (s := univ) fun i _ => (row i).1
  rw [sum_add_distrib] at h
  exact gap.not_ge (h.trans (add_le_of_nonpos_left low))

namespace Counter

def price (p : V → ℕ) (i j : V) : ℝ := p (j - i)

private theorem total (p : V → ℕ) (i : V) :
    ∑ j, price p i j = ((∑ j, p j : ℕ) : ℝ) := by
  push_cast
  exact Fintype.sum_equiv (Equiv.subRight i) _ _ fun _ => rfl

private theorem exits (p : V → ℕ) (i j : V) : ∑ k ∈ outN arc j, price p i k = ((∑ k ∈ outN arc (j-i), p k : ℕ) : ℝ) := by
  rw [outN, sum_filter, Nat.cast_sum, outN, sum_filter]
  refine Fintype.sum_equiv (Equiv.subRight i) _ _ fun k => ?_
  change (if arc j k then price p i k else 0) =
    (if arc (j-i) (k-i) then (p (k-i) : ℝ) else 0)
  by_cases h : step (k-j) <;> simp [price, arc, h]

private theorem outgoing (p : V → ℕ) (i j : V) :
    (game arc 0 *ᵥ price p i) j = (a p (j-i) : ℝ) - (∑ k, p k : ℕ) := by
  rw [Skew.load, total, exits]
  unfold a price
  push_cast
  ring

private theorem seymour (p : V → ℕ) (i j : V) :
    (game arc 1 *ᵥ price p i) j = (b p (j-i) : ℝ) - (∑ k, p k : ℕ) := by
  have f : ∑ k ∈ inN arc j, price p i k = ((∑ k ∈ inN arc (j-i), p k : ℕ) : ℝ) := by
    rw [inN, sum_filter, Nat.cast_sum, inN, sum_filter]
    refine Fintype.sum_equiv (Equiv.subRight i) _ _ fun k => ?_
    change (if arc k j then price p i k else 0) =
      (if arc (k-i) (j-i) then (p (k-i) : ℝ) else 0)
    by_cases h : step (j-k) <;> simp [price, arc, h]
  rw [Skew.load, total, exits, f]
  unfold b price
  push_cast
  ring

theorem fails : ¬Discount arc := by
  apply not_discount_of_splits (fun _ => 165 / 6)
  intro i
  refine ⟨(1/4 : ℝ) • price coins i, (1/2 : ℝ) • price rest i, 2/3,
    by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext j
    have t : (coins (j - i) : ℝ) + rest (j - i) = 165 := by exact_mod_cast coin_add (j-i)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, price]
    linarith
  · intro j
    exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 1/4) (Nat.cast_nonneg _)
  · intro j
    exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) (Nat.cast_nonneg _)
  · intro j
    simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, outgoing, seymour, Pi.one_apply]
    obtain ⟨l, m, _⟩ := caps (j-i)
    have l' := Nat.cast_le (α := ℝ) |>.mpr l
    have m' := Nat.cast_le (α := ℝ) |>.mpr m
    push_cast at l' m' ⊢
    constructor <;> linarith
  · intro j
    simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, outgoing, seymour, Pi.one_apply]
    obtain ⟨_, _, l, m⟩ := caps (j-i)
    have l' := Nat.cast_le (α := ℝ) |>.mpr l
    have m' := Nat.cast_le (α := ℝ) |>.mpr m
    push_cast at l' m' ⊢
    constructor <;> linarith
  · rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, outgoing, sub_self, hit.1]
    push_cast
    ring
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, seymour, sub_self, hit.2]
  push_cast
  ring

theorem not_through {n : ℕ} (hn : 62 ≤ n) : ¬RowProduct.OnPrimes Discount n :=
  fun test => fails (test V (by simpa [V] using hn) arc free complete strong prime)

open scoped Fin.CommRing in
theorem repaired : Squares arc ∧ NoTop arc ∧ ¬ Discount arc := by
  have c : Comparison arc := comparison_of_translations translated
  exact ⟨c.squares free, (c.squares free).no_top, fails⟩

end Counter

end
end LeanCH.DirectCapstone.RowTop
