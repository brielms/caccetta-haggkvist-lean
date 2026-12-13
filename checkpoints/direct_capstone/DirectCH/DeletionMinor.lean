import checkpoints.direct_capstone.DirectCH.DeletionSigns

/-! # A nonpositive principal determinant gives gluing coefficients -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.DeletionFrame
open Finset UnitLoads
noncomputable section

open scoped Matrix

variable {V : Type} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}

/-- Keep the listed rows. Identity rows elsewhere realize the
principal determinant without choosing an order on the subset. -/
def masked (M : Matrix V V ℝ) (S : Finset V) : Matrix V V ℝ :=
  Matrix.of fun i j => if i ∈ S then M i j else (1 : Matrix V V ℝ) i j

def Paid (M : Matrix V V ℝ) : Prop :=
  ∃ a : V → ℝ, (∀ i, 0 ≤ a i) ∧ (∑ i, a i) = 1 ∧ ∀ j, (a ᵥ* M) j ≤ 0

/-- A singular Z-matrix has a nonnegative combination of rows
with nonpositive entries. Clip a left null vector at zero. -/
theorem paid_singular (off : ∀ i j, i ≠ j → M i j ≤ 0) (h : ¬IsUnit M) : Paid M := by
  rw [← Matrix.vecMul_injective_iff_isUnit] at h
  unfold Function.Injective at h
  push Not at h
  obtain ⟨u, v, eq, ne⟩ := h
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ v i := by
    by_contra! n
    exact ne (funext n)
  obtain ⟨c, ker, cp⟩ : ∃ c : V → ℝ, c ᵥ* M = 0 ∧ 0 < c i := by
    rcases hi.lt_or_gt with lt | gt
    · exact ⟨v - u, by rw [Matrix.sub_vecMul, eq, sub_self], sub_pos.mpr lt⟩
    exact ⟨u - v, by rw [Matrix.sub_vecMul, eq, sub_self], sub_pos.mpr gt⟩
  let d (j) := max (c j) 0
  let t := ∑ j, d j
  have nn (j) : 0 ≤ d j := le_max_right _ _
  have hp : 0 < t := sum_pos' (fun j _ => nn j)
    ⟨i, mem_univ _, cp.trans_le (le_max_left _ _)⟩
  refine ⟨fun j => d j / t, fun j => div_nonneg (nn j) hp.le,
    by rw [← sum_div]; exact div_self hp.ne', fun j => ?_⟩
  have le := clip (c := c) (z := fun i => M i j) j (fun k => off k j)
    (show (c ᵥ* M) j ≤ 0 by rw [ker]; exact le_rfl)
  change (∑ k, d k / t * M k j) ≤ 0
  simp only [div_mul_eq_mul_div, ← sum_div]
  exact div_nonpos_of_nonpos_of_nonneg le hp.le

theorem paid_det (off : ∀ i j, i ≠ j → M i j ≤ 0) (sign : M.det ≤ 0) : Paid M := by
  obtain ⟨s, hs, sing⟩ := crossing (Q := 1) (R := M) (by simpa)
  have pos : 0 < s := hs.1.lt_of_ne fun h => sing (by simp [blend, ← h])
  have out (i j) (neq : i ≠ j) : blend 1 M s i j ≤ 0 := by
    rw [blend_apply, Matrix.one_apply_ne neq, mul_zero, zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos hs.1 (off i j neq)
  obtain ⟨a, nn, tot, low⟩ := paid_singular out sing
  refine ⟨a, nn, tot, fun j => ?_⟩
  have h := low j
  rw [blend, Matrix.vecMul_add, Matrix.vecMul_smul, Matrix.vecMul_smul,
    Matrix.vecMul_one, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at h
  exact nonpos_of_mul_nonpos_right
    ((le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hs.2) (nn j))).trans h) pos

theorem paid_minor (off : ∀ i j, i ≠ j → M i j ≤ 0) (S : Finset V)
    (sign : (masked M S).det ≤ 0) : Paid M := by
  have h (i j) (ne : i ≠ j) : masked M S i j ≤ 0 := by
    simp only [masked, Matrix.of_apply, Matrix.one_apply_ne ne]
    split
    · exact off i j ne
    exact le_rfl
  obtain ⟨a, nn, total, le⟩ := paid_det h sign
  let b (i) := if i ∈ S then a i else 0
  have nz : ∃ i, 0 < b i := by
    by_contra! no
    have zero (i) (hi : i ∈ S) : a i = 0 :=
      le_antisymm (by simpa [b, hi] using no i) (nn i)
    have keep : a ᵥ* masked M S = a ᵥ* (1 : Matrix V V ℝ) := by
      ext j
      apply sum_congr rfl
      intro i _
      by_cases hi : i ∈ S
      · simp [zero i hi]
      simp [masked, hi]
    rw [keep, Matrix.vecMul_one] at le
    exact one_pos.not_ge (total ▸ sum_nonpos (fun i _ => le i))
  have bn (i) : 0 ≤ b i := by unfold b; split; exact nn _; exact le_rfl
  obtain ⟨k, hk⟩ := nz
  have pos := sum_pos' (s := univ) (fun j _ => bn j) ⟨k, mem_univ k, hk⟩
  refine ⟨fun i => b i / (∑ j, b j), fun i => div_nonneg (bn i) pos.le,
    by rw [← sum_div]; exact div_self pos.ne', fun j => ?_⟩
  change (∑ i, b i / (∑ k, b k) * M i j) ≤ 0
  simp only [div_mul_eq_mul_div, ← sum_div]
  apply div_nonpos_of_nonpos_of_nonneg _ pos.le
  apply le_trans _ (le j)
  apply sum_le_sum
  intro i _
  by_cases e : i ∈ S
  · simp [b, masked, e]
  simp only [b, masked, Matrix.of_apply, e, ↓reduceIte, zero_mul, Matrix.one_apply]
  exact mul_nonneg (nn _) (by split <;> norm_num)

end
end LeanCH.DirectCapstone.DeletionFrame
