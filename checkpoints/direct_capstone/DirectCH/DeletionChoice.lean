import checkpoints.direct_capstone.DirectCH.DeletionMinor

/-! # An exact test for mixtures using only principal determinants -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.DeletionFrame
open Finset UnitLoads
noncomputable section

open scoped Matrix

variable {V : Type} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}

/-- Determinant positivity at all row selections persists under
independent nonnegative row combinations. -/
theorem interpolate_positive (ok : ∀ S, 0 < (masked M S).det) (T : Finset V)
    (N : Matrix V V ℝ)
    (mix : ∀ i ∈ T, ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 < a + b ∧
      N i = a • M i + b • (1 : Matrix V V ℝ) i)
    (pure : ∀ i ∉ T, N i = M i ∨ N i = (1 : Matrix V V ℝ) i) :
    0 < N.det := by
  classical
  induction T using Finset.induction_on generalizing N with
  | empty =>
    let S := univ.filter fun i => N i = M i
    have eq : N = masked M S := by
      ext i j
      rcases pure i (notMem_empty i) with h | h
      · simp [masked, S, h]
      simp only [masked, Matrix.of_apply, S, mem_filter, mem_univ, true_and]
      split
      · next e => rw [e]
      rw [h]
    rw [eq]
    exact ok _
  | @insert i S hi ih =>
    obtain ⟨a, b, na, nb, pos, eq⟩ := mix i (mem_insert_self _ _)
    have pay (u : V → ℝ) (h : u = M i ∨ u = (1 : Matrix V V ℝ) i) :
        0 < (N.updateRow i u).det := by
      apply ih
      · intro j hj
        rw [Matrix.updateRow_ne (show j ≠ i from fun e => hi (e ▸ hj))]
        exact mix j (mem_insert_of_mem hj)
      intro j hj
      by_cases e : j = i
      · subst j
        simpa using h
      rw [Matrix.updateRow_ne e]
      exact pure j (by simp [e, hj])
    have e : N.det = (N.updateRow i (N i)).det := by simp
    rw [e, eq, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul]
    have l := pay (M i) (.inl rfl)
    have r := pay ((1 : Matrix V V ℝ) i) (.inr rfl)
    rcases na.eq_or_lt with z | p
    · exact add_pos_of_nonneg_of_pos (mul_nonneg na l.le)
        (mul_pos (by linarith only [pos, z]) r)
    exact add_pos_of_pos_of_nonneg (mul_pos p l) (mul_nonneg nb r.le)

/-- If a mixture pays, the row set with moved entries can be chosen
using a principal determinant. No symmetry or spectral hypothesis. -/
theorem Paid.minor (P : Paid M) : ∃ S, (masked M S).det ≤ 0 := by
  by_contra! positive
  obtain ⟨a, nn, one, le⟩ := P
  let b (i) := -(a ᵥ* M) i
  have bn (i) : 0 ≤ b i := neg_nonneg.mpr (le i)
  let c (i) := a i + b i
  let t (i) := a i / c i
  have cn (i) : 0 ≤ c i := add_nonneg (nn i) (bn i)
  have low (i) : 0 ≤ t i := div_nonneg (nn i) (cn i)
  have high (i) : t i ≤ 1 := by
    rcases (cn i).eq_or_lt with h | h
    · simp [t, ← h]
    change a i / c i ≤ 1
    rw [div_le_iff₀ h, one_mul]
    exact le_add_of_nonneg_right (bn i)
  let N : Matrix V V ℝ :=
    Matrix.of fun i => t i • M i + (1 - t i) • (1 : Matrix V V ℝ) i
  have pos : 0 < N.det :=
    interpolate_positive positive univ N (fun i _ =>
      ⟨t i, 1 - t i, low i, sub_nonneg.mpr (high i), by linarith, rfl⟩)
        (fun i h => (h (mem_univ i)).elim)
  have ct (i) : c i * t i = a i := by
    rcases (cn i).eq_or_lt with h | h
    · rw [← h, zero_mul]
      have z : 0 = a i + b i := h
      linarith only [z, nn i, bn i]
    exact mul_div_cancel₀ _ h.ne'
  have zero : c ᵥ* N = 0 := by
    ext j
    have e (i) : c i * N i j = a i * M i j + b i * (1 : Matrix V V ℝ) i j := by
      change c i * (t i * M i j + (1 - t i) * (1 : Matrix V V ℝ) i j) = _
      rw [mul_add, ← mul_assoc, ct, ← mul_assoc, mul_sub, mul_one, ct]
      simp [c]
    change (∑ i, c i * N i j) = 0
    simp only [e, sum_add_distrib]
    change (a ᵥ* M) j + (b ᵥ* (1 : Matrix V V ℝ)) j = 0
    rw [Matrix.vecMul_one]
    exact add_neg_cancel _
  have inv := (Matrix.isUnit_iff_isUnit_det N).mpr (isUnit_iff_ne_zero.mpr pos.ne')
  have emp := Matrix.vecMul_injective_iff_isUnit.mpr inv (zero.trans (Matrix.zero_vecMul _).symm)
  obtain ⟨i, _, nz⟩ := exists_ne_zero_of_sum_ne_zero (one.trans_ne one_ne_zero)
  exact ((nn i).lt_of_ne nz.symm).not_ge
    ((show a i ≤ c i from le_add_of_nonneg_right (bn i)).trans_eq (congrFun emp i))

theorem paid_iff (off : ∀ i j, i ≠ j → M i j ≤ 0) :
    Paid M ↔ ∃ S, (masked M S).det ≤ 0 :=
  ⟨Paid.minor, fun ⟨S, h⟩ => paid_minor off S h⟩

end
end LeanCH.DirectCapstone.DeletionFrame
