import checkpoints.direct_capstone.DirectCH.RectangleDeletion
import checkpoints.direct_capstone.DirectCH.RestoreThree

/-! # Gluing arbitrary deletion probabilities by taking a positive part -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.DeletionFrame
open Finset UnitLoads
noncomputable section

open scoped Matrix

variable {V : Type} [Fintype V] {Q : Matrix V V ℝ} {x : V → ℝ}

/-- Rows are probability vectors. No independence is assumed. -/
structure Prices (Q : Matrix V V ℝ) : Prop where
  nn : ∀ i j, 0 ≤ Q i j
  one : ∀ i, ∑ j, Q i j = 1

/-- A convex combination and its resulting probability. -/
structure Mix (Q : Matrix V V ℝ) (a : V → ℝ) : Prop where
  nn : ∀ i, 0 ≤ a i
  one : ∑ i, a i = 1
  nonneg : ∀ j, 0 ≤ (a ᵥ* Q) j
  total : ∑ j, (a ᵥ* Q) j = 1

lemma Prices.mass (P : Prices Q) (c : V → ℝ) : ∑ j, (c ᵥ* Q) j = ∑ i, c i := by
  change ∑ j, ∑ i, c i * Q i j = _
  rw [sum_comm]
  simp only [← mul_sum, P.one, mul_one]

lemma Prices.mix (P : Prices Q) {a : V → ℝ} (nn : ∀ i, 0 ≤ a i)
    (one : ∑ i, a i = 1) : Mix Q a :=
  ⟨nn, one, fun j => sum_nonneg fun i _ => mul_nonneg (nn i) (P.nn i j),
    (P.mass a).trans one⟩

/-- Whichever row is exceptional, clipping the coefficients at zero
preserves the required sign. -/
lemma clip {c z : V → ℝ} (i : V) (off : ∀ j, j ≠ i → z j ≤ 0)
    (low : c ⬝ᵥ z ≤ 0) : (∑ j, max (c j) 0 * z j) ≤ 0 := by
  by_cases pos : 0 < c i
  · apply le_trans _ low
    apply sum_le_sum
    intro j _
    by_cases e : j = i
    · simp [e, pos.le]
    exact mul_le_mul_of_nonpos_right (le_max_left _ _) (off j e)
  apply sum_nonpos
  intro j _
  by_cases e : j = i
  · simp [e, le_of_not_gt pos]
  exact mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _) (off j e)

/-- One mixture preserves all linear tests passed by x which
each have at most one exceptional child. -/
def Keeps (Q : Matrix V V ℝ) (x a : V → ℝ) : Prop :=
  ∀ (i : V) (u : V → ℝ), (∀ j, j ≠ i → Q j ⬝ᵥ u ≤ 0) →
    x ⬝ᵥ u ≤ 0 → (a ᵥ* Q) ⬝ᵥ u ≤ 0

theorem Prices.positive_part (P : Prices Q) (c : V → ℝ) (pos : ∃ i, 0 < c i) :
    ∃ a, Mix Q a ∧ Keeps Q (c ᵥ* Q) a := by
  let d (i) := max (c i) 0
  let t := ∑ j, d j
  obtain ⟨i, hi⟩ := pos
  have nn (j) : 0 ≤ d j := le_max_right _ _
  have hp : 0 < t := sum_pos' (fun j _ => nn j)
    ⟨i, mem_univ _, hi.trans_le (le_max_left _ _)⟩
  refine ⟨fun j => d j / t, P.mix (fun j => div_nonneg (nn j) hp.le)
    (by rw [← sum_div]; exact div_self hp.ne'), ?_⟩
  intro k u off low
  rw [← Matrix.dotProduct_mulVec] at low ⊢
  have le := clip (z := Q *ᵥ u) k off low
  simp only [dotProduct, div_mul_eq_mul_div, ← sum_div]
  exact div_nonpos_of_nonpos_of_nonneg le hp.le

variable [DecidableEq V]

/-- A singular family pays all its tests at once, even when a full
price was not given. -/
theorem Prices.singular (P : Prices Q) (h : ¬IsUnit Q) :
    ∃ a, Mix Q a ∧ Keeps Q 0 a := by
  rw [← Matrix.vecMul_injective_iff_isUnit] at h
  unfold Function.Injective at h
  push Not at h
  obtain ⟨u, v, eq, ne⟩ := h
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ v i := by
    by_contra! n
    exact ne (funext n)
  rcases hi.lt_or_gt with lt | gt
  · have r := P.positive_part (v - u) ⟨i, sub_pos.mpr lt⟩
    rwa [Matrix.sub_vecMul, eq, sub_self] at r
  have r := P.positive_part (u - v) ⟨i, sub_pos.mpr gt⟩
  rwa [Matrix.sub_vecMul, eq, sub_self] at r

/-- If x is any probability, a convex combination exists for all
its tests. This includes arbitrarily many tests per restored row. -/
theorem Prices.recover (P : Prices Q) (total : ∑ i, x i = 1) :
    ∃ a, Mix Q a ∧ Keeps Q x a := by
  by_cases h : IsUnit Q
  · obtain ⟨c, hc⟩ := Matrix.vecMul_surjective_iff_isUnit.mpr h x
    change c ᵥ* Q = x at hc
    have mass := P.mass c
    rw [hc, total] at mass
    have pos : ∃ i, 0 < c i := by
      by_contra! bad
      exact (sum_nonpos (fun i _ => bad i)).not_gt (one_pos.trans_eq mass)
    exact hc ▸ P.positive_part c pos
  obtain ⟨a, m, k⟩ := P.singular h
  exact ⟨a, m, fun i u off _ => k i u off (by simp)⟩

/-- It suffices that all child prices have a common expectation of
one nonconstant score. Centering gives a nonzero right null vector. -/
theorem Prices.level (P : Prices Q) (f : V → ℝ) (b : ℝ)
    (diff : ∃ j, f j ≠ b) (eq : ∀ i, Q i ⬝ᵥ f = b) : ¬IsUnit Q := by
  intro inv
  let z (j) := f j - b
  have ker : Q *ᵥ z = 0 := by
    ext i
    show (∑ j, Q i j * (f j - b)) = 0
    rw [show (∑ j, Q i j * (f j - b)) = (Q i ⬝ᵥ f) - (∑ j, Q i j) * b by
      simp only [dotProduct, mul_sub, sum_sub_distrib, ← sum_mul], eq, P.one, one_mul, sub_self]
  obtain ⟨i, ne⟩ := diff
  have hz := Matrix.mulVec_injective_iff_isUnit.mpr inv (ker.trans (Matrix.mulVec_zero Q).symm)
  exact ne (sub_eq_zero.mp (congrFun hz i))

end
end LeanCH.DirectCapstone.DeletionFrame
