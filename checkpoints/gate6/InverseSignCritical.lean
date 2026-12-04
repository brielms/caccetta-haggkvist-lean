import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic

/-! # Strict witnesses and the sign of the inverse

A least-order strict violation of a principal matrix inequality cannot have a
strict witness on the boundary of the nonnegative orthant. The ratio minimum
below turns this support condition into inverse nonnegativity.
-/

namespace LeanCH.InverseSignCritical

open Matrix
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- A nonnegative vector makes every row strictly positive. -/
def StrictWitness (K : Matrix ι ι ℝ) (w : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∀ i, 0 < (K *ᵥ w) i

/-- All strict nonnegative witnesses lie in the interior, and at least one exists. -/
def FullSupportWitnesses (K : Matrix ι ι ℝ) : Prop :=
  (∃ w, StrictWitness K w) ∧ ∀ w, StrictWitness K w → ∀ i, 0 < w i

/-- Subtract the smallest coordinate ratio against an interior witness to
produce a forbidden boundary witness whenever a preimage is negative. -/
theorem nonneg_of_mulVec_nonneg {K : Matrix ι ι ℝ} (hc : FullSupportWitnesses K)
    (x : ι → ℝ) (hx : ∀ i, 0 ≤ (K *ᵥ x) i) : ∀ i, 0 ≤ x i := by
  classical
  obtain ⟨⟨w, hw⟩, interior⟩ := hc
  have hwpos := interior w hw
  intro bad
  by_contra! hbad
  obtain ⟨j, _, hmin⟩ :=
    Finset.exists_min_image Finset.univ (fun i => x i / w i)
      ⟨bad, Finset.mem_univ bad⟩
  let t := x j / w j
  have ht : t < 0 := (hmin bad (Finset.mem_univ bad)).trans_lt
    (div_neg_of_neg_of_pos hbad (hwpos bad))
  have hnon (i : ι) : 0 ≤ (x - t • w) i := by
    change 0 ≤ x i - t * w i
    exact sub_nonneg.mpr ((le_div_iff₀ (hwpos i)).mp (hmin i (Finset.mem_univ i)))
  have hrow (i : ι) : 0 < (K *ᵥ (x - t • w)) i := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
    change 0 < (K *ᵥ x) i - t * (K *ᵥ w) i
    exact sub_pos.mpr ((mul_neg_of_neg_of_pos ht (hw.2 i)).trans_le (hx i))
  have hzero : (x - t • w) j = 0 := by
    change x j - (x j / w j) * w j = 0
    rw [div_mul_cancel₀ _ (hwpos j).ne', sub_self]
  exact (interior _ ⟨hnon, hrow⟩ j).ne' hzero

variable [DecidableEq ι]

/-- A minimal-support semipositive matrix is invertible and its actual
mathlib matrix inverse is entrywise nonnegative. -/
theorem inverse_nonneg_of_full_support {K : Matrix ι ι ℝ} (hc : FullSupportWitnesses K) :
    IsUnit K ∧ ∀ i j, 0 ≤ K⁻¹ i j := by
  have reflect := nonneg_of_mulVec_nonneg hc
  have le_of_eq (x y : ι → ℝ) (h : K *ᵥ x = K *ᵥ y) : x ≤ y := by
    have nonneg : ∀ i, 0 ≤ (K *ᵥ (y - x)) i := by
      rw [Matrix.mulVec_sub, h, sub_self]
      exact fun _ => le_rfl
    exact fun i => sub_nonneg.mp (reflect _ nonneg i)
  have hi : Function.Injective K.mulVec :=
    fun x y h => le_antisymm (le_of_eq x y h) (le_of_eq y x h.symm)
  have hu : IsUnit K := Matrix.mulVec_injective_iff_isUnit.mp hi
  refine ⟨hu, fun i j => ?_⟩
  apply reflect (fun k => K⁻¹ k j) _ i
  intro k
  change 0 ≤ (K * K⁻¹) k j
  rw [Matrix.mul_nonsing_inv K (K.isUnit_iff_isUnit_det.mp hu), Matrix.one_apply]
  split <;> norm_num

private theorem inverse_mulVec_pos {K : Matrix ι ι ℝ} (hu : IsUnit K)
    (hB : ∀ i j, 0 ≤ K⁻¹ i j) (x : ι → ℝ) (hx : ∀ i, 0 < x i)
    (i : ι) : 0 < (K⁻¹ *ᵥ x) i := by
  classical
  have row_pos : ∃ j, 0 < K⁻¹ i j := by
    by_contra! hn
    have hz (j : ι) : K⁻¹ i j = 0 := le_antisymm (hn j) (hB i j)
    have eq := congrArg (fun B : Matrix ι ι ℝ => B i i)
      (Matrix.nonsing_inv_mul K (K.isUnit_iff_isUnit_det.mp hu))
    simp [Matrix.mul_apply, hz] at eq
  obtain ⟨j, hj⟩ := row_pos
  exact Finset.sum_pos' (fun k _ => mul_nonneg (hB i k) (hx k).le)
    ⟨j, Finset.mem_univ j, mul_pos hj (hx j)⟩

/-- Inverse nonnegativity is exactly the interior strict-witness condition. -/
theorem full_support_iff_inverse_nonneg (K : Matrix ι ι ℝ) :
    FullSupportWitnesses K ↔ IsUnit K ∧ ∀ i j, 0 ≤ K⁻¹ i j := by
  refine ⟨inverse_nonneg_of_full_support, ?_⟩
  rintro ⟨hu,hB⟩
  have det := K.isUnit_iff_isUnit_det.mp hu
  constructor
  · refine ⟨K⁻¹ *ᵥ (fun _ => 1), fun i => (inverse_mulVec_pos hu hB _ (fun _ => zero_lt_one) i).le, ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv K det, Matrix.one_mulVec]
    exact fun _ => zero_lt_one
  · intro x hx i
    have pos := inverse_mulVec_pos hu hB _ hx.2 i
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul K det] using pos

/-- Deleting the same index in the row and column sets gives a principal child. -/
abbrev puncture (K : Matrix ι ι ℝ) (v : ι) : Matrix {i // i ≠ v} {i // i ≠ v} ℝ :=
  K.submatrix Subtype.val Subtype.val

/-- Ruling out strict witnesses on each one-vertex deletion suffices. -/
theorem inverse_nonneg_of_punctures {K : Matrix ι ι ℝ}
    (hex : ∃ w, StrictWitness K w)
    (hdel : ∀ v, ¬ ∃ w, StrictWitness (puncture K v) w) :
    IsUnit K ∧ ∀ i j, 0 ≤ K⁻¹ i j := by
  apply inverse_nonneg_of_full_support
  refine ⟨hex, ?_⟩
  intro x hx v
  by_contra! hv
  have hz : x v = 0 := le_antisymm hv (hx.1 v)
  apply hdel v
  refine ⟨fun i => x i.val, fun i => hx.1 i.val, ?_⟩
  intro i
  have h := hx.2 i.val
  change 0 < ∑ j, K i.val j * x j at h
  rw [Fintype.sum_eq_add_sum_subtype_ne _ v, hz, mul_zero, zero_add] at h
  exact h

/-- Two distinct rows of an inverse-nonnegative matrix are incomparable. -/
theorem not_row_le {K : Matrix ι ι ℝ} (hu : IsUnit K) (hB : ∀ i j, 0 ≤ K⁻¹ i j)
    {i j : ι} (hij : i ≠ j) : ¬ ∀ k, K i k ≤ K j k := by
  intro h
  have hs : (K * K⁻¹) i i ≤ (K * K⁻¹) j i :=
    Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (h k) (hB k i)
  norm_num [K.mul_nonsing_inv (K.isUnit_iff_isUnit_det.mp hu), Matrix.one_apply, hij.symm] at hs

/-- Two distinct columns of an inverse-nonnegative matrix are incomparable. -/
theorem not_col_le {K : Matrix ι ι ℝ} (hu : IsUnit K) (hB : ∀ i j, 0 ≤ K⁻¹ i j)
    {i j : ι} (hij : i ≠ j) : ¬ ∀ k, K k i ≤ K k j := by
  intro h
  have hs : (K⁻¹ * K) i i ≤ (K⁻¹ * K) i j :=
    Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h k) (hB i k)
  norm_num [K.nonsing_inv_mul (K.isUnit_iff_isUnit_det.mp hu), Matrix.one_apply, hij] at hs

/-- Subtracting `c` at row `u`, column `v` preserves a strict witness
exactly below the single-entry deletion threshold. -/
theorem strictWitness_sub_single_iff {K : Matrix ι ι ℝ} (hu : IsUnit K)
    (hB : ∀ i j, 0 ≤ K⁻¹ i j) (u v : ι) {c : ℝ} (hc : 0 ≤ c) :
    (∃ x, StrictWitness (K - Matrix.single u v c) x) ↔ c * K⁻¹ v u < 1 := by
  have hd := K.isUnit_iff_isUnit_det.mp hu
  have hcol : K *ᵥ K⁻¹.col u = Pi.single u 1 := by
    change (K * K⁻¹).col u = _
    rw [K.mul_nonsing_inv hd]
    ext i
    simp [Matrix.one_apply, Pi.single_apply, eq_comm, Matrix.col_apply]
  constructor
  · rintro ⟨x, hx⟩
    let y := (K - Matrix.single u v c) *ᵥ x
    have hy := inverse_mulVec_pos hu hB y hx.2 v
    have hsplit : K *ᵥ x = y + (c * x v) • Pi.single u (1 : ℝ) := by
      simp [y, Matrix.sub_mulVec, Matrix.single_mulVec_eq]
    have heq := congrArg (fun z => (K⁻¹ *ᵥ z) v) hsplit
    change (K⁻¹ *ᵥ (K *ᵥ x)) v = (K⁻¹ *ᵥ (y + (c * x v) • Pi.single u 1)) v at heq
    rw [Matrix.mulVec_mulVec, K.nonsing_inv_mul hd, Matrix.one_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_single_one] at heq
    change x v = (K⁻¹ *ᵥ y) v + (c * x v) * K⁻¹ v u at heq
    by_contra! hbad
    have hle := mul_le_mul_of_nonneg_right hbad (hx.1 v)
    nlinarith only [heq, hy, hle]
  · intro hlt
    let b := K⁻¹ *ᵥ (fun _ => (1 : ℝ))
    have hb (i : ι) : 0 ≤ b i := (inverse_mulVec_pos hu hB _ (fun _ => zero_lt_one) i).le
    have hKb : K *ᵥ b = fun _ => (1 : ℝ) := by
      rw [show b = K⁻¹ *ᵥ (fun _ => (1 : ℝ)) by rfl, Matrix.mulVec_mulVec,
        K.mul_nonsing_inv hd, Matrix.one_mulVec]
    let t := c * b v / (1 - c * K⁻¹ v u)
    have hden : 0 < 1 - c * K⁻¹ v u := sub_pos.mpr hlt
    have ht : 0 ≤ t := div_nonneg (mul_nonneg hc (hb v)) hden.le
    let x := b + t • K⁻¹.col u
    have hcost : c * x v = t := by
      change c * (b v + t * K⁻¹ v u) = t
      have heq : t * (1 - c * K⁻¹ v u) = c * b v := div_mul_cancel₀ _ hden.ne'
      nlinarith only [heq]
    have hrows : (K - Matrix.single u v c) *ᵥ x = fun _ => (1 : ℝ) := by
      rw [Matrix.sub_mulVec, Matrix.single_mulVec_eq, hcost,
        show x = b + t • K⁻¹.col u by rfl, Matrix.mulVec_add, Matrix.mulVec_smul,
        hKb, hcol, add_sub_cancel_right]
    exact ⟨x, fun i => add_nonneg (hb i) (mul_nonneg ht (hB i u)),
      fun i => (congrFun hrows i).symm ▸ zero_lt_one⟩

/-- If removing this arc destroys every strict witness, its reverse inverse
entry satisfies `1 ≤ c * K⁻¹ v u`. -/
theorem arc_deletion_bound {K : Matrix ι ι ℝ} (hu : IsUnit K)
    (hB : ∀ i j, 0 ≤ K⁻¹ i j) (u v : ι) {c : ℝ} (hc : 0 ≤ c)
    (hdel : ¬ ∃ x, StrictWitness (K - Matrix.single u v c) x) : 1 ≤ c * K⁻¹ v u := by
  exact le_of_not_gt (fun hlt => hdel ((strictWitness_sub_single_iff hu hB u v hc).mpr hlt))

/-- info: 'LeanCH.InverseSignCritical.nonneg_of_mulVec_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonneg_of_mulVec_nonneg
/-- info: 'LeanCH.InverseSignCritical.inverse_nonneg_of_full_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inverse_nonneg_of_full_support
/-- info: 'LeanCH.InverseSignCritical.full_support_iff_inverse_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms full_support_iff_inverse_nonneg
/-- info: 'LeanCH.InverseSignCritical.inverse_nonneg_of_punctures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inverse_nonneg_of_punctures
/-- info: 'LeanCH.InverseSignCritical.not_row_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_row_le
/-- info: 'LeanCH.InverseSignCritical.not_col_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_col_le
/-- info: 'LeanCH.InverseSignCritical.strictWitness_sub_single_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms strictWitness_sub_single_iff
/-- info: 'LeanCH.InverseSignCritical.arc_deletion_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms arc_deletion_bound

end LeanCH.InverseSignCritical
