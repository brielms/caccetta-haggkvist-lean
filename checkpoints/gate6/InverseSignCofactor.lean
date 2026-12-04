import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! # Cofactors of the weighted Caccetta–Häggkvist sign matrix

For `K = I + q A - J`, reduction modulo `q` forgets `A`.  The full
adjugate of `I - J` determines every cofactor residue.  In particular,
a nonnegative inverse of `K` is strictly positive away from its diagonal.
-/

namespace LeanCH.InverseSignCofactor

open Matrix
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The all-ones matrix. -/
def allOnes (ι : Type*) : Matrix ι ι ℤ := fun _ _ => 1

/-- The integer matrix `I + q A - J`, with rows indexed by sources. -/
def signMatrix (q : ℕ) (A : Matrix ι ι ℤ) : Matrix ι ι ℤ :=
  1 + (q : ℤ) • A - allOnes ι

/-- Sylvester's determinant identity on the all-ones column and row. -/
theorem det_one_sub_allOnes : (1 - allOnes ι).det = 1 - (Fintype.card ι : ℤ) := by
  let U : Matrix ι Unit ℤ := fun _ _ => 1
  let V : Matrix Unit ι ℤ := fun _ _ => 1
  have h : U * V = allOnes ι := by
    ext i j
    change (∑ _ : Unit, (1 : ℤ) * 1) = 1
    simp
  rw [← h, Matrix.det_one_sub_mul_comm, Matrix.det_unique]
  rw [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply]
  simp [U, V]

/-- The rank-one formula for the adjugate over the integers. -/
theorem adjugate_one_sub_allOnes :
    (1 - allOnes ι).adjugate = (1 - (Fintype.card ι : ℤ)) • (1 : Matrix ι ι ℤ) + allOnes ι := by
  by_cases hn : Fintype.card ι = 1
  · let _ : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hn.le
    rw [Matrix.adjugate_subsingleton, hn]
    ext i j
    obtain rfl := Subsingleton.elim i j
    simp [allOnes]
  let J := allOnes ι
  let d : ℤ := 1 - Fintype.card ι
  let B : Matrix ι ι ℤ := d • 1 + J
  have hJJ : J * J = (Fintype.card ι : ℤ) • J := by
    ext i j
    simp [J, allOnes, Matrix.mul_apply, Matrix.smul_apply]
  have hdJ : d • J = J - (Fintype.card ι : ℤ) • J := by
    rw [show d = 1 - (Fintype.card ι : ℤ) by rfl, sub_smul, one_smul]
  have hBL : B * (1 - J) = d • (1 : Matrix ι ι ℤ) := by
    change (d • (1 : Matrix ι ι ℤ) + J) * (1 - J) = _
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, smul_sub, Matrix.mul_sub,
      Matrix.mul_one, hJJ, hdJ]
    abel
  have hLA : (1 - J) * (1 - J).adjugate = d • (1 : Matrix ι ι ℤ) := by
    rw [Matrix.mul_adjugate, det_one_sub_allOnes]
  have heq := congrArg (fun X : Matrix ι ι ℤ => B * X) hLA
  change B * ((1 - J) * (1 - J).adjugate) = B * (d • 1) at heq
  rw [← Matrix.mul_assoc, hBL, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, Matrix.mul_one] at heq
  have hd : d ≠ 0 := by
    change 1 - (Fintype.card ι : ℤ) ≠ 0
    exact sub_ne_zero.mpr (by exact_mod_cast Ne.symm hn)
  ext i j
  exact mul_left_cancel₀ hd (congrArg (fun X : Matrix ι ι ℤ => X i j) heq)

private theorem mod_signMatrix (q : ℕ) (A : Matrix ι ι ℤ) :
    (Int.castRingHom (ZMod q)).mapMatrix (signMatrix q A) =
    (Int.castRingHom (ZMod q)).mapMatrix (1 - allOnes ι) := by
  ext i j
  change (((1 : Matrix ι ι ℤ) i j + (q : ℤ) * A i j - 1 : ℤ) : ZMod q) =
    (((1 : Matrix ι ι ℤ) i j - 1 : ℤ) : ZMod q)
  simp

/-- The determinant reduces to `1-n` modulo `q` at every order. -/
theorem determinant_mod (q : ℕ) (A : Matrix ι ι ℤ) :
    ((signMatrix q A).det : ZMod q) = 1 - Fintype.card ι := by
  have h := congrArg Matrix.det (mod_signMatrix q A)
  rw [← RingHom.map_det, ← RingHom.map_det, det_one_sub_allOnes] at h
  simpa using h

/-- All cofactors reduce to the entries of `(1-n)I + J` modulo `q`. -/
theorem adjugate_mod (q : ℕ) (A : Matrix ι ι ℤ) (i j : ι) :
    ((signMatrix q A).adjugate i j : ZMod q) =
      (((1 - (Fintype.card ι : ℤ)) • (1 : Matrix ι ι ℤ) + allOnes ι) i j : ZMod q) := by
  have hm := congrArg Matrix.adjugate (mod_signMatrix q A)
  rw [← RingHom.map_adjugate, ← RingHom.map_adjugate, adjugate_one_sub_allOnes] at hm
  exact congrArg (fun X : Matrix ι ι (ZMod q) => X i j) hm

/-- Every off-diagonal adjugate entry equals one modulo `q`. -/
theorem adjugate_offDiag_mod (q : ℕ) (A : Matrix ι ι ℤ) {i j : ι} (hij : i ≠ j) :
    ((signMatrix q A).adjugate i j : ZMod q) = 1 := by
  have h := adjugate_mod q A i j
  change _ = (((1 - (Fintype.card ι : ℤ)) * (1 : Matrix ι ι ℤ) i j + 1 : ℤ) : ZMod q) at h
  simpa only [Matrix.one_apply, ite_eq_right hij, mul_zero, zero_add, Int.cast_one] using h

/-- Every diagonal cofactor reduces to `2-n` modulo `q`. -/
theorem adjugate_diag_mod (q : ℕ) (A : Matrix ι ι ℤ) (i : ι) :
    ((signMatrix q A).adjugate i i : ZMod q) = 2 - Fintype.card ι := by
  have h := adjugate_mod q A i i
  change _ = (((1 - (Fintype.card ι : ℤ)) * (1 : Matrix ι ι ℤ) i i + 1 : ℤ) : ZMod q) at h
  rw [h, Matrix.one_apply_eq, mul_one, Int.cast_add, Int.cast_sub, Int.cast_one, Int.cast_natCast]
  ring

/-- The matrix inequality is the weighted CH row payoff, without normalization. -/
theorem signMatrix_mulVec (q : ℕ) (A : Matrix ι ι ℤ) (w : ι → ℝ) (i : ι) :
    ((Int.castRingHom ℝ).mapMatrix (signMatrix q A) *ᵥ w) i =
      w i + q * (∑ j, (A i j : ℝ) * w j) - ∑ j, w j := by
  have entry (j : ι) : (Int.castRingHom ℝ).mapMatrix (signMatrix q A) i j =
      (1 : Matrix ι ι ℝ) i j + q * (A i j : ℝ) - 1 := by
    change (((1 : Matrix ι ι ℤ) i j + (q : ℤ) * A i j - 1 : ℤ) : ℝ) = _
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  change (∑ j, (Int.castRingHom ℝ).mapMatrix (signMatrix q A) i j * w j) = _
  simp_rw [entry, sub_mul, add_mul, one_mul, mul_assoc]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  change ((1 : Matrix ι ι ℝ) *ᵥ w) i + _ - _ = _
  rw [Matrix.one_mulVec]

/-- Over the reals, a nonnegative inverse is strictly positive off the diagonal. -/
theorem inverse_offDiag_pos (q : ℕ) (hq : 1 < q) (A : Matrix ι ι ℤ)
    (hu : IsUnit ((Int.castRingHom ℝ).mapMatrix (signMatrix q A)))
    (hB : ∀ i j, 0 ≤ ((Int.castRingHom ℝ).mapMatrix (signMatrix q A))⁻¹ i j)
    {i j : ι} (hij : i ≠ j) : 0 < ((Int.castRingHom ℝ).mapMatrix (signMatrix q A))⁻¹ i j := by
  let K := signMatrix q A
  let f := Int.castRingHom ℝ
  have hzn : K.adjugate i j ≠ 0 := by
    intro hz
    have h := adjugate_offDiag_mod q A hij
    change (K.adjugate i j : ZMod q) = 1 at h
    rw [hz, Int.cast_zero] at h
    let _ : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr (by omega)
    exact zero_ne_one h
  have hreal : (f.mapMatrix K).adjugate i j ≠ 0 := by
    rw [← f.map_adjugate]
    change (K.adjugate i j : ℝ) ≠ 0
    exact_mod_cast hzn
  apply lt_of_le_of_ne (hB i j)
  symm
  rw [Matrix.inv_def]
  change Ring.inverse (f.mapMatrix K).det * (f.mapMatrix K).adjugate i j ≠ 0
  exact mul_ne_zero (Ring.isUnit_iff_inverse_ne_zero.mp ((f.mapMatrix K).isUnit_iff_isUnit_det.mp hu)) hreal

/-- info: 'LeanCH.InverseSignCofactor.det_one_sub_allOnes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms det_one_sub_allOnes
/-- info: 'LeanCH.InverseSignCofactor.adjugate_one_sub_allOnes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms adjugate_one_sub_allOnes
/-- info: 'LeanCH.InverseSignCofactor.adjugate_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms adjugate_mod
/-- info: 'LeanCH.InverseSignCofactor.adjugate_offDiag_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms adjugate_offDiag_mod
/-- info: 'LeanCH.InverseSignCofactor.inverse_offDiag_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inverse_offDiag_pos
/-- info: 'LeanCH.InverseSignCofactor.determinant_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms determinant_mod
/-- info: 'LeanCH.InverseSignCofactor.adjugate_diag_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms adjugate_diag_mod
/-- info: 'LeanCH.InverseSignCofactor.signMatrix_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signMatrix_mulVec

end LeanCH.InverseSignCofactor
