import checkpoints.direct_capstone.DirectCH.DeletionCards

/-! # An exact gluing criterion for any family of rectangle prices -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.DeletionFrame
open Finset UnitLoads
noncomputable section

open scoped Matrix

open Rectify

variable {V : Type} [Fintype V] [DecidableEq V] {Q R : Matrix V V ℝ}
    {D : V → V → Prop} [DecidableRel D] {q : ℕ}

/-- The error in the j-th shifted row at the i-th child price. -/
def errors (D : V → V → Prop) [DecidableRel D] (q : ℕ) (Q : Matrix V V ℝ) :=
  Q * (shiftMat D q)ᵀ

lemma errors_apply (i j : V) : errors D q Q i j = (shiftMat D q *ᵥ Q i) j := by
  rw [errors, Matrix.mul_apply, Matrix.mulVec, dotProduct_comm]
  rfl

lemma errors_pay (a : V → ℝ) :
    a ᵥ* errors D q Q = shiftMat D q *ᵥ (a ᵥ* Q) := by
  rw [errors, ← Matrix.vecMul_vecMul, Matrix.vecMul_transpose]

/-- All child rows pay their unexceptional shifted tests, so
one nonpositive principal determinant gives every rectangle. -/
theorem Cards.of_minor (P : Cards D q Q) (S : Finset V)
    (h : (masked (errors D q Q) S).det ≤ 0) : Pack D q := by
  have off (i j : V) (ne : i ≠ j) : errors D q Q i j ≤ 0 := by
    rw [errors_apply]
    exact P.off i j ne.symm
  obtain ⟨a, nn, total, low⟩ := paid_minor off S h
  apply P.full (P.toPrices.mix nn total)
  rwa [errors_pay] at low

/-- Even a price for just the singleton rows can be replaced by
a mixture of the given deletion prices paying all rectangles. -/
theorem Cards.of_shifted (P : Cards D q Q) {x : V → ℝ}
    (one : ∑ i, x i = 1) (ok : ∀ i, (shiftMat D q *ᵥ x) i ≤ 0) :
    Paid (errors D q Q) ∧ Pack D q := by
  obtain ⟨a, m, k⟩ := P.toPrices.recover one
  have low := k.pay P.off ok
  exact ⟨⟨a, m.nn, m.one, by rw [errors_pay]; exact low⟩, P.full m low⟩

theorem Cards.iff_minor (P : Cards D q Q) :
    Pack D q ↔ ∃ S, (masked (errors D q Q) S).det ≤ 0 := by
  constructor
  · rintro ⟨x, _, one, cap⟩
    apply Paid.minor
    apply (fun h => (P.of_shifted one h).1)
    intro i
    have h := cap {i} (outN D i) (singleton_nonempty _)
      (fun a ha b hb => by rw [mem_singleton.mp ha]; exact mem_outN.mp hb)
    rw [sum_singleton] at h
    rw [shiftMat_load, sub_nonpos]
    exact h
  rintro ⟨S, h⟩
  exact P.of_minor S h

theorem Cards.sign (P : Cards D q Q) (h : ¬Pack D q) :
    0 < Q.det * (shiftMat D q).det := by
  have pos : 0 < (masked (errors D q Q) univ).det :=
    lt_of_not_ge (fun le => h (P.of_minor univ le))
  have eq : masked (errors D q Q) univ = errors D q Q := by
    ext; simp [masked]
  rwa [eq, errors, Matrix.det_mul, Matrix.det_transpose] at pos

theorem Cards.cross (P : Cards D q Q) (L : Cards D q R) (s : Q.det * R.det ≤ 0) :
    Pack D q := by
  by_contra bad
  have pos := mul_pos (P.sign bad) (L.sign bad)
  rw [mul_mul_mul_comm] at pos
  exact pos.not_ge (mul_nonpos_of_nonpos_of_nonneg s (mul_self_nonneg _))

theorem Cards.of_level (P : Cards D q Q) (f : V → ℝ) (b : ℝ)
    (diff : ∃ j, f j ≠ b) (eq : ∀ i, Q i ⬝ᵥ f = b) : Pack D q := by
  obtain ⟨a, m, k⟩ := P.toPrices.singular (P.toPrices.level f b diff eq)
  exact P.full m (k.pay P.off (by simp))

/-- A strict failure on the other orientation forces a positive
determinant product for every family. -/
theorem Cards.forced (P : Cards (revAdj D) q Q) {x : V → ℝ}
    (nn : ∀ i, 0 ≤ x i) (high : ∀ i, (∑ j, x j) < x i + q * ∑ j ∈ outN D i, x j) :
    0 < Q.det * (shiftMat (revAdj D) q).det := by
  apply P.sign
  intro pack
  apply pack.blocks (fun i => {i}) (inN D) (fun i => singleton_nonempty i)
    (fun i a ha b hb => by rw [mem_singleton.mp ha]; exact (show D b i from mem_inN.mp hb))
    x nn
  intro v
  have g : 0 < ∑ i, gain q {v} (outN D v) i * x i := by
    rw [total_gain, sum_singleton, sub_pos]
    exact high v
  simpa only [gain, mem_outN, mem_inN, mem_singleton, eq_comm (a := v), mul_comm (x _)] using g

end
end LeanCH.DirectCapstone.DeletionFrame
