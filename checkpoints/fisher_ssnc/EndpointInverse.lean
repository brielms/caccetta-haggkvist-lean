import checkpoints.fisher_ssnc.SeymourHomotopy
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace LeanCH.Fisher
open Finset LeanCH.BR.FiniteDual Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The integer matrix underlying the CH endpoint. -/
def qCostIntegral (q : ℕ) (A : I → I → Prop) : Matrix I I ℤ :=
  fun i j => (if i=j then 1 else 0) + (q : ℤ)*(if A j i then 1 else 0)

/-- Integer diagonal-plus-adjacency cost at the CH endpoint, embedded in the reals. -/
def qCostMatrix (q : ℕ) (A : I → I → Prop) : Matrix I I ℝ :=
  (qCostIntegral q A).map (fun z => (z : ℝ))

omit [Fintype I] in
/-- The integral endpoint is the identity modulo its adjacency coefficient. -/
theorem qCostIntegral_mod (q : ℕ) (A : I → I → Prop) :
    (qCostIntegral q A).map (fun z => (z : ZMod q)) = 1 := by
  ext i j
  by_cases h : i=j <;> by_cases k : A j i <;>
    simp [Matrix.map_apply,qCostIntegral,Matrix.one_apply,h,k]

/-- Reduction modulo q sends the integer cost to the identity. This applies on
each induced support, independently of all girth and saturation assumptions. -/
theorem qCostMatrix_det_ne_zero (q : ℕ) (hq : 2 ≤ q) (A : I → I → Prop) :
    (qCostMatrix q A).det ≠ 0 := by
  let : Fact (1 < q) := ⟨hq⟩
  have modq := qCostIntegral_mod q A
  have nz : (qCostIntegral q A).det ≠ 0 := by
    intro h
    have eq := Int.cast_det (R := ZMod q) (qCostIntegral q A)
    rw [h,Int.cast_zero,modq,Matrix.det_one] at eq
    exact zero_ne_one eq
  rw [qCostMatrix,← Int.cast_det]
  exact_mod_cast nz

/-- The row loads of the integer endpoint use the incoming neighborhoods. -/
theorem qCostMatrix_apply (q : ℕ) (A : I → I → Prop) (p : I → ℝ) (i : I) :
    (qCostMatrix q A).mulVec p i = qLoad q A p i := by
  have entry (j : I) : qCostMatrix q A i j = bit (j=i) + (q:ℝ)*bit (A j i) := by
    by_cases h : i=j <;> by_cases k : A j i <;>
      simp [qCostMatrix,qCostIntegral,bit,h,k,eq_comm]
  simp only [Matrix.mulVec,dotProduct,entry,add_mul,sum_add_distrib,mul_assoc,← mul_sum,qLoad]
  congr 1
  · simp [bit,ite_mul]
  · simp [weight,mul_comm]

/-- The column loads use the outgoing neighborhoods. -/
theorem qCostMatrix_col (q : ℕ) (A : I → I → Prop) (p : I → ℝ) (i : I) :
    col (qCostMatrix q A) p i = p i + (q:ℝ)*weight p (A i) := by
  have tr : (qCostMatrix q A).transpose = qCostMatrix q (fun j k => A k j) := by
    ext u v
    simp only [qCostMatrix,qCostIntegral,Matrix.transpose_apply,Matrix.map_apply,eq_comm]
  have h := qCostMatrix_apply q (fun j k => A k j) p i
  rw [← tr] at h
  simpa [col, Matrix.mulVec, dotProduct, mul_comm, qLoad] using h

/-- At the CH endpoint the full-support bad-equalizer test on any induced
subgame is a single linear solve. Its solution must be positive with sum below one. -/
theorem q_bad_equalizer_iff_inverse [Nonempty I] (q : ℕ) (hq : 2 ≤ q) (A : I → I → Prop) :
    let x := (qCostMatrix q A)⁻¹.mulVec (fun _ => 1)
    (∃ p ∈ simplex, (∀ i, 0 < p i) ∧ ∃ v, 1 < v ∧ ∀ i, qLoad q A p i = v) ↔
      (∀ i, 0 < x i) ∧ ∑ i, x i < 1 := by
  let M := qCostMatrix q A
  let x := M⁻¹.mulVec (fun _ => 1)
  have unit : IsUnit M.det := isUnit_iff_ne_zero.mpr (qCostMatrix_det_ne_zero q hq A)
  have solve : M.mulVec x = fun _ => 1 := by
    rw [show M.mulVec x = (M*M⁻¹).mulVec (fun _ => 1) from Matrix.mulVec_mulVec ..,
      M.mul_nonsing_inv unit,Matrix.one_mulVec]
  change _ ↔ (∀ i, 0 < x i) ∧ ∑ i, x i < 1
  constructor
  · rintro ⟨p,hp,positive,v,bad,rows⟩
    have vp : 0 < v := zero_lt_one.trans bad
    have equal : M.mulVec p = M.mulVec (v • x) := by
      rw [Matrix.mulVec_smul,solve]
      funext i
      simpa [M,qCostMatrix_apply] using rows i
    have same := (Matrix.mulVec_injective_iff_isUnit.mpr (M.isUnit_iff_isUnit_det.mpr unit)) equal
    have pos (i : I) : 0 < v*x i := by simpa only [same,Pi.smul_apply,smul_eq_mul] using positive i
    have total := hp.2
    rw [same] at total
    change (∑ i, v*x i) = 1 at total
    rw [← mul_sum] at total
    exact ⟨fun i => pos_of_mul_pos_right (pos i) vp.le,by
      by_contra! h
      linarith only [mul_le_mul_of_nonneg_left h vp.le,total,bad]⟩
  · rintro ⟨pos,low⟩
    let s := ∑ i, x i
    have hs : 0 < s := sum_pos (fun i _ => pos i) univ_nonempty
    let v := s⁻¹
    have vp : 0 < v := inv_pos.mpr hs
    have prod : v*s=1 := inv_mul_cancel₀ hs.ne'
    refine ⟨v • x,⟨fun i => (mul_pos vp (pos i)).le,?_⟩,fun i => mul_pos vp (pos i),
      v,?_,fun i => ?_⟩
    · change (∑ i,v*x i)=1
      rw [← mul_sum]; exact prod
    · exact (one_lt_inv₀ hs).mpr low
    · have eq := congrFun (Matrix.mulVec_smul M v x) i
      simpa [M,solve,qCostMatrix_apply] using eq

end
end LeanCH.Fisher

/-- info: 'LeanCH.Fisher.qCostMatrix_det_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.qCostMatrix_det_ne_zero

/-- info: 'LeanCH.Fisher.q_bad_equalizer_iff_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.q_bad_equalizer_iff_inverse

/-- info: 'LeanCH.Fisher.qCostIntegral_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.qCostIntegral_mod

/-- info: 'LeanCH.Fisher.qCostMatrix_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.qCostMatrix_apply

/-- info: 'LeanCH.Fisher.qCostMatrix_col' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.qCostMatrix_col
