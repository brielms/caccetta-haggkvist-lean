import checkpoints.direct_capstone.DirectCH.RowSupport

/-! # An exact sparse alternative for a table admitting a nonnegative right inverse -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

namespace Table
variable {I X : Type} [Fintype I] [Fintype X]
  {C : I → X → ℝ} {p : I → ℝ} {z : X → ℝ}

/-- An exact zero law supported on at most one more row than columns. -/
def Neutral (C : I → X → ℝ) : Prop :=
  ∃ (S : Finset I) (r : I → ℝ), S.card ≤ Fintype.card X + 1 ∧
    (∀ i ∈ S, 0 < r i) ∧ (∑ i ∈ S, r i = 1) ∧ ∀ x, ∑ i ∈ S, r i * C i x = 0

/-- An independent set of rows generates its own separating vector.
The normalization fixes the score on these rows at one. -/
structure Basis (C : I → X → ℝ) (S : Finset I) (r : I → ℝ) (w : X → ℝ) : Prop where
  size : S.card ≤ Fintype.card X
  ind : LinearIndependent ℝ (fun i : S => C i)
  pos : ∀ i ∈ S, 0 < r i
  mix : ∀ x, ∑ i ∈ S, r i * C i x = w x
  high : ∀ i, 1 ≤ eval C w i
  tight : ∀ i ∈ S, eval C w i = 1

theorem neutral_of_zero (best : Contact C p z) (zero : energy z = 0) : Neutral C := by
  have vanish (x : X) : z x = 0 := by
    have le := (single_le_sum (f := fun y => (z y)^2) (fun _ _ => sq_nonneg _) (mem_univ x)).trans
      zero.le
    nlinarith
  let A : I → Option X → ℝ := fun i => fun
    | none => 1
    | some x => C i x
  obtain ⟨S,q,_,_,size,pq,eq⟩ := compress A p best.nn
  refine ⟨S,q,by simpa using size,pq,?_,?_⟩
  · simpa [A,blend,best.total] using eq none
  intro x
  exact (eq (some x)).trans ((best.mix x).trans (vanish x))

theorem basis_of_pos (best : Contact C p z) (h : 0 < energy z) :
    ∃ S r, Basis C S r (fun x => z x / energy z) := by
  obtain ⟨S,q,sub,ind,size,pq,eq⟩ := compress C p best.nn
  have sc (i) : eval C (fun x => z x / energy z) i = eval C z i / energy z := by
    simp only [eval,mul_div_assoc, sum_div]
  refine ⟨S,fun i => q i / energy z,size,ind,
    fun i hi => div_pos (pq i hi) h,?_,?_,?_⟩
  · intro x
    simp only [div_mul_eq_mul_div,← sum_div,eq,best.mix]
  · intro i
    rw [sc,one_le_div h]
    exact best.lower i
  intro i hi
  rw [sc,best.active i (mem_filter.mp (sub hi)).2,div_self h.ne']

theorem alternative [Nonempty I] {R : I → X → ℝ} (frame : Frame C R) :
    Neutral C ∨ ∃ S r w, Basis C S r w ∧ ∀ x, 0 < w x := by
  obtain ⟨p,z,best⟩ := closest C
  have en : 0 ≤ energy z := sum_nonneg fun _ _ => sq_nonneg _
  rcases en.eq_or_lt with hz|hp
  · exact .inl (neutral_of_zero best hz.symm)
  obtain ⟨S,r,bas⟩ := basis_of_pos best hp
  exact .inr ⟨S,r,_,bas,frame.strict fun i => lt_of_lt_of_le zero_lt_one (bas.high i)⟩

variable {w : X → ℝ} {S : Finset I} {r : I → ℝ}

omit [Fintype I]

theorem Basis.pair (b : Basis C S r w) (y : X → ℝ) :
    (∑ x, w x * y x) = ∑ e ∈ S, r e * eval C y e := by
  simp only [← b.mix, eval,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem Basis.energy_eq (b : Basis C S r w) : energy w = ∑ i ∈ S, r i := by
  unfold energy
  simp only [sq,b.pair]
  exact sum_congr rfl fun i hi => by rw [b.tight i hi,mul_one]

theorem Basis.nearest (b : Basis C S r w) (y : X → ℝ) (hy : ∀ i, 1 ≤ eval C y i) :
    energy w + energy (fun x => y x - w x) ≤ energy y := by
  have low : energy w ≤ ∑ x, w x * y x := by
    rw [b.energy_eq,b.pair]
    exact sum_le_sum fun i hi => le_mul_of_one_le_right (b.pos i hi).le (hy i)
  have eq : energy (fun x => y x - w x) =
      energy y + energy w - 2 * ∑ x, w x * y x := by
    unfold energy
    simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by ring
  linarith only [eq,low]

theorem Basis.not_neutral (b : Basis C S r w) : ¬Neutral C := by
  rintro ⟨T,q,_,pq,one,zero⟩
  have paid : 1 ≤ ∑ i ∈ T, q i * eval C w i := by
    exact one.ge.trans (sum_le_sum fun i hi => le_mul_of_one_le_right (pq i hi).le (b.high i))
  simp only [eval,mul_sum,← mul_assoc] at paid
  rw [sum_comm] at paid
  simp only [← sum_mul,zero,zero_mul,sum_const_zero] at paid
  norm_num at paid

end Table

end
end LeanCH.DirectCapstone.SquareLift
