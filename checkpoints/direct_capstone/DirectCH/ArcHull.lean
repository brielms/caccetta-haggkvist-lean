import checkpoints.direct_capstone.DirectCH.ArcCoupling

/-! # Exact nonnegative inversion from a boundary condition on a rectangular score table -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

namespace Table
variable {I X : Type} [Fintype I] [Fintype X]

def eval (C : I → X → ℝ) (y : X → ℝ) (e : I) := ∑ x, C e x * y x

def Boundary (C : I → X → ℝ) : Prop :=
  ∀ y : X → ℝ, (∀ x, 0 ≤ y x) → (∃ x, y x = 0) → ∃ e, eval C y e ≤ 0

def Frame (C : I → X → ℝ) (R : I → X → ℝ) : Prop :=
  (∀ e i, 0 ≤ R e i) ∧ ∀ x i, (∑ e, C e x * R e i) = if x = i then 1 else 0

variable {C : I → X → ℝ} {w : X → ℝ}

omit [Fintype I] in
/-- Moving a signed vector to its first zero suffices for every target
coordinate at once. No separation constant is needed. -/
lemma tangent (bd : Boundary C) (pos : ∀ x, 0 < w x) (pay : ∀ e, 0 < eval C w e)
    (i : X) (y : X → ℝ) : ∃ e, eval C y e / eval C w e ≤ y i / w i := by
  obtain ⟨j,_,minj⟩ := exists_min_image univ (fun x => y x / w x) ⟨i,mem_univ i⟩
  let t := y j / w j
  have low (x) : t * w x ≤ y x := (le_div_iff₀ (pos x)).mp (minj x (mem_univ _))
  obtain ⟨e,he⟩ := bd (fun x => y x - t * w x)
    (fun x => sub_nonneg.mpr (low x)) ⟨j, sub_eq_zero.mpr (div_mul_cancel₀ (y j) (pos j).ne').symm⟩
  refine ⟨e, le_trans ((div_le_iff₀ (pay e)).mpr ?_) (minj i (mem_univ _))⟩
  simp only [eval,mul_sub,mul_left_comm (C e _) t,sum_sub_distrib, ← mul_sum,sub_nonpos] at he
  exact he

theorem inverse [Nonempty I] [Nonempty X]
    (bd : Boundary C) (pos : ∀ x, 0 < w x) (pay : ∀ e, 0 < eval C w e) :
    ∃ R, Frame C R := by
  have one (i : X) : ∃ r : I → ℝ, (∀ e, 0 ≤ r e) ∧
      ∀ x, ∑ e, C e x * r e = if x = i then 1 else 0 := by
    let M (e : I) (x : X) :=
      (if x = i then 1 else 0) / w i - C e x / eval C w e
    have test (y : X → ℝ) (_ : ∀ x, 0 ≤ y x) : ∃ e, 0 ≤ ∑ x, M e x * y x := by
      obtain ⟨e,h⟩ := tangent bd pos pay i y
      refine ⟨e,?_⟩
      simpa [M,sub_mul,div_mul_eq_mul_div,ite_mul,sum_sub_distrib,
        ← sum_div, sub_nonneg,eval] using h
    obtain ⟨p,nn,unit,hp⟩ := (Endpoint.minimax M).mp test
    let r (e : I) := p e * w i / eval C w e
    let z (x : X) := (if x = i then 1 else 0) - ∑ e, C e x * r e
    have nz (x) : 0 ≤ z x := by
      have eq : z x = (∑ e, p e * M e x) * w i := by
        have h : (if x = i then (1:ℝ) else 0) = ∑ e, p e * (if x = i then 1 else 0) := by
          rw [← sum_mul,unit,one_mul]
        unfold z
        rw [h,← sum_sub_distrib,sum_mul]
        refine sum_congr rfl fun e _ => ?_
        unfold M r
        have := (pos i).ne'
        have := (pay e).ne'
        field_simp
      rw [eq]
      exact mul_nonneg (hp x) (pos i).le
    have total : (∑ x, z x * w x) = 0 := by
      have s : (∑ x, (∑ e, C e x * r e) * w x) = w i := by
        simp only [sum_mul]
        rw [sum_comm]
        calc
          _ = ∑ e, p e * w i := by
            refine sum_congr rfl fun e _ => ?_
            simp only [mul_right_comm (C e _) (r e), ← sum_mul]
            change eval C w e * (p e * w i / eval C w e) = _
            exact mul_div_cancel₀ _ (pay e).ne'
          _ = _ := by rw [← sum_mul,unit,one_mul]
      simp only [z, sub_mul,sum_sub_distrib, s]
      simp [ite_mul]
    refine ⟨r,fun e => div_nonneg (mul_nonneg (nn e) (pos i).le) (pay e).le,fun x => ?_⟩
    have le : z x * w x ≤ 0 := (single_le_sum (f := fun u => z u * w u)
      (fun u _ => mul_nonneg (nz u) (pos u).le) (mem_univ x)).trans total.le
    have h := le_antisymm (nonpos_of_mul_nonpos_left le (pos x)) (nz x)
    exact (sub_eq_zero.mp h).symm
  choose r nr hr using one
  exact ⟨fun e i => r i e, fun e i => nr i e, fun x i => hr i x⟩

end Table

end
end LeanCH.DirectCapstone.SquareLift
