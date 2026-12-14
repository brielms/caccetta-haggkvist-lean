import checkpoints.direct_capstone.DirectCH.CH3Capstone

/-! # An obstruction to stationary measures for the four-state arc inequalities -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

open CH3Capstone

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]

/-- The four-state inequalities with coinciding head and tail marginals. -/
def Stationary (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∃ μ : V → V → ℝ, (∀ u v, 0 ≤ μ u v) ∧ (∀ u v, ¬D u v → μ u v = 0) ∧
    0 < (∑ u, ∑ v, μ u v) ∧ (∀ u, ∑ v, μ u v = ∑ v, μ v u) ∧
    ∀ x, 2 * (∑ u ∈ inN D x, ∑ v ∈ inN D x, μ u v) ≤
      (∑ u ∈ outN D x, ∑ v ∈ outN D x, μ u v) +
      (∑ u ∈ nonN D x, ∑ v ∈ outN D x, μ u v)

def bill (D : V → V → Prop) [DecidableRel D] (w : V → ℤ) (u v : V) : ℤ :=
  2 * (∑ x ∈ outN D u ∩ outN D v, w x) -
    ∑ x ∈ inN D v \ (outN D u ∪ {u}), w x

theorem bill_real (D : V → V → Prop) [DecidableRel D] (w : V → ℤ) (u v : V) :
    (bill D w u v : ℝ) = psi2Weight D (fun x => w x) u v := by
  simp [bill,psi2Weight]

private lemma column (hf : IsQFree D 3) (μ : V → V → ℝ) (x : V) :
    (∑ u, ∑ v, (2 * (if x ∈ outN D u ∩ outN D v then μ u v else 0) -
      (if x ∈ inN D v \ (outN D u ∪ {u}) then μ u v else 0))) =
      2 * (∑ u ∈ inN D x, ∑ v ∈ inN D x, μ u v) -
        ((∑ u ∈ outN D x, ∑ v ∈ outN D x, μ u v) +
         (∑ u ∈ nonN D x, ∑ v ∈ outN D x, μ u v)) := by
  simp only [sum_sub_distrib, ← mul_sum]
  congr 1
  · simp only [inN,sum_filter,mem_inter,mem_outN]
    refine congrArg (fun s : ℝ => 2 * s) (sum_congr rfl fun u _ => ?_)
    by_cases hu : D u x <;> simp [hu]
  simp only [outN,nonN,sum_filter,mem_sdiff,mem_union,mem_singleton,mem_inN,mem_filter,mem_univ,
    true_and,← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  by_cases eq : u = x
  · subst u; simp [isQFree_irrefl (by decide) hf]
  by_cases hu : D u x
  · simp [hu,isQFree_asym (by decide) hf hu]
  by_cases xu : D x u <;> simp [eq,Ne.symm eq,hu,xu]

def Pays (D : V → V → Prop) [DecidableRel D] (μ : V → V → ℝ) : Prop :=
  ∀ x, 2 * (∑ u ∈ inN D x, ∑ v ∈ inN D x, μ u v) ≤
      (∑ u ∈ outN D x, ∑ v ∈ outN D x, μ u v) +
      (∑ u ∈ nonN D x, ∑ v ∈ outN D x, μ u v)

theorem Pays.test (hf : IsQFree D 3) {μ : V → V → ℝ} (ok : Pays D μ)
    (W : V → ℝ) (nn : ∀ x, 0 ≤ W x) :
    (∑ u, ∑ v, μ u v * psi2Weight D W u v) ≤ 0 := by
  let f (u v x : V) : ℝ := 2 * (if x ∈ outN D u ∩ outN D v then μ u v else 0) -
    (if x ∈ inN D v \ (outN D u ∪ {u}) then μ u v else 0)
  have cap (x) : (∑ u, ∑ v, f u v x) ≤ 0 := by
    unfold f
    rw [column hf]
    exact sub_nonpos.mpr (ok x)
  have unit (u v) : μ u v * psi2Weight D W u v = ∑ x, W x * f u v x := by
    have expand (s : Finset V) : ∑ x ∈ s, W x = ∑ x, if x ∈ s then W x else 0 := by
      rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    rw [psi2Weight,expand,expand,mul_sub,← mul_assoc,mul_sum,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    unfold f
    split_ifs <;> ring
  suffices (∑ x, W x * (∑ u, ∑ v, f u v x)) ≤ 0 by
    simp_rw [unit]
    have swap (u) : (∑ v, ∑ x, W x * f u v x) = ∑ x, ∑ v, W x * f u v x := sum_comm
    simp_rw [swap]
    rw [sum_comm]
    simp only [← mul_sum]
    exact this
  exact sum_nonpos fun x _ => mul_nonpos_of_nonneg_of_nonpos (nn x) (cap x)

theorem no_stationary (hf : IsQFree D 3) (w h : V → ℤ) (nn : ∀ x, 0 ≤ w x)
    (edge : ∀ u v, D u v → 1 ≤ bill D w u v + h u - h v) : ¬Stationary D := by
  rintro ⟨μ,pos,supp,total,bal,ok⟩
  let W (x : V) : ℝ := w x
  let H (x : V) : ℝ := h x
  have nonpos := Pays.test hf (μ := μ) ok W (fun x => by unfold W; exact_mod_cast nn x)
  have zero : (∑ u, ∑ v, μ u v * H u) = ∑ u, ∑ v, μ u v * H v := by
    rw [sum_comm (f := fun u v => μ u v * H v)]
    simp only [← sum_mul,bal]
  have high : (∑ u, ∑ v, μ u v) ≤
      ∑ u, ∑ v, μ u v * (psi2Weight D W u v + H u - H v) := by
    refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
    by_cases e : D u v
    · apply le_mul_of_one_le_right (pos u v)
      unfold W H
      rw [← bill_real]
      exact_mod_cast edge u v e
    simp [supp u v e]
  simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib] at high
  linarith only [zero,nonpos,total,high]

end
end LeanCH.DirectCapstone.SquareLift
