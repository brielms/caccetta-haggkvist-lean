import checkpoints.direct_capstone.DirectCH.ArcCoupling

/-! # A square-root comparison between a matrix and twice itself minus its transpose -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {K : I → I → ℝ}

/-- The value at a zero column price comes from testing that column with zero. -/
def cost (a b : ℝ) : ℝ := if b = 0 then -(2 * a) else (a - b)^2 / b

theorem cost_eq (a b : ℝ) :
    2 * a - b + cost a b = a^2 / b := by
  unfold cost
  split_ifs with h
  · rw [h,div_zero]; ring
  field_simp
  ring

def drift (K : I → I → ℝ) (i : I) := ∑ j, (2 * K i j - K j i)

def energy (K : I → I → ℝ) (a : I → ℝ) :=
  ∑ i, ∑ j, K i j * cost (a i) (a j)

theorem comparison (K : I → I → ℝ) (a : I → ℝ) :
    (∑ i, a i * drift K i) + energy K a =
      ∑ j, (∑ i, a i ^ 2 * K i j) / a j := by
  have flip : (∑ i, ∑ j, a i * K j i) = ∑ i, ∑ j, a j * K i j := sum_comm
  simp only [drift, mul_sum, mul_sub, sum_sub_distrib]
  rw [flip, ← sum_sub_distrib, energy, ← sum_add_distrib]
  simp only [sum_div]
  rw [sum_comm (f := fun j i => a i ^ 2 * K i j / a j)]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  linear_combination K i j * cost_eq (a i) (a j)

structure Dual (K : I → I → ℝ) (a : I → ℝ) : Prop where
  nn : ∀ i, 0 ≤ a i
  unit : ∑ i, a i ^ 2 = 1
  bound : ∀ j, ∑ i, a i ^ 2 * K i j ≤ 0

theorem dual_exists [Nonempty I]
    (test : ∀ x : I → ℝ, (∀ i, 0 ≤ x i) → ∃ i, (∑ j, K i j * x j) ≤ 0) :
    ∃ a, Dual K a := by
  have e := (Endpoint.minimax (fun i j => -K i j)).mp (by
    intro x hx
    obtain ⟨i,h⟩ := test x hx
    exact ⟨i,by simpa only [neg_mul,sum_neg_distrib,neg_nonneg] using h⟩)
  obtain ⟨p,nn,tot,le⟩ := e
  refine ⟨fun i => Real.sqrt (p i), fun i => Real.sqrt_nonneg _, ?_, ?_⟩
  · simpa only [Real.sq_sqrt (nn _)] using tot
  intro j
  simpa only [Real.sq_sqrt (nn _),mul_neg,sum_neg_distrib,neg_nonneg] using le j

variable {a : I → ℝ}

theorem Dual.loss (dual : Dual K a) :
    (∑ i, a i * drift K i) + energy K a ≤ 0 := by
  rw [comparison]
  exact sum_nonpos fun j _ => div_nonpos_of_nonpos_of_nonneg (dual.bound j) (dual.nn j)

theorem Dual.low (dual : Dual K a) (paid : 0 ≤ energy K a) :
    ∃ i, drift K i ≤ 0 := by
  by_contra! h
  obtain ⟨i,hi,ne⟩ := exists_ne_zero_of_sum_ne_zero
    (show (∑ i, a i ^ 2) ≠ 0 by rw [dual.unit]; norm_num)
  have pos : 0 < a i := (dual.nn i).lt_of_ne (by
    intro z; exact ne (by rw [← z]; norm_num))
  have u : 0 < ∑ i, a i * drift K i :=
    sum_pos' (fun j _ => mul_nonneg (dual.nn j) (h j).le) ⟨i,hi,mul_pos pos (h i)⟩
  exact dual.loss.not_gt (add_pos_of_pos_of_nonneg u paid)

theorem Dual.metzler (dual : Dual K a) (good : ∀ i j, i ≠ j → 0 ≤ K i j) :
    0 ≤ energy K a := by
  refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
  by_cases eq : i = j
  · subst j
    by_cases z : a i = 0 <;> simp [cost,z]
  have k := good i j eq
  unfold cost
  split_ifs with z
  · have le : a i ^ 2 * K i j ≤ 0 := by
      refine le_trans ?_ (dual.bound j)
      refine single_le_sum (f := fun t => a t ^ 2 * K t j) ?_ (mem_univ i)
      intro t _
      by_cases tj : t = j
      · simp [tj,z]
      exact mul_nonneg (sq_nonneg _) (good _ _ tj)
    by_cases zi : a i = 0
    · simp [zi]
    have zero : K i j = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right le (sq_pos_of_ne_zero zi)) k
    rw [zero,zero_mul]
  exact mul_nonneg k (div_nonneg (sq_nonneg _) (dual.nn j))

theorem metzler_row [Nonempty I]
    (test : ∀ x : I → ℝ, (∀ i, 0 ≤ x i) → ∃ i, (∑ j, K i j * x j) ≤ 0)
    (good : ∀ i j, i ≠ j → 0 ≤ K i j) :
    ∃ i, drift K i ≤ 0 := by
  obtain ⟨a,d⟩ := dual_exists test
  exact d.low (d.metzler good)

end
end LeanCH.DirectCapstone.SquareLift
