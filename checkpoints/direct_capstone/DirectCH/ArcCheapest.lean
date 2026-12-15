import checkpoints.direct_capstone.DirectCH.ArcSavings

/-! # A two-choice test at each head using only the negative part of the reserve -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.ArcSavings
open Finset
open scoped Classical
noncomputable section

open Q3ArcHeadClosure

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w γ : V → ℝ} {h : V → V → ℝ}


def leastRate (D : V → V → Prop) [DecidableRel D] (h : V → V → ℝ) (j : V) :=
  if ne : (inN D j).Nonempty then (inN D j).inf' ne (fun i => h i j) else 0

def need (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (h : V → V → ℝ) (j : V) :=
  ∑ i ∈ inN D j, w i * (-arcLower D h i j)

def initial (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (h : V → V → ℝ) (j : V) :=
  ∑ i ∈ inN D j, w i * h i j * (-arcLower D h i j)

def saving (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (h : V → V → ℝ) (j : V) :=
  leastRate D h j * max 0 (2 * diff D w j + 1 + need D w h j)

private lemma first_segment {j : V} {t : ℝ} (small : ∀ i ∈ inN D j, t ≤ h i j) :
    cost D w h j t = initial D w h j - t * (2 * diff D w j + 1 + need D w h j) := by
  have row (i) (hi : i ∈ inN D j) :
      w i * toll D h i j t = w i * h i j * (-arcLower D h i j) -
        t * (w i * (-arcLower D h i j)) := by
    rw [toll,max_eq_left (sub_nonpos.mpr (small i hi)),max_eq_right (sub_nonneg.mpr (small i hi))]
    ring
  rw [cost,sum_congr rfl row,sum_sub_distrib,← mul_sum,initial,need]
  ring

/-- The better of zero and the first incoming rate already pays this much. -/
theorem cheapest (R : Rates D w h) (j : V) :
    best D w h j ≤ initial D w h j - saving D w h j := by
  unfold saving
  rcases le_total (2 * diff D w j + 1 + need D w h j) 0 with neg|pos
  · rw [max_eq_left neg,mul_zero]
    apply (best_le (origin D h j)).trans_eq
    rw [first_segment (fun i _ => (R i).nn j),zero_mul]
  have mem : leastRate D h j ∈ knots D h j := by
    unfold leastRate
    split_ifs with ne
    · obtain ⟨i,hi,eq⟩ := exists_mem_eq_inf' ne (fun i => h i j)
      exact mem_insert_of_mem (mem_image.mpr ⟨i,hi,eq.symm⟩)
    exact origin D h j
  rw [max_eq_right pos]
  apply (best_le mem).trans_eq
  apply first_segment
  intro i hi
  rw [leastRate,dite_eq_left ⟨i,hi⟩]
  exact inf'_le _ hi

theorem core_shortfall [Nonempty V] (C : ShiftCore D w) (R : Rates D w h) :
    (∑ j, w j) + ∑ j, w j * saving D w h j ≤ ∑ j, w j * initial D w h j := by
  have h := (core_best C R).trans (sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (cheapest R j) (C.hw_pos j).le)
  simp only [mul_sub,sum_sub_distrib] at h
  exact le_sub_iff_add_le.mp h

end
end LeanCH.DirectCapstone.ArcSavings
