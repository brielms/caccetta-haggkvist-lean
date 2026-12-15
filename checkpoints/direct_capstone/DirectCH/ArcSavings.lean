import checkpoints.direct_capstone.DirectCH.Q3ArcHeadClosure

/-! # Removing normalization from the arc comparison -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.ArcSavings
open Finset
open scoped Classical
noncomputable section

open Q3ArcHeadClosure

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w γ : V → ℝ} {h : V → V → ℝ}


def diff (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (j : V) :=
  (∑ i ∈ inN D j, w i) - ∑ k ∈ outN D j, w k

def toll (D : V → V → Prop) [DecidableRel D] (h : V → V → ℝ) (i j : V) (t : ℝ) :=
  max 0 (t - h i j) * arcUpper D h i j + max 0 (h i j - t) * (-arcLower D h i j)

def cost (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (h : V → V → ℝ) (j : V) (t : ℝ) :=
  (∑ i ∈ inN D j, w i * toll D h i j t) - 2 * t * diff D w j - t

def Rates (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (h : V → V → ℝ) : Prop :=
  ∀ i, RowRates (fun S => ∑ y ∈ reachGap D i S, w y) w (outN D i) (h i)

theorem regroup (D : V → V → Prop) [DecidableRel D] (w γ : V → ℝ) (h : V → V → ℝ) :
    (∑ j, w j * cost D w h j (γ j)) =
      (∑ i, w i * ∑ j ∈ outN D i, w j * toll D h i j (γ j)) -
      2 * (∑ j, w j * γ j * diff D w j) - ∑ j, w j * γ j := by
  simp only [cost,mul_sub,sum_sub_distrib]
  congr 1
  congr 1
  · simp only [inN,outN,sum_filter,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split <;> ring
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- The lower bound keeps the mass of every choice, so the prices
at different heads no longer need to balance each other. -/
theorem core_bound [Nonempty V] (C : ShiftCore D w) (R : Rates D w h)
    (nn : ∀ j, 0 ≤ γ j) :
    (∑ i, w i) ≤ ∑ j, w j * cost D w h j (γ j) := by
  rw [regroup,le_sub_iff_add_le,le_sub_iff_add_le]
  exact pure_arc_bound C R nn

def knots (D : V → V → Prop) [DecidableRel D] (h : V → V → ℝ) (j : V) :=
  insert 0 ((inN D j).image (fun i => h i j))

omit [DecidableEq V] in
theorem origin (D : V → V → Prop) [DecidableRel D] (h : V → V → ℝ) (j : V) :
    0 ∈ knots D h j := mem_insert_self ..

def best (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (h : V → V → ℝ) (j : V) :=
  (knots D h j).inf' ⟨0,origin D h j⟩ (cost D w h j)

theorem best_le {j : V} {t : ℝ} (mem : t ∈ knots D h j) :
    best D w h j ≤ cost D w h j t :=
  inf'_le _ mem

theorem core_best [Nonempty V] (C : ShiftCore D w) (R : Rates D w h) :
    (∑ i, w i) ≤ ∑ j, w j * best D w h j := by
  have pick (j : V) : ∃ t, t ∈ knots D h j ∧ best D w h j = cost D w h j t :=
    exists_mem_eq_inf' (s := knots D h j) ⟨0,origin D h j⟩ (cost D w h j)
  choose a mem eq using pick
  have nn (j) : 0 ≤ a j := by
    rcases mem_insert.mp (mem j) with z|s
    · exact z.ge
    obtain ⟨i,_,e⟩ := mem_image.mp s
    exact (R i).nn j |>.trans_eq e
  simp_rw [eq]
  exact core_bound C R nn

end
end LeanCH.DirectCapstone.ArcSavings
