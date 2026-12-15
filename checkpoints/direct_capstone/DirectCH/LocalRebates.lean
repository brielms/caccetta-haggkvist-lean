import checkpoints.direct_capstone.DirectCH.DiscountBill
import checkpoints.direct_capstone.DirectCH.GapOpposite
import checkpoints.direct_capstone.DirectCH.PathLocal

/-! # A lower bound on the total of any feasible fractional discounts -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

open PathPrune
namespace CycleDiscount

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
  {w x b : V → ℝ} {r : ℕ} {H : Finset V}

/-- A discount x at a vertex applies to every incoming arc. The allowance
is charged only once per row, for its worst subset. -/
def Fits (D : V → V → Prop) [DecidableRel D] (w x b : V → ℝ) : Prop :=
  ∀ i, ∀ T ⊆ outN D i, (∑ j ∈ T, (w j - x j)) ≤ (∑ k ∈ reached D i T, w k) + b i

def score (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (i : V) :=
  w i + 3 * outLoad D w i - ∑ j, w j

def spare (D : V → V → Prop) [DecidableRel D] (w x b : V → ℝ) (i : V) :=
  nonEdgeLoad D w i + b i - (outLoad D w i - outLoad D x i)

private lemma holes_sum (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (i : V) :
    (∑ j ∈ SeymourCuts.holes D i, w j) = nonEdgeLoad D w i := by
  simp [SeymourCuts.holes,nonEdgeLoad,sum_filter,ne_comm]

theorem Fits.nonneg (F : Fits D w x b) (nw : ∀ j, 0 ≤ w j) (i : V) :
    0 ≤ spare D w x b i := by
  have sub : reached D i (outN D i) ⊆ SeymourCuts.holes D i := by
    intro j hj
    obtain ⟨ne,a,c⟩ := mem_gaps.mp (reach_mem.mp hj).1
    exact mem_filter.mpr ⟨mem_univ _,ne.symm,a,c⟩
  have le := sum_le_sum_of_subset_of_nonneg sub (f := w) (fun j _ _ => nw j)
  have c := F i _ (Subset.refl _)
  rw [sum_sub_distrib] at c
  rw [holes_sum] at le
  unfold spare outLoad
  linarith only [le,c]

private lemma slope (hf : IsQFree D 3) (w x b : V → ℝ) (i : V) :
    inLoad D w i - nonEdgeLoad D w i =
      2 * outLoad D x i - score D w i + 2 * b i - 2 * spare D w x b i := by
  have a := SeymourCuts.mass hf w i
  rw [holes_sum] at a
  unfold spare score inLoad outLoad
  linarith only [a]

/-- The full-row slack has a favorable sign. Keep it even when a
proper subset is the unique tight constraint in that row. -/
theorem Fits.weighted (F : Fits D w x b) (hf : IsQFree D 3)
    (nw : ∀ j, 0 ≤ w j) (cap : ∀ j, x j ≤ w j) :
    (∑ i, ((w i + x i) * score D w i - (w i + 2 * x i) * b i +
      2 * x i * spare D w x b i + x i ^ 2)) +
      pairMass x (gaps D) / 2 ≤ (∑ j, x j) ^ 2 := by
  have a := mixed_gaps hf nw (v := w - x) (b := b)
    (fun j => sub_nonneg.mpr (cap j)) F
  have sub : crossMass w (w - x) (arrows D) =
      pairMass w (arrows D) - crossMass w x (arrows D) := by
    simp only [crossMass,pairMass,Pi.sub_apply,mul_sub,sum_sub_distrib]
  have subE : pairMass (w - x) (gaps D) = pairMass w (gaps D) -
      crossMass w x (gaps D) - crossMass x w (gaps D) + pairMass x (gaps D) := by
    unfold crossMass pairMass
    rw [← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by simp only [Pi.sub_apply]; ring
  have flip : crossMass w x (gaps D) = crossMass x w (gaps D) := by
    rw [← Cost.sum_chargeAt, ← Cost.sum_chargeAt, Cost.flip_chargeAt]
  have lin : Concessions.linear D w w x = 2 * pairMass x (arrows D) -
      (∑ i, (x i * score D w i - 2 * x i * b i + 2 * x i * spare D w x b i)) := by
    rw [Concessions.linear_sum,arc_rows,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [slope hf w x b]
    unfold outLoad
    ring
  have ex : pairMass w (arrows D) - pairMass w (gaps D) =
      ∑ i, w i * score D w i := excess hf w
  unfold Concessions.linear at lin
  rw [sub,subE] at a
  simp only [add_mul,sum_add_distrib,sum_sub_distrib] at lin ⊢
  unfold budget at a
  linarith only [a,lin,ex,flip,Cost.pair_square hf x]

end CycleDiscount

end
end LeanCH.DirectCapstone.SquareLift
