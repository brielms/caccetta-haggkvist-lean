import checkpoints.direct_capstone.DirectCH.PathDiscount

/-! # What the two discount schedules must pay -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

namespace Concessions
open PathPrune DiagonalRepair UnitLoads

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
  {u w x y : V → ℝ} {s t : V → V → ℝ}

/-- The linear term at each head is its incoming endpoint weight
minus the intermediate weight on its distinct nonneighbors. -/
def linear (D : V → V → Prop) [DecidableRel D] (u w x : V → ℝ) :=
  crossMass u x (arrows D) - crossMass w x (gaps D)

/-- Only nonadjacent vertices interact across the two schedules.
Missing square diagonals and the two reserves both earn credit. -/
def bill (D : V → V → Prop) [DecidableRel D] (u w x y : V → ℝ) (s t : V → V → ℝ) :=
  linear D u w x + linear D u w y + crossMass x y (gaps D) -
    pairing D u u (fun i k => s i k * t k i) -
    crossMass (w - x) (w - y) (gaps D \ diagonals D)

lemma linear_sum (D : V → V → Prop) [DecidableRel D] (u w x : V → ℝ) :
    linear D u w x = ∑ j, x j * (inLoad D u j - nonEdgeLoad D w j) := by
  unfold linear
  have a : crossMass u x (arrows D) = ∑ j, x j * inLoad D u j := by
    rw [← Cost.sum_rows_cross]
    simp only [Duplex.arcs_row,inLoad,outN,inN,sum_filter,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    split <;> simp [mul_comm]
  have b : crossMass w x (gaps D) = ∑ j, x j * nonEdgeLoad D w j := by
    rw [← Cost.sum_chargeAt,Cost.flip_chargeAt]
    refine sum_congr rfl fun j _ => ?_
    congr 1
    unfold Cost.chargeAt nonEdgeLoad
    rw [← sum_filter]
    congr 1
    ext i
    simp only [row_mem,mem_gaps,mem_filter,mem_univ,true_and]
  simp only [a,b,mul_sub,sum_sub_distrib]

theorem bill_bound (hf : IsQFree D 3) (pu : ∀ i, 0 < u i)
    (p : Plan D u w x s) (q : Plan D u w y t) :
    2 * crossMass u w (arrows D) - (pairMass u (gaps D) + pairMass w (gaps D)) ≤
      bill D u w x y s t := by
  have a (z : V → ℝ) : crossMass u (w - z) (arrows D) =
      crossMass u w (arrows D) - crossMass u z (arrows D) := by
    simp only [crossMass,Pi.sub_apply,mul_sub,sum_sub_distrib]
  have b : crossMass (w - x) (w - y) (gaps D) = pairMass w (gaps D) -
      crossMass w x (gaps D) - crossMass w y (gaps D) + crossMass x y (gaps D) := by
    rw [show crossMass w x (gaps D) = crossMass x w (gaps D) by
      rw [← Cost.sum_chargeAt, ← Cost.sum_chargeAt, Cost.flip_chargeAt]]
    unfold crossMass pairMass
    rw [← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by simp only [Pi.sub_apply]; ring
  have c : crossMass (w - x) (w - y) (gaps D \ diagonals D) +
      crossMass (w - x) (w - y) (diagonals D) = crossMass (w - x) (w - y) (gaps D) :=
    sum_sdiff (filter_subset _ _)
  have cmp := comparison hf pu p q
  rw [a,a] at cmp
  unfold bill linear
  linarith only [cmp,b,c]

theorem first_bound [Nonempty V] (first : ShiftFirst D 3)
    (p : Plan D (forward (revAdj D)) (forward D) x s)
    (q : Plan D (forward (revAdj D)) (forward D) y t) :
    2 * (∑ i, forward D i) + discrepancy D ≤
      bill D (forward (revAdj D)) (forward D) x y s t := by
  have a := bill_bound first.free (fun i => (forward_exact first.reverse i).1) p q
  have eq := SquareRate.inverse_identity first
  dsimp only at eq
  norm_num only [Nat.cast_ofNat] at eq
  unfold discrepancy forward at *
  unfold SquareRate.weights at eq
  linarith only [eq,a]

theorem same_bound [Nonempty V] (first : ShiftFirst D 3)
    (p : Plan D (forward D) (forward D) x s)
    (q : Plan D (forward D) (forward D) y t) :
    2 * (∑ i, forward D i) ≤ bill D (forward D) (forward D) x y s t := by
  have a := bill_bound first.free (fun i => (forward_exact first i).1) p q
  have eq := excess first.free (forward D)
  simp_rw [fun i => (forward_exact first i).2, mul_one] at eq
  change 2 * pairMass (forward D) (arrows D) - _ ≤ _ at a
  linarith only [eq,a]

end Concessions

end
end LeanCH.DirectCapstone.SquareLift
