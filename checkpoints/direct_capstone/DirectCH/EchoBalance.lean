import checkpoints.direct_capstone.DirectCH.EchoMixed

/-! # Opposite changes to both sets of prices at once -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.DiagonalRepair
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w z : V → ℝ} {t r : ℝ}

open PathPrune

open Duplex
variable {v : V → ℝ} {h : V → V → ℝ}

variable {x y : V → ℝ} {f : V → V → ℝ}

/-- Endpoint weights are w and intermediate weights are v.
The two rows use opposite changes from the same base point. -/
def split_score (D : V → V → Prop) [DecidableRel D] (w x y : V → ℝ)
    (h f : V → V → ℝ) :=
  pairing D (w - x) (w + x) (fun i k => (1 - quote D h i k) * (1 - quote D f k i)) +
    pairMass x (gaps D) + pairMass y (gaps D) - 2 * crossMass x y (arrows D)

private lemma polar (D : V → V → Prop) [DecidableRel D] (w x : V → ℝ) :
    crossMass (w - x) (w + x) (gaps D) = pairMass w (gaps D) - pairMass x (gaps D) := by
  have e : crossMass w x (gaps D) = crossMass x w (gaps D) := by
    rw [← Cost.sum_chargeAt, ← Cost.sum_chargeAt, Cost.flip_chargeAt]
  suffices crossMass (w - x) (w + x) (gaps D) =
      pairMass w (gaps D) - pairMass x (gaps D) + (crossMass w x (gaps D) - crossMass x w (gaps D)) by
    rw [this,e,sub_self,add_zero]
  unfold crossMass pairMass
  rw [← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by simp only [Pi.sub_apply,Pi.add_apply]; ring

omit [DecidableEq V] in
private lemma skew (D : V → V → Prop) [DecidableRel D] (w v x y : V → ℝ) :
    crossMass (w - x) (v + y) (arrows D) + crossMass (w + x) (v - y) (arrows D) =
      2 * crossMass w v (arrows D) - 2 * crossMass x y (arrows D) := by
  unfold crossMass
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by simp only [Pi.sub_apply,Pi.add_apply]; ring

structure Law (D : V → V → Prop) [DecidableRel D] (w v : V → ℝ) (h : V → V → ℝ) : Prop where
  pw : ∀ i, 0 < w i
  pv : ∀ i, 0 < v i
  front : SquareRate.Prices D (arrows D) (gaps D) v w h
  pos : ∀ i, ∀ j ∈ outN D i, 0 < h i j

theorem split_bound (hf : IsQFree D 3)
    (plus : Law D (w + x) (v + y) h) (minus : Law D (w - x) (v - y) f) :
    split_score D w x y h f + 2 * crossMass w v (arrows D) ≤
      pairMass w (gaps D) + pairMass v (gaps D) := by
  have a := mixed_product hf plus.pw plus.pv minus.pw minus.pv
    plus.front minus.front plus.pos minus.pos
  have sub : crossMass (v + y) (v - y) (diagonals D) ≤ crossMass (v + y) (v - y) (gaps D) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun _ _ _ => mul_nonneg (plus.pv _).le (minus.pv _).le
  have flip : crossMass (v + y) (v - y) (gaps D) = crossMass (v - y) (v + y) (gaps D) := by
    rw [← Cost.sum_chargeAt,← Cost.sum_chargeAt,Cost.flip_chargeAt]
  unfold split_score
  linarith only [a,sub,flip,polar D w x,polar D v y,skew D w v x y]

end
end LeanCH.DirectCapstone.DiagonalRepair
