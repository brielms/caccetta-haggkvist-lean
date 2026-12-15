import checkpoints.direct_capstone.DirectCH.GapClip

/-! # Pair the signed residuals and charge just their positive parts -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift.Shortfall
open Finset
open scoped Classical
noncomputable section

open PathPrune Duplex DiagonalRepair SquareRate

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w v a x y : V → ℝ} {h f : V → V → ℝ} {c d : ℝ} {r : ℕ}


def unused (D : V → V → Prop) [DecidableRel D] (w v x : V → ℝ) :=
  pairMass w (gaps D) - crossMass w v (arrows D) + PathPrune.budget w x

def plus (D : V → V → Prop) [DecidableRel D] (h : V → V → ℝ) (i k : V) :=
  1 - min (quote D h i k) 1

lemma Limit.unused (L : Limit D w v c x) (l : Law D w v h) :
    pairing D w w (plus D h) ≤ Shortfall.unused D w v x := by
  have le := sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (L.retained l i) (l.pw i).le)
  unfold Shortfall.unused pairing PathPrune.budget plus
  change _ ≤ crossMass w w (gaps D) - crossMass w v (arrows D) + _
  rw [← Cost.sum_rows_cross, ← Cost.sum_rows_cross]
  simp only [arcs_row,mul_add,mul_sub,mul_one,sum_add_distrib,sum_sub_distrib] at le ⊢
  linarith only [le]

private lemma point {p q : ℝ} (cn : 0 ≤ c) (dn : 0 ≤ d) (pc : p ≤ 1 + c)
    (qd : q ≤ 1 + d) :
    -(d * (1 - min p 1)) - c * (1 - min q 1) ≤ (1 - p) * (1 - q) := by
  rcases le_total p 1 with a | a <;> rcases le_total q 1 with b | b
  · rw [min_eq_left a,min_eq_left b]
    nlinarith only [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b),
      mul_nonneg cn (sub_nonneg.mpr b),mul_nonneg dn (sub_nonneg.mpr a)]
  · rw [min_eq_left a,min_eq_right b]
    linarith only [mul_le_mul_of_nonneg_left qd (sub_nonneg.mpr a)]
  · rw [min_eq_right a,min_eq_left b]
    linarith only [mul_le_mul_of_nonneg_right pc (sub_nonneg.mpr b)]
  rw [min_eq_right a,min_eq_right b]
  linarith only [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr a) (sub_nonpos.mpr b)]

/-- Each price vector is tested by linear cut constraints. The coefficient
on its unused capacity comes from the other vector. -/
theorem mixed (hf : IsQFree D 3) (pw : ∀ i, 0 < w i)
    (L : Limit D w v c x) (M : Limit D w a d y) :
    crossMass w v (arrows D) + crossMass w a (arrows D) ≤
      pairMass w (gaps D) + crossMass v a (diagonals D) +
        d * unused D w v x + c * unused D w a y := by
  obtain ⟨h,l,pc⟩ := L.law pw
  obtain ⟨f,m,qd⟩ := M.law pw
  have low : pairing D w w (fun i k => -(d * plus D h i k) - c * plus D f k i) ≤
      pairing D w w (fun i k => (1 - quote D h i k) * (1 - quote D f k i)) := by
    unfold pairing
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (point L.nn M.nn (pc i k) (qd k i)) (pw k).le) (pw i).le
  have swap := pair_flip D w w (plus D f)
  have eq : pairing D w w (fun i k => -(d * plus D h i k) - c * plus D f k i) =
      -(d * pairing D w w (plus D h)) - c * pairing D w w (plus D f) := by
    rw [← swap]
    simp only [pairing,mul_sub,mul_neg,sum_sub_distrib,sum_neg_distrib,
      mul_left_comm (w _) d,mul_left_comm (w _) c,← mul_sum]
  rw [eq] at low
  have bill := mixed_product hf pw L.pos pw M.pos l.front m.front l.pos m.pos
  change _ ≤ pairMass w (gaps D) + _ at bill
  linarith only [low,bill,mul_le_mul_of_nonneg_left (L.unused l) M.nn,
    mul_le_mul_of_nonneg_left (M.unused m) L.nn]

/-- Specializing one schedule to the original weights gives a linear
program in the second schedule and its two bounds. -/
theorem linear (hf : IsQFree D 3) (pw : ∀ i, 0 < w i)
    (L : Limit D w w c x) (M : Limit D w a d y) :
    pairMass w (arrows D) + crossMass w a (arrows D) ≤
      pairMass w (gaps D) + crossMass w a (gaps D) +
        d * unused D w w x + c * unused D w a y := by
  have up : crossMass w a (diagonals D) ≤ crossMass w a (gaps D) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => mul_nonneg (pw _).le (M.pos _).le)
  exact (mixed hf pw L M).trans
    (add_le_add_left (add_le_add_left (add_le_add_right up _) _) _)

theorem total (hf : IsQFree D 3) (pw : ∀ i, 0 < w i) (L : Limit D w w c x) :
    (1 + c) * (pairMass w (arrows D) - pairMass w (gaps D)) ≤ c * PathPrune.budget w x := by
  have e := linear hf pw L L
  unfold unused at e
  change pairMass w (arrows D) + pairMass w (arrows D) ≤
    pairMass w (gaps D) + pairMass w (gaps D) +
    c * (pairMass w (gaps D) - pairMass w (arrows D) + PathPrune.budget w x) +
    c * (pairMass w (gaps D) - pairMass w (arrows D) + PathPrune.budget w x) at e
  linarith only [e]

end
end LeanCH.DirectCapstone.SquareLift.Shortfall
