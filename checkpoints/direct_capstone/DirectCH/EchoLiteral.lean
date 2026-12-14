import checkpoints.direct_capstone.DirectCH.EchoFirst
import checkpoints.direct_capstone.DirectCH.PathFirst

/-! # Literal cycle tests on the input or on a smallest shifted failure -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.DiagonalRepair
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w z : V → ℝ} {t r : ℝ}

open PathPrune

open UnitLoads

theorem dense_split (free : IsQFree D 3) (nn : ∀ i, 0 ≤ w i)
    (dense : ∀ i, (∑ j, w j) ≤ 3 * ∑ j ∈ outN D i, w j)
    {x y : V → ℝ} {h f : V → V → ℝ}
    (plus : Law D (w + x) (w + y) h) (minus : Law D (w - x) (w - y) f) :
    split_score D w x y h f + 2 * (∑ i, w i ^ 2) ≤ 0 := by
  have a := split_bound free plus minus
  change _ + 2 * pairMass w (arrows D) ≤ _ at a
  have m : (∑ i, w i) ^ 2 ≤ 3 * pairMass w (arrows D) := by
    rw [sq, arc_rows, sum_mul, mul_sum]
    exact sum_le_sum fun i _ => by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (dense i) (nn i)
  linarith only [m,a,Cost.pair_square free w]

def CanPay (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∃ (x y : V → ℝ) (h f : V → V → ℝ),
    Law D (forward (revAdj D) + x) (forward D + y) h ∧
    Law D (forward (revAdj D) - x) (forward D - y) f ∧
    0 ≤ split_score D (forward (revAdj D)) x y h f + discrepancy D

theorem no_split [Nonempty V] (first : ShiftFirst D 3) : ¬CanPay D := by
  rintro ⟨x,y,h,f,a,b,pay⟩
  have pos : 0 < ∑ i, forward D i :=
    sum_pos (fun i _ => (forward_exact first i).1) univ_nonempty
  linarith only [pos,pay,strict_split first a b]

def SplitThrough (n : ℕ) : Prop :=
  ∀ m, 0 < m → m ≤ n → ∀ (G : Fin m → Fin m → Prop) [DecidableRel G],
    ShiftFirst G 3 → ShortReturnComplete G 3 → CanPay G ∨ CanPay (revAdj G)

theorem SplitThrough.no_shift {n : ℕ} (test : SplitThrough n) : ¬ShiftFailure 3 n := by
  intro fail
  obtain ⟨m, hm, le, G, _, first, sat⟩ := first_three fail
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rcases test m hm le G first sat with h | h
  · exact no_split first h
  exact no_split first.reverse h

end
end LeanCH.DirectCapstone.DiagonalRepair

namespace LeanCH.DirectCapstone
open Finset DiagonalRepair

theorem literal_CH3_of_signed_score {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (size : n ≤ 3 * r)
    {x y : Fin n → ℝ} {h f : Fin n → Fin n → ℝ}
    (plus : Law (chAdj G n) (1 + x) (1 + y) h)
    (minus : Law (chAdj G n) (1 - x) (1 - y) f)
    (score : -(2 * (n : ℝ)) < split_score (chAdj G n) 1 x y h f) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr hloop hmin
  intro _ free deg
  have low := dense_split (w := 1) free (fun _ => zero_le_one) (fun i => by
    simp only [Pi.one_apply, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact_mod_cast size.trans (Nat.mul_le_mul_left 3 (deg i))) plus minus
  simp only [Pi.one_apply, one_pow, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at low
  linarith only [low,score]

theorem literal_CH3_of_split_prices {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (size : n ≤ 3 * r)
    (test : SplitThrough n) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr hloop hmin
  intro _ free deg
  refine test.no_shift ⟨hn, chAdj G n, inferInstance, free, fun _ => 1, fun _ => one_pos, ?_⟩
  intro i
  have lt : n < 1 + 3 * (outN (chAdj G n) i).card := by
    have := deg i
    omega
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact_mod_cast lt

end LeanCH.DirectCapstone
