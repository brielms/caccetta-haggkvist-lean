import checkpoints.direct_capstone.DirectCH.GapRoute

/-! # A linear test that keeps each opposite loss in its own position -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift.Shortfall
open Finset
open scoped Classical
noncomputable section

open PathPrune Duplex DiagonalRepair SquareRate

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w v a x y : V → ℝ} {h f : V → V → ℝ} {c d : ℝ} {r : ℕ}


variable {p : V → V → ℝ}

/-- After fixing the first prices, each summand is the positive part
of a linear charge plus a constant in the new gap prices. -/
def penalty (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (h p : V → V → ℝ) :=
  pairing D w w (fun i k => max 0 ((p i k - 1) * (1 - quote D h k i)))

theorem Route.bound (P : Route D w a p) (hf : IsQFree D 3) (L : Law D w w h) :
    gain D w w + gain D w a ≤ penalty D w h p := by
  have pay := P.pair hf L
  have up : crossMass a w (diagonals D) ≤ crossMass w a (gaps D) := by
    rw [show crossMass w a (gaps D) = crossMass a w (gaps D) by
      rw [← Cost.sum_chargeAt,← Cost.sum_chargeAt,Cost.flip_chargeAt]]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => mul_nonneg (P.nonneg _) (L.pw _).le)
  have bill : pairing D w w p = crossMass w a (arrows D) := by
    rw [pairing,← Cost.sum_rows_cross]
    simp_rw [P.mass,arcs_row]
  have rev := (pair_flip D w w (quote D h)).trans
    (quote_bill L.pw L.pv L.front L.pos w)
  have le : pairing D w w
      (fun i k => p i k + quote D h k i - 1 - p i k * quote D h k i) ≤ penalty D w h p := by
    unfold penalty pairing
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (le_max_right _ _)) (L.pw k).le) (L.pw i).le
    ring
  have one : pairing D w w (fun _ _ => 1) = crossMass w w (gaps D) := by
    rw [← Cost.sum_rows_cross,pairing]
    simp only [mul_one]
  have p1 := pay.trans up
  unfold gain
  simp only [pairing,mul_one,mul_add,mul_sub,sum_sub_distrib,sum_add_distrib] at le p1 bill rev one
  linarith only [le,p1,bill,rev,one]

def Repairs (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) : Prop :=
  ∃ (h : V → V → ℝ), Law D w w h ∧ ∃ a p, Route D w a p ∧
    (∑ i, a i) = (∑ i, w i) ∧ gain D w w + penalty D w h p ≤ gain D w a

theorem Repairs.small (hf : IsQFree D 3) (win : Repairs D w) :
    pairMass w (arrows D) ≤ pairMass w (gaps D) := by
  obtain ⟨_,L,_,_,P,_,ok⟩ := win
  have le := P.bound hf L
  have sign : gain D w w ≤ 0 := by linarith only [le,ok]
  exact sub_nonpos.mp sign

theorem no_repair [Nonempty V] (F : UnitLoads.ShiftFirst D 3) : ¬ Repairs D (forward D) := by
  intro h
  have m := sub_nonpos.mpr (h.small F.free)
  rw [excess F.free] at m
  simp only [fun i => (forward_exact F i).2,mul_one] at m
  exact m.not_gt (sum_pos (fun i _ => (forward_exact F i).1) univ_nonempty)

end
end LeanCH.DirectCapstone.SquareLift.Shortfall

namespace LeanCH.DirectCapstone
open Finset PathPrune UnitLoads SquareLift.Shortfall

theorem literal_CH3_of_gap_repair {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (loop : CH.Loopless G n)
    (deg : CH.MinOutdegreeAtLeast G n r) (size : n ≤ 3 * r)
    (win : Repairs (chAdj G n) (fun _ => 1)) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr loop deg
  intro _ hf rows
  have m := sub_nonpos.mpr (win.small hf)
  rw [excess hf] at m
  apply m.not_gt
  refine sum_pos (fun i _ => ?_) univ_nonempty
  simp only [sum_const,nsmul_eq_mul,mul_one,one_mul,card_univ,Fintype.card_fin]
  have e : (n : ℝ) < 1 + 3 * ((outN (chAdj G n) i).card : ℝ) := by
    have := rows i
    exact_mod_cast (show n < 1 + 3 * (outN (chAdj G n) i).card by omega)
  exact sub_pos.mpr e

theorem literal_CH3_of_mass_routing
    (test : ∀ m, 0 < m → ∀ (D : Fin m → Fin m → Prop) [DecidableRel D],
      ShiftFirst D 3 → ShortReturnComplete D 3 →
        Repairs D (forward D) ∨ Repairs (revAdj D) (forward (revAdj D))) :
    CaccettaHaggkvistFixedQ 3 := by
  apply literal_CH3_of_discount_rule
  intro n m hm _ D _ first sat
  let _ : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  exact False.elim ((test m hm D first sat).elim (no_repair first) (no_repair first.reverse))

end LeanCH.DirectCapstone
