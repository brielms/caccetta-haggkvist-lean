import checkpoints.direct_capstone.DirectCH.RankedCorners

/-! # Cycle tests by ranked choices without matching constraints -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

namespace Ranked
open PathPrune SquareRate UnitLoads

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {q : ℕ} {w : V → ℝ}

def loss (D : V → V → Prop) [DecidableRel D] (q : ℕ)
    (p : ℕ → V → V → ℕ) (w : V → ℝ) :=
  (q - 2 : ℝ) * pairMass w (arrows D) - total D q p w

/-- A single position at three. The order can be different at every j. -/
theorem loss_three (D : V → V → Prop) [DecidableRel D] (p : V → V → ℕ) (w : V → ℝ) :
    loss D 3 (fun _ => p) w = pairMass w (arrows D) - score D 3 1 p w := by
  have one : positions 3 = {1} := by ext t; rw [positions_mem,mem_singleton]; omega
  rw [loss,total,one,sum_singleton]
  norm_num

theorem pressure (hq : 3 ≤ q) (hf : IsQFree D q) (nw : ∀ i, 0 ≤ w i)
    (p : ℕ → V → V → ℕ) :
    (∑ i, w i * (w i + q * (∑ j ∈ outN D i, w j) - ∑ j, w j)) ≤ loss D q p w := by
  have a := total_bound hf nw p
  rw [gap_mass (show IsQFree D 3 from fun k h l => hf k h (l.trans hq))] at a
  unfold loss
  apply le_trans (b := (q : ℝ) * pairMass w (arrows D) - distinctMass w)
  · rw [arc_rows,distinctMass,mul_sum,← sum_sub_distrib]
    exact sum_le_sum fun i _ => by exact le_of_eq (by ring)
  linarith only [a]

theorem unit (hq : 3 ≤ q) (hf : IsQFree D q) {r : ℕ}
    (rows : ∀ i, r ≤ (outN D i).card) (p : ℕ → V → V → ℕ) :
    (Fintype.card V : ℝ) * (1 + q * (r : ℝ) - Fintype.card V) ≤ loss D q p 1 := by
  apply le_trans _ (pressure (w := 1) hq hf (fun _ => zero_le_one) p)
  rw [← card_univ,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i _ => ?_
  simp only [Pi.one_apply,sum_const,nsmul_eq_mul,mul_one,one_mul]
  gcongr
  exact rows i

theorem first_loss [Nonempty V] (F : ShiftFirst D q) (p : ℕ → V → V → ℕ) :
    (∑ i, weights D q i) ≤ loss D q p (weights D q) := by
  have a := pressure F.hq F.free (fun i => (weights_positive F i).le) p
  have e (i) : weights D q i + q * (∑ j ∈ outN D i, weights D q j) -
      (∑ j, weights D q j) = 1 := F.row_sum i
  simpa only [e,mul_one] using a

def Enough (D : V → V → Prop) [DecidableRel D] (q : ℕ) : Prop :=
  ∃ p, loss D q p (weights D q) < ∑ i, weights D q i

theorem no_pay [Nonempty V] (F : ShiftFirst D q) : ¬ Enough D q := by
  rintro ⟨p,lt⟩
  exact lt.not_ge (first_loss F p)

def Rule (q : ℕ) : Prop :=
  ∀ m, 0 < m → ∀ (G : Fin m → Fin m → Prop) [DecidableRel G],
    ShiftFirst G q → ShortReturnComplete G q → Enough G q ∨ Enough (revAdj G) q

theorem Rule.excludes {m : ℕ} (rule : Rule q) (hm : 0 < m)
    {G : Fin m → Fin m → Prop} [DecidableRel G]
    (F : ShiftFirst G q) (sat : ShortReturnComplete G q) : False := by
  let _ : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  exact (rule m hm G F sat).elim (no_pay F) (no_pay F.reverse)

end Ranked

end
end LeanCH.DirectCapstone.SquareLift

namespace LeanCH.DirectCapstone
open Finset SquareLift.Ranked UnitLoads PathPrune

theorem literal_CH_of_ranked_corners {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (loop : CH.Loopless G n)
    (deg : CH.MinOutdegreeAtLeast G n r)
    {p : ℕ → Fin n → Fin n → ℕ}
    (small : loss (chAdj G n) (CH.ceilDiv n r) p 1 <
      (n : ℝ) * (1 + (CH.ceilDiv n r : ℝ) * r - n)) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  by_cases le : n ≤ 2 * r
  · exact ch_q_le_two hn hr loop deg le
  have hq : 3 ≤ CH.ceilDiv n r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  by_contra bad
  apply small.not_ge
  simpa only [Fintype.card_fin] using SquareLift.Ranked.unit hq
    (ch_noCycle_to_isQFree loop bad) (ch_minOutdeg_to_finset_card deg) p

theorem literal_CH3_of_ranked_corners {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (loop : CH.Loopless G n)
    (deg : CH.MinOutdegreeAtLeast G n r) {p : Fin n → Fin n → ℕ}
    (small : pairMass 1 (arrows (chAdj G n)) - score (chAdj G n) 3 1 p 1 <
      (n : ℝ) * (1 + 3 * (r : ℝ) - n)) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr loop deg
  intro _ hf rows
  have le := SquareLift.Ranked.unit le_rfl hf rows (fun _ => p)
  rw [loss_three,Fintype.card_fin,Nat.cast_ofNat] at le
  exact small.not_ge le

theorem literal_CH3_of_rank_rule (rule : Rule 3) : CaccettaHaggkvistFixedQ 3 := by
  intro n r G hn _ size loop deg
  by_contra bad
  have hf : IsQFree (chAdj G n) 3 := ch_noCycle_to_isQFree loop bad
  have fail : ShiftFailure 3 n := by
    refine ⟨hn,chAdj G n,inferInstance,hf,fun _ => 1,fun _ => one_pos,?_⟩
    intro i
    have h : n < 1 + 3 * (outN (chAdj G n) i).card := by
      have := ch_minOutdeg_to_finset_card deg i
      omega
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    exact_mod_cast h
  obtain ⟨m,hm,_,_,_,F,sat⟩ := first_three fail
  exact rule.excludes hm F sat

theorem literal_CH_of_rank_rule (rule : ∀ q, 3 ≤ q → Rule q) :
    CH.CaccettaHaggkvistConjecture := by
  by_contra bad
  obtain ⟨q,m,hm,_,_,F,sat⟩ := shiftFirst_of_not_CH bad
  exact (rule q F.hq).excludes hm F sat

end LeanCH.DirectCapstone
