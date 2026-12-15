import checkpoints.direct_capstone.DirectCH.RankedExit

/-! # A single pivot suffices, with the choice made after seeing the weights -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

namespace Ranked
open PathPrune SquareRate UnitLoads SeymourCuts

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ}

def balance (D : V → V → Prop) [DecidableRel D] (p : V → V → ℕ) (w : V → ℝ) (l : V) :=
  (∑ k ∈ inN D l, w k) + (∑ k ∈ inN D l, reward D 3 1 p w l k) -
    2 * (∑ j ∈ outN D l, w j)

theorem pivot_bound (hf : IsQFree D 3) (nw : ∀ i, 0 ≤ w i)
    (p : V → V → ℕ) (l : V) :
    balance D p w l ≤ (∑ i, w i) - w l - 3 * (∑ i ∈ outN D l, w i) := by
  have a := column_bound hf (t := 1) (positions_mem.mpr (by decide)) nw p l
  have sub : rowSet (flipSet (band D 3 1)) l ⊆ holes D l := by
    intro j hj
    obtain ⟨ne,jl,lj⟩ := mem_gaps.mp (band_mem.mp (flip_mem.mp (row_mem.mp hj))).1
    exact mem_filter.mpr ⟨mem_univ _,ne,lj,jl⟩
  have le := a.trans (sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => nw j))
  unfold balance
  linarith only [le,SeymourCuts.mass hf w l]

theorem first_pivot [Nonempty V] (F : ShiftFirst D 3) (p : V → V → ℕ) (l : V) :
    balance D p (forward D) l ≤ -1 := by
  have b := pivot_bound F.free (fun i => (forward_exact F i).1.le) p l
  linarith only [b,(forward_exact F l).2]

/-- The improvement over the global test is exact. Loss is the sum
of all negative balances weighted by the pivot masses, with the
positive balances subtracted. -/
theorem balance_sum (D : V → V → Prop) [DecidableRel D] (p : V → V → ℕ) (w : V → ℝ) :
    (∑ l, w l * balance D p w l) = -loss D 3 (fun _ => p) w := by
  have flip : (∑ i, w i * ∑ j ∈ inN D i, w j) = ∑ i, w i * ∑ j ∈ outN D i, w j := by
    simp only [inN,outN,sum_filter,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by split <;> simp [mul_comm]
  rw [loss_three,arc_rows]
  unfold balance score
  simp only [mul_sub,mul_add,mul_left_comm (w _) (2 : ℝ),sum_sub_distrib,sum_add_distrib,
    ← mul_sum,flip]
  ring

def One (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∃ (p : V → V → ℕ) (l : V), -1 < balance D p (forward D) l

theorem enough_one (pos : ∀ i, 0 < forward D i) (pass : Enough D 3) : One D := by
  obtain ⟨p,win⟩ := pass
  have eq : loss D 3 p (forward D) = loss D 3 (fun _ => p 1) (forward D) := by
    have one : positions 3 = {1} := by ext t; rw [positions_mem,mem_singleton]; omega
    simp [loss,total,one]
  change loss D 3 p (forward D) < ∑ i, forward D i at win
  rw [eq,← neg_lt_neg_iff,← balance_sum] at win
  by_contra bad
  have le : (∑ i, forward D i * balance D (p 1) (forward D) i) ≤ ∑ i, - forward D i := by
    apply sum_le_sum
    intro i _
    simpa using mul_le_mul_of_nonneg_left
      (le_of_not_gt (fun h => bad ⟨p 1,i,h⟩)) (pos i).le
  exact win.not_ge (by simpa using le)

def PivotRule : Prop := ∀ m, 0 < m → ∀ (G : Fin m → Fin m → Prop) [DecidableRel G],
  ShiftFirst G 3 → ShortReturnComplete G 3 → One G ∨ One (revAdj G)

theorem PivotRule.excludes (rule : PivotRule) {m : ℕ} : ¬ ShiftFailure 3 m := by
  intro fail
  obtain ⟨n,hn,_,G,_,F,sat⟩ := first_three fail
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  rcases rule n hn G F sat with ⟨p,l,lt⟩|⟨p,l,lt⟩
  · exact lt.not_ge (first_pivot F p l)
  exact lt.not_ge (first_pivot F.reverse p l)

end Ranked

end
end LeanCH.DirectCapstone.SquareLift

namespace LeanCH.DirectCapstone
open SquareLift.Ranked Finset UnitLoads

theorem literal_CH3_of_ranked_pivot {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (loop : CH.Loopless G n)
    (deg : CH.MinOutdegreeAtLeast G n r) {p : Fin n → Fin n → ℕ} {l : Fin n}
    (large : (n : ℝ) - 1 - 3 * r < balance (chAdj G n) p 1 l) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr loop deg
  intro _ hf rows
  have le := pivot_bound (w := 1) hf (fun _ => zero_le_one) p l
  simp only [Pi.one_apply,sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_fin] at le
  linarith only [le,large,show (r : ℝ) ≤ (outN (chAdj G n) l).card by exact_mod_cast rows l]

theorem literal_CH3_of_pivot_rule (rule : PivotRule) : CaccettaHaggkvistFixedQ 3 := by
  intro n r G hn _ size loop deg
  by_contra bad
  have hf : IsQFree (chAdj G n) 3 := ch_noCycle_to_isQFree loop bad
  apply rule.excludes (m := n)
  refine ⟨hn,chAdj G n,inferInstance,hf,fun _ => 1,fun _ => one_pos,?_⟩
  intro i
  have h : n < 1 + 3 * (outN (chAdj G n) i).card := by
    have := ch_minOutdeg_to_finset_card deg i
    omega
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  exact_mod_cast h

end LeanCH.DirectCapstone
