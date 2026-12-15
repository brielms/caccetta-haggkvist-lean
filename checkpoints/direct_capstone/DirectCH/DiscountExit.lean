import checkpoints.direct_capstone.DirectCH.DiscountBill
import checkpoints.direct_capstone.DirectCH.BiSeymour3Free

/-! # Cycle tests using graph-specific discounts -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

namespace Concessions
open PathPrune DiagonalRepair UnitLoads
variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
  {x y : V → ℝ} {s t : V → V → ℝ}

/-- On the original graph the entire margin is available for the bill. -/
theorem count (hf : IsQFree D 3) {r : ℕ} (deg : ∀ i, r ≤ (outN D i).card)
    (p : Plan D 1 1 x s) (q : Plan D 1 1 y t) :
    2 * Fintype.card V * (1 + 3 * (r:ℝ) - Fintype.card V) ≤ bill D 1 1 x y s t := by
  have h := bill_bound hf (u := 1) (fun _ => one_pos) p q
  have lo : (Fintype.card V:ℝ) * (1 + 3 * (r:ℝ) - Fintype.card V) ≤
      pairMass 1 (arrows D) - pairMass 1 (gaps D) := by
    rw [excess hf]
    have point (i) : (1:ℝ) + 3 * (r:ℝ) - Fintype.card V ≤
        1 + 3 * ((outN D i).card:ℝ) - Fintype.card V := by
      linarith only [show (r:ℝ) ≤ (outN D i).card by exact_mod_cast deg i]
    have aux := sum_le_sum (s := univ) fun i _ => point i
    simpa only [Pi.one_apply,sum_const,card_univ,nsmul_eq_mul,mul_one,one_mul] using aux
  change 2 * pairMass 1 (arrows D) - _ ≤ _ at h
  linarith only [lo,h]

def Meets (D : V → V → Prop) [DecidableRel D] (u w : V → ℝ) (extra : ℝ) : Prop :=
  ∃ x y s t, Plan D u w x s ∧ Plan D u w y t ∧
    bill D u w x y s t < 2 * (∑ i, w i) + extra

def Pass (D : V → V → Prop) [DecidableRel D] : Prop :=
  Meets D (forward D) (forward D) 0 ∨
  Meets D (forward (revAdj D)) (forward D) (discrepancy D)

theorem no_pass [Nonempty V] (first : ShiftFirst D 3) : ¬ Pass D := by
  rintro (⟨x,y,s,t,p,q,h⟩|⟨x,y,s,t,p,q,h⟩)
  · rw [add_zero] at h
    exact h.not_ge (same_bound first p q)
  exact h.not_ge (first_bound first p q)

/-- It suffices to choose two plans in either orientation on minimal
completed shifted failures at three. -/
def Through (n : ℕ) : Prop :=
  ∀ m, 0 < m → m ≤ n → ∀ (G : Fin m → Fin m → Prop) [DecidableRel G],
    ShiftFirst G 3 → ShortReturnComplete G 3 → Pass G ∨ Pass (revAdj G)

theorem Through.no_shift {n : ℕ} (test : Through n) : ¬ ShiftFailure 3 n := by
  intro fail
  obtain ⟨m,hm,le,G,_,first,sat⟩ := first_three fail
  let _ : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  exact (test m hm le G first sat).elim (no_pass first) (no_pass first.reverse)

end Concessions

end
end LeanCH.DirectCapstone.SquareLift

namespace LeanCH.DirectCapstone
open SquareLift.Concessions Finset

theorem literal_CH3_of_discounts {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (loop : CH.Loopless G n)
    (deg : CH.MinOutdegreeAtLeast G n r)
    {x y : Fin n → ℝ} {s t : Fin n → Fin n → ℝ}
    (p : Plan (chAdj G n) 1 1 x s) (q : Plan (chAdj G n) 1 1 y t)
    (cheap : bill (chAdj G n) 1 1 x y s t < 2 * n * (1 + 3 * (r : ℝ) - n)) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr loop deg
  intro _ free rows
  have le := SquareLift.Concessions.count free rows p q
  rw [Fintype.card_fin] at le
  exact cheap.not_ge le

theorem literal_CH3_of_discount_rule (test : ∀ n, Through n) :
    CaccettaHaggkvistFixedQ 3 := by
  intro n r G hn _ size loop deg
  by_contra bad
  have free : IsQFree (chAdj G n) 3 := ch_noCycle_to_isQFree loop bad
  apply (test n).no_shift
  refine ⟨hn,chAdj G n,inferInstance,free,fun _ => 1,fun _ => one_pos,?_⟩
  intro i
  have h : n < 1 + 3 * (outN (chAdj G n) i).card := by
    have := ch_minOutdeg_to_finset_card deg i
    omega
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  exact_mod_cast h

end LeanCH.DirectCapstone
