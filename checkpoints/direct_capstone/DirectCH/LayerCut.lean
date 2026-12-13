import checkpoints.direct_capstone.DirectCH.LayerBudget

/-! # A simultaneous cut for every subset of a feedback vertex set -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.RankOrder
open Finset UnitLoads
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {A Y : Finset V} {r p : ℕ}

variable {f : ℕ → ℕ}

theorem acyclic_budget [Nonempty V] (hf : IsQFree D 3) (deg : ∀ i, r ≤ (outN D i).card)
    (size : Fintype.card V ≤ 3 * r) (dis : Disjoint A Y)
    (peel : Peel D A (fun _ => 0)) (fee : Fees D A Y f) :
    Y.card ≤ lost D A Y + ∑ j ∈ range Y.card, f (j+1) := by
  have cap := card_le_univ (A ∪ Y)
  rw [card_union_of_disjoint dis] at cap
  by_cases small : A.card < r
  · have h := sum_le_sum (s := Y) fun i _ =>
      (show 1 ≤ (outN D i \ A).card by
        have u : (outN D i ∩ A).card ≤ A.card := card_le_card inter_subset_right
        have v := card_inter_add_card_sdiff (outN D i) A
        have := deg i
        omega)
    simp only [sum_const, smul_eq_mul, mul_one] at h
    exact h.trans (Nat.le_add_right _ _)
  have front : Front D A (r + Y.card + A.card - Fintype.card V) :=
    fun _ h => Peel.front peel _ (by omega)
  have sum := tier_budget hf deg size dis front fee
  unfold gain at sum
  split at sum
  · omega
  have part : A ∪ Y = univ := by
    apply eq_univ_of_card
    rw [card_union_of_disjoint dis]
    omega
  have g := (after_feedback hf deg size part dis peel).1
  have many : 12 ≤ Y.card := by
    have := PathPrune.order_342702 hf deg
    omega
  have bound : Y.card ≤ arcs D Y := by
    nlinarith only [g, Nat.mul_le_mul_right Y.card many]
  apply le_trans bound
  apply le_trans _ (Nat.le_add_right _ _)
  refine sum_le_sum fun i _ => card_le_card ?_
  intro y hy
  exact mem_sdiff.mpr ⟨(mem_inter.mp hy).1,
    disjoint_right.mp dis (mem_inter.mp hy).2⟩

/-- For a vertex outside A and Y to receive from the p-th tier, it must
miss at least p vertices of Y as targets. -/
def misses (D : V → V → Prop) [DecidableRel D] (A Y : Finset V) :=
  ∑ z ∈ univ \ (A ∪ Y), (Y \ outN D z).card

def leak (D : V → V → Prop) [DecidableRel D] (A Y : Finset V) (p : ℕ) :=
  ((univ \ (A ∪ Y)).filter fun z => p ≤ (Y \ outN D z).card).card

lemma leak_sum (D : V → V → Prop) [DecidableRel D] (A Y : Finset V) :
    (∑ j ∈ range Y.card, leak D A Y (j+1)) = misses D A Y := by
  unfold leak misses
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [← card_filter]
  have e : (range Y.card).filter (fun j => j+1 ≤ (Y \ outN D z).card) =
      range (Y \ outN D z).card := by
    have h : (Y \ outN D z).card ≤ Y.card := card_le_card sdiff_subset
    ext
    simp only [mem_range, mem_filter]
    omega
  rw [e, card_range]

lemma sink_toll (hf : IsQFree D 3) (peel : Peel D A (fun _ => 0)) :
    Fees D A Y (leak D A Y) := by
  intro p _ _ live
  obtain ⟨x, hx, sink⟩ := peel (tier D A Y p) (filter_subset _ _) live
  refine ⟨x, hx, ?_⟩
  have zero : (outN D x ∩ tier D A Y p).card = 0 := Nat.eq_zero_of_le_zero sink
  rw [toll, zero, zero_add]
  refine card_le_card fun z hz => mem_filter.mpr
    ⟨mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hz).2⟩, ?_⟩
  have inc : inN D x ∩ Y ⊆ Y \ outN D z := by
    intro y hy
    exact mem_sdiff.mpr ⟨(mem_inter.mp hy).2, fun zy => isQFree_no_tri le_rfl hf
      (mem_inN.mp (mem_inter.mp hy).1) (mem_outN.mp (mem_sdiff.mp hz).1) (mem_outN.mp zy)⟩
  exact (mem_filter.mp hx).2.trans (card_le_card inc)

/-- Every group Y disjoint from an acyclic A must lose at least one
unit per member, counting both exits from Y outside A and failures
of the remaining vertices to point into Y. -/
theorem group_cut [Nonempty V] (hf : IsQFree D 3) (deg : ∀ i, r ≤ (outN D i).card)
    (size : Fintype.card V ≤ 3 * r) (dis : Disjoint A Y) (peel : Peel D A (fun _ => 0)) :
    Y.card ≤ lost D A Y + misses D A Y := by
  rw [← leak_sum]
  exact acyclic_budget hf deg size dis peel (sink_toll hf peel)

end
end LeanCH.DirectCapstone.RankOrder
