import checkpoints.compromise_generic_20261201.cg_CompleteIndegree

namespace CH.CompromiseGeneric.RowReplacement
open Finset CH.CompromiseSeven MaxRoot
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A] {d h r : ℕ}

/-- Reserving more returning witnesses than any maximum permits costs one
unit of indegree capacity even after installing a whole disjoint set of
eligible parents. The witness count and the number of changed rows are free. -/
theorem protected_capacity (g : Regular A d) (pos : 0<d) (y : V) (parents witnesses : Finset V)
    (fresh : parents⊆eligible A y \ inN A y) (preserve : Disjoint parents witnesses)
    (visible : witnesses⊆mark A y true) (many : r<witnesses.card)
    (bounds : ∀ (E : V → V → Prop) [DecidableRel E], Regular E d →
      (inN E y).card≤h ∧ ((inN E y).card=h → (mark E y true).card≤r)) :
    (inN A y).card+parents.card<h := by
  obtain ⟨E,dec,clean,inc,off⟩ := install_parents g pos y parents fresh
  let _ := dec
  have yp : y∉parents := fun m => ((eligible_iff ..).mp (mem_sdiff.mp (fresh m)).1).1 rfl
  have rows {u : V} (up : u∉parents) : outN E u=outN A u := by ext v; simp only [mem_outN,off u up v]
  have keep : witnesses⊆mark E y true := by
    intro u hu
    have up : u∉parents := fun m => disjoint_left.mp preserve m hu
    obtain ⟨neutral_,hit⟩ := mem_filter.mp (visible hu)
    obtain ⟨uy,uy',yu'⟩ := (neutral_iff ..).mp neutral_
    apply mem_filter.mpr
    refine ⟨(neutral_iff ..).mpr ⟨uy,fun e => uy' ((off u up y).mp e),fun e => yu' ((off y yp u).mp e)⟩,?_⟩
    simpa only [rows up,rows yp] using hit
  have dis : Disjoint parents (inN A y) := disjoint_left.mpr (fun _ hx => (mem_sdiff.mp (fresh hx)).2)
  have size : (inN E y).card=parents.card+(inN A y).card := by rw [inc,card_union_of_disjoint dis]
  obtain ⟨cap,limit⟩ := bounds E clean
  have lower := card_le_card keep
  by_contra! high
  have full : (inN E y).card=h := by omega
  have := limit full
  omega

end CH.CompromiseGeneric.RowReplacement

/-- info: 'CH.CompromiseGeneric.RowReplacement.protected_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.RowReplacement.protected_capacity