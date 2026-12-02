import checkpoints.compromise_generic_20261201.cg_CompleteIndegree
import checkpoints.compromise_generic_20261201.cg_RootColours

namespace CH.CompromiseGeneric.RowReplacement
open Finset CH.CompromiseSeven MaxRoot
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A] {d : ℕ}

/-- Completing the parents of a root turns its old strict second neighborhood
into its entire neutral set. The root and all these vertices retain their outgoing rows. -/
theorem complete_preserving_second (g : Regular A d) (pos : 0 < d) (y : V) :
    ∃ (E : V → V → Prop) (_dec : DecidableRel E), Regular E d ∧
      inN E y = eligible A y ∧ neutral E y = second A y ∧
      mark E y true = (second A y).filter (fun x => (outN A x ∩ outN A y).Nonempty) := by
  obtain ⟨E,dec,clean,inc,off⟩ := complete_into g pos y
  let _ := dec
  have row (u : V) (hu : u ∉ eligible A y) : outN E u = outN A u := by
    ext v
    simp only [mem_outN]
    exact off u hu v
  have ry := row y (by simp [eligible])
  have same : neutral E y = second A y := by
    ext x
    rw [neutral,available,inc,ry]
    simp only [eligible,mem_sdiff,mem_erase,mem_univ,and_true,mem_union]
    have hs (h : x ∈ second A y) := (mem_second A y x).mp h
    have hn : x ∈ second A y → x ∉ outN A y := fun h o => (hs h).2.1 ((mem_outN ..).mp o)
    have ne : x ∈ second A y → x ≠ y := fun h => (hs h).1
    tauto
  refine ⟨E,dec,clean,inc,same,?_⟩
  ext x
  simp only [mark,same,mem_filter,Bool.true_eq_false,false_or,ry]
  constructor <;> rintro ⟨hx,hit⟩ <;> refine ⟨hx,?_⟩
  · rwa [row x (fun he => (mem_sdiff.mp he).2 (mem_union_right _ hx))] at hit
  · rwa [row x (fun he => (mem_sdiff.mp he).2 (mem_union_right _ hx))]

/-- A bound on returns at a prescribed indegree controls the strict second
neighbors of every root that completes to that indegree. -/
theorem second_return_bound {h t : ℕ} (g : Regular A d) (pos : 0 < d)
    (bound : ∀ (E : V → V → Prop) [DecidableRel E], Regular E d →
      ∀ y, (inN E y).card = h → (mark E y true).card ≤ t)
    (y : V) (size : h + 1 + d + (second A y).card = Fintype.card V) :
    ((second A y).filter (fun x => (outN A x ∩ outN A y).Nonempty)).card ≤ t := by
  obtain ⟨E,dec,clean,inc,_,marked⟩ := complete_preserving_second g pos y
  let _ := dec
  have count := eligible_size g y
  have hfull : (inN E y).card = h := by rw [inc]; omega
  simpa only [marked] using bound E clean y hfull

end CH.CompromiseGeneric.RowReplacement

/-- info: 'CH.CompromiseGeneric.RowReplacement.second_return_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.RowReplacement.second_return_bound
