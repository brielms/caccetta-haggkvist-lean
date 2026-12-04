import LeanCH.BR.CH.Conjecture
import Mathlib.Data.List.Basic

namespace CH.CompromiseGeneric.OrderExtension

/-- Each additional label is a source with the same outgoing neighbours as label zero. -/
def extend (G : CH.Digraph) (n : ℕ) : CH.Digraph := fun v w =>
  if w < n then G (if v < n then v else 0) w else false

theorem arc_head {G : CH.Digraph} {n v w : ℕ} (edge : extend G n v w = true) : w < n := by
  by_contra missing
  simp [extend,missing] at edge

theorem edges_reflect {G : CH.Digraph} {n : ℕ} (L : List ℕ) (v : ℕ) (hv : v < n)
    (edges : CH.EdgesFrom (extend G n) v L) :
    CH.EdgesFrom G v L ∧ ∀ w ∈ L, w < n := by
  induction L generalizing v with
  | nil => simp [CH.EdgesFrom]
  | cons w ws ih =>
    obtain ⟨edge,tail⟩ := edges
    have hw := arc_head edge
    obtain ⟨rest,bounds⟩ := ih w hw tail
    exact ⟨⟨by simpa [extend,hv,hw] using edge,rest⟩,
      fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ hw) (bounds _)⟩

theorem cycle_reflect {G : CH.Digraph} {n N q : ℕ}
    (cycle : CH.HasDirectedCycleAtMost (extend G n) N q) : CH.HasDirectedCycleAtMost G n q := by
  obtain ⟨L,valid,len⟩ := cycle
  cases L with
  | nil => exact False.elim valid
  | cons v vs =>
    obtain ⟨live,nodup,_,edges,close⟩ := valid
    have hv := arc_head close
    obtain ⟨original,bounds⟩ := edges_reflect vs v hv edges
    have allBounds (w : ℕ) (hw : w ∈ v :: vs) : w < n :=
      (List.mem_cons.mp hw).elim (fun e => e ▸ hv) (bounds _)
    have last := allBounds _ List.getLastD_mem_cons
    exact ⟨v :: vs,⟨live,nodup,allBounds,original,by simpa only [extend,ite_eq_left hv,ite_eq_left last] using close⟩,len⟩

/-- A short-cycle theorem at the top order bounds every smaller positive order.
The cycle length and minimum outdegree do not change when sources are adjoined. -/
theorem of_top_order {n N d q : ℕ} (positive : 0 < n) (size : n ≤ N)
    (top : ∀ E : CH.Digraph, CH.Loopless E N → CH.MinOutdegreeAtLeast E N d →
      CH.HasDirectedCycleAtMost E N q) (G : CH.Digraph) (loops : CH.Loopless G n)
    (degree : CH.MinOutdegreeAtLeast G n d) : CH.HasDirectedCycleAtMost G n q := by
  apply cycle_reflect (N := N)
  apply top
  · intro v _
    by_cases old : v < n
    · simp [extend,old,loops v old]
    · simp [extend,old]
  · intro v _
    have old : (if v < n then v else 0) < n := by split <;> assumption
    obtain ⟨L,len,nodup,heads⟩ := degree _ old
    refine ⟨L,len,nodup,?_⟩
    intro w hw
    obtain ⟨low,edge⟩ := heads w hw
    exact ⟨Nat.lt_of_lt_of_le low size,by simpa [extend,low] using edge⟩

end CH.CompromiseGeneric.OrderExtension

/-- info: 'CH.CompromiseGeneric.OrderExtension.of_top_order' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.OrderExtension.of_top_order
