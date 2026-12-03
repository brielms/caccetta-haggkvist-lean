import checkpoints.compromise_generic_20261201.cg_OrderExtension
import LeanCH.BR.Compose.FloorSix

namespace CH.CompromiseGeneric.OrderExtension
open Finset

/-- Restricting to a prefix loses at most one outgoing neighbour per deleted label. -/
theorem restrict_degree {G : CH.Digraph} {n N d D : ℕ} (sub : n ≤ N) (cover : d+(N-n) ≤ D)
    (degree : CH.MinOutdegreeAtLeast G N D) : CH.MinOutdegreeAtLeast G n d := by
  intro u hu
  let old := (range N).filter (fun x => G u x = true)
  let kept := (range n).filter (fun x => G u x = true)
  have incl : kept ⊆ old := filter_subset_filter _ (range_mono sub)
  have gone : old \ kept ⊆ range N \ range n := by
    intro x hx
    obtain ⟨o,k⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨(mem_filter.mp o).1,fun h => k (mem_filter.mpr ⟨h,(mem_filter.mp o).2⟩)⟩
  have lost := card_le_card gone
  rw [card_sdiff_of_subset incl,card_sdiff_of_subset (range_mono sub),card_range,card_range] at lost
  have original : D ≤ old.card := Compose.FloorSix.out_card degree (hu.trans_le sub)
  obtain ⟨S,hs,card⟩ := exists_subset_card_eq (show d ≤ kept.card by omega)
  refine ⟨S.toList,by simpa using card,S.nodup_toList,?_⟩
  intro v hv
  obtain ⟨within,edge⟩ := mem_filter.mp (hs (mem_toList.mp hv))
  exact ⟨mem_range.mp within,edge⟩

theorem cycle_of_restriction {G : CH.Digraph} {n N q : ℕ} (sub : n ≤ N)
    (cycle : CH.HasDirectedCycleAtMost G n q) : CH.HasDirectedCycleAtMost G N q := by
  obtain ⟨L,h,len⟩ := cycle
  cases L with
  | nil => exact False.elim h
  | cons a tail =>
    exact ⟨a :: tail,⟨h.1,h.2.1,fun v mem => (h.2.2.1 v mem).trans_le sub,h.2.2.2⟩,len⟩

/-- A cycle theorem at a single order and degree replays at all larger orders when
the increase in minimum outdegree covers the increase in order. -/
theorem lift_top {n N d D q : ℕ} (sub : n ≤ N) (cover : d+(N-n) ≤ D)
    (top : ∀ G : CH.Digraph, CH.Loopless G n → CH.MinOutdegreeAtLeast G n d → CH.HasDirectedCycleAtMost G n q)
    (G : CH.Digraph) (loops : CH.Loopless G N) (degree : CH.MinOutdegreeAtLeast G N D) :
    CH.HasDirectedCycleAtMost G N q :=
  cycle_of_restriction sub (top G (fun u hu => loops u (hu.trans_le sub)) (restrict_degree sub cover degree))

end CH.CompromiseGeneric.OrderExtension
