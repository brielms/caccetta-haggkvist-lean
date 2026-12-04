import checkpoints.compromise_generic_20261201.cg_InductiveRungs

namespace CH.CompromiseGeneric
open Finset

/-- If each subset of size m contains a vertex with at most t heads in it,
then at least |W|−m+1 members of W have at most t+|W|−m heads in W. -/
theorem small_head_tail {V : Type*} [DecidableEq V] (out : V → Finset V) (W : Finset V)
    {m t : ℕ} (le : m≤W.card)
    (low : ∀ S ⊆ W, S.card=m → ∃ u ∈ S, (out u ∩ S).card≤t) :
    W.card-m+1 ≤ (W.filter fun u => (out u ∩ W).card≤t+(W.card-m)).card := by
  classical
  let L := W.filter fun u => (out u ∩ W).card≤t+(W.card-m)
  change W.card-m+1≤L.card
  by_contra short
  have split := card_sdiff_add_card_eq_card (filter_subset (fun u => (out u ∩ W).card≤t+(W.card-m)) W)
  change (W \ L).card+L.card=W.card at split
  obtain ⟨S,sub,sz⟩ := exists_subset_card_eq (show m≤(W \ L).card by omega)
  have within : S⊆W := sub.trans sdiff_subset
  obtain ⟨u,hu,small⟩ := low S within sz
  have left : (out u ∩ W) \ S ⊆ W \ S := fun v hv =>
    mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hv).1).2,(mem_sdiff.mp hv).2⟩
  have kept : (out u ∩ W) ∩ S = out u ∩ S := by
    ext v
    simp only [mem_inter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,within h.2⟩,h.2⟩⟩
  have count := card_sdiff_add_card_inter (out u ∩ W) S
  have cut := card_le_card left
  rw [card_sdiff_of_subset within,sz] at cut
  rw [kept] at count
  exact (mem_sdiff.mp (sub hu)).2 (mem_filter.mpr ⟨within hu,by omega⟩)

end CH.CompromiseGeneric

/-- info: 'CH.CompromiseGeneric.small_head_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.small_head_tail
