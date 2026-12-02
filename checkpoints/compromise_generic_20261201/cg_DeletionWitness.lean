import checkpoints.compromise_generic_20261201.cg_UniversalSmall

namespace LeanCH.BR.MaximumExclusion
open Finset BRq2 BypassRepair CH.CompromiseGeneric

/-- In any q-free graph, deleting a set that would put the survivors within
a lower rung forces a surviving row to lose more than d-r heads. -/
theorem deletion_witness {G : CH.Digraph} {U B : Finset ℕ} {q d r : ℕ}
    (safe : QFree G U q) (degree : ∀ u∈U, d≤(BRq3.outN G U u).card)
    (lower : NoHost q r) (live : (U\B).Nonempty) (size : (U\B).card≤q*r) :
    ∃ u∈U\B, d<r+((BRq3.outN G U u)∩B).card := by
  classical
  have bad := lower G (U\B) live size (safe.mono_set sdiff_subset)
  push Not at bad
  obtain ⟨u,hu,low⟩ := bad
  have cover : BRq3.outN G U u ⊆ BRq3.outN G (U\B) u ∪ (BRq3.outN G U u∩B) := by
    intro v hv
    by_cases gone : v∈B
    · exact mem_union_right _ (mem_inter.mpr ⟨hv,gone⟩)
    · obtain ⟨within,edge⟩ := BRq3.mem_outN.mp hv
      exact mem_union_left _ (BRq3.mem_outN.mpr ⟨mem_sdiff.mpr ⟨within,gone⟩,edge⟩)
  have total := (card_le_card cover).trans (card_union_le ..)
  have deg := degree u (mem_sdiff.mp hu).1
  exact ⟨u,hu,by omega⟩

open CH.CompromiseSeven

/-- Two deletions suffice one vertex below the triangle boundary. Consequently
every two distinct vertices in a hypothetical counterexample share a parent. -/
theorem pair_common_parent {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]
    {d : ℕ} (di : ∀ u v, A u v → ¬A v u) (tri : ∀ u v w, A u v → A v w → ¬A w u)
    (degree : ∀ u, d≤(outN A u).card) (large : 2≤d) (enough : 2<Fintype.card V)
    (order : Fintype.card V≤3*(d-1)+2) (lower : NoHost 3 (d-1)) {a b : V} (ab : a≠b) :
    ∃ u, A u a ∧ A u b := by
  let B : Finset V := {a,b}
  let S := univ\B
  have two : B.card=2 := by simp [B,ab]
  have sizes := card_sdiff_add_card_eq_card (subset_univ B)
  change S.card+B.card=Fintype.card V at sizes
  obtain ⟨u,_,low⟩ := light_on_induced A di tri lower S (card_pos.mp (by omega)) (by omega)
  have split : outN A u ⊆ (outN A u∩S)∪(outN A u∩B) := by
    intro v hv
    by_cases m : v∈B
    · exact mem_union_right _ (mem_inter.mpr ⟨hv,m⟩)
    · exact mem_union_left _ (mem_inter.mpr ⟨hv,mem_sdiff.mpr ⟨mem_univ _,m⟩⟩)
  have count := (card_le_card split).trans (card_union_le ..)
  have deg := degree u
  have all : outN A u∩B=B := eq_of_subset_of_card_le inter_subset_right (by omega)
  have both (v : V) (hv : v∈B) : A u v := (mem_outN ..).mp (mem_inter.mp (all.symm ▸ hv)).1
  exact ⟨u,both a (by simp [B]),both b (by simp [B])⟩

end LeanCH.BR.MaximumExclusion

/-- info: 'LeanCH.BR.MaximumExclusion.pair_common_parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.MaximumExclusion.pair_common_parent
