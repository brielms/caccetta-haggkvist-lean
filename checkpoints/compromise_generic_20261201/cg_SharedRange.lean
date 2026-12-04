import checkpoints.compromise_generic_20261201.cg_RowReplacement

namespace CH.CompromiseGeneric.MaxRoot
open Finset CH.CompromiseSeven
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

/-- A forward two-step path through a row supplies an explicit head which
cannot belong to the target's row, at any digon-free cutoff. -/
theorem overlap_lt_of_reach (di : ∀ u v, A u v → ¬A v u) {y x : V} (reach : ∃ a, A y a ∧ A a x) :
    (outN A x∩outN A y).card<(outN A y).card := by
  obtain ⟨a,ya,ax⟩ := reach
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_right,?_⟩
  intro eq
  have aR : a∈outN A x∩outN A y := by rw [eq]; exact (mem_outN ..).mpr ya
  exact di _ _ ax ((mem_outN ..).mp (mem_inter.mp aR).1)

theorem shared_range {d h : ℕ} (g : RowReplacement.Regular A d) (pos : 0<d)
    (ceiling : ∀ (E : V → V → Prop) [DecidableRel E], RowReplacement.Regular E d → ∀ v, (inN E v).card≤h)
    {y x : V} (full : (inN A y).card=h) (ret : x∈mark A y true) :
    0<(outN A x∩outN A y).card ∧ (outN A x∩outN A y).card<d := by
  obtain ⟨neutral_,shared⟩ := mem_filter.mp ret
  have hit : (outN A x∩outN A y).Nonempty := by simpa using shared
  exact ⟨card_pos.mpr hit,(g.degree y) ▸ overlap_lt_of_reach g.digon (RowReplacement.reach_of_ceiling g pos ceiling full neutral_)⟩

end CH.CompromiseGeneric.MaxRoot

/-- info: 'CH.CompromiseGeneric.MaxRoot.shared_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.MaxRoot.shared_range
