import checkpoints.compromise_generic_20261201.cg_SharedRange

namespace CH.CompromiseGeneric.MaxRoot
open Finset CH.CompromiseSeven
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

/-- The number of two-step paths from a maximum root to a returning partner
is positive and has a row-budget upper bound depending on the common heads. -/
theorem partner_paths {d h : ℕ} (g : RowReplacement.Regular A d) (small : SmallUpTo A d) (pos : 0<d)
    (ceiling : ∀ (E : V → V → Prop) [DecidableRel E], RowReplacement.Regular E d → ∀ v, (inN E v).card≤h)
    {y x : V} (full : (inN A y).card=h) (ret : x∈mark A y true) :
    0<(inN A x∩outN A y).card ∧
    3*(inN A x∩outN A y).card+2*(outN A x∩outN A y).card+4≤3*(neutral A y).card := by
  obtain ⟨non,hit⟩ := mem_filter.mp ret
  obtain ⟨m,ym,mx⟩ := RowReplacement.reach_of_ceiling g pos ceiling full non
  have shared : (outN A x∩outN A y).Nonempty := by simpa using hit
  have bound := budget (fun u e => g.digon u u e e) g.digon g.triangle d g.degree small y x shared
  rw [ite_eq_left (mem_sdiff.mp non).1] at bound
  have upper := card_le_card (inter_subset_inter (Subset.refl (inN A x)) (rows_available g.digon y))
  exact ⟨card_pos.mpr ⟨m,mem_inter.mpr ⟨(mem_inN ..).mpr mx,(mem_outN ..).mpr ym⟩⟩,by omega⟩

end CH.CompromiseGeneric.MaxRoot

/-- info: 'CH.CompromiseGeneric.MaxRoot.partner_paths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.MaxRoot.partner_paths
