import checkpoints.compromise_generic_20261201.cg_CommonHeadCarrier
import checkpoints.compromise_generic_20261201.cg_PartnerEnvelope

namespace CH.CompromiseGeneric.MaxRoot
open Finset CH.CompromiseSeven
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A] {d : ℕ}

/-- If the available parents exhaust the common head's omission allowance,
its entire outgoing row is forced. -/
theorem row_of_tight_carrier (g : RowReplacement.Regular A d) {y x w : V}
    (non : x∈neutral A y) (yw : A y w) (xw : A x w)
    (tight : (inN A x∩available A y).card+2=(neutral A y).card) :
    outN A w=eligible_heads A y x w := by
  obtain ⟨within,slack⟩ := common_head_complement g non yw xw
  have total := card_sdiff_add_card_eq_card within
  exact eq_of_subset_of_card_le within (by omega)

/-- At the first ceiling a partner attaining the path bound has no parents
among the other neutrals. Its unique common head points to all of them,
and its outgoing row is determined on every vertex. -/
theorem saturated_partner (g : RowReplacement.Regular A d) (small : SmallUpTo A d) (pos : 0<d)
    (order : Fintype.card V≤3*d)
    (ceiling : ∀ (E : V → V → Prop) [DecidableRel E], RowReplacement.Regular E d → ∀ v, (inN E v).card≤d+1)
    {y x : V} (full : (inN A y).card=d+1) (single : mark A y true={x})
    (tight : (inN A x∩outN A y).card+4=d) :
    (inN A x∩unmarked A y)=∅ ∧ ∃ w, outN A x∩outN A y={w} ∧
      outN A w=eligible_heads A y x w ∧ unmarked A y⊆outN A w := by
  obtain ⟨bound,eqcase⟩ := Ports.first_ceiling_envelope g small pos order ceiling full single
  dsimp only [Ports.observed] at bound eqcase
  have b0 : (inN A x∩unmarked A y).card=0 := by omega
  obtain ⟨shr,z,_⟩ := eqcase (by omega)
  obtain ⟨w,one⟩ := card_eq_one.mp shr
  have hw : w∈outN A x∩outN A y := by simp [one]
  obtain ⟨xw,yw⟩ := mem_inter.mp hw
  have non := (mem_filter.mp (show x∈mark A y true by simp [single])).1
  have par := Ports.partner_in_available g.digon single
  have row := row_of_tight_carrier g non ((mem_outN ..).mp yw) ((mem_outN ..).mp xw) (by omega)
  have empty := card_eq_zero.mp b0
  refine ⟨empty,w,one,row,?_⟩
  intro v hv
  obtain ⟨vz,un⟩ := mem_sdiff.mp hv
  rw [row]
  apply mem_sdiff.mpr
  refine ⟨mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,(mem_sdiff.mp vz).1⟩⟩,?_⟩
  · rintro rfl; exact (mem_sdiff.mp vz).2 yw
  · rintro rfl; exact un (by simp [single])
  · intro inc
    have hit := mem_inter.mpr (And.intro inc hv)
    exact (notMem_empty v) (empty ▸ hit)

end CH.CompromiseGeneric.MaxRoot

/-- info: 'CH.CompromiseGeneric.MaxRoot.saturated_partner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.MaxRoot.saturated_partner
