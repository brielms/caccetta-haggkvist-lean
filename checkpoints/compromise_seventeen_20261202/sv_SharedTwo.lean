import checkpoints.compromise_generic_20261201.cg_SharedRange
import checkpoints.compromise_seventeen_20261202.sv_Positive
import checkpoints.compromise_seventeen_20261202.sv_Band3_4
import checkpoints.compromise_seventeen_20261202.sv_Band5_8
import checkpoints.compromise_seventeen_20261202.sv_Band9_16

namespace LeanCH.BR.CompromiseSeventeenOrder
open Finset CH.CompromiseGeneric CH.CompromiseSeven
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

theorem shared_at_most_two (g : RowReplacement.Regular A 17) (order : Fintype.card V=51) {y x : V}
    (full : (inN A y).card=18) (ret : x∈MaxRoot.mark A y true) :
    (outN A x∩outN A y).card≤2 := by
  have size := at_most_one g order y full
  have pos := card_pos.mpr (show (MaxRoot.mark A y true).Nonempty from ⟨x,ret⟩)
  obtain ⟨v,hv⟩ := card_eq_one.mp (show (MaxRoot.mark A y true).card=1 by omega)
  rw [hv,mem_singleton] at ret
  subst v
  have range := MaxRoot.shared_range g (by decide) (fun _ _ r => ceiling18 r order) full
    (show x∈MaxRoot.mark A y true by simp [hv])
  by_contra! above
  rcases le_or_gt (outN A x∩outN A y).card 4 with a | a
  · exact excludes_shared_3_4 g order full hv above a
  rcases le_or_gt (outN A x∩outN A y).card 8 with b | b
  · exact excludes_shared_5_8 g order full hv a b
  exact excludes_shared_9_16 g order full hv b (by omega)

theorem common_head_alternatives [Nonempty V] (g : RowReplacement.Regular A 17) (order : Fintype.card V=51) :
    ∃ y x, (inN A y).card=18 ∧ MaxRoot.mark A y true={x} ∧
      ((outN A x∩outN A y).card=1 ∨ (outN A x∩outN A y).card=2) := by
  obtain ⟨y,x,full,hx⟩ := single_maximum g order
  have ret : x∈MaxRoot.mark A y true := by simp [hx]
  have upper := shared_at_most_two g order full ret
  have lower := (MaxRoot.shared_range g (by decide) (fun _ _ r => ceiling18 r order) full ret).1
  exact ⟨y,x,full,hx,by omega⟩

end LeanCH.BR.CompromiseSeventeenOrder

/-- info: 'LeanCH.BR.CompromiseSeventeenOrder.common_head_alternatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.CompromiseSeventeenOrder.common_head_alternatives
