import checkpoints.compromise_seventeen_20261202.sv_SharedTwo
import checkpoints.compromise_seventeen_20261202.sv_PartnerDegree
import checkpoints.compromise_seventeen_20261202.compact.two0_13.checks
import checkpoints.compromise_seventeen_20261202.compact.two14_18.checks

namespace LeanCH.BR.CompromiseSeventeenOrder
open Finset CH.CompromiseGeneric CH.CompromiseSeven
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

theorem excludes_two_heads (g : RowReplacement.Regular A 17) (order : Fintype.card V=51) {y x : V}
    (full : (inN A y).card=18) (single : MaxRoot.mark A y true={x}) (two : (outN A x∩outN A y).card=2) : False := by
  rcases le_or_gt (inN A x).card 13 with low|high
  · apply deny_partner_degree g order full single two (Nat.zero_le _) low
    exact ⟨Compact.n51_d17_h18_r1_p1_0_1_2_2_p1_4_2_0_13.weights,Compact.n51_d17_h18_r1_p1_0_1_2_2_p1_4_2_0_13.portWeights,
      Compact.n51_d17_h18_r1_p1_0_1_2_2_p1_4_2_0_13.factors,Compact.n51_d17_h18_r1_p1_0_1_2_2_p1_4_2_0_13.checked⟩
  · apply deny_partner_degree g order full single two high (ceiling18 g order x)
    exact ⟨Compact.n51_d17_h18_r1_p1_0_1_2_2_p1_4_2_14_18.weights,Compact.n51_d17_h18_r1_p1_0_1_2_2_p1_4_2_14_18.portWeights,
      Compact.n51_d17_h18_r1_p1_0_1_2_2_p1_4_2_14_18.factors,Compact.n51_d17_h18_r1_p1_0_1_2_2_p1_4_2_14_18.checked⟩

theorem neutral_overlap_one (g : RowReplacement.Regular A 17) (order : Fintype.card V=51) {y x : V}
    (full : (inN A y).card=18) (non : x∈MaxRoot.neutral A y) : (outN A x∩outN A y).card≤1 := by
  by_contra! many
  have ret : x∈MaxRoot.mark A y true := mem_filter.mpr ⟨non,Or.inr (card_pos.mp (by omega))⟩
  have cap := shared_at_most_two g order full ret
  have size := at_most_one g order y full
  have pos := card_pos.mpr (show (MaxRoot.mark A y true).Nonempty from ⟨x,ret⟩)
  obtain ⟨v,hv⟩ := card_eq_one.mp (show (MaxRoot.mark A y true).card=1 by omega)
  rw [hv,mem_singleton] at ret
  subst v
  exact excludes_two_heads g order full hv (by omega)

theorem sole_common_head [Nonempty V] (g : RowReplacement.Regular A 17) (order : Fintype.card V=51) :
    ∃ y x w, (inN A y).card=18 ∧ MaxRoot.mark A y true={x} ∧ outN A x∩outN A y={w} := by
  obtain ⟨y,x,full,ret,which⟩ := common_head_alternatives g order
  have one := which.resolve_right (excludes_two_heads g order full ret)
  obtain ⟨w,hw⟩ := card_eq_one.mp one
  exact ⟨y,x,w,full,ret,hw⟩

end LeanCH.BR.CompromiseSeventeenOrder

/-- info: 'LeanCH.BR.CompromiseSeventeenOrder.sole_common_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.CompromiseSeventeenOrder.sole_common_head
