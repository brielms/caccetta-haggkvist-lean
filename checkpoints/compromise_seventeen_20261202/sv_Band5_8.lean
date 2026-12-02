import checkpoints.compromise_seventeen_20261202.sv_PortFrame
import checkpoints.compromise_seventeen_20261202.compact.band5_8.checks

namespace LeanCH.BR.CompromiseSeventeenOrder
open CH.CompromiseGeneric CH.CompromiseSeven
open Compact.n51_d17_h18_r1_p1_0_1_5_8

theorem shared_5_8 : Ports.Certificate ⟨17,18,15,1,true⟩ [⟨1,0,1,5,8⟩] :=
  ⟨weights,portWeights,factors,checked⟩

theorem excludes_shared_5_8 {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]
    (g : RowReplacement.Regular A 17) (order : Fintype.card V=51) {y x : V}
    (full : (inN A y).card=18) (single : MaxRoot.mark A y true={x})
    (lo : 5≤(outN A x∩outN A y).card) (hi : (outN A x∩outN A y).card≤8) : False :=
  deny_shared_band g order full single lo hi shared_5_8

end LeanCH.BR.CompromiseSeventeenOrder

/-- info: 'LeanCH.BR.CompromiseSeventeenOrder.excludes_shared_5_8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.CompromiseSeventeenOrder.excludes_shared_5_8
