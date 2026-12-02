import checkpoints.compromise_generic_20261201.cg_PairedReplay
import checkpoints.compromise_seventeen_20261202.paired.t8.checks

namespace LeanCH.BR.CompromiseSeventeenOrder
open CH.CompromiseGeneric
open PairedCases.n51d17h18t8

theorem overlap_8 : Paired.Certificate ⟨17,18,15⟩ 8 := by
  refine ⟨weights,?_⟩
  intro a b c d ab bc cd hd
  have e := checked ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨d,hd⟩
  change Paired.palette value a b c d=true
  simpa [pass,ab,bc,cd] using e

end LeanCH.BR.CompromiseSeventeenOrder

/-- info: 'LeanCH.BR.CompromiseSeventeenOrder.overlap_8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.CompromiseSeventeenOrder.overlap_8
