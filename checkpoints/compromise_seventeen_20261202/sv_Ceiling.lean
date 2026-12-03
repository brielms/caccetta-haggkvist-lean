import checkpoints.compromise_seventeen_20261202.sv_Order50
import checkpoints.compromise_generic_20261201.cg_UniformCeiling

namespace LeanCH.BR.CompromiseSeventeenOrder
open CH.CompromiseGeneric CH.CompromiseSeven
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

theorem small17 (g : RowReplacement.Regular A 17) : SmallUpTo A 17 :=
  MaximumExclusion.universal_small A g.digon g.triangle (fun k hp hk =>
    MaximumExclusion.noHost_of_rung (by decide) (lower_eight k hp (hk.trans (by decide))))

theorem ceiling18 (g : RowReplacement.Regular A 17) (order : Fintype.card V=51) (u : V) : (inN A u).card≤18 :=
  MaximumExclusion.ceiling_of_pooled g order (by decide) (by decide) (small17 g) (fun _ _ => high_top) u

end LeanCH.BR.CompromiseSeventeenOrder

/-- info: 'LeanCH.BR.CompromiseSeventeenOrder.ceiling18' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.CompromiseSeventeenOrder.ceiling18
