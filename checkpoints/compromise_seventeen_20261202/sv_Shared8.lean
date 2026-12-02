import checkpoints.compromise_seventeen_20261202.sv_Ceiling
import checkpoints.compromise_seventeen_20261202.compact.fixed8.checks
import checkpoints.compromise_generic_20261201.cg_FixedPartnerReplay

namespace LeanCH.BR.CompromiseSeventeenOrder
open Finset CH.CompromiseGeneric CH.CompromiseSeven
open Compact.n51_d17_h18_r1_t8
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

theorem excludes_shared_eight (g : RowReplacement.Regular A 17) (order : Fintype.card V=51)
    (y x : V) (full : (inN A y).card=18) (single : MaxRoot.mark A y true={x})
    (eight : (outN A x∩outN A y).card=8) : False := by
  have part := MaxRoot.partition_sizes (fun u e => g.digon u u e e) g.digon y
  have out := g.degree y
  have z : (MaxRoot.neutral A y).card=15 := by omega
  have frame : MaxRoot.rootShape A y true=shape := by simp [MaxRoot.rootShape,shape,g.degree,full,z,single]
  refine FixedPartner.excludes g (small17 g) y (fun u => (ceiling18 g order u).trans_eq full.symm)
    (by omega) 8 ?_ weights shared factors ?_
  · intro u hu; rw [single,mem_singleton] at hu; simpa only [hu] using eight
  · simpa only [frame] using checked

end LeanCH.BR.CompromiseSeventeenOrder

/-- info: 'LeanCH.BR.CompromiseSeventeenOrder.excludes_shared_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.CompromiseSeventeenOrder.excludes_shared_eight
