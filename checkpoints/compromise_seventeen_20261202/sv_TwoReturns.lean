import checkpoints.compromise_seventeen_20261202.compact.r2.checks
import checkpoints.compromise_generic_20261201.cg_ReturnCertificates

namespace LeanCH.BR.CompromiseSeventeenOrder
open CH.CompromiseGeneric CH.CompromiseSeven

theorem two_returns : MaxRoot.ReturnCertificate ⟨17,18,15,2,true⟩ :=
  Or.inr ⟨Compact.n51_d17_h18_r2.weights,Compact.n51_d17_h18_r2.factors,Compact.n51_d17_h18_r2.checked⟩

theorem excludes_two_returns {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]
    (g : RowReplacement.Regular A 17) (small : SmallUpTo A 17) (order : Fintype.card V=51)
    (y : V) (max : ∀ u, (inN A u).card≤18) (full : (inN A y).card=18)
    (two : (MaxRoot.mark A y true).card=2) : False := by
  have part := MaxRoot.partition_sizes (fun u e => g.digon u u e e) g.digon y
  have out := g.degree y
  have z : (MaxRoot.neutral A y).card=15 := by omega
  exact MaxRoot.excludes_return g small y (fun u => (max u).trans_eq full.symm) (by omega)
    (s:=⟨17,18,15,2,true⟩) (by simp [MaxRoot.rootShape,g.degree,full,z,two]) two_returns

end LeanCH.BR.CompromiseSeventeenOrder

/-- info: 'LeanCH.BR.CompromiseSeventeenOrder.excludes_two_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.CompromiseSeventeenOrder.excludes_two_returns
