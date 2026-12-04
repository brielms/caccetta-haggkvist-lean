import checkpoints.compromise_generic_20261201.cg_PortCounts
import checkpoints.compromise_seventeen_20261202.sv_Ceiling

namespace LeanCH.BR.CompromiseSeventeenOrder
open Finset CH.CompromiseGeneric CH.CompromiseSeven
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

theorem deny_ports (g : RowReplacement.Regular A 17) (order : Fintype.card V=51) {y x : V}
    (full : (inN A y).card=18) (single : MaxRoot.mark A y true={x})
    (ps : List Ports.Port) (src : ∀ p∈ps, p.source=1)
    (obs : ∀ p∈ps, p.low≤Ports.population A y x p ∧ Ports.population A y x p≤p.high)
    (cert : Ports.Certificate ⟨17,18,15,1,true⟩ ps) : False := by
  have part := MaxRoot.partition_sizes (fun u e => g.digon u u e e) g.digon y
  have out := g.degree y
  have z : (MaxRoot.neutral A y).card=15 := by omega
  exact Ports.excludes_single g (small17 g) (fun u => (ceiling18 g order u).trans_eq full.symm)
    (by omega) single ps src obs (by simp [MaxRoot.rootShape,g.degree,full,z,single]) cert

theorem deny_shared_band (g : RowReplacement.Regular A 17) (order : Fintype.card V=51) {y x : V}
    (full : (inN A y).card=18) (single : MaxRoot.mark A y true={x}) {l h : ℕ}
    (lo : l≤(outN A x∩outN A y).card) (hi : (outN A x∩outN A y).card≤h)
    (cert : Ports.Certificate ⟨17,18,15,1,true⟩ [⟨1,0,1,l,h⟩]) : False := by
  refine deny_ports g order full single _ ?_ ?_ cert
  · intro p hp; simp only [List.mem_singleton] at hp; subst p; rfl
  · intro p hp; simp only [List.mem_singleton] at hp; subst p
    simpa only [Ports.out_row g.digon] using And.intro lo hi

end LeanCH.BR.CompromiseSeventeenOrder

/-- info: 'LeanCH.BR.CompromiseSeventeenOrder.deny_shared_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.CompromiseSeventeenOrder.deny_shared_band
