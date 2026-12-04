import checkpoints.compromise_seventeen_20261202.sv_PortFrame
import checkpoints.compromise_generic_20261201.cg_PartnerPaths

namespace LeanCH.BR.CompromiseSeventeenOrder
open Finset CH.CompromiseGeneric CH.CompromiseSeven
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

theorem deny_row_parents (g : RowReplacement.Regular A 17) (order : Fintype.card V=51) {y x : V}
    (full : (inN A y).card=18) (single : MaxRoot.mark A y true={x}) {t l h : ℕ}
    (overlap : (outN A x∩outN A y).card=t)
    (lo : l≤(inN A x∩outN A y).card) (hi : (inN A x∩outN A y).card≤h)
    (cert : Ports.Certificate ⟨17,18,15,1,true⟩ [⟨1,0,1,t,t⟩,⟨1,0,2,l,h⟩]) : False := by
  refine deny_ports g order full single _ ?_ ?_ cert
  · intro p mem; simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl <;> rfl
  · intro p mem; simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · simpa only [Ports.out_row g.digon,overlap] using And.intro (le_refl t) (le_refl t)
    · simpa only [Ports.in_row g.digon] using And.intro lo hi

theorem row_parent_range (g : RowReplacement.Regular A 17) (order : Fintype.card V=51) {y x : V}
    (full : (inN A y).card=18) (ret : x∈MaxRoot.mark A y true) :
    1≤(inN A x∩outN A y).card ∧ (inN A x∩outN A y).card≤13 := by
  have bounds := MaxRoot.partner_paths g (small17 g) (by decide) (fun _ _ r => ceiling18 r order) full ret
  have live := (MaxRoot.shared_range g (by decide) (fun _ _ r => ceiling18 r order) full ret).1
  have parts := MaxRoot.partition_sizes (fun u e => g.digon u u e e) g.digon y
  have out := g.degree y
  omega

end LeanCH.BR.CompromiseSeventeenOrder

/-- info: 'LeanCH.BR.CompromiseSeventeenOrder.row_parent_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.CompromiseSeventeenOrder.row_parent_range
