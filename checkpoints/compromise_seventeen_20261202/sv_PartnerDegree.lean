import checkpoints.compromise_seventeen_20261202.sv_PortFrame

namespace LeanCH.BR.CompromiseSeventeenOrder
open Finset CH.CompromiseGeneric CH.CompromiseSeven
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

theorem deny_partner_degree (g : RowReplacement.Regular A 17) (order : Fintype.card V=51) {y x : V}
    (full : (inN A y).card=18) (single : MaxRoot.mark A y true={x}) {t l h : ℕ}
    (overlap : (outN A x∩outN A y).card=t) (lo : l≤(inN A x).card) (hi : (inN A x).card≤h)
    (cert : Ports.Certificate ⟨17,18,15,1,true⟩ [⟨1,0,1,t,t⟩,⟨1,4,2,l,h⟩]) : False := by
  have ret : x∈MaxRoot.mark A y true := by simp [single]
  have non := (mem_filter.mp ret).1
  refine deny_ports g order full single _ ?_ ?_ cert
  · intro p mem; simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl <;> rfl
  · intro p mem; simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · simpa only [Ports.out_row g.digon,overlap] using And.intro (le_refl t) (le_refl t)
    · simpa only [Ports.indegree g.digon non] using And.intro lo hi

end LeanCH.BR.CompromiseSeventeenOrder

/-- info: 'LeanCH.BR.CompromiseSeventeenOrder.deny_partner_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.CompromiseSeventeenOrder.deny_partner_degree
