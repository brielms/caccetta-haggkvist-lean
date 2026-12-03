import checkpoints.compromise_seventeen_20261202.sv_SoleHead
import checkpoints.compromise_seventeen_20261202.sv_RowParents
import checkpoints.compromise_generic_20261201.cg_PartnerEnvelope

namespace LeanCH.BR.CompromiseSeventeenOrder
open Finset CH.CompromiseGeneric CH.CompromiseSeven
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

def CertifiedBox (ps : List Ports.Port) := Ports.Certificate ⟨17,18,15,1,true⟩ ps

theorem deny_box (g : RowReplacement.Regular A 17) (order : Fintype.card V=51) {y x : V}
    (full : (inN A y).card=18) (single : MaxRoot.mark A y true={x})
    (ps : List Ports.Port) (supported : ∀ p∈ps, Ports.supported p) (table : CertifiedBox ps) :
    ¬(Ports.observed A y x).fits ps := by
  have ret : x∈MaxRoot.mark A y true := by simp [single]
  have non := (mem_filter.mp ret).1
  intro obs
  refine deny_ports g order full single ps (fun p hp => (supported p hp).1) ?_ table
  intro p hp
  rw [Ports.observed_population g.digon non _ (supported p hp)]
  exact obs p hp

theorem profile_constraints (g : RowReplacement.Regular A 17) (order : Fintype.card V=51) {y x : V}
    (full : (inN A y).card=18) (single : MaxRoot.mark A y true={x}) :
    let p := Ports.observed A y x
    p.shared=1 ∧ 1≤p.paths ∧ p.paths+p.neutralParents≤13 ∧
      p.paths≤p.indegree ∧ p.indegree≤18 ∧ 2≤p.outgoingParents ∧ p.outgoingParents≤16 := by
  have ret : x∈MaxRoot.mark A y true := by simp [single]
  have non := (mem_filter.mp ret).1
  have overlap := neutral_overlap_one g order full non
  obtain ⟨live,start,_,total,cap,sum,outgoing⟩ := Ports.observed_bounds g (small17 g) (by decide)
    (fun _ _ g' => ceiling18 g' order) full single
  obtain ⟨room,_⟩ := Ports.first_ceiling_envelope g (small17 g) (by decide) (by omega)
    (fun _ _ g' => ceiling18 g' order) full single
  have part := MaxRoot.partition_sizes (fun u e => g.digon u u e e) g.digon y
  have out := g.degree y
  change (Ports.observed A y x).shared≤1 at overlap
  omega

end LeanCH.BR.CompromiseSeventeenOrder

/-- info: 'LeanCH.BR.CompromiseSeventeenOrder.profile_constraints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.CompromiseSeventeenOrder.profile_constraints
