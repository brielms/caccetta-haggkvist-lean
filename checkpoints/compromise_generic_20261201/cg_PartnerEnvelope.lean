import checkpoints.compromise_generic_20261201.cg_PartnerProfile
import checkpoints.compromise_generic_20261201.cg_PartnerPaths

namespace CH.CompromiseGeneric.Ports
open Finset CH.CompromiseSeven MaxRoot
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A] {d h : ℕ}

/-- The five observed counts at a lone returning neutral are bounded by the
root's neutral population. No order or degree is fixed. -/
theorem observed_bounds (g : RowReplacement.Regular A d) (small : SmallUpTo A d) (pos : 0<d)
    (ceiling : ∀ (E : V → V → Prop) [DecidableRel E], RowReplacement.Regular E d → ∀ v, (inN E v).card≤h)
    {y x : V} (full : (inN A y).card=h) (single : mark A y true={x}) :
    let p := observed A y x
    0<p.shared ∧ 0<p.paths ∧ 3*(p.paths+p.neutralParents)+2*p.shared+4≤3*(neutral A y).card ∧
      p.paths+p.neutralParents≤p.indegree ∧ p.indegree≤h ∧
      p.shared+p.outgoingParents≤d ∧ d+1≤(neutral A y).card+p.shared+p.outgoingParents := by
  have ret : x∈mark A y true := by simp [single]
  have non := (mem_filter.mp ret).1
  have hit : (outN A x∩outN A y).Nonempty := (mem_filter.mp ret).2.resolve_left (by decide)
  have paths := (partner_paths g small pos ceiling full ret).1
  have bound := budget (fun u e => g.digon u u e e) g.digon g.triangle d g.degree small y x hit
  rw [ite_eq_left (mem_sdiff.mp non).1,←partner_in_available g.digon single] at bound
  have incoming := card_le_card (inter_subset_left (s₁:=inN A x) (s₂:=available A y))
  rw [←partner_in_available g.digon single] at incoming
  have parents := partner_out_parents g non
  exact ⟨card_pos.mpr hit,paths,bound,incoming,ceiling A g x,parents⟩

/-- At the first possible indegree ceiling and within the triangle range,
the number of parents of the partner outside the root's parent class is
at most d-4. At equality the two extremal counts are one common head
and exactly d-2 neutral vertices. -/
theorem first_ceiling_envelope (g : RowReplacement.Regular A d) (small : SmallUpTo A d) (pos : 0<d)
    (order : Fintype.card V≤3*d)
    (ceiling : ∀ (E : V → V → Prop) [DecidableRel E], RowReplacement.Regular E d → ∀ v, (inN E v).card≤d+1)
    {y x : V} (full : (inN A y).card=d+1) (single : mark A y true={x}) :
    let p := observed A y x
    p.paths+p.neutralParents+4≤d ∧ (p.paths+p.neutralParents+4=d →
      p.shared=1 ∧ (neutral A y).card+2=d ∧ Fintype.card V=3*d) := by
  obtain ⟨shared,_,budget,_⟩ := observed_bounds g small pos ceiling full single
  have sizes := partition_sizes (fun u e => g.digon u u e e) g.digon y
  have out := g.degree y
  dsimp only
  omega

end CH.CompromiseGeneric.Ports

/-- info: 'CH.CompromiseGeneric.Ports.first_ceiling_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.Ports.first_ceiling_envelope
