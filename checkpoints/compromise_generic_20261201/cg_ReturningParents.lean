import checkpoints.compromise_generic_20261201.cg_CompleteParents
import checkpoints.compromise_generic_20261201.cg_RootColours

namespace CH.CompromiseGeneric.MaxRoot
open Finset CH.CompromiseSeven
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

/-- Common heads witness a return unless the two sources are adjacent. -/
theorem adjacent_of_no_returns {y a b : V} (az : mark A a true=∅) (diff : a≠b)
    (ay : A a y) (by' : A b y) : A a b ∨ A b a := by
  by_contra! h
  have neutral' : b∈neutral A a := by
    simp only [neutral,available,mem_sdiff,mem_erase,mem_univ,and_true,mem_inN,mem_outN]
    exact ⟨⟨diff.symm,h.2⟩,h.1⟩
  have hh : (outN A b ∩ outN A a).Nonempty :=
    ⟨y,mem_inter.mpr ⟨(mem_outN ..).mpr by',(mem_outN ..).mpr ay⟩⟩
  have member : b∈mark A a true := mem_filter.mpr ⟨neutral',Or.inr hh⟩
  simp only [az,notMem_empty] at member

/-- A semicomplete subset of parents costs at least its size in outgoing arcs
at its dominant member, counting the common head as well. -/
theorem complete_parents_le {d : ℕ} (cap : ∀ u, (outN A u).card ≤ d)
    (lo : ∀ u, ¬A u u) (tri : ∀ a b c, A a b → A b c → ¬A c a)
    {y : V} {S : Finset V} (sub : S⊆inN A y)
    (complete : ∀ a ∈ S, ∀ b ∈ S, a≠b → A a b ∨ A b a) : S.card ≤ d := by
  by_cases live : S.Nonempty
  · obtain ⟨p,hp,beats⟩ := LeanCH.BR.ParentPacking.dominant_of_complete live complete
      (fun a _ b _ c _ => tri a b c)
    have no : y∉S := fun h => lo y ((mem_inN ..).mp (sub h))
    have cover : insert y (S.erase p) ⊆ outN A p := by
      intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · exact (mem_outN ..).mpr ((mem_inN ..).mp (sub hp))
      · obtain ⟨diff,mem⟩ := mem_erase.mp hx
        exact (mem_outN ..).mpr (beats x mem diff)
    have count := (card_le_card cover).trans (cap p)
    rw [card_insert_of_notMem (fun h => no (mem_of_mem_erase h)),card_erase_of_mem hp] at count
    omega
  · simp [not_nonempty_iff_eq_empty.mp live]

/-- If h>d, at least h−d+1 distinct parents of that vertex have a returning
neutral at their own roots. No regularity or small-set induction is used. -/
theorem returning_parents_lower {d : ℕ} (cap : ∀ u, (outN A u).card≤d)
    (lo : ∀ u, ¬A u u) (tri : ∀ a b c, A a b → A b c → ¬A c a)
    (y : V) (rich : d<(inN A y).card) :
    (inN A y).card+1 ≤ d+((inN A y).filter fun a => (mark A a true).Nonempty).card := by
  classical
  let P := inN A y
  let Z := P.filter fun a => mark A a true=∅
  have sub : Z⊆P := filter_subset _ _
  have adjacent {a b : V} (ha : a∈Z) (hb : b∈P) (diff : a≠b) : A a b ∨ A b a :=
    adjacent_of_no_returns (mem_filter.mp ha).2 diff ((mem_inN ..).mp (sub ha)) ((mem_inN ..).mp hb)
  have bound := complete_parents_le cap lo tri sub (fun _ ha _ hb => adjacent ha (sub hb))
  have size := card_sdiff_add_card_eq_card sub
  have live : (P\Z).Nonempty := card_pos.mp (by change d<P.card at rich; omega)
  obtain ⟨b,mb⟩ := live
  obtain ⟨bp,bz⟩ := mem_sdiff.mp mb
  have bd := complete_parents_le cap lo tri (insert_subset bp sub) (S:=insert b Z) (by
    intro a ha c hc diff
    rcases mem_insert.mp ha with rfl|az
    · exact (adjacent ((mem_insert.mp hc).resolve_left (Ne.symm diff)) bp diff.symm).symm
    · rcases mem_insert.mp hc with rfl|cz
      · exact adjacent az bp diff
      · exact adjacent az (sub cz) diff)
  rw [card_insert_of_notMem bz] at bd
  have ident : P\Z=P.filter fun a => (mark A a true).Nonempty := by
    ext a
    simp only [Z,mem_sdiff,mem_filter,Finset.nonempty_iff_ne_empty]
    tauto
  change P.card+1 ≤ d+(P.filter fun a => (mark A a true).Nonempty).card
  rw [← ident]
  omega

end CH.CompromiseGeneric.MaxRoot

/-- info: 'CH.CompromiseGeneric.MaxRoot.returning_parents_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.MaxRoot.returning_parents_lower
