import checkpoints.compromise_generic_20261201.cg_PairedRoots

namespace CH.CompromiseGeneric.MaxRoot
open Finset CH.CompromiseSeven
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

/-- If every head of a vertex in S belongs to S or T, small-set induction
bounds the absolute size of S in terms of the number of available exits. -/
theorem size_of_exits {d : ℕ} (reg : ∀ x, (outN A x).card=d) (small : SmallUpTo A d)
    (S T : Finset V) (live : S.Nonempty) (width : S.card≤d)
    (closed : ∀ x∈S, outN A x ⊆ S∪T) : 3*(d-T.card)<S.card := by
  obtain ⟨u,hu,low⟩ := small S live width
  have incl : outN A u ⊆ (outN A u∩S)∪T := by
    intro x hx
    rcases mem_union.mp (closed u hu hx) with hs|ht
    · exact mem_union_left _ (mem_inter.mpr ⟨hx,hs⟩)
    · exact mem_union_right _ ht
  have cap := (card_le_card incl).trans (card_union_le ..)
  rw [reg] at cap
  have := card_pos.mpr live
  omega

end CH.CompromiseGeneric.MaxRoot

namespace CH.CompromiseGeneric.Tagged
open Finset CH.CompromiseSeven MaxRoot
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A] {s : Frame} {y a : V}

/-- The heads of the second root neutral to the first can leave that class
only through neutrals of the second root. This bounds both parts of its row. -/
theorem Context.paired_interval (H : Context A s y) (narrow : s.z<s.d) (edge : A y a) (full : (inN A a).card=s.h) :
    let t := (outN A y∩outN A a).card
    3*(s.d-s.z)<t ∧ t+3*(s.d-s.z)<s.d := by
  obtain ⟨_,_,_,_,sz,_,_,_,lower,upper⟩ := H.paired_sizes narrow edge full
  let S := neutral A y∩outN A a
  have size : S.card=s.d-(outN A y∩outN A a).card := sz
  have H' := H.at_maximum full
  have live : S.Nonempty := card_pos.mp (by omega)
  have exits (u : V) (hu : u∈S) : outN A u ⊆ S∪neutral A a := by
    obtain ⟨ny,ar⟩ := mem_inter.mp hu
    intro x hx
    have av := row_heads_available H.reg.digon H.reg.triangle a ar hx
    by_cases ax : x∈outN A a
    · apply mem_union_left _
      apply mem_inter.mpr
      refine ⟨(RowReplacement.neutral_iff ..).mpr ⟨?_,?_,?_⟩,ax⟩
      · rintro rfl
        exact H.reg.digon _ _ edge ((mem_outN ..).mp ax)
      · exact H.reg.triangle y a x edge ((mem_outN ..).mp ax)
      · intro yx
        have hit : u∈mark A y true := mem_filter.mpr ⟨ny,Or.inr ⟨x,mem_inter.mpr ⟨hx,(mem_outN ..).mpr yx⟩⟩⟩
        simp [H.zero y H.full] at hit
    · exact mem_union_right _ (mem_sdiff.mpr ⟨av,ax⟩)
  have bound := size_of_exits H.reg.degree H.small S (neutral A a) live (by omega) exits
  rw [H'.neut,size] at bound
  dsimp only
  omega

end CH.CompromiseGeneric.Tagged

/-- info: 'CH.CompromiseGeneric.Tagged.Context.paired_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.Tagged.Context.paired_interval
