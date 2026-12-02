import checkpoints.compromise_generic_20261201.cg_PartialBudget
import checkpoints.compromise_generic_20261201.cg_StarRoot

namespace CH.CompromiseGeneric.MaxRoot
open Finset CH.CompromiseSeven
variable {V : Type*} [DecidableEq V]

/-- A numerical tail bound with free cutoff q. If each member of B has
at most k missing heads in R, small-set induction on B bounds its size. -/
theorem dense_tail {q k : ℕ} (out : V → Finset V) {B R : Finset V} (sub : B⊆R)
    (large : ∀ u∈B, R.card≤(out u∩R).card+k)
    (small : ∃ u∈B, q*(out u∩B).card<B.card) : q*B.card<B.card+q*k := by
  obtain ⟨u,hu,low⟩ := small
  have incl : (out u∩R)\B⊆R\B := fun x hx => mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hx).1).2,(mem_sdiff.mp hx).2⟩
  have cut := card_le_card incl
  rw [card_sdiff_of_subset sub] at cut
  have identity : (out u∩R)∩B=out u∩B := by
    ext x; simp only [mem_inter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,sub h.2⟩,h.2⟩⟩
  have split := card_sdiff_add_card_inter (out u∩R) B
  rw [identity] at split
  have hi := large u hu
  have subcard := card_le_card sub
  have raised := Nat.mul_le_mul_left q (show B.card≤(out u∩B).card+k by omega)
  rw [Nat.mul_add] at raised
  omega

variable [Fintype V] {A : V → V → Prop} [DecidableRel A] {d : ℕ}

def missingRows (A : V → V → Prop) [DecidableRel A] (y : V) :=
  (outN A y).filter fun u => outN A u∩unmarked A y=∅

theorem only_row_or_mark (g : RowReplacement.Regular A d) {y u : V} (bad : u∈missingRows A y) :
    outN A u⊆(outN A y).erase u∪mark A y true := by
  obtain ⟨row,miss⟩ := mem_filter.mp bad
  intro v hv
  have av := row_heads_available g.digon g.triangle y row hv
  by_cases r : v∈outN A y
  · apply mem_union_left _
    exact mem_erase.mpr ⟨by rintro rfl; have e := (mem_outN ..).mp hv; exact g.digon _ _ e e,r⟩
  · apply mem_union_right _
    by_contra nm
    have z : v∈unmarked A y := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨av,r⟩,nm⟩
    exact notMem_empty v (miss ▸ (mem_inter.mpr ⟨hv,z⟩ : v∈outN A u∩unmarked A y))

theorem missing_rows_bound (g : RowReplacement.Regular A d) (small : SmallUpTo A d) (y : V)
    (live : (missingRows A y).Nonempty) : 2*(missingRows A y).card<3*(mark A y true).card := by
  let B := missingRows A y
  let R := outN A y
  have sub : B⊆R := filter_subset _ _
  have width : B.card≤d := (card_le_card sub).trans_eq (g.degree y)
  obtain ⟨b,hb,low⟩ := small B live width
  have positive := card_pos.mpr live
  have big (u : V) (hu : u∈B) : R.card≤(outN A u∩R).card+(mark A y true).card := by
    have cover : outN A u⊆(outN A u∩R)∪mark A y true := by
      intro v hv
      rcases mem_union.mp (only_row_or_mark g hu hv) with r|m
      · exact mem_union_left _ (mem_inter.mpr ⟨hv,mem_of_mem_erase r⟩)
      · exact mem_union_right _ m
    have upper := (card_le_card cover).trans (card_union_le ..)
    rwa [g.degree,←g.degree y] at upper
  have sm : ∃ u∈B, 3*(outN A u∩B).card<B.card := ⟨b,hb,by change 0<B.card at positive; omega⟩
  have bound := dense_tail (outN A) sub big sm
  change 2*B.card<3*(mark A y true).card
  omega

/-- With exactly one returning neutral, an exceptional row sees every other
row and that returning neutral. Its complete outgoing set is determined. -/
theorem single_missing_row (g : RowReplacement.Regular A d) {y u : V} (bad : u∈missingRows A y)
    (one : (mark A y true).card=1) : outN A u=(outN A y).erase u∪mark A y true := by
  apply eq_of_subset_of_card_le (only_row_or_mark g bad)
  have cap := card_union_le ((outN A y).erase u) (mark A y true)
  rw [card_erase_of_mem (mem_filter.mp bad).1,g.degree,one] at cap
  rw [g.degree]
  have pos := card_pos.mpr (show (outN A y).Nonempty from ⟨u,(mem_filter.mp bad).1⟩)
  rw [g.degree] at pos
  omega

end CH.CompromiseGeneric.MaxRoot

/-- info: 'CH.CompromiseGeneric.MaxRoot.missing_rows_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.MaxRoot.missing_rows_bound
