import checkpoints.compromise_generic_20261201.cg_DeletionWitness
import checkpoints.compromise_generic_20261201.cg_PartialBudget

namespace CH.CompromiseGeneric.MaxRoot
open Finset CH.CompromiseSeven LeanCH.BR.MaximumExclusion LeanCH.BR.BypassRepair
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

/-- A parent of y can cover only a bounded number of neutral vertices
whose outgoing row is disjoint from that of y. -/
theorem parent_capacity {d : ℕ} (g : RowReplacement.Regular A d) (small : SmallUpTo A d)
    {p y : V} (py : A p y) (hit : (outN A p ∩ unmarked A y).Nonempty) :
    3*(inN A p).card + 2*(outN A p ∩ unmarked A y).card + 6*d + 7 ≤ 3*Fintype.card V := by
  let C := outN A p ∩ unmarked A y
  let T := (available A p \ outN A y).erase y
  have yp := (mem_outN ..).mpr py
  have yAv := rows_available g.digon p yp
  have oAv := row_heads_available g.digon g.triangle p yp
  have yy : y∉outN A y := fun h => g.digon _ _ ((mem_outN ..).mp h) ((mem_outN ..).mp h)
  have yt : y∈available A p \ outN A y := mem_sdiff.mpr ⟨yAv,yy⟩
  have sub : C⊆T := by
    intro u hu
    obtain ⟨pu,uy⟩ := mem_inter.mp hu
    obtain ⟨ne,_,yu⟩ := (RowReplacement.neutral_iff ..).mp (mem_sdiff.mp uy).1
    exact mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨rows_available g.digon p pu,fun h => yu ((mem_outN ..).mp h)⟩⟩
  obtain ⟨u,hu,light⟩ := small C hit ((card_le_card inter_subset_left).trans (g.degree p).le)
  obtain ⟨pu,uy⟩ := mem_inter.mp hu
  obtain ⟨non,miss⟩ := mem_sdiff.mp uy
  have rt : outN A u⊆T := by
    intro w hw
    refine mem_erase.mpr ⟨?_,mem_sdiff.mpr ⟨row_heads_available g.digon g.triangle p pu hw,?_⟩⟩
    · rintro rfl
      exact ((RowReplacement.neutral_iff ..).mp non).2.1 ((mem_outN ..).mp hw)
    · exact fun h => miss (mem_filter.mpr ⟨non,Or.inr ⟨w,mem_inter.mpr ⟨hw,h⟩⟩⟩)
  have cap := card_le_card (show outN A u \ C ⊆ T \ C from
    fun _ h => mem_sdiff.mpr ⟨rt (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩)
  have split := card_sdiff_add_card_inter (outN A u) C
  have splitT := card_sdiff_add_card_eq_card sub
  have splitA := card_sdiff_add_card_eq_card oAv
  have erase := card_erase_add_one yt
  change T.card+1=(available A p \ outN A y).card at erase
  have sizes := (partition_sizes (adj:=A) (fun a h => g.digon _ _ h h) g.digon p).2
  rw [g.degree] at split splitA
  change 3*(inN A p).card + 2*C.card + 6*d + 7 ≤ _
  have pos : 0<C.card := card_pos.mpr hit
  omega

/-- One order below the boundary the predecessor rung forces these parent
classes to cover the entire set of neutral rows disjoint from the row of y. -/
theorem covered_below_boundary {d : ℕ} (g : RowReplacement.Regular A d)
    (large : 2≤d) (enough : 2<Fintype.card V) (order : Fintype.card V≤3*(d-1)+2)
    (lower : NoHost 3 (d-1)) (y : V) :
    unmarked A y ⊆ (inN A y).biUnion (fun p => outN A p ∩ unmarked A y) := by
  intro u hu
  have ne := ((RowReplacement.neutral_iff ..).mp (mem_sdiff.mp hu).1).1
  obtain ⟨p,py,pu⟩ := pair_common_parent g.digon g.triangle (fun v => (g.degree v).ge)
    large enough order lower ne.symm
  exact mem_biUnion.mpr ⟨p,(mem_inN ..).mpr py,mem_inter.mpr ⟨(mem_outN ..).mpr pu,hu⟩⟩

end CH.CompromiseGeneric.MaxRoot

/-- info: 'CH.CompromiseGeneric.MaxRoot.parent_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.MaxRoot.parent_capacity
/-- info: 'CH.CompromiseGeneric.MaxRoot.covered_below_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.MaxRoot.covered_below_boundary
