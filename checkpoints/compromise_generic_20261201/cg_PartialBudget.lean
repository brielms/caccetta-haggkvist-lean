import checkpoints.compromise_generic_20261201.cg_SecondBudget
import checkpoints.compromise_generic_20261201.cg_RowReplacement

namespace CH.CompromiseGeneric.MaxRoot
open Finset CH.CompromiseSeven
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

def unmarked (A : V → V → Prop) [DecidableRel A] (y : V) := neutral A y \ mark A y true

theorem confined_unmarked {y u : V} (hu : u∈unmarked A y) : outN A u ⊆ farSide A y := by
  obtain ⟨ne,notmark⟩ := mem_sdiff.mp hu
  intro b hb
  have absent : b∉outN A y := fun yb => notmark (mem_filter.mpr ⟨ne,Or.inr ⟨b,mem_inter.mpr ⟨hb,yb⟩⟩⟩)
  by_cases p : b∈inN A y
  · exact mem_union_right _ p
  apply mem_union_left _
  refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨?_,mem_univ _⟩,p⟩,absent⟩
  rintro rfl
  exact ((RowReplacement.neutral_iff ..).mp ne).2.1 ((mem_outN ..).mp hb)

/-- A single head in the nonreturning part suffices. Parents are counted on
the entire far side, including returning neutrals, at every return count. -/
theorem partial_budget {d : ℕ} (g : RowReplacement.Regular A d) (small : SmallUpTo A d) (y u : V)
    (width : (unmarked A y).card≤d) (hit : (outN A u∩unmarked A y).Nonempty) :
    3*(inN A u∩farSide A y).card+2*(outN A u∩unmarked A y).card+
      (if u∈farSide A y then 4 else 1)+3*d≤3*((neutral A y).card+(inN A y).card) := by
  let C := unmarked A y
  let W := farSide A y
  have sub : C⊆W := fun x hx => mem_union_left _ (mem_sdiff.mp hx).1
  have hd (x : V) (hx : x∈C) : d≤(outN A x∩W).card := by rw [inter_eq_left.mpr (confined_unmarked hx),g.degree]
  have low (Q : Finset V) (cut : Q⊆C) (live : Q.Nonempty) := small Q live ((card_le_card cut).trans width)
  have pack := row_parent_budget (fun v e => g.digon v v e e) g.digon g.triangle C W sub d 3 hd low u hit
  have dis : Disjoint (neutral A y) (inN A y) := disjoint_left.mpr fun _ m p => (mem_sdiff.mp (mem_sdiff.mp m).1).2 p
  have size : W.card=(neutral A y).card+(inN A y).card := card_union_of_disjoint dis
  have pos := card_pos.mpr hit
  change 0<(outN A u∩C).card at pos
  change 3*(inN A u∩W).card+2*(outN A u∩C).card+(if u∈W then 4 else 1)+3*d≤_
  by_cases m : u∈W
  · rw [card_erase_of_mem m,size] at pack
    rw [ite_eq_left m]; omega
  · rw [erase_eq_of_notMem m,size] at pack
    rw [ite_eq_right m]; omega

end CH.CompromiseGeneric.MaxRoot

/-- info: 'CH.CompromiseGeneric.MaxRoot.partial_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.MaxRoot.partial_budget
