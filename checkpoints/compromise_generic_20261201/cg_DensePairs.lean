import checkpoints.compromise_generic_20261201.cg_RowReplacement
import checkpoints.compromise_generic_20261201.cg_SecondBudget

namespace CH.CompromiseGeneric.MaxRoot
open Finset CH.CompromiseSeven
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A] {d : ℕ}

/-- A common carrier for the heads of two vertices forces an overlap with the
exact inclusion-exclusion lower bound. No forbidden-cycle hypothesis is needed. -/
theorem overlap_in {u v : V} {B : Finset V} (uB : outN A u⊆B) (vB : outN A v⊆B) :
    (outN A u).card+(outN A v).card ≤ B.card+(outN A u ∩ outN A v).card := by
  rw [←card_union_add_card_inter]
  exact Nat.add_le_add_right (card_le_card (union_subset uB vB)) _

theorem comparable_of_shared {u v : V} (distinct : u≠v) (zero : mark A u true=∅)
    (share : (outN A u ∩ outN A v).Nonempty) : A u v ∨ A v u := by
  by_contra! none
  have non := (RowReplacement.neutral_iff u v).mpr ⟨distinct.symm,none.2,none.1⟩
  have common : (outN A v∩outN A u).Nonempty := inter_comm (outN A u) (outN A v) ▸ share
  have member : v∈mark A u true := mem_filter.mpr ⟨non,Or.inr common⟩
  simp [zero] at member

theorem row_overlap (g : RowReplacement.Regular A d) {y u v : V} (hu : u∈outN A y) (hv : v∈outN A y) :
    2*d+1+(inN A y).card ≤ Fintype.card V+(outN A u∩outN A v).card := by
  have h := overlap_in (row_heads_available g.digon g.triangle y hu) (row_heads_available g.digon g.triangle y hv)
  rw [g.degree,g.degree] at h
  have partition := (partition_sizes (fun x e => g.digon x x e e) g.digon y).2
  omega

theorem neutral_overlap (g : RowReplacement.Regular A d) {y u v : V} (zero : mark A y true=∅)
    (hu : u∈neutral A y) (hv : v∈neutral A y) :
    3*d+1 ≤ Fintype.card V+(outN A u∩outN A v).card := by
  have h := overlap_in (neutral_heads y zero hu) (neutral_heads y zero hv)
  have bound : (farSide A y).card ≤ (neutral A y).card+(inN A y).card := card_union_le _ _
  rw [g.degree,g.degree] at h
  obtain ⟨p,q⟩ := partition_sizes (fun x e => g.digon x x e e) g.digon y
  rw [g.degree] at p
  omega

/-- At order at most 3d, a zero-return neutral vertex with zero returns at its
own root is comparable to every other vertex in the neutral class. -/
theorem comparable_neutrals (g : RowReplacement.Regular A d) {y u v : V} (room : Fintype.card V≤3*d)
    (zy : mark A y true=∅) (zu : mark A u true=∅) (hu : u∈neutral A y) (hv : v∈neutral A y)
    (distinct : u≠v) : A u v ∨ A v u := by
  apply comparable_of_shared distinct zu (card_pos.mp ?_)
  have := neutral_overlap g zy hu hv
  omega

end CH.CompromiseGeneric.MaxRoot

/-- info: 'CH.CompromiseGeneric.MaxRoot.comparable_neutrals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.MaxRoot.comparable_neutrals
