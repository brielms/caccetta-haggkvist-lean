import OAI.Combinatorics.SecondNeighborhood.Main
import checkpoints.ch3_through_47.PathLift

/-! # Separate masks for the two diagonals of a conflict

The root pairs need not be the edges of the transition relation.
This lets the two ends of a root have different numbers of copies.
-/

set_option autoImplicit false
namespace LeanCH.CH3Through47.PathPrune
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {i j y : V} {E F S U : Finset (V × V)}

open OAI.SeymourSecondNeighborhood.Pruning

/-- The first and third points of a two-step path, restricted to a mask. -/
def ends (D : V → V → Prop) [DecidableRel D] (E U : Finset (V × V)) : Finset (V × V) :=
  E.filter fun p => ∃ j, (p.1, j) ∈ U ∧ D j p.2

lemma mem_ends : (i, y) ∈ ends D E U ↔ (i, y) ∈ E ∧ ∃ j, (i, j) ∈ U ∧ D j y :=
  mem_filter

/-- For roots in `S`, the two diagonals of every conflict fit the two masks. -/
def Corners (D : V → V → Prop) (S E F : Finset (V × V)) : Prop :=
  ∀ i j k l, (i, j) ∈ S → (k, l) ∈ S → D j k → D l i → (k, i) ∈ E ∧ (j, l) ∈ F

private def swapSet (S : Finset (V × V)) := S.map (Equiv.prodComm V V).toEmbedding

omit [Fintype V] [DecidableEq V] in
private lemma swap_mem : (i, j) ∈ swapSet S ↔ (j, i) ∈ S := mem_map_equiv

omit [Fintype V] [DecidableEq V] in
private lemma swap_card (S : Finset (V × V)) : (swapSet S).card = S.card := card_map _

theorem prune_corners (h : Corners D S E F) (sym : ∀ i j, (i, j) ∈ E → (j, i) ∈ E) :
    ∃ U W, U ⊆ S ∧ W ⊆ S ∧
      2 * S.card + (ends D E U).card + (ends D E W).card ≤
        E.card + F.card + U.card + W.card := by
  obtain ⟨L, R, p⟩ := pruning D (swapSet S) S
  have corners : H D (swapSet S) S ⊆ F := by
    rintro ⟨j, l⟩ t
    obtain ⟨k, i, ji, kl, jk, li⟩ := mem_H.mp t
    exact (h i j k l (swap_mem.mp ji) kl jk li).2
  let Z := uncoveredZ D (swapSet S) S L R
  have hz : Z ⊆ E := by
    rintro ⟨k, i⟩ t
    obtain ⟨j, l, ji, kl, jk, li⟩ := mem_Z.mp (mem_uncoveredZ.mp t).1
    exact (h i j k l (swap_mem.mp ji) kl jk li).1
  let A := swapSet (ends D E (swapSet L))
  let B := ends D E R
  have a : A ⊆ leftImage D L := by
    rintro ⟨k, i⟩ t
    obtain ⟨_, j, ij, jk⟩ := mem_ends.mp (swap_mem.mp t)
    exact mem_leftImage.mpr ⟨j, swap_mem.mp ij, jk⟩
  have b : B ⊆ rightImage D R := by
    rintro ⟨k, i⟩ t
    obtain ⟨_, l, kl, li⟩ := mem_ends.mp t
    exact mem_rightImage.mpr ⟨l, kl, li⟩
  have ae : A ⊆ E := fun ⟨_, _⟩ t => sym _ _ (mem_ends.mp (swap_mem.mp t)).1
  have be : B ⊆ E := filter_subset _ _
  have dis : Disjoint A B := (conflictFree_iff_disjoint.mp p.no_conflicts).mono a b
  have no : Disjoint (A ∪ B) Z := by
    apply disjoint_left.mpr
    intro t ht hZ
    exact (mem_uncoveredZ.mp hZ).2 ((mem_union.mp ht).imp (fun x => a x) (fun x => b x))
  have space := card_le_card (union_subset (union_subset ae be) hz)
  rw [card_union_of_disjoint no, card_union_of_disjoint dis,
    show A = swapSet (ends D E (swapSet L)) from rfl, swap_card] at space
  refine ⟨swapSet L, R, fun ⟨_, _⟩ t => swap_mem.mp (p.subset_left (swap_mem.mp t)),
    p.subset_right, ?_⟩
  have lc := card_sdiff_add_card_eq_card p.subset_left
  rw [swap_card] at lc
  have rc := card_sdiff_add_card_eq_card p.subset_right
  have del := p.deletion_bound
  have corner := card_le_card corners
  rw [swap_card]
  change (ends D E (swapSet L)).card + (ends D E R).card +
    (uncoveredZ D (swapSet S) S L R).card ≤ E.card at space
  omega

end
end LeanCH.CH3Through47.PathPrune
