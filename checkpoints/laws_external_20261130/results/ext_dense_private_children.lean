import LeanCH.BR.BRq3Base
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace LeanCH.BR.ExtDensePrivateChildren
open Finset BRq2 BRq3

/-- Once each missed second-shell vertex has two private children, there
is an unmissed row whose available heads cannot meet its degree. -/
theorem private_children_contradiction {D : CH.Digraph} {V B C M : Finset ℕ} {r : ℕ}
    (bsize : B.card = r) (csize : C.card = r) (mn : M.Nonempty)
    (G : ℕ → Finset ℕ) (gc : ∀ b ∈ M, G b ⊆ C) (two : ∀ b ∈ M, 2 ≤ (G b).card)
    (privateRow : ∀ b ∈ M, ∀ c ∈ G b, ∀ y ∈ B, D y c = true → y = b)
    (parent : ∀ b ∈ M, ∀ c ∈ G b, D b c = true) (mb : M ⊆ B)
    (row : ∀ x ∈ B, x ∉ M → outN D V x ⊆ M ∪ C)
    (degree : ∀ x ∈ B, r ≤ (outN D V x).card) : False := by
  classical
  let S := M.biUnion G
  have sub : S ⊆ C := by
    intro c cs
    obtain ⟨y,ym,cy⟩ := mem_biUnion.mp cs
    exact gc y ym cy
  have sc : S.card=∑ b ∈ M, (G b).card := by
    apply card_biUnion
    intro a am b bm ne
    apply disjoint_left.mpr
    intro c ca cb
    exact ne (privateRow b bm c cb a (mb am) (parent a am c ca))
  have mass : 2*M.card ≤ S.card := by
    rw [sc]
    simpa [Nat.mul_comm] using (sum_le_sum two : (∑ _b ∈ M, 2) ≤ ∑ b ∈ M, (G b).card)
  have mpos := card_pos.mpr mn
  have low := card_le_card sub
  obtain ⟨x,xb,xm⟩ : ∃ x ∈ B, x ∉ M := by
    by_contra! cover
    have := card_le_card (show B ⊆ M from cover)
    omega
  have inc : outN D V x ⊆ M ∪ (C \ S) := by
    intro c cx
    rcases mem_union.mp (row x xb xm cx) with cm | cc
    · exact mem_union_left _ cm
    · apply mem_union_right
      refine mem_sdiff.mpr ⟨cc,?_⟩
      intro cs
      obtain ⟨y,ym,cy⟩ := mem_biUnion.mp cs
      exact xm ((privateRow y ym c cy x xb (mem_outN.mp cx).2).symm ▸ ym)
  have cap := (degree x xb).trans ((card_le_card inc).trans (card_union_le _ _))
  have rest := card_sdiff_add_card_eq_card sub
  omega

/-- The two crossing rows put all of B and three vertices of A in the same
radius-two ball. The remaining space forces two private children. -/
theorem two_children {A3 B C ball P : Finset ℕ} {r : ℕ}
    (three : A3.card = 3) (bs : B.card = r) (cs : C.card = r) (limit : ball.card ≤ 2 * r + 1)
    (pc : P ⊆ C) (ab : Disjoint A3 B) (ac : Disjoint A3 C) (bc : Disjoint B C)
    (seenA : A3 ⊆ ball) (seenB : B ⊆ ball) (seenC : C \ P ⊆ ball) : 2 ≤ P.card := by
  have dis : Disjoint (A3 ∪ B) (C \ P) :=
    (Finset.disjoint_union_left.mpr ⟨ac,bc⟩).mono_right sdiff_subset
  have cap := (card_le_card (union_subset (union_subset seenA seenB) seenC)).trans limit
  rw [card_union_of_disjoint dis,card_union_of_disjoint ab] at cap
  have := card_sdiff_add_card_eq_card pc
  omega

#print axioms private_children_contradiction
#print axioms two_children
end LeanCH.BR.ExtDensePrivateChildren
