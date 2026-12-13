import checkpoints.direct_capstone.DirectCH.RankStep

/-! # Two-step exclusions across an arbitrary partition -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.RankOrder
open Finset UnitLoads
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {A B : Finset V} {r : ℕ}
    {c h : V → ℕ}

/-- Every nonempty remainder of A exposes a vertex within its allowance. -/
def Peel (D : V → V → Prop) [DecidableRel D] (A : Finset V) (c : V → ℕ) : Prop :=
  ∀ S ⊆ A, S.Nonempty → ∃ x ∈ S, (outN D x ∩ S).card ≤ c x

/-- Cover the allowance both here and one step away. -/
def Cost (D : V → V → Prop) (A : Finset V) (c h : V → ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x = y ∨ D x y → c y ≤ h x

private lemma cut (hf : IsQFree D 3) (deg : ∀ i, r ≤ (outN D i).card)
    (part : A ∪ B = univ) (pay : Cost D A c h)
    {x y : V} (hx : x ∈ A) (hy : y ∈ A) (edge : x = y ∨ D x y) :
    r + (inN D x ∩ B).card - (B.card + h x) ≤ (outN D y ∩ A).card - c y := by
  have dis : Disjoint (inN D x ∩ B) (outN D y ∩ B) := by
    apply disjoint_left.mpr
    intro z hz hz'
    have a := mem_inN.mp (mem_inter.mp hz).1
    have b := mem_outN.mp (mem_inter.mp hz').1
    rcases edge with rfl | e
    · exact isQFree_asym (by decide) hf a b
    exact isQFree_no_tri le_rfl hf a e b
  have u : ((inN D x ∩ B) ∪ (outN D y ∩ B)).card ≤ B.card :=
    card_le_card (union_subset inter_subset_right inter_subset_right)
  rw [card_union_of_disjoint dis] at u
  have d := card_union_le (outN D y ∩ A) (outN D y ∩ B)
  rw [← inter_union_distrib_left, part, inter_univ] at d
  have de := deg y
  have := pay x hx y hy edge
  omega

theorem incoming_bound (hf : IsQFree D 3) (deg : ∀ i, r ≤ (outN D i).card)
    (part : A ∪ B = univ) (peel : Peel D A c) (pay : Cost D A c h) :
    9 * (A.card * r + ∑ i ∈ A, (inN D i ∩ B).card) + 2 * A.card ≤
      9 * (A.card * B.card + ∑ i ∈ A, h i) + 2 * A.card * A.card := by
  let t (x : V) := r + (inN D x ∩ B).card - (B.card + h x)
  let d (x : V) := (outN D x ∩ A).card - c x
  have step (P : Finset V) (sub : P ⊆ A) (ne : P ≠ A) :
      ∃ x ∈ A \ P, d x ≤ (P.filter fun y => t x ≤ d y).card := by
    obtain ⟨x, hx, small⟩ := peel (A \ P) sdiff_subset
      (sdiff_nonempty.mpr fun u => ne (Subset.antisymm sub u))
    refine ⟨x, hx, ?_⟩
    have b : outN D x ∩ P ⊆ P.filter fun y => t x ≤ d y := by
      intro y hy
      obtain ⟨xy, yp⟩ := mem_inter.mp hy
      exact mem_filter.mpr ⟨yp, cut hf deg part pay (mem_sdiff.mp hx).1
        (sub yp) (.inr (mem_outN.mp xy))⟩
    have eq : (outN D x ∩ A) ∩ P = outN D x ∩ P := by
      rw [inter_assoc, inter_eq_right.mpr sub]
    have eq' : (outN D x ∩ A) \ P = outN D x ∩ (A \ P) := by ext; simp [and_assoc]
    have cnt := card_inter_add_card_sdiff (outN D x ∩ A) P
    rw [eq, eq'] at cnt
    exact le_trans (by unfold d; omega) (card_le_card b)
  have ord := ordered_sum (D := d) (t := t)
    (fun x hx => cut hf deg part pay hx hx (.inl rfl)) step
  have u := sum_le_sum (s := A) fun i _ =>
    (show r + (inN D i ∩ B).card ≤ B.card + h i + t i by unfold t; omega)
  simp only [sum_add_distrib, sum_const, smul_eq_mul] at u
  omega

def arcs (D : V → V → Prop) [DecidableRel D] (B : Finset V) : ℕ :=
  ∑ i ∈ B, (outN D i ∩ B).card

private lemma from_other (deg : ∀ i, r ≤ (outN D i).card) (part : A ∪ B = univ) :
    B.card * r ≤ (∑ i ∈ A, (inN D i ∩ B).card) + arcs D B := by
  have flip : (∑ i ∈ A, (inN D i ∩ B).card) = ∑ j ∈ B, (outN D j ∩ A).card := by
    have out (i) : outN D i ∩ A = A.filter (D i) := by ext j; simp [and_comm, mem_outN]
    have inc (j) : inN D j ∩ B = B.filter (fun i => D i j) := by ext i; simp [and_comm, mem_inN]
    simp only [out, inc, card_filter]
    rw [sum_comm]
  rw [flip, arcs, ← sum_add_distrib]
  have eq : B.card * r = ∑ _j ∈ B, r := by simp
  rw [eq]
  refine sum_le_sum fun i _ => (deg i).trans ?_
  have d := card_union_le (outN D i ∩ A) (outN D i ∩ B)
  rwa [← inter_union_distrib_left, part, inter_univ] at d

theorem partition_bound (hf : IsQFree D 3) (deg : ∀ i, r ≤ (outN D i).card)
    (size : Fintype.card V ≤ 3 * r) (part : A ∪ B = univ) (dis : Disjoint A B)
    (peel : Peel D A c) (pay : Cost D A c h) :
    4 * A.card * A.card + 12 * B.card * B.card + 8 * A.card ≤
      12 * A.card * B.card + 36 * (arcs D B + ∑ i ∈ A, h i) := by
  have le := incoming_bound hf deg part peel pay
  have low := from_other deg part
  have s := card_union_of_disjoint dis
  rw [part, card_univ] at s
  have v : A.card + B.card ≤ 3 * r := by omega
  linarith only [le, low, Nat.mul_le_mul_right (A.card + B.card) v]

end
end LeanCH.DirectCapstone.RankOrder
