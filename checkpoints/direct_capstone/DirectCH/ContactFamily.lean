import checkpoints.direct_capstone.DirectCH.ContactBalance
import checkpoints.direct_capstone.DirectCH.SeymourLocal

/-! # Equality supports inside neighborhoods

Use the recursive lifting theorem on the whole outgoing neighborhood.
The local prices need only satisfy the weak outgoing inequality. Every
vertex off the resulting equality support sends an arc to it.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Contact
open Finset TiedNeighborhoods LeanCH.DirectCapstone.TiedNeighborhoods.Interval
open UnitLoads.Pressure SeymourCuts
noncomputable section
universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w p : V → ℝ} {S : Finset V}
    {U : Type v} [Fintype U] [DecidableEq U] {G : U → U → Prop} [DecidableRel G] {g : V → U}

variable {A : Finset V}

/-- A nonempty strongly connected family of equalities hit by
every vertex of S outside the family. -/
structure Family (D : V → V → Prop) [DecidableRel D] (w : V → ℝ)
    (S A : Finset V) : Prop where
  ne : A.Nonempty
  sub : A ⊆ S
  tie : ∀ i ∈ A, (∑ j ∈ missing D S i, w j) = ∑ j ∈ children D S i, w j
  hit : ∀ i ∈ S, i ∉ A → ∃ j ∈ A, D i j
  strong : ∀ X ⊆ A, X.Nonempty → X ≠ A → ∃ i ∈ A, i ∉ X ∧ ∃ j ∈ X, D i j

private lemma support_strong (C : Coupled (revAdj D) w p) :
    ∀ X ⊆ active p, X.Nonempty → X ≠ active p →
      ∃ i ∈ active p, i ∉ X ∧ ∃ j ∈ X, D i j := by
  intro X sub ne diff
  by_contra! no
  obtain ⟨y, hy, off⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨sub, diff⟩)
  have all : X ⊆ inN D y := by
    intro i hi
    apply mem_inN.mpr
    by_contra iy
    have miss : y ∈ missing (revAdj D) (active p) i :=
      mem_missing.mpr ⟨hy, fun eq => off (eq.symm ▸ hi), iy, no y hy off i hi⟩
    obtain ⟨k, hk, yk⟩ := (root C).reach i (mem_univ _) y miss
    obtain ⟨ka, ki⟩ := mem_children.mp hk
    by_cases kx : k ∈ X
    · exact no y hy off k kx yk
    exact no k ka kx i hi ki
  have le := C.expand y X all
  have clean : (∑ i ∈ freshParents D X, p i) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    obtain ⟨ix, j, hj, ij⟩ := mem_freshParents.mp hi
    exact le_antisymm (le_of_not_gt fun h => no i (mem_active.mpr h) ix j hj ij) (C.nn i)
  exact (sum_pos (f := p) (fun i h => mem_active.mp (sub h)) ne).not_ge (le.trans_eq clean)

private lemma whole [Nonempty V] (hf : IsQFree D 3)
    (pos : ∀ i, 0 < w i) (base : Base D w) (cl : Classified.{u} (Fintype.card V)) :
    ∃ A, Family D w univ A := by
  let M := ∑ i, w i
  have gt : 0 < M := sum_pos (fun i _ => pos i) univ_nonempty
  let z (i : V) := w i / M
  have zpos (i) : 0 < z i := div_pos (pos i) gt
  have unit : ∑ i, z i = 1 := by
    simp only [z, ← sum_div]
    exact div_self gt.ne'
  have hole (i) : holes (revAdj D) i = holes D i := by ext; simp [holes, revAdj, and_comm]
  have b (i) : (∑ j ∈ holes (revAdj D) i, z j) ≤ ∑ j ∈ inN (revAdj D) i, z j := by
    rw [hole]
    simp only [z, ← sum_div]
    exact div_le_div_of_nonneg_right (base i) gt.le
  obtain ⟨q, C⟩ := weak_coupled (isQFree_revAdj hf) zpos unit b
  have T := tree_of_smaller C (cl.mono (card_le_univ _))
  have ne : (active q).Nonempty := by
    by_contra no
    have h : ∑ i, q i = 0 := sum_eq_zero fun i _ =>
      le_antisymm (le_of_not_gt fun t => no ⟨i, mem_active.mpr t⟩) (C.nn i)
    linarith only [C.unit, h]
  refine ⟨active q, ne, subset_univ _, ?_, ?_, support_strong C⟩
  · intro i hi
    have h := C.left i (mem_active.mp hi)
    rw [hole] at h
    simp only [z, ← sum_div] at h
    have eq : (∑ j ∈ holes D i, w j) = ∑ j ∈ outN D i, w j :=
      (div_left_inj' gt.ne').mp h.symm
    rw [show missing D univ i = holes D i by ext; simp [holes, and_comm]]
    exact eq
  intro i hi off
  obtain ⟨j, hj⟩ := T.parents_nonempty C (root C) i hi off
  exact ⟨j, (mem_parents.mp hj).1, (mem_parents.mp hj).2⟩

omit [Fintype V] in
private lemma row_sums (D : V → V → Prop) [DecidableRel D] (S : Finset V) (w : V → ℝ)
    (i : S) :
    let G := fun x y : S => D x y
    (∑ j ∈ holes G i, w j) = (∑ j ∈ missing D S i, w j) ∧
    (∑ j ∈ outN G i, w j) = (∑ j ∈ children D S i, w j) := by
  dsimp only
  constructor
  · refine sum_bij (fun j _ => j.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
    · intro j hj
      obtain ⟨_, ne, ij, ji⟩ := mem_filter.mp hj
      exact mem_missing.mpr ⟨j.property, fun h => ne (Subtype.ext h), ji, ij⟩
    intro j hj
    obtain ⟨js, ne, ji, ij⟩ := mem_missing.mp hj
    exact ⟨⟨j, js⟩, mem_filter.mpr ⟨mem_univ _, fun h => ne (congrArg Subtype.val h), ij, ji⟩, rfl⟩
  refine sum_bij (fun j _ => j.val) (fun j hj => mem_children.mpr ⟨j.property, (mem_outN (adj := fun x y : S => D x y)).mp hj⟩)
    (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
  intro j hj
  obtain ⟨js, ij⟩ := mem_children.mp hj
  exact ⟨⟨j, js⟩, (mem_outN (adj := fun x y : S => D x y)).mpr ij, rfl⟩

omit [Fintype V] in
/-- Transfer the family from the subtype to the original vertex set. -/
theorem family_of_weak (hf : IsQFree D 3) (pos : ∀ i, 0 < w i) (ne : S.Nonempty)
    (weak : ∀ i ∈ S, (∑ j ∈ missing D S i, w j) ≤ ∑ j ∈ children D S i, w j)
    (cl : Classified.{u} S.card) : ∃ A, Family D w S A := by
  classical
  let G (i j : S) := D i j
  let _ : Nonempty S := ne.to_subtype
  have base : Base G (fun j : S => w j) := by
    intro i
    obtain ⟨a,b⟩ := row_sums D S w i
    exact a.trans_le ((weak i i.property).trans_eq b.symm)
  obtain ⟨B, F⟩ := whole (D := G) (isQFree_subtype hf (fun i => i ∈ S))
    (fun i => pos i) base (by rwa [Fintype.card_coe])
  let A := B.image Subtype.val
  refine ⟨A, F.ne.image _, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact i.property
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    have h := F.tie i hi
    rw [show missing G univ i = holes G i by ext; simp [holes, and_comm]] at h
    obtain ⟨a,b⟩ := row_sums D S w i
    exact a.symm.trans (h.trans b)
  · intro i hi off
    obtain ⟨j, hj, e⟩ := F.hit ⟨i, hi⟩ (mem_univ _)
      (fun h => off (mem_image.mpr ⟨_, h, rfl⟩))
    exact ⟨j, mem_image.mpr ⟨j, hj, rfl⟩, e⟩
  intro X sub xn diff
  let Y := B.filter fun j => j.val ∈ X
  have eq : Y.image Subtype.val = X := by
    ext x
    constructor
    · intro h
      obtain ⟨j, hj, rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hj).2
    intro h
    obtain ⟨j, hj, rfl⟩ := mem_image.mp (sub h)
    exact mem_image.mpr ⟨j, mem_filter.mpr ⟨hj, h⟩, rfl⟩
  have yn : Y.Nonempty := image_nonempty.mp (eq.symm ▸ xn)
  obtain ⟨i, hi, off, j, hj, e⟩ := F.strong Y (filter_subset _ _) yn
    (fun h => diff (eq.symm.trans (congrArg (image Subtype.val) h)))
  exact ⟨i, mem_image.mpr ⟨i, hi, rfl⟩, fun h => off (mem_filter.mpr ⟨hi, h⟩),
    j, (mem_filter.mp hj).2, e⟩

namespace Primitive

variable (P : Primitive D p w)
include P

theorem out_nonempty (l : V) : (outN D l).Nonempty := by
  obtain ⟨i, _, off⟩ := exists_mem_notMem_of_card_lt_card
    (show ({l} : Finset V).card < (univ : Finset V).card by
      rw [card_singleton, card_univ]
      exact P.left.many)
  obtain ⟨k, h⟩ := P.left.strong l i
  cases k with
  | zero => exact (off (mem_singleton.mpr (Eq.symm h))).elim
  | succ n =>
    obtain ⟨j, lj, _⟩ := h
    exact ⟨j, mem_outN.mpr lj⟩

theorem family (l : V) : ∃ A, Family D w (outN D l) A := by
  have lt : (outN D l).card < Fintype.card V := by
    rw [← card_univ]
    exact card_lt_card ⟨subset_univ _, fun h =>
      no_self P.left.free _ (mem_outN.mp (h (mem_univ _)))⟩
  exact family_of_weak P.left.free P.right.pos (P.out_nonempty l)
    (fun i hi => neighborhood_of_defect P.left.free P.right.pos P.pair.right
      (P.nonpositive l) (mem_outN.mp hi)) (P.smaller _ lt)

end Primitive
end
end LeanCH.DirectCapstone.Contact
