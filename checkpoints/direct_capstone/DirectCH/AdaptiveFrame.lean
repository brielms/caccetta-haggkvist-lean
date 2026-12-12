import checkpoints.direct_capstone.DirectCH.AdaptiveLocal

/-! # Local estimates from the linked-pair multiplier -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune.Adaptive
open Finset Cost
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {w h p z : V → ℝ} {i j : V} {T : Finset V}

def holesAt (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (i : V) :=
  ∑ j ∈ rowSet (linked D) i, w j

def incomingAt (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (i : V) :=
  ∑ j ∈ inN D i, w j

def theta (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (i : V) :=
  exitsAt D w i - 1 + w i / 2

/-- The minimizing equations and the negation of the desired bound. -/
structure Frame (D : V → V → Prop) [DecidableRel D] (w h : V → ℝ) : Prop where
  free : IsQFree D 3
  pos : ∀ i, 0 < w i
  floor : ∀ i, 1 ≤ exitsAt D w i
  paid : ∀ i, 0 < holesAt D w i
  nn : ∀ i, 0 ≤ h i
  total : (∑ i, h i) = pairMass w (linked D)
  active : ∀ i, 0 < h i → exitsAt D w i = 1
  bill : ∀ i, incomingAt D h i = holesAt D w i
  small : (∑ i, h i) ≤ 5 / 2

lemma image_le (D : V → V → Prop) [DecidableRel D] (nn : ∀ i, 0 ≤ w i)
    (i : V) (S : Finset V) (st : S ⊆ outN D i) :
    (∑ k ∈ reached D i S, w k) ≤ holesAt D w i := by
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => nn k)
  intro k hk
  obtain ⟨g, y, hy, yk⟩ := reach_mem.mp hk
  exact row_mem.mpr (mem_filter.mpr ⟨mem_univ _, Or.inl (mem_second.mpr
    ⟨g, y, mem_arrows.mpr (mem_outN.mp (st hy)), yk⟩)⟩)

namespace Frame
variable (P : Frame D w h)
include P

lemma wn (i) : 0 ≤ w i := (P.pos i).le

lemma upper (i) : holesAt D w i + holesAt D h i ≤ ∑ j, h j := by
  have dis : Disjoint (inN D i) (rowSet (linked D) i) := by
    refine disjoint_left.mpr fun j hj hk => ?_
    exact (mem_gaps.mp (linked_subset D (row_mem.mp hk))).2.2 (mem_inN.mp hj)
  rw [← P.bill, incomingAt, holesAt, ← sum_union dis]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => P.nn j)

lemma hnonneg (i) : 0 ≤ holesAt D h i := sum_nonneg fun j _ => P.nn j

lemma child (i) : 1 ≤ holesAt D w i + beta * exitsAt D w i := by
  have ne : (outN D i).Nonempty := by
    by_contra! no
    have pos := P.floor i
    norm_num [exitsAt, no] at pos
  obtain ⟨j, hj, low⟩ := child_row P.free P.wn beta_pos.le beta_lt beta_cubic _ ne
  have le := leave_mass P.free P.wn (Subset.refl _) hj
  have exp := image_le D P.wn i _ (Subset.refl _)
  have d := P.floor j
  unfold exitsAt at d ⊢
  linarith only [d, exp, le, low, mul_pos beta_pos (P.pos j)]

lemma active_cost (hi : 0 < h i) : c ≤ holesAt D w i := by
  have k := P.child i
  rw [P.active i hi] at k
  unfold c
  linarith only [k]

lemma contact (hi : 0 < h i) (ij : D i j) :
    exitsAt D w j ≤ 1 - w j + holesAt D w i := by
  have sub : outN D j ⊆ (outN D i).erase j ∪ rowSet (linked D) i := by
    intro k hk
    have jk := mem_outN.mp hk
    by_cases edge : D i k
    · exact mem_union_left _ (mem_erase.mpr ⟨fun eq => isQFree_irrefl (by decide) P.free j
        (eq ▸ jk), mem_outN.mpr edge⟩)
    have miss : (i, k) ∈ gaps D := mem_gaps.mpr
      ⟨fun eq => isQFree_asym (by decide) P.free ij (eq.symm ▸ jk), edge,
        isQFree_no_tri le_rfl P.free ij jk⟩
    exact mem_union_right _ (row_mem.mpr (mem_filter.mpr ⟨mem_univ _,
      Or.inl (mem_second.mpr ⟨miss, j, mem_arrows.mpr ij, jk⟩)⟩))
  have dis : Disjoint ((outN D i).erase j) (rowSet (linked D) i) := by
    refine disjoint_left.mpr fun k hk ht => ?_
    exact (mem_gaps.mp (linked_subset D (row_mem.mp ht))).2.1
      (mem_outN.mp (mem_erase.mp hk).2)
  have m := sum_le_sum_of_subset_of_nonneg (f := w) sub (fun k _ _ => P.wn k)
  rw [sum_union dis, sum_erase_eq_sub (mem_outN.mpr ij)] at m
  rw [← P.active i hi]
  exact m

lemma parent (j) : ∃ i ∈ inN D j, 0 < h i := by
  by_contra! none
  have p := P.paid j
  rw [← P.bill, incomingAt] at p
  exact p.not_ge (sum_nonpos none)

lemma exit_bound (j) : exitsAt D w j ≤ 1 + 5 / 2 := by
  obtain ⟨i, hi, pos⟩ := P.parent j
  linarith only [P.contact pos (mem_inN.mp hi), P.upper i, P.small, P.hnonneg i, P.pos j]

lemma theta_pos (j) : 0 ≤ theta D w j := by
  unfold theta
  linarith only [P.pos j, P.floor j]

end Frame

end
end LeanCH.DirectCapstone.PathPrune.Adaptive
