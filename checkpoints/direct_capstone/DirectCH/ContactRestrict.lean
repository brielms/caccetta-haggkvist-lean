import checkpoints.direct_capstone.DirectCH.ContactLast

/-! # Discarding a part of the priced support

When a nonempty part of the support has no exits to the rest, restrict
the prices to that part. A tied vertex found after restriction receives
from each removed vertex distinct from itself. This excludes every exit
to a vertex lost from the test.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Contact
open Finset TiedNeighborhoods LeanCH.DirectCapstone.TiedNeighborhoods.Interval
noncomputable section

variable {V : Type*} [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w z : V → ℝ} {S R T : Finset V} {d : ℕ} {f : V → Label d} {m : ℝ}
    {a b : Label d} {x y : V}

/-- An upper bound only inside sets with a common parent. -/
def Below (D : V → V → Prop) [DecidableRel D] (z : V → ℝ) (S R : Finset V) : Prop :=
  ∀ i ∈ S, ∀ T : Finset V, T.Nonempty → T ⊆ children D R i \ S →
    ∃ x ∈ T, z x + 3 * (∑ j ∈ children D T x, z j) ≤ ∑ j ∈ T, z j

/-- A tied witness in the larger test set R for prices on S. -/
def Located (D : V → V → Prop) [DecidableRel D] (w z : V → ℝ)
    (S R : Finset V) : Prop :=
  ∃ x ∈ R, advantage D w S x = 0 ∧
    (x ∈ S ∨ ∃ i ∈ S, D i x) ∧
    z x + 3 * (∑ j ∈ children D R x, z j) ≤ ∑ j ∈ R, z j

private lemma no_exit (pos : ∀ i ∈ S, 0 < w i) (hx : 0 ≤ advantage D w S x)
    (no : ¬(children D S x).Nonempty) :
    advantage D w S x = 0 ∧ ∀ i ∈ S, i = x ∨ D i x := by
  have nil : missing D S x = ∅ := by
    by_contra ne
    have g := sum_pos (s := missing D S x) (f := w)
      (fun i hi => pos i (mem_missing.mp hi).1) (nonempty_iff_ne_empty.mpr ne)
    rw [advantage, not_nonempty_iff_eq_empty.mp no, sum_empty] at hx
    linarith
  refine ⟨by rw [advantage, nil, not_nonempty_iff_eq_empty.mp no]; simp, fun i hi => ?_⟩
  by_contra! bad
  have h : i ∈ missing D S x := mem_missing.mpr ⟨hi, bad.1, bad.2,
    fun e => no ⟨i, mem_children.mpr ⟨hi, e⟩⟩⟩
  rw [nil] at h
  exact notMem_empty i h

omit [DecidableEq V] in
private lemma inherit_bound {Y : Finset V} (nn : ∀ i ∈ R, 0 ≤ z i)
    (sub : Y ⊆ R) (bound : z x + 3 * (∑ j ∈ children D Y x, z j) ≤ ∑ j ∈ Y, z j)
    (keep : ∀ j ∈ R, D x j → j ∈ Y) :
    z x + 3 * (∑ j ∈ children D R x, z j) ≤ ∑ j ∈ R, z j := by
  have e : children D R x = children D Y x := by
    ext j
    simp only [mem_children]
    exact ⟨fun h => ⟨keep _ h.1 h.2, h.2⟩, fun h => ⟨sub h.1, h.2⟩⟩
  rw [e]
  exact bound.trans (sum_le_sum_of_subset_of_nonneg sub (fun i hi _ => nn i hi))

theorem locate_receiver (hf : IsQFree D 3) (child : Below D z S R)
    (nn : ∀ i ∈ R, 0 ≤ z i) (sn : S.Nonempty) (pos : ∀ i ∈ S, 0 < w i)
    (base : ∀ i ∈ R, 0 ≤ advantage D w S i)
    (hx : x ∈ R) (off : x ∉ S) (no : ¬(children D S x).Nonempty) :
    Located D w z S R := by
  classical
  let Y := R.filter fun y => y ∉ S ∧ ¬(children D S y).Nonempty
  have good (y) (hy : y ∈ Y) :
      advantage D w S y = 0 ∧ ∀ i ∈ S, D i y := by
    obtain ⟨ry, oy, empty⟩ := mem_filter.mp hy
    obtain ⟨eq, all⟩ := no_exit pos (base y ry) empty
    exact ⟨eq, fun i si => (all i si).resolve_left (fun e => oy (e ▸ si))⟩
  obtain ⟨i, si⟩ := sn
  obtain ⟨y, hy, small⟩ := child i si Y ⟨x, mem_filter.mpr ⟨hx, off, no⟩⟩
    (fun j hj => mem_sdiff.mpr ⟨mem_children.mpr ⟨(mem_filter.mp hj).1,
      (good j hj).2 _ si⟩, (mem_filter.mp hj).2.1⟩)
  have receive := (good _ hy).2
  refine ⟨y, (mem_filter.mp hy).1, (good _ hy).1, .inr ⟨i, si, receive _ si⟩,
    inherit_bound nn (filter_subset _ _) small (fun j rj yj => mem_filter.mpr ⟨rj, ?_, ?_⟩)⟩
  · exact fun sj => asym hf yj (receive _ sj)
  rintro ⟨t, ht⟩
  obtain ⟨st, jt⟩ := mem_children.mp ht
  exact isQFree_no_tri le_rfl hf yj jt (receive t st)

theorem locate_one (hf : IsQFree D 3) (nn : ∀ i ∈ R, 0 ≤ z i)
    (hx : x ∈ R) (exits : ∀ i ∈ R, i ∉ ({x} : Finset V) → (children D {x} i).Nonempty) :
    Located D w z {x} R := by
  have empty : children D R x = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨ri, xi⟩ := mem_children.mp hi
    have ne : i ≠ x := by rintro rfl; exact no_self hf _ xi
    obtain ⟨j, hj⟩ := exits i ri (mt mem_singleton.mp ne)
    obtain ⟨sj, ij⟩ := mem_children.mp hj
    rw [mem_singleton.mp sj] at ij
    exact asym hf xi ij
  refine ⟨x, hx, by simp [advantage, children, missing, sum_filter, no_self hf],
    .inl (mem_singleton_self _), ?_⟩
  rw [empty, sum_empty, mul_zero, add_zero]
  exact single_le_sum (f := z) nn hx

theorem locate_restrict (hf : IsQFree D 3) (nn : ∀ i ∈ R, 0 ≤ z i)
    (pos : ∀ i ∈ S, 0 < w i) (sub : S ⊆ R) (base : ∀ i ∈ R, 0 ≤ advantage D w S i)
    (inc : T ⊆ S) (closed : ∀ i ∈ T, ∀ j ∈ S, j ∉ T → ¬D i j)
    (ih : ∀ Y : Finset V, T ⊆ Y → Y ⊆ R → (∀ i ∈ Y, 0 ≤ advantage D w T i) →
      Located D w z T Y) : Located D w z S R := by
  classical
  let Y := R.filter fun i => ¬(children D (S \ T) i).Nonempty
  have ty : T ⊆ Y := by
    intro i hi
    refine mem_filter.mpr ⟨sub (inc hi), ?_⟩
    rintro ⟨j, hj⟩
    obtain ⟨h, ij⟩ := mem_children.mp hj
    exact closed i hi j (mem_sdiff.mp h).1 (mem_sdiff.mp h).2 ij
  have compare (i) (hi : i ∈ Y) :
      0 ≤ advantage D w S i ∧ advantage D w S i ≤ advantage D w T i := by
    obtain ⟨ri, nil⟩ := mem_filter.mp hi
    refine ⟨base i ri, ?_⟩
    rw [advantage_split inc]
    apply add_le_of_nonpos_right
    rw [advantage, not_nonempty_iff_eq_empty.mp nil, sum_empty]
    exact sub_nonpos.mpr (sum_nonneg fun j hj =>
      (pos j (mem_sdiff.mp (mem_missing.mp hj).1).1).le)
  obtain ⟨i, hi, eq, own, small⟩ := ih Y ty (filter_subset _ _) (fun j hj =>
    (compare _ hj).1.trans (compare _ hj).2)
  have tie := le_antisymm ((compare _ hi).2.trans eq.le) (compare _ hi).1
  have reach := (no_exit (S := S \ T) (w := w) (D := D) (x := i)
    (fun j hj => pos j (mem_sdiff.mp hj).1) (by
      rw [advantage_split inc] at tie
      linarith only [tie, eq]) (mem_filter.mp hi).2).2
  refine ⟨i, (mem_filter.mp hi).1, tie, ?_, inherit_bound nn (filter_subset _ _) small ?_⟩
  · rcases own with h | ⟨k, hk, ki⟩
    · exact .inl (inc h)
    exact .inr ⟨k, inc hk, ki⟩
  intro j rj ij
  refine mem_filter.mpr ⟨rj, ?_⟩
  rintro ⟨k, hk⟩
  obtain ⟨h, jk⟩ := mem_children.mp hk
  rcases reach k h with rfl | ki
  · exact asym hf ij jk
  exact isQFree_no_tri le_rfl hf ij jk ki

end
end LeanCH.DirectCapstone.Contact
