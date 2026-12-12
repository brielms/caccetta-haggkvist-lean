import checkpoints.direct_capstone.DirectCH.ContactSpan

/-! # Two separated occupied cells

Two remote exit cells would require two disjoint windows of missing
mass. In particular they would have to be hit in full, which excludes
an incoming contact through either cell.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Contact
open Finset TiedNeighborhoods LeanCH.DirectCapstone.TiedNeighborhoods.Interval
noncomputable section

variable {V : Type*} [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w z : V → ℝ} {S R T : Finset V} {d : ℕ} {f : V → Label d} {m : ℝ}
    {a b : Label d} {x y : V}

/-- The only conditions on a representative needed in the count. -/
structure Represents (D : V → V → Prop) (S : Finset V)
    (f : V → Label d) (a : Label d) (x : V) : Prop where
  before : ∀ i ∈ S, step (f i) a → D i x
  own : x ∈ cell S f a ∨ ∃ i ∈ cell S f a, D i x

omit [DecidableEq V] [DecidableRel D] in
theorem Represents.incomplete (A : Represents D S f a x) (hf : IsQFree D 3)
    (e : D x y) : ¬∀ i ∈ cell S f a, D y i := by
  intro all
  rcases A.own with h | ⟨i, hi, ix⟩
  · exact asym hf e (all x h)
  exact isQFree_no_tri le_rfl hf e (all i hi) ix

omit [DecidableEq V] in
private lemma remote_bands (lo : d < offset a b) (hi : offset a b ≤ 2 * d) :
    Disjoint (spanAt S f a) (spanAt S f b) := by
  apply disjoint_left.mpr
  intro i h k
  have e := (mem_filter.mp h).2
  have g := (mem_filter.mp k).2
  rw [offset_shift a] at g
  split at g <;> omega

namespace Block
variable (B : Block D w S f m)
include B

theorem two_cells (hf : IsQFree D 3)
    (base : ∀ i ∈ S, 0 ≤ advantage D w S i) (hy : 0 ≤ advantage D w S y)
    (lo : d < offset a b) (hi : offset a b ≤ 2 * d)
    (two : (children D S y).image f = {a, b}) :
    ∀ i ∈ cell S f a, D y i := by
  have both (i) (h : i ∈ children D S y) : f i = a ∨ f i = b := by
    have hh := mem_image_of_mem f h
    simpa [two] using hh
  have get (j) (h : j ∈ ({a,b} : Finset _)) : ∃ i ∈ cell S f j, D y i := by
    rw [← two] at h
    obtain ⟨i, hi, eq⟩ := mem_image.mp h
    obtain ⟨si, yi⟩ := mem_children.mp hi
    exact ⟨i, mem_filter.mpr ⟨si, eq⟩, yi⟩
  have m1 := B.last_cost hf base (get a (by simp)) (fun i h => by
    rcases both _ h with eq | eq <;> rw [eq]
    · exact no_self (Interval.free d) _
    rw [ahead]
    omega)
  have m2 := B.last_cost hf base (get b (by simp)) (fun i h => by
    rcases both _ h with eq | eq <;> rw [eq]
    · rw [behind]
      omega
    exact no_self (Interval.free d) _)
  have lower : (∑ i ∈ missing D (spanAt S f a) y, w i) +
      (∑ i ∈ missing D (spanAt S f b) y, w i) ≤ ∑ i ∈ missing D S y, w i := by
    have dis : Disjoint (missing D (spanAt S f a) y) (missing D (spanAt S f b) y) :=
      Disjoint.mono (filter_subset _ _) (filter_subset _ _) (remote_bands lo hi)
    rw [← sum_union dis]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun j hj _ => (B.pos j (mem_missing.mp hj).1).le)
    intro j hj
    rcases mem_union.mp hj with h | h <;>
      exact mem_missing.mpr ⟨(mem_filter.mp (mem_missing.mp h).1).1, (mem_missing.mp h).2⟩
  have sub : children D S y ⊆ cell S f a ∪ cell S f b := by
    intro j h
    rcases both _ h with eq | eq
    · exact mem_union_left _ (mem_filter.mpr ⟨(mem_children.mp h).1, eq⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨(mem_children.mp h).1, eq⟩)
  have dis : Disjoint (cell S f a) (cell S f b) := by
    refine disjoint_left.mpr fun j h k => ?_
    have eq := (mem_filter.mp k).2.symm.trans (mem_filter.mp h).2
    rw [offset_zero.mpr eq] at lo
    omega
  have cover := saturated_subset B.pos sub
    (union_subset (filter_subset _ _) (filter_subset _ _)) (by
      rw [sum_union dis, B.mass, B.mass]
      unfold advantage at hy
      have hd : (1 : ℝ) ≤ d := by exact_mod_cast B.hd
      linarith only [hy, lower, m1, m2, mul_le_mul_of_nonneg_right hd B.unit.le])
  exact fun i hi => (mem_children.mp (cover (mem_union_left _ hi))).2

end Block

end
end LeanCH.DirectCapstone.Contact
