import checkpoints.direct_capstone.DirectCH.ContactBlock

/-! # The price of missing contacts after a last occupied cell

Inside an interval block the joins need not be complete. A weighted
Seymour witness in the last occupied cell gives a lower bound on the
missing mass of a vertex, even when that vertex lies outside the block.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Contact
open Finset TiedNeighborhoods LeanCH.DirectCapstone.TiedNeighborhoods.Interval
noncomputable section

variable {V : Type*} [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w z : V → ℝ} {S R T : Finset V} {d : ℕ} {f : V → Label d} {m : ℝ}
    {a b : Label d} {x y : V}

def advantage (D : V → V → Prop) [DecidableRel D] (w : V → ℝ)
    (S : Finset V) (x : V) : ℝ :=
  (∑ i ∈ children D S x, w i) - ∑ i ∈ missing D S x, w i

lemma advantage_split (sub : T ⊆ S) :
    advantage D w S x = advantage D w T x + advantage D w (S \ T) x := by
  simp only [advantage, children, missing, sum_filter]
  rw [← sum_sdiff sub (f := fun i => if D x i then w i else 0),
    ← sum_sdiff sub (f := fun i => if i ≠ x ∧ ¬D i x ∧ ¬D x i then w i else 0)]
  ring

lemma saturated_subset {U : Finset V} (pos : ∀ i ∈ S, 0 < w i)
    (sub : T ⊆ U) (inside : U ⊆ S) (le : (∑ i ∈ U, w i) ≤ ∑ i ∈ T, w i) :
    U ⊆ T := by
  intro i hi
  by_contra no
  have gt := sum_pos (s := U \ T) (f := w)
    (fun j hj => pos j (inside (mem_sdiff.mp hj).1)) ⟨i, mem_sdiff.mpr ⟨hi, no⟩⟩
  linarith only [sum_sdiff sub (f := w), gt, le]

lemma ahead (a b : Label d) : step a b ↔ 0 < offset a b ∧ offset a b ≤ d := by
  rw [offset_step a, offset_zero.mpr (rfl : a = a)]
  omega

lemma behind (a b : Label d) : step b a ↔ 2 * d < offset a b := by
  rw [offset_step a, offset_zero.mpr (rfl : a = a)]
  omega

def spanAt (S : Finset V) (f : V → Label d) (a : Label d) : Finset V :=
  S.filter fun i => offset a (f i) ≤ d

def nextCells (S : Finset V) (f : V → Label d) (a : Label d) : Finset V :=
  S.filter fun i => step a (f i)

def farCells (S : Finset V) (f : V → Label d) (a : Label d) : Finset V :=
  S.filter fun i => d < offset a (f i) ∧ offset a (f i) ≤ 2 * d

namespace Block
variable (B : Block D w S f m)
include B

private theorem model : Level (fun i j => step (f i) (f j)) w S f m :=
  ⟨B.hd, B.pos, B.unit, B.mass, fun _ _ _ _ _ => Iff.rfl⟩

theorem next_mass (a : Label d) : (∑ i ∈ nextCells S f a, w i) = d * m := by
  have eq : nextCells S f a =
      S.filter (fun i => 1 ≤ offset a (f i) ∧ offset a (f i) < 1 + d) := by
    ext
    simp only [nextCells, mem_filter, ahead]
    apply and_congr_right
    intro _
    omega
  rw [eq, B.model.offset_mass _ _ _ (by omega)]

theorem farCells_mass (a : Label d) : (∑ i ∈ farCells S f a, w i) = d * m := by
  have eq : farCells S f a =
      S.filter (fun i => d + 1 ≤ offset a (f i) ∧ offset a (f i) < d + 1 + d) := by
    ext
    simp only [farCells, mem_filter]
    apply and_congr_right
    intro _
    omega
  rw [eq, B.model.offset_mass _ _ _ (by omega)]

theorem no_cross (i) (hi : i ∈ cell S f a) : farCells S f a ⊆ missing D S i := by
  obtain ⟨si, eq⟩ := mem_filter.mp hi
  intro j hj
  obtain ⟨sj, gt, le⟩ := mem_filter.mp hj
  have ne : f j ≠ f i := by
    rw [eq, ne_eq, ← offset_zero]
    omega
  refine mem_missing.mpr ⟨sj, fun h => ne (congrArg f h), fun e => ?_, fun e => ?_⟩
  · have h := B.send _ sj _ si e ne
    rw [eq, behind] at h
    omega
  have h := B.send _ si _ sj e ne.symm
  rw [eq, ahead] at h
  omega

/-- A last occupied cell forces at least a full forward window of
nonneighbors in that cell and the next d cells. -/
theorem last_cost (hf : IsQFree D 3)
    (base : ∀ i ∈ S, 0 ≤ advantage D w S i)
    (hit : ∃ i ∈ cell S f a, D x i)
    (last : ∀ i ∈ children D S x, ¬ step a (f i)) :
    d * m ≤ ∑ i ∈ missing D (spanAt S f a) x, w i := by
  let J := children D (cell S f a) x
  have sub (i) (hi : i ∈ J) := (mem_children.mp hi).1
  have ss (i) (hi : i ∈ J) := (mem_filter.mp (sub i hi)).1
  obtain ⟨u, hu, xu⟩ := hit
  have ne : J.Nonempty := ⟨u, mem_children.mpr ⟨hu, xu⟩⟩
  obtain ⟨v, hv, small⟩ := ActiveInterval.reverse_witness (isQFree_revAdj hf) J ne
    (fun i hi => B.pos i (ss i hi))
  rw [show missing (revAdj D) J v = missing D J v by ext; simp [revAdj, and_comm]] at small
  change (∑ i ∈ children D J v, w i) ≤ ∑ i ∈ missing D J v, w i at small
  have dis : Disjoint (farCells S f a) J := by
    refine disjoint_left.mpr fun j h k => ?_
    have e := (mem_filter.mp (sub j k)).2
    have z := (mem_filter.mp h).2.1
    rw [offset_zero.mpr e] at z
    omega
  have lower : d * m ≤ ∑ i ∈ missing D (S \ J) v, w i := by
    rw [← B.farCells_mass a]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun j hj _ =>
      (B.pos j (mem_sdiff.mp (mem_missing.mp hj).1).1).le)
    intro j hj
    obtain ⟨js, h⟩ := mem_missing.mp (B.no_cross v (sub v hv) hj)
    exact mem_missing.mpr ⟨mem_sdiff.mpr ⟨js, disjoint_left.mp dis hj⟩, h⟩
  have compare : (∑ i ∈ missing D (S \ J) v, w i) ≤ ∑ i ∈ children D (S \ J) v, w i := by
    have h := base v (ss v hv)
    rw [advantage_split (T := J) (fun i hi => ss i hi)] at h
    unfold advantage at h
    linarith only [h, small]
  refine (lower.trans compare).trans (sum_le_sum_of_subset_of_nonneg ?_ (fun j hj _ =>
    (B.pos j (mem_filter.mp (mem_missing.mp hj).1).1).le))
  intro j hj
  obtain ⟨hj, vj⟩ := mem_children.mp hj
  obtain ⟨sj, off⟩ := mem_sdiff.mp hj
  have xv := (mem_children.mp hv).2
  have ev := (mem_filter.mp (sub v hv)).2
  have stepj (ne : f j ≠ a) : step a (f j) := by
    rw [← ev]
    exact B.send _ (ss v hv) _ sj vj (by rw [ev]; exact ne.symm)
  refine mem_missing.mpr ⟨mem_filter.mpr ⟨sj, ?_⟩, ?_, isQFree_no_tri le_rfl hf xv vj, ?_⟩
  · by_cases eq : f j = a
    · rw [offset_zero.mpr eq]
      omega
    exact ((ahead _ _).mp (stepj eq)).2
  · rintro rfl
    exact asym hf xv vj
  intro e
  exact off (mem_children.mpr ⟨mem_filter.mpr ⟨sj, by
    by_contra h
    exact last _ (mem_children.mpr ⟨sj, e⟩) (stepj h)⟩, e⟩)

end Block

end
end LeanCH.DirectCapstone.Contact
