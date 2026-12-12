import checkpoints.direct_capstone.DirectCH.ContactInheritance

/-! # The case of a vertex with no active parent

The missing mass would have to be half of the total. An intermediary
with an internal parent forces a full preceding interval and part of
the following cell to be missing. Two distinct such intervals cost
too much, while one interval cannot cover the missing mass.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Contact
open Finset TiedNeighborhoods LeanCH.DirectCapstone.TiedNeighborhoods.Interval
open SeymourCuts
noncomputable section

variable {V : Type*} [DecidableEq V] {d : ℕ} {D : V → V → Prop} [DecidableRel D]
    {w p : V → ℝ} {S R : Finset V} {c : V → Label d} {m : ℝ}
    {x y : V} {b a : Label d} {s l : ℕ}

def preceding (S : Finset V) (c : V → Label d) (a : Label d) :=
  S.filter fun i => step (c i) a

omit [DecidableEq V] [DecidableRel D] in
lemma mass_before (L : Level D w S c m) (a : Label d) :
    (∑ i ∈ preceding S c a, w i) = d * m := by
  rw [← L.offset_mass a (2 * d + 1) d (by omega)]
  congr 1
  ext i
  simp only [preceding, mem_filter, offset_step a, offset_zero.mpr (rfl : a = a)]
  have := offset_lt a (c i)
  exact and_congr_right fun _ => by omega

omit [DecidableRel D] in
private lemma strict (L : Level D w S c m) {U W : Finset V} (sub : U ⊆ W)
    (inside : W ⊆ S) {i} (hi : i ∈ W) (out : i ∉ U) :
    (∑ j ∈ U, w j) < ∑ j ∈ W, w j := by
  have le := sum_le_sum_of_subset_of_nonneg (insert_subset hi sub) (f := w)
    (fun _ h _ => (L.pos _ (inside h)).le)
  rw [sum_insert out] at le
  exact lt_of_lt_of_le (lt_add_of_pos_left _ (L.pos _ (inside hi))) le

/-- A possible label of an intermediary. -/
structure Window (D : V → V → Prop) [DecidableRel D] (S : Finset V)
    (c : V → Label d) (y : V) (a : Label d) : Prop where
  all : preceding S c a ⊆ missing D S y
  some : ∃ i ∈ missing D S y, c i = a
  hit : ∃ i ∈ children D S y, c i = a

namespace Window

private lemma separated (A : Window D S c y a) (B : Window D S c y b) : ¬step a b := by
  obtain ⟨i, hi, eq⟩ := A.hit
  obtain ⟨is, yi⟩ := mem_children.mp hi
  intro e
  exact (mem_missing.mp (B.all (mem_filter.mpr ⟨is, eq.symm ▸ e⟩))).2.2.2 yi

lemma unique (L : Level D w S c m)
    (half : 2 * (∑ j ∈ missing D S y, w j) = ((3 * d + 1 : ℕ) : ℝ) * m)
    (A : Window D S c y a) (B : Window D S c y b) : a = b := by
  by_contra ne
  have ab := A.separated B
  have ba := B.separated A
  have dis : Disjoint (preceding S c a) (preceding S c b) := by
    refine disjoint_left.mpr fun i ha hb => ?_
    have ia := (mem_filter.mp ha).2
    have ib := (mem_filter.mp hb).2
    have diff : offset (c i) a ≠ offset (c i) b :=
      fun e => ne (sub_left_inj.mp (Fin.ext e : a - c i = b - c i))
    simp only [offset_step (c i), offset_zero.mpr (rfl : c i = c i)] at ia ib ab ba
    omega
  obtain ⟨i, hi, eq⟩ := A.some
  have out : i ∉ preceding S c a ∪ preceding S c b := by
    intro h
    rcases mem_union.mp h with e | e
    · exact no_self (Interval.free d) a (eq ▸ (mem_filter.mp e).2)
    exact ab (eq ▸ (mem_filter.mp e).2)
  have lt := strict L (union_subset A.all B.all) (fun _ h => (mem_missing.mp h).1) hi out
  rw [sum_union dis, mass_before L, mass_before L] at lt
  push_cast at half
  have dm : m ≤ d * m := le_mul_of_one_le_left L.unit.le (by exact_mod_cast L.hd)
  linarith only [lt, half, dm]

lemma outside (L : Level D w S c m)
    (half : 2 * (∑ j ∈ missing D S y, w j) = ((3 * d + 1 : ℕ) : ℝ) * m)
    (A : Window D S c y a) :
    ¬missing D S y ⊆ preceding S c a ∪ cell S c a := by
  intro sub
  obtain ⟨i, hi, eq⟩ := A.hit
  obtain ⟨is, yi⟩ := mem_children.mp hi
  have lt := strict L sub (by
    intro k h
    rcases mem_union.mp h with z | z <;> exact (mem_filter.mp z).1)
    (mem_union_right _ (mem_filter.mpr ⟨is, eq⟩)) (fun h => (mem_missing.mp h).2.2.2 yi)
  have dis : Disjoint (preceding S c a) (cell S c a) := by
    refine disjoint_left.mpr fun j h k => ?_
    have eq := (mem_filter.mp k).2
    exact no_self (Interval.free d) a (eq ▸ (mem_filter.mp h).2)
  rw [sum_union dis, mass_before L, L.mass] at lt
  push_cast at half
  have dm : m ≤ d * m := le_mul_of_one_le_left L.unit.le (by exact_mod_cast L.hd)
  linarith only [lt, half, dm]

end Window
end
end LeanCH.DirectCapstone.Contact
