import checkpoints.direct_capstone.DirectCH.Contact

/-! # Shape of a weighted contact profile

A vertex with both incoming and outgoing contacts has a gap of at
least d whole cells in its outgoing support. Two such gaps would give
more nonneighbors than are allowed by the mass equality. The active
two-step paths then identify every cell beyond the first d places of
the gap as a full parent cell.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone.Contact

open Finset TiedNeighborhoods LeanCH.DirectCapstone.TiedNeighborhoods.Interval
noncomputable section

namespace Level

variable {V : Type*} [DecidableEq V] {d : ℕ} {D : V → V → Prop} [DecidableRel D]
  {w : V → ℝ} {S : Finset V} {c : V → Label d} {m : ℝ}
  (L : Level D w S c m) {x : V}
include L

omit [DecidableEq V] in
lemma no_step (hf : IsQFree D 3)
    {i j : V} (hi : i ∈ children D S x) (hj : j ∈ parents D S x) :
    ¬step (c i) (c j) := by
  intro a
  obtain ⟨si, xi⟩ := mem_children.mp hi
  obtain ⟨sj, jx⟩ := mem_parents.mp hj
  have e := (L.join _ si _ sj (distinct (free d) a)).mpr a
  exact isQFree_no_tri le_rfl hf xi e jx

/-- The cells immediately after an occupied cell are all nonneighbors
if none of them contains an outgoing contact. -/
private lemma vacant_band (hf : IsQFree D 3) (off : x ∉ S) (b : Label d) {s : ℕ}
    (last : ∃ i ∈ children D S x, offset b (c i) = s)
    (absent : ∀ i ∈ children D S x, s < offset b (c i) → offset b (c i) ≤ s + d → False)
    (i : V) (si : i ∈ S) (lo : s < offset b (c i)) (hi : offset b (c i) ≤ s + d) :
    i ∈ missing D S x := by
  obtain ⟨j, hj, eq⟩ := last
  have hit : step (c j) (c i) := (offset_step b _ _).mpr (.inl (by rw [eq]; exact ⟨lo, hi⟩))
  exact mem_missing.mpr ⟨si, fun e => off (e ▸ si),
    fun ix => L.no_step hf hj (mem_parents.mpr ⟨si, ix⟩) hit,
    fun xi => absent i (mem_children.mpr ⟨si, xi⟩) lo hi⟩

/-- Two disjoint bands of d whole nonneighbor cells are impossible. -/
private lemma no_two_bands (hf : IsQFree D 3) (off : x ∉ S)
    (inc : (parents D S x).Nonempty)
    (balance : ∑ i ∈ children D S x, w i = ∑ i ∈ missing D S x, w i)
    (b : Label d) {t s : ℕ} (apart : t + d < s) (bound : s ≤ 2 * d)
    (left : ∀ i ∈ S, t < offset b (c i) → offset b (c i) ≤ t + d → i ∈ missing D S x)
    (right : ∀ i ∈ S, s < offset b (c i) → offset b (c i) ≤ s + d → i ∈ missing D S x) :
    False := by
  let band (a : ℕ) := S.filter fun i => a + 1 ≤ offset b (c i) ∧ offset b (c i) < a + 1 + d
  have disj : Disjoint (band t) (band s) := by
    refine disjoint_left.mpr fun i hi hj => ?_
    have a := (mem_filter.mp hi).2
    have z := (mem_filter.mp hj).2
    omega
  have sub : band t ∪ band s ⊆ missing D S x := by
    intro i hi
    rcases mem_union.mp hi with h | h
    · obtain ⟨si, lo, up⟩ := mem_filter.mp h
      exact left i si (by omega) (by omega)
    obtain ⟨si, lo, up⟩ := mem_filter.mp h
    exact right i si (by omega) (by omega)
  have many := sum_le_sum_of_subset_of_nonneg (f := w) sub
    (fun i hi _ => (L.pos i (mem_missing.mp hi).1).le)
  rw [sum_union disj] at many
  unfold band at many
  rw [L.offset_mass b (t + 1) d (by omega), L.offset_mass b (s + 1) d (by omega)] at many
  have split := TiedNeighborhoods.split (S := S) hf w x
  rw [balance, ite_eq_right off, L.total] at split
  have nz := sum_pos (f := w) (fun i hi => L.pos i (mem_parents.mp hi).1) inc
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast L.hd
  push_cast at split
  linarith only [many, split, nz, mul_le_mul_of_nonneg_right hd L.unit.le]

/-- Choose the first and last occupied labels by cutting the circle at
an arbitrary incoming contact. No occupied label can lie in the last
d places of that cut. -/
theorem shape (hf : IsQFree D 3) (off : x ∉ S)
    (out : (children D S x).Nonempty) (inc : (parents D S x).Nonempty)
    (balance : ∑ i ∈ children D S x, w i = ∑ i ∈ missing D S x, w i)
    (reach : ∀ i ∈ missing D S x, ∃ j ∈ children D S x, D j i) :
    ∃ b s, Shape S c (children D S x) (parents D S x) (missing D S x) b s := by
  obtain ⟨a, ha⟩ := inc
  have bound (i : V) (hi : i ∈ children D S x) : offset (c a) (c i) ≤ 2 * d := by
    have no := L.no_step hf hi ha
    rw [offset_step (c a), offset_zero.mpr (rfl : c a = c a)] at no
    omega
  obtain ⟨f, hfirst, low⟩ := exists_min_image _ (fun i => offset (c a) (c i)) out
  let b := c f
  obtain ⟨l, hlast, high⟩ := exists_max_image _ (fun i => offset b (c i)) out
  let s := offset b (c l)
  have limit : s ≤ 2 * d := by
    unfold s b
    rw [offset_shift (c a), ite_eq_left (low l hlast)]
    exact (Nat.sub_le _ _).trans (bound l hlast)
  have span (i : V) (hi : i ∈ children D S x) : offset b (c i) ≤ s := high i hi
  have gap := L.vacant_band hf off b (s := s) ⟨l, hlast, rfl⟩
    (fun i hi lt _ => lt.not_ge (span i hi))
  refine ⟨b, s, limit, ⟨f, hfirst, rfl⟩, ⟨l, hlast, rfl⟩, span, gap, ?_, ?_⟩
  · intro i si far
    refine mem_parents.mpr ⟨si, ?_⟩
    by_contra no
    have rev : ¬ D x i := fun e => by
      have := span i (mem_children.mpr ⟨si, e⟩)
      omega
    obtain ⟨j, hj, ji⟩ := reach i (mem_missing.mpr ⟨si, fun e => off (e ▸ si), no, rev⟩)
    have le := span j hj
    have diff : c j ≠ c i := by intro e; rw [e] at le; omega
    have hit := (L.join j (mem_children.mp hj).1 i si diff).mp ji
    rw [offset_step b] at hit
    omega
  intro i hi
  by_cases eq : c i = b
  · exact .inl eq
  refine Or.inr ?_
  have si := (mem_parents.mp hi).1
  by_contra! near
  have le : offset b (c i) ≤ s := by
    by_contra! after
    exact (mem_missing.mp (gap i si after near)).2.2.1 (mem_parents.mp hi).2
  let earlier := (children D S x).filter fun j => offset b (c j) < offset b (c i)
  have start : earlier.Nonempty := by
    refine ⟨f, mem_filter.mpr ⟨hfirst, ?_⟩⟩
    rw [offset_zero.mpr (rfl : c f = b)]
    exact Nat.pos_of_ne_zero (mt offset_zero.mp eq)
  obtain ⟨j, hj, last⟩ := exists_max_image _ (fun j => offset b (c j)) start
  obtain ⟨jx, between⟩ := mem_filter.mp hj
  have clear : offset b (c j) + d < offset b (c i) := by
    have no := L.no_step hf jx hi
    rw [offset_step b] at no
    omega
  have vacant := L.vacant_band hf off b (s := offset b (c j)) ⟨j, jx, rfl⟩
    (fun k hk lt up => lt.not_ge (last k (mem_filter.mpr ⟨hk, by omega⟩)))
  exact L.no_two_bands hf off ⟨a, ha⟩ balance b (by omega) limit vacant gap

end Level
end
end LeanCH.DirectCapstone.Contact
