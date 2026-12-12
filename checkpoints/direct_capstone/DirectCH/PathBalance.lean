import checkpoints.direct_capstone.DirectCH.PathClose

/-! # The cost of partial horizontal cuts

Always take every nonneighbor at a chosen set of pivots for the first
selection. A second selection can still use any gap whose head is not
a chosen pivot. Even the first selection alone forces an extra row cost
on a strict shifted failure.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {i j y : V} {E X Y U W : Finset (V × V)}
    {w b : V → ℝ}

open SeymourCuts

def full (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (i : V) :=
  (∑ j ∈ outN D i, w j) - ∑ j ∈ holes D i, w j

def slack (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (i : V) :=
  w i + 3 * (∑ j ∈ outN D i, w j) - ∑ j, w j

def low (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) :=
  univ.filter fun i => full D w i ≤ 0

def byTail (D : V → V → Prop) [DecidableRel D] (S : Finset V) :=
  (gaps D).filter fun x => x.1 ∈ S

def Additional (D : V → V → Prop) [DecidableRel D] (w b : V → ℝ) :=
  Covers D w (fun i => max (full D w i) 0 + b i)

theorem full_sum (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) :
    (∑ i, w i * full D w i) = pairMass w (arrows D) - pairMass w (gaps D) := by
  rw [arc_rows, gap_rows]
  simp only [full, mul_sub, sum_sub_distrib]

theorem gain_at (hf : IsQFree D 3) (nn : ∀ i, 0 ≤ w i) (S : Finset V) :
    (∑ i ∈ S, w i * (slack D w i - 2 * full D w i)) ≤ saving D w (byTail D S) := by
  let P := (arrows D).filter fun x => x.2 ∈ S
  have sub : charge D (byTail D S) ⊆ P := by
    rintro ⟨u, v⟩ h
    obtain ⟨e, j, hj, _⟩ := mem_charge.mp h
    exact mem_filter.mpr ⟨e, (mem_filter.mp hj).2⟩
  have c : pairMass w P = ∑ i ∈ S, w i * ∑ j ∈ inN D i, w j := by
    rw [mass_flip, Fintype.sum_prod_type, ← univ_inter S, ← filter_mem_eq_inter, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S
    · simp [P, hi, inN, sum_filter, mul_sum]
    simp [P, hi]
  have h : pairMass w (byTail D S) = ∑ i ∈ S, w i * ∑ j ∈ holes D i, w j := by
    rw [pair_rows, ← univ_inter S, ← filter_mem_eq_inter, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S
    · have g : rowSet (byTail D S) i = holes D i := by
        ext
        simp [row_mem, byTail, hi, holes, ne_comm]
      simpa [hi] using congrArg (fun T => w i * ∑ j ∈ T, w j) g
    have g : rowSet (byTail D S) i = ∅ := by ext; simp [row_mem, byTail, hi]
    simp [hi, g]
  refine le_trans ?_ (sub_le_sub_left (mass_mono nn sub) _)
  rw [c, h, ← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sub]
  exact le_of_eq (congrArg (w i * ·) (by
    unfold full slack
    linarith only [mass hf w i]))

theorem partial_pressure (hf : IsQFree D 3) (nn : ∀ i, 0 ≤ w i)
    (cover : Additional D w b) (sy : Y ⊆ gaps D)
    (head : ∀ i j, (i, j) ∈ Y → j ∉ low D w) :
    (∑ i ∈ low D w, w i * slack D w i) + saving D w Y ≤ 2 * budget w b := by
  have sep : separate (byTail D (low D w)) Y :=
    fun _ _ h k => head _ _ k (mem_filter.mp h).2
  have le := weighted_gaps hf (show byTail D (low D w) ⊆ gaps D from filter_subset _ _)
    sy sep nn cover
  have ga := gain_at hf nn (low D w)
  have split : budget w (fun i => max (full D w i) 0 + b i) =
      pairMass w (arrows D) - pairMass w (gaps D) -
        (∑ i ∈ low D w, w i * full D w i) + budget w b := by
    rw [← full_sum, budget, budget, low, sum_filter, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    split
    · next h => rw [max_eq_right h]; ring
    next h => rw [max_eq_left (le_of_not_ge h)]; ring
  have eq : (∑ i ∈ low D w, w i * (slack D w i - 2 * full D w i)) =
      (∑ i ∈ low D w, w i * slack D w i) - 2 * ∑ i ∈ low D w, w i * full D w i := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    ring
  linarith only [le, ga, split, eq]

theorem pressure (hf : IsQFree D 3) (nn : ∀ i, 0 ≤ w i)
    (cover : Additional D w b) :
    (∑ i ∈ low D w, w i * slack D w i) ≤ 2 * budget w b := by
  have h := partial_pressure hf nn cover (empty_subset _) (fun _ _ h => (notMem_empty _ h).elim)
  have emp : charge D ∅ = ∅ := by ext ⟨i, j⟩; simp
  simpa [saving, emp, pairMass] using h

theorem row_of_no_partial [Nonempty V] (hf : IsQFree D 3) (pos : ∀ i, 0 < w i)
    (cover : Covers D w (fun i => max (full D w i) 0)) :
    ∃ i, w i + 3 * (∑ j ∈ outN D i, w j) ≤ ∑ j, w j := by
  by_contra! bad
  have ne : (low D w).Nonempty := by
    obtain ⟨i, _, small⟩ := TiedNeighborhoods.ActiveInterval.reverse_witness
      (isQFree_revAdj hf) univ univ_nonempty (p := w) (fun i _ => pos i)
    rw [show TiedNeighborhoods.missing (revAdj D) univ i = holes D i by
      ext j; simp [holes, revAdj]] at small
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, sub_nonpos.mpr small⟩⟩
  have zero : Additional D w (fun _ => 0) := by simpa [Additional] using cover
  have le := pressure hf (fun i => (pos i).le) zero
  have gt := sum_pos (s := low D w) (f := fun i => w i * slack D w i)
    (fun i _ => mul_pos (pos i) (sub_pos.mpr (bad i))) ne
  exact gt.not_ge (by simpa [budget] using le)

end
end LeanCH.DirectCapstone.PathPrune
