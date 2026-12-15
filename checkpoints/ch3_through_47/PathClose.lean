import checkpoints.ch3_through_47.PathLift

/-! # Arc and gap row decompositions at cutoff three -/

set_option autoImplicit false
namespace LeanCH.CH3Through47.PathPrune
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D]

def holes (D : V → V → Prop) [DecidableRel D] (i : V) : Finset V :=
  univ.filter fun k => k ≠ i ∧ ¬D i k ∧ ¬D k i

lemma mass (hf : IsQFree D 3) (w : V → ℝ) (i : V) :
    (∑ j ∈ inN D i, w j) + (∑ j ∈ outN D i, w j) +
      (∑ j ∈ holes D i, w j) + w i = ∑ j, w j := by
  have hd1 : Disjoint (inN D i) (outN D i) := by
    rw [disjoint_left]
    intro j hj1 hj2
    exact isQFree_asym (by decide) hf (mem_outN.mp hj2) (mem_inN.mp hj1)
  have hd2 : Disjoint (inN D i ∪ outN D i) (holes D i) := by
    rw [disjoint_left]
    intro j hj1 hj2
    have hh := (mem_filter.mp hj2).2
    rcases mem_union.mp hj1 with h | h
    · exact hh.2.2 (mem_inN.mp h)
    · exact hh.2.1 (mem_outN.mp h)
  have hi_not : i ∉ (inN D i ∪ outN D i ∪ holes D i) := by
    simp only [mem_union, mem_inN, mem_outN, holes, mem_filter, mem_univ, true_and, ne_eq,
      not_true_eq_false, false_and, or_false]
    rintro (h | h) <;> exact isQFree_irrefl (by decide) hf i h
  have huniv : insert i (inN D i ∪ outN D i ∪ holes D i) = univ := by
    ext j
    simp only [mem_insert, mem_union, mem_inN, mem_outN, holes, mem_filter, mem_univ, true_and,
      iff_true]
    by_cases hji : j = i
    · exact Or.inl hji
    · by_cases hij : D i j
      · exact Or.inr (Or.inl (Or.inr hij))
      · by_cases hji' : D j i
        · exact Or.inr (Or.inl (Or.inl hji'))
        · exact Or.inr (Or.inr ⟨hji, hij, hji'⟩)
  have hsum := congrArg (fun S : Finset V => ∑ j ∈ S, w j) huniv
  rw [sum_insert hi_not, sum_union hd2, sum_union hd1] at hsum
  linarith only [hsum]

lemma arc_rows (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) :
    pairMass w (arrows D) = ∑ i, w i * ∑ j ∈ outN D i, w j := by
  rw [pair_rows]
  simp [show ∀ i, rowSet (arrows D) i = outN D i by intro i; ext; simp [row_mem, mem_outN]]

lemma gap_rows (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) :
    pairMass w (gaps D) = ∑ i, w i * ∑ j ∈ holes D i, w j := by
  rw [pair_rows]
  have row (i) : rowSet (gaps D) i = holes D i := by
    ext j
    simp [row_mem, holes, ne_comm]
  simp_rw [row]

theorem excess (hf : IsQFree D 3) (w : V → ℝ) :
    pairMass w (arrows D) - pairMass w (gaps D) =
      ∑ i, w i * (w i + 3 * (∑ j ∈ outN D i, w j) - ∑ j, w j) := by
  have flip : (∑ i, w i * ∑ j ∈ inN D i, w j) = ∑ i, w i * ∑ j ∈ outN D i, w j := by
    simp only [inN, outN, sum_filter, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split <;> simp [mul_comm]
  have each (i) :
      w i + 3 * (∑ j ∈ outN D i, w j) - (∑ j, w j) =
        2 * (∑ j ∈ outN D i, w j) - (∑ j ∈ inN D i, w j) - ∑ j ∈ holes D i, w j := by
    linarith only [mass hf w i]
  rw [arc_rows, gap_rows]
  simp_rw [each, mul_sub, sum_sub_distrib, mul_left_comm (w _) (2 : ℝ), ← mul_sum, flip]
  ring

end
end LeanCH.CH3Through47.PathPrune
