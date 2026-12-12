import checkpoints.direct_capstone.DirectCH.ContactSaddle

/-! # Summing local inequalities over an interval quotient -/

set_option autoImplicit false
namespace LeanCH.DirectCapstone.Contact
open Finset TiedNeighborhoods LeanCH.DirectCapstone.TiedNeighborhoods.Interval
noncomputable section

/-- At most d labels point to a fixed label. -/
theorem before_count {d : ℕ} (a : Label d) :
    (univ.filter fun i : Label d => step i a).card ≤ d := by
  have bound (i) (hi : step i a) : 2 * d < offset a i := by
    rw [offset_step a, offset_zero.mpr (rfl : a = a)] at hi
    omega
  refine le_trans (card_le_card_of_injOn (t := range d)
    (fun i => offset a i - (2 * d + 1)) ?_ ?_) (card_range d).le
  · intro i hi
    have := offset_lt a i
    apply mem_range.mpr
    change offset a i - (2 * d + 1) < d
    have low := bound i (mem_filter.mp hi).2
    omega
  intro i hi j hj same
  have li := bound i (mem_filter.mp hi).2
  have lj := bound j (mem_filter.mp hj).2
  change offset a i - (2 * d + 1) = offset a j - (2 * d + 1) at same
  have eq : offset a i = offset a j := by omega
  exact sub_left_inj.mp (Fin.ext eq)

/-- Sum the local contributions over disjoint cells, and charge any given
vertex at most d times outside the cell being tested. -/
theorem tally {V : Type*} [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {d : ℕ} {R : Finset V} {z : V → ℝ} {U : Label d → Finset V} {g : Label d → V}
    (nn : ∀ i ∈ R, 0 ≤ z i) (sub : ∀ a, U a ⊆ R)
    (dis : ∀ a b, a ≠ b → Disjoint (U a) (U b))
    (small : ∀ a, z (g a) + 3 * (∑ j ∈ children D (U a) (g a), z j) ≤ ∑ j ∈ U a, z j)
    (cost : ∀ i ∈ R, (univ.filter fun a : Label d => D (g a) i ∧ i ∉ U a).card ≤ d) :
    ∃ a, z (g a) + 3 * (∑ j ∈ children D R (g a), z j) ≤ ∑ j ∈ R, z j := by
  let extra (a : Label d) := R.filter fun i => D (g a) i ∧ i ∉ U a
  have split (a) : children D R (g a) = children D (U a) (g a) ∪ extra a := by
    ext i
    simp only [extra, mem_children, mem_union, mem_filter]
    by_cases hi : i ∈ U a
    · simp [hi, sub a hi]
    simp [hi]
  have apart (a) : Disjoint (children D (U a) (g a)) (extra a) :=
    disjoint_left.mpr fun _ hi hj => (mem_filter.mp hj).2.2 (mem_children.mp hi).1
  have local_sum : (∑ a, ∑ i ∈ U a, z i) ≤ ∑ i ∈ R, z i := by
    rw [← sum_biUnion (fun a _ b _ h => dis a b h)]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun i hi _ => nn i hi)
    intro i hi
    obtain ⟨a, _, ha⟩ := mem_biUnion.mp hi
    exact sub a ha
  have extra_sum : (∑ a, ∑ i ∈ extra a, z i) ≤ (d : ℝ) * ∑ i ∈ R, z i := by
    simp only [extra, sum_filter]
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast cost i hi) (nn i hi)
  by_contra! bad
  have gap (a) : (∑ i ∈ R, z i) < (∑ i ∈ U a, z i) + 3 * ∑ i ∈ extra a, z i := by
    have gt := bad a
    rw [split, sum_union (apart a)] at gt
    linarith only [gt, small a]
  have total := sum_lt_sum_of_nonempty univ_nonempty (fun a _ => gap a)
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, sum_add_distrib, ← mul_sum] at total
  push_cast at total
  linarith only [total, local_sum, extra_sum]

end
end LeanCH.DirectCapstone.Contact
