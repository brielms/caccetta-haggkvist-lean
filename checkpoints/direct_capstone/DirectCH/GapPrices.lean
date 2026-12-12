import checkpoints.direct_capstone.DirectCH.PathDegree

/-! # A price distribution on any nonempty set of rows

The reverse weighted row theorem and minimax give a way to remove
one unit of weight inside the set. This costs at most the cubic
constant on each row of the set.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune.Cost
open Finset Filter Topology
noncomputable section

variable {V : Type*} [Fintype V] {D : V → V → Prop} [DecidableRel D]
    {w z u p : V → ℝ} {X : Finset (V × V)} {r a : ℝ}

variable [DecidableEq V] {T : Finset V}

private lemma distribution [Nonempty V] (hf : IsQFree D 3) (ha : 0 ≤ a)
    (lt : a < 1) (sg : 0 ≤ cubic a) :
    ∃ p : V → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
      ∀ i, (∑ j ∈ outN D i, p j) ≤ a := by
  let M := fun j i : V => a - if D i j then (1 : ℝ) else 0
  have test (x : V → ℝ) (nn : ∀ i, 0 ≤ x i) : ∃ j, 0 ≤ ∑ i, M j i * x i := by
    obtain ⟨j, small⟩ := weighted_cubic (isQFree_revAdj hf) nn ha lt sg
    refine ⟨j, ?_⟩
    have h := small.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (nn j)) ha)
    rw [outN, sum_filter] at h
    simp only [M, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib, ← mul_sum, sub_nonneg]
    refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) h
    by_cases e : D i j <;> simp [revAdj, e]
  obtain ⟨p, nn, tot, bound⟩ := (Endpoint.minimax M).mp test
  refine ⟨p, nn, tot, fun i => ?_⟩
  simpa only [M, mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib, ← sum_mul,
    tot, one_mul, sub_nonneg, outN, sum_filter] using bound i

theorem on_rows (hf : IsQFree D 3) (ha : 0 ≤ a)
    (lt : a < 1) (sg : 0 ≤ cubic a) (ne : T.Nonempty) :
    ∃ p : V → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ (∀ i, i ∉ T → p i = 0) ∧
      ∀ i ∈ T, (∑ j ∈ outN D i, p j) ≤ a := by
  let _ : Nonempty T := ⟨⟨ne.choose, ne.choose_spec⟩⟩
  obtain ⟨p, nn, tot, bound⟩ := distribution (isQFree_subtype hf (· ∈ T)) ha lt sg
  let z (i : V) : ℝ := if h : i ∈ T then p ⟨i, h⟩ else 0
  have zero (i) (hi : i ∉ T) : z i = 0 := dite_eq_right hi
  have val (i : T) : z i.1 = p i := dite_eq_left i.2
  refine ⟨z, fun i => ?_, ?_, zero, fun i hi => ?_⟩
  · unfold z
    split
    · exact nn _
    · exact le_rfl
  · rw [← sum_subset (subset_univ T) (f := z) (fun i _ hi => zero i hi),
      ← sum_coe_sort]
    simpa only [val] using tot
  · have eq : (∑ j ∈ outN D i, z j) = ∑ j ∈ T, if D i j then z j else 0 := by
      rw [outN, sum_filter]
      exact (sum_subset (subset_univ T) (f := fun j => if D i j then z j else 0)
        fun j _ hj => by simp [zero j hj]).symm
    rw [eq, ← sum_coe_sort]
    simpa only [outN, sum_filter, val] using bound ⟨i, hi⟩

end
end LeanCH.DirectCapstone.PathPrune.Cost
