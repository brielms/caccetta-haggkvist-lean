import checkpoints.direct_capstone.DirectCH.GapDirection
import checkpoints.direct_capstone.DirectCH.GapPrices
import checkpoints.direct_capstone.DirectCH.GapLinked

/-! # A lower bound on the total weight of two-step nonedges

Take the rows of minimum outgoing weight at a minimizer. Minimizing
the price of the pairs gives an upper bound on the average gap cost
of these rows under a distribution supplied by the reverse theorem.
The forward theorem applied to the exits gives a strict lower bound.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune.Cost
open Finset Filter Topology
noncomputable section

variable {V : Type*} [Fintype V] {D : V → V → Prop} [DecidableRel D]
    {w z u p : V → ℝ} {X : Finset (V × V)} {r a : ℝ}

variable [DecidableEq V]

private lemma price_rows (p w : V → ℝ) (X : Finset (V × V)) :
    crossMass p w X = ∑ i, p i * ∑ j ∈ rowSet X i, w j := by
  rw [crossMass, ← univ_inter X, ← filter_mem_eq_inter, sum_filter, Fintype.sum_prod_type]
  simp only [rowSet, sum_filter, mul_sum, mul_ite, mul_zero, mem_filter, mem_univ, true_and]

omit [DecidableEq V] in
private lemma least_rows (f : Feasible D r w) :
    ∃ b : ℝ, r ≤ b ∧ Feasible D b w ∧
      (univ.filter fun i => 0 < w i ∧ (∑ j ∈ outN D i, w j) = b).Nonempty := by
  let S := univ.filter fun i => 0 < w i
  obtain ⟨i, hi⟩ := f.2.1
  have ne : S.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  obtain ⟨k, hk, least⟩ := exists_min_image S (fun i => ∑ j ∈ outN D i, w j) ne
  have kp := (mem_filter.mp hk).2
  exact ⟨_, f.2.2 k kp, ⟨f.1, f.2.1, fun j hj =>
    least j (mem_filter.mpr ⟨mem_univ _, hj⟩)⟩, k, mem_filter.mpr ⟨mem_univ _, kp, rfl⟩⟩

private lemma at_minimum (hf : IsQFree D 3) (hr : 0 < r) (f : Feasible D r w)
    (best : ∀ u, Feasible D r u → pairMass w (linked D) ≤ pairMass u (linked D))
    (ha : 0 < a) (lt : a < 1) (sg : 0 ≤ cubic a) :
    (1 - a) * r ^ 2 < a * pairMass w (linked D) := by
  obtain ⟨b, rb, fb, ne⟩ := least_rows f
  let S := univ.filter fun i => 0 < w i ∧ (∑ j ∈ outN D i, w j) = b
  obtain ⟨p, nn, total, off, bound⟩ := on_rows hf ha.le lt sg ne
  let v (i : V) := a * w i - b * p i
  have bp := hr.trans_le rb
  have same (i : V) (wi : w i = 0) : v i = 0 := by
    have out : i ∉ S := fun hi => (mem_filter.mp hi).2.1.ne wi.symm
    simp [v, wi, off i out]
  have rise (i : V) (hi : 0 < w i) (ri : (∑ j ∈ outN D i, w j) = r) :
      0 ≤ ∑ j ∈ outN D i, v j := by
    have bi := le_antisymm (ri.le.trans rb) (fb.2.2 i hi)
    have si : i ∈ S := mem_filter.mpr ⟨mem_univ _, hi, bi⟩
    simp only [v, sum_sub_distrib, ← mul_sum, bi]
    linarith only [mul_le_mul_of_nonneg_left (bound i si) bp.le]
  have upper : b * crossMass p w (linked D) ≤ a * pairMass w (linked D) := by
    have dir := optimal_direction (linked_sym D) f best same rise
    simpa only [crossMass, pairMass, v, sub_mul, mul_assoc, sum_sub_distrib,
      ← mul_sum, sub_nonneg] using dir
  have ps : (∑ i ∈ S, p i) = 1 :=
    (sum_subset (subset_univ S) (fun i _ hi => off i hi)).trans total
  have price : (1 - a) * b < crossMass p w (linked D) := by
    rw [price_rows, ← sum_subset (subset_univ S)
      (f := fun i => p i * ∑ j ∈ rowSet (linked D) i, w j)
      (fun i _ hi => by rw [off i hi, zero_mul])]
    have row (i) (hi : i ∈ S) := row_cost hf bp fb ha lt sg i (mem_filter.mp hi).2.2
    have pos : ∃ i ∈ S, 0 < p i := by
      by_contra! no
      exact (zero_lt_one : (0 : ℝ) < 1).not_ge (ps.symm.le.trans (sum_nonpos no))
    obtain ⟨k, hk, pk⟩ := pos
    calc
      (1 - a) * b = ∑ i ∈ S, p i * ((1 - a) * b) := by rw [← sum_mul, ps, one_mul]
      _ < _ := sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left (row i hi).le (nn i))
        ⟨k, hk, mul_lt_mul_of_pos_left (row k hk) pk⟩
  calc
    (1 - a) * r ^ 2 ≤ (1 - a) * b ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le rb _) (sub_nonneg.mpr lt.le)
    _ = b * ((1 - a) * b) := by ring
    _ < _ := (mul_lt_mul_of_pos_left price bp).trans_le upper

/-- The price of ordered nonedges linked in at least one direction. -/
theorem linked_bound (hf : IsQFree D 3) (hr : 0 < r) (f : Feasible D r w)
    (ha : 0 < a) (lt : a < 1) (sg : 0 ≤ cubic a) :
    (1 - a) * r ^ 2 < a * pairMass w (linked D) := by
  obtain ⟨z, fz, best⟩ := minimum (linked D) hr f
  exact (at_minimum hf hr fz best ha lt sg).trans_le (mul_le_mul_of_nonneg_left (best w f) ha.le)

/-- No charge on the diagonal and no assumption on the total weight. -/
theorem gap_bound (hf : IsQFree D 3) (hr : 0 < r) (f : Feasible D r w)
    (ha : 0 < a) (lt : a < 1) (sg : 0 ≤ cubic a) :
    (1 - a) * r ^ 2 < a * pairMass w (gaps D) := by
  exact (linked_bound hf hr f ha lt sg).trans_le (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (linked_subset D)
      (fun _ _ _ => mul_nonneg (f.1 _) (f.1 _))) ha.le)

end
end LeanCH.DirectCapstone.PathPrune.Cost
