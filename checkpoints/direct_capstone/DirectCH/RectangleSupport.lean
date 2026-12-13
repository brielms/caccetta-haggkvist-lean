import checkpoints.direct_capstone.DirectCH.ShiftInverse
import checkpoints.direct_capstone.DirectCH.ArcCoupling

/-! # A common strictly profitable support in a rectangular game -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Rectify
open Finset UnitLoads
noncomputable section

variable {I V : Type*} [Fintype I] [Fintype V] [Nonempty V]

/-- If a nonnegative combination of rows is strictly positive, a
subfamily can pay all columns while one positive column price pays
every row of that very subfamily. -/
theorem extract (M : I → V → ℝ) (w : I → ℝ) (wn : ∀ i, 0 ≤ w i)
    (wins : ∀ j, 0 < ∑ i, w i * M i j) :
    ∃ (T : Finset I) (p : I → ℝ) (x : V → ℝ), T.Nonempty ∧
      (∀ i ∈ T, 0 < p i) ∧ (∀ j, 0 < ∑ i ∈ T, p i * M i j) ∧
      (∀ j, 0 < x j) ∧ (∀ i ∈ T, 0 < ∑ j, M i j * x j) := by
  classical
  let Good (S : Finset I) := ∃ p : I → ℝ, (∀ i ∈ S, 0 < p i) ∧
    ∀ j, 0 < ∑ i ∈ S, p i * M i j
  have any : ∃ k, ∃ S : Finset I, Good S ∧ S.card = k := by
    refine ⟨_, univ.filter (fun i => 0 < w i), ⟨w, fun i hi => (mem_filter.mp hi).2, ?_⟩, rfl⟩
    intro j
    rw [sum_subset (filter_subset _ _) (fun i _ h => ?_)]
    · exact wins j
    have eq : w i = 0 := le_antisymm (le_of_not_gt fun hi =>
      h (mem_filter.mpr ⟨mem_univ _, hi⟩)) (wn i)
    rw [eq, zero_mul]
  obtain ⟨S, ⟨p, pp, high⟩, size⟩ := Nat.find_spec any
  have ne : S.Nonempty := by
    by_contra! h
    simpa [h] using high (Classical.arbitrary V)
  let _ : Nonempty S := ne.to_subtype
  have feasible : ∃ x : V → ℝ, (∀ j, 0 ≤ x j) ∧
      ∀ i : S, 0 < ∑ j, M i j * x j := by
    by_contra! bad
    let B := fun (i : S) (j : V) => -(p i * M i j)
    have test (x : V → ℝ) (nn : ∀ j, 0 ≤ x j) : ∃ i : S, 0 ≤ ∑ j, B i j * x j := by
      obtain ⟨i, hi⟩ := bad x nn
      refine ⟨i, ?_⟩
      simp only [B, neg_mul, mul_assoc, sum_neg_distrib, ← mul_sum]
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (pp i i.property).le hi)
    obtain ⟨q, nq, unit, cap⟩ := (Endpoint.minimax B).mp test
    obtain ⟨a, _, best⟩ := exists_max_image univ q univ_nonempty
    obtain ⟨b, _, hb⟩ := exists_ne_zero_of_sum_ne_zero (unit.trans_ne one_ne_zero)
    have ap := ((nq b).lt_of_ne hb.symm).trans_le (best b (mem_univ _))
    let T := S.filter fun i => ∃ hi : i ∈ S, q ⟨i, hi⟩ < q a
    let u (i) := if h : i ∈ S then (q a - q ⟨i, h⟩) * p i else 0
    have wt (i : S) : u i = (q a - q i) * p i := by simp [u, i.property]
    have sub : T ⊆ S := filter_subset _ _
    have gain (j) : 0 < ∑ i ∈ T, u i * M i j := by
      have off (i) (hi : i ∈ S) (miss : i ∉ T) : u i * M i j = 0 := by
        have h : q ⟨i,hi⟩ = q a := (best _ (mem_univ _)).eq_or_lt.resolve_right
          (fun lt => miss (mem_filter.mpr ⟨hi, hi, lt⟩))
        simp [u, hi, h]
      rw [sum_subset sub off, ← sum_coe_sort]
      have c := cap j
      have h := mul_pos ap (high j)
      rw [← sum_coe_sort] at h
      simp only [B, mul_neg, sum_neg_distrib, neg_nonneg] at c
      simp only [wt, sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum]
      exact sub_pos.mpr (lt_of_le_of_lt c h)
    have good : Good T := by
      refine ⟨u, ?_, gain⟩
      intro i hi
      obtain ⟨si, hi', lt⟩ := mem_filter.mp hi
      unfold u
      rw [dite_eq_left si]
      exact mul_pos (sub_pos.mpr lt) (pp i si)
    have lt : T ⊂ S := ⟨sub, fun inc => by
      obtain ⟨_, _, h⟩ := mem_filter.mp (inc a.property)
      exact h.false⟩
    exact (card_lt_card lt).not_ge (size.trans_le (Nat.find_min' any ⟨T, good, rfl⟩))
  obtain ⟨x, nn, pos⟩ := feasible
  let t (i : S) := -(∑ j, M i j) / (∑ j, M i j * x j)
  obtain ⟨a, _, best⟩ := exists_max_image univ t univ_nonempty
  let c := max 0 (t a) + 1
  have cp : 0 < c := (le_max_left _ _).trans_lt (lt_add_one _)
  refine ⟨S, p, fun j => c * x j + 1, ne, pp, high,
    fun j => add_pos_of_nonneg_of_pos (mul_nonneg cp.le (nn j)) one_pos, fun i hi => ?_⟩
  have lt : t ⟨i, hi⟩ < c := (best _ (mem_univ _)).trans_lt
    ((le_max_right _ _).trans_lt (lt_add_one _))
  have l := (div_lt_iff₀ (pos ⟨i,hi⟩)).mp lt
  simp only [mul_add, mul_one, mul_left_comm (M i _) c, sum_add_distrib, ← mul_sum]
  exact neg_lt_iff_pos_add.mp l

end
end LeanCH.DirectCapstone.Rectify
