import checkpoints.direct_capstone.DirectCH.AlignedVector

/-! # Descent with a fixed vector shift

The correction below vanishes when the shift is the specified multiple of
the total. With an arbitrary shift it makes the functional monotone under
restriction to an out-closed set. Both the shift and the coefficient stay
fixed, so the estimate can be applied repeatedly.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone.AlignedClosed

open Finset
open scoped Classical
noncomputable section

variable {V ι : Type*} [Fintype V] [Fintype ι] {q : ℕ} {l : ℝ}
  {D : V → V → Prop} [DecidableRel D] {v : V → ι → ℝ}

/-- Squared distance from the chosen multiple of the total. -/
def distance (v : V → ι → ℝ) (l : ℝ) (t : ι → ℝ) : ℝ :=
  ∑ k : ι, (t k - l * ∑ i : V, v i k) ^ 2

/-- The penalized all-shift functional. -/
def corrected (q : ℕ) (D : V → V → Prop) [DecidableRel D] (v : V → ι → ℝ)
    (l : ℝ) (t : ι → ℝ) : ℝ :=
  vectorNormUsqShift q D v t + distance v l t / (l * ((q : ℝ) - l))

/-- The residual at an individual vertex. -/
def row (q : ℕ) (D : V → V → Prop) [DecidableRel D] (v : V → ι → ℝ)
    (t : ι → ℝ) (i : V) (k : ι) : ℝ :=
  t k - (q : ℝ) * ∑ j ∈ outN D i, v j k

/-- Two squares retained at a vertex removed by restriction. -/
def rowCost (q : ℕ) (D : V → V → Prop) [DecidableRel D] (v : V → ι → ℝ)
    (l : ℝ) (t : ι → ℝ) (i : V) : ℝ :=
  ∑ k, ((row q D v t i k - l * v i k) ^ 2 +
    (l * ((q : ℝ) - l) - 1) * (row q D v t i k) ^ 2)

omit [Fintype V] in
/-- The Gram contribution of an ordered nonedge. -/
def missing [DecidableEq V] (D : V → V → Prop) [DecidableRel D] (v : V → ι → ℝ)
    (i j : V) : ℝ :=
  if i ≠ j ∧ ¬ D i j ∧ ¬ D j i then ∑ k, v i k * v j k else 0

theorem at_total (q : ℕ) (D : V → V → Prop) [DecidableRel D] (v : V → ι → ℝ) (l : ℝ) :
    corrected q D v l (fun k => l * ∑ i, v i k) =
      vectorNormUsqShift q D v (fun k => l * ∑ i, v i k) := by
  simp [corrected, distance]

private lemma factor (hl : l ^ 2 + 1 ≤ (q : ℝ) * l) :
    1 ≤ l * ((q : ℝ) - l) := by linarith only [hl]

private lemma lpos (hl : l ^ 2 + 1 ≤ (q : ℝ) * l) : 0 < l := by
  by_contra! bad
  linarith [sq_nonneg l, mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg q) bad]

private lemma expand (q : ℕ) (D : V → V → Prop) [DecidableRel D] (v : V → ι → ℝ) (t : ι → ℝ) :
    vectorNormUsqShift q D v t =
      (∑ i, ∑ k, (row q D v t i k) ^ 2) - (∑ k, t k ^ 2) +
      (∑ k, (∑ i, v i k) ^ 2) - ∑ i, ∑ k, v i k ^ 2 := by
  unfold vectorNormUsqShift normUsqShift row
  simp only [sum_add_distrib, sum_sub_distrib]
  rw [sum_comm, sum_comm (f := fun k i => v i k ^ 2)]

private lemma shift_change (q : ℕ) (D : V → V → Prop) [DecidableRel D] (v : V → ι → ℝ)
    (l : ℝ) (t : ι → ℝ) :
    vectorNormUsqShift q D v t + distance v l t -
      (∑ i, ∑ k, (row q D v t i k - l * v i k) ^ 2) =
    vectorNormUsqShift q D v (fun k => l * ∑ i, v i k) -
      ∑ i, ∑ k, (l * ((∑ x, v x k) - v i k) -
        (q : ℝ) * ∑ j ∈ outN D i, v j k) ^ 2 := by
  have one (k : ι) :
      normUsqShift q D (fun i => v i k) (t k) + (t k - l * ∑ i, v i k) ^ 2 -
        (∑ i, (row q D v t i k - l * v i k) ^ 2) =
      normUsqShift q D (fun i => v i k) (l * ∑ i, v i k) -
        ∑ i, (l * ((∑ x, v x k) - v i k) -
          (q : ℝ) * ∑ j ∈ outN D i, v j k) ^ 2 := by
    have h (i : V) :
        (row q D v t i k) ^ 2 - (row q D v t i k - l * v i k) ^ 2 =
        (l * (∑ x, v x k) - (q : ℝ) * ∑ j ∈ outN D i, v j k) ^ 2 -
          (l * ((∑ x, v x k) - v i k) - (q : ℝ) * ∑ j ∈ outN D i, v j k) ^ 2 +
          2 * l * (t k - l * ∑ x, v x k) * v i k := by
      unfold row
      ring
    have step := sum_congr (s₁ := univ) rfl fun i _ => h i
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, row] at step
    unfold normUsqShift row
    linear_combination step
  have h := sum_congr (s₁ := univ) rfl fun k _ => one k
  simp only [sum_sub_distrib, sum_add_distrib] at h
  rw [sum_comm (f := fun k i => (row q D v t i k - l * v i k) ^ 2),
    sum_comm (f := fun k i => (l * ((∑ x, v x k) - v i k) -
      (q : ℝ) * ∑ j ∈ outN D i, v j k) ^ 2)] at h
  exact h

/-- All dependence on the shift outside the nonnegative row terms is a
single multiple of its squared norm, independent of the vertex set. -/
theorem identity [DecidableEq V] (hf : IsQFree D 2) (hl : l ^ 2 + 1 ≤ (q : ℝ) * l)
    (v : V → ι → ℝ) (t : ι → ℝ) :
    l * ((q : ℝ) - l) * corrected q D v l t +
        (l * ((q : ℝ) - l) - 1) * (∑ k, t k ^ 2) =
      (∑ i, rowCost q D v l t i) + l * (q : ℝ) * ∑ i, ∑ j, missing D v i j := by
  have pos : 0 < l * ((q : ℝ) - l) := lt_of_lt_of_le zero_lt_one (factor hl)
  have h := AlignedVector.identity (q := q) hf v l
  rw [corrected, mul_add, mul_div_cancel₀ _ pos.ne']
  unfold rowCost missing
  simp only [sum_add_distrib, ← mul_sum]
  linear_combination shift_change q D v l t + h +
    (l * ((q : ℝ) - l) - 1) * expand q D v t

private lemma rows_on (S : Finset V) (hS : ∀ i ∈ S, ∀ j, D i j → j ∈ S)
    (q : ℕ) (v : V → ι → ℝ) (l : ℝ) (t : ι → ℝ) :
    (∑ i : S, rowCost q (fun a b : S => D a b) (fun a : S => v a) l t i) =
      ∑ i ∈ S, rowCost q D v l t i := by
  rw [← sum_coe_sort S (rowCost q D v l t)]
  refine sum_congr rfl fun i _ => ?_
  have keep (k : ι) :
      (∑ j ∈ outN (fun a b : S => D a b) i, v j k) = ∑ j ∈ outN D i, v j k := by
    rw [sum_outN_eq, sum_outN_eq, sum_coe_sort S (fun j => if D i j then v j k else 0)]
    apply sum_subset (subset_univ _)
    intro j _ hj
    exact ite_eq_right (fun hit => hj (hS i i.property j hit))
  unfold rowCost row
  simp_rw [keep]

omit [Fintype V] in
private lemma missing_on [DecidableEq V] (S : Finset V)
    (D : V → V → Prop) [DecidableRel D] (v : V → ι → ℝ) :
    (∑ i : S, ∑ j : S, missing (fun a b : S => D a b) (fun a : S => v a) i j) =
      ∑ i ∈ S, ∑ j ∈ S, missing D v i j := by
  rw [← sum_coe_sort S (fun i => ∑ j ∈ S, missing D v i j)]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_coe_sort S (missing D v i)]
  refine sum_congr rfl fun j _ => ?_
  simp only [missing, ne_eq, Subtype.val_inj]

/-- Exact difference under restriction to an out-closed subset. The two
nonedge sums count each lost ordered pair once. -/
theorem difference [DecidableEq V] (hf : IsQFree D 2) (hl : l ^ 2 + 1 ≤ (q : ℝ) * l)
    (S : Finset V) (hS : ∀ i ∈ S, ∀ j, D i j → j ∈ S)
    (v : V → ι → ℝ) (t : ι → ℝ) :
    l * ((q : ℝ) - l) * (corrected q D v l t -
        corrected q (fun i j : S => D i j) (fun i : S => v i) l t) =
      (∑ i ∈ Sᶜ, rowCost q D v l t i) + l * (q : ℝ) *
        ((∑ i ∈ Sᶜ, ∑ j, missing D v i j) + ∑ i ∈ S, ∑ j ∈ Sᶜ, missing D v i j) := by
  have h := identity (isQFree_subtype hf (· ∈ S)) hl (fun i : S => v i) t
  rw [rows_on S hS, missing_on S] at h
  have edges := sum_congr (s₁ := S) rfl fun i _ => sum_add_sum_compl S (missing D v i)
  rw [sum_add_distrib] at edges
  linear_combination identity hf hl v t - h - sum_add_sum_compl S (rowCost q D v l t) -
    l * (q : ℝ) * (sum_add_sum_compl S (fun i => ∑ j, missing D v i j) + edges)

private lemma nonneg_row (hl : l ^ 2 + 1 ≤ (q : ℝ) * l)
    (D : V → V → Prop) [DecidableRel D] (v : V → ι → ℝ) (t : ι → ℝ) (i : V) :
    0 ≤ rowCost q D v l t i := by
  exact sum_nonneg fun _ _ => add_nonneg (sq_nonneg _)
    (mul_nonneg (sub_nonneg.mpr (factor hl)) (sq_nonneg _))

omit [Fintype V] in
private lemma nonneg_missing [DecidableEq V]
    (hne : ∀ i j : V, i ≠ j → ¬ D i j → ¬ D j i → 0 ≤ ∑ k : ι, v i k * v j k)
    (i j : V) : 0 ≤ missing D v i j := by
  unfold missing
  split_ifs with h
  · exact hne i j h.1 h.2.1 h.2.2
  exact le_rfl

/-- The correction makes restriction monotone at the same arbitrary shift.
No condition on the direction of the smaller graph's total is needed. -/
theorem outClosed_le (hf : IsQFree D 2) (hl : l ^ 2 + 1 ≤ (q : ℝ) * l)
    (hne : ∀ i j : V, i ≠ j → ¬ D i j → ¬ D j i → 0 ≤ ∑ k : ι, v i k * v j k)
    (S : Finset V) (hS : ∀ i ∈ S, ∀ j, D i j → j ∈ S) (t : ι → ℝ) :
    corrected q (fun i j : S => D i j) (fun i : S => v i) l t ≤ corrected q D v l t := by
  have pos : 0 < l * ((q : ℝ) - l) := lt_of_lt_of_le zero_lt_one (factor hl)
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ pos
  rw [difference hf hl S hS]
  refine add_nonneg (sum_nonneg fun i _ => nonneg_row hl D v t i) ?_
  refine mul_nonneg (mul_nonneg (lpos hl).le (Nat.cast_nonneg _)) (add_nonneg ?_ ?_)
  · exact sum_nonneg fun i _ => sum_nonneg fun j _ => nonneg_missing hne i j
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => nonneg_missing hne i j

/-- When the original shift is aligned, the lost correction is exactly
the squared norm of the discarded total multiplied by l / (q - l). -/
theorem aligned_outClosed_le [DecidableEq V] (hf : IsQFree D 2)
    (hl : l ^ 2 + 1 ≤ (q : ℝ) * l)
    (hne : ∀ i j : V, i ≠ j → ¬ D i j → ¬ D j i → 0 ≤ ∑ k : ι, v i k * v j k)
    (S : Finset V) (hS : ∀ i ∈ S, ∀ j, D i j → j ∈ S) :
    vectorNormUsqShift q (fun i j : S => D i j) (fun i : S => v i)
        (fun k => l * ∑ i, v i k) +
      l / ((q : ℝ) - l) * (∑ k : ι, (∑ i ∈ Sᶜ, v i k) ^ 2) ≤
    vectorNormUsqShift q D v (fun k => l * ∑ i, v i k) := by
  have h := outClosed_le hf hl hne S hS (fun k => l * ∑ i, v i k)
  rw [at_total, corrected] at h
  have diff (k : ι) :
      (l * (∑ i, v i k) - l * ∑ i : S, v i k) ^ 2 = l ^ 2 * (∑ i ∈ Sᶜ, v i k) ^ 2 := by
    rw [sum_coe_sort S (fun i => v i k), ← sum_add_sum_compl S (fun i => v i k)]
    ring
  unfold distance at h
  simp_rw [diff] at h
  rw [← mul_sum, sq l, mul_assoc, mul_div_mul_left _ _ (lpos hl).ne', ← div_mul_eq_mul_div] at h
  exact h

/-- For arbitrary shifts, one row with large residual suffices. -/
theorem of_large_row (hf : IsQFree D 2) (hl : l ^ 2 + 1 ≤ (q : ℝ) * l)
    (hne : ∀ i j : V, i ≠ j → ¬ D i j → ¬ D j i → 0 ≤ ∑ k : ι, v i k * v j k)
    (t : ι → ℝ) (i : V) (hr : (∑ k, t k ^ 2) ≤ ∑ k, row q D v t i k ^ 2) :
    0 ≤ corrected q D v l t := by
  have scale : 0 < l * ((q : ℝ) - l) := lt_of_lt_of_le zero_lt_one (factor hl)
  have one := single_le_sum (f := rowCost q D v l t)
    (fun _ _ => nonneg_row hl D v t _) (mem_univ i)
  have pay : (l * ((q : ℝ) - l) - 1) * (∑ k, t k ^ 2) ≤ rowCost q D v l t i := by
    unfold rowCost
    rw [sum_add_distrib, ← mul_sum]
    exact (mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr (factor hl))).trans
      (le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _))
  have other := mul_nonneg (mul_nonneg (lpos hl).le (Nat.cast_nonneg q : (0 : ℝ) ≤ q))
    (sum_nonneg (s := univ) fun (i : V) _ =>
      sum_nonneg (s := univ) fun (j : V) _ => nonneg_missing hne i j)
  apply nonneg_of_mul_nonneg_right _ scale
  linarith only [identity hf hl v t, pay, one, other]

theorem of_sink (hf : IsQFree D 2) (hl : l ^ 2 + 1 ≤ (q : ℝ) * l)
    (hne : ∀ i j : V, i ≠ j → ¬ D i j → ¬ D j i → 0 ≤ ∑ k : ι, v i k * v j k)
    (t : ι → ℝ) (s : V) (hs : ∀ j, ¬ D s j) :
    0 ≤ corrected q D v l t := by
  apply of_large_row hf hl hne t s
  simp [row, outN, hs]

private theorem terminal [Nonempty V] (D : V → V → Prop) :
    ∃ S : Finset V, S.Nonempty ∧ (∀ i ∈ S, ∀ j, D i j → j ∈ S) ∧
      StronglyConnected (fun i j : S => D i j) := by
  let reach (u : V) := univ.filter fun z => ∃ n, hasWalk D n u z
  obtain ⟨x, _, hx⟩ := exists_min_image univ (fun u => (reach u).card) univ_nonempty
  have close (i : V) (hi : i ∈ reach x) (j : V) (e : D i j) : j ∈ reach x := by
    obtain ⟨n, p⟩ := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _, n + 1, hasWalk_append p (show hasWalk D 1 i j from
      ⟨j, e, rfl⟩)⟩
  refine ⟨reach x, ⟨x, mem_filter.mpr ⟨mem_univ _, 0, rfl⟩⟩, close, ?_⟩
  intro u z
  have sub : reach u ⊆ reach x := by
    intro i hi
    obtain ⟨n, p⟩ := (mem_filter.mp u.property).2
    obtain ⟨m, r⟩ := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _, n + m, hasWalk_append p r⟩
  have eq : reach u = reach x := eq_of_subset_of_card_le sub (hx _ (mem_univ _))
  have hz : z.val ∈ reach u := eq.symm ▸ z.property
  obtain ⟨n, p⟩ := (mem_filter.mp hz).2
  have inside : ∀ k, ∀ a : reach x, hasWalk D k a z →
      hasWalk (fun i j : reach x => D i j) k a z := by
    intro k
    induction k with
    | zero => exact fun a h => Subtype.ext h
    | succ k ih =>
      intro a h
      obtain ⟨b, e, next⟩ := h
      exact ⟨⟨b, close a a.property b e⟩, e, ih _ next⟩
  exact ⟨n, inside _ _ p⟩

/-- Every strict failure on a nonempty graph restricts to a terminal
strongly connected component with exactly the same shift and coefficient. -/
theorem strong_failure [Nonempty V] (hf : IsQFree D 2) (hl : l ^ 2 + 1 ≤ (q : ℝ) * l)
    (hne : ∀ i j : V, i ≠ j → ¬ D i j → ¬ D j i → 0 ≤ ∑ k : ι, v i k * v j k)
    {t : ι → ℝ} (bad : corrected q D v l t < 0) :
    ∃ S : Finset V, S.Nonempty ∧ (∀ i ∈ S, ∀ j, D i j → j ∈ S) ∧
      StronglyConnected (fun i j : S => D i j) ∧
      corrected q (fun i j : S => D i j) (fun i : S => v i) l t < 0 := by
  obtain ⟨S, ne, close, strong⟩ := terminal D
  exact ⟨S, ne, close, strong, lt_of_le_of_lt (outClosed_le hf hl hne S close t) bad⟩

end
end LeanCH.DirectCapstone.AlignedClosed
