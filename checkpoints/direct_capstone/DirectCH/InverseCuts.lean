import checkpoints.direct_capstone.DirectCH.ExactSupport

/-! # Deletions and the normalized inverse

A signed change of prices can remove a whole set of rows. Discard the
nonpositive prices and retain the other coordinates. If every retained
row meets its demand, minimality forces a strict lower bound on the
total remaining price. Applying this to the inverse of adjacency gives
a quantitative bound on the amount removed by clipping.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone.UnitLoads
noncomputable section
open Finset
open scoped Matrix

variable {V : Type*} [Fintype V] {q : ℕ} {D : V → V → Prop} [DecidableRel D]
    {a b : V → ℝ}

/-- Delete all nonpositive prices simultaneously. The row assumption
is needed only at strictly positive coordinates and can use signed
prices before deletion. -/
theorem First.positive_part_mass (F : First D q a) (v : V → ℝ) {t : ℝ} (ht : 0 < t)
    (keep : ∃ i, 0 < v i) (drop : ∃ i, v i ≤ 0)
    (rows : ∀ i, 0 < v i → t ≤ ∑ j ∈ outN D i, v j) :
    (q : ℝ) * t < ∑ j, max (v j) 0 := by
  classical
  let S := univ.filter fun i => 0 < v i
  obtain ⟨x, hx⟩ := keep
  obtain ⟨y, hy⟩ := drop
  let _ : Nonempty S := ⟨⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩⟩
  let E := fun i j : S => D i j
  let _ : DecidableRel E := fun i j => inferInstanceAs (Decidable (D i j))
  have small : Fintype.card S < Fintype.card V := by
    rw [Fintype.card_coe, ← card_univ]
    exact card_lt_card ⟨subset_univ _, fun h => hy.not_gt (mem_filter.mp (h (mem_univ y))).2⟩
  have cut (f : V → ℝ) (neg : ∀ i, v i ≤ 0 → f i ≤ 0) :
      ∑ i, f i ≤ ∑ i ∈ S, f i := by
    rw [← sum_sdiff (subset_univ S)]
    exact add_le_of_nonpos_left (sum_nonpos fun i hi =>
      neg i (le_of_not_gt fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _, h⟩)))
  by_contra! cap
  apply F.prior q (Fintype.card S) (.inr ⟨rfl, small⟩)
  apply failure F.hq (D := E) (isQFree_subtype F.free (fun i => i ∈ S))
    (a := fun i => v i / t) (fun i => div_pos (mem_filter.mp i.property).2 ht)
  constructor
  · rw [← sum_div, div_le_iff₀ ht, sum_coe_sort S v]
    refine le_trans ?_ cap
    rw [show S = univ.filter (fun i => 0 < v i) from rfl, sum_filter]
    exact sum_le_sum fun i _ => by split <;> simp
  intro i
  rw [← sum_div, le_div_iff₀ ht, one_mul, outN, sum_filter,
    sum_coe_sort S (fun j => if D i j then v j else 0)]
  have h := rows i (mem_filter.mp i.property).2
  rw [outN, sum_filter] at h
  exact h.trans (cut _ (fun j hj => by split <;> simp [hj]))

/-- The response to a specified vector of row loads. -/
def inverseLoad [DecidableEq V] (D : V → V → Prop) [DecidableRel D] (c : V → ℝ) : V → ℝ :=
  (Matrix.of (adjMat D))⁻¹ *ᵥ c

/-- Divide each response by the price of its vertex. -/
def relativeLoad [DecidableEq V] (D : V → V → Prop) [DecidableRel D] (a c : V → ℝ)
    (i : V) : ℝ := inverseLoad D c i / a i

section
variable (T : Tight D q a b)
include T

/-- Exact cost of arbitrary signed loads. -/
theorem Tight.load_cost (d : V → ℝ) :
    ∑ i, b i * (∑ j ∈ outN D i, d j) = ∑ j, d j := by
  simp only [outN, sum_filter, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have h := congrArg (fun x => x * d j) (T.col j)
  simpa only [inN, sum_filter, sum_mul, mul_ite, ite_mul, mul_zero, zero_mul, one_mul] using h

/-- If the signed update d would leave a row deficient, that row must
be among the deleted coordinates. The total amount clipped then exceeds
the signed cost plus the full available slack. -/
theorem Tight.clip (d : V → ℝ) {t : ℝ} (ht : 0 < t)
    (keep : ∃ i, d i < t * a i) (drop : ∃ i, t * a i ≤ d i)
    (safe : ∀ i, d i < t * a i → ∑ j ∈ outN D i, d j ≤ 0) :
    (∑ i, d i) + ((q : ℝ) - ∑ i, a i) * t < ∑ i, max (d i - t * a i) 0 := by
  let v := fun i => t * a i - d i
  obtain ⟨x, hx⟩ := keep
  obtain ⟨y, hy⟩ := drop
  have bound := T.right.positive_part_mass v ht ⟨x, sub_pos.mpr hx⟩ ⟨y, sub_nonpos.mpr hy⟩
    (fun i hi => by
      simp only [v, sum_sub_distrib, ← mul_sum, T.row, mul_one]
      linarith only [safe i (sub_pos.mp hi)])
  have balance (i : V) : max (v i) 0 = t * a i - d i + max (d i - t * a i) 0 := by
    unfold v
    rcases le_total (d i) (t * a i) with le | le
    · rw [max_eq_left (sub_nonneg.mpr le), max_eq_right (sub_nonpos.mpr le), add_zero]
    rw [max_eq_right (sub_nonpos.mpr le), max_eq_left (sub_nonneg.mpr le)]
    ring
  simp only [balance, sum_add_distrib, sum_sub_distrib, ← mul_sum] at bound
  linarith only [bound]

variable [Nonempty V] [DecidableEq V]

theorem Tight.inverseLoad_row (c : V → ℝ) (i : V) : ∑ j ∈ outN D i, inverseLoad D c j = c i := by
  rw [← matVec_adjMat_eq_outN]
  let A := Matrix.of (adjMat D)
  change (A *ᵥ (A⁻¹ *ᵥ c)) i = c i
  rw [Matrix.mulVec_mulVec, A.mul_nonsing_inv (A.isUnit_iff_isUnit_det.mp T.right.invertible),
    Matrix.one_mulVec]

theorem Tight.inverseLoad_cost (c : V → ℝ) :
    ∑ i, inverseLoad D c i = ∑ i, b i * c i := by
  rw [← T.load_cost]
  simp only [T.inverseLoad_row]

/-- A positive load is permitted only where the corresponding price
will be deleted. Negative entries of c impose no such restriction. -/
theorem Tight.inverse_cut (c : V → ℝ) {t : ℝ} (ht : 0 < t)
    (keep : ∃ i, relativeLoad D a c i < t) (drop : ∃ i, t ≤ relativeLoad D a c i)
    (safe : ∀ i, 0 < c i → t ≤ relativeLoad D a c i) :
    (∑ i, b i * c i) + ((q : ℝ) - ∑ i, a i) * t <
      ∑ i, max (inverseLoad D c i - t * a i) 0 := by
  simp only [relativeLoad, div_lt_iff₀ (T.right.pos _), le_div_iff₀ (T.right.pos _)]
    at keep drop safe
  rw [← T.inverseLoad_cost]
  refine T.clip _ ht keep drop (fun i hi => ?_)
  rw [T.inverseLoad_row]
  exact le_of_not_gt fun h => hi.not_ge (safe i h)



/-- A signed load with positive cost cannot put every positive demand
at a maximum of its relative response, unless all demands are equal. -/
theorem Tight.inverse_maximum (c : V → ℝ) (cost : 0 < ∑ i, b i * c i)
    (peak : ∀ i, 0 < c i → ∀ j, relativeLoad D a c j ≤ relativeLoad D a c i) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, c i = t := by
  classical
  obtain ⟨x, hx⟩ : ∃ i, 0 < c i := by
    by_contra! hn
    exact cost.not_ge (sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (T.left.pos i).le (hn i))
  let t := relativeLoad D a c x
  have upper (i : V) : inverseLoad D c i ≤ t * a i :=
    (div_le_iff₀ (T.right.pos i)).mp (peak x hx i)
  have ht : 0 < t := by
    by_contra! hn
    rw [← T.inverseLoad_cost] at cost
    exact cost.not_ge (sum_nonpos fun i _ => (upper i).trans
      (mul_nonpos_of_nonpos_of_nonneg hn (T.right.pos i).le))
  have eq (i : V) : inverseLoad D c i = t * a i := by
    apply le_antisymm (upper i)
    by_contra! fail
    have bound := T.inverse_cut c ht ⟨i, (div_lt_iff₀ (T.right.pos i)).mpr fail⟩
      ⟨x, le_rfl⟩ (fun j hj => peak j hj x)
    have vanish (j : V) : max (inverseLoad D c j - t * a j) 0 = 0 :=
      max_eq_right (sub_nonpos.mpr (upper j))
    simp only [vanish, sum_const_zero] at bound
    exact bound.not_ge (add_nonneg cost.le (mul_nonneg (sub_nonneg.mpr T.right.fits.1) ht.le))
  refine ⟨t, ht, fun i => ?_⟩
  rw [← T.inverseLoad_row c i]
  simp only [eq, ← mul_sum, T.row, mul_one]

/-- The game with payoff matrix diag(a)⁻¹ A⁻¹ has exactly one symmetric
equilibrium up to scaling. Every nonzero nonnegative strategy supported
on its own best responses must be uniform. -/
theorem Tight.inverse_equilibrium_iff (c : V → ℝ) (nn : ∀ i, 0 ≤ c i)
    (nonzero : ∃ i, 0 < c i) :
    (∀ i, 0 < c i → ∀ j, relativeLoad D a c j ≤ relativeLoad D a c i) ↔
      ∃ t : ℝ, 0 < t ∧ ∀ i, c i = t := by
  constructor
  · obtain ⟨x, hx⟩ := nonzero
    exact T.inverse_maximum c (sum_pos' (fun i _ => mul_nonneg (T.left.pos i).le (nn i))
      ⟨x, mem_univ x, mul_pos (T.left.pos x) hx⟩)
  rintro ⟨t, _, eq⟩ i _ j
  have same : inverseLoad D c = fun k => t * a k := by
    apply Matrix.mulVec_injective_iff_isUnit.mpr T.right.invertible
    funext k
    change matVec (adjMat D) (inverseLoad D c) k = matVec (adjMat D) (fun l => t * a l) k
    rw [matVec_adjMat_eq_outN, matVec_adjMat_eq_outN, T.inverseLoad_row, eq, ← mul_sum,
      T.row, mul_one]
  simp only [relativeLoad, same, mul_div_cancel_right₀ _ (T.right.pos _).ne', le_refl]

/-- A positive inverse diagonal entry forces a strict contribution
away from the diagonal in the same column, even at exact mass q. -/
theorem Tight.inverse_column_cut (i : V)
    (pos : 0 < (Matrix.of (adjMat D))⁻¹ i i) :
    let t := (Matrix.of (adjMat D))⁻¹ i i / a i
    b i + ((q : ℝ) - ∑ k, a k) * t <
      ∑ j ∈ univ.erase i, max ((Matrix.of (adjMat D))⁻¹ j i - t * a j) 0 := by
  let M := (Matrix.of (adjMat D))⁻¹
  let t := M i i / a i
  have ht : 0 < t := div_pos pos (T.right.pos i)
  let c := fun j => if j = i then (1 : ℝ) else 0
  have eq (j : V) : inverseLoad D c j = M j i := by
    simp [inverseLoad, Matrix.mulVec, dotProduct, c, M]
  have peak : relativeLoad D a c i = t := by rw [relativeLoad, eq]
  have keep : ∃ j, relativeLoad D a c j < t := by
    by_contra! all
    obtain ⟨j, hj⟩ := card_pos.mp (show 0 < (inN D i).card from lt_of_lt_of_le (by decide) (T.min_in i))
    have ji := mem_inN.mp hj
    have ne : j ≠ i := by
      rintro rfl
      exact isQFree_irrefl (by have := T.right.hq; omega) T.right.free _ ji
    have le : ∑ k ∈ outN D j, t * a k ≤ ∑ k ∈ outN D j, inverseLoad D c k :=
      sum_le_sum fun k _ => (le_div_iff₀ (T.right.pos k)).mp (all k)
    rw [← mul_sum, T.row, mul_one, T.inverseLoad_row, show c j = 0 by simp [c, ne]] at le
    exact ht.not_ge le
  have cut := T.inverse_cut c ht keep ⟨i, peak.ge⟩ (by
    intro j hj
    by_cases ji : j = i
    · subst j; exact peak.ge
    simp [c, ji] at hj)
  have cost : ∑ j, b j * c j = b i := by simp [c]
  rw [cost] at cut
  simp only [eq] at cut
  rw [← add_sum_erase _ (fun j => max (M j i - t * a j) 0) (mem_univ i), show t * a i = M i i from
    div_mul_cancel₀ _ (T.right.pos i).ne', sub_self, max_self, zero_add] at cut
  exact cut

end

end

end LeanCH.DirectCapstone.UnitLoads
