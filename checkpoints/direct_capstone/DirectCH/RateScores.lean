import checkpoints.direct_capstone.DirectCH.RateLift

/-! # Combining quota bounds across different demands at the same pivot -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.RowSplit
open Finset UnitLoads
noncomputable section

open Skew RowChoice
open scoped Matrix

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {U S B : Finset V} {i : V} {h x : V → ℝ} {k : ℕ}
    {W : Finset V} {p : Finset V → Finset V → ℝ} {b : V → ℝ} {a : ℝ}

/-- Score g j can charge v j per unit of the shifted branch at j.
The charge can be negative. The Seymour branch pays nothing. -/
structure Quota (D : V → V → Prop) [DecidableRel D] (U : Finset V) (i : V)
    (b : V → ℝ) (c : ℝ) (v : V → ℝ) (g : Matrix V V ℝ) : Prop where
  total : ∀ z, Slice D U i b 1 z → c ≤ ∑ j ∈ U.erase i, g j ⬝ᵥ z
  seymour : ∀ j ∈ U.erase i, ∀ a, 0 ≤ a → ∀ z, Slice D U i b a z →
    (game D 1 *ᵥ z) j = a * b j → g j ⬝ᵥ z ≤ 0
  shifted : ∀ j ∈ U.erase i, ∀ a, 0 ≤ a → ∀ z, Slice D U i b a z →
    (game D 0 *ᵥ z) j = a * b j → (game D 1 *ᵥ z) j ≤ 0 → g j ⬝ᵥ z ≤ a * v j

theorem Quota.bound {c : ℝ} {v : V → ℝ} {g : Matrix V V ℝ}
    (q : Quota D U i b c v g) (sh : Shares U i 1 p) (L : Play D U i 1 p b x) :
    c ≤ ∑ j ∈ U.erase i, p {j} {j} * v j := by
  refine (q.total x L.toSlice).trans (sum_le_sum fun j hj => ?_)
  have sub := singleton_subset_iff.mpr hj
  obtain ⟨y, sum_y, ok⟩ := L.split {j} sub (by simp)
  rw [← sum_y, dotProduct_sum]
  have le : (∑ W ∈ ({j} : Finset V).powerset, g j ⬝ᵥ y W) ≤
      ∑ W ∈ ({j} : Finset V).powerset, if W = {j} then p {j} W * v j else 0 := by
    apply sum_le_sum
    intro W hw
    obtain ⟨sl, br⟩ := ok W hw
    have h := br j (mem_singleton_self _)
    have nn := sh.nn {j} sub (by simp) W hw
    by_cases jw : j ∈ W
    · have eq := Subset.antisymm (mem_powerset.mp hw) (singleton_subset_iff.mpr jw)
      rw [ite_eq_left jw] at h
      rw [ite_eq_left eq]
      exact q.shifted j hj _ nn _ sl h.1 h.2
    have diff : W ≠ {j} := by rintro rfl; simp at jw
    rw [ite_eq_right jw] at h
    rw [ite_eq_right diff]
    exact q.seymour j hj _ nn _ sl h
  simpa using le

/-- A finite sum of scores can contradict a shared solution, even if
each separate demand admits a split. -/
theorem quota_collision {A : Type} [Fintype A] (r : A → V → ℝ)
    (c : A → ℝ) (v : A → V → ℝ) (g : A → Matrix V V ℝ)
    (nn : ∀ l j, 0 ≤ r l j) (q : ∀ l, Quota D U i (r l) (c l) (v l) (g l))
    (gain : 0 < ∑ l, c l) (cost : ∀ j ∈ U.erase i, ∑ l, v l j ≤ 0) :
    ¬ Shared D U i 1 := by
  rintro ⟨p, sh, cols⟩
  have each (l : A) : c l ≤ ∑ j ∈ U.erase i, p {j} {j} * v l j := by
    obtain ⟨z, L⟩ := all_rates_iff.mpr cols (r l) (nn l)
    exact (q l).bound sh L
  have tot := sum_le_sum (s := univ) fun l _ => each l
  rw [sum_comm] at tot
  apply gain.not_ge
  refine tot.trans (sum_nonpos fun j hj => ?_)
  rw [← mul_sum]
  exact mul_nonpos_of_nonneg_of_nonpos
    (sh.nn {j} (singleton_subset_iff.mpr hj) (by simp) {j} (by simp)) (cost j hj)

end
end LeanCH.DirectCapstone.RowSplit
