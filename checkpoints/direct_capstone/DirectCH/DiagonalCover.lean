import checkpoints.direct_capstone.DirectCH.DiagonalInduction

/-! # Every counterexample needs a large cover of the square diagonals -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.DiagonalRepair
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w z : V → ℝ} {t r : ℝ}

open PathPrune

def Fractional (D : V → V → Prop) (f : V → ℝ) : Prop :=
  (∀ i, 0 ≤ f i) ∧ (∀ i, f i ≤ 1) ∧
    ∀ i j, hasWalk D 2 i j → hasWalk D 2 j i → 1 ≤ f i + f j

theorem price_floor (p : Prices D w z t) (hf : IsQFree D 3)
    (nn : ∀ i, 0 ≤ w i) (live : 0 < ∑ i, w i)
    (tp : 0 ≤ t) (tw : 2 * t ^ 2 ≤ 1)
    (deg : ∀ i, (∑ j, w j) ≤ 3 * ∑ j ∈ outN D i, w j) :
    (2 * t - 1) * (∑ i, w i) < 4 * ∑ i, z i := by
  have a := priced_degree (r := (∑ i, w i)/3) p hf nn tp tw (fun i => by linarith only [deg i])
  obtain ⟨i,h⟩ : ∃ i, 0 < w i := by
    by_contra! no
    exact live.not_ge (sum_nonpos fun i _ => no i)
  have sq : 0 < ∑ i, w i ^ 2 :=
    sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ i,pow_pos h 2⟩
  apply lt_of_mul_lt_mul_left _ live.le
  linarith only [a,sq]

omit [Fintype V] [DecidableEq V] [DecidableRel D] in
lemma frac_prices {f : V → ℝ} (nn : ∀ i, 0 ≤ w i) (c : Fractional D f) :
    Prices D w (fun i => 307 / 1000 * f i * w i) (707 / 1000) := by
  have h (i : V) : 0 ≤ f i := c.1 i
  have z (i : V) := c.2.1 i
  refine ⟨fun i => mul_nonneg (mul_nonneg (by norm_num) (h i)) (nn i),fun i =>
    mul_le_mul_of_nonneg_right (by linarith only [z i]) (nn i), ?_⟩
  intro i j a b
  have e := c.2.2 i j a b
  let v := fun x => (707:ℝ)/1000 - 307/1000 * f x
  have small : v i + v j ≤ 1107 / 1000 := by unfold v; linarith only [e]
  have large : 0 ≤ v i + v j := by unfold v; linarith only [z i,z j]
  have bound : v i * v j ≤ 307 / 1000 * (f i + f j) := by
    linarith only [sq_nonneg (v i - v j), mul_self_le_mul_self large small, e]
  have q := mul_le_mul_of_nonneg_right bound (mul_nonneg (nn i) (nn j))
  unfold v at q
  unfold middle
  linarith only [q]

theorem fractional_bound {f : V → ℝ} (hf : IsQFree D 3)
    (nn : ∀ i, 0 ≤ w i) (live : 0 < ∑ i, w i)
    (deg : ∀ i, (∑ j, w j) ≤ 3 * ∑ j ∈ outN D i, w j)
    (c : Fractional D f) :
    207 * (∑ i, w i) < 614 * ∑ i, f i * w i := by
  have a := price_floor (frac_prices nn c) hf nn live (by norm_num) (by norm_num) deg
  simp only [mul_assoc, ← mul_sum] at a
  linarith only [a]

theorem cover_bound {B : Finset V} (hf : IsQFree D 3)
    (nn : ∀ i, 0 ≤ w i) (live : 0 < ∑ i, w i)
    (deg : ∀ i, (∑ j, w j) ≤ 3 * ∑ j ∈ outN D i, w j)
    (hit : Cover D 3 B) :
    (∑ i, w i) ^ 2 < 8 * (∑ i ∈ B, w i) ^ 2 := by
  let t : ℝ := Real.sqrt 2 / 2
  have tp : 0 < t := by unfold t; positivity
  have tw : 2 * t ^ 2 = 1 := by
    unfold t
    linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have lo : 1/2 < t := by nlinarith only [tw,tp]
  have hi : t < 1 := by nlinarith only [tw,tp]
  let z := fun i => if i ∈ B then (1 - t) * w i else 0
  have p : Prices D w z t := by
    refine ⟨?_,?_,?_⟩
    · intro i
      unfold z
      split
      · exact mul_nonneg (sub_nonneg.mpr hi.le) (nn i)
      exact le_rfl
    · intro i
      unfold z
      split
      · exact mul_le_mul_of_nonneg_right (by linarith only [lo]) (nn i)
      exact mul_nonneg tp.le (nn i)
    intro i j a b
    have e := hit i j a b
    have s := mul_nonneg (nn i) (nn j)
    have m := congrArg (fun x => x * (w i * w j)) tw
    have l := mul_le_mul_of_nonneg_right hi.le s
    unfold middle z
    split_ifs with x y y
    · linarith only [m,l,s,mul_le_mul_of_nonneg_right lo.le s]
    · linarith only [m]
    · linarith only [m]
    tauto
  have u := price_floor p hf nn live tp.le tw.le deg
  have eq : ∑ i, z i = (1 - t) * ∑ i ∈ B, w i := by
    unfold z
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, mul_sum]
  rw [eq] at u
  have lt : t * (∑ i, w i) < 2 * ∑ i ∈ B, w i := by
    apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hi.le : 0 ≤ 1 - t)
    linarith only [u,congrArg (fun x => x * ∑ i, w i) tw]
  have lhs := mul_self_lt_mul_self (mul_nonneg tp.le live.le) lt
  linarith only [lhs,congrArg (fun x => x * (∑ i, w i) ^ 2) tw]

end
end LeanCH.DirectCapstone.DiagonalRepair
