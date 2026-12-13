import checkpoints.direct_capstone.DirectCH.QuarterThree

/-! # Counting both ends of each arc in a common nonneighborhood -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Forks
open Finset SeymourCuts
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]


/-- Count the exits inside a pool twice, the vertex itself and its
nonneighbors once each. Each ordered pair then contributes one on
average, before crediting the common successors. -/
def numerator (D : V → V → Prop) [DecidableRel D] (x y z : V) :=
  2 * (core D x y).card + (2 * (pool D x y ∩ outN D z).card +
    1 + (extra D x y z).card)

def credit (D : V → V → Prop) [DecidableRel D] (x y z : V) : ℝ :=
  (numerator D x y z : ℝ) / (pool D x y).card

private lemma ends (hf : IsQFree D 3) (U : Finset V) :
    ∑ z ∈ U, (2 * (U ∩ outN D z).card + 1 + (U ∩ holes D z).card) =
      U.card * U.card := by
  let f (z w : V) : ℕ := if D z w then 1 else 0
  have point (z w : V) :
      f z w + f w z + (if w = z then 1 else 0) + (if w ∈ holes D z then 1 else 0) = 1 := by
    by_cases e : w = z
    · subst w
      simp [f, holes, isQFree_irrefl (by decide : 1 ≤ 3) hf z]
    by_cases a : D z w
    · simp [f, holes, a, e, isQFree_asym (by decide : 2 ≤ 3) hf a]
    by_cases b : D w z <;> simp [f, holes, e, a, b]
  have row (z) (hz : z ∈ U) :
      (∑ w ∈ U, f z w) + (∑ w ∈ U, f w z) + 1 + (U ∩ holes D z).card = U.card := by
    have t := sum_congr (s₁ := U) (s₂ := U) rfl fun w _ => point z w
    simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one, sum_ite_eq', hz,
      ↓reduceIte, ← card_filter, filter_mem_eq_inter] at t
    simpa using t
  have eq := sum_congr (s₁ := U) (s₂ := U) rfl row
  have rev : (∑ z ∈ U, ∑ w ∈ U, f w z) = ∑ w ∈ U, ∑ z ∈ U, f w z := sum_comm
  have deg (z) : (U ∩ outN D z).card = ∑ w ∈ U, f z w := by
    simp only [f, ← card_filter, outN]
    congr 1
    ext; simp
  simp only [sum_add_distrib, ← mul_sum, rev, deg, sum_const, smul_eq_mul] at eq ⊢
  omega

theorem credit_sum (hf : IsQFree D 3) (x y : V) :
    (∑ z ∈ pool D x y, credit D x y z) ≤
      ((pool D x y).card : ℝ) + 2 * (core D x y).card := by
  rcases (pool D x y).eq_empty_or_nonempty with h | h
  · simp [h]
  have tot : ∑ z ∈ pool D x y, numerator D x y z =
      (pool D x y).card * (2 * (core D x y).card + (pool D x y).card) := by
    simp only [numerator, extra]
    rw [sum_add_distrib, sum_const, smul_eq_mul, ends hf, Nat.mul_add]
  unfold credit
  rw [← sum_div, ← Nat.cast_sum, tot]
  push_cast
  have pos : 0 < ((pool D x y).card : ℝ) := by exact_mod_cast card_pos.mpr h
  apply le_of_eq
  field_simp
  ring

end
end LeanCH.DirectCapstone.Forks
