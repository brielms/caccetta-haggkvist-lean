import checkpoints.compromise_generic_20261201.cg_PairMoment

namespace CH.CompromiseGeneric.PairMoment
open Finset

variable {V : Type*} [DecidableEq V]

/-- Sampling two distinct labels recovers a product of two different
population totals. Both functions may be signed. -/
theorem ordered_product (S : Finset V) (w v : V → ℤ) :
    (∑ x ∈ S, ∑ y ∈ S.erase x, (w x*v x+((S.card-1 : ℕ) : ℤ)*w x*v y)) =
      ((S.card-1 : ℕ) : ℤ)*(∑ x ∈ S, w x)*(∑ y ∈ S, v y) := by
  let m : ℤ := ↑(S.card-1)
  calc
    _ = ∑ x ∈ S, w x*(m*(∑ y ∈ S, v y)) := by
      refine sum_congr rfl fun x hx => ?_
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_erase_of_mem hx,←mul_sum]
      rw [← sum_erase_add S v hx]
      dsimp [m]; ring
    _ = _ := by rw [←sum_mul]; dsimp [m]; ring

/-- Two consecutive integers have a nonnegative product. -/
theorem consecutive_product (x t : ℤ) : 0 ≤ (x-t)*(x-t-1) := by
  by_cases h : x≤t
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact mul_nonneg (by omega) (by omega)

/-- Integer population totals permit a unit gap between the two factors.
The thresholds, functions and population size are all free. -/
theorem ordered_consecutive (S : Finset V) (f : V → ℤ) (t : ℤ) :
    let w := fun x => (S.card : ℤ)*f x-t
    let v := fun x => (S.card : ℤ)*f x-(t+1)
    0 ≤ ∑ x ∈ S, ∑ y ∈ S.erase x, (w x*v x+((S.card-1 : ℕ) : ℤ)*w x*v y) := by
  dsimp only
  rw [ordered_product]
  simp only [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  have pos := consecutive_product (∑ x ∈ S, f x) t
  have scaled := mul_nonneg (show 0 ≤ ((S.card-1 : ℕ) : ℤ)*(S.card : ℤ)^2 by positivity) pos
  linear_combination scaled

end CH.CompromiseGeneric.PairMoment

/-- info: 'CH.CompromiseGeneric.PairMoment.ordered_consecutive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.PairMoment.ordered_consecutive
