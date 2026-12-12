import checkpoints.direct_capstone.DirectCH.AdaptivePrice

/-! # Pricing the increase in the quadratic term

Only the product of two increments needs an upper bound. One
increment is at most c times the vertex weight. Symmetry accounts
for the two linear terms exactly.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune.Adaptive
open Finset Cost
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {w h p z : V → ℝ} {i j : V} {T : Finset V}

def gain (m I g : ℝ) := m * (I - c * g - stepSize * c * g / 2)

lemma incoming_total (D : V → V → Prop) [DecidableRel D] (w z : V → ℝ) :
    (∑ i, z i * incomingAt D w i) = crossMass w z (arrows D) := by
  rw [crossMass, ← univ_inter (arrows _), ← filter_mem_eq_inter, sum_filter, Fintype.sum_prod_type]
  simp only [incomingAt, inN, sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases e : D i j <;> simp [e, mul_comm]

lemma incoming_self (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) :
    (∑ i, w i * incomingAt D w i) = pairMass w (arrows D) := incoming_total D w w

lemma linked_total (D : V → V → Prop) [DecidableRel D] (w z : V → ℝ) :
    (∑ i, z i * holesAt D w i) = crossMass z w (linked D) := sum_rows_cross _ _ _

lemma linked_self (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) :
    (∑ i, w i * holesAt D w i) = pairMass w (linked D) := linked_total D w w

lemma linked_flip (D : V → V → Prop) [DecidableRel D] (w z : V → ℝ) :
    (∑ i, w i * holesAt D z i) = ∑ i, z i * holesAt D w i := by
  rw [linked_total, linked_total]
  refine sum_bij (fun e _ => e.swap) (fun e he => linked_sym D _ _ he)
    (fun _ _ _ _ h => Prod.swap_injective h) ?_ (fun e _ => mul_comm _ _)
  exact fun e he => ⟨e.swap, linked_sym D _ _ he, Prod.swap_swap e⟩

private lemma price_arc (D : V → V → Prop) [DecidableRel D] (w m : V → ℝ) :
    crossMass w (raised w m) (arrows D) = c * pairMass w (arrows D) +
      stepSize * ∑ i, w i * m i * incomingAt D w i := by
  rw [← incoming_total, ← incoming_self, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by unfold raised; ring

private lemma price_mask (D : V → V → Prop) [DecidableRel D] (nn : ∀ i, 0 ≤ w i)
    {m : V → ℝ} (mn : ∀ i, 0 ≤ m i) (cap : ∀ i, m i ≤ c) :
    pairMass (raised w m) (linked D) ≤ c ^ 2 * pairMass w (linked D) +
      (2 * stepSize * c + stepSize ^ 2 * c) * ∑ i, w i * m i * holesAt D w i := by
  let v := fun i => w i * m i
  have le : pairMass v (linked D) ≤ c * crossMass v w (linked D) := by
    rw [pairMass, crossMass, mul_sum]
    refine sum_le_sum fun x _ => ?_
    have b := mul_le_mul_of_nonneg_left (cap x.2) (nn x.2)
    have a := mul_le_mul_of_nonneg_left b (show 0 ≤ v x.1 from mul_nonneg (nn _) (mn _))
    exact a.trans_eq (by unfold v; ring)
  have eq : pairMass (raised w m) (linked D) = c ^ 2 * pairMass w (linked D) +
      c * stepSize * (crossMass w v (linked D) + crossMass v w (linked D)) +
      stepSize ^ 2 * pairMass v (linked D) := by
    unfold pairMass crossMass
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by unfold v raised; ring
  rw [← linked_total D v w, linked_flip D w v, linked_total D w v] at eq
  rw [show (∑ i, w i * m i * holesAt D w i) = crossMass v w (linked D) from linked_total D w v]
  linarith only [eq, mul_le_mul_of_nonneg_left le (sq_nonneg stepSize)]

namespace Frame
variable (P : Frame D w h)
include P

theorem price_bound {m : V → ℝ} (nn : ∀ i, 0 ≤ m i)
    (cap : ∀ i, m i ≤ c) (small : ∀ i, m i ≤ theta D w i) :
    2 * (∑ i, w i) + 2 * stepSize * (∑ i, w i * gain (m i) (incomingAt D w i) (holesAt D w i))
      ≤ (1 + c ^ 2) * (∑ i, h i) + 2 * beta * pairMass w (arrows D) := by
  have test := P.priced nn small
  rw [price_arc] at test
  have mask := price_mask D P.wn nn cap
  have sum : (∑ i, w i * gain (m i) (incomingAt D w i) (holesAt D w i)) =
      (∑ i, w i * m i * incomingAt D w i) -
        (c + stepSize * c / 2) * ∑ i, w i * m i * holesAt D w i := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by unfold gain; ring
  rw [sum, P.total]
  unfold c at test mask ⊢
  linarith only [test, mask]

lemma small_arcs :
    2 * pairMass w (arrows D) + (∑ i, h i) ≤ (∑ i, w i) ^ 2 := by
  have cost : pairMass w (linked D) ≤ pairMass w (gaps D) :=
    sum_le_sum_of_subset_of_nonneg (linked_subset D)
      (fun e _ _ => mul_nonneg (P.wn _) (P.wn _))
  have js : 0 ≤ ∑ i, w i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  linarith only [cost, js, pair_square P.free w, P.total]

lemma large_mass [Nonempty V] : 36716 / 10000 ≤ ∑ i, w i := by
  obtain ⟨i, low⟩ := weighted_cubic P.free P.wn beta_pos.le beta_lt beta_cubic
  have lo : (29 : ℝ) / 10 ≤ ∑ i, w i := by
    have d := P.floor i
    unfold exitsAt at d
    unfold beta at low
    linarith only [low, P.pos i, d]
  have base := P.price_bound (m := fun _ => 0) (fun _ => le_rfl)
    (fun _ => c_pos.le) P.theta_pos
  simp only [gain, zero_mul, mul_zero, sum_const_zero, add_zero] at base
  unfold c beta at base
  by_contra! bad
  linarith only [base, P.small_arcs, P.small, bad,
    mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr bad.le)]

end Frame

end
end LeanCH.DirectCapstone.PathPrune.Adaptive
