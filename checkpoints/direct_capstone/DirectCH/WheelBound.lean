import checkpoints.direct_capstone.DirectCH.WheelCosts

/-! # A quadratic bound for deleting vertices from all outgoing neighborhoods -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Wheel
open Finset PathPrune SeymourCuts PathPrune.Separation.Price
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {H : Finset V} {a : ℝ} {q r : ℕ}

/-- Positive gap between the total cost of the whole graph and the
budget for the exceptional vertices. -/
def margin (n r k a : ℝ) :=
  2 * a * (n + k) * (1 + 3 * r - n) -
    ((1 - a)^2 * n * (n - 1 - 2 * r) + 2 * a * (2 - a - a^2) * r * k + a^2 * (1 + a) * k * (k - 1))

private lemma totals (hf : IsQFree D 3) (deg : ∀ i, r ≤ (outN D i).card) :
    (Fintype.card V : ℝ) * r ≤ pairMass (fun _ => 1) (arrows D) ∧
    pairMass (fun _ => 1) (gaps D) + 2 * pairMass (fun _ => 1) (arrows D) =
      (Fintype.card V : ℝ) * (Fintype.card V - 1 : ℝ) := by
  constructor
  · have d := sum_le_sum (s := univ) fun i _ =>
      (show (r : ℝ) ≤ (outN D i).card by exact_mod_cast deg i)
    simpa only [arc_rows, sum_const, nsmul_eq_mul, card_univ, mul_one, one_mul] using d
  rw [gap_mass hf]
  simp [distinctMass]
  ring

/-- The mass of nonedges inside H and the excess above the degree floor
give additional nonnegative terms on the left. -/
theorem Thin.pressure (thin : Thin D H a) (hf : IsQFree D 3) (ha : 0 ≤ a)
    (deg : ∀ i, r ≤ (outN D i).card) :
    margin (Fintype.card V) r H.card a + a^3 * missing D H +
      2 * a * (1 + a) *
        (pairMass (fun _ => 1) (arrows D) - Fintype.card V * (r : ℝ)) ≤ 0 := by
  have total := (totals hf deg).2
  have scaled := congrArg (fun x => (1 + a^2) * x) total
  unfold margin
  linarith only [scaled, priced thin hf ha deg, cap thin hf ha deg]

theorem Thin.bound (thin : Thin D H a) (hf : IsQFree D 3) (ha : 0 ≤ a)
    (deg : ∀ i, r ≤ (outN D i).card) :
    margin (Fintype.card V) r H.card a ≤ 0 := by
  have h := sub_nonneg.mpr (totals hf deg).1
  have m := nonneg D H
  linarith only [thin.pressure hf ha deg, mul_nonneg (pow_nonneg ha 3) m,
    mul_nonneg (show 0 ≤ 2 * a * (1 + a) by positivity) h]

theorem Hits.bound (free : Hits D H (q + 10)) (hf : IsQFree D 3)
    (hq : 0 < q) (deg : ∀ i, r ≤ (outN D i).card) :
    margin (Fintype.card V) r H.card (1 - 1 / (q : ℝ)) ≤ 0 := by
  have qp : (1 : ℝ) ≤ q := by exact_mod_cast hq
  exact (free.thin hq).bound hf (sub_nonneg.mpr ((div_le_one (by positivity)).mpr qp)) deg

theorem Hits.many (free : Hits D H (Fintype.card V + 10)) (hf : IsQFree D 3)
    (deg : ∀ i, r ≤ (outN D i).card) (size : Fintype.card V ≤ 3 * r) :
    Fintype.card V + 2 * H.card ≤ H.card^2 := by
  have h := free.acyclic.bound hf (by norm_num) deg
  have n : (Fintype.card V : ℝ) ≤ 3 * r := by exact_mod_cast size
  have e := mul_le_mul_of_nonneg_left n
    (show 0 ≤ (Fintype.card V : ℝ) + H.card by positivity)
  unfold margin at h
  have m : (Fintype.card V : ℝ) + 2 * H.card ≤ (H.card : ℝ)^2 := by
    linarith only [h, e]
  exact_mod_cast m

theorem short_rim [Nonempty V] (hf : IsQFree D 3)
    (deg : ∀ i, r ≤ (outN D i).card) (size : Fintype.card V ≤ 3 * r)
    (hq : 0 < q) (cover : r ≤ 2 * q * (q - 1)) :
    ¬ Hits D ∅ (q + 10) := by
  intro none
  have h := none.bound hf hq deg
  rw [card_empty, Nat.cast_zero] at h
  have sn : (Fintype.card V : ℝ) ≤ 3 * r := by exact_mod_cast size
  have np : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have qp : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have c : (r : ℝ) ≤ 2 * q * ((q : ℝ)-1) := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hq]
    exact_mod_cast cover
  have pos : 0 < margin (Fintype.card V) r 0 (1 - 1 / (q : ℝ)) := by
    have l : (Fintype.card V : ℝ) - 1 - 2*r < 2 * q * ((q : ℝ)-1)*(1+3 * r-Fintype.card V) := by
      linarith only [sn, c, mul_nonneg (show 0 ≤ 2*(q : ℝ)*(q - 1) from
        mul_nonneg (by positivity) (sub_nonneg.mpr qp)) (sub_nonneg.mpr sn)]
    unfold margin
    have qpos : (0 : ℝ) < q := by positivity
    field_simp
    linarith only [mul_lt_mul_of_pos_left l (mul_pos qpos np)]
  exact pos.not_ge h

end
end LeanCH.DirectCapstone.Wheel
