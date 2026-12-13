import checkpoints.direct_capstone.DirectCH.WheelLocal

/-! # Counting the cost inside and across the deleted set -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Wheel
open Finset PathPrune SeymourCuts PathPrune.Separation.Price
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {H : Finset V} {a : ℝ} {q r : ℕ}

/-- The ordered nonedges inside the deleted set. -/
def missing (D : V → V → Prop) [DecidableRel D] (H : Finset V) :=
  pairMass (part (fun _ => 1) H) (gaps D)

theorem nonneg (D : V → V → Prop) [DecidableRel D] (H : Finset V) :
    0 ≤ missing D H := by
  have nn (i) : 0 ≤ part (fun _ => 1) H i := by unfold part; split <;> simp
  exact sum_nonneg fun _ _ => mul_nonneg (nn _) (nn _)

private lemma inside (hf : IsQFree D 3) (H : Finset V) :
    missing D H + 2 * (∑ i ∈ H, ((outN D i ∩ H).card : ℝ)) =
      (H.card : ℝ) * (H.card - 1 : ℝ) := by
  let p := part (fun _ => 1) H
  have eq (f : V → ℝ) : (∑ i, p i * f i) = ∑ i ∈ H, f i := by
    simp only [p, part, ite_mul, one_mul, zero_mul, ← sum_filter, filter_mem_eq_inter, univ_inter]
  have d : distinctMass p = (H.card : ℝ) * (H.card - 1 : ℝ) := by
    rw [distinctMass, eq]
    have hp : ∑ i, p i = (H.card : ℝ) := by
      simp only [p, part_sum, univ_inter, sum_const, nsmul_eq_mul, mul_one]
    rw [hp]
    calc
      _ = ∑ _i ∈ H, ((H.card : ℝ) - 1) := sum_congr rfl fun i hi => by simp [p, part, hi]
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have ar : pairMass p (arrows D) = ∑ i ∈ H, ((outN D i ∩ H).card : ℝ) := by
    rw [arc_rows, eq]
    simp only [p, part_sum, sum_const, nsmul_eq_mul, mul_one]
  change pairMass p (gaps D) + _ = _
  rw [gap_mass hf, ar, d]
  ring

private lemma row_cap (thin : Thin D H a) (hf : IsQFree D 3)
    (ha : 0 ≤ a) (deg : ∀ i, r ≤ (outN D i).card) (i : V) :
    ((inN D i).card : ℝ) - a * (holes D i).card ≤
      (2 - a - a^2) * r - (1 + 3 * (r : ℝ) - Fintype.card V) +
      a * (1 + a) * (outN D i ∩ H).card := by
  have m := SeymourCuts.mass hf (fun _ => 1) i
  have l := thin.local_price hf deg i (outN D i) (by exact le_rfl)
  have g : ((reached D i (outN D i)).card : ℝ) ≤ (holes D i).card := by
    refine Nat.cast_le.mpr (card_le_card ?_)
    intro j hj
    obtain ⟨ne, no, back⟩ := mem_gaps.mp (reach_mem.mp hj).1
    exact mem_filter.mpr ⟨mem_univ _, ne.symm, no, back⟩
  rw [tax_sum] at l
  simp only [sum_const, nsmul_eq_mul, mul_one, card_univ] at l m
  have count : ((outN D i ∩ H).card : ℝ) + (outN D i \ H).card = (outN D i).card := by
    exact_mod_cast card_inter_add_card_sdiff (outN D i) H
  have f := mul_le_mul_of_nonneg_left (l.trans (add_le_add g le_rfl))
    (show 0 ≤ 1 + a by positivity)
  have extra := mul_le_mul_of_nonneg_left
    (show (r : ℝ) ≤ (outN D i).card from Nat.cast_le.mpr (deg i)) (sq_nonneg a)
  linarith only [f, extra, m, congrArg (fun x => a * (1 + a) * x) count]

theorem cap (thin : Thin D H a) (hf : IsQFree D 3)
    (ha : 0 ≤ a) (deg : ∀ i, r ≤ (outN D i).card) :
    2 * a * (crossMass (fun _ => 1) (part (fun _ => 1) H) (arrows D) -
        a * crossMass (part (fun _ => 1) H) (fun _ => 1) (gaps D)) +
      a^2 * missing D H ≤
    2 * a * H.card * ((2 - a - a^2) * r - (1 + 3 * (r : ℝ) - Fintype.card V)) +
      a^2 * (1+a) * H.card * (H.card - 1 : ℝ) - a^3 * missing D H := by
  rw [part_right, part_gaps]
  simp only [sum_const, one_mul, nsmul_eq_mul, mul_one]
  have t := sum_le_sum (s := H) fun i _ => row_cap thin hf ha deg i
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul] at t
  linarith only [mul_le_mul_of_nonneg_left t (show 0 ≤ 2 * a by positivity),
    congrArg (fun x => a^2 * (1+a) * x) (inside hf H)]

theorem priced (thin : Thin D H a) (hf : IsQFree D 3) (ha : 0 ≤ a)
    (deg : ∀ i, r ≤ (outN D i).card) :
    2 * a * (pairMass (fun _ => 1) (arrows D) -
      crossMass (fun _ => 1) (part (fun _ => 1) H) (arrows D)) ≤
      (1 + a^2) * pairMass (fun _ => 1) (gaps D) -
      2 * a^2 * crossMass (part (fun _ => 1) H) (fun _ => 1) (gaps D) +
      a^2 * missing D H +
      2 * (pairMass (fun _ => 1) (arrows D) - Fintype.card V * (r : ℝ)) := by
  have nn (i) : 0 ≤ taxed H a i := by by_cases h : i ∈ H <;> simp [taxed, part, h, ha]
  have h := mixed_gaps hf (fun _ => zero_le_one) nn (thin.local_price hf deg)
  unfold taxed at h
  rw [arc_right D (fun _ => 1) (part (fun _ => 1) H), gap_square] at h
  have eq : budget (fun _ => 1) (fun i => ((outN D i).card : ℝ) - r) =
      pairMass (fun _ => 1) (arrows D) - Fintype.card V * (r : ℝ) := by
    simp [budget, arc_rows, sum_sub_distrib]
  rw [eq] at h
  unfold missing
  linarith only [h]

end
end LeanCH.DirectCapstone.Wheel
