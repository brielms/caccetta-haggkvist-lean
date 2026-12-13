import checkpoints.direct_capstone.DirectCH.WheelThree

/-! # A lower bound on the total intermediate price loss -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Wheel
open Finset PathPrune SeymourCuts PathPrune.Separation.Price
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {H : Finset V} {a : ℝ} {q r : ℕ}

variable {d : ℕ}

def SparseRows (D : V → V → Prop) [DecidableRel D] (d : ℕ) : Prop :=
  ∀ i, ∀ T ⊆ outN D i, T.Nonempty → ∃ x ∈ T, (outN D x ∩ T).card ≤ d

lemma row_bounds (hf : IsQFree D 3) (deg : ∀ i, r ≤ (outN D i).card)
    (size : Fintype.card V ≤ 3 * r) (sp : SparseRows D d) (i : V) :
    r ≤ (holes D i).card + d ∧ (inN D i).card ≤ r + d := by
  have m := SeymourCuts.mass hf (fun _ => 1) i
  simp only [sum_const, nsmul_eq_mul, mul_one, card_univ] at m
  have eq : 1 + (outN D i).card + (inN D i).card + (holes D i).card = Fintype.card V := by
    exact_mod_cast (show (1 : ℝ) + (outN D i).card + (inN D i).card + (holes D i).card =
      Fintype.card V by linarith only [m])
  have di := deg i
  rcases (outN D i).eq_empty_or_nonempty with h | ne
  · rw [h, card_empty] at di
    omega
  obtain ⟨x, hx, small⟩ := sp i _ (by exact le_rfl) ne
  have l := leave_mass hf (fun _ => zero_le_one) (i := i) (by exact le_rfl) hx
  have g : (reached D i (outN D i)).card ≤ (holes D i).card := by
    refine card_le_card fun j hj => ?_
    obtain ⟨ne, no, back⟩ := mem_gaps.mp (reach_mem.mp hj).1
    exact mem_filter.mpr ⟨mem_univ _, ne.symm, no, back⟩
  simp only [sum_const, nsmul_eq_mul, mul_one] at l
  have u : (outN D x).card ≤ (outN D x ∩ outN D i).card + (reached D i (outN D i)).card := by
    exact_mod_cast (show ((outN D x).card : ℝ) ≤ (outN D x ∩ outN D i).card +
      ((reached D i (outN D i)).card : ℝ) by linarith only [l])
  have := deg x
  omega

omit [DecidableEq V] in
lemma low_count {L : ℕ} (deg : ∀ i, r ≤ (outN D i).card)
    (cap : ∀ i, (inN D i).card ≤ r + d) :
    (univ.filter (fun i => (inN D i).card + L < r)).card * L ≤ Fintype.card V * d := by
  have flip : (∑ i, (inN D i).card) = ∑ i, (outN D i).card := by
    simp only [inN, outN, card_filter]
    rw [sum_comm]
  have floor := sum_le_sum (s := univ) fun i _ => deg i
  have ceil := sum_le_sum (s := univ) fun i _ =>
    (show (inN D i).card + (if (inN D i).card + L < r then L else 0) ≤ r + d by
      have := cap i
      split <;> omega)
  rw [sum_add_distrib, ← sum_filter, flip] at ceil
  simp only [sum_const, smul_eq_mul, card_univ, Nat.mul_add] at floor ceil
  omega

private lemma charge (D : V → V → Prop) [DecidableRel D] (x : V → ℝ)
    (nx : ∀ i, 0 ≤ x i) (cap : ∀ i, r ≤ (holes D i).card + d ∧ (inN D i).card ≤ r + d) :
    crossMass (fun _ => 1) x (arrows D) - crossMass x (fun _ => 1) (gaps D) ≤
      2 * d * ∑ i, x i := by
  have right : crossMass (fun _ => 1) x (arrows D) = ∑ i, x i * (inN D i).card := by
    rw [crossMass, ← univ_inter (arrows _), ← filter_mem_eq_inter, sum_filter,
      Fintype.sum_prod_type, sum_comm]
    simp [inN, card_filter, -sum_boole, mem_arrows, mul_sum]
  have left : crossMass x (fun _ => 1) (gaps D) = ∑ i, x i * (holes D i).card := by
    rw [crossMass, ← univ_inter (gaps _), ← filter_mem_eq_inter, sum_filter,
      Fintype.sum_prod_type]
    simp [holes, card_filter, -sum_boole, mem_gaps, mul_sum, ne_comm]
  rw [right, left, ← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h : ((inN D i).card : ℝ) ≤ (holes D i).card + 2 * (d : ℝ) := by
    have := cap i
    exact_mod_cast (show (inN D i).card ≤ (holes D i).card + 2 * d by omega)
  linarith only [mul_le_mul_of_nonneg_left h (nx i)]

theorem loss (hf : IsQFree D 3) (deg : ∀ i, r ≤ (outN D i).card)
    (size : Fintype.card V ≤ 3 * r) (sp : SparseRows D d)
    (x : V → ℝ) (nx : ∀ i, 0 ≤ x i) (mx : ∀ i, x i ≤ 1)
    (pay : ∀ i, ∀ T ⊆ outN D i, (∑ j ∈ T, (1 - x j)) ≤
      ((reached D i T).card : ℝ) + ((outN D i).card : ℝ) - r) :
    2 * (Fintype.card V : ℝ) ≤ (∑ i, x i)^2 + 4 * d * ∑ i, x i := by
  let w : V → ℝ := fun _ => 1
  let b (i : V) := ((outN D i).card : ℝ) - r
  have h := mixed_gaps (u := w) (b := b) (v := fun i => 1 * w i + (-1) * x i) hf
    (fun _ => zero_le_one) (fun i => by simpa [w, sub_eq_add_neg] using sub_nonneg.mpr (mx i))
    (fun i T st => by simpa [w, b, sub_eq_add_neg, add_assoc] using pay i T st)
  rw [arc_right, gap_square] at h
  have ba : budget w b = pairMass w (arrows D) - Fintype.card V * (r : ℝ) := by
    simp [budget, b, arc_rows, w, sum_sub_distrib]
  have e : pairMass w (gaps D) + 2 * pairMass w (arrows D) =
      (Fintype.card V : ℝ) * (Fintype.card V - 1 : ℝ) := by
    rw [gap_mass hf]
    simp [distinctMass, w]
    ring
  have low : (Fintype.card V : ℝ) * r ≤ pairMass w (arrows D) := by
    have t := sum_le_sum (s := univ) fun i _ =>
      (show (r : ℝ) ≤ (outN D i).card by exact_mod_cast deg i)
    simpa only [w, arc_rows, sum_const, nsmul_eq_mul, card_univ, mul_one, one_mul] using t
  have quad : pairMass x (gaps D) ≤ (∑ i, x i)^2 := by
    rw [gap_rows, sq, sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => nx j)) (nx i)
  have sz : (Fintype.card V : ℝ) ≤ 3 * r := by exact_mod_cast size
  have c := charge (r := r) D x nx (row_bounds hf deg size sp)
  unfold w at *
  linarith only [h, ba, e, low, quad, c, mul_le_mul_of_nonneg_left sz
    (Nat.cast_nonneg (α := ℝ) (Fintype.card V))]

end
end LeanCH.DirectCapstone.Wheel
