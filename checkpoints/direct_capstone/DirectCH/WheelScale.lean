import checkpoints.direct_capstone.DirectCH.WheelRegion

/-! # A three-level price paying all rows simultaneously -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Wheel
open Finset PathPrune SeymourCuts PathPrune.Separation.Price
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {H : Finset V} {a : ℝ} {q r : ℕ}

variable {k d l L : ℕ}

def cost (n k d l L : ℕ) : ℝ :=
  (k : ℝ) * l + (k * (60 * (L : ℝ) + 2 * d) + n * (d : ℝ) / L) * (d / (l : ℝ)) +
    n * (d : ℝ) / L

private lemma fee (hf : IsQFree D 3) (deg : ∀ i, r ≤ (outN D i).card)
    (sp : SparseRows D d) (x : V → ℝ) (nx : ∀ i, 0 ≤ x i)
    (free : ∀ i ∈ H, x i = 1)
    (tax : ∀ S, Shortfall D r S → Disjoint S H → (d : ℝ) ≤ ∑ j ∈ S, x j)
    (i : V) (T : Finset V) (st : T ⊆ outN D i) :
    (∑ j ∈ T, (1 - x j)) ≤ ((reached D i T).card : ℝ) + ((outN D i).card : ℝ) - r := by
  let S := T \ H
  have sub : S ⊆ outN D i := sdiff_subset.trans st
  have eq : (∑ j ∈ T, (1 - x j)) = S.card - ∑ j ∈ S, x j := by
    have z : ∑ j ∈ T ∩ H, (1 - x j) = 0 := sum_eq_zero fun j hj => by
      rw [free j (mem_inter.mp hj).2, sub_self]
    rw [← sum_inter_add_sum_sdiff T H (fun j => 1 - x j), z, zero_add, sum_sub_distrib]
    simp [S]
  have inc : reached D i S ⊆ reached D i T := by
    intro j hj
    obtain ⟨g, y, hy, a⟩ := reach_mem.mp hj
    exact reach_mem.mpr ⟨g, y, (mem_sdiff.mp hy).1, a⟩
  have m : ((reached D i S).card : ℝ) ≤ (reached D i T).card := Nat.cast_le.mpr (card_le_card inc)
  rw [eq]
  by_cases bad : Shortfall D r S
  · have lo := tax S bad sdiff_disjoint
    have ne : S.Nonempty := by
      obtain ⟨j, _, c⟩ := bad
      have := deg j
      exact card_pos.mp (by omega)
    obtain ⟨j, hj, low⟩ := sp i S sub ne
    have e := leave_mass hf (fun _ => zero_le_one) sub hj
    simp only [sum_const, nsmul_eq_mul, mul_one] at e
    linarith only [lo, m, e, (Nat.cast_le.mpr (deg j) :
      (r : ℝ) ≤ (outN D j).card), (Nat.cast_le.mpr low :
      ((outN D j ∩ S).card : ℝ) ≤ d)]
  have small : r + S.card ≤ (outN D i).card + (reached D i S).card :=
    le_of_not_gt fun c => bad ⟨i, sub, c⟩
  have c : (r : ℝ) + S.card ≤ (outN D i).card + ((reached D i S).card : ℝ) := by
    exact_mod_cast small
  linarith only [m, c, sum_nonneg (s := S) (fun j _ => nx j)]

omit [DecidableEq V] [Fintype V] in
private lemma enough {S : Finset V} (x : V → ℝ) (hl : 0 < l) (big : l ≤ S.card)
    (pay : ∀ i ∈ S, (d : ℝ) / l ≤ x i) : (d : ℝ) ≤ ∑ i ∈ S, x i := by
  have t := sum_le_sum (s := S) pay
  rw [sum_const, nsmul_eq_mul] at t
  apply le_trans _ t
  rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr big) (by positivity)

theorem scales (hf : IsQFree D 3) (deg : ∀ i, r ≤ (outN D i).card)
    (size : Fintype.card V ≤ 3 * r) (sp : SparseRows D d) (no : ¬ Packed D k)
    (hl : 0 < l) (hL : 0 < L) (dl : d ≤ l) (dL : d ≤ L) (order : l ≤ L) :
    2 * (Fintype.card V : ℝ) ≤ (cost (Fintype.card V) k d l L)^2 +
      4 * d * cost (Fintype.card V) k d l L := by
  obtain ⟨H, few, hit⟩ := small_cover hf deg no l
  obtain ⟨U, upper, all⟩ := region hf deg size sp no hL
  let a := (d : ℝ) / l
  let b := (d : ℝ) / L
  let x (i : V) : ℝ := if i ∈ H then 1 else if i ∈ U then a else b
  have na : 0 ≤ a := by unfold a; positivity
  have nb : 0 ≤ b := by unfold b; positivity
  have ma : a ≤ 1 := (div_le_one (by positivity : (0 : ℝ) < l)).mpr (Nat.cast_le.mpr dl)
  have mb : b ≤ 1 := (div_le_one (by positivity : (0 : ℝ) < L)).mpr (Nat.cast_le.mpr dL)
  have nx (i) : 0 ≤ x i := by unfold x; split_ifs <;> positivity
  have mx (i) : x i ≤ 1 := by unfold x; split_ifs <;> first | exact le_rfl | exact ma | exact mb
  have free (i) (hi : i ∈ H) : x i = 1 := by simp [x, hi]
  have tax (S) (bad : Shortfall D r S) (dis : Disjoint S H) : (d : ℝ) ≤ ∑ i ∈ S, x i := by
    by_cases small : S.card ≤ L
    · apply enough x hl (hit S bad dis).le
      intro i hi
      simpa only [x, ite_eq_right (disjoint_left.mp dis hi), ite_eq_left (all S bad small hi)] using
        (le_refl a)
    apply enough x hL (le_of_not_ge small)
    intro i hi
    by_cases h : i ∈ U
    · simp only [x, ite_eq_right (disjoint_left.mp dis hi), ite_eq_left h]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (Nat.cast_le.mpr order)
    simp only [x, ite_eq_right (disjoint_left.mp dis hi), ite_eq_right h, b, le_refl]
  have total : (∑ i, x i) ≤ cost (Fintype.card V) k d l L := by
    have t := sum_le_sum (s := univ) fun i _ =>
      (show x i ≤ part (fun _ => 1) H i + part (fun _ => a) U i + b by
        unfold x part
        split_ifs <;> linarith only [na, nb])
    simp only [sum_add_distrib, part_sum, univ_inter, sum_const, nsmul_eq_mul,
      mul_one, card_univ] at t
    have small : (H.card : ℝ) ≤ k * (l : ℝ) := by exact_mod_cast few
    apply t.trans
    unfold cost
    rw [mul_div_assoc (Fintype.card V : ℝ) (d : ℝ) (L : ℝ)] at upper ⊢
    exact add_le_add (add_le_add small (mul_le_mul_of_nonneg_right upper na)) le_rfl
  have n : 0 ≤ ∑ i, x i := sum_nonneg fun i _ => nx i
  exact (loss hf deg size sp x nx mx (fee hf deg sp x nx free tax)).trans
    (add_le_add (pow_le_pow_left₀ n total 2) (mul_le_mul_of_nonneg_left total (by positivity)))

end
end LeanCH.DirectCapstone.Wheel
