import checkpoints.direct_capstone.DirectCH.GapFraction

/-! # Paying for the shared discount one parent at a time -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift.Shortfall
open Finset
open scoped Classical
noncomputable section

open PathPrune Duplex DiagonalRepair SquareRate

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w v a x y : V → ℝ} {h f : V → V → ℝ} {c d : ℝ} {r : ℕ}


namespace MatchCost

variable {g : V → V → ℝ} {i j : V} {e : V → ℕ}

/-- The part of y charged to the single unit reserved for a column. -/
def share (D : V → V → Prop) [DecidableRel D] (g : V → V → ℝ) (i j : V) :=
  if mismatch D j = 0 then 0 else cut (g j i) / lost (revAdj D) g j

/-- Cost assigned to one unit of forward deficit in the row. -/
def fee (p m : ℕ) : ℝ := max 0 ((p : ℝ) + m - 2) / ((p : ℝ) + 1)

lemma fee_nn (p m : ℕ) : 0 ≤ fee p m :=
  div_nonneg (le_max_left ..) (by positivity)

theorem share_column (hf : IsQFree D 3) (reg : ∀ i, (outN D i).card = r)
    (size : Fintype.card V = 3 * r) (G : Rates1 (revAdj D) g) (j) :
    ∑ i ∈ inN D j, share D g i j = high D j := by
  by_cases hj : mismatch D j = 0
  · simp [share,high,hj]
  have rev := reverse_min hf reg size G j
  rw [high,ite_eq_right hj] at rev
  have one : (1 : ℝ) ≤ mismatch D j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
  have pos : 0 < lost (revAdj D) g j := by linarith only [one,rev]
  simp only [share,high,ite_eq_right hj,← sum_div]
  exact div_self pos.ne'

private lemma allocate {x y z : ℝ} {p m : ℕ}
    (nx : 0 ≤ x) (nz : 0 ≤ z) (le : z ≤ y) (one : ((p : ℝ) + 1) * z ≤ 1)
    (top : x ≤ 3427 / 10000)
    (raise : x - 304 / 1000 ≤ max 0 ((p : ℝ) + m - 2) / 100 * x) :
    10000 * (x * y) + 387 * z ≤ 3427 * y + 100 * (fee p m * x) := by
  have stay := mul_le_mul_of_nonneg_right top (sub_nonneg.mpr le)
  have extra := mul_le_mul_of_nonneg_right raise nz
  have fit := mul_le_mul_of_nonneg_left one (mul_nonneg (fee_nn p m) nx)
  have eq : fee p m * x * (((p : ℝ) + 1) * z) = max 0 ((p : ℝ) + m - 2) * x * z := by
    unfold fee
    field_simp
  rw [eq] at fit
  linarith only [stay,extra,fit]

theorem per_arc (hf : IsQFree D 3) (reg : ∀ i, (outN D i).card = r)
    (size : Fintype.card V = 3 * r) (H : Rates1 D h) (G : Rates1 (revAdj D) g)
    (miss : shortfalls D e) (ij : j ∈ outN D i) :
    10000 * (cut (h i j) * cut (g j i)) + 387 * share D g i j ≤
      3427 * cut (g j i) + 100 * (fee (mismatch D i) (e i) * cut (h i j)) := by
  obtain ⟨top,raise⟩ := forward_fraction hf reg H miss ij
  have shares : 0 ≤ share D g i j ∧ share D g i j ≤ cut (g j i) ∧
      ((mismatch D i : ℝ) + 1) * share D g i j ≤ 1 := by
    unfold share
    split
    · exact ⟨le_rfl,le_max_left ..,by simp⟩
    next hj =>
      obtain ⟨one,b⟩ := parent_share hf reg size G ij hj
      have pos := zero_lt_one.trans_le one
      rw [← mul_div_assoc]
      exact ⟨div_nonneg (le_max_left ..) pos.le,div_le_self (le_max_left ..) one,
        (div_le_one pos).mpr b⟩
  exact allocate (le_max_left ..) shares.1 shares.2.1 shares.2.2 top raise

theorem priced_row (H : Rates1 D h) (miss : shortfalls D e) (i) :
    fee (mismatch D i) (e i) * lost D h i ≤
      (mismatch D i : ℝ) - high D i + (e i : ℝ) ^ 2 - e i := by
  refine le_trans (mul_le_mul_of_nonneg_left (max_loss H miss i) (fee_nn _ _)) ?_
  unfold fee
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm (_ - (e i : ℝ))]
  exact square_budget _ _

theorem priced_meet (hf : IsQFree D 3) (reg : ∀ i, (outN D i).card = r)
    (size : Fintype.card V = 3 * r) (H : Rates1 D h) (G : Rates1 (revAdj D) g)
    (miss : shortfalls D e) :
    10000 * meet D h g + 387 * (∑ i, high D i) ≤
      3427 * (∑ j, lost (revAdj D) g j) +
      100 * (∑ i, ((mismatch D i : ℝ) - high D i + (e i : ℝ) ^ 2 - e i)) := by
  have pay := sum_le_sum (s := univ) fun i _ => sum_le_sum fun j ij =>
    per_arc hf reg size H G miss (i := i) (j := j) ij
  simp only [sum_add_distrib,← mul_sum] at pay
  rw [orient_sum D (share D g),orient_sum D (fun i j => cut (g j i))] at pay
  simp_rw [share_column hf reg size G] at pay
  exact pay.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sum_le_sum (fun i _ => priced_row H miss i)) (by norm_num)))

end MatchCost

end
end LeanCH.DirectCapstone.SquareLift.Shortfall
