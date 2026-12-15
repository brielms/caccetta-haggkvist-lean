import checkpoints.direct_capstone.DirectCH.GapParent

/-! # Charging the excess over 0.304 to the number of missed matches -/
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

theorem max_loss (H : Rates1 D h) (miss : shortfalls D e) (i) :
    lost D h i ≤ (mismatch D i : ℝ) + e i := by
  obtain ⟨T,sub,eq⟩ := (row_max H i).1
  rw [eq]
  apply sub_le_iff_le_add'.mpr
  have a : T.card ≤ (reached D i T).card + (mismatch D i + e i) := miss i T sub
  exact_mod_cast a

/-- For a price cut of shortfall at most f, use the ordinary uniform
bound and a second, affine comparison obtained from the integer bound. -/
private lemma fraction {y : ℝ} {f : ℕ} (lo : 0 ≤ y)
    (top : y ≤ 3427 / 10000)
    (small : f ≤ 15 → y * (3 * (f : ℝ) + 1) ≤ f) :
    y - 304 / 1000 ≤ max 0 ((f : ℝ) - 2) / 100 * y := by
  have aux := mul_le_mul_of_nonneg_right (le_max_right (0:ℝ) ((f:ℝ)-2)) lo
  by_cases hf : f ≤ 15
  · have cp : 0 ≤ (102 - (f : ℝ)) := by apply sub_nonneg.mpr; exact_mod_cast (show f ≤ 102 by omega)
    have m := mul_le_mul_of_nonneg_left (small hf) cp
    have pos : 0 < 3 * (f:ℝ) + 1 := by positivity
    have diff : (102 - (f:ℝ)) * y ≤ 30.4 := by
      apply le_of_mul_le_mul_right _ pos
      linarith only [m,sq_nonneg ((f:ℝ) - 5.4)]
    linarith only [diff,aux]
  have ge : (16 : ℝ) ≤ f := by exact_mod_cast (show 16 ≤ f by omega)
  linarith only [mul_le_mul_of_nonneg_right ge lo,aux,top]

theorem forward_fraction (hf : IsQFree D 3) (reg : ∀ i, (outN D i).card = r)
    (H : Rates1 D h) (miss : shortfalls D e) (ij : j ∈ outN D i) :
    cut (h i j) ≤ 3427 / 10000 ∧
    cut (h i j) - 304 / 1000 ≤
      max 0 ((mismatch D i : ℝ) + e i - 2) / 100 * cut (h i j) := by
  obtain ⟨T,sub,jt,pay⟩ := attains H ij
  have ne : T.Nonempty := ⟨j,jt⟩
  let _ : Nonempty T := ne.to_subtype
  have pos : 0 < (T.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ne)
  let b := (reached D i T).card
  have frac : cut (h i j) * T.card ≤ ((T.card - b : ℕ) : ℝ) := by
    unfold cut
    rw [max_mul_of_nonneg _ _ pos.le,zero_mul]
    refine max_le (Nat.cast_nonneg _) ?_
    have eq : (T.card : ℝ) ≤ ((T.card - b : ℕ) : ℝ) + b := by
      exact_mod_cast (show T.card ≤ T.card - b + b by omega)
    change (b : ℝ) ≤ _ at pay
    linarith only [eq,pay]
  have top : cut (h i j) ≤ 3427 / 10000 := by
    have k := common hf reg i T sub
    have bnd : 1000000 * ((T.card - b : ℕ) : ℝ) ≤ 342699 * (T.card : ℝ) := by
      unfold b
      exact_mod_cast (show 1000000 * (T.card - (reached D i T).card) ≤ 342699 * T.card by omega)
    apply le_of_mul_le_mul_right _ pos
    linarith only [bnd,frac,pos]
  refine ⟨top,?_⟩
  rw [← Nat.cast_add]
  apply fraction (le_max_left ..) top
  intro sm
  let f := mismatch D i + e i
  have m : T.card ≤ b + f := miss i T sub
  have le : T.card - b ≤ f := by omega
  have u := RowRatio.through_fifteen (isQFree_subtype hf (· ∈ T))
    (deficit_degree hf reg sub) (le.trans sm)
  rw [Fintype.card_coe] at u
  change 3 * (T.card - b) < T.card at u
  have k : (T.card - b) * (3 * f + 1) ≤ f * T.card := by
    linarith only [Nat.mul_le_mul_left f (show 3 * (T.card - b) + 1 ≤ T.card by omega),le]
  have kr : ((T.card - b : ℕ) : ℝ) * (3 * (f:ℝ) + 1) ≤ f * (T.card:ℝ) := by exact_mod_cast k
  apply le_of_mul_le_mul_right _ pos
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right frac (by positivity : 0 ≤ 3 * (f:ℝ) + 1)).trans kr

/-- The nonlinear price term costs only the square of the additional
shortfall, after accounting for the supply already forced by the sizes. -/
lemma square_budget (p m : ℕ) :
    max 0 ((p:ℝ) + m - 2) * (p + (m:ℝ)) ≤
      ((p:ℝ) + 1) * ((p:ℝ) - (if p = 0 then 0 else 1) + (m:ℝ)^2 - m) := by
  have a : 0 ≤ (p:ℝ) := Nat.cast_nonneg _
  have b : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
  have pair : (m:ℝ) ≤ (m:ℝ)^2 := by
    exact_mod_cast (show m ≤ m^2 by nlinarith)
  have ok : 0 ≤ ((m:ℝ) - 1) * (m - 2) := by
    rcases le_or_gt m 1 with l|l
    · have v : (m:ℝ) ≤ 1 := by exact_mod_cast l
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith only [v]) (by linarith only [v])
    have v : (2:ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
    exact mul_nonneg (by linarith only [v]) (by linarith only [v])
  rw [max_mul_of_nonneg _ _ (add_nonneg a b),zero_mul]
  by_cases z : p = 0
  · rw [ite_eq_left z,z,Nat.cast_zero]
    apply max_le <;> linarith only [pair,b]
  have v : (1:ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr z
  rw [ite_eq_right z]
  apply max_le
  · exact mul_nonneg (by linarith only [a]) (by linarith only [pair,v])
  have one : 0 ≤ ((m:ℝ) - 1) ^ 2 := sq_nonneg _
  linarith only [mul_le_mul_of_nonneg_right v ok,one]

end MatchCost

end
end LeanCH.DirectCapstone.SquareLift.Shortfall
