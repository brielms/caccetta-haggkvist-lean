import checkpoints.direct_capstone.DirectCH.WheelThree
import checkpoints.direct_capstone.DirectCH.CrossCut

/-! # Comparing a global bound on rim length with a common set meeting all rims -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Wheel
open Finset PathPrune SeymourCuts PathPrune.Separation.Price
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {H : Finset V} {a : ℝ} {q r : ℕ}

open SquareRate

private lemma test (hf : IsQFree D 3) (deg : ∀ i, r ≤ (outN D i).card)
    (thin : Thin D H a) :
    TwoPrices D (arrows D) (gaps D) (fun _ => 1) (taxed H a)
      (fun i => ((outN D i).card : ℝ) - r) := by
  intro i T sub
  exact thin.local_price hf deg i T fun _ h =>
    mem_outN.mpr (mem_arrows.mp (row_mem.mp (sub h)))

private lemma free_row (hf : IsQFree D 3) (deg : ∀ i, r ≤ (outN D i).card)
    (thin : Thin D ∅ a) (ha : 0 ≤ a) (i : V) :
    ((inN D i).card : ℝ) - a * (holes D i).card ≤
      (2 - a - a^2) * r - (1 + 3 * (r : ℝ) - Fintype.card V) := by
  simpa only [inter_empty, card_empty, Nat.cast_zero, mul_zero, add_zero] using
    row_cap thin hf ha deg i

/-- The first side uses all successors at rate a. The second uses
the full rate outside H. No quadratic cost inside H is necessary. -/
theorem cross (hf : IsQFree D 3) (deg : ∀ i, r ≤ (outN D i).card)
    (thin : Thin D ∅ a) (ha : 0 ≤ a) (clear : Thin D H 1) :
    ((1 + a) * Fintype.card V + H.card) * (1 + 3 * (r : ℝ) - Fintype.card V) ≤
      (2 - a - a^2) * r * H.card := by
  let w : V → ℝ := fun _ => 1
  let z := part w H
  let b (i : V) := ((outN D i).card : ℝ) - r
  have sym : flipSet (gaps D) = gaps D := by
    ext ⟨x,y⟩
    rw [flip_mem, mem_gaps, mem_gaps]
    exact ⟨fun e => ⟨e.1.symm,e.2.2,e.2.1⟩, fun e => ⟨e.1.symm,e.2.2,e.2.1⟩⟩
  have l : TwoPrices D (arrows D) (gaps D) w (fun _ => a) b := by
    have e : taxed (∅ : Finset V) a = fun _ => a := by funext i; simp [taxed, part]
    rw [← e]
    exact test hf deg thin
  have u : TwoPrices D (arrows D) (flipSet (gaps D)) w (taxed H 1) b := by
    rw [sym]
    exact test hf deg clear
  have nn (i) : 0 ≤ taxed H 1 i := by by_cases h : i ∈ H <;> simp [taxed, part, h]
  have m := CrossCut.bound (F := gaps D) (fun _ => zero_le_one) (fun _ => ha) nn l u
    (fun j i l k x y u v =>
      ⟨(arc_corners hf l k j i y x v u).1, (arc_corners hf j i l k x y u v).2⟩)
  have ba : budget w b = pairMass w (arrows D) - Fintype.card V * (r : ℝ) := by
    simp [budget, b, arc_rows, w, sum_sub_distrib]
  have eq : crossMass w (fun _ => a) (arrows D) = a * pairMass w (arrows D) := by
    simp [crossMass, pairMass, w, mul_comm]
  have eq' : crossMass (fun _ => a) (taxed H 1) (gaps D) =
      a * (pairMass w (gaps D) - crossMass z w (gaps D)) := by
    have flip : crossMass w z (gaps D) = crossMass z w (gaps D) := by
      refine sum_bij (fun e _ => e.swap) ?_ (fun _ _ _ _ e => Prod.swap_injective e) ?_
        (fun _ _ => mul_comm _ _)
      · rintro ⟨i,j⟩ h
        exact flip_mem.mp (sym.symm ▸ h : (i,j) ∈ flipSet (gaps D))
      rintro ⟨i,j⟩ h
      exact ⟨(j,i), flip_mem.mp (sym.symm ▸ h : (i,j) ∈ flipSet (gaps D)), rfl⟩
    rw [← flip]
    unfold crossMass pairMass
    rw [← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold taxed w z
    simp only [w]
    ring
  have cr : crossMass w (taxed H 1) (arrows D) =
      1 * pairMass w (arrows D) + (-1) * crossMass w z (arrows D) := arc_right D w z 1 (-1)
  rw [ba, eq, eq', cr] at m
  have e : pairMass w (gaps D) + 2 * pairMass w (arrows D) =
      (Fintype.card V : ℝ) * (Fintype.card V - 1 : ℝ) := by
    rw [gap_mass hf]
    simp [distinctMass, w]
    ring
  have low : (Fintype.card V : ℝ) * r ≤ pairMass w (arrows D) := by
    have h := sum_le_sum (s := univ) fun i _ =>
      (show (r : ℝ) ≤ (outN D i).card by exact_mod_cast deg i)
    simpa only [w, arc_rows, sum_const, nsmul_eq_mul, card_univ, mul_one, one_mul] using h
  have ub : crossMass w z (arrows D) - a * crossMass z w (gaps D) ≤
      H.card * ((2 - a - a^2) * r - (1 + 3 * (r : ℝ) - Fintype.card V)) := by
    unfold z
    rw [part_right, part_gaps]
    have t := sum_le_sum (s := H) fun i _ => free_row hf deg thin ha i
    rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at t
    simpa only [w, sum_const, one_mul, nsmul_eq_mul, mul_one] using t
  linarith only [ub, m, congrArg (fun x => (1 + a) * x) e,
    mul_le_mul_of_nonneg_left low (show 0 ≤ 1 + 3 * a by positivity)]

end
end LeanCH.DirectCapstone.Wheel
