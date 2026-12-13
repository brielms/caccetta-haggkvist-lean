import checkpoints.direct_capstone.DirectCH.DenseCut

/-! # Forcing an entire dense outgoing neighborhood across a cut -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.RankOrder
open Finset UnitLoads
noncomputable section

open SeymourCuts
variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {B : Finset V} {w : V → ℝ}

variable {r d u q : ℕ}

/-- Number of ordered pairs of distinct nonadjacent vertices within B. -/
def holesInside (D : V → V → Prop) [DecidableRel D] (B : Finset V) :=
  ∑ i ∈ B, (B ∩ holes D i).card

/-- The smaller coefficient applies whenever B is acyclic. -/
def Rate (D : V → V → Prop) [DecidableRel D] (B : Finset V) (q : ℕ) : Prop :=
  q = 6 ∨ (q = 2 ∧ Peel D B (fun _ => 0))

theorem force (hf : IsQFree D 3) (deg : ∀ i, r ≤ (outN D i).card)
    (ne : B.Nonempty) (rate : Rate D B q)
    (parents : ∀ i ∈ B, u ≤ (inN D i \ B).card)
    (dense : q * holesInside D B < (B.card + 2 * r + u - (Fintype.card V + d)) ^ 2) :
    ∃ i ∈ B, (outN D i \ B).Nonempty ∧ ∀ j ∈ outN D i \ B,
      d + (inN D i \ B).card + (outN D i).card <
        (outN D j ∩ (outN D i \ B)).card + u + r := by
  by_contra! low
  let one : V → ℝ := fun _ => 1
  let t : V → ℝ := fun _ => (d : ℝ) - u
  have nn : ∀ i, 0 ≤ one i := fun _ => zero_le_one
  have ok : ∀ i ∈ B, 0 ≤ t i + ∑ k ∈ inN D i \ B, one k := by
    intro i hi
    simp only [t, one, sum_const, nsmul_eq_mul, mul_one]
    linarith only [(Nat.cast_le.mpr (parents i hi) :
      (u : ℝ) ≤ (inN D i \ B).card), Nat.cast_nonneg (α := ℝ) d]
  have min : ∀ i, (r : ℝ) ≤ ∑ j ∈ outN D i, one j := by
    intro i
    simpa [one] using (Nat.cast_le.mpr (deg i) : (r : ℝ) ≤ (outN D i).card)
  have fee : OutsideCost D one B r t := by
    intro i hi live
    obtain ⟨j, hj, le⟩ := low i hi live
    refine ⟨j, hj, ?_⟩
    simp only [t, one, sum_const, nsmul_eq_mul, mul_one]
    have g : ((outN D j ∩ (outN D i \ B)).card : ℝ) + u + r ≤
        (d : ℝ) + (inN D i \ B).card + (outN D i).card := by exact_mod_cast le
    linarith only [g]
  have rows := outside_row hf nn ok min fee
  let h := (B.card : ℝ) + 2 * r + u - (Fintype.card V + (d : ℝ))
  have cut (i) (hi : i ∈ B) :
      h ≤ gapsIn D one B i + 2 * exitsIn D one B i + 0 := by
    have a := rows i hi
    simp only [one, t, sum_const, nsmul_eq_mul, mul_one, card_univ] at a
    unfold h one
    linarith only [a]
  have sel : Selection D one B ((q : ℝ) / 2) := by
    rcases rate with rfl | ⟨rfl, peel⟩
    · norm_num
      exact select_three hf nn
    norm_num
    exact select_one peel
  have gain := energy (t := fun _ => 0) nn (fun _ => le_rfl) (by positivity) sel cut (.inl ne)
  have charge : missing D one B = (holesInside D B : ℝ) := by
    simp [missing, gapsIn, holesInside, one]
  rw [charge, show 2 * ((q : ℝ) / 2) = q by ring] at gain
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero, add_zero] at gain
  have pos : Fintype.card V + d ≤ B.card + 2 * r + u := by
    by_contra! e
    rw [Nat.sub_eq_zero_of_le e.le] at dense
    simp at dense
  have eq : ((B.card + 2 * r + u - (Fintype.card V + d) : ℕ) : ℝ) = h := by
    rw [Nat.cast_sub pos]
    unfold h
    push_cast
    rfl
  have hy : h ^ 2 ≤ (max h 0) ^ 2 := by
    rw [← eq]
    exact pow_le_pow_left₀ (by positivity) (le_max_left _ _) _
  have bnd := hy.trans gain
  rw [← eq] at bnd
  exact dense.not_ge (by exact_mod_cast bnd)

theorem force_core (hf : IsQFree D 3) (deg : ∀ i, r ≤ (outN D i).card)
    (ne : B.Nonempty) (rate : Rate D B q)
    (parents : ∀ i ∈ B, u ≤ (inN D i \ B).card)
    (dense : q * holesInside D B < (B.card + 2 * r + u - (Fintype.card V + d)) ^ 2) :
    ∃ i ∈ B, (outN D i \ B).Nonempty ∧ ∀ j ∈ outN D i \ B,
      d < (outN D j ∩ (outN D i \ B)).card := by
  obtain ⟨i, hi, live, big⟩ := force hf deg ne rate parents dense
  refine ⟨i, hi, live, fun j hj => ?_⟩
  have a := big j hj
  have b := deg i
  have c := parents i hi
  omega

end
end LeanCH.DirectCapstone.RankOrder
