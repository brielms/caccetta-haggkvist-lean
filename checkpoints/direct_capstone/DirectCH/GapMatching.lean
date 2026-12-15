import checkpoints.direct_capstone.DirectCH.GapExtra

/-! # A matching test with the difference of the two side sizes removed -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift.Shortfall
open Finset
open scoped Classical
noncomputable section

open PathPrune Duplex DiagonalRepair SquareRate

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w v a x y : V → ℝ} {h f : V → V → ℝ} {c d : ℝ} {r : ℕ}


open SeymourCuts
variable {a₀ b₀ : ℕ} {e : V → ℕ}

theorem adjusted (hf : IsQFree D 3) (reg : ∀ i, (outN D i).card = r)
    (size : Fintype.card V ≤ 3 * r) (miss : shortfalls D e)
    (lt : a₀ < b₀) (dbl : 2 * a₀ ≤ b₀) (frac : Ratio D a₀ b₀) :
    ((b₀ - a₀) * Fintype.card V + a₀ * (lowRows D).card) * (1 + 3 * r - Fintype.card V)
      ≤ 2 * a₀ * ∑ i, e i := by
  let c := (a₀ : ℝ) / (b₀ - (a₀ : ℝ))
  let u (_ : V) := (1 : ℝ)
  let x (i : V) := (e i : ℝ)
  have pos : 0 < (b₀ : ℝ) - a₀ := sub_pos.mpr (Nat.cast_lt.mpr lt)
  have up : c ≤ 1 := by
    apply (div_le_one pos).mpr
    linarith only [show (2 : ℝ) * a₀ ≤ b₀ by exact_mod_cast dbl]
  have rat : Limit D u u c (fun i => max (full D u i) 0 + x i) := by
    refine ⟨fun _ => one_pos,div_nonneg (Nat.cast_nonneg _) pos.le,?_,?_⟩
    · intro i T sub
      simp only [u,sum_const,nsmul_eq_mul,mul_one,c]
      have h : (b₀ : ℝ) * T.card ≤ b₀ * ((reached D i T).card : ℝ) + a₀ * (T.card : ℝ) :=
        by exact_mod_cast frac i T sub
      field_simp
      linarith only [h]
    intro i T sub
    have m := miss i T sub
    simp only [u,x,full,sum_const,nsmul_eq_mul,mul_one]
    by_cases h : (holes D i).card ≤ (outN D i).card
    · rw [max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr h))]
      have a : (T.card : ℝ) ≤ (reached D i T).card +
          ((((outN D i).card - (holes D i).card : ℕ) : ℝ) + e i) := by exact_mod_cast m
      rwa [Nat.cast_sub h] at a
    have le := le_of_not_ge h
    rw [max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr le)),zero_add]
    rw [Nat.sub_eq_zero_of_le le,zero_add] at m
    exact_mod_cast m
  have z := extra hf (fun _ => one_pos) up rat
  rw [excess hf u,show low D u = lowRows D from (lowRows_eq D).symm] at z
  simp only [u,x,c,slack,PathPrune.budget,reg,sum_const,nsmul_eq_mul,card_univ,
    mul_one,one_mul,← Nat.cast_sum] at z
  field_simp at z
  have h : ((((b₀ - a₀ : ℕ) : ℝ) * Fintype.card V + a₀ * ((lowRows D).card : ℝ)) *
      ((1 + 3 * r - Fintype.card V : ℕ) : ℝ)) ≤
        2 * a₀ * ((∑ i, e i : ℕ) : ℝ) := by
    rw [Nat.cast_sub lt.le,Nat.cast_sub (size.trans (by omega))]
    push_cast
    rw [Nat.cast_sum] at z
    linarith only [z]
  exact_mod_cast h

/-- At most one unmatched vertex on the smaller side at each row,
with at most fifteen unmatched on the head side. -/
theorem almost [Nonempty V] (hf : IsQFree D 3) (reg : ∀ i, (outN D i).card = r)
    (size : Fintype.card V ≤ 3 * r) (miss : shortfalls D (fun _ => 1))
    (caps : RowCaps D (fun _ => 15)) : False := by
  have a := adjusted hf reg size miss (a₀ := 15) (b₀ := 3 * 15 + 1)
    (by decide) (by decide) (capped hf reg caps (fun _ => le_rfl) le_rfl)
  have p : 0 < 1 + 3 * r - Fintype.card V := by omega
  have m := (Nat.le_mul_of_pos_right _ p).trans a
  rw [sum_const,card_univ,smul_eq_mul] at m
  have : 0 < Fintype.card V := Fintype.card_pos
  omega

/-- A cap on the imbalance is needed here only at the exact order. -/
theorem near [Nonempty V] (hf : IsQFree D 3) (reg : ∀ i, (outN D i).card = r)
    (size : Fintype.card V ≤ 3 * r) (miss : shortfalls D (fun _ => 1))
    (top : Fintype.card V = 3 * r → ∀ i, (inN D i).card ≤ r + 13) : False := by
  rcases size.eq_or_lt with eq | lt
  · apply almost hf reg size miss
    intro i T sub
    have part := SeymourCuts.mass hf (fun _ => 1) i
    simp only [sum_const,nsmul_eq_mul,mul_one,card_univ] at part
    have sum : (inN D i).card + (outN D i).card + (holes D i).card + 1 =
        Fintype.card V := by exact_mod_cast part
    have := top eq i
    have m := miss i T sub
    rw [reg] at m sum
    change T.card ≤ (reached D i T).card + (r - (holes D i).card + 1) at m
    change T.card ≤ (reached D i T).card + 15
    omega
  have a := adjusted hf reg size miss (by decide) (by decide) (common hf reg)
  have p : 2 ≤ 1 + 3 * r - Fintype.card V := by omega
  have m := (Nat.mul_le_mul_left _ p).trans a
  rw [sum_const,card_univ,smul_eq_mul] at m
  have : 0 < Fintype.card V := Fintype.card_pos
  omega

end
end LeanCH.DirectCapstone.SquareLift.Shortfall

namespace LeanCH.DirectCapstone
open Finset PathPrune SquareLift.Shortfall

theorem literal_CH3_of_adjusted_shortfalls {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (loop : CH.Loopless G n)
    (deg : CH.MinOutdegreeAtLeast G n r) (size : n ≤ 3 * r)
    {D : Fin n → Fin n → Prop} [DecidableRel D]
    (sub : ∀ i j, D i j → chAdj G n i j) (reg : ∀ i, (outN D i).card = r)
    {e : Fin n → ℕ} (miss : shortfalls D e)
    (small : 2 * 342699 * (∑ i, e i) <
      (657301 * n + 342699 * (lowRows D).card) * (1 + 3 * r - n)) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr loop deg
  intro _ free _
  have hf := isQFree_mono sub free
  have a := adjusted hf reg (by simpa using size) miss (by decide) (by decide) (common hf reg)
  rw [Fintype.card_fin] at a
  exact small.not_ge a

theorem literal_CH3_of_one_unmatched {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (loop : CH.Loopless G n)
    (deg : CH.MinOutdegreeAtLeast G n r) (size : n ≤ 3 * r)
    {D : Fin n → Fin n → Prop} [DecidableRel D]
    (sub : ∀ i j, D i j → chAdj G n i j) (reg : ∀ i, (outN D i).card = r)
    (miss : shortfalls D (fun _ => 1))
    (top : n = 3 * r → ∀ i, (inN D i).card ≤ r + 13) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr loop deg
  intro _ free _
  exact SquareLift.Shortfall.near (isQFree_mono sub free) reg (by simpa using size)
    miss (by simpa using top)

end LeanCH.DirectCapstone
