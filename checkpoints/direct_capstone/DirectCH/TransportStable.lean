import checkpoints.direct_capstone.DirectCH.TransportOptimum

/-! # Extremal inverse mass and changes of the graph -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareRate
open Finset PathPrune
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {q t : ℕ}
    {u v : V → ℝ}

open UnitLoads
open scoped Matrix

/-- A replacement of the relation on the same vertices. At the old
total price, no margin falls below one and some margin exceeds one. -/
def Improves (E : V → V → Prop) [DecidableRel E] (q : ℕ) (T : ℝ) : Prop :=
  IsQFree E q ∧ ∃ x : V → ℝ, (∀ i, 0 < x i) ∧ (∑ i, x i) = T ∧
    (∀ i, T + 1 ≤ x i + q * ∑ j ∈ outN E i, x j) ∧
    ∃ i, T + 1 < x i + q * ∑ j ∈ outN E i, x j

variable {E : V → V → Prop} [DecidableRel E] {T : ℝ}

omit [DecidableEq V] in
theorem Improves.extend (better : Improves D q T) (sub : ∀ i j, D i j → E i j)
    (hf : IsQFree E q) : Improves E q T := by
  obtain ⟨_, x, pos, total, low, i, win⟩ := better
  have inc (a) : (∑ j ∈ outN D a, x j) ≤ ∑ j ∈ outN E a, x j :=
    sum_le_sum_of_subset_of_nonneg (fun j h => mem_outN.mpr (sub a j (mem_outN.mp h)))
      (fun j _ _ => (pos j).le)
  exact ⟨hf, x, pos, total,
    fun a => (low a).trans (add_le_add_right (mul_le_mul_of_nonneg_left (inc a) (Nat.cast_nonneg _)) _),
    i, win.trans_le (add_le_add_right (mul_le_mul_of_nonneg_left (inc i) (Nat.cast_nonneg _)) _)⟩

theorem Improves.cheaper [Nonempty V] (better : Improves E q T) (P : ShiftFirst D q) :
    ShiftFirst E q ∧ (∑ i, weights E q i) < T := by
  obtain ⟨hf, x, pos, total, low, i, win⟩ := better
  have G : ShiftFirst E q :=
    ⟨P.hq, hf, P.prior, P.least, x, pos, fun j => by linarith only [low j, total]⟩
  have row (j) : weights E q j + q * (∑ k ∈ outN E j, weights E q k) -
      (∑ k, weights E q k) = 1 := G.row_sum j
  have le (j) : weights E q j ≤ x j := by
    apply sub_nonneg.mp
    apply G.signed_nonneg (x - weights E q)
    intro k
    rw [Matrix.mulVec_sub, Pi.sub_apply, shiftMat_load, shiftMat_load, row]
    linarith only [total, low k]
  refine ⟨G, ?_⟩
  rw [← total]
  by_contra! fail
  have eq : weights E q = x := by
    funext j
    by_contra ne
    exact fail.not_gt (sum_lt_sum (s := univ) (fun k _ => le k)
      ⟨j, mem_univ _, lt_of_le_of_ne (le j) ne⟩)
  have r := row i
  rw [eq] at r
  linarith only [r, total, win]

/-- Among the least failures, maximize the common margin after normalization. -/
def Stable (D : V → V → Prop) [DecidableRel D] (q : ℕ) : Prop :=
  ∀ (E : V → V → Prop) [DecidableRel E], ¬ Improves E q (∑ i, weights D q i)

theorem stable_of_not_CH (bad : ¬ CH.CaccettaHaggkvistConjecture) :
    ∃ q m : ℕ, 0 < m ∧ ∃ (D : Fin m → Fin m → Prop) (_ : DecidableRel D),
      ShiftFirst D q ∧ ShortReturnComplete D q ∧ Stable D q := by
  classical
  obtain ⟨q, m, hm, G, dec, first, sat⟩ := shiftFirst_of_not_CH bad
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let X := (univ : Finset (Fin m → Fin m → Prop)).filter fun B =>
    ShiftFirst B q ∧ ShortReturnComplete B q
  have g : G ∈ X := by
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_, sat⟩
    convert first using 1
  obtain ⟨D, dm, least⟩ := exists_min_image X (fun B => ∑ i, weights B q i) ⟨G, g⟩
  obtain ⟨_, hd, sd⟩ := mem_filter.mp dm
  refine ⟨q, m, hm, D, inferInstance, hd, sd, ?_⟩
  intro E _ better
  obtain ⟨B, sub, hf, sc⟩ := exists_shortReturnComplete E better.1
  obtain ⟨f, lt⟩ := (better.extend sub hf).cheaper hd
  exact lt.not_ge (least B (mem_filter.mpr ⟨mem_univ _, f, sc⟩))

end
end LeanCH.DirectCapstone.SquareRate
