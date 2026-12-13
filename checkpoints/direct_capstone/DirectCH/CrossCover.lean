import checkpoints.direct_capstone.DirectCH.CrossDiscount

/-! # The fractional cover dual to column prices -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareRate
open Finset PathPrune
noncomputable section


namespace CrossCut

variable {V : Type*} [Fintype V] [DecidableEq V] {S E X U : Finset (V × V)}
    {P Q : V → V → Prop} [DecidableRel P] [DecidableRel Q]
    {w b c d a : V → ℝ} {r : ℝ}

abbrev Cut (U : Finset (V × V)) := {e : V × Finset V // e.2 ⊆ rowSet U e.1}

def fee (P : V → V → Prop) [DecidableRel P] (E : Finset (V × V)) (w : V → ℝ)
    (e : Cut U) := ∑ k ∈ targets P E e.val.1 e.val.2, w k

/-- A column has a total supply w. A cut can use its whole supply
at each member but pays for each target just once. -/
structure Cover (U : Finset (V × V)) (w b : V → ℝ) (x : Cut U → ℝ) : Prop where
  nn : ∀ e, 0 ≤ x e
  supply : ∀ i, (∑ e, if e.val.1 = i then x e else 0) ≤ w i
  demand : ∀ j, b j ≤ ∑ e, if j ∈ e.val.2 then x e else 0

private def game (w b : V → ℝ) (r : ℝ) (f : Cut U → ℝ) :
    Option (Option (Cut U)) → Option (V ⊕ V) → ℝ
  | none, none => r
  | none, some (.inl j) => -b j
  | none, some (.inr i) => w i
  | some none, none => -1
  | some none, some _ => 0
  | some (some e), none => -f e
  | some (some e), some (.inl j) => if j ∈ e.val.2 then 1 else 0
  | some (some e), some (.inr i) => if e.val.1 = i then -1 else 0

/-- A non-strict upper bound valid at all nonnegative prices gives
an actual cover, including at zero value. The auxiliary row forces
a positive homogenizing coordinate when all payoffs are negative. -/
theorem cover_of_upper (upper : ∀ a d : V → ℝ, (∀ i, 0 ≤ a i) → (∀ i, 0 ≤ d i) →
    TwoPrices P U E w a d → budget a b ≤ r + budget w d) :
    ∃ x : Cut U → ℝ, Cover U w b x ∧ ∑ e, x e * fee P E w e ≤ r := by
  let f : Cut U → ℝ := fee P E w
  let M := game w b r f
  have test (y : Option (V ⊕ V) → ℝ) (ny : ∀ j, 0 ≤ y j) : ∃ i, 0 ≤ ∑ j, M i j * y j := by
    by_contra! bad
    have t : 0 < y none := by
      have h := bad (some none)
      simpa [M, game, Fintype.sum_option] using h
    let A (i : V) := y (some (.inl i))
    let B (i : V) := y (some (.inr i))
    have bound : TwoPrices P U E w (fun j => A j / y none) (fun i => B i / y none) := by
      intro i T sub
      let e : Cut U := ⟨(i, T), sub⟩
      have h := bad (some (some e))
      rw [Fintype.sum_option, Fintype.sum_sum_type] at h
      simp only [M, game, ite_mul, one_mul, zero_mul, neg_one_mul, sum_ite_mem,
        univ_inter, sum_ite_eq, mem_univ, ite_true, e] at h
      rw [← sum_div, div_le_iff₀ t, add_mul, div_mul_cancel₀ _ t.ne']
      change (∑ j ∈ T, A j) ≤ f e * y none + B i
      unfold A B e
      linarith only [h]
    have u := upper _ _ (fun j => div_nonneg (ny _) t.le)
      (fun i => div_nonneg (ny _) t.le) bound
    have h := bad none
    rw [Fintype.sum_option, Fintype.sum_sum_type] at h
    simp only [M, game, neg_mul, sum_neg_distrib] at h
    simp only [budget, div_mul_eq_mul_div, ← mul_div_assoc, ← sum_div] at u
    rw [div_le_iff₀ t, add_mul, div_mul_cancel₀ _ t.ne'] at u
    simp_rw [mul_comm (y (some (Sum.inl _)))] at u
    linarith only [u, h]
  obtain ⟨p, np, tot, col⟩ := (Endpoint.minimax M).mp test
  have left (j : V) : p none * b j ≤ ∑ e : Cut U, if j ∈ e.val.2 then p (some (some e)) else 0 := by
    have h := col (some (.inl j))
    rw [Fintype.sum_option, Fintype.sum_option] at h
    simp only [M, game, mul_ite, mul_zero, mul_one, mul_neg, zero_add] at h
    linarith only [h]
  have right (i : V) : (∑ e : Cut U, if e.val.1 = i then p (some (some e)) else 0) ≤
      p none * w i := by
    have h := col (some (.inr i))
    rw [Fintype.sum_option, Fintype.sum_option] at h
    simp only [M, game, mul_ite, mul_zero, mul_neg_one, zero_add] at h
    rw [← sum_filter, sum_neg_distrib] at h
    rw [← sum_filter]
    linarith only [h]
  have cost : p (some none) + ∑ e : Cut U, p (some (some e)) * f e ≤ p none * r := by
    have h := col none
    rw [Fintype.sum_option, Fintype.sum_option] at h
    simp only [M, game, mul_neg, mul_one, sum_neg_distrib] at h
    linarith only [h]
  have pos : 0 < p none := by
    by_contra! fail
    have z := le_antisymm fail (np _)
    have zero (e : Cut U) : p (some (some e)) = 0 := by
      have h := (single_le_sum (s := univ) (f := fun a : Cut U =>
          if a.val.1 = e.val.1 then p (some (some a)) else 0)
          (fun _ _ => by split; exact np _; exact le_rfl) (mem_univ e)).trans (right e.val.1)
      exact le_antisymm (by simpa [z] using h) (np _)
    rw [Fintype.sum_option, Fintype.sum_option] at tot
    simp [zero, z] at tot cost
    linarith
  refine ⟨fun e => p (some (some e)) / p none, ⟨fun _ => div_nonneg (np _) pos.le, ?_, ?_⟩, ?_⟩
  · intro i
    simpa only [div_le_iff₀ pos, ite_div, zero_div, sum_div] using
      (div_le_iff₀ pos).mpr ((right i).trans_eq (mul_comm _ _))
  · intro j
    simpa only [ite_div, zero_div, sum_div] using
      (le_div_iff₀ pos).mpr ((mul_comm _ _).trans_le (left j))
  simp only [div_mul_eq_mul_div, ← sum_div, div_le_iff₀ pos]
  change (∑ e : Cut U, p (some (some e)) * f e) ≤ r * p none
  linarith only [cost, np (some none)]

/-- Every cover dominates every price test, with overloads charged
only at the columns that incur them. -/
theorem Cover.lower {x : Cut U → ℝ} (h : Cover U w b x)
    (na : ∀ i, 0 ≤ a i) (nd : ∀ i, 0 ≤ d i) (cap : TwoPrices P U E w a d) :
    budget a b ≤ (∑ e, x e * fee P E w e) + budget w d := by
  have need := sum_le_sum (s := univ) fun j _ =>
    mul_le_mul_of_nonneg_left (h.demand j) (na j)
  simp only [mul_sum, mul_ite, mul_zero] at need
  rw [sum_comm (s := univ) (t := (univ : Finset (Cut U)))] at need
  have le : budget a b ≤ ∑ e, x e * (fee P E w e + d e.val.1) := by
    refine need.trans (sum_le_sum fun e _ => ?_)
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← sum_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (cap _ _ e.property) (h.nn e)
  have used := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_right (h.supply i) (nd i)
  simp only [sum_mul, ite_mul, zero_mul] at used
  rw [sum_comm] at used
  simp only [sum_ite_eq, mem_univ, ite_true] at used
  simp only [mul_add, sum_add_distrib] at le
  exact le.trans (add_le_add_right used _)

theorem cover_iff :
    (∃ x : Cut U → ℝ, Cover U w b x ∧ ∑ e, x e * fee P E w e ≤ r) ↔
      ∀ a d : V → ℝ, (∀ i, 0 ≤ a i) → (∀ i, 0 ≤ d i) →
        TwoPrices P U E w a d → budget a b ≤ r + budget w d := by
  refine ⟨?_, cover_of_upper⟩
  rintro ⟨_, h, le⟩ _ _ na nd cap
  exact (h.lower na nd cap).trans (add_le_add_left le _)

/-- Pruning supplies a cover for every maximizing family. The gap
between arc mass and mask mass is subtracted from the opposite budget. -/
theorem cover_budget (nn : ∀ i, 0 ≤ w i)
    (diag : ∀ i j k l, (i, j) ∈ S → (k, l) ∈ S → P j k → Q l i →
      (i, k) ∈ E ∧ (j, l) ∈ E)
    (x : Best P S E w X b) (y : TwoPrices (revAdj P) (flipSet S) (flipSet E) w w c) :
    ∃ z : Cut (flipSet X) → ℝ, Cover (flipSet X) w b z ∧
      (∑ e, z e * fee (revAdj Q) E w e) ≤ budget w c - (pairMass w S - pairMass w E) := by
  apply cover_of_upper
  intro a d na _ h
  linarith only [priced_compare na nn diag x y h]

end CrossCut

end
end LeanCH.DirectCapstone.SquareRate
