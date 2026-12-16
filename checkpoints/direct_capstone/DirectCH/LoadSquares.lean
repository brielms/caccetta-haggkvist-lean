import checkpoints.direct_capstone.DirectCH.VertexExchange

/-! # Two bounds on local loads from the same group prices -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.LoadCollision
open Finset
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p h : I → ℝ} {W Q y C M t : ℝ}

/-- The same sum of external charges is subtracted from both square budgets. -/
structure Accounts (p h : I → ℝ) (W Q y C M : ℝ) : Prop where
  total : ∑ a, p a = W
  tails : (∑ a, (p a) ^ 2) ≤ Q - y + (C - M)
  heads : (∑ a, (h a) ^ 2) ≤ Q - y
  use : M ≤ y + ∑ a, p a * h a
  energy : 2 * C + Q = 3 * W ^ 2

omit [DecidableEq I] in
theorem Accounts.average (s : Accounts p h W Q y C M) : C + M ≤ 2 * W ^ 2 := by
  have cs : 2 * (∑ a, p a * h a) ≤ (∑ a, (p a) ^ 2) + ∑ a, (h a) ^ 2 := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun a _ => by linarith only [sq_nonneg (p a - h a)]
  linarith only [cs, s.tails, s.heads, s.use, s.energy]

private theorem price_small (s : Accounts p h W Q y C (W * t))
    (pos : 0 < t) (bad : Q < t ^ 2)
    (np : ∀ a, 0 ≤ p a) (yn : 0 ≤ y) (room : ∀ a, p a + h a ≤ W)
    (k : I) : 3 * h k ≤ 2 * t := by
  let b := ∑ a, (h a) ^ 2
  have low : b ≤ Q - y := s.heads
  have small : b < t ^ 2 := by linarith
  have each (a) : h a ≤ t := by
    have hle : (h a) ^ 2 ≤ b :=
      single_le_sum (f := fun j => (h j) ^ 2) (fun j _ => sq_nonneg _) (mem_univ a)
    nlinarith only [pos, small, hle]
  by_contra! big
  have pk : 0 < h k := by linarith
  have cost (a : I) (ne : a ≠ k) : t ^ 2 - b ≤ h k * (t - h a) := by
    have two : (h k) ^ 2 + (h a) ^ 2 ≤ b := by
      have sub : ({k, a} : Finset I) ⊆ univ := subset_univ _
      have le := sum_le_sum_of_subset_of_nonneg sub
        (f := fun j => (h j) ^ 2) (fun j _ _ => sq_nonneg _)
      simpa [ne.symm, b] using le
    nlinarith only [two, sq_nonneg (h k - 2 * h a),
      mul_nonneg (sub_nonneg.mpr big.le) (show 0 ≤ h k + 2 * t by linarith)]
  have aux : (W - p k) * (t ^ 2 - b) ≤ h k * (W * t - ∑ a, p a * h a) := by
    rw [← s.total, sub_mul, sum_mul, sum_mul, ← sum_sub_distrib, mul_sum]
    have mid : (∑ a, p a * (t ^ 2 - b)) - p k * (t ^ 2 - b) =
        ∑ a, (p a * (t ^ 2 - b) - if a = k then p k * (t ^ 2 - b) else 0) := by
      rw [sum_sub_distrib]; simp
    rw [mid]
    refine sum_le_sum fun a _ => ?_
    by_cases ne : a = k
    · subst a
      simp only [ite_true, sub_self]
      exact mul_nonneg pk.le (by nlinarith only [mul_le_mul_of_nonneg_left (each k) (np k)])
    rw [ite_eq_right ne]
    linarith only [mul_le_mul_of_nonneg_left (cost a ne) (np a)]
  linarith only [aux, mul_le_mul_of_nonneg_right
    (show h k ≤ W - p k by linarith only [room k]) (sub_nonneg.mpr small.le),
    mul_le_mul_of_nonneg_left s.use pk.le, mul_le_mul_of_nonneg_left low pk.le,
    mul_lt_mul_of_pos_left bad pk]

private theorem small_square (s : Accounts p h W Q y C (W * t))
    (pos : 0 < t) (wt : t ≤ W) (bad : Q < t ^ 2)
    (np : ∀ a, 0 ≤ p a) (yn : 0 ≤ y) (room : ∀ a, p a + h a ≤ W) :
    3 * (∑ a, (h a) ^ 2) ≤ 2 * t ^ 2 := by
  have le : 3 * (∑ a, p a * h a) ≤ 2 * t * W := by
    rw [← s.total, mul_sum, mul_sum]
    exact sum_le_sum fun a _ => by
      linarith only [mul_le_mul_of_nonneg_left (price_small s pos bad np yn room a) (np a)]
  linarith only [le, s.heads, s.use, bad, mul_le_mul_of_nonneg_left wt pos.le]

private theorem square_contradiction {A B b : ℝ}
    (pos : 0 < t) (wt : t ≤ W) (bad : Q < t ^ 2)
    (bn : 0 ≤ b) (le : b ≤ B) (cap : 3 * b ≤ 2 * t ^ 2)
    (use : B + t * (W - t) + (t ^ 2 - Q) ≤ A)
    (cs : A ^ 2 ≤ b * (B + (C - W * t))) (energy : 2 * C + Q = 3 * W ^ 2) : False := by
  have nt := sub_nonneg.mpr wt
  have g := sub_pos.mpr bad
  have bt := bn.trans le
  have prod := mul_nonneg pos.le nt
  have sq := pow_le_pow_left₀ (by positivity) use 2
  linarith only [sq, cs, congrArg (fun x : ℝ => b * x) energy,
    mul_nonneg (sub_nonneg.mpr le) (show 0 ≤ B + 2 * t * (W - t) + (t ^ 2 - Q) / 2 by positivity),
    mul_nonneg bt g.le, mul_pos g (show 0 < (t ^ 2 - Q) + 2 * t * (W - t) by positivity),
    mul_nonneg (sub_nonneg.mpr cap) (sq_nonneg (W - t))]

/-- A common lower load is bounded by the diagonal and the nonedge energy.
The price of each label must fit outside its own group. -/
theorem Accounts.square (s : Accounts p h W Q y C (W * t)) (nt : 0 ≤ t)
    (wp : 0 < W) (floor : W * t ≤ C) (np : ∀ a, 0 ≤ p a)
    (yn : 0 ≤ y) (room : ∀ a, p a + h a ≤ W) : t ^ 2 ≤ Q := by
  have wt : t ≤ W := le_of_mul_le_mul_left (by linarith only [floor, s.average]) wp
  have b := sum_nonneg (s := univ) (f := fun j => (h j) ^ 2) fun j _ => sq_nonneg _
  by_contra! bad
  have pos : 0 < t := by nlinarith only [bad, nt, s.heads, yn, b]
  have cs : (∑ a, p a * h a) ^ 2 ≤ (∑ a, (h a) ^ 2) * (Q - y + (C - W * t)) := by
    rw [mul_comm]
    exact (sum_mul_sq_le_sq_mul_sq univ p h).trans (mul_le_mul_of_nonneg_right s.tails b)
  exact square_contradiction pos wt bad b s.heads (small_square s pos wt bad np yn room)
    (by linarith only [s.use]) cs s.energy

end
end LeanCH.DirectCapstone.LoadCollision
