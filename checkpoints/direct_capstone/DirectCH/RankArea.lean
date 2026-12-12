import checkpoints.direct_capstone.DirectCH.RankCross

/-! # The rank inequality for cyclic classes

The positive and negative deviations count area on opposite sides
of the diagonal. Sum the two chain estimates at all possible heights.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.RankPath
open Finset
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]
    {m L k t : ℕ} {e : Equiv.Perm I} {d c : I → ℕ → ℕ}

theorem Crossing.plus_bound (P : Crossing e m L d c)
    (cap : ∀ i x, x < m → c i x ≤ m) (fit : ∀ i x, x < m → d i x ≤ m) (pos : 0 < L) :
    plus m c ≤ L * (L * plus m d) := by
  have h := sum_le_sum (s := range m) fun k _ => P.high_count cap k
  rw [← mul_sum, high_total fit] at h
  exact (high_round cap pos).trans (Nat.mul_le_mul_left L h)

theorem Crossing.minus_bound (P : Crossing e m L d c)
    (fit : ∀ i x, x < m → d i x ≤ m) (pos : 0 < L) :
    minus m d ≤ L * (minus m c + (L - 1) * plus m d) := by
  have h := sum_le_sum (s := range m) fun k _ => P.low_count pos k
  rw [sum_add_distrib, low_total, ← mul_sum, high_total fit] at h
  exact (low_round m d pos).trans (Nat.mul_le_mul_left L h)

omit [DecidableEq I] in
lemma area (m : ℕ) (f : I → ℕ → ℕ) :
    plus m f + (∑ z ∈ grid I m, z.2) = minus m f + ∑ z ∈ grid I m, f z.1 z.2 := by
  rw [plus, minus, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by omega

omit [DecidableEq I] in
lemma grid_count (I : Type*) [Fintype I] (m : ℕ) :
    (∑ z ∈ grid I m, z.2) * 2 + Fintype.card I * m = Fintype.card I * m * m := by
  rw [grid, sum_product]
  simp only [sum_const, card_univ, smul_eq_mul]
  rw [mul_assoc, sum_range_id_mul_two]
  cases m <;> simp only [Nat.zero_sub, Nat.add_sub_cancel] <;> ring

omit [DecidableEq I] in
theorem balance
    (total : (∑ z ∈ grid I m, d z.1 z.2) + (∑ z ∈ grid I m, c z.1 z.2) ≥
      Fintype.card I * m * m) :
    plus m c + plus m d ≥ minus m c + minus m d + Fintype.card I * m := by
  have a := area m d
  have b := area m c
  have g := grid_count I m
  omega

/-- A class has m entries and the cyclic chain has L + 1 steps. -/
theorem Crossing.score (P : Crossing e m L d c)
    (cap : ∀ i x, x < m → c i x ≤ m) (fit : ∀ i x, x < m → d i x ≤ m)
    (pos : 0 < L)
    (total : (∑ z ∈ grid I m, d z.1 z.2) + (∑ z ∈ grid I m, c z.1 z.2) ≥
      Fintype.card I * m * m) :
    (L + 1) * minus m d + L * (Fintype.card I * m) ≤ (L + 1) * (L ^ 2 * plus m d) := by
  have upper := P.plus_bound cap fit pos
  have lower := P.minus_bound fit pos
  have eq := balance total
  have term : L * ((L - 1) * plus m d) + L * plus m d = L * (L * plus m d) := by
    rw [← mul_add, ← Nat.succ_mul, show (L - 1).succ = L by omega]
  linarith only [lower, term, Nat.mul_le_mul_left L eq, Nat.mul_le_mul_left L upper]

end
end LeanCH.DirectCapstone.RankPath
