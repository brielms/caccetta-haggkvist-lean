import checkpoints.direct_capstone.DirectCH.NonedgeEnergy

/-! # From nonedge energy to all shifts with the penalty

This comparison is pointwise. Each price can be a vector, and the
shift is independent of the total. A strict failure forces a negative
nonedge energy at the same prices and at shift divided by q.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone.NonedgeEnergy
open Finset AlignedClosed
noncomputable section

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    {q : ℕ} {l : ℝ} {D : V → V → Prop} [DecidableRel D]

/-- No sign assumptions are required for the identity. -/
lemma compare (hf : IsQFree D 2) (q : ℕ) (x : V → ℝ) (l t : ℝ) :
    ((q : ℝ) - 2) *
        (l * ((q : ℝ) - l) * normUsqShift q D x ((q : ℝ) * t) +
          ((q : ℝ) * t - l * ∑ i, x i) ^ 2) =
      ((q : ℝ) - 2) * (∑ i, ((q : ℝ) * (t - ∑ j ∈ outN D i, x j) - l * x i) ^ 2) +
      (q : ℝ) * (l * ((q : ℝ) - l) - 1) * value q D x t +
      (q : ℝ) * (l - 1) ^ 2 * missingMass D x := by
  have row (i) :
      ((q : ℝ) * (t - ∑ j ∈ outN D i, x j) - l * x i) ^ 2 =
        ((q : ℝ) * t - (q : ℝ) * ∑ j ∈ outN D i, x j) ^ 2 -
        2 * (q : ℝ) * t * l * x i +
        2 * (q : ℝ) * l * (x i * ∑ j ∈ outN D i, x j) + l ^ 2 * (x i) ^ 2 := by ring
  have a := sum_congr (s₁ := univ) rfl fun i _ => row i
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at a
  have scale :
      (∑ i, ((q : ℝ) * t - (q : ℝ) * ∑ j ∈ outN D i, x j) ^ 2) =
        (q : ℝ) ^ 2 * (∑ i, (t - ∑ j ∈ outN D i, x j) ^ 2) := by
    simp_rw [← mul_sub, mul_pow, ← mul_sum]
  rw [a, normUsqShift, scale, value, mass_identity hf]
  ring

/-- Only the summed products at nonedges have a sign. -/
lemma missing_sum_nonneg {v : V → ι → ℝ}
    (gram : ∀ i j : V, i ≠ j → ¬ D i j → ¬ D j i → 0 ≤ ∑ k : ι, v i k * v j k) :
    0 ≤ ∑ k, missingMass D (fun i => v i k) := by
  unfold missingMass
  rw [sum_comm]
  refine sum_nonneg fun i _ => ?_
  rw [sum_comm]
  refine sum_nonneg fun j _ => ?_
  split_ifs with h
  · exact gram i j h.1 h.2.1 h.2.2
  simp

theorem corrected_nonneg {v : V → ι → ℝ} (hq : 3 ≤ q) (hf : IsQFree D 2)
    (hl : l ^ 2 + 1 ≤ (q : ℝ) * l)
    (gram : ∀ i j : V, i ≠ j → ¬ D i j → ¬ D j i → 0 ≤ ∑ k : ι, v i k * v j k)
    (t : ι → ℝ) (good : 0 ≤ ∑ k, value q D (fun i => v i k) (t k)) :
    0 ≤ corrected q D v l (fun k => (q : ℝ) * t k) := by
  have q3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have factor : 1 ≤ l * ((q : ℝ) - l) := by linarith only [hl]
  have pos : 0 < l * ((q : ℝ) - l) := by linarith only [factor]
  have q2 : 0 < (q : ℝ) - 2 := by linarith only [q3]
  have h := sum_congr (s₁ := univ) rfl fun k _ => compare hf q (fun i => v i k) l (t k)
  simp only [sum_add_distrib, ← mul_sum] at h
  apply nonneg_of_mul_nonneg_right _ pos
  apply nonneg_of_mul_nonneg_right _ q2
  rw [corrected, mul_add, mul_div_cancel₀ _ pos.ne', distance, vectorNormUsqShift, h]
  exact add_nonneg (add_nonneg
    (mul_nonneg q2.le (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _))
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr factor)) good))
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (missing_sum_nonneg gram))

/-- A negative aligned test can be passed to a terminal component at
the same coefficient. Its new shift does not have to be parallel to
the smaller total. -/
theorem terminal_failure [Nonempty V] {v : V → ι → ℝ} (hq : 3 ≤ q) (hf : IsQFree D 2)
    (hl : l ^ 2 + 1 ≤ (q : ℝ) * l)
    (gram : ∀ i j : V, i ≠ j → ¬ D i j → ¬ D j i → 0 ≤ ∑ k : ι, v i k * v j k)
    {t : ι → ℝ} (bad : corrected q D v l t < 0) :
    ∃ S : Finset V, S.Nonempty ∧ (∀ i ∈ S, ∀ j, D i j → j ∈ S) ∧
      StronglyConnected (fun i j : S => D i j) ∧
      (∑ k, value q (fun i j : S => D i j) (fun i : S => v i k) (t k / (q : ℝ))) < 0 := by
  obtain ⟨S, hs, close, strong, neg⟩ := strong_failure hf hl gram bad
  refine ⟨S, hs, close, strong, ?_⟩
  by_contra! good
  have sub (i j : S) (ne : i ≠ j) (a : ¬ D i j) (b : ¬ D j i) :
      0 ≤ ∑ k : ι, v i k * v j k := gram _ _ (fun e => ne (Subtype.ext e)) a b
  have h := corrected_nonneg (v := fun i : S => v i) hq
    (isQFree_subtype hf (· ∈ S)) hl sub (fun k => t k / (q : ℝ)) good
  have pq : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  simp_rw [mul_div_cancel₀ _ pq] at h
  exact neg.not_ge h

end
end LeanCH.DirectCapstone.NonedgeEnergy
