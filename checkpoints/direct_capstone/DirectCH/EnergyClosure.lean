import checkpoints.direct_capstone.DirectCH.EnergyComparison

/-! # A nonnegative price problem on the nonedges

For scalar prices keep just the positive part of a row shortfall.
A negative nonedge energy in a signed direction with nonnegative
products on nonedges gives a negative clipped energy on the same
graph. No comparison between the two sign classes is needed here.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone
open Finset
noncomputable section
namespace NonedgeEnergy

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    {D : V → V → Prop} [DecidableRel D] {x : V → ℝ} {t : ℝ}

def clipped (q : ℕ) (D : V → V → Prop) [DecidableRel D] (x : V → ℝ) (t : ℝ) : ℝ :=
  (q : ℝ) * ((q : ℝ) - 2) *
    ((∑ i, max (t - ∑ j ∈ outN D i, x j) 0 ^ 2) - t ^ 2) + missingMass D x

lemma clip_le (hq : 3 ≤ q)
    (hn : ∀ i j, i ≠ j → ¬ D i j → ¬ D j i → 0 ≤ x i * x j) (t : ℝ) :
    clipped q D (fun i => max (x i) 0) t ≤ value q D x t := by
  have pos : (3 : ℝ) ≤ q := by exact_mod_cast hq
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg _)
      (show (0 : ℝ) ≤ q - 2 by linarith))
    refine sub_le_sub ?_ le_rfl
    refine sum_le_sum fun i _ => ?_
    have h := sum_le_sum (s := outN D i) fun j _ => le_max_left (x j) 0
    have b := (sub_le_sub_left h t).trans (le_abs_self _)
    simpa only [sq_abs] using pow_le_pow_left₀ (le_max_right _ _) (max_le b (abs_nonneg _)) 2
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  split_ifs with h
  · have nn := hn i j h.1 h.2.1 h.2.2
    rcases le_total 0 (x i) with hi | hi
    · rcases le_total 0 (x j) with hj | hj
      · simp [max_eq_left hi, max_eq_left hj]
      simp [max_eq_right hj, nn]
    simp [max_eq_right hi, nn]
  exact le_rfl

lemma flip (q : ℕ) (D : V → V → Prop) [DecidableRel D] (x : V → ℝ) (t : ℝ) :
    value q D (fun i => -x i) (-t) = value q D x t := by
  simp only [value, missingMass, sum_neg_distrib, neg_sub_neg, neg_sq, neg_mul_neg]
  congr 3
  exact sum_congr rfl fun i _ => sub_sq_comm _ _

/-- Rescale all nonnegative prices by the same positive shift. -/
lemma scale (q : ℕ) (D : V → V → Prop) [DecidableRel D] (x : V → ℝ)
    (ht : 0 < t) :
    clipped q D x t = t ^ 2 * clipped q D (fun i => x i / t) 1 := by
  have row (i) :
      max (t - ∑ j ∈ outN D i, x j) 0 ^ 2 =
        t ^ 2 * max (1 - ∑ j ∈ outN D i, x j / t) 0 ^ 2 := by
    rw [← sum_div, ← mul_pow, mul_max_of_nonneg _ _ ht.le, mul_sub, mul_one,
      mul_div_cancel₀ _ ht.ne', mul_zero]
  have miss : missingMass D x = t ^ 2 * missingMass D (fun i => x i / t) := by
    unfold missingMass
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    split
    · field_simp
    simp
  unfold clipped
  simp_rw [row, ← mul_sum]
  rw [miss]
  ring

theorem scalar_of_clipped (hq : 3 ≤ q) (hf : IsQFree D 2)
    (test : ∀ x : V → ℝ, (∀ i, 0 ≤ x i) → 0 ≤ clipped q D x 1) :
    AlignedClosed.Scalar q D := by
  have pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have at_pos (w : V → ℝ)
      (hp : ∀ i j, i ≠ j → ¬ D i j → ¬ D j i → 0 ≤ w i * w j)
      (a : ℝ) (ha : 0 ≤ a) : 0 ≤ value q D w a := by
    apply le_trans _ (clip_le hq hp a)
    rcases ha.eq_or_lt with zero | lt
    · subst a
      unfold clipped
      rw [zero_pow (by decide : 2 ≠ 0), sub_zero]
      refine add_nonneg (mul_nonneg (mul_nonneg pos.le ?_) (sum_nonneg fun _ _ => sq_nonneg _)) ?_
      · have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
        linarith
      · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
          split_ifs <;> first | exact mul_nonneg (le_max_right _ _) (le_max_right _ _) | exact le_rfl
    rw [scale _ _ _ lt]
    exact mul_nonneg (sq_nonneg _) (test _ fun i => div_nonneg (le_max_right _ _) lt.le)
  intro w pairs l hl a
  have ok : 0 ≤ value q D w (a / (q : ℝ)) := by
    rcases le_total 0 (a / (q : ℝ)) with nn | neg
    · exact at_pos w pairs _ nn
    rw [← flip]
    exact at_pos _ (fun i j ne e f => by simpa using pairs i j ne e f) _ (neg_nonneg.mpr neg)
  rw [← AlignedClosed.scalar_unit, ← mul_div_cancel₀ a pos.ne']
  exact corrected_nonneg (v := fun i (_ : Unit) => w i) hq hf hl
    (fun i j ne e f => by simpa using pairs i j ne e f) (fun _ => a / (q : ℝ)) (by simpa using ok)

end NonedgeEnergy

/-- It suffices to check unit target, nonnegative prices and strongly
connected graphs. Each ordered nonedge is charged its price product. -/
theorem literal_CH_of_nonedge_energy
    (test : ∀ q : ℕ, 3 ≤ q → ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V],
      ∀ D : V → V → Prop, ∀ [DecidableRel D], IsQFree D q → StronglyConnected D →
      ∀ x : V → ℝ, (∀ i, 0 ≤ x i) → 0 ≤ NonedgeEnergy.clipped q D x 1) :
    CH.CaccettaHaggkvistConjecture := by
  classical
  apply full_ch_of_mSubFracCopos
  intro q m hq hm
  apply (frac_iff_strong_corrected (M := m) hq).mpr _ m hm le_rfl
  intro V _ _ _ D _ free strong
  exact NonedgeEnergy.scalar_of_clipped hq (fun k hk le => free k hk (by omega))
    (test q hq V D free strong)

end
end LeanCH.DirectCapstone
