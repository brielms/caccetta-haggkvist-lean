import checkpoints.direct_capstone.DirectCH.EnergySubstitution

/-! # Comparing changes of clipped residuals

The secant of the squared positive part, divided by two, is the
average of the clipped residual on a segment. It is monotone in
both endpoints. This lets smaller outgoing rows pay for larger ones.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone.NonedgeEnergy
noncomputable section
namespace Secant

def avg (a b : ℝ) :=
  if a = b then max a 0 else (max b 0 ^ 2 - max a 0 ^ 2) / (2 * (b - a))

lemma identity (a b : ℝ) :
    max b 0 ^ 2 - max a 0 ^ 2 = 2 * (b - a) * avg a b := by
  unfold avg
  split_ifs with h
  · simp [h]
  exact (mul_div_cancel₀ _ (mul_ne_zero (by norm_num) (sub_ne_zero.mpr (Ne.symm h)))).symm

lemma symm (a b : ℝ) : avg a b = avg b a := by
  by_cases eq : a = b
  · rw [eq]
  apply mul_left_cancel₀ (show 2 * (b - a) ≠ 0 from
    mul_ne_zero (by norm_num) (sub_ne_zero.mpr (Ne.symm eq)))
  linarith only [identity a b, identity b a]

private lemma ends {a b : ℝ} (le : a ≤ b) :
    max a 0 ≤ avg a b ∧ avg a b ≤ max b 0 := by
  rcases le.eq_or_lt with eq | lt
  · simp [eq, avg]
  have pos : 0 < 2 * (b - a) := by linarith
  constructor
  · apply le_of_mul_le_mul_left _ pos
    rw [← identity]
    rcases le_total 0 a with ha | ha
    · rw [max_eq_left ha, max_eq_left (ha.trans le)]
      nlinarith only [sq_nonneg (a - b)]
    rw [max_eq_right ha]
    nlinarith only [sq_nonneg (max b 0)]
  apply le_of_mul_le_mul_left _ pos
  rw [← identity]
  rcases le_total 0 b with hb | hb
  · rw [max_eq_left hb]
    rcases le_total 0 a with ha | ha
    · rw [max_eq_left ha]
      nlinarith only [sq_nonneg (a - b)]
    rw [max_eq_right ha]
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg ha hb, sq_nonneg b]
  rw [max_eq_right hb, max_eq_right (le.trans hb)]
  simp

private lemma between {a b c : ℝ} (ab : a ≤ b) (bc : b ≤ c) :
    avg a b ≤ avg a c ∧ avg a c ≤ avg b c := by
  rcases (ab.trans bc).eq_or_lt with eq | lt
  · have d : a = b := by linarith
    simp [← d, ← eq]
  have cmp := (ends ab).2.trans (ends bc).1
  have pos : 0 < 2 * (c - a) := by linarith
  constructor
  · apply le_of_mul_le_mul_left _ pos
    linarith only [identity a b, identity b c, identity a c,
      mul_le_mul_of_nonneg_left cmp (sub_nonneg.mpr bc)]
  apply le_of_mul_le_mul_left _ pos
  linarith only [identity a b, identity b c, identity a c,
    mul_le_mul_of_nonneg_left cmp (sub_nonneg.mpr ab)]

private lemma left {a b : ℝ} (ab : a ≤ b) (c : ℝ) : avg a c ≤ avg b c := by
  rcases le_total c a with ca | ac
  · rw [symm a c, symm b c]
    exact (between ca ab).1
  rcases le_total b c with bc | cb
  · exact (between ab bc).2
  rw [symm b c]
  exact (ends ac).2.trans (ends cb).1

lemma mono {a b c d : ℝ} (ab : a ≤ b) (cd : c ≤ d) : avg a c ≤ avg b d := by
  refine (left ab c).trans ?_
  rw [symm b c, symm b d]
  exact left cd b

lemma nn (a b : ℝ) : 0 ≤ avg a b := by
  rcases le_total a b with ab | ba
  · exact (le_max_right _ _).trans (ends ab).1
  rw [symm]
  exact (le_max_right _ _).trans (ends ba).1

lemma reflect (a b : ℝ) : avg a b - avg (-a) (-b) = (a + b) / 2 := by
  by_cases eq : a = b
  · subst b
    rcases le_total 0 a with ha | ha
    · simp only [avg, ↓reduceIte, max_eq_left ha, max_eq_right (neg_nonpos.mpr ha)]
      ring
    simp only [avg, ↓reduceIte, max_eq_right ha, max_eq_left (neg_nonneg.mpr ha)]
    ring
  have parts (x : ℝ) : max x 0 ^ 2 + max (-x) 0 ^ 2 = x ^ 2 := by
    rcases le_total 0 x with h | h
    · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
  apply mul_left_cancel₀ (show 2 * (b - a) ≠ 0 from
    mul_ne_zero (by norm_num) (sub_ne_zero.mpr (Ne.symm eq)))
  linarith only [parts a, parts b, identity a b, identity (-a) (-b)]

lemma lower (a b : ℝ) : a + b ≤ 2 * avg a b := by
  linarith only [reflect a b, nn (-a) (-b)]

lemma excess {a b c d e f : ℝ} (he : 0 ≤ e) (hf : 0 ≤ f)
    (ha : a ≤ c + e) (hb : b ≤ d + f) :
    2 * (avg a b - avg c d) ≤ e + f := by
  have l := mono ha hb
  have r := mono (show -(c + e) ≤ -c by linarith) (show -(d + f) ≤ -d by linarith)
  linarith only [l, r, reflect (c + e) (d + f), reflect c d]

end Secant
end
end LeanCH.DirectCapstone.NonedgeEnergy
