import checkpoints.direct_capstone.DirectCH.CubicPriceChoice

/-! # Three simultaneous tests at the cubic threshold

All constraints use a single family of row selections. The base loss and
the quadratic term together fit within the error allowed on each test.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune.Separation
open Finset SeymourCuts
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} {b δ d : ℝ} {T : V → Finset V}

namespace Price

private lemma baseline (F : Frame D w b δ d) (Z : Finset V) :
    (1 + (1 - b)^2) * pairMass w (gaps D) + (δ^10)^2 * pairMass (part w Z) (gaps D)
    ≤ 2 * (1 - b) * pairMass w (arrows D) + 2 * δ^10 * δ := by
  have ca : pairMass w (arrows D) = d := by
    rw [arc_rows]
    have e (i : V) : (∑ j ∈ outN D i, w j) = d := F.reg i
    simp_rw [e]
    rw [← sum_mul, F.total, one_mul]
  have cg : pairMass w (gaps D) ≤ 1 - 2 * d := by
    rw [gap_mass F.free, ca]
    refine sub_le_sub ?_ le_rfl
    exact (sum_le_sum (s := univ) (f := fun i => w i * ((∑ j, w j) - w i)) (g := w)
      fun i _ => by rw [F.total]; nlinarith [F.nn i]).trans_eq F.total
  have c := F.root
  unfold cubic at c
  have first : (1 + (1 - b)^2) * pairMass w (gaps D) ≤ 2 * (1 - b) * d + 6 * δ^16 := by
    have coef : 2 * (1 + (1-b)^2) + 2 * (1-b) ≤ 6 := by
      nlinarith only [F.blo, F.bhi]
    linarith only [mul_le_mul_of_nonneg_left cg (show 0 ≤ 1 + (1 - b)^2 by positivity),
      mul_le_mul_of_nonneg_right coef (sub_nonneg.mpr F.le), F.near, c]
  have h : δ ≤ 1 := by linarith only [F.small]
  have small : δ^20 ≤ δ^16 := pow_le_pow_of_le_one F.dp.le h (by decide)
  have step : δ^16 ≤ δ^12 := pow_le_pow_of_le_one F.dp.le h (by decide)
  have q : 0 < δ := F.dp
  rw [ca]
  linarith only [first, small, step, (show 0 ≤ δ^11 by positivity),
    mul_le_mul_of_nonneg_left F.small (show 0 ≤ δ^11 by positivity),
    mul_le_mul_of_nonneg_left (part_cap D F.nn F.total Z) (sq_nonneg (δ^10))]

private lemma nonneg_down (F : Frame D w b δ d) (Z : Finset V) (i : V)
    {c : ℝ} (lo : 1 / 2 ≤ c) : 0 ≤ c * w i + (-δ^10) * part w Z i := by
  obtain ⟨u, v⟩ := step_small F
  have f : 0 ≤ c := by linarith only [lo]
  unfold part
  split
  · rw [← add_mul]
    exact mul_nonneg (by linarith only [u, v, lo]) (F.nn i)
  simp only [mul_zero, add_zero]
  exact mul_nonneg f (F.nn i)

private lemma low (F : Frame D w b δ d) (Z : Finset V) :
    (∑ i ∈ Z, w i * ((1 - b) * mass w (holes D i) - mass w (inN D i))) ≤ δ := by
  let v := fun i => (1 - b) * w i + (-δ^10) * part w Z i
  have nn (i) : 0 ≤ v i := nonneg_down F Z i (by linarith only [F.bhi])
  have test (i : V) (S : Finset V) (s : S ⊆ outN D i) :
      (∑ j ∈ S, v j) ≤ (∑ j ∈ reached D i S, w j) + 0 := by
    rw [add_zero]
    apply le_trans _ (ratio0 F s)
    unfold mass
    rw [mul_sum]
    exact sum_le_sum fun j _ => add_le_of_nonpos_right
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by unfold part; split <;> simp [F.nn]))
  have m := mixed_gaps F.free F.nn nn (b := fun _ => 0) test
  unfold v at m
  rw [arc_right, gap_square, show budget w (fun _ => 0) = 0 by simp [budget]] at m
  have p : 0 < δ := F.dp
  apply le_of_mul_le_mul_left _ (show 0 < 2 * δ^10 by positivity)
  have e : (∑ i ∈ Z, w i * ((1-b) * mass w (holes D i) - mass w (inN D i))) =
      (1-b) * crossMass (part w Z) w (gaps D) - crossMass w (part w Z) (arrows D) := by
    rw [part_gaps, part_right, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by unfold mass; ring
  rw [e]
  linarith only [baseline F Z, m]

private lemma mid (F : Frame D w b δ d) (sel : Selected F T) (opt : Optimal F T)
    (Z : Finset V) : (∑ i ∈ Z, w i * (mass w (inN D i) - (1 - b) * mass w (holes D i))) ≤
      (∑ i, w i * mass w (T i ∩ Z)) + δ := by
  have nn (i) : 0 ≤ (1 - b) * w i + δ^10 * part w Z i := by
    apply add_nonneg (mul_nonneg (by linarith only [F.bhi]) (F.nn i))
    exact mul_nonneg (by positivity) (by unfold part; split <;> simp [F.nn])
  have m := mixed_gaps F.free F.nn nn (b := fun i => δ^10 * mass w (T i ∩ Z))
    (raise F sel opt Z)
  have total : budget w (fun i => δ^10 * mass w (T i ∩ Z)) =
      δ^10 * (∑ i, w i * mass w (T i ∩ Z)) := by
    rw [budget, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [arc_right, gap_square, total] at m
  have p : 0 < δ := F.dp
  apply le_of_mul_le_mul_left _ (show 0 < 2 * δ^10 by positivity)
  have e : (∑ i ∈ Z, w i * (mass w (inN D i) - (1-b) * mass w (holes D i))) =
      crossMass w (part w Z) (arrows D) - (1-b) * crossMass (part w Z) w (gaps D) := by
    rw [part_gaps, part_right, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by unfold mass; ring
  rw [e]
  linarith only [baseline F Z, m]

private lemma high (F : Frame D w b δ d) (sel : Selected F T) (opt : Optimal F T)
    (Z : Finset V) : (∑ i ∈ Z, w i * (mass w (holes D i) - (1 - b) * d)) ≤
      (∑ i, w i * mass w (reached D i (T i) ∩ Z)) + δ := by
  let u := fun i => 1 * w i + (-δ^10) * part w Z i
  have nn (i) : 0 ≤ u i := nonneg_down F Z i (by norm_num)
  have vn (i) : 0 ≤ (1 - b) * w i := mul_nonneg (by linarith only [F.bhi]) (F.nn i)
  let f (i) := mass w (reached D i (T i) ∩ Z)
  have m := mixed_gaps F.free nn vn (b := fun i => δ^10 * f i) (lower F sel opt Z)
  have total : budget u (fun i => δ^10 * f i) ≤ δ^10 * (∑ i, w i * f i) := by
    rw [budget, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have c : u i ≤ w i := by
      unfold u
      rw [one_mul]
      exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (by positivity)) (by unfold part; split <;> simp [F.nn]))
    have n : 0 ≤ f i := sum_nonneg fun j _ => F.nn j
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c n) (by positivity)
  unfold u at m
  rw [arc_left, gap_square, scale_pair] at m
  have p : 0 < δ := F.dp
  apply le_of_mul_le_mul_left _ (show 0 < 2 * δ^10 by positivity)
  have e : (∑ i ∈ Z, w i * (mass w (holes D i) - (1-b) * d)) =
      crossMass (part w Z) w (gaps D) - (1-b) * crossMass (part w Z) w (arrows D) := by
    rw [part_gaps, part_left, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    have a := F.reg i
    unfold mass at a ⊢
    rw [a]
    ring
  rw [e]
  unfold u at total
  unfold f at m total
  linarith only [baseline F Z, m, total]

end Price

/-- Simultaneous price tests, including both signs of the intermediate variation. -/
theorem prices (F : Frame D w b δ d) : ∃ T, Selected F T ∧ Tests F T := by
  obtain ⟨T, sel, opt⟩ := Price.choose_sets F
  exact ⟨T, sel, Price.low F, Price.mid F sel opt, Price.high F sel opt⟩

end
end LeanCH.DirectCapstone.PathPrune.Separation
