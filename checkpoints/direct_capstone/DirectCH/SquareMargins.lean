import checkpoints.direct_capstone.DirectCH.SquareBlocks

/-! # Sharp weighted CH from block bounds with an explicit error allowance -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {m : ℕ}
  {D : Fin m → Fin m → Prop} [DecidableRel D] {w : Fin m → ℝ}
  {c : Fin m → I} {K : I → I → ℝ}

def loss (D : Fin m → Fin m → Prop) [DecidableRel D] (c : Fin m → I) (w : Fin m → ℝ)
    (K : I → I → ℝ) (i : I) := drift (total D c w) i - drift K i

def Uniform (D : Fin m → Fin m → Prop) [DecidableRel D]
    (c : Fin m → I) (w : Fin m → ℝ) : Prop :=
  ∀ u v, c u = c v → ∀ j, score D c w u j = score D c w v j

def Across (D : Fin m → Fin m → Prop) [DecidableRel D]
    (c : Fin m → I) (w : Fin m → ℝ) : Prop :=
  ∀ v j, c v ≠ j → 0 ≤ score D c w v j

omit [Fintype I] in
theorem Uniform.lower (same : Uniform D c w) : Lower D c w (total D c w) := by
  intro v j
  rw [total, mass, sum_mul]
  apply le_of_eq
  refine sum_congr rfl fun u _ => ?_
  by_cases h : c u = c v
  · rw [same u v h j]
  simp [part,h]

omit [Fintype I] in
theorem Across.good (cross : Across D c w) (nn : ∀ v, 0 ≤ w v) :
    ∀ i j, i ≠ j → 0 ≤ total D c w i j := by
  intro i j ne
  refine sum_nonneg fun v _ => ?_
  unfold part
  split_ifs with h
  · exact mul_nonneg (nn v) (cross v j (h ▸ ne))
  simp

theorem drift_gt (pos : ∀ v, 0 < w v) (onto : Function.Surjective c)
    {t : ℝ} (deg : ∀ v, (∑ u, w u) + t < 3 * outLoad D w v + w v) (i : I) :
    t * mass c w i < drift (total D c w) i := by
  rw [drift_total, mass, mul_sum]
  obtain ⟨x,hx⟩ := onto i
  have lt (v : Fin m) : t * w v <
      w v * (3 * outLoad D w v + w v - ∑ u, w u) := by
    rw [mul_comm]
    exact mul_lt_mul_of_pos_left (by linarith only [deg v]) (pos v)
  refine sum_lt_sum (fun u _ => ?_) ⟨x,mem_univ _,?_⟩
  · by_cases h : c u = i
    · simpa [part,h] using (lt u).le
    simp [part,h]
  simpa [part,hx] using lt x

/-- Bounds for individual vertices suffice. There is no regularity condition
inside a cell or across cells. -/
theorem weighted_margin (hm : 1 ≤ m) (free : IsQFree D 3)
    (pos : ∀ v, 0 < w v) (onto : Function.Surjective c) (lo : Lower D c w K)
    (good : ∀ i j, i ≠ j → 0 ≤ K i j)
    {t : ℝ} (budget : ∀ i, loss D c w K i ≤ t * mass c w i) :
    ∃ v, 3 * outLoad D w v + w v ≤ (∑ u, w u) + t := by
  let _ : Nonempty I := ⟨c ⟨0,hm⟩⟩
  obtain ⟨a,d⟩ := lo.dual hm free fun v => (pos v).le
  obtain ⟨i,h⟩ := d.low (d.metzler good)
  by_contra! deg
  have b := budget i
  unfold loss at b
  linarith only [drift_gt pos onto deg i,h,b]

theorem weighted_uniform (hm : 1 ≤ m) (free : IsQFree D 3)
    (pos : ∀ v, 0 < w v) (onto : Function.Surjective c)
    (same : Uniform D c w) (cross : Across D c w) :
    ∃ v, 3 * outLoad D w v + w v ≤ ∑ u, w u := by
  simpa only [add_zero] using weighted_margin hm free pos onto same.lower
    (cross.good (fun v => (pos v).le)) (t := 0) (fun i => by simp [loss])

theorem excess (hm : 1 ≤ m) (free : IsQFree D 3)
    (pos : ∀ v, 0 < w v) (onto : Function.Surjective c) (lo : Lower D c w K)
    {t : ℝ} (deg : ∀ v, (∑ u, w u) + t < 3 * outLoad D w v + w v) :
    ∃ a, Dual K a ∧ energy K a + (∑ i, a i * (t * mass c w i - loss D c w K i)) < 0 := by
  let _ : Nonempty I := ⟨c ⟨0,hm⟩⟩
  obtain ⟨a,d⟩ := lo.dual hm free fun v => (pos v).le
  refine ⟨a,d,?_⟩
  have strict (i) : t * mass c w i - loss D c w K i < drift K i := by
    unfold loss
    linarith only [drift_gt pos onto deg i]
  obtain ⟨i,hi,ne⟩ := exists_ne_zero_of_sum_ne_zero
    (show (∑ i, a i ^ 2) ≠ 0 by rw [d.unit]; norm_num)
  have ap : 0 < a i := (d.nn i).lt_of_ne (by
    intro z; exact ne (by rw [← z]; norm_num))
  rw [add_comm]
  exact lt_of_lt_of_le (add_lt_add_left (sum_lt_sum
    (fun j _ => mul_le_mul_of_nonneg_left (strict j).le (d.nn j))
    ⟨i,hi,mul_lt_mul_of_pos_left (strict i) ap⟩) _) d.loss

end
end LeanCH.DirectCapstone.SquareLift
