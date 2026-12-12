import checkpoints.direct_capstone.DirectCH.NonedgePacking

/-! # Two nonnegative prices and one energy inequality

At the optimal target, the clipped deficits sum to the target. They
form the second price, and their mass on ordered distinct pairs is the
exact quantity the first price must pay on nonedges.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone
open Finset

noncomputable section
namespace NonedgeEnergy

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    {D : V → V → Prop} [DecidableRel D]

omit [DecidableEq V] in
/-- Maximize the saved square at a shift where the shortfalls sum
to the shift. Only one of the rows needs the sharp quadratic bound. -/
theorem balance_rows (hm : 2 ≤ Fintype.card V) (d : V → ℝ) (nn : ∀ i, 0 ≤ d i)
    (t : ℝ) (ht : 0 ≤ t) :
    ∃ a : ℝ, 0 ≤ a ∧ (∑ i, max (a - d i) 0) = a ∧
      t ^ 2 - (∑ i, max (t - d i) 0 ^ 2) ≤ a ^ 2 - ∑ i, max (a - d i) 0 ^ 2 := by
  obtain ⟨u, _, least⟩ := exists_min_image univ d
    (card_pos.mp (by rw [card_univ]; omega))
  let f := fun (a : ℝ) => (∑ i, max (a - d i) 0) - a
  have cont : Continuous f := by
    refine (continuous_finsetSum _ fun i _ => ?_).sub continuous_id
    exact (continuous_id.sub continuous_const).max continuous_const
  let b := ∑ i, d i
  have ub (i) : d i ≤ b := single_le_sum (fun j _ => nn j) (mem_univ i)
  have lo : f (d u) ≤ 0 := by
    have z : ∑ i, max (d u - d i) 0 = 0 := sum_eq_zero fun i hi =>
      max_eq_right (sub_nonpos.mpr (least i hi))
    exact sub_nonpos.mpr (z.trans_le (nn _))
  have hi : 0 ≤ f b := by
    have eq (i) : max (b - d i) 0 = b - d i := max_eq_left (sub_nonneg.mpr (ub i))
    unfold f
    simp_rw [eq]
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    have m : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hm
    change 0 ≤ Fintype.card V * b - b - b
    nlinarith only [mul_le_mul_of_nonneg_right m ((nn u).trans (ub u))]
  obtain ⟨a, ⟨ua, _⟩, root⟩ := intermediate_value_Icc (ub u) cont.continuousOn ⟨lo, hi⟩
  have total : ∑ i, max (a - d i) 0 = a := sub_eq_zero.mp root
  refine ⟨a, (nn u).trans ua, total, ?_⟩
  let s := max t (d u)
  have same (i) : max (t - d i) 0 = max (s - d i) 0 := by
    rcases le_total t (d u) with le | le
    · have h := least i (mem_univ _)
      simp only [s, max_eq_right le, max_eq_right (sub_nonpos.mpr h),
        max_eq_right (sub_nonpos.mpr (le.trans h))]
    simp [s, max_eq_left le]
  let g (i : V) := max (s - d i) 0 ^ 2 - max (a - d i) 0 ^ 2 -
    2 * (s - a) * max (a - d i) 0
  have good (i) : 0 ≤ g i := by
    unfold g
    by_cases h : a ≤ d i
    · rw [max_eq_right (sub_nonpos.mpr h)]
      nlinarith only [sq_nonneg (max (s - d i) 0)]
    rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge h))]
    nlinarith only [sq_nonneg (max (s - d i) 0 - (a - d i)),
      mul_le_mul_of_nonneg_right (le_max_left (s - d i) 0)
        (sub_nonneg.mpr (le_of_not_ge h))]
  have sharp : g u = (s - a) ^ 2 := by
    unfold g
    rw [max_eq_left (sub_nonneg.mpr ua),
      max_eq_left (sub_nonneg.mpr (show d u ≤ s from le_max_right _ _))]
    ring
  have h := single_le_sum (fun i _ => good i) (mem_univ u)
  rw [sharp] at h
  unfold g at h
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, total] at h
  simp_rw [same]
  nlinarith only [h, pow_le_pow_left₀ ht (show t ≤ s from le_max_left _ _) 2]

theorem pairBound_iff_clipped (hq : 2 ≤ q) (hm : 2 ≤ Fintype.card V) :
    PairBound q D ↔ ∀ x : V → ℝ, (∀ i, 0 ≤ x i) → ∀ t : ℝ, 0 ≤ t → 0 ≤ clipped q D x t := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have nn : 0 ≤ (q : ℝ) * (q - 2) := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hq')
  constructor
  · intro bound x hx t ht
    let d := fun i => ∑ j ∈ outN D i, x j
    obtain ⟨a, _, total, gain⟩ := balance_rows hm d
      (fun _ => sum_nonneg fun j _ => hx j) t ht
    let z := fun i => max (a - d i) 0
    have cov : Covers D x z := by
      intro i
      change (∑ j, max (a - d j) 0) - max (a - d i) 0 ≤ d i
      rw [total]
      linarith only [le_max_left (a - d i) 0]
    have h := bound x z hx (fun i => le_max_right _ _) cov
    unfold DegreeProduct.pairMass z at h
    rw [total] at h
    unfold clipped
    unfold d at h gain
    linarith only [h, mul_le_mul_of_nonneg_left gain nn]
  intro all x z hx hz cov
  have row (i) : max ((∑ j, z j) - ∑ j ∈ outN D i, x j) 0 ≤ z i :=
    max_le (by linarith only [cov i]) (hz i)
  have h := all x hx _ (sum_nonneg (s := univ) fun i _ => hz i)
  have pay := sum_le_sum (s := univ) fun i _ =>
    pow_le_pow_left₀ (le_max_right _ _) (row i) 2
  unfold clipped at h
  unfold DegreeProduct.pairMass
  linarith only [h, mul_le_mul_of_nonneg_left pay nn]

/-- The clipped bound for every interval circulant at and beyond the
sharp order, including arbitrary nonnegative prices. -/
theorem clipped_interval {n r : ℕ} [NeZero n] (hq : 3 ≤ q) (hn : q * r + 1 ≤ n)
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ clipped q (intervalCirculant n r) x t := by
  by_cases h : 2 ≤ n
  · exact (pairBound_iff_clipped (by omega : 2 ≤ q)
      (by simpa using h : 2 ≤ Fintype.card (Fin n))).mp (pairBound_interval hq hn) x hx t ht
  have eq : n = 1 := by omega
  subst n
  have he : r = 0 := by nlinarith
  subst r
  have out (i : Fin 1) : outN (intervalCirculant 1 0) i = ∅ := by
    ext j
    simp [mem_outN, intervalCirculant]
  simp [clipped, out, max_eq_left ht, missingMass]

end NonedgeEnergy

end
end LeanCH.DirectCapstone
