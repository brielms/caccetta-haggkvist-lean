import checkpoints.direct_capstone.DirectCH.Q3ThreeFreeCore

/-! # Complete Row-Constant Closure (`Theorem A`) & Unconditional Within-Row Spread Floor (`Theorem B`)

This module kills **Regime A** (between-row imbalance / row-constant `ShiftCore`s) unconditionally
for all `r`, using the parameter-free positive vertex weight `φ_j := (w(inN j) + 1) / w(gapN j) = 2 q_j - 1`:

1. **Exact Pythagorean Variance Split (`shiftCore_pythagorean_variance_split`):**
   Setting `q_i := w(O_i) / w(Z_i)` and `h̄_i := w(Z_i) / w(O_i)`,
   `∑_i w_i (D_i + 1)^2 / w(Z_i) + ∑_{(i,k)∈E} w_i w_k (Q_{ik} - q_i)^2 = ∑_{i→j} w_i w_j (1 - h_{ij})^2 / h_{ij}`,
   with `∑_{(i,k)∈E} w_i w_k (Q_{ik} - q_i)^2 = ∑_i (w_i / h̄_i^2) ∑_{j ∈ O_i} w_j (h_{ij} - h̄_i)^2 / h_{ij}`.
2. **Exact Hall-Transport Polynomial Identity & Sum-of-Squares Lower Bound (`shiftCore_phi_peak_identity`):**
   For EVERY `ShiftCore D w`, using `φ_j := (w(inN j) + 1) / w(gapN j) > 0` and any Hall transport
   `τ_i(j, k)` with `x_i := q_i - 1 ∈ (-1/2, 1/2)` and `δ_{ik} := Q_{ik} - q_i < 1`,
   `0 ≥ ∑_j w_j φ_j (T_j - w(Z_j)) > (5 / 4) W - 29 ∑_{(i,k)∈E} w_i w_k (Q_{ik} - q_i)^2`.
3. **Theorem A (`shiftCore_not_rowConstant`):**
   Every row-constant `ShiftCore` (`∀ i, ∀ j ∈ O_i, h i j = w(Z_i) / w(O_i)`) immediately violates
   `PeakCap` by more than `(5 / 4) W`; hence NO `ShiftCore` can ever be row-constant!
4. **Theorem B (`shiftCore_within_row_spread_gt`, `literal_CH3_of_within_row_spread_le`):**
   On EVERY `ShiftCore D w` (regardless of how large the between-row imbalance `D_i` is!),
   `(5 / 116) * W < ∑_{(i,k)∈E} w_i w_k (Q_{ik} - q_i)^2 = ∑_i (w_i / h̄_i^2) ∑_{j ∈ O_i} w_j (h_{ij} - h̄_i)^2 / h_{ij}`!
   Reversing this inequality immediately proves **full all-`r` literal `CH(3)`**!
5. **Exact `C.hsub` Ejection onto `B_i(S_1)` (`shiftCore_hsub_ejection`, `W5`):**
   For any `i : V` and nonempty `S₁ ⊆ O_i` with `w(B_i(S₁)) < 2 w(S₁) + w_i` (in particular
   `S₁ = S_i^{<1}`), the `C.hsub` witness on `S₁ ∪ B_i(S₁)` MUST lie in `B_i(S₁)`.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone.Q3WithinRowCore

open Finset
open scoped Classical
open LeanCH.DirectCapstone.ResidualFlow
open LeanCH.DirectCapstone.HarmonicBootstrap
open LeanCH.DirectCapstone.Q3ClosureCore
open LeanCH.DirectCapstone.Q3DualMaximalCore
open LeanCH.DirectCapstone.Q3ArcHeadClosure
open LeanCH.DirectCapstone.Q3KirchhoffClosure
open LeanCH.DirectCapstone.Q3BoxGapCore
open LeanCH.DirectCapstone.Q3PeakKirchhoff
open LeanCH.DirectCapstone.Q3ThreeFreeCore

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Row-average quote `q_i := w(outN D i) / w(gapN D i) = 1 / h̄_i`. -/
def rowAvgQuote (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (i : V) : ℝ :=
  (∑ j ∈ outN D i, w j) / (∑ k ∈ gapN D i, w k)

/-- Row-average coverage rate `h̄_i := w(gapN D i) / w(outN D i)`. -/
def rowAvgRate (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (i : V) : ℝ :=
  (∑ k ∈ gapN D i, w k) / (∑ j ∈ outN D i, w j)

/-- Helper: every vertex of a `ShiftCore` has positive `w(outN D i)`, positive `w(gapN D i)`,
`2 / 3 < rowAvgRate D w i < 2`, and `-1 / 2 < rowAvgQuote D w i - 1 < 1 / 2`. -/
lemma shiftCore_rowAvg_bounds {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) (i : V) :
    0 < (∑ j ∈ outN D i, w j) ∧
    0 < (∑ k ∈ gapN D i, w k) ∧
    (2 : ℝ) / 3 < rowAvgRate D w i ∧
    rowAvgRate D w i < 2 ∧
    -(1 / 2 : ℝ) < rowAvgQuote D w i - 1 ∧
    rowAvgQuote D w i - 1 < 1 / 2 := by
  have hf2 : IsQFree D 2 := fun t ht hle => C.hf t ht (by omega)
  have hOne : (outN D i).Nonempty := by
    by_contra hempty
    have heqi := C.heq i
    rw [not_nonempty_iff_eq_empty.mp hempty, sum_empty, mul_zero, add_zero] at heqi
    have hle : w i ≤ ∑ v : V, w v := single_le_sum (fun v _ => (C.hw_pos v).le) (mem_univ i)
    linarith
  have hOpos : 0 < ∑ j ∈ outN D i, w j := sum_pos (fun j _ => C.hw_pos j) hOne
  have hfull : reachGap D i (outN D i) = gapN D i := by
    ext k; constructor
    · intro hk; exact (mem_reachGap.mp hk).1
    · intro hk
      refine mem_reachGap.mpr ⟨hk, ?_⟩
      rw [gapN_eq_secondOutN C.hB i] at hk
      obtain ⟨_, _, j, hij, hjk⟩ := mem_secondOutN.mp hk
      exact ⟨j, mem_outN.mpr hij, hjk⟩
  have hZ_gt : (2 : ℝ) / 3 * (∑ j ∈ outN D i, w j) < ∑ k ∈ gapN D i, w k := by
    have hfl := shiftCore_coverage_floor C i hOne Subset.rfl
    rw [hfull] at hfl
    linarith [C.hw_pos i]
  have hZpos : 0 < ∑ k ∈ gapN D i, w k := by linarith
  have hZ_lt : (∑ k ∈ gapN D i, w k) < 2 * (∑ j ∈ outN D i, w j) := by
    have h4 := four_way_sum hf2 w i
    have hI_nn : 0 ≤ ∑ u ∈ inN D i, w u := sum_nonneg fun u _ => (C.hw_pos u).le
    linarith [C.heq i]
  have hh_gt : (2 : ℝ) / 3 < rowAvgRate D w i := by
    unfold rowAvgRate; rw [lt_div_iff₀ hOpos]; exact hZ_gt
  have hh_lt : rowAvgRate D w i < 2 := by
    unfold rowAvgRate; rw [div_lt_iff₀ hOpos]; exact hZ_lt
  have hq_lo : -(1 / 2 : ℝ) < rowAvgQuote D w i - 1 := by
    unfold rowAvgQuote
    have h1 : (1 / 2 : ℝ) < (∑ j ∈ outN D i, w j) / (∑ k ∈ gapN D i, w k) := by
      rw [lt_div_iff₀ hZpos]; linarith
    linarith
  have hq_hi : rowAvgQuote D w i - 1 < 1 / 2 := by
    unfold rowAvgQuote
    have h1 : (∑ j ∈ outN D i, w j) / (∑ k ∈ gapN D i, w k) < 3 / 2 := by
      rw [div_lt_iff₀ hZpos]; linarith
    linarith
  exact ⟨hOpos, hZpos, hh_gt, hh_lt, hq_lo, hq_hi⟩

/-! ## Section 1: Exact Pythagorean Decomposition of `W1` -/

/-- **Exact Within-Row Quote-Variance Identity:**
For every row `i` of a `ShiftCore D w`:
`∑_{k ∈ Z_i} w_k (Q_{ik} - q_i)^2 = (1 / h̄_i^2) ∑_{j ∈ O_i} w_j (h_{ij} - h̄_i)^2 / h_{ij}`. -/
theorem shiftCore_row_within_spread_eq {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) {h : V → V → ℝ}
    (hH : ∀ i, RowRates (fun S => ∑ y ∈ reachGap D i S, w y) w (outN D i) (h i)) (i : V) :
    (∑ k ∈ gapN D i, w k * (arcQuote D h i k - rowAvgQuote D w i) ^ 2) =
      (1 / (rowAvgRate D w i) ^ 2) *
        ∑ j ∈ outN D i, w j * ((h i j - rowAvgRate D w i) ^ 2 / h i j) := by
  have ⟨hOpos, hZpos, _, _, _, _⟩ := shiftCore_rowAvg_bounds C i
  have hpush := rowRates_quote_pushforward C hH i (fun q => (q - rowAvgQuote D w i) ^ 2)
  rw [hpush, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hhpos : 0 < h i j := by linarith [shiftCore_rates_gt_two_thirds C i (hH i) hj]
  have hne : h i j ≠ 0 := hhpos.ne'
  have hOne : (∑ x ∈ outN D i, w x) ≠ 0 := hOpos.ne'
  have hZne : (∑ k ∈ gapN D i, w k) ≠ 0 := hZpos.ne'
  unfold rowAvgQuote rowAvgRate
  field_simp [hne, hOne, hZne]
  ring

/-- **Exact 3-Line Pythagorean Decomposition of `W1` (Between-Row Imbalance + Within-Row Spread):**
On every `ShiftCore D w`:
`∑_i w_i (D_i + 1)^2 / w(Z_i) + ∑_i w_i ∑_{k ∈ Z_i} w_k (Q_{ik} - q_i)^2 = ∑_{i→j} w_i w_j (1 - h_{ij})^2 / h_{ij}`! -/
theorem shiftCore_pythagorean_variance_split {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) {h : V → V → ℝ}
    (hH : ∀ i, RowRates (fun S => ∑ y ∈ reachGap D i S, w y) w (outN D i) (h i)) :
    (∑ i : V, w i * (((∑ u ∈ inN D i, w u) - (∑ j ∈ outN D i, w j) + 1) ^ 2 /
        ∑ k ∈ gapN D i, w k)) +
    (∑ i : V, w i * ∑ k ∈ gapN D i, w k * (arcQuote D h i k - rowAvgQuote D w i) ^ 2) =
      ∑ i : V, w i * ∑ j ∈ outN D i, w j * ((1 - h i j) ^ 2 / h i j) := by
  have hf2 : IsQFree D 2 := fun t ht hle => C.hf t ht (by omega)
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_add]; congr 1
  have ⟨hOpos, hZpos, _, _, _, _⟩ := shiftCore_rowAvg_bounds C i
  have hZne : (∑ k ∈ gapN D i, w k) ≠ 0 := hZpos.ne'
  -- Pushforward RHS to gapN: ∑_{j ∈ O_i} w_j (1 - h)^2 / h = ∑_{k ∈ Z_i} w_k (Q_{ik} - 1)^2.
  have hRHS : (∑ j ∈ outN D i, w j * ((1 - h i j) ^ 2 / h i j)) =
      ∑ k ∈ gapN D i, w k * (arcQuote D h i k - 1) ^ 2 := by
    have hp := (rowRates_quote_pushforward C hH i (fun q => (q - 1) ^ 2)).symm
    rw [← hp]
    refine sum_congr rfl fun j hj => ?_
    have hhpos : 0 < h i j := by linarith [shiftCore_rates_gt_two_thirds C i (hH i) hj]
    have hne : h i j ≠ 0 := hhpos.ne'
    field_simp [hne]
  rw [hRHS]
  -- Orthogonal variance split: ∑ w_k (Q - 1)^2 = (∑ w_k) (q_i - 1)^2 + ∑ w_k (Q - q_i)^2!
  have hmean : ∑ k ∈ gapN D i, w k * (arcQuote D h i k - rowAvgQuote D w i) = 0 := by
    have hqsum := rowRates_quote_sum_eq C hH i
    have hpt : ∀ k : V, w k * (arcQuote D h i k - rowAvgQuote D w i) =
        w k * arcQuote D h i k - rowAvgQuote D w i * w k := fun _ => by ring
    simp_rw [hpt, sum_sub_distrib, ← mul_sum, hqsum]
    unfold rowAvgQuote
    field_simp [hZne]
    ring
  have horth : (∑ k ∈ gapN D i, w k * (arcQuote D h i k - 1) ^ 2) =
      (∑ k ∈ gapN D i, w k) * (rowAvgQuote D w i - 1) ^ 2 +
      ∑ k ∈ gapN D i, w k * (arcQuote D h i k - rowAvgQuote D w i) ^ 2 := by
    have hpt : ∀ k : V, w k * (arcQuote D h i k - 1) ^ 2 =
        (rowAvgQuote D w i - 1) ^ 2 * w k +
        w k * (arcQuote D h i k - rowAvgQuote D w i) ^ 2 +
        2 * (rowAvgQuote D w i - 1) * (w k * (arcQuote D h i k - rowAvgQuote D w i)) := fun _ => by ring
    simp_rw [hpt, sum_add_distrib, ← mul_sum, hmean, mul_zero, add_zero, mul_comm _ (∑ k ∈ gapN D i, w k)]
  rw [horth]
  congr 1
  -- Match (∑ w_k) * (q_i - 1)^2 = (D_i + 1)^2 / w(Z_i)!
  have h4 := four_way_sum hf2 w i
  have hOZ : (∑ j ∈ outN D i, w j) - (∑ k ∈ gapN D i, w k) =
      (∑ u ∈ inN D i, w u) - (∑ j ∈ outN D i, w j) + 1 := by linarith [C.heq i]
  unfold rowAvgQuote
  field_simp [hZne]
  rw [hOZ]

/-! ## Section 2: Exact Sum-of-Squares Kernel & Master Theorems A and B -/

/-- **1-Line Sum-of-Squares Lower Bound on the Cubic Kernel `Q(u, v)`:**
For all `u, v ∈ [-1/2, 1/2]`,
`Q(u, v) := (u^2 + v^2) + (u + v)^2 - 2(u^3 + v^3) - (u^2 v + u v^2) ≥ (1 / 8) * (u^2 + v^2)`. -/
lemma cubic_sos_kernel_ge {u v : ℝ} (hu_lo : -(1 / 2 : ℝ) ≤ u) (hu_hi : u ≤ 1 / 2)
    (hv_lo : -(1 / 2 : ℝ) ≤ v) (hv_hi : v ≤ 1 / 2) :
    (1 / 8 : ℝ) * (u ^ 2 + v ^ 2) ≤
      (u ^ 2 + v ^ 2) + (u + v) ^ 2 - 2 * (u ^ 3 + v ^ 3) - (u ^ 2 * v + u * v ^ 2) := by
  have hid : (u ^ 2 + v ^ 2) + (u + v) ^ 2 - 2 * (u ^ 3 + v ^ 3) - (u ^ 2 * v + u * v ^ 2) =
      (1 - u) * (u + (1 / 2 : ℝ) * v) ^ 2 + (1 - v) * (v + (1 / 2 : ℝ) * u) ^ 2 +
      (1 - u - (1 / 4 : ℝ) * (1 - v)) * u ^ 2 + (1 - v - (1 / 4 : ℝ) * (1 - u)) * v ^ 2 := by ring
  rw [hid]
  have h1 : 0 ≤ (1 - u) * (u + (1 / 2 : ℝ) * v) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h2 : 0 ≤ (1 - v) * (v + (1 / 2 : ℝ) * u) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h3 : (1 / 8 : ℝ) * u ^ 2 ≤ (1 - u - (1 / 4 : ℝ) * (1 - v)) * u ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg u)
  have h4 : (1 / 8 : ℝ) * v ^ 2 ≤ (1 - v - (1 / 4 : ℝ) * (1 - u)) * v ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg v)
  linarith

/-- **Pure-Algebra Pairwise Cubic Lower Bound:**
For all `a, b ∈ [-1/2, 1/2]` and `c, d ≤ 1`,
`-29 / 2 * (c^2 + d^2) ≤ (1/2)(3a^2 - 2a^3 + 3b^2 - 2b^3) + (1/2)((a+c)(b+d) - (b+d)^2 - (a+c)(b+d)^2 + (b+d)(a+c) - (a+c)^2 - (b+d)(a+c)^2) + (a*c + b*d)`. -/
private lemma pair_sos_lower_bound {a b c d : ℝ}
    (ha_lo : -(1 / 2 : ℝ) ≤ a) (ha_hi : a ≤ 1 / 2)
    (hb_lo : -(1 / 2 : ℝ) ≤ b) (hb_hi : b ≤ 1 / 2)
    (hc : c ≤ 1) (hd : d ≤ 1) :
    -29 * (1 / 2 : ℝ) * (c ^ 2 + d ^ 2) ≤
      (1 / 2 : ℝ) * (3 * a ^ 2 - 2 * a ^ 3 + (3 * b ^ 2 - 2 * b ^ 3)) +
      (1 / 2 : ℝ) * (((a + c) * (b + d) - (b + d) ^ 2 - (a + c) * (b + d) ^ 2) +
                     ((b + d) * (a + c) - (a + c) ^ 2 - (b + d) * (a + c) ^ 2)) +
      (a * c + b * d) := by
  have hQ := cubic_sos_kernel_ge ha_lo ha_hi hb_lo hb_hi
  have hid :
      (1 / 2 : ℝ) * (3 * a ^ 2 - 2 * a ^ 3 + (3 * b ^ 2 - 2 * b ^ 3)) +
      (1 / 2 : ℝ) * (((a + c) * (b + d) - (b + d) ^ 2 - (a + c) * (b + d) ^ 2) +
                     ((b + d) * (a + c) - (a + c) ^ 2 - (b + d) * (a + c) ^ 2)) +
      (a * c + b * d) =
      (1 / 2 : ℝ) * ((a ^ 2 + b ^ 2) + (a + b) ^ 2 - 2 * (a ^ 3 + b ^ 3) - (a ^ 2 * b + a * b ^ 2)) +
      (1 / 2 : ℝ) * (c + d) ^ 2 +
      (1 / 2 : ℝ) * (c * b * (2 - 2 * a - b)) +
      (1 / 2 : ℝ) * (d * a * (2 - 2 * b - a)) -
      (c ^ 2 + d ^ 2) -
      (1 / 2 : ℝ) * (b * c ^ 2 + a * d ^ 2) -
      (b + a) * (c * d) -
      (1 / 2 : ℝ) * (c * d ^ 2 + d * c ^ 2) := by ring
  rw [hid]
  have hsq0 : 0 ≤ (1 / 2 : ℝ) * (c + d) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
  have hY1 : -(1 / 8 : ℝ) * b ^ 2 - (49 / 2 : ℝ) * c ^ 2 ≤ c * b * (2 - 2 * a - b) := by
    set m : ℝ := 2 - 2 * a - b
    have hm0 : 0 ≤ m := by linarith
    have hmhi : m ≤ 7 / 2 := by linarith
    have hm2 : m ^ 2 ≤ (49 / 4 : ℝ) := by
      have := mul_le_mul hmhi hmhi hm0 (by norm_num)
      linarith [sq m]
    have hsq : 0 ≤ ((1 / 2 : ℝ) * b + 2 * m * c) ^ 2 := sq_nonneg _
    have hexp : ((1 / 2 : ℝ) * b + 2 * m * c) ^ 2 = (1 / 4 : ℝ) * b ^ 2 + 2 * (c * b * m) + 4 * (m ^ 2 * c ^ 2) := by ring
    have hmc : m ^ 2 * c ^ 2 ≤ (49 / 4 : ℝ) * c ^ 2 := mul_le_mul_of_nonneg_right hm2 (sq_nonneg c)
    linarith
  have hY2 : -(1 / 8 : ℝ) * a ^ 2 - (49 / 2 : ℝ) * d ^ 2 ≤ d * a * (2 - 2 * b - a) := by
    set m : ℝ := 2 - 2 * b - a
    have hm0 : 0 ≤ m := by linarith
    have hmhi : m ≤ 7 / 2 := by linarith
    have hm2 : m ^ 2 ≤ (49 / 4 : ℝ) := by
      have := mul_le_mul hmhi hmhi hm0 (by norm_num)
      linarith [sq m]
    have hsq : 0 ≤ ((1 / 2 : ℝ) * a + 2 * m * d) ^ 2 := sq_nonneg _
    have hexp : ((1 / 2 : ℝ) * a + 2 * m * d) ^ 2 = (1 / 4 : ℝ) * a ^ 2 + 2 * (d * a * m) + 4 * (m ^ 2 * d ^ 2) := by ring
    have hmd : m ^ 2 * d ^ 2 ≤ (49 / 4 : ℝ) * d ^ 2 := mul_le_mul_of_nonneg_right hm2 (sq_nonneg d)
    linarith
  have hX1 : b * c ^ 2 ≤ (1 / 2 : ℝ) * c ^ 2 := mul_le_mul_of_nonneg_right hb_hi (sq_nonneg c)
  have hX2 : a * d ^ 2 ≤ (1 / 2 : ℝ) * d ^ 2 := mul_le_mul_of_nonneg_right ha_hi (sq_nonneg d)
  have hCross : (b + a) * (c * d) ≤ (1 / 2 : ℝ) * (c ^ 2 + d ^ 2) := by
    have h1 : 0 ≤ (1 - (b + a)) * (c + d) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h2 : 0 ≤ (1 + (b + a)) * (c - d) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hexp : (1 - (b + a)) * (c + d) ^ 2 + (1 + (b + a)) * (c - d) ^ 2 =
        2 * (c ^ 2 + d ^ 2) - 4 * ((b + a) * (c * d)) := by ring
    linarith
  have hCub1 : c * d ^ 2 ≤ d ^ 2 := by
    have := mul_le_mul_of_nonneg_right hc (sq_nonneg d); linarith
  have hCub2 : d * c ^ 2 ≤ c ^ 2 := by
    have := mul_le_mul_of_nonneg_right hd (sq_nonneg c); linarith
  linarith

/-- **Master Quantitative `φ = (w(I_j) + 1) / w(Z_j)` Peak Bound (Proves BOTH Theorem A & Theorem B!):**
On EVERY `ShiftCore D w` (with `[Nonempty V]`), setting `φ_j := (w(inN D j) + 1) / w(gapN D j) > 0`:
`(5 / 4) * W - 29 * ∑_{(i,k)∈E} w_i w_k (Q_{ik} - q_i)^2 < ∑_j w_j φ_j (T_j - w(Z_j))`!
Notice the RHS is `≤ 0` by `peak_cap`, immediately yielding BOTH Theorem A (row-constant contradiction)
and Theorem B (`(5 / 116) * W < within-row spread`)! -/
theorem shiftCore_phi_peak_lower_bound [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) {h : V → V → ℝ}
    (hH : ∀ i, RowRates (fun S => ∑ y ∈ reachGap D i S, w y) w (outN D i) (h i)) :
    (5 / 4 : ℝ) * (∑ v : V, w v) -
      29 * (∑ i : V, w i * ∑ k ∈ gapN D i, w k * (arcQuote D h i k - rowAvgQuote D w i) ^ 2) <
      ∑ j : V, w j * (((∑ u ∈ inN D j, w u) + 1) / (∑ k ∈ gapN D j, w k)) *
        ((∑ i ∈ inN D j, w i * arcPeak D h i j) - ∑ k ∈ gapN D j, w k) := by
  have hf2 : IsQFree D 2 := fun t ht hle => C.hf t ht (by omega)
  let x : V → ℝ := fun v => rowAvgQuote D w v - 1
  let φ : V → ℝ := fun v => ((∑ u ∈ inN D v, w u) + 1) / (∑ k ∈ gapN D v, w k)
  let y : V → V → ℝ := fun i k => arcQuote D h i k - 1
  let δ : V → V → ℝ := fun i k => arcQuote D h i k - rowAvgQuote D w i
  have hx_lo : ∀ v : V, -(1 / 2 : ℝ) < x v := fun v => (shiftCore_rowAvg_bounds C v).2.2.2.2.1
  have hx_hi : ∀ v : V, x v < 1 / 2 := fun v => (shiftCore_rowAvg_bounds C v).2.2.2.2.2
  have hZpos : ∀ v : V, 0 < ∑ k ∈ gapN D v, w k := fun v => (shiftCore_rowAvg_bounds C v).2.1
  have hφ_eq : ∀ v : V, φ v = 1 + 2 * x v := fun v => by
    have h4 := four_way_sum hf2 w v
    have hZne : (∑ k ∈ gapN D v, w k) ≠ 0 := (hZpos v).ne'
    have hI : (∑ u ∈ inN D v, w u) + 1 = 2 * (∑ j ∈ outN D v, w j) - ∑ k ∈ gapN D v, w k := by
      linarith [C.heq v]
    unfold φ x rowAvgQuote
    rw [hI]
    field_simp [hZne]
    ring
  have hφ_pos : ∀ v : V, 0 < φ v := fun v => by rw [hφ_eq v]; linarith [hx_lo v]
  have hI_eq : ∀ v : V, (∑ u ∈ inN D v, w u) = (∑ k ∈ gapN D v, w k) * (1 + 2 * x v) - 1 := fun v => by
    have h4 := four_way_sum hf2 w v
    have hZne : (∑ k ∈ gapN D v, w k) ≠ 0 := (hZpos v).ne'
    have h1 : (∑ k ∈ gapN D v, w k) * (1 + 2 * x v) = 2 * (∑ j ∈ outN D v, w j) - ∑ k ∈ gapN D v, w k := by
      unfold x rowAvgQuote; field_simp [hZne]; ring
    linarith [C.heq v]
  -- Symmetry helper on gapN:
  have hgap_sym : ∀ F : V → V → ℝ,
      (∑ i : V, w i * ∑ k ∈ gapN D i, w k * F k i) =
        ∑ i : V, w i * ∑ k ∈ gapN D i, w k * F i k := fun F => by
    have hsym : ∀ i k : V, (k ∈ gapN D i) ↔ (i ∈ gapN D k) := fun i k => by
      simp only [gapN, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩
    calc (∑ i : V, w i * ∑ k ∈ gapN D i, w k * F k i)
        = ∑ i : V, ∑ k : V, if k ∈ gapN D i then w i * w k * F k i else 0 := by
            refine sum_congr rfl fun i _ => ?_
            rw [mul_sum, ← sum_filter]
            have hfeq : univ.filter (fun k => k ∈ gapN D i) = gapN D i := by ext k; simp
            rw [hfeq]; refine sum_congr rfl fun k _ => by ring
      _ = ∑ k : V, ∑ i : V, if i ∈ gapN D k then w i * w k * F k i else 0 := by
            rw [sum_comm]
            refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
            by_cases hmem : k ∈ gapN D i
            · simp [hmem, (hsym i k).mp hmem]
            · have hnot : i ∉ gapN D k := fun hk => hmem ((hsym i k).mpr hk)
              simp [hmem, hnot]
      _ = ∑ k : V, w k * ∑ i ∈ gapN D k, w i * F k i := by
            refine sum_congr rfl fun k _ => ?_
            rw [mul_sum, ← sum_filter]
            have hfeq : univ.filter (fun i => i ∈ gapN D k) = gapN D k := by ext i; simp
            rw [hfeq]; refine sum_congr rfl fun i _ => by ring
  -- Choose a Hall transport plan τ i for each row i!
  choose τ hτ_nn hτ_supp hτ_out hτ_gap using fun i => shiftCore_exists_row_transport C hH i
  -- Define weighted 2-step coupling ν i j k := w i * (1 + y i k) * τ i j k ≥ 0:
  let ν : V → V → V → ℝ := fun i j k => w i * arcQuote D h i k * τ i j k
  have hQ_nn : ∀ i k : V, 0 ≤ arcQuote D h i k := fun i k => by
    rcases arcQuote_cases (D := D) h i k with h0 | ⟨j, _, _, hqeq⟩
    · rw [h0]
    · rw [hqeq]; exact div_nonneg zero_le_one ((hH i).nn j)
  have hν_nn : ∀ i j k : V, 0 ≤ ν i j k := fun i j k =>
    mul_nonneg (mul_nonneg (C.hw_pos i).le (hQ_nn i k)) (hτ_nn i j k)
  -- Marginal 1: ∑_{k ∈ Z_i} ν i j k = w i * w j for j ∈ O_i!
  have hν_ij : ∀ i : V, ∀ j ∈ outN D i, (∑ k ∈ gapN D i, ν i j k) = w i * w j := fun i j hj => by
    have hhpos : 0 < h i j := by linarith [shiftCore_rates_gt_two_thirds C i (hH i) hj]
    have hpt : ∀ k ∈ gapN D i, ν i j k = (w i / h i j) * τ i j k := fun k _ => by
      by_cases h0 : τ i j k = 0
      · simp [ν, h0]
      · have hqeq := hall_transport_quote_eq C.hw_pos (hH i)
          (fun j' hj' => by linarith [shiftCore_rates_gt_two_thirds C i (hH i) hj'])
          (hτ_nn i) (hτ_supp i) (hτ_out i) (hτ_gap i) h0
        simp only [ν, hqeq]; ring
    rw [sum_congr rfl hpt, ← mul_sum, hτ_out i j hj]
    field_simp [hhpos.ne']
  -- Marginal 2: ∑_{j ∈ O_i} ν i j k = w i * w k * Q_{ik} for k ∈ Z_i!
  have hν_ik : ∀ i : V, ∀ k ∈ gapN D i,
      (∑ j ∈ outN D i, ν i j k) = w i * w k * arcQuote D h i k := fun i k hk => by
    simp only [ν, ← mul_sum, hτ_gap i k hk]; ring
  -- Step 1: Lower bound ∑_j w_j φ_j T_j via Hall transport ν!
  have hT_ge : (∑ i : V, ∑ j ∈ outN D i, ∑ k ∈ gapN D i, ν i j k * (φ j * (1 + y k i))) ≤
      ∑ j : V, w j * φ j * ∑ i ∈ inN D j, w i * arcPeak D h i j := by
    have hswap : (∑ j : V, w j * φ j * ∑ i ∈ inN D j, w i * arcPeak D h i j) =
        ∑ i : V, ∑ j ∈ outN D i, w i * w j * (φ j * arcPeak D h i j) := by
      have ha : ∀ j : V, w j * φ j * ∑ i ∈ inN D j, w i * arcPeak D h i j =
          ∑ i : V, if D i j then w i * w j * (φ j * arcPeak D h i j) else 0 := fun j => by
        rw [mul_sum, inN, sum_filter]; refine sum_congr rfl fun i _ => by split_ifs <;> ring
      have hb : ∀ i : V, (∑ j ∈ outN D i, w i * w j * (φ j * arcPeak D h i j)) =
          ∑ j : V, if D i j then w i * w j * (φ j * arcPeak D h i j) else 0 := fun i => by
        rw [outN, sum_filter]
      simp_rw [ha, hb]; rw [sum_comm]
    rw [hswap]
    refine sum_le_sum fun i _ => sum_le_sum fun j hj => ?_
    calc (∑ k ∈ gapN D i, ν i j k * (φ j * (1 + y k i)))
        ≤ ∑ k ∈ gapN D i, ν i j k * (φ j * arcPeak D h i j) := by
            refine sum_le_sum fun k _ => ?_
            by_cases h0 : τ i j k = 0
            · simp [ν, h0]
            · have hsupp := hτ_supp i j k h0
              have hle : 1 + y k i ≤ arcPeak D h i j := by
                have heq : 1 + y k i = arcQuote D h k i := by unfold y; ring
                rw [heq]; unfold arcPeak
                have hmem : k ∈ (gapN D i).filter (D j) := mem_filter.mpr ⟨hsupp.2.1, hsupp.2.2⟩
                have hne : ((gapN D i).filter (D j)).Nonempty := ⟨k, hmem⟩
                simp only [hne, ↓reduceDIte]
                exact le_sup' (fun k => arcQuote D h k i) hmem
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (hφ_pos j).le) (hν_nn i j k)
      _ = (∑ k ∈ gapN D i, ν i j k) * (φ j * arcPeak D h i j) := (sum_mul ..).symm
      _ = w i * w j * (φ j * arcPeak D h i j) := by rw [hν_ij i j hj]
  -- Step 2: Expand ∑ ν i j k * (1 + 2 x_j) * (1 + y k i) using 2 x_j y_{ki} = (x_j + y_{ki})^2 - x_j^2 - y_{ki}^2!
  -- First compute the ∑_{i, j} w i w j * f j = ∑_j w_j * w(inN j) * f j swap:
  have hswap_j : ∀ f : V → ℝ,
      (∑ i : V, ∑ j ∈ outN D i, ∑ k ∈ gapN D i, ν i j k * f j) =
        ∑ j : V, w j * (∑ u ∈ inN D j, w u) * f j := fun f => by
    have h1 : (∑ i : V, ∑ j ∈ outN D i, ∑ k ∈ gapN D i, ν i j k * f j) =
        ∑ i : V, ∑ j ∈ outN D i, w i * w j * f j := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
      rw [← sum_mul, hν_ij i j hj]
    rw [h1]
    have ha : ∀ i : V, (∑ j ∈ outN D i, w i * w j * f j) =
        ∑ j : V, if D i j then w i * w j * f j else 0 := fun i => by rw [outN, sum_filter]
    have hb : ∀ j : V, w j * (∑ u ∈ inN D j, w u) * f j =
        ∑ i : V, if D i j then w i * w j * f j else 0 := fun j => by
      rw [mul_sum, sum_mul, inN, sum_filter]; refine sum_congr rfl fun i _ => by split_ifs <;> ring
    simp_rw [ha, hb]; rw [sum_comm]
  have hswap_ik : ∀ F : V → V → ℝ,
      (∑ i : V, ∑ j ∈ outN D i, ∑ k ∈ gapN D i, ν i j k * F i k) =
        ∑ i : V, w i * ∑ k ∈ gapN D i, w k * (1 + y i k) * F i k := fun F => by
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [← sum_mul, hν_ik i k hk]
    have h1y : 1 + y i k = arcQuote D h i k := by unfold y; ring
    rw [h1y]; ring
  -- Drop the nonnegative square term ∑ ν i j k * (x j + y k i)^2 ≥ 0:
  have hdrop_sq :
      (∑ i : V, ∑ j ∈ outN D i, ∑ k ∈ gapN D i, ν i j k * (1 + 2 * x j - (x j) ^ 2)) +
      (∑ i : V, ∑ j ∈ outN D i, ∑ k ∈ gapN D i, ν i j k * (y k i - (y k i) ^ 2)) ≤
      ∑ i : V, ∑ j ∈ outN D i, ∑ k ∈ gapN D i, ν i j k * (φ j * (1 + y k i)) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    rw [hφ_eq j]
    have hsq : 0 ≤ ν i j k * (x j + y k i) ^ 2 := mul_nonneg (hν_nn i j k) (sq_nonneg _)
    linarith
  rw [hswap_j (fun j => 1 + 2 * x j - (x j) ^ 2), hswap_ik (fun i k => y k i - (y k i) ^ 2)] at hdrop_sq
  -- Evaluate the j-sum minus ∑_j w_j φ_j w(Z_j):
  -- Recall w(A) - w(E) = W, ∑_i w_i w(Z_i) x_i = W, and ∑_E w_i w_k y_{ki} = W!
  have hsum_y_rev : (∑ i : V, w i * ∑ k ∈ gapN D i, w k * y k i) = ∑ v : V, w v := by
    rw [hgap_sym y]
    have hrow : ∀ i : V, (∑ k ∈ gapN D i, w k * y i k) =
        (∑ j ∈ outN D i, w j) - ∑ k ∈ gapN D i, w k := fun i => by
      have hqsum := rowRates_quote_sum_eq C hH i
      simp_rw [y, mul_sub, mul_one, sum_sub_distrib, hqsum]
    simp_rw [hrow, mul_sub, sum_sub_distrib]
    have hbal : ∀ j : V, w j * (∑ k ∈ gapN D j, w k) =
        2 * (w j * ∑ k ∈ outN D j, w k) - w j * (∑ u ∈ inN D j, w u) - w j := fun j => by
      have h4 := four_way_sum hf2 w j
      have hZ : (∑ k ∈ gapN D j, w k) =
          2 * (∑ k ∈ outN D j, w k) - (∑ u ∈ inN D j, w u) - 1 := by linarith [C.heq j]
      rw [hZ]; ring
    have hin_out : (∑ j : V, w j * ∑ u ∈ inN D j, w u) = ∑ i : V, w i * ∑ j ∈ outN D i, w j := by
      have ha : ∀ j : V, w j * ∑ u ∈ inN D j, w u = ∑ u : V, if D u j then w u * w j else 0 := fun j => by
        rw [mul_sum, inN, sum_filter]; refine sum_congr rfl fun u _ => by split_ifs <;> ring
      have hb : ∀ u : V, w u * ∑ j ∈ outN D u, w j = ∑ j : V, if D u j then w u * w j else 0 := fun u => by
        rw [mul_sum, outN, sum_filter]
      simp_rw [ha, hb]; rw [sum_comm]
    have hsumE : (∑ j : V, w j * ∑ k ∈ gapN D j, w k) =
        2 * (∑ j : V, w j * ∑ k ∈ outN D j, w k) - (∑ j : V, w j * ∑ u ∈ inN D j, w u) - ∑ j : V, w j := by
      simp_rw [hbal, sum_sub_distrib, ← mul_sum]
    linarith
  have hsum_Zx : (∑ j : V, w j * (∑ k ∈ gapN D j, w k) * x j) = ∑ v : V, w v := by
    have hpt : ∀ j : V, w j * (∑ k ∈ gapN D j, w k) * x j =
        w j * (∑ k ∈ gapN D j, w k * y j k) := fun j => by
      have hqsum := rowRates_quote_sum_eq C hH j
      have hZne : (∑ k ∈ gapN D j, w k) ≠ 0 := (hZpos j).ne'
      have hyrow : ∑ k ∈ gapN D j, w k * y j k = (∑ u ∈ outN D j, w u) - ∑ k ∈ gapN D j, w k := by
        simp_rw [y, mul_sub, mul_one, sum_sub_distrib, hqsum]
      rw [hyrow]
      unfold x rowAvgQuote
      field_simp [hZne]
    simp_rw [hpt, ← hgap_sym y, hsum_y_rev]
  -- Simplify (∑_j w_j I_j (1 + 2 x_j - x_j^2)) - (∑_j w_j φ_j Z_j):
  have hj_simp :
      (∑ j : V, w j * (∑ u ∈ inN D j, w u) * (1 + 2 * x j - (x j) ^ 2)) -
      (∑ j : V, w j * φ j * (∑ k ∈ gapN D j, w k)) =
      (∑ j : V, w j * ((1 - x j) ^ 2)) +
      (∑ j : V, w j * (∑ k ∈ gapN D j, w k) * (3 * (x j) ^ 2 - 2 * (x j) ^ 3)) := by
    have hpt : ∀ j : V,
        w j * (∑ u ∈ inN D j, w u) * (1 + 2 * x j - (x j) ^ 2) -
        w j * φ j * (∑ k ∈ gapN D j, w k) =
        w j * (1 - x j) ^ 2 - 2 * w j + 2 * (w j * (∑ k ∈ gapN D j, w k) * x j) +
        w j * (∑ k ∈ gapN D j, w k) * (3 * (x j) ^ 2 - 2 * (x j) ^ 3) := fun j => by
      rw [hI_eq j, hφ_eq j]; ring
    rw [← sum_sub_distrib]
    simp_rw [hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum, hsum_Zx]
    ring
  -- Now combine EVERYTHING over gap pairs (i, k) ∈ E!
  -- Notice ∑_j w_j * Z_j * (3 x_j^2 - 2 x_j^3) = ∑_i w_i ∑_{k ∈ Z_i} w_k * (3 x_i^2 - 2 x_i^3)!
  have hZ_to_E : ∀ f : V → ℝ,
      (∑ j : V, w j * (∑ k ∈ gapN D j, w k) * f j) =
        ∑ i : V, w i * ∑ k ∈ gapN D i, w k * f i := fun f => by
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, mul_sum, sum_mul]
    refine sum_congr rfl fun k _ => by ring
  -- Also note ∑_i w_i ∑_{k ∈ Z_i} w_k * δ i k = 0 and ∑_i w_i ∑_{k ∈ Z_i} w_k * x_i * δ i k = 0!
  have hδ_mean : ∀ f : V → ℝ,
      (∑ i : V, w i * ∑ k ∈ gapN D i, w k * (f i * δ i k)) = 0 := fun f => by
    refine sum_eq_zero fun i _ => ?_
    have hqsum := rowRates_quote_sum_eq C hH i
    have hZne : (∑ k ∈ gapN D i, w k) ≠ 0 := (hZpos i).ne'
    have hrow : ∑ k ∈ gapN D i, w k * (f i * δ i k) =
        f i * ((∑ k ∈ gapN D i, w k * arcQuote D h i k) - rowAvgQuote D w i * ∑ k ∈ gapN D i, w k) := by
      have h1 : ∀ k : V, w k * (f i * δ i k) =
          f i * (w k * arcQuote D h i k - rowAvgQuote D w i * w k) := fun _ => by unfold δ; ring
      simp_rw [h1, ← mul_sum, sum_sub_distrib, ← mul_sum]
    rw [hrow, hqsum]
    unfold rowAvgQuote
    field_simp [hZne]
    ring
  -- Pointwise lower bound on the symmetrized gap-pair integrand!
  -- Using y i k = x i + δ i k and y k i = x k + δ k i:
  have hδ_lt_one : ∀ i k : V, δ i k < 1 := fun i k => by
    have hq_lt : arcQuote D h i k < 3 / 2 := by
      rcases arcQuote_cases (D := D) h i k with h0 | ⟨j, hjO, _, hqeq⟩
      · rw [h0]; norm_num
      · rw [hqeq]
        have hgt := shiftCore_rates_gt_two_thirds C i (hH i) hjO
        rw [div_lt_iff₀ (by linarith)]
        linarith
    have hxlo := hx_lo i
    unfold δ x at *
    linarith
  have hpair_ge : ∀ i k : V,
      -29 * (1 / 2 : ℝ) * ((δ i k) ^ 2 + (δ k i) ^ 2) ≤
      (1 / 2 : ℝ) * (3 * (x i) ^ 2 - 2 * (x i) ^ 3 + (3 * (x k) ^ 2 - 2 * (x k) ^ 3)) +
      (1 / 2 : ℝ) * ((y i k * y k i - (y k i) ^ 2 - y i k * (y k i) ^ 2) +
                     (y k i * y i k - (y i k) ^ 2 - y k i * (y i k) ^ 2)) +
      (x i * δ i k + x k * δ k i) := fun i k => by
    have hy1 : y i k = x i + δ i k := by unfold y x δ; ring
    have hy2 : y k i = x k + δ k i := by unfold y x δ; ring
    rw [hy1, hy2]
    exact pair_sos_lower_bound (hx_lo i).le (hx_hi i).le (hx_lo k).le (hx_hi k).le
      (hδ_lt_one i k).le (hδ_lt_one k i).le
  -- Sum hpair_ge over all (i, k) ∈ E!
  have hE_ge :
      -29 * (∑ i : V, w i * ∑ k ∈ gapN D i, w k * (δ i k) ^ 2) ≤
      (∑ i : V, w i * ∑ k ∈ gapN D i, w k * (3 * (x i) ^ 2 - 2 * (x i) ^ 3)) +
      (∑ i : V, w i * ∑ k ∈ gapN D i, w k * (y i k * y k i - (y k i) ^ 2 - y i k * (y k i) ^ 2)) := by
    have hsum_pair :
        (∑ i : V, w i * ∑ k ∈ gapN D i, w k * (-29 * (1 / 2 : ℝ) * ((δ i k) ^ 2 + (δ k i) ^ 2))) ≤
        ∑ i : V, w i * ∑ k ∈ gapN D i, w k *
          ((1 / 2 : ℝ) * (3 * (x i) ^ 2 - 2 * (x i) ^ 3 + (3 * (x k) ^ 2 - 2 * (x k) ^ 3)) +
           (1 / 2 : ℝ) * ((y i k * y k i - (y k i) ^ 2 - y i k * (y k i) ^ 2) +
                          (y k i * y i k - (y i k) ^ 2 - y k i * (y i k) ^ 2)) +
           (x i * δ i k + x k * δ k i)) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hpair_ge i k) (C.hw_pos k).le) (C.hw_pos i).le
    -- Evaluate LHS of hsum_pair = -29 * ∑ w_i w_k δ_{ik}^2:
    have hL : (∑ i : V, w i * ∑ k ∈ gapN D i, w k * (-29 * (1 / 2 : ℝ) * ((δ i k) ^ 2 + (δ k i) ^ 2))) =
        -29 * (∑ i : V, w i * ∑ k ∈ gapN D i, w k * (δ i k) ^ 2) := by
      have hsymδ := hgap_sym (fun i k => (δ i k) ^ 2)
      have h1 : ∀ i : V, w i * ∑ k ∈ gapN D i, w k * (-29 * (1 / 2 : ℝ) * ((δ i k) ^ 2 + (δ k i) ^ 2)) =
          (-29 * (1 / 2 : ℝ)) * (w i * ∑ k ∈ gapN D i, w k * (δ i k) ^ 2) +
          (-29 * (1 / 2 : ℝ)) * (w i * ∑ k ∈ gapN D i, w k * (δ k i) ^ 2) := fun i => by
        have hpt : ∀ k : V, w k * (-29 * (1 / 2 : ℝ) * ((δ i k) ^ 2 + (δ k i) ^ 2)) =
            (-29 * (1 / 2 : ℝ)) * (w k * (δ i k) ^ 2) + (-29 * (1 / 2 : ℝ)) * (w k * (δ k i) ^ 2) := fun _ => by ring
        simp_rw [hpt, sum_add_distrib, ← mul_sum]; ring
      simp_rw [h1, sum_add_distrib, ← mul_sum, hsymδ]; ring
    -- Evaluate RHS of hsum_pair using symmetry and hδ_mean:
    have hR : (∑ i : V, w i * ∑ k ∈ gapN D i, w k *
        ((1 / 2 : ℝ) * (3 * (x i) ^ 2 - 2 * (x i) ^ 3 + (3 * (x k) ^ 2 - 2 * (x k) ^ 3)) +
         (1 / 2 : ℝ) * ((y i k * y k i - (y k i) ^ 2 - y i k * (y k i) ^ 2) +
                        (y k i * y i k - (y i k) ^ 2 - y k i * (y i k) ^ 2)) +
         (x i * δ i k + x k * δ k i))) =
        (∑ i : V, w i * ∑ k ∈ gapN D i, w k * (3 * (x i) ^ 2 - 2 * (x i) ^ 3)) +
        (∑ i : V, w i * ∑ k ∈ gapN D i, w k * (y i k * y k i - (y k i) ^ 2 - y i k * (y k i) ^ 2)) := by
      have hsym1 := hgap_sym (fun i _ => 3 * (x i) ^ 2 - 2 * (x i) ^ 3)
      have hsym2 := hgap_sym (fun i k => y i k * y k i - (y k i) ^ 2 - y i k * (y k i) ^ 2)
      have hsym3 := hgap_sym (fun i k => x i * δ i k)
      have hz3 := hδ_mean x
      have h1 : ∀ i : V,
          w i * ∑ k ∈ gapN D i, w k *
            ((1 / 2 : ℝ) * (3 * (x i) ^ 2 - 2 * (x i) ^ 3 + (3 * (x k) ^ 2 - 2 * (x k) ^ 3)) +
             (1 / 2 : ℝ) * ((y i k * y k i - (y k i) ^ 2 - y i k * (y k i) ^ 2) +
                            (y k i * y i k - (y i k) ^ 2 - y k i * (y i k) ^ 2)) +
             (x i * δ i k + x k * δ k i)) =
          (1 / 2 : ℝ) * (w i * ∑ k ∈ gapN D i, w k * (3 * (x i) ^ 2 - 2 * (x i) ^ 3)) +
          (1 / 2 : ℝ) * (w i * ∑ k ∈ gapN D i, w k * (3 * (x k) ^ 2 - 2 * (x k) ^ 3)) +
          (1 / 2 : ℝ) * (w i * ∑ k ∈ gapN D i, w k * (y i k * y k i - (y k i) ^ 2 - y i k * (y k i) ^ 2)) +
          (1 / 2 : ℝ) * (w i * ∑ k ∈ gapN D i, w k * (y k i * y i k - (y i k) ^ 2 - y k i * (y i k) ^ 2)) +
          (w i * ∑ k ∈ gapN D i, w k * (x i * δ i k)) +
          (w i * ∑ k ∈ gapN D i, w k * (x k * δ k i)) := fun i => by
        have hpt : ∀ k : V,
            w k * ((1 / 2 : ℝ) * (3 * (x i) ^ 2 - 2 * (x i) ^ 3 + (3 * (x k) ^ 2 - 2 * (x k) ^ 3)) +
                   (1 / 2 : ℝ) * ((y i k * y k i - (y k i) ^ 2 - y i k * (y k i) ^ 2) +
                                  (y k i * y i k - (y i k) ^ 2 - y k i * (y i k) ^ 2)) +
                   (x i * δ i k + x k * δ k i)) =
            (1 / 2 : ℝ) * (w k * (3 * (x i) ^ 2 - 2 * (x i) ^ 3)) +
            (1 / 2 : ℝ) * (w k * (3 * (x k) ^ 2 - 2 * (x k) ^ 3)) +
            (1 / 2 : ℝ) * (w k * (y i k * y k i - (y k i) ^ 2 - y i k * (y k i) ^ 2)) +
            (1 / 2 : ℝ) * (w k * (y k i * y i k - (y i k) ^ 2 - y k i * (y i k) ^ 2)) +
            (w k * (x i * δ i k)) +
            (w k * (x k * δ k i)) := fun _ => by ring
        simp only [hpt, sum_add_distrib, ← mul_sum]
        ring
      simp only [h1, sum_add_distrib, ← mul_sum]
      linarith
    linarith
  -- Split ∑_i w_i ∑_{k ∈ Z_i} w_k * (1 + y i k) * (y k i - y k i^2):
  have hY_split :
      (∑ i : V, w i * ∑ k ∈ gapN D i, w k * (1 + y i k) * (y k i - (y k i) ^ 2)) =
      (∑ v : V, w v) +
      ∑ i : V, w i * ∑ k ∈ gapN D i, w k * (y i k * y k i - (y k i) ^ 2 - y i k * (y k i) ^ 2) := by
    have h1 : ∀ i : V, w i * ∑ k ∈ gapN D i, w k * (1 + y i k) * (y k i - (y k i) ^ 2) =
        (w i * ∑ k ∈ gapN D i, w k * y k i) +
        (w i * ∑ k ∈ gapN D i, w k * (y i k * y k i - (y k i) ^ 2 - y i k * (y k i) ^ 2)) := fun i => by
      have hpt : ∀ k : V, w k * (1 + y i k) * (y k i - (y k i) ^ 2) =
          w k * y k i + w k * (y i k * y k i - (y k i) ^ 2 - y i k * (y k i) ^ 2) := fun _ => by ring
      simp_rw [hpt, sum_add_distrib, mul_add]
    simp_rw [h1, sum_add_distrib, hsum_y_rev]
  -- Strict lower bound ∑_j w_j (1 + (1 - x_j)^2) > (5 / 4) * W!
  have h54 : (5 / 4 : ℝ) * (∑ v : V, w v) < ∑ j : V, w j * (1 + (1 - x j) ^ 2) := by
    rw [mul_sum]
    refine sum_lt_sum_of_nonempty univ_nonempty fun j _ => ?_
    have hlt : (1 / 4 : ℝ) < (1 - x j) ^ 2 := by nlinarith [hx_hi j]
    have hpos := C.hw_pos j
    nlinarith
  have h1sq : (∑ j : V, w j * (1 + (1 - x j) ^ 2)) =
      (∑ v : V, w v) + ∑ j : V, w j * (1 - x j) ^ 2 := by
    simp_rw [mul_add, mul_one, sum_add_distrib]
  -- Put every piece together!
  have hZ_eq := hZ_to_E (fun j => 3 * (x j) ^ 2 - 2 * (x j) ^ 3)
  have hRHS_split :
      (∑ j : V, w j * φ j * ((∑ i ∈ inN D j, w i * arcPeak D h i j) - ∑ k ∈ gapN D j, w k)) =
      (∑ j : V, w j * φ j * ∑ i ∈ inN D j, w i * arcPeak D h i j) -
      ∑ j : V, w j * φ j * ∑ k ∈ gapN D j, w k := by
    simp_rw [mul_sub, sum_sub_distrib]
  linarith

/-- **Theorem B (Unconditional Pure Within-Row Spread Floor `> (5 / 116) * W`):**
On EVERY `ShiftCore D w` (completely killing Regime A / between-row imbalance forever!):
`(5 / 116) * W < ∑_{(i,k)∈E} w_i w_k (Q_{ik} - q_i)^2`! -/
theorem shiftCore_within_row_spread_gt [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) {h : V → V → ℝ}
    (hH : ∀ i, RowRates (fun S => ∑ y ∈ reachGap D i S, w y) w (outN D i) (h i)) :
    (5 / 116 : ℝ) * (∑ v : V, w v) <
      ∑ i : V, w i * ∑ k ∈ gapN D i, w k * (arcQuote D h i k - rowAvgQuote D w i) ^ 2 := by
  have hlb := shiftCore_phi_peak_lower_bound C hH
  have hle0 : (∑ j : V, w j * (((∑ u ∈ inN D j, w u) + 1) / (∑ k ∈ gapN D j, w k)) *
      ((∑ i ∈ inN D j, w i * arcPeak D h i j) - ∑ k ∈ gapN D j, w k)) ≤ 0 := by
    refine sum_nonpos fun j _ => ?_
    have hZpos := (shiftCore_rowAvg_bounds C j).2.1
    have hI_nn : 0 ≤ ∑ u ∈ inN D j, w u := sum_nonneg fun u _ => (C.hw_pos u).le
    have hφ_nn : 0 ≤ w j * (((∑ u ∈ inN D j, w u) + 1) / (∑ k ∈ gapN D j, w k)) :=
      mul_nonneg (C.hw_pos j).le (div_nonneg (by linarith) hZpos.le)
    have hcap : (∑ i ∈ inN D j, w i * arcPeak D h i j) - (∑ k ∈ gapN D j, w k) ≤ 0 :=
      sub_nonpos.mpr (peak_cap C.hf C.hw_pos hH j)
    exact mul_nonpos_of_nonneg_of_nonpos hφ_nn hcap
  linarith

/-- **Theorem A (Complete All-`r` Impossibility of Row-Constant `ShiftCore`s):**
NO `ShiftCore D w` can EVER have row-constant coverage rates (`∀ i, ∀ j ∈ O_i, h i j = rowAvgRate D w i`)! -/
theorem shiftCore_not_rowConstant [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) {h : V → V → ℝ}
    (hH : ∀ i, RowRates (fun S => ∑ y ∈ reachGap D i S, w y) w (outN D i) (h i))
    (hrc : ∀ i, ∀ j ∈ outN D i, h i j = rowAvgRate D w i) : False := by
  have hgt := shiftCore_within_row_spread_gt C hH
  have hzero : (∑ i : V, w i * ∑ k ∈ gapN D i, w k * (arcQuote D h i k - rowAvgQuote D w i) ^ 2) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    rw [shiftCore_row_within_spread_eq C hH i]
    have hinner : ∑ j ∈ outN D i, w j * ((h i j - rowAvgRate D w i) ^ 2 / h i j) = 0 := by
      refine sum_eq_zero fun j hj => by rw [hrc i j hj]; ring
    rw [hinner, mul_zero, mul_zero]
  have hWpos : 0 < ∑ v : V, w v := sum_pos (fun v _ => C.hw_pos v) univ_nonempty
  linarith

/-- **Master Regime-B Reduction of Full Literal `CH(3)` (`literal_CH3_of_within_row_spread_le`):**
Bounding the pure within-row rate spread `∑_{(i,k)∈E} w_i w_k (Q_{ik} - q_i)^2 ≤ (5 / 116) * W`
on every prime, strongly connected, non-Eulerian `ShiftCore` immediately proves **full all-`r`
literal `CH(3)`**! -/
theorem literal_CH3_of_within_row_spread_le
    (hSpread :
      ∀ (m : ℕ) (_ : 0 < m) (D : Fin m → Fin m → Prop) [DecidableRel D] (w : Fin m → ℝ)
        (h : Fin m → Fin m → ℝ) (g : Fin m → ℝ),
        ShiftCore D w →
        IsStronglyConnected D →
        (∀ M : Finset (Fin m), IsModule D M → 2 ≤ M.card → M.card < m → False) →
        (∃ v0 : Fin m, (∑ i ∈ inN D v0, w i) - (∑ k ∈ outN D v0, w k) ≤ -1) →
        (∀ i, RowRates (fun S => ∑ y ∈ reachGap D i S, w y) w (outN D i) (h i)) →
        (∀ i, ∀ j ∈ outN D i, (2 : ℝ) / 3 < h i j) →
        KirchhoffPotential D w g →
        (∑ i : Fin m, w i * ∑ k ∈ gapN D i, w k * (arcQuote D h i k - rowAvgQuote D w i) ^ 2) ≤
          (5 / 116 : ℝ) * ∑ v : Fin m, w v) :
    ∀ (n r : ℕ) (G : CH.Digraph),
      0 < n → 0 < r → n ≤ 3 * r →
      CH.Loopless G n → CH.MinOutdegreeAtLeast G n r →
      CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  refine literal_CH3_of_peak_overflow fun m hm D _ w h g C hsc hprime hdef hH hfloor _ _ hK _ _ => ?_
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hle := hSpread m hm D w h g C hsc hprime hdef hH hfloor hK
  exact absurd (shiftCore_within_row_spread_gt C hH) (not_lt.mpr hle)

/-! ## Section 3: Exact `C.hsub` Ejection onto `B_i(S₁)` (`W5`) -/

/-- **Exact `C.hsub` Ejection onto `B_i(S₁)` (`W5`):**
For any `i : V` and nonempty `S₁ ⊆ outN D i` whose gap reach `E₁ := reachGap D i S₁` satisfies
`w(E₁) < 2 * w(S₁) + w i` (in particular, any low-rate level set `S_i^{<1}`!), the `C.hsub` witness
on `U := S₁ ∪ E₁` CANNOT lie in `S₁`, hence MUST lie in `E₁ = reachGap D i S₁`:
`∃ k ∈ reachGap D i S₁, w k + 3 * w(outN D k ∩ (S₁ ∪ reachGap D i S₁)) ≤ w(S₁) + w(reachGap D i S₁)`. -/
theorem shiftCore_hsub_ejection {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) (i : V) {S₁ : Finset V} (hS₁ne : S₁.Nonempty)
    (hS₁O : S₁ ⊆ outN D i)
    (hsmall : (∑ k ∈ reachGap D i S₁, w k) < 2 * (∑ x ∈ S₁, w x) + w i) :
    ∃ k ∈ reachGap D i S₁,
      w k + 3 * (∑ u ∈ outN D k ∩ (S₁ ∪ reachGap D i S₁), w u) ≤
        (∑ x ∈ S₁, w x) + ∑ k ∈ reachGap D i S₁, w k := by
  have hf2 : IsQFree D 2 := fun t ht hle => C.hf t ht (by omega)
  have hirr : ∀ v, ¬ D v v := isQFree_irrefl (by omega) hf2
  let E₁ : Finset V := reachGap D i S₁
  let U : Finset V := S₁ ∪ E₁
  have hdisj : Disjoint S₁ E₁ :=
    disjoint_left.mpr fun x hxS hxE => (mem_gapN.mp (mem_reachGap.mp hxE).1).2.1 (mem_outN.mp (hS₁O hxS))
  have hUne : U.Nonempty := hS₁ne.mono subset_union_left
  have hi_notU : i ∉ U := by
    intro hiU
    rcases mem_union.mp hiU with hS | hE
    · exact hirr i (mem_outN.mp (hS₁O hS))
    · exact (mem_gapN.mp (mem_reachGap.mp hE).1).1 rfl
  have hUlt : U ⊂ univ := ⟨subset_univ _, fun h => hi_notU (h (mem_univ i))⟩
  obtain ⟨k, hkU, hk_le⟩ := C.hsub U hUne hUlt w (fun v _ => C.hw_pos v)
  have hsumU : ∑ v ∈ U, w v = (∑ x ∈ S₁, w x) + ∑ y ∈ E₁, w y := sum_union hdisj
  rw [hsumU] at hk_le
  have hk_notS₁ : k ∉ S₁ := by
    intro hkS₁
    have ⟨hdisj_k, hunion_k⟩ := threeFree_outN_split C.hf (mem_outN.mp (hS₁O hkS₁))
    have hOk_sub : outN D k \ U ⊆ outN D i \ S₁ := by
      intro x hx
      obtain ⟨hxk, hxnotU⟩ := mem_sdiff.mp hx
      rw [← hunion_k] at hxk
      rcases mem_union.mp hxk with h1 | h2
      · exact mem_sdiff.mpr ⟨(mem_inter.mp h1).2, fun h => hxnotU (mem_union.mpr (Or.inl h))⟩
      · have hxE₁ : x ∈ E₁ := by
          obtain ⟨hxg, y, hy, hyx⟩ := mem_reachGap.mp h2
          rw [mem_singleton.mp hy] at hyx
          exact mem_reachGap.mpr ⟨hxg, k, hkS₁, hyx⟩
        exact absurd (mem_union.mpr (Or.inr hxE₁)) hxnotU
    have hOk_split : (∑ u ∈ outN D k, w u) =
        (∑ u ∈ outN D k ∩ U, w u) + ∑ u ∈ outN D k \ U, w u := by
      have heq : outN D k \ (outN D k ∩ U) = outN D k \ U := by ext v; simp [mem_sdiff]
      rw [add_comm, ← heq, sum_sdiff inter_subset_left]
    have hdiff_le : (∑ u ∈ outN D k \ U, w u) ≤ ∑ u ∈ outN D i \ S₁, w u :=
      sum_le_sum_of_subset_of_nonneg hOk_sub (fun u _ _ => (C.hw_pos u).le)
    have hOi_split : (∑ u ∈ outN D i, w u) = (∑ x ∈ S₁, w x) + ∑ u ∈ outN D i \ S₁, w u := by
      rw [add_comm, sum_sdiff hS₁O]
    linarith [C.heq i, C.heq k]
  rcases mem_union.mp hkU with hkS₁ | hkE₁
  · exact absurd hkS₁ hk_notS₁
  · exact ⟨k, hkE₁, hk_le⟩

end

/-! ## Section 4: Axiom Guards -/

/--
info: 'LeanCH.DirectCapstone.Q3WithinRowCore.shiftCore_row_within_spread_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftCore_row_within_spread_eq

/--
info: 'LeanCH.DirectCapstone.Q3WithinRowCore.shiftCore_pythagorean_variance_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftCore_pythagorean_variance_split

/--
info: 'LeanCH.DirectCapstone.Q3WithinRowCore.shiftCore_phi_peak_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftCore_phi_peak_lower_bound

/--
info: 'LeanCH.DirectCapstone.Q3WithinRowCore.shiftCore_within_row_spread_gt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftCore_within_row_spread_gt

/--
info: 'LeanCH.DirectCapstone.Q3WithinRowCore.shiftCore_not_rowConstant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftCore_not_rowConstant

/--
info: 'LeanCH.DirectCapstone.Q3WithinRowCore.literal_CH3_of_within_row_spread_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms literal_CH3_of_within_row_spread_le

/--
info: 'LeanCH.DirectCapstone.Q3WithinRowCore.shiftCore_hsub_ejection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftCore_hsub_ejection

end LeanCH.DirectCapstone.Q3WithinRowCore
