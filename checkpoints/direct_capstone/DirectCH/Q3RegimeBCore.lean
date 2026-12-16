import checkpoints.direct_capstone.DirectCH.Q3WithinRowCore

/-! # Genuine `3`-Free Regime-B Structural Bounds (`Q3RegimeBCore`)

This module upgrades the Regime-B frontier directly against full all-`r` literal `CH(3)` with six
machine-verified genuine-`3`-free theorems:

1. **50% Sharper Low-Rate Deficit Floor (`shiftCore_low_rate_deficit_sum_gt_three_W`):**
   On every `ShiftCore D w`, `3 * W < ∑_{i→j} w_i w_j max 0 (1 - h_{ij})`, lifting our previous `2 * W`
   floor by `50%` (with direct reduction `literal_CH3_of_low_rate_deficit_le_three_W`).
2. **`3×` Sharper Theorem B (`shiftCore_within_row_spread_gt_two_seventeenths`):**
   Upgrading the cubic SOS kernel to `Q(u, v) ≥ (1 / 2) * (u^2 + v^2)` on `[-1/2, 1/2]^2` slashes the
   within-row coefficient from `29` to `85 / 8`, proving
   `(2 / 17) * W < ∑_{(i,k)∈E} w_i w_k (Q_{ik} - q_i)^2` unconditionally on every `ShiftCore`
   (with direct reduction `literal_CH3_of_within_row_spread_le_two_seventeenths`).
3. **Sharp Diagonal `internal_energy_diag` & Genuine-`3`-Free Low-Rate Non-Arc Energy Floor:**
   For every `3`-free induced subgraph `S` and nonnegative weights `y`,
   `4 * e(S, S) + (Y - B)^2 + ∑_{u ∈ S} y_u^2 ≤ 2 * Y^2`.
   Applied to `D^{rev}[S₁]` on any nonempty low-rate set `S₁ ⊆ O_i` (`Δ := w(S₁) - w(B_i(S₁)) ≥ 0`),
   `(Δ + (w i + 1) / 3)^2 ≤ 2 * e_E(S₁) + ∑_{j ∈ S₁} w_j^2`.
4. **Hall-Gini + Non-Arc Energy Clumping Bound (`shiftCore_hall_gini_nonArc_bound`) & Level-Set `C.hsub` Reach:**
   Coupling `W2` (`threeFree_outN_split`) with `RowRates` forces macroscopically clumped Hall levels on
   every row `i`, and `C.hsub` on any Hall level set `S ⊆ O_i` forces
   `∃ j ∈ S, w(O_i) - (1 / 3) * w(S) + (1 / 3) * w i ≤ w(B_i({j})) + w(O_j ∩ (O_i \ S))`.
5. **Upper-Level Weighted-Seymour Cut (`shiftCore_upper_level_seymour_cut`):**
   For every threshold `t` with `U_t := {v | t < w(O_v) - w(Z_v)}` nonempty and `L_t := univ \ U_t`,
   `∃ v ∈ U_t, w(O_v) - w(Z_v) ≤ w(O_v ∩ L_t) - w(Z_v ∩ L_t)` (hence `t < w(L_t)` for every `t < 1`).
6. **Exact `E₁`-Degree Balance Identity (`shiftCore_E1_degree_balance`):**
   Exact row-level balance identity separating `P₁(i)`, reverse returns, non-arcs, and `E₁ ↔ E₂` flow.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone.Q3RegimeBCore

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
open LeanCH.DirectCapstone.Q3WithinRowCore

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Helper: symmetry of `gapN` weighted double sums. -/
private lemma gapN_sum_sym (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (F : V → V → ℝ) :
    (∑ i : V, w i * ∑ k ∈ gapN D i, w k * F k i) =
      ∑ i : V, w i * ∑ k ∈ gapN D i, w k * F i k := by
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

/-! ## Section 1: 50% Sharper Low-Rate Deficit Floor (`> 3 * W`) -/

/-- **50% Sharper Low-Rate Deficit Floor (`∑_{i→j} w_i w_j max 0 (1 - h_{ij}) > 3 * W`):**
On every `ShiftCore D w` (with `[Nonempty V]`), exploiting `Q_{ik} - 1 < 1 / 2` directly inside
`∑_E w_i w_k (Q_{ik} - 1)(Q_{ki} - 1) ≤ -2 * W` lifts `2 * W` to `3 * W`! -/
theorem shiftCore_low_rate_deficit_sum_gt_three_W [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) {h : V → V → ℝ}
    (hH : ∀ i, RowRates (fun S => ∑ y ∈ reachGap D i S, w y) w (outN D i) (h i)) :
    3 * (∑ v : V, w v) <
      ∑ i : V, w i * ∑ j ∈ outN D i, w j * max 0 (1 - h i j) := by
  let y : V → V → ℝ := fun i k => arcQuote D h i k - 1
  let yp : V → V → ℝ := fun i k => max 0 (y i k)
  let ym : V → V → ℝ := fun i k => max 0 (-y i k)
  have hWpos : 0 < ∑ v : V, w v := sum_pos (fun v _ => C.hw_pos v) univ_nonempty
  have hy_lt : ∀ i k : V, y i k < 1 / 2 := fun i k => by
    have hq_lt : arcQuote D h i k < 3 / 2 := by
      rcases arcQuote_cases (D := D) h i k with h0 | ⟨j, hjO, _, hqeq⟩
      · rw [h0]; norm_num
      · rw [hqeq]
        have hgt := shiftCore_rates_gt_two_thirds C i (hH i) hjO
        rw [div_lt_iff₀ (by linarith)]; linarith
    unfold y; linarith
  have hyp_lt : ∀ i k : V, yp i k < 1 / 2 := fun i k => max_lt (by norm_num) (hy_lt i k)
  have hsum_y : (∑ i : V, w i * ∑ k ∈ gapN D i, w k * y i k) = ∑ v : V, w v := by
    have hrow : ∀ i : V, (∑ k ∈ gapN D i, w k * y i k) =
        (∑ j ∈ outN D i, w j) - ∑ k ∈ gapN D i, w k := fun i => by
      have hqsum := rowRates_quote_sum_eq C hH i
      simp_rw [y, mul_sub, mul_one, sum_sub_distrib, hqsum]
    simp_rw [hrow, mul_sub, sum_sub_distrib]
    exact shiftCore_quadratic_gap C
  -- Exact covariance bound: ∑_E w_i w_k y_{ik} y_{ki} ≤ -2 * W!
  have hcov : (∑ i : V, w i * ∑ k ∈ gapN D i, w k * (y i k * y k i)) ≤ -2 * ∑ v : V, w v := by
    have hqp := shiftCore_quote_product_le C hH
    have hsym_y := gapN_sum_sym D w y
    have hexp : (∑ i : V, w i * ∑ k ∈ gapN D i, w k * (y i k * y k i)) =
        (∑ i : V, w i * ∑ k ∈ gapN D i, w k * arcQuote D h i k * arcQuote D h k i) -
        (∑ i : V, w i * ∑ k ∈ gapN D i, w k * y i k) -
        (∑ i : V, w i * ∑ k ∈ gapN D i, w k * y k i) -
        (∑ i : V, w i * ∑ k ∈ gapN D i, w k) := by
      have h1 : ∀ i : V,
          w i * ∑ k ∈ gapN D i, w k * (y i k * y k i) =
          (w i * ∑ k ∈ gapN D i, w k * arcQuote D h i k * arcQuote D h k i) -
          (w i * ∑ k ∈ gapN D i, w k * y i k) -
          (w i * ∑ k ∈ gapN D i, w k * y k i) -
          (w i * ∑ k ∈ gapN D i, w k) := fun i => by
        have hpt : ∀ k : V, w k * (y i k * y k i) =
            w k * arcQuote D h i k * arcQuote D h k i - w k * y i k - w k * y k i - w k := fun k => by
          unfold y; ring
        simp only [hpt, sum_sub_distrib]; ring
      simp only [h1, sum_sub_distrib]
    linarith
  -- Pointwise bound: -y_{ik} y_{ki} ≤ (1/2) (ym_{ik} + ym_{ki}), strict when ym_{ik} > 0!
  have hy_decomp : ∀ a b : V, y a b = yp a b - ym a b := fun a b => by
    unfold yp ym
    rcases le_total 0 (y a b) with hle | hge
    · rw [max_eq_right hle, max_eq_left (neg_nonpos.mpr hle)]; ring
    · rw [max_eq_left hge, max_eq_right (neg_nonneg.mpr hge)]; ring
  have hpt_le : ∀ i k : V, -(y i k * y k i) ≤ (1 / 2 : ℝ) * (ym i k + ym k i) := fun i k => by
    have h1 := hy_decomp i k
    have h2 := hy_decomp k i
    have hpp : 0 ≤ yp i k * yp k i := mul_nonneg (le_max_left _ _) (le_max_left _ _)
    have hmm : 0 ≤ ym i k * ym k i := mul_nonneg (le_max_left _ _) (le_max_left _ _)
    have ha : yp i k * ym k i ≤ (1 / 2 : ℝ) * ym k i :=
      mul_le_mul_of_nonneg_right (hyp_lt i k).le (le_max_left _ _)
    have hb : ym i k * yp k i ≤ (1 / 2 : ℝ) * ym i k := by
      have := mul_le_mul_of_nonneg_right (hyp_lt k i).le (le_max_left (0 : ℝ) (-y i k)); linarith
    have hid : -(y i k * y k i) = yp i k * ym k i + ym i k * yp k i - yp i k * yp k i - ym i k * ym k i := by
      rw [h1, h2]; ring
    linarith
  have hpt_lt : ∀ i k : V, 0 < ym i k → -(y i k * y k i) < (1 / 2 : ℝ) * (ym i k + ym k i) := fun i k hpos => by
    have h1 := hy_decomp i k
    have h2 := hy_decomp k i
    have hpp : 0 ≤ yp i k * yp k i := mul_nonneg (le_max_left _ _) (le_max_left _ _)
    have hmm : 0 ≤ ym i k * ym k i := mul_nonneg (le_max_left _ _) (le_max_left _ _)
    have ha : yp i k * ym k i ≤ (1 / 2 : ℝ) * ym k i :=
      mul_le_mul_of_nonneg_right (hyp_lt i k).le (le_max_left _ _)
    have hb : ym i k * yp k i < (1 / 2 : ℝ) * ym i k := by
      have := mul_lt_mul_of_pos_left (hyp_lt k i) hpos; linarith
    have hid : -(y i k * y k i) = yp i k * ym k i + ym i k * yp k i - yp i k * yp k i - ym i k * ym k i := by
      rw [h1, h2]; ring
    linarith
  -- Must exist (i0, k0) ∈ E with ym i0 k0 > 0 (otherwise y ≥ 0 everywhere on E, contradicting hcov < 0!):
  have hex : ∃ i0 : V, ∃ k0 ∈ gapN D i0, 0 < ym i0 k0 := by
    by_contra hall
    push Not at hall
    have hnn : 0 ≤ ∑ i : V, w i * ∑ k ∈ gapN D i, w k * (y i k * y k i) := by
      refine sum_nonneg fun i _ => mul_nonneg (C.hw_pos i).le (sum_nonneg fun k hk => ?_)
      have hy1 : 0 ≤ y i k := by
        have hle := hall i k hk; unfold ym at hle
        have : -y i k ≤ 0 := le_trans (le_max_right _ _) hle; linarith
      have hsym : i ∈ gapN D k := by
        obtain ⟨h1, h2, h3⟩ := mem_gapN.mp hk; exact mem_gapN.mpr ⟨h1.symm, h3, h2⟩
      have hy2 : 0 ≤ y k i := by
        have hle := hall k i hsym; unfold ym at hle
        have : -y k i ≤ 0 := le_trans (le_max_right _ _) hle; linarith
      exact mul_nonneg (C.hw_pos k).le (mul_nonneg hy1 hy2)
    linarith
  obtain ⟨i0, k0, hk0, hym0⟩ := hex
  have hstrict :
      (∑ i : V, w i * ∑ k ∈ gapN D i, w k * (-(y i k * y k i))) <
      ∑ i : V, w i * ∑ k ∈ gapN D i, w k * ((1 / 2 : ℝ) * (ym i k + ym k i)) := by
    refine sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left
      (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hpt_le i k) (C.hw_pos k).le) (C.hw_pos i).le) ?_
    refine ⟨i0, mem_univ i0, mul_lt_mul_of_pos_left ?_ (C.hw_pos i0)⟩
    refine sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left (hpt_le i0 k) (C.hw_pos k).le) ?_
    exact ⟨k0, hk0, mul_lt_mul_of_pos_left (hpt_lt i0 k0 hym0) (C.hw_pos k0)⟩
  have hL_eq : (∑ i : V, w i * ∑ k ∈ gapN D i, w k * (-(y i k * y k i))) =
      -(∑ i : V, w i * ∑ k ∈ gapN D i, w k * (y i k * y k i)) := by
    have h1 : ∀ i : V, w i * ∑ k ∈ gapN D i, w k * (-(y i k * y k i)) =
        -(w i * ∑ k ∈ gapN D i, w k * (y i k * y k i)) := fun i => by
      simp only [mul_neg, sum_neg_distrib]
    simp only [h1, sum_neg_distrib]
  have hR_eq : (∑ i : V, w i * ∑ k ∈ gapN D i, w k * ((1 / 2 : ℝ) * (ym i k + ym k i))) =
      ∑ i : V, w i * ∑ k ∈ gapN D i, w k * ym i k := by
    have hsym_ym := gapN_sum_sym D w ym
    have h1 : ∀ i : V, w i * ∑ k ∈ gapN D i, w k * ((1 / 2 : ℝ) * (ym i k + ym k i)) =
        (1 / 2 : ℝ) * (w i * ∑ k ∈ gapN D i, w k * ym i k) +
        (1 / 2 : ℝ) * (w i * ∑ k ∈ gapN D i, w k * ym k i) := fun i => by
      have hpt : ∀ k : V, w k * ((1 / 2 : ℝ) * (ym i k + ym k i)) =
          (1 / 2 : ℝ) * (w k * ym i k) + (1 / 2 : ℝ) * (w k * ym k i) := fun _ => by ring
      simp only [hpt, sum_add_distrib, ← mul_sum]; ring
    simp only [h1, sum_add_distrib, ← mul_sum]
    linarith
  -- Relate ∑ ym = ∑ yp - W and ∑ yp = ∑_{i→j} w_i w_j max 0 (1 - h_{ij})!
  have hym_yp : (∑ i : V, w i * ∑ k ∈ gapN D i, w k * ym i k) =
      (∑ i : V, w i * ∑ k ∈ gapN D i, w k * yp i k) - ∑ v : V, w v := by
    have h1 : ∀ i : V, w i * ∑ k ∈ gapN D i, w k * ym i k =
        (w i * ∑ k ∈ gapN D i, w k * yp i k) - (w i * ∑ k ∈ gapN D i, w k * y i k) := fun i => by
      have hpt : ∀ k : V, w k * ym i k = w k * yp i k - w k * y i k := fun k => by
        rw [hy_decomp i k]; ring
      simp only [hpt, sum_sub_distrib]; ring
    simp only [h1, sum_sub_distrib, hsum_y]
  have hyp_push : (∑ i : V, w i * ∑ k ∈ gapN D i, w k * yp i k) =
      ∑ i : V, w i * ∑ j ∈ outN D i, w j * max 0 (1 - h i j) := by
    refine sum_congr rfl fun i _ => ?_
    congr 1
    have hp := rowRates_quote_pushforward C hH i (fun q => max 0 (q - 1))
    rw [hp]
    refine sum_congr rfl fun j hj => ?_
    have hhpos : 0 < h i j := by linarith [shiftCore_rates_gt_two_thirds C i (hH i) hj]
    rcases le_total (h i j) 1 with hle | hge
    · have h1 : 0 ≤ 1 / h i j - 1 := by rw [sub_nonneg, le_div_iff₀ hhpos]; linarith
      rw [max_eq_right h1, max_eq_right (by linarith)]
      field_simp [hhpos.ne']
    · have h1 : 1 / h i j - 1 ≤ 0 := by rw [sub_nonpos, div_le_iff₀ hhpos]; linarith
      rw [max_eq_left h1, max_eq_left (by linarith)]; ring
  linarith

/-- **Direct Reduction of Full Literal `CH(3)` to Low-Rate Deficit `≤ 3 * W`:** -/
theorem literal_CH3_of_low_rate_deficit_le_three_W
    (hDef :
      ∀ (m : ℕ) (_ : 0 < m) (D : Fin m → Fin m → Prop) [DecidableRel D] (w : Fin m → ℝ)
        (h : Fin m → Fin m → ℝ) (g : Fin m → ℝ),
        ShiftCore D w →
        IsStronglyConnected D →
        (∀ M : Finset (Fin m), IsModule D M → 2 ≤ M.card → M.card < m → False) →
        (∃ v0 : Fin m, (∑ i ∈ inN D v0, w i) - (∑ k ∈ outN D v0, w k) ≤ -1) →
        (∀ i, RowRates (fun S => ∑ y ∈ reachGap D i S, w y) w (outN D i) (h i)) →
        (∀ i, ∀ j ∈ outN D i, (2 : ℝ) / 3 < h i j) →
        KirchhoffPotential D w g →
        (∑ i : Fin m, w i * ∑ j ∈ outN D i, w j * max 0 (1 - h i j)) ≤ 3 * ∑ v : Fin m, w v) :
    ∀ (n r : ℕ) (G : CH.Digraph),
      0 < n → 0 < r → n ≤ 3 * r →
      CH.Loopless G n → CH.MinOutdegreeAtLeast G n r →
      CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  refine literal_CH3_of_peak_overflow fun m hm D _ w h g C hsc hprime hdef hH hfloor _ _ hK _ _ => ?_
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hle := hDef m hm D w h g C hsc hprime hdef hH hfloor hK
  exact absurd (shiftCore_low_rate_deficit_sum_gt_three_W C hH) (not_lt.mpr hle)

/-! ## Section 2: `3×` Sharper Theorem B (`S_within > (2 / 17) * W`) -/

/-- **4× Sharper Cubic SOS Kernel (`Q(u, v) ≥ (1 / 2) * (u^2 + v^2)`):**
For all `u, v ∈ [-1/2, 1/2]`:
`(1 / 2) * (u^2 + v^2) ≤ (u^2 + v^2) + (u + v)^2 - 2*(u^3 + v^3) - (u^2*v + u*v^2)`. -/
lemma cubic_sos_kernel_ge_half {u v : ℝ} (hu_hi : u ≤ 1 / 2) (hv_hi : v ≤ 1 / 2) :
    (1 / 2 : ℝ) * (u ^ 2 + v ^ 2) ≤
      (u ^ 2 + v ^ 2) + (u + v) ^ 2 - 2 * (u ^ 3 + v ^ 3) - (u ^ 2 * v + u * v ^ 2) := by
  set s : ℝ := u + v
  set d : ℝ := u - v
  have hid :
      (u ^ 2 + v ^ 2) + (u + v) ^ 2 - 2 * (u ^ 3 + v ^ 3) - (u ^ 2 * v + u * v ^ 2) -
      (1 / 2 : ℝ) * (u ^ 2 + v ^ 2) =
      (1 / 4 : ℝ) * (s ^ 2 * (5 - 3 * s) + d ^ 2 * (1 - 5 * s)) := by
    simp only [s, d]; ring
  have hnn : 0 ≤ s ^ 2 * (5 - 3 * s) + d ^ 2 * (1 - 5 * s) := by
    by_cases hs : s ≤ 1 / 5
    · have h1 : 0 ≤ s ^ 2 * (5 - 3 * s) := mul_nonneg (sq_nonneg s) (by linarith)
      have h2 : 0 ≤ d ^ 2 * (1 - 5 * s) := mul_nonneg (sq_nonneg d) (by linarith)
      linarith
    · push Not at hs
      have hs1 : s ≤ 1 := by simp only [s]; linarith
      have hd_lo : -(1 - s) ≤ d := by simp only [s, d]; linarith
      have hd_hi : d ≤ 1 - s := by simp only [s, d]; linarith
      have hd2 : d ^ 2 ≤ (1 - s) ^ 2 := by
        have h1 : 0 ≤ (1 - s - d) * (1 - s + d) := mul_nonneg (by linarith) (by linarith)
        linarith [show (1 - s - d) * (1 - s + d) = (1 - s) ^ 2 - d ^ 2 by ring]
      have hneg : 1 - 5 * s ≤ 0 := by linarith
      have hmul : (1 - s) ^ 2 * (1 - 5 * s) ≤ d ^ 2 * (1 - 5 * s) := by
        have := mul_le_mul_of_nonpos_right hd2 hneg; exact this
      have hsos : s ^ 2 * (5 - 3 * s) + (1 - s) ^ 2 * (1 - 5 * s) =
          (1 - 3 * s) ^ 2 * (1 - s) + s ^ 2 * (1 + s) := by ring
      have hpos1 : 0 ≤ (1 - 3 * s) ^ 2 * (1 - s) := mul_nonneg (sq_nonneg _) (by linarith)
      have hpos2 : 0 ≤ s ^ 2 * (1 + s) := mul_nonneg (sq_nonneg _) (by linarith)
      linarith
  linarith

/-- **Sharp Pairwise Cubic Lower Bound (Coefficient `85 / 8` instead of `29`!):** -/
private lemma pair_sos_lower_bound_sharp {a b c d : ℝ}
    (ha_lo : -(1 / 2 : ℝ) ≤ a) (ha_hi : a ≤ 1 / 2)
    (hb_lo : -(1 / 2 : ℝ) ≤ b) (hb_hi : b ≤ 1 / 2)
    (hc : c ≤ 1) (hd : d ≤ 1) :
    -(85 / 8 : ℝ) * (1 / 2 : ℝ) * (c ^ 2 + d ^ 2) ≤
      (1 / 2 : ℝ) * (3 * a ^ 2 - 2 * a ^ 3 + (3 * b ^ 2 - 2 * b ^ 3)) +
      (1 / 2 : ℝ) * (((a + c) * (b + d) - (b + d) ^ 2 - (a + c) * (b + d) ^ 2) +
                     ((b + d) * (a + c) - (a + c) ^ 2 - (b + d) * (a + c) ^ 2)) +
      (a * c + b * d) := by
  have hQ := cubic_sos_kernel_ge_half ha_hi hb_hi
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
  have hY1 : -(1 / 2 : ℝ) * b ^ 2 - (49 / 8 : ℝ) * c ^ 2 ≤ c * b * (2 - 2 * a - b) := by
    set m : ℝ := 2 - 2 * a - b
    have hm0 : 0 ≤ m := by linarith
    have hmhi : m ≤ 7 / 2 := by linarith
    have hm2 : m ^ 2 ≤ (49 / 4 : ℝ) := by
      have := mul_le_mul hmhi hmhi hm0 (by norm_num); linarith [sq m]
    have hsq : 0 ≤ (b + m * c) ^ 2 := sq_nonneg _
    have hexp : (b + m * c) ^ 2 = b ^ 2 + 2 * (c * b * m) + m ^ 2 * c ^ 2 := by ring
    have hmc : m ^ 2 * c ^ 2 ≤ (49 / 4 : ℝ) * c ^ 2 := mul_le_mul_of_nonneg_right hm2 (sq_nonneg c)
    linarith
  have hY2 : -(1 / 2 : ℝ) * a ^ 2 - (49 / 8 : ℝ) * d ^ 2 ≤ d * a * (2 - 2 * b - a) := by
    set m : ℝ := 2 - 2 * b - a
    have hm0 : 0 ≤ m := by linarith
    have hmhi : m ≤ 7 / 2 := by linarith
    have hm2 : m ^ 2 ≤ (49 / 4 : ℝ) := by
      have := mul_le_mul hmhi hmhi hm0 (by norm_num); linarith [sq m]
    have hsq : 0 ≤ (a + m * d) ^ 2 := sq_nonneg _
    have hexp : (a + m * d) ^ 2 = a ^ 2 + 2 * (d * a * m) + m ^ 2 * d ^ 2 := by ring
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

/-- **Sharpened Master Quantitative `φ` Peak Bound (`85 / 8` coefficient instead of `29`!):**
On every `ShiftCore D w` (with `[Nonempty V]`),
`(5 / 4) * W - (85 / 8) * ∑_{(i,k)∈E} w_i w_k (Q_{ik} - q_i)^2 < ∑_j w_j φ_j (T_j - w(Z_j))`. -/
theorem shiftCore_phi_peak_lower_bound_sharp [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) {h : V → V → ℝ}
    (hH : ∀ i, RowRates (fun S => ∑ y ∈ reachGap D i S, w y) w (outN D i) (h i)) :
    (5 / 4 : ℝ) * (∑ v : V, w v) -
      (85 / 8 : ℝ) * (∑ i : V, w i * ∑ k ∈ gapN D i, w k * (arcQuote D h i k - rowAvgQuote D w i) ^ 2) <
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
    unfold φ x rowAvgQuote; rw [hI]; field_simp [hZne]; ring
  have hφ_pos : ∀ v : V, 0 < φ v := fun v => by rw [hφ_eq v]; linarith [hx_lo v]
  have hI_eq : ∀ v : V, (∑ u ∈ inN D v, w u) = (∑ k ∈ gapN D v, w k) * (1 + 2 * x v) - 1 := fun v => by
    have h4 := four_way_sum hf2 w v
    have hZne : (∑ k ∈ gapN D v, w k) ≠ 0 := (hZpos v).ne'
    have h1 : (∑ k ∈ gapN D v, w k) * (1 + 2 * x v) = 2 * (∑ j ∈ outN D v, w j) - ∑ k ∈ gapN D v, w k := by
      unfold x rowAvgQuote; field_simp [hZne]; ring
    linarith [C.heq v]
  choose τ hτ_nn hτ_supp hτ_out hτ_gap using fun i => shiftCore_exists_row_transport C hH i
  let ν : V → V → V → ℝ := fun i j k => w i * arcQuote D h i k * τ i j k
  have hQ_nn : ∀ i k : V, 0 ≤ arcQuote D h i k := fun i k => by
    rcases arcQuote_cases (D := D) h i k with h0 | ⟨j, _, _, hqeq⟩
    · rw [h0]
    · rw [hqeq]; exact div_nonneg zero_le_one ((hH i).nn j)
  have hν_nn : ∀ i j k : V, 0 ≤ ν i j k := fun i j k =>
    mul_nonneg (mul_nonneg (C.hw_pos i).le (hQ_nn i k)) (hτ_nn i j k)
  have hν_ij : ∀ i : V, ∀ j ∈ outN D i, (∑ k ∈ gapN D i, ν i j k) = w i * w j := fun i j hj => by
    have hhpos : 0 < h i j := by linarith [shiftCore_rates_gt_two_thirds C i (hH i) hj]
    have hpt : ∀ k ∈ gapN D i, ν i j k = (w i / h i j) * τ i j k := fun k _ => by
      by_cases h0 : τ i j k = 0
      · simp [ν, h0]
      · have hqeq := hall_transport_quote_eq C.hw_pos (hH i)
          (fun j' hj' => by linarith [shiftCore_rates_gt_two_thirds C i (hH i) hj'])
          (hτ_nn i) (hτ_supp i) (hτ_out i) (hτ_gap i) h0
        simp only [ν, hqeq]; ring
    rw [sum_congr rfl hpt, ← mul_sum, hτ_out i j hj]; field_simp [hhpos.ne']
  have hν_ik : ∀ i : V, ∀ k ∈ gapN D i,
      (∑ j ∈ outN D i, ν i j k) = w i * w k * arcQuote D h i k := fun i k hk => by
    simp only [ν, ← mul_sum, hτ_gap i k hk]; ring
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
  have hswap_j : ∀ f : V → ℝ,
      (∑ i : V, ∑ j ∈ outN D i, ∑ k ∈ gapN D i, ν i j k * f j) =
        ∑ j : V, w j * (∑ u ∈ inN D j, w u) * f j := fun f => by
    have h1 : (∑ i : V, ∑ j ∈ outN D i, ∑ k ∈ gapN D i, ν i j k * f j) =
        ∑ i : V, ∑ j ∈ outN D i, w i * w j * f j := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => by rw [← sum_mul, hν_ij i j hj]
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
  have hsum_y_rev : (∑ i : V, w i * ∑ k ∈ gapN D i, w k * y k i) = ∑ v : V, w v := by
    rw [gapN_sum_sym D w y]
    have hrow : ∀ i : V, (∑ k ∈ gapN D i, w k * y i k) =
        (∑ j ∈ outN D i, w j) - ∑ k ∈ gapN D i, w k := fun i => by
      have hqsum := rowRates_quote_sum_eq C hH i
      simp_rw [y, mul_sub, mul_one, sum_sub_distrib, hqsum]
    simp_rw [hrow, mul_sub, sum_sub_distrib]
    exact shiftCore_quadratic_gap C
  have hsum_Zx : (∑ j : V, w j * (∑ k ∈ gapN D j, w k) * x j) = ∑ v : V, w v := by
    have hpt : ∀ j : V, w j * (∑ k ∈ gapN D j, w k) * x j =
        w j * (∑ k ∈ gapN D j, w k * y j k) := fun j => by
      have hqsum := rowRates_quote_sum_eq C hH j
      have hZne : (∑ k ∈ gapN D j, w k) ≠ 0 := (hZpos j).ne'
      have hyrow : ∑ k ∈ gapN D j, w k * y j k = (∑ u ∈ outN D j, w u) - ∑ k ∈ gapN D j, w k := by
        simp_rw [y, mul_sub, mul_one, sum_sub_distrib, hqsum]
      rw [hyrow]; unfold x rowAvgQuote; field_simp [hZne]
    simp_rw [hpt, ← gapN_sum_sym D w y, hsum_y_rev]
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
    simp_rw [hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum, hsum_Zx]; ring
  have hZ_to_E : ∀ f : V → ℝ,
      (∑ j : V, w j * (∑ k ∈ gapN D j, w k) * f j) =
        ∑ i : V, w i * ∑ k ∈ gapN D i, w k * f i := fun f => by
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, mul_sum, sum_mul]; refine sum_congr rfl fun k _ => by ring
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
    rw [hrow, hqsum]; unfold rowAvgQuote; field_simp [hZne]; ring
  have hδ_lt_one : ∀ i k : V, δ i k < 1 := fun i k => by
    have hq_lt : arcQuote D h i k < 3 / 2 := by
      rcases arcQuote_cases (D := D) h i k with h0 | ⟨j, hjO, _, hqeq⟩
      · rw [h0]; norm_num
      · rw [hqeq]
        have hgt := shiftCore_rates_gt_two_thirds C i (hH i) hjO
        rw [div_lt_iff₀ (by linarith)]; linarith
    have hxlo := hx_lo i; unfold δ x at *; linarith
  have hpair_ge : ∀ i k : V,
      -(85 / 8 : ℝ) * (1 / 2 : ℝ) * ((δ i k) ^ 2 + (δ k i) ^ 2) ≤
      (1 / 2 : ℝ) * (3 * (x i) ^ 2 - 2 * (x i) ^ 3 + (3 * (x k) ^ 2 - 2 * (x k) ^ 3)) +
      (1 / 2 : ℝ) * ((y i k * y k i - (y k i) ^ 2 - y i k * (y k i) ^ 2) +
                     (y k i * y i k - (y i k) ^ 2 - y k i * (y i k) ^ 2)) +
      (x i * δ i k + x k * δ k i) := fun i k => by
    have hy1 : y i k = x i + δ i k := by unfold y x δ; ring
    have hy2 : y k i = x k + δ k i := by unfold y x δ; ring
    rw [hy1, hy2]
    exact pair_sos_lower_bound_sharp (hx_lo i).le (hx_hi i).le (hx_lo k).le (hx_hi k).le
      (hδ_lt_one i k).le (hδ_lt_one k i).le
  have hE_ge :
      -(85 / 8 : ℝ) * (∑ i : V, w i * ∑ k ∈ gapN D i, w k * (δ i k) ^ 2) ≤
      (∑ i : V, w i * ∑ k ∈ gapN D i, w k * (3 * (x i) ^ 2 - 2 * (x i) ^ 3)) +
      (∑ i : V, w i * ∑ k ∈ gapN D i, w k * (y i k * y k i - (y k i) ^ 2 - y i k * (y k i) ^ 2)) := by
    have hsum_pair :
        (∑ i : V, w i * ∑ k ∈ gapN D i, w k * (-(85 / 8 : ℝ) * (1 / 2 : ℝ) * ((δ i k) ^ 2 + (δ k i) ^ 2))) ≤
        ∑ i : V, w i * ∑ k ∈ gapN D i, w k *
          ((1 / 2 : ℝ) * (3 * (x i) ^ 2 - 2 * (x i) ^ 3 + (3 * (x k) ^ 2 - 2 * (x k) ^ 3)) +
           (1 / 2 : ℝ) * ((y i k * y k i - (y k i) ^ 2 - y i k * (y k i) ^ 2) +
                          (y k i * y i k - (y i k) ^ 2 - y k i * (y i k) ^ 2)) +
           (x i * δ i k + x k * δ k i)) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hpair_ge i k) (C.hw_pos k).le) (C.hw_pos i).le
    have hL : (∑ i : V, w i * ∑ k ∈ gapN D i, w k * (-(85 / 8 : ℝ) * (1 / 2 : ℝ) * ((δ i k) ^ 2 + (δ k i) ^ 2))) =
        -(85 / 8 : ℝ) * (∑ i : V, w i * ∑ k ∈ gapN D i, w k * (δ i k) ^ 2) := by
      have hsymδ := gapN_sum_sym D w (fun i k => (δ i k) ^ 2)
      have h1 : ∀ i : V, w i * ∑ k ∈ gapN D i, w k * (-(85 / 8 : ℝ) * (1 / 2 : ℝ) * ((δ i k) ^ 2 + (δ k i) ^ 2)) =
          (-(85 / 8 : ℝ) * (1 / 2 : ℝ)) * (w i * ∑ k ∈ gapN D i, w k * (δ i k) ^ 2) +
          (-(85 / 8 : ℝ) * (1 / 2 : ℝ)) * (w i * ∑ k ∈ gapN D i, w k * (δ k i) ^ 2) := fun i => by
        have hpt : ∀ k : V, w k * (-(85 / 8 : ℝ) * (1 / 2 : ℝ) * ((δ i k) ^ 2 + (δ k i) ^ 2)) =
            (-(85 / 8 : ℝ) * (1 / 2 : ℝ)) * (w k * (δ i k) ^ 2) +
            (-(85 / 8 : ℝ) * (1 / 2 : ℝ)) * (w k * (δ k i) ^ 2) := fun _ => by ring
        simp_rw [hpt, sum_add_distrib, ← mul_sum]; ring
      simp_rw [h1, sum_add_distrib, ← mul_sum, hsymδ]; ring
    have hR : (∑ i : V, w i * ∑ k ∈ gapN D i, w k *
        ((1 / 2 : ℝ) * (3 * (x i) ^ 2 - 2 * (x i) ^ 3 + (3 * (x k) ^ 2 - 2 * (x k) ^ 3)) +
         (1 / 2 : ℝ) * ((y i k * y k i - (y k i) ^ 2 - y i k * (y k i) ^ 2) +
                        (y k i * y i k - (y i k) ^ 2 - y k i * (y i k) ^ 2)) +
         (x i * δ i k + x k * δ k i))) =
        (∑ i : V, w i * ∑ k ∈ gapN D i, w k * (3 * (x i) ^ 2 - 2 * (x i) ^ 3)) +
        (∑ i : V, w i * ∑ k ∈ gapN D i, w k * (y i k * y k i - (y k i) ^ 2 - y i k * (y k i) ^ 2)) := by
      have hsym1 := gapN_sum_sym D w (fun i _ => 3 * (x i) ^ 2 - 2 * (x i) ^ 3)
      have hsym2 := gapN_sum_sym D w (fun i k => y i k * y k i - (y k i) ^ 2 - y i k * (y k i) ^ 2)
      have hsym3 := gapN_sum_sym D w (fun i k => x i * δ i k)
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
            (w k * (x i * δ i k)) + (w k * (x k * δ k i)) := fun _ => by ring
        simp only [hpt, sum_add_distrib, ← mul_sum]; ring
      simp only [h1, sum_add_distrib, ← mul_sum]; linarith
    linarith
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
  have h54 : (5 / 4 : ℝ) * (∑ v : V, w v) < ∑ j : V, w j * (1 + (1 - x j) ^ 2) := by
    rw [mul_sum]
    refine sum_lt_sum_of_nonempty univ_nonempty fun j _ => ?_
    have hlt : (1 / 4 : ℝ) < (1 - x j) ^ 2 := by nlinarith [hx_hi j]
    have hpos := C.hw_pos j; nlinarith
  have h1sq : (∑ j : V, w j * (1 + (1 - x j) ^ 2)) =
      (∑ v : V, w v) + ∑ j : V, w j * (1 - x j) ^ 2 := by
    simp_rw [mul_add, mul_one, sum_add_distrib]
  have hZ_eq := hZ_to_E (fun j => 3 * (x j) ^ 2 - 2 * (x j) ^ 3)
  have hRHS_split :
      (∑ j : V, w j * φ j * ((∑ i ∈ inN D j, w i * arcPeak D h i j) - ∑ k ∈ gapN D j, w k)) =
      (∑ j : V, w j * φ j * ∑ i ∈ inN D j, w i * arcPeak D h i j) -
      ∑ j : V, w j * φ j * ∑ k ∈ gapN D j, w k := by
    simp_rw [mul_sub, sum_sub_distrib]
  linarith

/-- **`3×` Sharper Theorem B (`(2 / 17) * W < S_within`):**
On every `ShiftCore D w`, `(2 / 17) * W < ∑_{(i,k)∈E} w_i w_k (Q_{ik} - q_i)^2`! -/
theorem shiftCore_within_row_spread_gt_two_seventeenths [Nonempty V] {D : V → V → Prop}
    [DecidableRel D] {w : V → ℝ} (C : ShiftCore D w) {h : V → V → ℝ}
    (hH : ∀ i, RowRates (fun S => ∑ y ∈ reachGap D i S, w y) w (outN D i) (h i)) :
    (2 / 17 : ℝ) * (∑ v : V, w v) <
      ∑ i : V, w i * ∑ k ∈ gapN D i, w k * (arcQuote D h i k - rowAvgQuote D w i) ^ 2 := by
  have hlb := shiftCore_phi_peak_lower_bound_sharp C hH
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

/-- **Direct Reduction of Full Literal `CH(3)` to `S_within ≤ (2 / 17) * W`:** -/
theorem literal_CH3_of_within_row_spread_le_two_seventeenths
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
          (2 / 17 : ℝ) * ∑ v : Fin m, w v) :
    ∀ (n r : ℕ) (G : CH.Digraph),
      0 < n → 0 < r → n ≤ 3 * r →
      CH.Loopless G n → CH.MinOutdegreeAtLeast G n r →
      CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  refine literal_CH3_of_peak_overflow fun m hm D _ w h g C hsc hprime hdef hH hfloor _ _ hK _ _ => ?_
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hle := hSpread m hm D w h g C hsc hprime hdef hH hfloor hK
  exact absurd (shiftCore_within_row_spread_gt_two_seventeenths C hH) (not_lt.mpr hle)

/-! ## Section 3: Sharp Diagonal `internal_energy_diag` & Low-Rate Non-Arc Energy Floor -/

/-- Internal out-load of vertex `i` inside `S` with weights `y`. -/
def subOutLoad (D : V → V → Prop) [DecidableRel D] (S : Finset V) (y : V → ℝ) (i : V) : ℝ :=
  ∑ j ∈ S, if D i j then y j else 0

omit [Fintype V] [DecidableEq V] in
private lemma subOutLoad_le {D : V → V → Prop} [DecidableRel D] {S : Finset V} {y : V → ℝ}
    (hnn : ∀ u ∈ S, 0 ≤ y u) (i : V) : subOutLoad D S y i ≤ ∑ j ∈ S, y j :=
  sum_le_sum fun j hj => by split_ifs <;> [exact le_rfl; exact hnn j hj]

omit [Fintype V] [DecidableEq V] in
private lemma subOutLoad_mono {D : V → V → Prop} [DecidableRel D] {S T : Finset V} {y : V → ℝ}
    (hnn : ∀ u ∈ S, 0 ≤ y u) (hTS : T ⊆ S) (i : V) :
    subOutLoad D T y i ≤ subOutLoad D S y i :=
  sum_le_sum_of_subset_of_nonneg hTS fun j hj _ => by split_ifs <;> [exact hnn j hj; exact le_rfl]

omit [Fintype V] in
private lemma removable_seymour {D : V → V → Prop} [DecidableRel D] {S : Finset V} {y : V → ℝ}
    (hf3 : IsQFree D 3) (hpos : ∀ i ∈ S, 0 < y i) (hne : S.Nonempty) :
    ∃ i ∈ S, y i + 2 * subOutLoad (revAdj D) S y i + subOutLoad D S y i ≤ ∑ j ∈ S, y j := by
  let R : S → S → Prop := fun i j => D j.val i.val
  let _ : DecidableRel R := fun i j => inferInstanceAs (Decidable (D j.val i.val))
  let _ : Nonempty S := hne.to_subtype
  have h3 : IsQFree R 3 := isQFree_subtype (isQFree_revAdj hf3) (· ∈ S)
  have h2 : IsQFree R 2 := fun k a b => h3 k a (by omega)
  let y' : S → ℝ := fun i => y i.val
  obtain ⟨v, hgood⟩ := exists_weighted_seymour_vertex h2 (w := y') (fun i => hpos i.val i.property)
  have hsub : secondOutN R v ⊆ gapN R v := by
    intro j hj
    obtain ⟨hne', hmiss, k, hk, hkj⟩ := mem_secondOutN.mp hj
    exact mem_gapN.mpr ⟨hne', hmiss, isQFree_no_tri h3 hk hkj⟩
  have hgap := hgood.trans (sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => (hpos j.val j.property).le)
  have hcov := four_way_sum h2 y' v
  have htrans (f : V → ℝ) : ∑ j : S, f j.val = ∑ j ∈ S, f j := by
    rw [← S.sum_attach f, attach_eq_univ]
  have hi : ∑ j ∈ outN R v, y' j = subOutLoad (revAdj D) S y v.val := by
    rw [outN, sum_filter]; exact htrans (fun j => if D j v.val then y j else 0)
  have ho : ∑ j ∈ inN R v, y' j = subOutLoad D S y v.val := by
    rw [inN, sum_filter]; exact htrans (fun j => if D v.val j then y j else 0)
  refine ⟨v.val, v.property, ?_⟩
  rw [← hi, ← ho, ← htrans y]
  change y' v + _ + _ ≤ ∑ j, y' j
  linarith only [hcov, hgap]

omit [Fintype V] in
private lemma erase_subEnergy {D : V → V → Prop} [DecidableRel D] {S : Finset V} {y : V → ℝ}
    (hf3 : IsQFree D 3) {i : V} (hi : i ∈ S) :
    (∑ j ∈ S, y j * subOutLoad D S y j) =
      y i * (subOutLoad D S y i + subOutLoad (revAdj D) S y i) +
      ∑ j ∈ S.erase i, y j * subOutLoad D (S.erase i) y j := by
  have hf2 : IsQFree D 2 := fun t ht hle => hf3 t ht (by omega)
  have hirr : ¬ D i i := isQFree_irrefl (by omega) hf2 i
  have hrow : ∀ j : V, subOutLoad D S y j =
      (if D j i then y i else 0) + subOutLoad D (S.erase i) y j := fun j =>
    (add_sum_erase S (fun u => if D j u then y u else 0) hi).symm
  have hcol : y i * subOutLoad (revAdj D) S y i =
      ∑ j ∈ S.erase i, y j * (if D j i then y i else 0) := by
    change y i * (∑ j ∈ S, if D j i then y j else 0) = _
    rw [← add_sum_erase S (fun j => if D j i then y j else 0) hi, ite_eq_right hirr, zero_add, mul_sum]
    exact sum_congr rfl fun j _ => by split_ifs <;> ring
  rw [← add_sum_erase S (fun j => y j * subOutLoad D S y j) hi, mul_add, hcol, add_assoc, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun j _ => by rw [hrow j, mul_add]

/-- **Sharp Diagonal `3`-Free Internal Energy Bound (`internal_energy_diag`):**
For EVERY `3`-free digraph `D`, EVERY `S : Finset V`, EVERY `y ≥ 0` on `S`, and EVERY uniform row cap
`0 ≤ B ≤ ∑_{u ∈ S} y u` with `∀ u ∈ S, subOutLoad D S y u ≤ B`:
`4 * (∑_{u ∈ S} y u * subOutLoad D S y u) + (∑_{u ∈ S} y u - B)^2 + ∑_{u ∈ S} (y u)^2 ≤ 2 * (∑_{u ∈ S} y u)^2`. -/
theorem internal_energy_diag {D : V → V → Prop} [DecidableRel D]
    (hf3 : IsQFree D 3) {S : Finset V} {y : V → ℝ} (hnn : ∀ u ∈ S, 0 ≤ y u)
    {B : ℝ} (hBlo : 0 ≤ B) (hBhi : B ≤ ∑ u ∈ S, y u)
    (hcap : ∀ u ∈ S, subOutLoad D S y u ≤ B) :
    4 * (∑ u ∈ S, y u * subOutLoad D S y u) + ((∑ u ∈ S, y u) - B) ^ 2 + (∑ u ∈ S, (y u) ^ 2) ≤
      2 * (∑ u ∈ S, y u) ^ 2 := by
  have hf2 : IsQFree D 2 := fun t ht hle => hf3 t ht (by omega)
  have hirr : ∀ v, ¬ D v v := isQFree_irrefl (by omega) hf2
  have hasym : ∀ u v, D u v → ¬ D v u := fun _ _ h => isQFree_asymm (le_refl 2) hf2 h
  induction S using Finset.strongInductionOn generalizing B with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp only [sum_empty] at hBhi; simp [le_antisymm hBhi hBlo]
    obtain ⟨i, hiS, hsel⟩ : ∃ i ∈ S, y i = 0 ∨
        y i + 2 * subOutLoad (revAdj D) S y i + subOutLoad D S y i ≤ ∑ u ∈ S, y u := by
      by_cases hpos : ∀ u ∈ S, 0 < y u
      · obtain ⟨i, hiS, hle⟩ := removable_seymour hf3 hpos hne
        exact ⟨i, hiS, Or.inr hle⟩
      · push Not at hpos
        obtain ⟨i, hiS, hle⟩ := hpos
        exact ⟨i, hiS, Or.inl (le_antisymm hle (hnn i hiS))⟩
    have hyi_nn : 0 ≤ y i := hnn i hiS
    rcases le_or_gt B ((∑ u ∈ S, y u) - y i) with hcase1 | hcase2
    · -- Case 1: B ≤ Y - y i — exact algebraic cancellation with IH!
      have hS_sub : S.erase i ⊂ S := erase_ssubset hiS
      have hsum_er : (∑ u ∈ S.erase i, y u) = (∑ u ∈ S, y u) - y i := by
        linarith only [add_sum_erase S y hiS]
      have hsq_er : (∑ u ∈ S.erase i, (y u) ^ 2) = (∑ u ∈ S, (y u) ^ 2) - (y i) ^ 2 := by
        linarith only [add_sum_erase S (fun u => (y u) ^ 2) hiS]
      have hrec := ih (S.erase i) hS_sub (fun u hu => hnn u (mem_of_mem_erase hu)) hBlo
        (by rw [hsum_er]; exact hcase1)
        (fun u hu => (subOutLoad_mono hnn (erase_subset i S) u).trans (hcap u (mem_of_mem_erase hu)))
      rw [hsum_er, hsq_er] at hrec
      rw [erase_subEnergy hf3 hiS]
      have hinc : 2 * y i * (subOutLoad D S y i + subOutLoad (revAdj D) S y i) ≤
          y i * ((∑ u ∈ S, y u) - y i + B) := by
        rcases hsel with h0 | hle
        · simp [h0]
        · have hrow := hcap i hiS
          rw [mul_comm 2 (y i), mul_assoc]
          exact mul_le_mul_of_nonneg_left (by linarith) hyi_nn
      have hid : ((∑ u ∈ S, y u) - B) ^ 2 - ((∑ u ∈ S, y u) - y i - B) ^ 2 + (y i) ^ 2 =
          2 * y i * ((∑ u ∈ S, y u) - B) := by ring
      have hid2 : 2 * ((∑ u ∈ S, y u) - y i) ^ 2 +
          2 * (y i * ((∑ u ∈ S, y u) - y i + B)) + 2 * y i * ((∑ u ∈ S, y u) - B) =
          2 * (∑ u ∈ S, y u) ^ 2 := by ring
      linarith
    · -- Case 2: Y - y i < B ≤ Y — pure 2-freeness directly closes without IH!
      have h2f : 2 * (∑ u ∈ S, y u * subOutLoad D S y u) + (∑ u ∈ S, (y u) ^ 2) ≤
          (∑ u ∈ S, y u) ^ 2 := by
        have hsq : (∑ u ∈ S, y u) ^ 2 = ∑ u ∈ S, ∑ v ∈ S, y u * y v := by
          rw [sq, sum_mul]; refine sum_congr rfl fun u _ => mul_sum ..
        have hE1 : (∑ u ∈ S, y u * subOutLoad D S y u) =
            ∑ u ∈ S, ∑ v ∈ S, if D u v then y u * y v else 0 := by
          refine sum_congr rfl fun u _ => by unfold subOutLoad; rw [mul_sum]; refine sum_congr rfl fun v _ => by split_ifs <;> ring
        have hE2 : (∑ u ∈ S, y u * subOutLoad D S y u) =
            ∑ u ∈ S, ∑ v ∈ S, if D v u then y u * y v else 0 := by
          rw [hE1, sum_comm]; refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => by split_ifs <;> ring
        have hdiag : (∑ u ∈ S, (y u) ^ 2) =
            ∑ u ∈ S, ∑ v ∈ S, if u = v then y u * y v else 0 := by
          refine sum_congr rfl fun u hu => by rw [sum_ite_eq S u (fun v => y u * y v), ite_eq_left hu, sq]
        have h2E : 2 * (∑ u ∈ S, y u * subOutLoad D S y u) =
            (∑ u ∈ S, ∑ v ∈ S, if D u v then y u * y v else 0) +
            (∑ u ∈ S, ∑ v ∈ S, if D v u then y u * y v else 0) := by linarith [hE1, hE2]
        rw [hsq, h2E, hdiag]
        conv_lhs => rw [← sum_add_distrib, ← sum_add_distrib]
        refine sum_le_sum fun u hu => ?_
        conv_lhs => rw [← sum_add_distrib, ← sum_add_distrib]
        refine sum_le_sum fun v hv => ?_
        have hp : 0 ≤ y u * y v := mul_nonneg (hnn u hu) (hnn v hv)
        by_cases huv : u = v
        · subst huv; simp [hirr u]
        · by_cases h1 : D u v
          · simp [huv, h1, hasym u v h1]
          · by_cases h2 : D v u
            · simp [huv, h1, h2]
            · simp [huv, h1, h2, hp]
      have hYB_le : ((∑ u ∈ S, y u) - B) ^ 2 ≤ (y i) ^ 2 := by
        have h1 : 0 ≤ (∑ u ∈ S, y u) - B := by linarith
        have h2 : (∑ u ∈ S, y u) - B ≤ y i := by linarith
        have := mul_le_mul h2 h2 h1 hyi_nn; linarith [sq ((∑ u ∈ S, y u) - B), sq (y i)]
      have hsq_single : (y i) ^ 2 ≤ ∑ u ∈ S, (y u) ^ 2 :=
        single_le_sum (fun u _ => sq_nonneg (y u)) hiS
      linarith

/-- **Genuine `3`-Free Non-Arc Energy Floor Inside EVERY Low-Rate Set `S₁ ⊆ O_i`:**
For EVERY `ShiftCore D w`, EVERY `i : V`, and EVERY nonempty `S₁ ⊆ outN D i` with deficit
`Δ := w(S₁) - w(reachGap D i S₁) ≥ 0`:
`(Δ + (w i + 1) / 3)^2 ≤ 2 * (∑_{j ∈ S₁} w_j * w(gapN D j ∩ S₁)) + ∑_{j ∈ S₁} w_j^2`! -/
theorem shiftCore_lowRate_nonArc_energy {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) (i : V) {S₁ : Finset V} (hS₁ne : S₁.Nonempty)
    (hS₁O : S₁ ⊆ outN D i)
    (hΔ : 0 ≤ (∑ j ∈ S₁, w j) - ∑ k ∈ reachGap D i S₁, w k) :
    (((∑ j ∈ S₁, w j) - ∑ k ∈ reachGap D i S₁, w k) + (w i + 1) / 3) ^ 2 ≤
      2 * (∑ j ∈ S₁, w j * ∑ k ∈ gapN D j ∩ S₁, w k) + ∑ j ∈ S₁, (w j) ^ 2 := by
  have hf2 : IsQFree D 2 := fun t ht hle => C.hf t ht (by omega)
  have hirr : ∀ v, ¬ D v v := isQFree_irrefl (by omega) hf2
  have hasym : ∀ u v, D u v → ¬ D v u := fun _ _ h => isQFree_asymm (le_refl 2) hf2 h
  set Δ : ℝ := (∑ j ∈ S₁, w j) - ∑ k ∈ reachGap D i S₁, w k
  set B : ℝ := (∑ j ∈ S₁, w j) - Δ - (w i + 1) / 3
  -- B ≥ 0 from shiftCore_coverage_floor + shiftCore_weight_ge_half!
  have hBlo : 0 ≤ B := by
    have ⟨j0, hj0⟩ := hS₁ne
    have hfl := shiftCore_coverage_floor C i hS₁ne hS₁O
    have hw_half : (1 / 2 : ℝ) ≤ w j0 := shiftCore_weight_ge_half C j0
    have hS₁_ge : (1 / 2 : ℝ) ≤ ∑ j ∈ S₁, w j :=
      le_trans hw_half (single_le_sum (fun j _ => (C.hw_pos j).le) hj0)
    simp only [B, Δ]; linarith
  have hBhi : B ≤ ∑ j ∈ S₁, w j := by
    have hwi := C.hw_pos i; simp only [B]; linarith
  -- Uniform in-load cap on S₁: subOutLoad (revAdj D) S₁ w j ≤ B for all j ∈ S₁!
  have hcap : ∀ j ∈ S₁, subOutLoad (revAdj D) S₁ w j ≤ B := fun j hjS => by
    have hid := shiftCore_subset_internal_outdeg_identity C i hS₁O hjS
    have hnn1 : 0 ≤ ∑ x ∈ (outN D i \ S₁) \ outN D j, w x := sum_nonneg fun x _ => (C.hw_pos x).le
    have hnn2 : 0 ≤ ∑ k ∈ reachGap D i S₁ \ reachGap D i {j}, w k := sum_nonneg fun k _ => (C.hw_pos k).le
    have hwj_half : (1 / 2 : ℝ) ≤ w j := shiftCore_weight_ge_half C j
    -- w j + w(O_j ∩ S₁) + w(I_j ∩ S₁) ≤ w(S₁) by 2-freeness!
    have h2f_j : w j + (∑ x ∈ outN D j ∩ S₁, w x) + subOutLoad (revAdj D) S₁ w j ≤ ∑ x ∈ S₁, w x := by
      have h1 : (∑ x ∈ outN D j ∩ S₁, w x) = ∑ x ∈ S₁, if D j x then w x else 0 := by
        rw [← sum_filter]; congr 1; ext x; simp [outN, mem_inter, mem_filter, and_comm]
      have h2 : w j = ∑ x ∈ S₁, if x = j then w x else 0 := by
        rw [sum_ite_eq' S₁ j w, ite_eq_left hjS]
      rw [h2, h1]; unfold subOutLoad revAdj
      conv_lhs => rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun x _ => ?_
      have hwx := (C.hw_pos x).le
      by_cases hxj : x = j
      · subst hxj; simp [hirr x]
      · by_cases hdjx : D j x
        · simp [hxj, hdjx, hasym j x hdjx]
        · by_cases hdxj : D x j
          · simp [hxj, hdjx, hdxj]
          · simp [hxj, hdjx, hdxj, hwx]
    simp only [B, Δ]; linarith
  -- Apply internal_energy_diag to revAdj D on S₁!
  have hIE := internal_energy_diag (isQFree_revAdj C.hf) (S := S₁) (y := w)
    (fun u _ => (C.hw_pos u).le) hBlo hBhi hcap
  -- Exact 2-free identity: (∑_{S₁} w)^2 = 2 * A_ord + E_ord + ∑_{S₁} w^2!
  have hpart : (∑ j ∈ S₁, w j) ^ 2 =
      2 * (∑ j ∈ S₁, w j * subOutLoad (revAdj D) S₁ w j) +
      (∑ j ∈ S₁, w j * ∑ k ∈ gapN D j ∩ S₁, w k) +
      ∑ j ∈ S₁, (w j) ^ 2 := by
    have hsq : (∑ j ∈ S₁, w j) ^ 2 = ∑ j ∈ S₁, ∑ k ∈ S₁, w j * w k := by
      rw [sq, sum_mul]; refine sum_congr rfl fun j _ => mul_sum ..
    have hA1 : (∑ j ∈ S₁, w j * subOutLoad (revAdj D) S₁ w j) =
        ∑ j ∈ S₁, ∑ k ∈ S₁, if D k j then w j * w k else 0 := by
      refine sum_congr rfl fun j _ => ?_
      unfold subOutLoad; rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      by_cases hdkj : D k j <;> simp [revAdj, hdkj]
    have hA2 : (∑ j ∈ S₁, w j * subOutLoad (revAdj D) S₁ w j) =
        ∑ j ∈ S₁, ∑ k ∈ S₁, if D j k then w j * w k else 0 := by
      rw [hA1, sum_comm]; refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => by split_ifs <;> ring
    have hE : (∑ j ∈ S₁, w j * ∑ k ∈ gapN D j ∩ S₁, w k) =
        ∑ j ∈ S₁, ∑ k ∈ S₁, if k ∈ gapN D j then w j * w k else 0 := by
      refine sum_congr rfl fun j _ => by
        rw [mul_sum, ← sum_filter]; congr 1; ext k; simp [mem_inter, mem_filter, and_comm]
    have hD : (∑ j ∈ S₁, (w j) ^ 2) = ∑ j ∈ S₁, ∑ k ∈ S₁, if j = k then w j * w k else 0 := by
      refine sum_congr rfl fun j hj => by rw [sum_ite_eq S₁ j (fun k => w j * w k), ite_eq_left hj, sq]
    have h2A : 2 * (∑ j ∈ S₁, w j * subOutLoad (revAdj D) S₁ w j) =
        (∑ j ∈ S₁, ∑ k ∈ S₁, if D k j then w j * w k else 0) +
        (∑ j ∈ S₁, ∑ k ∈ S₁, if D j k then w j * w k else 0) := by linarith [hA1, hA2]
    rw [hsq, h2A, hE, hD]
    conv_rhs => rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    conv_rhs => rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    by_cases hjk : j = k
    · subst hjk; have hng : j ∉ gapN D j := fun hg => (mem_gapN.mp hg).1 rfl
      simp [hirr j, hng]
    · by_cases h1 : D k j
      · have hng : k ∉ gapN D j := fun hg => (mem_gapN.mp hg).2.2 h1
        simp [hjk, h1, hasym k j h1, hng]
      · by_cases h2 : D j k
        · have hng : k ∉ gapN D j := fun hg => (mem_gapN.mp hg).2.1 h2
          simp [hjk, h1, h2, hng]
        · have hg : k ∈ gapN D j := mem_gapN.mpr ⟨Ne.symm hjk, h2, h1⟩
          simp [hjk, h1, h2, hg]
  have hYB : (∑ j ∈ S₁, w j) - B = Δ + (w i + 1) / 3 := by simp only [B]; ring
  rw [hYB] at hIE
  linarith

/-! ## Section 4: Hall-Gini + Non-Arc Energy Bound & Level-Set `C.hsub` Reach -/

/-- **Hall-Gini + Non-Arc Energy Clumping Bound (`shiftCore_hall_gini_nonArc_bound`):**
Coupling `W2` (`threeFree_outN_split`) directly with `RowRates` on EVERY row `i` of EVERY
`ShiftCore D w` yields:
`∑_{h_{ij'} < h_{ij}} w_j w_{j'} (h_{ij} - h_{ij'}) + w(O_i)(w(O_i) - w(Z_i)) + e_E(O_i) + (2/3) w_i w(O_i) + (1/3) ∑_{O_i} w_j^2 ≤ ∑_{h_{ij} = h_{ij'}} w_j w_{j'} h_{ij}`! -/
theorem shiftCore_hall_gini_nonArc_bound {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) {h : V → V → ℝ}
    (hH : ∀ i, RowRates (fun S => ∑ y ∈ reachGap D i S, w y) w (outN D i) (h i)) (i : V) :
    (∑ j ∈ outN D i, ∑ j' ∈ outN D i, if h i j' < h i j then w j * w j' * (h i j - h i j') else 0) +
    (∑ j ∈ outN D i, w j) * ((∑ j ∈ outN D i, w j) - ∑ k ∈ gapN D i, w k) +
    (∑ j ∈ outN D i, w j * ∑ k ∈ gapN D j ∩ outN D i, w k) +
    (2 / 3 : ℝ) * w i * (∑ j ∈ outN D i, w j) +
    (1 / 3 : ℝ) * (∑ j ∈ outN D i, (w j) ^ 2) ≤
      ∑ j ∈ outN D i, ∑ j' ∈ outN D i, if h i j = h i j' then w j * w j' * h i j else 0 := by
  have hf2 : IsQFree D 2 := fun t ht hle => C.hf t ht (by omega)
  have hirr : ∀ v, ¬ D v v := isQFree_irrefl (by omega) hf2
  have hasym : ∀ u v, D u v → ¬ D v u := fun _ _ h => isQFree_asymm (le_refl 2) hf2 h
  -- Step 1: Exact 3-free identity for 2 * ∑_{j ∈ O_i} w_j w(B_i({j})):
  have h2path_eq :
      2 * (∑ j ∈ outN D i, w j * ∑ k ∈ reachGap D i {j}, w k) =
      (∑ j ∈ outN D i, w j) ^ 2 + (∑ j ∈ outN D i, w j * ∑ k ∈ gapN D j ∩ outN D i, w k) +
      (2 / 3 : ℝ) * w i * (∑ j ∈ outN D i, w j) + (1 / 3 : ℝ) * (∑ j ∈ outN D i, (w j) ^ 2) := by
    have hsplit : (∑ j ∈ outN D i, w j * ∑ x ∈ outN D j, w x) =
        (∑ j ∈ outN D i, w j * ∑ x ∈ outN D j ∩ outN D i, w x) +
        (∑ j ∈ outN D i, w j * ∑ k ∈ reachGap D i {j}, w k) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      rw [← mul_add]; congr 1
      have ⟨hd, hu⟩ := threeFree_outN_split C.hf (mem_outN.mp hj)
      rw [← sum_union hd, hu]
    have hsumO : (∑ j ∈ outN D i, w j * ∑ x ∈ outN D j, w x) =
        (∑ j ∈ outN D i, w j) ^ 2 + (1 / 3 : ℝ) * w i * (∑ j ∈ outN D i, w j) -
        (1 / 3 : ℝ) * (∑ j ∈ outN D i, (w j) ^ 2) := by
      have hpt : ∀ j : V, w j * ∑ x ∈ outN D j, w x =
          (∑ x ∈ outN D i, w x) * w j + (1 / 3 : ℝ) * w i * w j - (1 / 3 : ℝ) * (w j) ^ 2 := fun j => by
        have h1 : (∑ x ∈ outN D j, w x) = (∑ x ∈ outN D i, w x) + (w i - w j) / 3 := by
          linarith [C.heq i, C.heq j]
        rw [h1]; ring
      simp_rw [hpt, sum_sub_distrib, sum_add_distrib, ← mul_sum]; ring
    have hpart : (∑ j ∈ outN D i, w j) ^ 2 =
        2 * (∑ j ∈ outN D i, w j * ∑ x ∈ outN D j ∩ outN D i, w x) +
        (∑ j ∈ outN D i, w j * ∑ k ∈ gapN D j ∩ outN D i, w k) +
        ∑ j ∈ outN D i, (w j) ^ 2 := by
      have hsq : (∑ j ∈ outN D i, w j) ^ 2 = ∑ j ∈ outN D i, ∑ k ∈ outN D i, w j * w k := by
        rw [sq, sum_mul]; refine sum_congr rfl fun j _ => mul_sum ..
      have hA1 : (∑ j ∈ outN D i, w j * ∑ x ∈ outN D j ∩ outN D i, w x) =
          ∑ j ∈ outN D i, ∑ k ∈ outN D i, if D j k then w j * w k else 0 := by
        refine sum_congr rfl fun j _ => by
          rw [mul_sum, ← sum_filter]; congr 1; ext k; simp [outN, mem_inter, mem_filter, and_comm]
      have hA2 : (∑ j ∈ outN D i, w j * ∑ x ∈ outN D j ∩ outN D i, w x) =
          ∑ j ∈ outN D i, ∑ k ∈ outN D i, if D k j then w j * w k else 0 := by
        rw [hA1, sum_comm]; refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => by split_ifs <;> ring
      have hE : (∑ j ∈ outN D i, w j * ∑ k ∈ gapN D j ∩ outN D i, w k) =
          ∑ j ∈ outN D i, ∑ k ∈ outN D i, if k ∈ gapN D j then w j * w k else 0 := by
        refine sum_congr rfl fun j _ => by
          rw [mul_sum, ← sum_filter]; congr 1; ext k; simp [mem_inter, mem_filter, and_comm]
      have hD : (∑ j ∈ outN D i, (w j) ^ 2) = ∑ j ∈ outN D i, ∑ k ∈ outN D i, if j = k then w j * w k else 0 := by
        refine sum_congr rfl fun j hj => by rw [sum_ite_eq (outN D i) j (fun k => w j * w k), ite_eq_left hj, sq]
      have h2A : 2 * (∑ j ∈ outN D i, w j * ∑ x ∈ outN D j ∩ outN D i, w x) =
          (∑ j ∈ outN D i, ∑ k ∈ outN D i, if D j k then w j * w k else 0) +
          (∑ j ∈ outN D i, ∑ k ∈ outN D i, if D k j then w j * w k else 0) := by linarith [hA1, hA2]
      rw [hsq, h2A, hE, hD]
      conv_rhs => rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      conv_rhs => rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      by_cases hjk : j = k
      · subst hjk; have hng : j ∉ gapN D j := fun hg => (mem_gapN.mp hg).1 rfl
        simp [hirr j, hng]
      · by_cases h1 : D j k
        · have hng : k ∉ gapN D j := fun hg => (mem_gapN.mp hg).2.1 h1
          simp [hjk, h1, hasym j k h1, hng]
        · by_cases h2 : D k j
          · have hng : k ∉ gapN D j := fun hg => (mem_gapN.mp hg).2.2 h2
            simp [hjk, h1, h2, hng]
          · have hg : k ∈ gapN D j := mem_gapN.mpr ⟨Ne.symm hjk, h1, h2⟩
            simp [hjk, h1, h2, hg]
    linarith
  -- Step 2: Upper bound ∑_{j ∈ O_i} w_j w(B_i({j})) ≤ ∑_{j, j' ∈ O_i} w_j w_{j'} h_{ij'} 1_{h_{ij'} ≤ h_{ij}}!
  have h2path_le :
      (∑ j ∈ outN D i, w j * ∑ k ∈ reachGap D i {j}, w k) ≤
      ∑ j ∈ outN D i, ∑ j' ∈ outN D i, if h i j' ≤ h i j then w j * w j' * h i j' else 0 := by
    refine sum_le_sum fun j hj => ?_
    have hhj_pos : 0 < h i j := by linarith [shiftCore_rates_gt_two_thirds C i (hH i) hj]
    have hreach_le : (∑ k ∈ reachGap D i {j}, w k) ≤
        ∑ k ∈ gapN D i, w k * (if 1 / h i j ≤ arcQuote D h i k then (1 : ℝ) else 0) := by
      have hsub : reachGap D i {j} ⊆ (gapN D i).filter (fun k => 1 / h i j ≤ arcQuote D h i k) := by
        intro k hk
        obtain ⟨hkg, x, hx, hxk⟩ := mem_reachGap.mp hk
        rw [mem_singleton.mp hx] at hxk
        refine mem_filter.mpr ⟨hkg, ?_⟩
        unfold arcQuote
        have hmem : j ∈ outN D i ∩ inN D k := mem_inter.mpr ⟨hj, mem_inN.mpr hxk⟩
        have hne : (outN D i ∩ inN D k).Nonempty := ⟨j, hmem⟩
        rw [dite_eq_left hne]
        exact Finset.le_max' ((outN D i ∩ inN D k).image fun l => 1 / h i l) (1 / h i j)
          (mem_image.mpr ⟨j, hmem, rfl⟩)
      have hfilt : (∑ k ∈ (gapN D i).filter (fun k => 1 / h i j ≤ arcQuote D h i k), w k) =
          ∑ k ∈ gapN D i, w k * (if 1 / h i j ≤ arcQuote D h i k then (1 : ℝ) else 0) := by
        rw [sum_filter]; refine sum_congr rfl fun k _ => by split_ifs <;> ring
      rw [← hfilt]
      exact sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => (C.hw_pos k).le
    have hpush := rowRates_quote_pushforward C hH i (fun q => if 1 / h i j ≤ q then (1 : ℝ) else 0)
    have hrhs : w j * (∑ k ∈ gapN D i, w k * (if 1 / h i j ≤ arcQuote D h i k then (1 : ℝ) else 0)) =
        ∑ j' ∈ outN D i, if h i j' ≤ h i j then w j * w j' * h i j' else 0 := by
      rw [hpush, mul_sum]
      refine sum_congr rfl fun j' hj' => ?_
      have hhj'_pos : 0 < h i j' := by linarith [shiftCore_rates_gt_two_thirds C i (hH i) hj']
      have hiff : (1 / h i j ≤ 1 / h i j') ↔ (h i j' ≤ h i j) :=
        one_div_le_one_div hhj_pos hhj'_pos
      simp only [hiff]; split_ifs <;> ring
    rw [← hrhs]
    exact mul_le_mul_of_nonneg_left hreach_le (C.hw_pos j).le
  -- Step 3: Exact symmetrization of 2 * ∑_{h_{ij'} ≤ h_{ij}} w_j w_{j'} h_{ij'}!
  have hsym_eq :
      2 * (∑ j ∈ outN D i, ∑ j' ∈ outN D i, if h i j' ≤ h i j then w j * w j' * h i j' else 0) =
      (∑ j ∈ outN D i, w j) * (∑ k ∈ gapN D i, w k) +
      (∑ j ∈ outN D i, ∑ j' ∈ outN D i, if h i j = h i j' then w j * w j' * h i j else 0) -
      (∑ j ∈ outN D i, ∑ j' ∈ outN D i, if h i j' < h i j then w j * w j' * (h i j - h i j') else 0) := by
    have hfull : reachGap D i (outN D i) = gapN D i := by
      ext k; constructor
      · intro hk; exact (mem_reachGap.mp hk).1
      · intro hk
        refine mem_reachGap.mpr ⟨hk, ?_⟩
        rw [gapN_eq_secondOutN C.hB i] at hk
        obtain ⟨_, _, j, hij, hjk⟩ := mem_secondOutN.mp hk
        exact ⟨j, mem_outN.mpr hij, hjk⟩
    have hZ_sum : (∑ j ∈ outN D i, w j * h i j) = ∑ k ∈ gapN D i, w k := by
      have ht := (hH i).total; rw [hfull] at ht; exact ht
    have hprod : (∑ j ∈ outN D i, w j) * (∑ k ∈ gapN D i, w k) =
        ∑ j ∈ outN D i, ∑ j' ∈ outN D i, w j * w j' * h i j' := by
      rw [← hZ_sum, sum_mul]
      refine sum_congr rfl fun j _ => by rw [mul_sum]; refine sum_congr rfl fun j' _ => by ring
    have hprod2 : (∑ j ∈ outN D i, w j) * (∑ k ∈ gapN D i, w k) =
        ∑ j ∈ outN D i, ∑ j' ∈ outN D i, w j * w j' * h i j := by
      rw [hprod, sum_comm]; refine sum_congr rfl fun j _ => sum_congr rfl fun j' _ => by ring
    have hL1 : (∑ j ∈ outN D i, ∑ j' ∈ outN D i, if h i j' ≤ h i j then w j * w j' * h i j' else 0) =
        ∑ j ∈ outN D i, ∑ j' ∈ outN D i, if h i j ≤ h i j' then w j * w j' * h i j else 0 := by
      rw [sum_comm]; refine sum_congr rfl fun j _ => sum_congr rfl fun j' _ => by split_ifs <;> ring
    have hG1 : (∑ j ∈ outN D i, ∑ j' ∈ outN D i, if h i j' < h i j then w j * w j' * (h i j - h i j') else 0) =
        ∑ j ∈ outN D i, ∑ j' ∈ outN D i, if h i j < h i j' then w j * w j' * (h i j' - h i j) else 0 := by
      rw [sum_comm]; refine sum_congr rfl fun j _ => sum_congr rfl fun j' _ => by split_ifs <;> ring
    -- Exact pointwise identity: 2 * (L1 + L2) = (P1 + P2) + 2 * Eq - (G1 + G2)!
    have hpt_sym :
        (∑ j ∈ outN D i, ∑ j' ∈ outN D i,
          2 * ((if h i j' ≤ h i j then w j * w j' * h i j' else 0) +
               (if h i j ≤ h i j' then w j * w j' * h i j else 0))) =
        ∑ j ∈ outN D i, ∑ j' ∈ outN D i,
          (w j * w j' * h i j' + w j * w j' * h i j +
           2 * (if h i j = h i j' then w j * w j' * h i j else 0) -
           (if h i j' < h i j then w j * w j' * (h i j - h i j') else 0) -
           (if h i j < h i j' then w j * w j' * (h i j' - h i j) else 0)) := by
      refine sum_congr rfl fun j _ => sum_congr rfl fun j' _ => ?_
      rcases lt_trichotomy (h i j') (h i j) with hlt | heq | hgt
      · simp [hlt.le, hlt, hlt.not_ge, hlt.ne', hlt.asymm]; ring
      · simp [heq]; ring
      · simp [hgt.le, hgt, hgt.not_ge, hgt.ne, hgt.asymm]; ring
    simp only [mul_add, sum_add_distrib, sum_sub_distrib, ← mul_sum] at hpt_sym
    linarith
  linarith

/-- **Level-Set `C.hsub` Reach Bound (`shiftCore_levelSet_hsub_reach`):**
On every `ShiftCore D w`, for EVERY `i : V` and EVERY nonempty subset `S ⊆ outN D i` (in particular
any Hall level set `L_a`), there exists `j ∈ S` whose individual gap reach plus external `O_i`-arcs
satisfies `w(O_i) - (1 / 3) * w(S) + (1 / 3) * w i ≤ w(B_i({j})) + w(O_j ∩ (O_i \ S))`! -/
theorem shiftCore_levelSet_hsub_reach {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) (i : V) {S : Finset V} (hSne : S.Nonempty)
    (hSO : S ⊆ outN D i) :
    ∃ j ∈ S,
      (∑ x ∈ outN D i, w x) - (1 / 3 : ℝ) * (∑ x ∈ S, w x) + (1 / 3 : ℝ) * w i ≤
        (∑ k ∈ reachGap D i {j}, w k) + ∑ x ∈ outN D j ∩ (outN D i \ S), w x := by
  obtain ⟨j, hjS, hle⟩ := shiftCore_subset_hsub_sharpened C i hSne hSO
  have hOi_S : (∑ x ∈ outN D i, w x) = (∑ x ∈ S, w x) + ∑ x ∈ outN D i \ S, w x := by
    rw [add_comm, sum_sdiff hSO]
  have hSc_part : (∑ x ∈ outN D i \ S, w x) =
      (∑ x ∈ outN D j ∩ (outN D i \ S), w x) + ∑ x ∈ (outN D i \ S) \ outN D j, w x := by
    have hsub : outN D i \ S = (outN D j ∩ (outN D i \ S)) ∪ ((outN D i \ S) \ outN D j) := by
      ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
    have hd : Disjoint (outN D j ∩ (outN D i \ S)) ((outN D i \ S) \ outN D j) :=
      disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp h1).1
    conv_lhs => rw [hsub, sum_union hd]
  have hB_sub : reachGap D i {j} ⊆ reachGap D i S := by
    intro k hk; obtain ⟨hkg, x, hx, hxk⟩ := mem_reachGap.mp hk
    rw [mem_singleton.mp hx] at hxk; exact mem_reachGap.mpr ⟨hkg, j, hjS, hxk⟩
  have hB_part : (∑ k ∈ reachGap D i S, w k) =
      (∑ k ∈ reachGap D i {j}, w k) + ∑ k ∈ reachGap D i S \ reachGap D i {j}, w k := by
    rw [add_comm, sum_sdiff hB_sub]
  exact ⟨j, hjS, by linarith⟩

/-! ## Section 5: Upper-Level Weighted-Seymour Cut (`shiftCore_upper_level_seymour_cut`) -/

/-- **Upper-Level Weighted-Seymour Cut (`shiftCore_upper_level_seymour_cut`):**
On every `ShiftCore D w` and EVERY threshold `t : ℝ`, setting
`U_t := univ.filter (fun v => t < w(outN D v) - w(gapN D v))` and `L_t := univ \ U_t`,
whenever `U_t.Nonempty` there exists `v ∈ U_t` such that:
`w(outN D v) - w(gapN D v) ≤ w(outN D v ∩ L_t) - w(gapN D v ∩ L_t)` (hence `t < w(L_t)`!). -/
theorem shiftCore_upper_level_seymour_cut {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) (t : ℝ)
    (hUne : (univ.filter fun v : V => t < (∑ j ∈ outN D v, w j) - ∑ k ∈ gapN D v, w k).Nonempty) :
    ∃ v ∈ univ.filter (fun v : V => t < (∑ j ∈ outN D v, w j) - ∑ k ∈ gapN D v, w k),
      (∑ j ∈ outN D v, w j) - (∑ k ∈ gapN D v, w k) ≤
        (∑ j ∈ outN D v ∩ (univ \ univ.filter (fun u : V => t < (∑ j ∈ outN D u, w j) - ∑ k ∈ gapN D u, w k)), w j) -
        (∑ k ∈ gapN D v ∩ (univ \ univ.filter (fun u : V => t < (∑ j ∈ outN D u, w j) - ∑ k ∈ gapN D u, w k)), w k) := by
  let U : Finset V := univ.filter fun v : V => t < (∑ j ∈ outN D v, w j) - ∑ k ∈ gapN D v, w k
  let L : Finset V := univ \ U
  let R : U → U → Prop := fun a b => D a.val b.val
  let _ : DecidableRel R := fun a b => inferInstanceAs (Decidable (D a.val b.val))
  let _ : Nonempty U := hUne.to_subtype
  have h3 : IsQFree R 3 := isQFree_subtype C.hf (· ∈ U)
  have h2 : IsQFree R 2 := fun k a b => h3 k a (by omega)
  let wU : U → ℝ := fun a => w a.val
  obtain ⟨v, hv⟩ := exists_weighted_seymour_vertex h2 (w := wU) (fun a => C.hw_pos a.val)
  have hsub : secondOutN R v ⊆ gapN R v := by
    intro b hb
    obtain ⟨hne, hmiss, c, hvc, hcb⟩ := mem_secondOutN.mp hb
    exact mem_gapN.mpr ⟨hne, hmiss, isQFree_no_tri h3 hvc hcb⟩
  have hgap : (∑ b ∈ outN R v, wU b) ≤ ∑ b ∈ gapN R v, wU b :=
    hv.trans (sum_le_sum_of_subset_of_nonneg hsub fun b _ _ => (C.hw_pos b.val).le)
  have htrans (P : V → Prop) [DecidablePred P] :
      (∑ b : U, if P b.val then w b.val else 0) = ∑ x ∈ U, if P x then w x else 0 := by
    rw [← U.sum_attach (fun x => if P x then w x else 0), attach_eq_univ]
  have hO_U : (∑ b ∈ outN R v, wU b) = ∑ x ∈ outN D v.val ∩ U, w x := by
    rw [outN, sum_filter]
    change (∑ b : U, if D v.val b.val then w b.val else 0) = _
    rw [htrans (D v.val), ← sum_filter]
    congr 1; ext x; simp [outN, mem_inter, mem_filter, and_comm]
  have hZ_U : (∑ b ∈ gapN R v, wU b) = ∑ x ∈ gapN D v.val ∩ U, w x := by
    rw [gapN, sum_filter]
    have hpt : ∀ b : U, (if b ≠ v ∧ ¬ R v b ∧ ¬ R b v then wU b else 0) =
        if b.val ≠ v.val ∧ ¬ D v.val b.val ∧ ¬ D b.val v.val then w b.val else 0 := fun b => by
      simp only [R, wU, ne_eq, Subtype.ext_iff]
    rw [sum_congr rfl fun b _ => hpt b,
        htrans (fun x => x ≠ v.val ∧ ¬ D v.val x ∧ ¬ D x v.val), ← sum_filter]
    congr 1; ext x; simp [gapN, mem_inter, mem_filter, and_comm]
  have hsplit : ∀ A : Finset V, (∑ x ∈ A, w x) = (∑ x ∈ A ∩ U, w x) + ∑ x ∈ A ∩ L, w x := fun A => by
    have hu : A = (A ∩ U) ∪ (A ∩ L) := by
      ext x; simp only [L, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
    have hd : Disjoint (A ∩ U) (A ∩ L) :=
      disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
    conv_lhs => rw [hu, sum_union hd]
  have hO_sp := hsplit (outN D v.val)
  have hZ_sp := hsplit (gapN D v.val)
  rw [hO_U, hZ_U] at hgap
  exact ⟨v.val, v.property, by linarith⟩

/-- **Corollary:** For EVERY `t < 1`, `L_t := {u | w(O_u) - w(Z_u) ≤ t}` has total weight `> t`! -/
theorem shiftCore_lower_level_weight_gt [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) {t : ℝ} (ht : t < 1) :
    t < ∑ u ∈ univ \ univ.filter (fun u : V => t < (∑ j ∈ outN D u, w j) - ∑ k ∈ gapN D u, w k), w u := by
  have hUne : (univ.filter fun v : V => t < (∑ j ∈ outN D v, w j) - ∑ k ∈ gapN D v, w k).Nonempty := by
    by_contra hemp
    have hall : ∀ v : V, (∑ j ∈ outN D v, w j) - (∑ k ∈ gapN D v, w k) ≤ t := fun v => by
      by_contra hlt; push Not at hlt
      exact hemp ⟨v, mem_filter.mpr ⟨mem_univ v, hlt⟩⟩
    have hsum_le : (∑ v : V, w v * ((∑ j ∈ outN D v, w j) - ∑ k ∈ gapN D v, w k)) ≤ t * ∑ v : V, w v := by
      rw [mul_sum]
      refine sum_le_sum fun v _ => ?_
      have := mul_le_mul_of_nonneg_left (hall v) (C.hw_pos v).le; linarith
    have hqgap : (∑ v : V, w v * ((∑ j ∈ outN D v, w j) - ∑ k ∈ gapN D v, w k)) = ∑ v : V, w v := by
      simp_rw [mul_sub, sum_sub_distrib]; exact shiftCore_quadratic_gap C
    have hWpos : 0 < ∑ v : V, w v := sum_pos (fun v _ => C.hw_pos v) univ_nonempty
    nlinarith
  obtain ⟨v, hvU, hv_cut⟩ := shiftCore_upper_level_seymour_cut C t hUne
  have hvt : t < (∑ j ∈ outN D v, w j) - ∑ k ∈ gapN D v, w k := (mem_filter.mp hvU).2
  set L := univ \ univ.filter (fun u : V => t < (∑ j ∈ outN D u, w j) - ∑ k ∈ gapN D u, w k)
  have hOL : (∑ j ∈ outN D v ∩ L, w j) ≤ ∑ u ∈ L, w u :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right fun u _ _ => (C.hw_pos u).le
  have hZL : 0 ≤ ∑ k ∈ gapN D v ∩ L, w k := sum_nonneg fun k _ => (C.hw_pos k).le
  linarith

/-! ## Section 6: Exact `E₁`-Degree Balance Identity -/

/-- **Exact `E₁`-Degree Balance Identity (`shiftCore_E1_degree_balance`):**
For EVERY `ShiftCore D w`, EVERY `i : V`, and EVERY `E₁ ⊆ gapN D i` (`E₂ := gapN D i \ E₁`):
`2 * ∑_{k ∈ E₁} w_k w(O_i ∩ I_k) - ∑_{k ∈ E₁} w_k w(O_k ∩ I_i) + ∑_{k ∈ E₁} w_k w(Z_k ∩ O_i) + ∑_{k ∈ E₁} w_k w(I_k ∩ E₂) + ∑_{k ∈ E₁} w_k w(I_k ∩ I_i) = w(E₁) w(O_i) + ∑_{k ∈ E₁} w_k (w(I_k) - w(O_k)) + ∑_{k ∈ E₁} w_k w(O_k ∩ E₂)`. -/
theorem shiftCore_E1_degree_balance {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) (i : V) {E₁ : Finset V} (hE₁ : E₁ ⊆ gapN D i) :
    2 * (∑ k ∈ E₁, w k * ∑ j ∈ outN D i ∩ inN D k, w j) -
    (∑ k ∈ E₁, w k * ∑ u ∈ outN D k ∩ inN D i, w u) +
    (∑ k ∈ E₁, w k * ∑ j ∈ gapN D k ∩ outN D i, w j) +
    (∑ k ∈ E₁, w k * ∑ u ∈ inN D k ∩ (gapN D i \ E₁), w u) +
    (∑ k ∈ E₁, w k * ∑ u ∈ inN D k ∩ inN D i, w u) =
      (∑ k ∈ E₁, w k) * (∑ j ∈ outN D i, w j) +
      (∑ k ∈ E₁, w k * ((∑ u ∈ inN D k, w u) - ∑ u ∈ outN D k, w u)) +
      (∑ k ∈ E₁, w k * ∑ u ∈ outN D k ∩ (gapN D i \ E₁), w u) := by
  have hf2 : IsQFree D 2 := fun t ht hle => C.hf t ht (by omega)
  have hirr : ∀ v, ¬ D v v := isQFree_irrefl (by omega) hf2
  have hasym : ∀ u v, D u v → ¬ D v u := fun _ _ h => isQFree_asymm (le_refl 2) hf2 h
  set E₂ : Finset V := gapN D i \ E₁
  -- Partition of univ around i: univ = {i} ⊔ O_i ⊔ I_i ⊔ E₁ ⊔ E₂!
  -- For any k ∈ E₁ and any S ⊆ univ with i ∉ S: w(S) = w(S ∩ O_i) + w(S ∩ I_i) + w(S ∩ E₁) + w(S ∩ E₂)!
  have hpart_i : ∀ S : Finset V, i ∉ S →
      (∑ u ∈ S, w u) =
      (∑ u ∈ S ∩ outN D i, w u) + (∑ u ∈ S ∩ inN D i, w u) +
      (∑ u ∈ S ∩ E₁, w u) + (∑ u ∈ S ∩ E₂, w u) := fun S hiS => by
    have h1 : ∀ u ∈ S,
        w u = (if u ∈ outN D i then w u else 0) + (if u ∈ inN D i then w u else 0) +
              (if u ∈ E₁ then w u else 0) + (if u ∈ E₂ then w u else 0) := fun u huS => by
      have hui : u ≠ i := fun h => hiS (h ▸ huS)
      by_cases hiu : D i u
      · have hnotI : u ∉ inN D i := fun h => hasym i u hiu (mem_inN.mp h)
        have hnotZ : u ∉ gapN D i := fun h => (mem_gapN.mp h).2.1 hiu
        have hnotE1 : u ∉ E₁ := fun h => hnotZ (hE₁ h)
        have hnotE2 : u ∉ E₂ := fun h => hnotZ (mem_sdiff.mp h).1
        simp [mem_outN.mpr hiu, hnotI, hnotE1, hnotE2]
      · by_cases hui_arc : D u i
        · have hnotO : u ∉ outN D i := fun h => hiu (mem_outN.mp h)
          have hnotZ : u ∉ gapN D i := fun h => (mem_gapN.mp h).2.2 hui_arc
          have hnotE1 : u ∉ E₁ := fun h => hnotZ (hE₁ h)
          have hnotE2 : u ∉ E₂ := fun h => hnotZ (mem_sdiff.mp h).1
          simp [hnotO, mem_inN.mpr hui_arc, hnotE1, hnotE2]
        · have hnotO : u ∉ outN D i := fun h => hiu (mem_outN.mp h)
          have hnotI : u ∉ inN D i := fun h => hui_arc (mem_inN.mp h)
          have hZ : u ∈ gapN D i := mem_gapN.mpr ⟨hui, hiu, hui_arc⟩
          by_cases hE1u : u ∈ E₁
          · have hnotE2 : u ∉ E₂ := fun h => (mem_sdiff.mp h).2 hE1u
            simp [hnotO, hnotI, hE1u, hnotE2]
          · have hE2u : u ∈ E₂ := mem_sdiff.mpr ⟨hZ, hE1u⟩
            simp [hnotO, hnotI, hE1u, hE2u]
    have hfilt : ∀ T : Finset V, (∑ u ∈ S ∩ T, w u) = ∑ u ∈ S, if u ∈ T then w u else 0 := fun T => by
      rw [← sum_filter, filter_mem_eq_inter]
    rw [hfilt, hfilt, hfilt, hfilt, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl h1
  -- For any k ∈ E₁, partition O_i = (O_i ∩ I_k) ⊔ (O_i ∩ O_k) ⊔ (O_i ∩ Z_k):
  have hOi_part : ∀ k ∈ E₁,
      (∑ j ∈ outN D i, w j) =
      (∑ j ∈ outN D i ∩ inN D k, w j) + (∑ j ∈ outN D k ∩ outN D i, w j) +
      (∑ j ∈ gapN D k ∩ outN D i, w j) := fun k hkE1 => by
    have hkg := mem_gapN.mp (hE₁ hkE1)
    have h1 : ∀ j ∈ outN D i,
        w j = (if j ∈ inN D k then w j else 0) + (if j ∈ outN D k then w j else 0) +
              (if j ∈ gapN D k then w j else 0) := fun j hjO => by
      have hjk : j ≠ k := fun h => hkg.2.1 (h ▸ mem_outN.mp hjO)
      by_cases hdj : D j k
      · have hnotO : j ∉ outN D k := fun h => hasym j k hdj (mem_outN.mp h)
        have hnotZ : j ∉ gapN D k := fun h => (mem_gapN.mp h).2.2 hdj
        simp [mem_inN.mpr hdj, hnotO, hnotZ]
      · by_cases hkd : D k j
        · have hnotI : j ∉ inN D k := fun h => hdj (mem_inN.mp h)
          have hnotZ : j ∉ gapN D k := fun h => (mem_gapN.mp h).2.1 hkd
          simp [hnotI, mem_outN.mpr hkd, hnotZ]
        · have hnotI : j ∉ inN D k := fun h => hdj (mem_inN.mp h)
          have hnotO : j ∉ outN D k := fun h => hkd (mem_outN.mp h)
          have hZ : j ∈ gapN D k := mem_gapN.mpr ⟨hjk, hkd, hdj⟩
          simp [hnotI, hnotO, hZ]
    have hf1 : (∑ j ∈ outN D i ∩ inN D k, w j) = ∑ j ∈ outN D i, if j ∈ inN D k then w j else 0 := by
      rw [← sum_filter, filter_mem_eq_inter]
    have hf2' : (∑ j ∈ outN D k ∩ outN D i, w j) = ∑ j ∈ outN D i, if j ∈ outN D k then w j else 0 := by
      rw [← sum_filter]; congr 1; ext j; simp [mem_inter, mem_filter, and_comm]
    have hf3' : (∑ j ∈ gapN D k ∩ outN D i, w j) = ∑ j ∈ outN D i, if j ∈ gapN D k then w j else 0 := by
      rw [← sum_filter]; congr 1; ext j; simp [mem_inter, mem_filter, and_comm]
    rw [hf1, hf2', hf3', ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl h1
  -- Internal symmetry on E₁: ∑_{k ∈ E₁} w_k w(I_k ∩ E₁) = ∑_{k ∈ E₁} w_k w(O_k ∩ E₁)!
  have hE1_sym : (∑ k ∈ E₁, w k * ∑ u ∈ inN D k ∩ E₁, w u) =
      ∑ k ∈ E₁, w k * ∑ u ∈ outN D k ∩ E₁, w u := by
    have ha : ∀ k : V, w k * ∑ u ∈ inN D k ∩ E₁, w u = ∑ u ∈ E₁, if D u k then w k * w u else 0 := fun k => by
      rw [mul_sum, ← sum_filter]; congr 1; ext u; simp [inN, mem_inter, mem_filter, and_comm]
    have hb : ∀ k : V, w k * ∑ u ∈ outN D k ∩ E₁, w u = ∑ u ∈ E₁, if D k u then w k * w u else 0 := fun k => by
      rw [mul_sum, ← sum_filter]; congr 1; ext u; simp [outN, mem_inter, mem_filter, and_comm]
    simp_rw [ha, hb]; rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun u _ => by split_ifs <;> ring
  -- Combine row by row over k ∈ E₁!
  have hrow : ∀ k ∈ E₁,
      2 * (w k * ∑ j ∈ outN D i ∩ inN D k, w j) -
      (w k * ∑ u ∈ outN D k ∩ inN D i, w u) +
      (w k * ∑ j ∈ gapN D k ∩ outN D i, w j) +
      (w k * ∑ u ∈ inN D k ∩ E₂, w u) +
      (w k * ∑ u ∈ inN D k ∩ inN D i, w u) -
      (w k * (∑ j ∈ outN D i, w j) +
       w k * ((∑ u ∈ inN D k, w u) - ∑ u ∈ outN D k, w u) +
       w k * ∑ u ∈ outN D k ∩ E₂, w u) =
      (w k * ∑ u ∈ outN D k ∩ E₁, w u) - (w k * ∑ u ∈ inN D k ∩ E₁, w u) := fun k hkE1 => by
    have hkg := mem_gapN.mp (hE₁ hkE1)
    have hIk := hpart_i (inN D k) (fun hi => hkg.2.1 (mem_inN.mp hi))
    have hOk := hpart_i (outN D k) (fun hi => hkg.2.2 (mem_outN.mp hi))
    have hOi := hOi_part k hkE1
    have hcomm : inN D k ∩ outN D i = outN D i ∩ inN D k := inter_comm _ _
    rw [hcomm] at hIk
    rw [hIk, hOk, hOi]
    ring
  have hsum_row :
      (∑ k ∈ E₁,
        (2 * (w k * ∑ j ∈ outN D i ∩ inN D k, w j) -
         (w k * ∑ u ∈ outN D k ∩ inN D i, w u) +
         (w k * ∑ j ∈ gapN D k ∩ outN D i, w j) +
         (w k * ∑ u ∈ inN D k ∩ E₂, w u) +
         (w k * ∑ u ∈ inN D k ∩ inN D i, w u) -
         (w k * (∑ j ∈ outN D i, w j) +
          w k * ((∑ u ∈ inN D k, w u) - ∑ u ∈ outN D k, w u) +
          w k * ∑ u ∈ outN D k ∩ E₂, w u))) =
      (∑ k ∈ E₁, w k * ∑ u ∈ outN D k ∩ E₁, w u) - ∑ k ∈ E₁, w k * ∑ u ∈ inN D k ∩ E₁, w u := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl hrow
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul] at hsum_row
  linarith

end

/-! ## Section 7: Axiom Guards -/

/--
info: 'LeanCH.DirectCapstone.Q3RegimeBCore.shiftCore_low_rate_deficit_sum_gt_three_W' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftCore_low_rate_deficit_sum_gt_three_W

/--
info: 'LeanCH.DirectCapstone.Q3RegimeBCore.literal_CH3_of_low_rate_deficit_le_three_W' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms literal_CH3_of_low_rate_deficit_le_three_W

/--
info: 'LeanCH.DirectCapstone.Q3RegimeBCore.shiftCore_phi_peak_lower_bound_sharp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftCore_phi_peak_lower_bound_sharp

/--
info: 'LeanCH.DirectCapstone.Q3RegimeBCore.shiftCore_within_row_spread_gt_two_seventeenths' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftCore_within_row_spread_gt_two_seventeenths

/--
info: 'LeanCH.DirectCapstone.Q3RegimeBCore.literal_CH3_of_within_row_spread_le_two_seventeenths' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms literal_CH3_of_within_row_spread_le_two_seventeenths

/--
info: 'LeanCH.DirectCapstone.Q3RegimeBCore.internal_energy_diag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms internal_energy_diag

/--
info: 'LeanCH.DirectCapstone.Q3RegimeBCore.shiftCore_lowRate_nonArc_energy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftCore_lowRate_nonArc_energy

/--
info: 'LeanCH.DirectCapstone.Q3RegimeBCore.shiftCore_hall_gini_nonArc_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftCore_hall_gini_nonArc_bound

/--
info: 'LeanCH.DirectCapstone.Q3RegimeBCore.shiftCore_levelSet_hsub_reach' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftCore_levelSet_hsub_reach

/--
info: 'LeanCH.DirectCapstone.Q3RegimeBCore.shiftCore_upper_level_seymour_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftCore_upper_level_seymour_cut

/--
info: 'LeanCH.DirectCapstone.Q3RegimeBCore.shiftCore_lower_level_weight_gt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftCore_lower_level_weight_gt

/--
info: 'LeanCH.DirectCapstone.Q3RegimeBCore.shiftCore_E1_degree_balance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftCore_E1_degree_balance

end LeanCH.DirectCapstone.Q3RegimeBCore
