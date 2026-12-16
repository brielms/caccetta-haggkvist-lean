import checkpoints.direct_capstone.DirectCH.Q3PeakKirchhoff

/-! # Genuine `3`-Free Structural Laws Beyond `REC` on `ShiftCore` (`W1` + `W2` + `W3`)

After the explicit `n = 399, r = 133` Cayley digraph `D_{ℤ/7ℤ × ℤ/57ℤ}` showed that purely
`2`-free + `ShortReturnComplete` + `d ≡ +1` + `h > 2/3` + `REC` cannot force `PeakOverflow`,
this module formalizes the core **genuine `3`-free** laws on every `ShiftCore D w` that
`D_{ℤ/7ℤ × ℤ/57ℤ}` violates (each with `0` `sorry` and exact `[propext, Classical.choice, Quot.sound]`):

1. **Exact `RowRates` Variance Identity & Floor (`W1`):**
   - `shiftCore_rate_variance_identity`:
     `∑_{i→j} w_i w_j (1 - h_{ij})^2 / h_{ij} = 2 W + (w(E) - ∑_{(i,k)∈E} w_i w_k Q_{ik} Q_{ki}) + (1/2) ∑_{(i,k)∈E} w_i w_k (Q_{ik} + Q_{ki} - 2)^2`,
   - `shiftCore_rate_variance_ge_two_W`: `2 * W ≤ ∑_{i→j} w_i w_j (1 - h_{ij})^2 / h_{ij}`,
   - `shiftCore_low_rate_deficit_sum_gt_two_W`: `2 * W < ∑_{i→j} w_i w_j max 0 (1 - h_{ij})`,
     hence `∃ i, 2 < ∑_{j ∈ O_i} w_j max 0 (1 - h_{ij})`.
2. **Exact `3`-Free Arc-Neighborhood Split, Lower-Level Out-Degree Identity, & `2`-Path Budget (`W2`):**
   - `threeFree_outN_split`: on every arc `i → j`, `outN D j` is the disjoint union
     `(outN D j ∩ outN D i) ∪ reachGap D i {j}` (zero arcs from `O_i` into `I_i`!),
   - `shiftCore_subset_internal_outdeg_identity`: for every `S ⊆ outN D i` and `j ∈ S`,
     `w(O_j ∩ S) = (w(S) - w(reachGap D i S)) + w((O_i \ S) \ O_j) + w(reachGap D i S \ reachGap D i {j}) + (w i - w j) / 3`,
   - `shiftCore_subset_hsub_sharpened`: via `C.hsub` on nonempty `S ⊆ outN D i`,
     `∃ l ∈ S, 3 * (w(S) - w(reachGap D i S)) + 3 * w((O_i \ S) \ O_l) + 3 * w(reachGap D i S \ reachGap D i {l}) + w i ≤ w(S)`,
   - `shiftCore_exists_large_arc_reach`: `∀ i, ∃ j ∈ O_i, 2 * w(O_i) + w i ≤ 3 * w(reachGap D i {j})`,
   - `shiftCore_twoPath_budget`: `∀ i, ((W + 1) / 3) * w(O_i) - (1 / 2) * w(O_i)^2 + (1 / 6) * ∑_{j ∈ O_i} w_j^2 ≤ ∑_{j ∈ O_i} w_j * w(reachGap D i {j})`.
3. **Opposite-`4`-Cycle Orthogonality & `C.hsub` Global Return/Weight Bounds (`W3`):**
   - `opposite_four_cycle_gap`: every directed `4`-cycle `i → j → k → l → i` forces `l ∈ gapN D j`,
   - `shiftCore_exists_large_gap_return`: `∀ i, ∃ k ∈ gapN D i, w(inN D i) + w i + 1 ≤ 3 * w(outN D k ∩ inN D i)`
     (applying `C.hsub` to `O_i ∪ Z_i` and ruling out `O_i` via `3`-freeness),
   - `shiftCore_weight_ge_half`: `∀ x, (1 / 2 : ℝ) ≤ w x`.
4. **Master Full Literal `CH(3)` Reductions:**
   - `literal_CH3_of_rate_variance_lt_two_W` & `literal_CH3_of_low_rate_deficit_le_two_W`.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone.Q3ThreeFreeCore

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

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Section 1: Exact `RowRates` Variance Identity & Low-Rate Deficit Floor (`W1`) -/

/-- **Exact `RowRates` Variance Identity (`W1`):**
On every `ShiftCore D w` with `RowRates` `h`:
`∑_{i→j} w_i w_j (1 - h_{ij})^2 / h_{ij} = 2 W + (w(E) - ∑_{(i,k)∈E} w_i w_k Q_{ik} Q_{ki}) + (1/2) ∑_{(i,k)∈E} w_i w_k (Q_{ik} + Q_{ki} - 2)^2`. -/
theorem shiftCore_rate_variance_identity {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) {h : V → V → ℝ}
    (hH : ∀ i, RowRates (fun S => ∑ y ∈ reachGap D i S, w y) w (outN D i) (h i)) :
    (∑ i : V, w i * ∑ j ∈ outN D i, w j * ((1 - h i j) ^ 2 / h i j)) =
      2 * (∑ v : V, w v) +
      ((∑ i : V, w i * ∑ k ∈ gapN D i, w k) -
        ∑ i : V, w i * ∑ k ∈ gapN D i, w k * arcQuote D h i k * arcQuote D h k i) +
      (1 / 2 : ℝ) * ∑ i : V, w i * ∑ k ∈ gapN D i, w k *
        (arcQuote D h i k + arcQuote D h k i - 2) ^ 2 := by
  have hf2 : IsQFree D 2 := fun t ht hle => C.hf t ht (by omega)
  -- Step 1: Pushforward with F(q) = (q - 1)^2 gives ∑_{i→j} w_i w_j (1 - h)^2 / h = ∑_{(i,k)∈E} w_i w_k (Q_{ik} - 1)^2.
  have hpush_sq : (∑ i : V, w i * ∑ j ∈ outN D i, w j * ((1 - h i j) ^ 2 / h i j)) =
      ∑ i : V, w i * ∑ k ∈ gapN D i, w k * (arcQuote D h i k - 1) ^ 2 := by
    refine sum_congr rfl fun i _ => congrArg (w i * ·) ?_
    have hp := (rowRates_quote_pushforward C hH i (fun q => (q - 1) ^ 2)).symm
    rw [← hp]
    refine sum_congr rfl fun j hj => ?_
    have hhpos : 0 < h i j := by linarith [shiftCore_rates_gt_two_thirds C i (hH i) hj]
    have hne : h i j ≠ 0 := hhpos.ne'
    field_simp [hne]
  -- Step 2: Symmetry of gapN gives ∑_{(i,k)∈E} w_i w_k f(k, i) = ∑_{(i,k)∈E} w_i w_k f(i, k).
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
  -- Step 3: Exact algebraic identity for (Q_ik + Q_ki - 2)^2:
  -- (1/2) (a + b - 2)^2 = (1/2) (a - 1)^2 + (1/2) (b - 1)^2 + (a - 1)(b - 1)
  --                     = (1/2) (a - 1)^2 + (1/2) (b - 1)^2 + a*b - a - b + 1.
  have hQ_sum : (∑ i : V, w i * ∑ k ∈ gapN D i, w k * arcQuote D h i k) =
      ∑ i : V, w i * ∑ j ∈ outN D i, w j := by
    refine sum_congr rfl fun i _ => congrArg (w i * ·) (rowRates_quote_sum_eq C hH i)
  have hQ_rev : (∑ i : V, w i * ∑ k ∈ gapN D i, w k * arcQuote D h k i) =
      ∑ i : V, w i * ∑ j ∈ outN D i, w j := by
    rw [hgap_sym (fun i k => arcQuote D h i k), hQ_sum]
  have hsq_rev : (∑ i : V, w i * ∑ k ∈ gapN D i, w k * (arcQuote D h k i - 1) ^ 2) =
      ∑ i : V, w i * ∑ k ∈ gapN D i, w k * (arcQuote D h i k - 1) ^ 2 :=
    hgap_sym (fun i k => (arcQuote D h i k - 1) ^ 2)
  have hAE : (∑ i : V, w i * ∑ j ∈ outN D i, w j) - (∑ i : V, w i * ∑ k ∈ gapN D i, w k) =
      ∑ v : V, w v := by
    have hbal : ∀ j : V, w j * (∑ k ∈ gapN D j, w k) =
        2 * (w j * ∑ k ∈ outN D j, w k) - w j * (∑ i ∈ inN D j, w i) - w j := fun j => by
      have h4 := four_way_sum hf2 w j
      have heqj := C.heq j
      have hZ : (∑ k ∈ gapN D j, w k) =
          2 * (∑ k ∈ outN D j, w k) - (∑ i ∈ inN D j, w i) - 1 := by linarith
      rw [hZ]; ring
    have hin_out : (∑ j : V, w j * ∑ i ∈ inN D j, w i) = ∑ i : V, w i * ∑ j ∈ outN D i, w j := by
      have ha : ∀ j : V, w j * ∑ i ∈ inN D j, w i = ∑ i : V, if D i j then w i * w j else 0 := fun j => by
        rw [mul_sum, inN, sum_filter]; refine sum_congr rfl fun i _ => by split_ifs <;> ring
      have hb : ∀ i : V, w i * ∑ j ∈ outN D i, w j = ∑ j : V, if D i j then w i * w j else 0 := fun i => by
        rw [mul_sum, outN, sum_filter]
      simp_rw [ha, hb]; rw [sum_comm]
    have hsumE : (∑ j : V, w j * ∑ k ∈ gapN D j, w k) =
        2 * (∑ j : V, w j * ∑ k ∈ outN D j, w k) - (∑ j : V, w j * ∑ i ∈ inN D j, w i) - ∑ j : V, w j := by
      simp_rw [hbal, sum_sub_distrib, ← mul_sum]
    linarith
  have hexpand : (1 / 2 : ℝ) * (∑ i : V, w i * ∑ k ∈ gapN D i, w k *
        (arcQuote D h i k + arcQuote D h k i - 2) ^ 2) =
      (1 / 2 : ℝ) * (∑ i : V, w i * ∑ k ∈ gapN D i, w k * (arcQuote D h i k - 1) ^ 2) +
      (1 / 2 : ℝ) * (∑ i : V, w i * ∑ k ∈ gapN D i, w k * (arcQuote D h k i - 1) ^ 2) +
      (∑ i : V, w i * ∑ k ∈ gapN D i, w k * arcQuote D h i k * arcQuote D h k i) -
      (∑ i : V, w i * ∑ k ∈ gapN D i, w k * arcQuote D h i k) -
      (∑ i : V, w i * ∑ k ∈ gapN D i, w k * arcQuote D h k i) +
      (∑ i : V, w i * ∑ k ∈ gapN D i, w k) := by
    have hpt : ∀ i k : V,
        (1 / 2 : ℝ) * (w i * (w k * (arcQuote D h i k + arcQuote D h k i - 2) ^ 2)) =
          (1 / 2 : ℝ) * (w i * (w k * (arcQuote D h i k - 1) ^ 2)) +
          (1 / 2 : ℝ) * (w i * (w k * (arcQuote D h k i - 1) ^ 2)) +
          w i * (w k * arcQuote D h i k * arcQuote D h k i) -
          w i * (w k * arcQuote D h i k) -
          w i * (w k * arcQuote D h k i) +
          w i * w k := fun i k => by ring
    simp_rw [mul_sum]
    have hinner : ∀ i : V,
        ∑ k ∈ gapN D i, (1 / 2 : ℝ) * (w i * (w k * (arcQuote D h i k + arcQuote D h k i - 2) ^ 2)) =
          (∑ k ∈ gapN D i, (1 / 2 : ℝ) * (w i * (w k * (arcQuote D h i k - 1) ^ 2))) +
          (∑ k ∈ gapN D i, (1 / 2 : ℝ) * (w i * (w k * (arcQuote D h k i - 1) ^ 2))) +
          (∑ k ∈ gapN D i, w i * (w k * arcQuote D h i k * arcQuote D h k i)) -
          (∑ k ∈ gapN D i, w i * (w k * arcQuote D h i k)) -
          (∑ k ∈ gapN D i, w i * (w k * arcQuote D h k i)) +
          (∑ k ∈ gapN D i, w i * w k) := fun i => by
      simp only [hpt, sum_add_distrib, sum_sub_distrib]
    simp only [hinner, sum_add_distrib, sum_sub_distrib]
  linarith

/-- **Unconditional `2 * W` Rate-Variance Floor (`W1`):**
On every `ShiftCore D w`, `2 * W ≤ ∑_{i→j} w_i w_j (1 - h_{ij})^2 / h_{ij}`! -/
theorem shiftCore_rate_variance_ge_two_W {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) {h : V → V → ℝ}
    (hH : ∀ i, RowRates (fun S => ∑ y ∈ reachGap D i S, w y) w (outN D i) (h i)) :
    2 * (∑ v : V, w v) ≤
      ∑ i : V, w i * ∑ j ∈ outN D i, w j * ((1 - h i j) ^ 2 / h i j) := by
  have hid := shiftCore_rate_variance_identity C hH
  have hprod := shiftCore_quote_product_le C hH
  have hsq_nn : 0 ≤ ∑ i : V, w i * ∑ k ∈ gapN D i, w k *
      (arcQuote D h i k + arcQuote D h k i - 2) ^ 2 :=
    sum_nonneg fun i _ => mul_nonneg (C.hw_pos i).le <|
      sum_nonneg fun k _ => mul_nonneg (C.hw_pos k).le (sq_nonneg _)
  linarith

/-- **Strict Low-Rate Deficit Floor (`∑_{i→j} w_i w_j max 0 (1 - h_{ij}) > 2 W`):**
Combining `shiftCore_rate_variance_ge_two_W` with `h i j > 2 / 3` forces
`2 * W < ∑_{i→j} w_i w_j max 0 (1 - h_{ij})` on every `ShiftCore D w` (hence `∃ i, 2 < Δ_i`)! -/
theorem shiftCore_low_rate_deficit_sum_gt_two_W [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) {h : V → V → ℝ}
    (hH : ∀ i, RowRates (fun S => ∑ y ∈ reachGap D i S, w y) w (outN D i) (h i)) :
    2 * (∑ v : V, w v) <
      ∑ i : V, w i * ∑ j ∈ outN D i, w j * max (0 : ℝ) (1 - h i j) := by
  have hf2 : IsQFree D 2 := fun t ht hle => C.hf t ht (by omega)
  have hvar := shiftCore_rate_variance_ge_two_W C hH
  -- Pointwise bound on every arc i → j (where h > 2/3):
  -- (1 - h)^2 / h ≤ (1/2) * max 0 (1 - h) + max 0 (h - 1), strictly whenever h ≠ 1!
  have hpt_le : ∀ i : V, ∀ j ∈ outN D i,
      (1 - h i j) ^ 2 / h i j ≤
        (1 / 2 : ℝ) * max (0 : ℝ) (1 - h i j) + max (0 : ℝ) (h i j - 1) := fun i j hj => by
    have hgt : (2 : ℝ) / 3 < h i j := shiftCore_rates_gt_two_thirds C i (hH i) hj
    have hpos : 0 < h i j := by linarith
    rw [div_le_iff₀ hpos]
    rcases le_total (h i j) 1 with hle | hge
    · rw [max_eq_right (sub_nonneg.mpr hle), max_eq_left (sub_nonpos.mpr hle), add_zero]
      nlinarith
    · rw [max_eq_left (sub_nonpos.mpr hge), max_eq_right (sub_nonneg.mpr hge), mul_zero, zero_add]
      nlinarith
  -- Moreover, since ∑_{i→j} w_i w_j (1 - h) = W > 0, at least one arc has h i j < 1, making the bound STRICT!
  have hAE : (∑ i : V, w i * ∑ j ∈ outN D i, w j * (1 - h i j)) = ∑ v : V, w v := by
    have hrow : ∀ i : V, ∑ j ∈ outN D i, w j * (1 - h i j) =
        (∑ j ∈ outN D i, w j) - ∑ k ∈ gapN D i, w k := fun i => by
      have htot := (hH i).total
      have hfull : reachGap D i (outN D i) = gapN D i := by
        ext k; constructor
        · intro hk; exact (mem_reachGap.mp hk).1
        · intro hk
          refine mem_reachGap.mpr ⟨hk, ?_⟩
          rw [gapN_eq_secondOutN C.hB i] at hk
          obtain ⟨_, _, j, hij, hjk⟩ := mem_secondOutN.mp hk
          exact ⟨j, mem_outN.mpr hij, hjk⟩
      rw [hfull] at htot
      simp_rw [mul_sub, mul_one, sum_sub_distrib, htot]
    simp_rw [hrow, mul_sub, sum_sub_distrib]
    have hbal : ∀ j : V, w j * (∑ k ∈ gapN D j, w k) =
        2 * (w j * ∑ k ∈ outN D j, w k) - w j * (∑ i ∈ inN D j, w i) - w j := fun j => by
      have h4 := four_way_sum hf2 w j
      have heqj := C.heq j
      have hZ : (∑ k ∈ gapN D j, w k) =
          2 * (∑ k ∈ outN D j, w k) - (∑ i ∈ inN D j, w i) - 1 := by linarith
      rw [hZ]; ring
    have hin_out : (∑ j : V, w j * ∑ i ∈ inN D j, w i) = ∑ i : V, w i * ∑ j ∈ outN D i, w j := by
      have ha : ∀ j : V, w j * ∑ i ∈ inN D j, w i = ∑ i : V, if D i j then w i * w j else 0 := fun j => by
        rw [mul_sum, inN, sum_filter]; refine sum_congr rfl fun i _ => by split_ifs <;> ring
      have hb : ∀ i : V, w i * ∑ j ∈ outN D i, w j = ∑ j : V, if D i j then w i * w j else 0 := fun i => by
        rw [mul_sum, outN, sum_filter]
      simp_rw [ha, hb]; rw [sum_comm]
    have hsumE : (∑ j : V, w j * ∑ k ∈ gapN D j, w k) =
        2 * (∑ j : V, w j * ∑ k ∈ outN D j, w k) - (∑ j : V, w j * ∑ i ∈ inN D j, w i) - ∑ j : V, w j := by
      simp_rw [hbal, sum_sub_distrib, ← mul_sum]
    linarith
  have hWpos : 0 < ∑ v : V, w v := sum_pos (fun v _ => C.hw_pos v) univ_nonempty
  have hex_lt1 : ∃ i : V, ∃ j ∈ outN D i, h i j < 1 := by
    by_contra hnone
    push Not at hnone
    have hle0 : (∑ i : V, w i * ∑ j ∈ outN D i, w j * (1 - h i j)) ≤ 0 :=
      sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (C.hw_pos i).le <|
        sum_nonpos fun j hj => mul_nonpos_of_nonneg_of_nonpos (C.hw_pos j).le (sub_nonpos.mpr (hnone i j hj))
    linarith
  obtain ⟨i0, j0, hj0, hlt0⟩ := hex_lt1
  have hstrict0 : (1 - h i0 j0) ^ 2 / h i0 j0 <
      (1 / 2 : ℝ) * max (0 : ℝ) (1 - h i0 j0) + max (0 : ℝ) (h i0 j0 - 1) := by
    have hgt : (2 : ℝ) / 3 < h i0 j0 := shiftCore_rates_gt_two_thirds C i0 (hH i0) hj0
    have hpos : 0 < h i0 j0 := by linarith
    rw [div_lt_iff₀ hpos, max_eq_right (sub_nonneg.mpr hlt0.le),
      max_eq_left (sub_nonpos.mpr hlt0.le), add_zero]
    nlinarith
  have hsum_lt : (∑ i : V, w i * ∑ j ∈ outN D i, w j * ((1 - h i j) ^ 2 / h i j)) <
      ∑ i : V, w i * ∑ j ∈ outN D i, w j *
        ((1 / 2 : ℝ) * max (0 : ℝ) (1 - h i j) + max (0 : ℝ) (h i j - 1)) := by
    refine sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left
      (sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hpt_le i j hj) (C.hw_pos j).le) (C.hw_pos i).le) ?_
    refine ⟨i0, mem_univ i0, mul_lt_mul_of_pos_left ?_ (C.hw_pos i0)⟩
    refine sum_lt_sum (fun j hj => mul_le_mul_of_nonneg_left (hpt_le i0 j hj) (C.hw_pos j).le)
      ⟨j0, hj0, mul_lt_mul_of_pos_left hstrict0 (C.hw_pos j0)⟩
  -- Split RHS using max 0 (1 - h) - max 0 (h - 1) = 1 - h:
  have hdiff_id : (∑ i : V, w i * ∑ j ∈ outN D i, w j * max (0 : ℝ) (1 - h i j)) -
      (∑ i : V, w i * ∑ j ∈ outN D i, w j * max (0 : ℝ) (h i j - 1)) =
      ∑ v : V, w v := by
    rw [← hAE, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sub]; congr 1
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_sub]; congr 1
    rcases le_total (h i j) 1 with hle | hge
    · rw [max_eq_right (sub_nonneg.mpr hle), max_eq_left (sub_nonpos.mpr hle)]; ring
    · rw [max_eq_left (sub_nonpos.mpr hge), max_eq_right (sub_nonneg.mpr hge)]; ring
  have hsplit_rhs : (∑ i : V, w i * ∑ j ∈ outN D i, w j *
        ((1 / 2 : ℝ) * max (0 : ℝ) (1 - h i j) + max (0 : ℝ) (h i j - 1))) =
      (1 / 2 : ℝ) * (∑ i : V, w i * ∑ j ∈ outN D i, w j * max (0 : ℝ) (1 - h i j)) +
      (∑ i : V, w i * ∑ j ∈ outN D i, w j * max (0 : ℝ) (h i j - 1)) := by
    have h1 : ∀ i : V, w i * ∑ j ∈ outN D i, w j *
        ((1 / 2 : ℝ) * max (0 : ℝ) (1 - h i j) + max (0 : ℝ) (h i j - 1)) =
        (1 / 2 : ℝ) * (w i * ∑ j ∈ outN D i, w j * max (0 : ℝ) (1 - h i j)) +
        (w i * ∑ j ∈ outN D i, w j * max (0 : ℝ) (h i j - 1)) := fun i => by
      have hin : ∑ j ∈ outN D i, w j * ((1 / 2 : ℝ) * max (0 : ℝ) (1 - h i j) + max (0 : ℝ) (h i j - 1)) =
          (1 / 2 : ℝ) * (∑ j ∈ outN D i, w j * max (0 : ℝ) (1 - h i j)) +
          (∑ j ∈ outN D i, w j * max (0 : ℝ) (h i j - 1)) := by
        have hpt2 : ∀ j : V, w j * ((1 / 2 : ℝ) * max (0 : ℝ) (1 - h i j) + max (0 : ℝ) (h i j - 1)) =
            (1 / 2 : ℝ) * (w j * max (0 : ℝ) (1 - h i j)) + w j * max (0 : ℝ) (h i j - 1) := fun _ => by ring
        simp_rw [hpt2, sum_add_distrib, ← mul_sum]
      rw [hin]; ring
    simp_rw [h1, sum_add_distrib, ← mul_sum]
  linarith

/-! ## Section 2: Exact `3`-Free Arc-Neighborhood Split, Lower-Level Identity & `2`-Path Budget (`W2`) -/

/-- **Exact `3`-Free Arc-Neighborhood Partition (`O_j = (O_j ∩ O_i) ⊔ B_i({j})`):**
In any `3`-free digraph, for every arc `i → j`, the out-neighborhood `outN D j` partitions
disjointly into `outN D j ∩ outN D i` and `reachGap D i {j}` (zero arcs into `inN D i` or `{i}`)! -/
theorem threeFree_outN_split {D : V → V → Prop} [DecidableRel D]
    (hf : IsQFree D 3) {i j : V} (hij : D i j) :
    Disjoint (outN D j ∩ outN D i) (reachGap D i {j}) ∧
      (outN D j ∩ outN D i) ∪ reachGap D i {j} = outN D j := by
  have hf2 : IsQFree D 2 := fun t ht hle => hf t ht (by omega)
  have hasym : ∀ u v, D u v → ¬ D v u := fun _ _ h => isQFree_asymm (le_refl 2) hf2 h
  have hnotri : ∀ u v x, D u v → D v x → ¬ D x u := fun _ _ _ => isQFree_no_tri hf
  constructor
  · refine disjoint_left.mpr fun k hk1 hk2 => ?_
    have hki : D i k := mem_outN.mp (mem_inter.mp hk1).2
    have hkg : k ∈ gapN D i := (mem_reachGap.mp hk2).1
    exact (mem_gapN.mp hkg).2.1 hki
  · ext k
    simp only [mem_union, mem_inter, mem_reachGap, mem_singleton, exists_eq_left]
    constructor
    · rintro (⟨hkj, _⟩ | ⟨_, hjk⟩)
      · exact hkj
      · exact mem_outN.mpr hjk
    · intro hkj
      have hjk : D j k := mem_outN.mp hkj
      by_cases hik : D i k
      · exact Or.inl ⟨hkj, mem_outN.mpr hik⟩
      · refine Or.inr ⟨mem_gapN.mpr ⟨?_, hik, ?_⟩, hjk⟩
        · intro hki; rw [hki] at hjk; exact hasym i j hij hjk
        · intro hki; exact hnotri i j k hij hjk hki

/-- **Exact `3`-Free Subset Internal Out-Degree Identity (`W2`):**
On every `ShiftCore D w`, for EVERY `i : V`, EVERY `S ⊆ outN D i`, and EVERY `j ∈ S`:
`w(O_j ∩ S) = (w(S) - w(reachGap D i S)) + w((O_i \ S) \ O_j) + w(reachGap D i S \ reachGap D i {j}) + (w i - w j) / 3`. -/
theorem shiftCore_subset_internal_outdeg_identity {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) (i : V) {S : Finset V} (hSO : S ⊆ outN D i)
    {j : V} (hjS : j ∈ S) :
    (∑ x ∈ outN D j ∩ S, w x) =
      ((∑ x ∈ S, w x) - ∑ k ∈ reachGap D i S, w k) +
      (∑ x ∈ (outN D i \ S) \ outN D j, w x) +
      (∑ k ∈ reachGap D i S \ reachGap D i {j}, w k) +
      (w i - w j) / 3 := by
  have hij : D i j := mem_outN.mp (hSO hjS)
  have ⟨hdisj, hunion⟩ := threeFree_outN_split C.hf hij
  have hO_split : (∑ x ∈ outN D j, w x) =
      (∑ x ∈ outN D j ∩ outN D i, w x) + ∑ k ∈ reachGap D i {j}, w k := by
    rw [← sum_union hdisj, hunion]
  have hOi_part : (∑ x ∈ outN D j ∩ outN D i, w x) =
      (∑ x ∈ outN D j ∩ S, w x) + ∑ x ∈ outN D j ∩ (outN D i \ S), w x := by
    have hsub : outN D j ∩ outN D i = (outN D j ∩ S) ∪ (outN D j ∩ (outN D i \ S)) := by
      ext x; simp only [mem_inter, mem_union, mem_sdiff]
      constructor
      · intro ⟨hxj, hxi⟩
        by_cases hxS : x ∈ S
        · exact Or.inl ⟨hxj, hxS⟩
        · exact Or.inr ⟨hxj, hxi, hxS⟩
      · rintro (⟨hxj, hxS⟩ | ⟨hxj, hxi, _⟩)
        · exact ⟨hxj, hSO hxS⟩
        · exact ⟨hxj, hxi⟩
    have hd : Disjoint (outN D j ∩ S) (outN D j ∩ (outN D i \ S)) :=
      disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
    conv_lhs => rw [hsub, sum_union hd]
  have hSc_part : (∑ x ∈ outN D i \ S, w x) =
      (∑ x ∈ outN D j ∩ (outN D i \ S), w x) + ∑ x ∈ (outN D i \ S) \ outN D j, w x := by
    have hsub : outN D i \ S = (outN D j ∩ (outN D i \ S)) ∪ ((outN D i \ S) \ outN D j) := by
      ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
    have hd : Disjoint (outN D j ∩ (outN D i \ S)) ((outN D i \ S) \ outN D j) :=
      disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp h1).1
    conv_lhs => rw [hsub, sum_union hd]
  have hOi_S : (∑ x ∈ outN D i, w x) = (∑ x ∈ S, w x) + ∑ x ∈ outN D i \ S, w x := by
    rw [add_comm, sum_sdiff hSO]
  have hB_sub : reachGap D i {j} ⊆ reachGap D i S := by
    intro k hk
    obtain ⟨hkg, x, hx, hxk⟩ := mem_reachGap.mp hk
    rw [mem_singleton.mp hx] at hxk
    exact mem_reachGap.mpr ⟨hkg, j, hjS, hxk⟩
  have hB_part : (∑ k ∈ reachGap D i S, w k) =
      (∑ k ∈ reachGap D i {j}, w k) + ∑ k ∈ reachGap D i S \ reachGap D i {j}, w k := by
    rw [add_comm, sum_sdiff hB_sub]
  have heq_diff : (∑ x ∈ outN D j, w x) = (∑ x ∈ outN D i, w x) + (w i - w j) / 3 := by
    linarith [C.heq i, C.heq j]
  linarith

/-- **Sharpened `C.hsub` Coverage Floor (`W2` + `C.hsub`):**
On every `ShiftCore D w`, for EVERY nonempty `S ⊆ outN D i`, there exists `l ∈ S` with
`3 * (w(S) - w(B_i(S))) + 3 * w((O_i \ S) \ O_l) + 3 * w(B_i(S) \ B_i({l})) + w i ≤ w(S)`. -/
theorem shiftCore_subset_hsub_sharpened {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) (i : V) {S : Finset V} (hSne : S.Nonempty)
    (hSO : S ⊆ outN D i) :
    ∃ l ∈ S,
      3 * ((∑ x ∈ S, w x) - ∑ k ∈ reachGap D i S, w k) +
      3 * (∑ x ∈ (outN D i \ S) \ outN D l, w x) +
      3 * (∑ k ∈ reachGap D i S \ reachGap D i {l}, w k) +
      w i ≤ ∑ x ∈ S, w x := by
  have hf2 : IsQFree D 2 := fun t ht hle => C.hf t ht (by omega)
  have hirr : ∀ v, ¬ D v v := isQFree_irrefl (by omega) hf2
  have hSlt : S ⊂ univ := ⟨subset_univ _, fun h => hirr i (mem_outN.mp (hSO (h (mem_univ i))))⟩
  obtain ⟨l, hlS, hl_le⟩ := C.hsub S hSne hSlt w (fun v _ => C.hw_pos v)
  have hid := shiftCore_subset_internal_outdeg_identity C i hSO hlS
  exact ⟨l, hlS, by linarith⟩

/-- **Single-Vertex `> 2/3` Gap-Reach Guarantee (`W2`):**
On every `ShiftCore D w` and every `i : V`, there exists a SINGLE out-neighbor `j ∈ outN D i`
whose individual gap reach satisfies `2 * w(outN D i) + w i ≤ 3 * w(reachGap D i {j})`!
(Massively violated on `D_{ℤ/7ℤ × ℤ/57ℤ}`, where max `|B_0({j})| = 57 < 88.67`.) -/
theorem shiftCore_exists_large_arc_reach {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) (i : V) :
    ∃ j ∈ outN D i, 2 * (∑ x ∈ outN D i, w x) + w i ≤ 3 * ∑ k ∈ reachGap D i {j}, w k := by
  have hOne : (outN D i).Nonempty := by
    by_contra hempty
    have heqi := C.heq i
    rw [not_nonempty_iff_eq_empty.mp hempty, sum_empty, mul_zero, add_zero] at heqi
    have hle : w i ≤ ∑ v : V, w v := single_le_sum (fun v _ => (C.hw_pos v).le) (mem_univ i)
    linarith
  obtain ⟨j, hjO, hj_le⟩ := shiftCore_subset_hsub_sharpened C i hOne Subset.rfl
  have hB_sub : reachGap D i {j} ⊆ reachGap D i (outN D i) := by
    intro k hk
    obtain ⟨hkg, x, hx, hxk⟩ := mem_reachGap.mp hk
    rw [mem_singleton.mp hx] at hxk
    exact mem_reachGap.mpr ⟨hkg, j, hjO, hxk⟩
  have hB_part : (∑ k ∈ reachGap D i (outN D i), w k) =
      (∑ k ∈ reachGap D i {j}, w k) + ∑ k ∈ reachGap D i (outN D i) \ reachGap D i {j}, w k := by
    rw [add_comm, sum_sdiff hB_sub]
  have hsdiff0 : (outN D i \ outN D i) \ outN D j = ∅ := by simp
  rw [hsdiff0, sum_empty, mul_zero, add_zero] at hj_le
  exact ⟨j, hjO, by linarith⟩

/-- **Exact `3`-Free `2`-Path Budget (`W2`):**
On every `ShiftCore D w` and every `i : V`:
`((W + 1) / 3) * w(O_i) - (1 / 2) * w(O_i)^2 + (1 / 6) * ∑_{j ∈ O_i} w_j^2 ≤ ∑_{j ∈ O_i} w_j * w(reachGap D i {j})`.
(Violated by a factor of `2.64×` on `D_{ℤ/7ℤ × ℤ/57ℤ}`: `3380` vs `8911`!) -/
theorem shiftCore_twoPath_budget {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) (i : V) :
    (((∑ v : V, w v) + 1) / 3) * (∑ j ∈ outN D i, w j) -
      (1 / 2 : ℝ) * (∑ j ∈ outN D i, w j) ^ 2 +
      (1 / 6 : ℝ) * (∑ j ∈ outN D i, (w j) ^ 2) ≤
      ∑ j ∈ outN D i, w j * ∑ k ∈ reachGap D i {j}, w k := by
  have hf2 : IsQFree D 2 := fun t ht hle => C.hf t ht (by omega)
  have hirr : ∀ v, ¬ D v v := isQFree_irrefl (by omega) hf2
  have hasym : ∀ u v, D u v → ¬ D v u := fun _ _ h => isQFree_asymm (le_refl 2) hf2 h
  -- Exact split on each j ∈ O_i: w(O_j) = w(O_j ∩ O_i) + w(reachGap D i {j})
  have hsplit : (∑ j ∈ outN D i, w j * ∑ x ∈ outN D j, w x) =
      (∑ j ∈ outN D i, w j * ∑ x ∈ outN D j ∩ outN D i, w x) +
      (∑ j ∈ outN D i, w j * ∑ k ∈ reachGap D i {j}, w k) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [← mul_add]
    congr 1
    have ⟨hdisj, hunion⟩ := threeFree_outN_split C.hf (mem_outN.mp hj)
    rw [← sum_union hdisj, hunion]
  -- Exact value of ∑_{j ∈ O_i} w_j w(O_j) from C.heq:
  have hsumO : (∑ j ∈ outN D i, w j * ∑ x ∈ outN D j, w x) =
      (((∑ v : V, w v) + 1) / 3) * (∑ j ∈ outN D i, w j) -
      (1 / 3 : ℝ) * (∑ j ∈ outN D i, (w j) ^ 2) := by
    have hpt : ∀ j : V, w j * ∑ x ∈ outN D j, w x =
        (((∑ v : V, w v) + 1) / 3) * w j - (1 / 3 : ℝ) * (w j) ^ 2 := fun j => by
      have h1 : ∑ x ∈ outN D j, w x = ((∑ v : V, w v) + 1 - w j) / 3 := by linarith [C.heq j]
      rw [h1]; ring
    simp_rw [hpt, sum_sub_distrib, ← mul_sum]
  -- 2-freeness inside O_i: 2 * ∑_{j ∈ O_i} w_j w(O_j ∩ O_i) ≤ w(O_i)^2 - ∑_{j ∈ O_i} w_j^2!
  have h2free : 2 * (∑ j ∈ outN D i, w j * ∑ x ∈ outN D j ∩ outN D i, w x) ≤
      (∑ j ∈ outN D i, w j) ^ 2 - ∑ j ∈ outN D i, (w j) ^ 2 := by
    have hsq : (∑ j ∈ outN D i, w j) ^ 2 =
        ∑ j ∈ outN D i, ∑ x ∈ outN D i, w j * w x := by
      rw [sq, sum_mul]; refine sum_congr rfl fun j _ => mul_sum ..
    have hint : (∑ j ∈ outN D i, w j * ∑ x ∈ outN D j ∩ outN D i, w x) =
        ∑ j ∈ outN D i, ∑ x ∈ outN D i, if D j x then w j * w x else 0 := by
      refine sum_congr rfl fun j _ => ?_
      have hfeq : outN D j ∩ outN D i = (outN D i).filter (D j) := by
        ext x; simp [mem_inter, mem_filter, mem_outN]; tauto
      rw [mul_sum, hfeq, sum_filter]
    have hswap : (∑ j ∈ outN D i, ∑ x ∈ outN D i, if D j x then w j * w x else 0) =
        ∑ j ∈ outN D i, ∑ x ∈ outN D i, if D x j then w j * w x else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => sum_congr rfl fun x _ => by split_ifs <;> ring
    have hdiag : (∑ j ∈ outN D i, (w j) ^ 2) =
        ∑ j ∈ outN D i, ∑ x ∈ outN D i, if j = x then w j * w x else 0 := by
      refine sum_congr rfl fun j hj => ?_
      rw [sum_ite_eq _ j (fun x => w j * w x), ite_eq_left hj, sq]
    rw [hsq, hint, two_mul]
    nth_rw 2 [hswap]
    rw [hdiag, ← sum_add_distrib]
    have hcombine : (∑ j ∈ outN D i, ((∑ x ∈ outN D i, if D j x then w j * w x else 0) +
        ∑ x ∈ outN D i, if D x j then w j * w x else 0)) +
        (∑ j ∈ outN D i, ∑ x ∈ outN D i, if j = x then w j * w x else 0) ≤
        ∑ j ∈ outN D i, ∑ x ∈ outN D i, w j * w x := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun x _ => ?_
      have hww : 0 ≤ w j * w x := mul_nonneg (C.hw_pos j).le (C.hw_pos x).le
      by_cases hjeq : j = x
      · subst hjeq; simp [hirr j]
      · by_cases hjx : D j x
        · simp [hjx, hasym j x hjx, hjeq]
        · by_cases hxj : D x j
          · simp [hjx, hxj, hjeq]
          · simp [hjx, hxj, hjeq, hww]
    linarith
  linarith

/-! ## Section 3: Opposite-`4`-Cycle Orthogonality & `C.hsub` Global Return/Weight Bounds (`W3`) -/

/-- **Opposite-`4`-Cycle Non-Arc Orthogonality (`W3`):**
In every `3`-free digraph, for every directed `4`-cycle `i → j → k → l → i`, the opposite
corners `j` and `l` are nonadjacent (`l ∈ gapN D j`)! -/
theorem opposite_four_cycle_gap {D : V → V → Prop} [DecidableRel D]
    (hf : IsQFree D 3) {i j k l : V} (hij : D i j) (hjk : D j k) (hkl : D k l) (hli : D l i) :
    l ∈ gapN D j := by
  have hf2 : IsQFree D 2 := fun t ht hle => hf t ht (by omega)
  have hasym : ∀ u v, D u v → ¬ D v u := fun _ _ h => isQFree_asymm (le_refl 2) hf2 h
  have hnotri : ∀ u v x, D u v → D v x → ¬ D x u := fun _ _ _ => isQFree_no_tri hf
  refine mem_gapN.mpr ⟨?_, ?_, ?_⟩
  · intro hlj; rw [hlj] at hkl; exact hasym j k hjk hkl
  · intro hjl; exact hnotri j l i hjl hli hij
  · intro hlj; exact hnotri l j k hlj hjk hkl

/-- **Large `2`-Step Return Bridge Guarantee (`W3` + `C.hsub` on `O_i ∪ Z_i`):**
On every `ShiftCore D w` and every `i : V`, there exists a gap `k ∈ gapN D i` whose `2`-step
return bridge `outN D k ∩ inN D i` satisfies `w(inN D i) + w i + 1 ≤ 3 * w(outN D k ∩ inN D i)`! -/
theorem shiftCore_exists_large_gap_return {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) (i : V) :
    ∃ k ∈ gapN D i,
      (∑ u ∈ inN D i, w u) + w i + 1 ≤ 3 * ∑ u ∈ outN D k ∩ inN D i, w u := by
  have hf2 : IsQFree D 2 := fun t ht hle => C.hf t ht (by omega)
  have hirr : ∀ v, ¬ D v v := isQFree_irrefl (by omega) hf2
  have hasym : ∀ u v, D u v → ¬ D v u := fun _ _ h => isQFree_asymm (le_refl 2) hf2 h
  have hnotri : ∀ u v x, D u v → D v x → ¬ D x u := fun _ _ _ => isQFree_no_tri C.hf
  let S : Finset V := outN D i ∪ gapN D i
  have hOne : (outN D i).Nonempty := by
    by_contra hempty
    have heqi := C.heq i
    rw [not_nonempty_iff_eq_empty.mp hempty, sum_empty, mul_zero, add_zero] at heqi
    have hle : w i ≤ ∑ v : V, w v := single_le_sum (fun v _ => (C.hw_pos v).le) (mem_univ i)
    linarith
  have hSne : S.Nonempty := hOne.mono subset_union_left
  have hi_notS : i ∉ S := by
    intro hiS
    rcases mem_union.mp hiS with hO | hZ
    · exact hirr i (mem_outN.mp hO)
    · exact (mem_gapN.mp hZ).1 rfl
  have hSlt : S ⊂ univ := ⟨subset_univ _, fun h => hi_notS (h (mem_univ i))⟩
  obtain ⟨k, hkS, hk_le⟩ := C.hsub S hSne hSlt w (fun v _ => C.hw_pos v)
  -- Sum over S = w(O_i) + w(Z_i) = W - w_i - w(I_i):
  have hdisj_OZ : Disjoint (outN D i) (gapN D i) :=
    disjoint_left.mpr fun x hO hZ => (mem_gapN.mp hZ).2.1 (mem_outN.mp hO)
  have hsumS : ∑ v ∈ S, w v = (∑ v ∈ outN D i, w v) + ∑ v ∈ gapN D i, w v :=
    sum_union hdisj_OZ
  have h4 := four_way_sum hf2 w i
  -- Out-neighbors of k split into (O_k ∩ S) and (O_k \ S), with O_k \ S ⊆ {i} ∪ inN D i:
  have hOk_split : (∑ v ∈ outN D k, w v) =
      (∑ v ∈ outN D k ∩ S, w v) + ∑ v ∈ outN D k \ S, w v := by
    have heq : outN D k \ (outN D k ∩ S) = outN D k \ S := by
      ext v; simp [mem_sdiff]
    rw [add_comm, ← heq, sum_sdiff inter_subset_left]
  have hcompl_sub : outN D k \ S ⊆ insert i (inN D i) := by
    intro v hv
    obtain ⟨hvk, hvnotS⟩ := mem_sdiff.mp hv
    by_cases hvi : v = i
    · exact mem_insert.mpr (Or.inl hvi)
    · refine mem_insert.mpr (Or.inr ?_)
      by_contra hvnotI
      have hvO : ¬ D i v := fun h => hvnotS (mem_union.mpr (Or.inl (mem_outN.mpr h)))
      have hvI : ¬ D v i := fun h => hvnotI (mem_inN.mpr h)
      exact hvnotS (mem_union.mpr (Or.inr (mem_gapN.mpr ⟨hvi, hvO, hvI⟩)))
  -- Rule out k ∈ outN D i using 2-freeness and 3-freeness!
  have hk_notO : k ∉ outN D i := by
    intro hkO
    have hik : D i k := mem_outN.mp hkO
    have hempty : outN D k \ S = ∅ := by
      ext v; simp only [notMem_empty, iff_false]
      intro hv
      have hkv : D k v := mem_outN.mp (mem_sdiff.mp hv).1
      rcases mem_insert.mp (hcompl_sub hv) with hvi | hvI
      · rw [hvi] at hkv; exact hasym i k hik hkv
      · exact hnotri i k v hik hkv (mem_inN.mp hvI)
    rw [hempty, sum_empty, add_zero] at hOk_split
    have hI_nn : 0 ≤ ∑ u ∈ inN D i, w u := sum_nonneg fun u _ => (C.hw_pos u).le
    linarith [C.heq k, C.hw_pos i]
  have hkZ : k ∈ gapN D i := by
    rcases mem_union.mp hkS with hO | hZ
    · exact absurd hO hk_notO
    · exact hZ
  -- Since k ∈ gapN D i, ¬ D k i, so outN D k \ S ⊆ outN D k ∩ inN D i!
  have hsub_ret : outN D k \ S ⊆ outN D k ∩ inN D i := by
    intro v hv
    refine mem_inter.mpr ⟨(mem_sdiff.mp hv).1, ?_⟩
    rcases mem_insert.mp (hcompl_sub hv) with rfl | hvI
    · exact absurd (mem_outN.mp (mem_sdiff.mp hv).1) (mem_gapN.mp hkZ).2.2
    · exact hvI
  have hle_ret : (∑ v ∈ outN D k \ S, w v) ≤ ∑ u ∈ outN D k ∩ inN D i, w u :=
    sum_le_sum_of_subset_of_nonneg hsub_ret (fun u _ _ => (C.hw_pos u).le)
  exact ⟨k, hkZ, by linarith [C.heq k]⟩

/-- **Unconditional Vertex Weight Floor (`1 / 2 ≤ w x` on Every `ShiftCore`):**
Applying `C.hsub` to `V \ {x}` immediately proves `1 / 2 ≤ w x` for every `x : V`! -/
theorem shiftCore_weight_ge_half {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) (x : V) :
    (1 / 2 : ℝ) ≤ w x := by
  have hf2 : IsQFree D 2 := fun t ht hle => C.hf t ht (by omega)
  have hirr : ∀ v, ¬ D v v := isQFree_irrefl (by omega) hf2
  have hOne : (outN D x).Nonempty := by
    by_contra hempty
    have heqx := C.heq x
    rw [not_nonempty_iff_eq_empty.mp hempty, sum_empty, mul_zero, add_zero] at heqx
    have hle : w x ≤ ∑ v : V, w v := single_le_sum (fun v _ => (C.hw_pos v).le) (mem_univ x)
    linarith
  obtain ⟨y, hyO⟩ := hOne
  have hyx : y ≠ x := fun h => by subst h; exact hirr y (mem_outN.mp hyO)
  let S : Finset V := univ.erase x
  have hSne : S.Nonempty := ⟨y, mem_erase.mpr ⟨hyx, mem_univ y⟩⟩
  have hSlt : S ⊂ univ := ⟨subset_univ _, fun h => (mem_erase.mp (h (mem_univ x))).1 rfl⟩
  obtain ⟨l, _, hl_le⟩ := C.hsub S hSne hSlt w (fun v _ => C.hw_pos v)
  have hsumS : ∑ v ∈ S, w v = (∑ v : V, w v) - w x := by
    have := add_sum_erase univ w (mem_univ x)
    linarith
  have hOk_sub : outN D l ⊆ (outN D l ∩ S) ∪ {x} := by
    intro v hv
    by_cases hvx : v = x
    · exact mem_union_right _ (mem_singleton.mpr hvx)
    · exact mem_union_left _ (mem_inter.mpr ⟨hv, mem_erase.mpr ⟨hvx, mem_univ v⟩⟩)
  have hdisj_x : Disjoint (outN D l ∩ S) ({x} : Finset V) :=
    disjoint_singleton_right.mpr fun hx => (mem_erase.mp (mem_inter.mp hx).2).1 rfl
  have hOk_le : (∑ v ∈ outN D l, w v) ≤ (∑ v ∈ outN D l ∩ S, w v) + w x := by
    calc (∑ v ∈ outN D l, w v)
        ≤ ∑ v ∈ (outN D l ∩ S) ∪ {x}, w v :=
          sum_le_sum_of_subset_of_nonneg hOk_sub (fun v _ _ => (C.hw_pos v).le)
      _ = (∑ v ∈ outN D l ∩ S, w v) + ∑ v ∈ ({x} : Finset V), w v :=
          sum_union hdisj_x
      _ = (∑ v ∈ outN D l ∩ S, w v) + w x := by rw [sum_singleton]
  linarith [C.heq l]

/-! ## Section 4: Master Full Literal `CH(3)` Reductions via `W1` -/

/-- **Master `W1` Variance-Ceiling Reduction of Full Literal `CH(3)`:**
If every prime, strongly connected, non-Eulerian `ShiftCore D w` (carrying all genuine `3`-free
`W2`/`W3` structure!) satisfies `∑_{i→j} w_i w_j (1 - h_{ij})^2 / h_{ij} < 2 W`, then **full all-`r`
literal `CH(3)`** holds! -/
theorem literal_CH3_of_rate_variance_lt_two_W
    (hVar :
      ∀ (m : ℕ) (_ : 0 < m) (D : Fin m → Fin m → Prop) [DecidableRel D] (w : Fin m → ℝ)
        (h : Fin m → Fin m → ℝ) (g : Fin m → ℝ),
        ShiftCore D w →
        IsStronglyConnected D →
        (∀ M : Finset (Fin m), IsModule D M → 2 ≤ M.card → M.card < m → False) →
        (∃ v0 : Fin m, (∑ i ∈ inN D v0, w i) - (∑ k ∈ outN D v0, w k) ≤ -1) →
        (∀ i, RowRates (fun S => ∑ y ∈ reachGap D i S, w y) w (outN D i) (h i)) →
        (∀ i, ∀ j ∈ outN D i, (2 : ℝ) / 3 < h i j) →
        KirchhoffPotential D w g →
        (∑ i : Fin m, w i * ∑ j ∈ outN D i, w j * ((1 - h i j) ^ 2 / h i j)) <
          2 * ∑ v : Fin m, w v) :
    ∀ (n r : ℕ) (G : CH.Digraph),
      0 < n → 0 < r → n ≤ 3 * r →
      CH.Loopless G n → CH.MinOutdegreeAtLeast G n r →
      CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  refine literal_CH3_of_peak_overflow fun m hm D _ w h g C hsc hprime hdef hH hfloor _ _ hK _ _ => ?_
  have hlt := hVar m hm D w h g C hsc hprime hdef hH hfloor hK
  exact absurd (shiftCore_rate_variance_ge_two_W C hH) (not_le.mpr hlt)

/-- **Master Low-Rate Deficit Reduction of Full Literal `CH(3)`:**
If every prime, strongly connected, non-Eulerian `ShiftCore D w` satisfies
`∑_{i→j} w_i w_j max 0 (1 - h_{ij}) ≤ 2 W`, then **full all-`r` literal `CH(3)`** holds! -/
theorem literal_CH3_of_low_rate_deficit_le_two_W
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
        (∑ i : Fin m, w i * ∑ j ∈ outN D i, w j * max (0 : ℝ) (1 - h i j)) ≤
          2 * ∑ v : Fin m, w v) :
    ∀ (n r : ℕ) (G : CH.Digraph),
      0 < n → 0 < r → n ≤ 3 * r →
      CH.Loopless G n → CH.MinOutdegreeAtLeast G n r →
      CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  refine literal_CH3_of_peak_overflow fun m hm D _ w h g C hsc hprime hdef hH hfloor _ _ hK _ _ => ?_
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hle := hDef m hm D w h g C hsc hprime hdef hH hfloor hK
  exact absurd (shiftCore_low_rate_deficit_sum_gt_two_W C hH) (not_lt.mpr hle)

end

/-! ## Section 5: Axiom Guards -/

/--
info: 'LeanCH.DirectCapstone.Q3ThreeFreeCore.shiftCore_rate_variance_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftCore_rate_variance_identity

/--
info: 'LeanCH.DirectCapstone.Q3ThreeFreeCore.shiftCore_rate_variance_ge_two_W' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftCore_rate_variance_ge_two_W

/--
info: 'LeanCH.DirectCapstone.Q3ThreeFreeCore.shiftCore_low_rate_deficit_sum_gt_two_W' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftCore_low_rate_deficit_sum_gt_two_W

/--
info: 'LeanCH.DirectCapstone.Q3ThreeFreeCore.threeFree_outN_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms threeFree_outN_split

/--
info: 'LeanCH.DirectCapstone.Q3ThreeFreeCore.shiftCore_subset_internal_outdeg_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftCore_subset_internal_outdeg_identity

/--
info: 'LeanCH.DirectCapstone.Q3ThreeFreeCore.shiftCore_subset_hsub_sharpened' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftCore_subset_hsub_sharpened

/--
info: 'LeanCH.DirectCapstone.Q3ThreeFreeCore.shiftCore_exists_large_arc_reach' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftCore_exists_large_arc_reach

/--
info: 'LeanCH.DirectCapstone.Q3ThreeFreeCore.shiftCore_twoPath_budget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftCore_twoPath_budget

/--
info: 'LeanCH.DirectCapstone.Q3ThreeFreeCore.opposite_four_cycle_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms opposite_four_cycle_gap

/--
info: 'LeanCH.DirectCapstone.Q3ThreeFreeCore.shiftCore_exists_large_gap_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftCore_exists_large_gap_return

/--
info: 'LeanCH.DirectCapstone.Q3ThreeFreeCore.shiftCore_weight_ge_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftCore_weight_ge_half

/--
info: 'LeanCH.DirectCapstone.Q3ThreeFreeCore.literal_CH3_of_rate_variance_lt_two_W' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms literal_CH3_of_rate_variance_lt_two_W

/--
info: 'LeanCH.DirectCapstone.Q3ThreeFreeCore.literal_CH3_of_low_rate_deficit_le_two_W' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms literal_CH3_of_low_rate_deficit_le_two_W

end LeanCH.DirectCapstone.Q3ThreeFreeCore
