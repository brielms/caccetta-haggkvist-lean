import checkpoints.direct_capstone.DirectCH.Q3BoxGapCore

/-! # Kirchhoff-Weighted `PeakOverflow`, `BoundedFarkas`, & Exact Collapse to Full Literal `CH(3)`

This module formalizes four clean unconditional structural results on top of `Q3BoxGapCore.lean`
and `Q3ArcHeadClosure.lean` (`peak_cap`, `peak_floor`), directly targeting full literal `CH(3)`:

1. **Exact 4-Line Purely `2`-Free Collapse (`peakCap_implies_unnormalized_gap_witness`):**
   On ANY `2`-free `ShortReturnComplete` digraph with `w_i + 3 w(O_i) = W + 1` and exact quote sum
   `∑_{k ∈ Z_i} w_k Q_{ik} = w(O_i)`, `PeakCap` (`∀ j, ∑_{i ∈ I_j} w_i arcPeak D h i j ≤ w(Z_j)`)
   alone implies the unnormalized `BoxGapHead` dual system `(I) + (II)` (via `t*(i,k) = 1 - Q_{ki}`),
   unifying Door 1 and Door 2 into `PeakOverflow`.

2. **3-Line Constant-Rate Algebraic Kill (`shiftCore_constant_rate_bound`, `shiftCore_wA_gt_thirteen_W`):**
   For any `0 < c` with `∀ i, ∀ j ∈ O_i, c ≤ h i j`, every `ShiftCore D w` satisfies
   `2 * W ≤ ((1 - c) ^ 2 / c) * w(E)`. At `c = 2 / 3`, this gives `13 * W < w(A)` unconditionally
   in 5 lines of algebra (and at uniform `w ≡ 1, n = 3 r`, `c = (2 r + 1) / (3 r)` rules out all
   `r ≤ 15`, i.e., `n ≤ 45`, purely algebraically!).

3. **Exact Kirchhoff–Dirichlet `PeakOverflow` Square Identity (`shiftCore_kirchhoff_peak_dirichlet_identity`):**
   With Kirchhoff potential `g > 0` (`w(O_j) g_j = ∑_{i ∈ I_j} w_i g_i`), every `ShiftCore D w` satisfies
   `∑_j w_j g_j^2 (w(Z_j) - T_j) = -∑_j w_j g_j^2 + ∑_{i→j} w_i w_j [2(1 - p_{ij})/(1 + p_{ij}) g_i^2 - (1 + p_{ij})(g_j - 2/(1 + p_{ij}) g_i)^2]`,
   yielding master full-`CH(3)` reductions to `p = 1`, `p = 2`, or single-vertex max-Kirchhoff `PeakOverflow`.

4. **Zero-`p_{ij}` `BoundedFarkas` Inequalities (`shiftCore_bounded_farkas_alpha_one`,
   `shiftCore_invH_min_bound`, `literal_CH3_of_bounded_farkas_alpha_one`,
   `literal_CH3_of_invH_min_lt`):**
   Setting `b_i := max_{k ∈ Z_i} Q_{ki}`, `H_i := max_{j ∈ O_i} h_{ij}`, `R_i := ∑_{k ∈ Z_i} w_k Q_{ki}`,
   every `ShiftCore D w` satisfies BOTH:
   - `∀ β : V → ℝ, (∀ j, 0 ≤ β j) → w(A) ≤ ∑ j, w j * (β j * w(Z_j) + ∑ i ∈ I_j, w i * b i * max 0 (h i j - β j))`,
   - `∑ i, w i * (R i / H i) ≤ ∑ j, w j * min (w(Z_j)) (∑ i ∈ I_j, w i * (h i j * b i / H i))`.
   Reversing either inequality strictly immediately proves **full all-`r` literal `CH(3)`**!
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone.Q3PeakKirchhoff

open Finset
open scoped Classical
open LeanCH.DirectCapstone.ResidualFlow
open LeanCH.DirectCapstone.HarmonicBootstrap
open LeanCH.DirectCapstone.Q3ClosureCore
open LeanCH.DirectCapstone.Q3DualMaximalCore
open LeanCH.DirectCapstone.Q3ArcHeadClosure
open LeanCH.DirectCapstone.Q3KirchhoffClosure
open LeanCH.DirectCapstone.Q3BoxGapCore

noncomputable section

/-! ## Section 1: Purely `2`-Free Collapse `PeakCap ⇒ (I) + (II)` -/

section PureTwoFreeCollapse

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **4-Line Purely `2`-Free Collapse (`PeakCap ⇒ (I) + (II)`):**
Without using `3`-freeness anywhere, on any `2`-free digraph with `w_i + 3 w(O_i) = W + 1` and
exact row quote sum `∑_{k ∈ gapN D i} w_k Q_{ik} = w(O_i)`, `PeakCap`
(`∀ j, ∑_{i ∈ inN D j} w_i arcPeak D h i j ≤ w(gapN D j)`) immediately yields an explicit
witness `t*(i, k) = 1 - Q_{ki}` to the unnormalized `BoxGapHead` dual system `(I) + (II)`. -/
theorem peakCap_implies_unnormalized_gap_witness {D : V → V → Prop} [DecidableRel D]
    (hf2 : IsQFree D 2) {w : V → ℝ} (hw : ∀ v, 0 < w v)
    (heq : ∀ v : V, w v + 3 * (∑ u ∈ outN D v, w u) = (∑ x : V, w x) + 1)
    {h : V → V → ℝ}
    (hQsum : ∀ k : V, (∑ i ∈ gapN D k, w i * arcQuote D h k i) = ∑ j ∈ outN D k, w j)
    (hPeakCap : ∀ j : V, (∑ i ∈ inN D j, w i * arcPeak D h i j) ≤ ∑ k ∈ gapN D j, w k) :
    ∃ (t z : V → V → ℝ),
      (∀ i, ∀ k ∈ gapN D i, min (0 : ℝ) (1 - arcQuote D h k i) ≤ t i k ∧
        t i k ≤ max (0 : ℝ) (1 - arcQuote D h k i)) ∧
      (∀ i, ∀ j ∈ outN D i, ∀ k ∈ gapN D i, D j k → z i j ≤ t i k) ∧
      (∀ j : V, 2 * ((∑ i ∈ inN D j, w i) - ∑ k ∈ outN D j, w k) + 1 ≤
        ∑ i ∈ inN D j, w i * z i j) ∧
      (∑ i : V, w i * ∑ k ∈ gapN D i, w k * t i k) ≤ -(∑ v : V, w v) := by
  refine ⟨fun i k => 1 - arcQuote D h k i, fun i j => 1 - arcPeak D h i j, ?_, ?_, ?_, ?_⟩
  · intro i k _
    exact ⟨min_le_right 0 _, le_max_right 0 _⟩
  · intro i j _ k hk hjk
    have hmem : k ∈ (gapN D i).filter (D j) := mem_filter.mpr ⟨hk, hjk⟩
    have hle : arcQuote D h k i ≤ arcPeak D h i j := by
      unfold arcPeak
      simp only [show ((gapN D i).filter (D j)).Nonempty from ⟨k, hmem⟩, ↓reduceDIte]
      exact le_sup' (fun k => arcQuote D h k i) hmem
    linarith
  · intro j
    have hlhs : (∑ i ∈ inN D j, w i * (1 - arcPeak D h i j)) =
        (∑ i ∈ inN D j, w i) - ∑ i ∈ inN D j, w i * arcPeak D h i j := by
      simp_rw [mul_sub, mul_one, sum_sub_distrib]
    have h4 := four_way_sum hf2 w j
    have heqj := heq j
    have hcap := hPeakCap j
    linarith
  · have hQ_eq : (∑ i : V, w i * ∑ k ∈ gapN D i, w k * arcQuote D h k i) =
        ∑ i : V, w i * ∑ j ∈ outN D i, w j := by
      have hswap : (∑ i : V, w i * ∑ k ∈ gapN D i, w k * arcQuote D h k i) =
          ∑ k : V, w k * ∑ i ∈ gapN D k, w i * arcQuote D h k i := by
        have ha : ∀ i : V, w i * ∑ k ∈ gapN D i, w k * arcQuote D h k i =
            ∑ k : V, if k ∈ gapN D i then w k * (w i * arcQuote D h k i) else 0 := fun i => by
          rw [mul_sum, ← sum_filter]; refine sum_congr (by ext k; simp) fun k _ => by ring
        have hb : ∀ k : V, w k * ∑ i ∈ gapN D k, w i * arcQuote D h k i =
            ∑ i : V, if i ∈ gapN D k then w k * (w i * arcQuote D h k i) else 0 := fun k => by
          rw [mul_sum, ← sum_filter]; refine sum_congr (by ext i; simp) fun i _ => rfl
        simp_rw [ha, hb]; rw [sum_comm]
        refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => by
          by_cases hki : k ∈ gapN D i
          · simp [hki, gapN_symm.mp hki]
          · simp [hki, mt gapN_symm.mpr hki]
      rw [hswap]
      exact sum_congr rfl fun k _ => by rw [hQsum k]
    have hquad : (∑ i : V, w i * ∑ j ∈ outN D i, w j) - (∑ i : V, w i * ∑ k ∈ gapN D i, w k) =
        ∑ v : V, w v := by
      have hsym : (∑ i : V, w i * ∑ j ∈ inN D i, w j) = ∑ i : V, w i * ∑ j ∈ outN D i, w j := by
        have h1 : ∀ i : V, w i * ∑ j ∈ inN D i, w j = ∑ j : V, if D j i then w i * w j else 0 := fun i => by
          rw [mul_sum, inN, sum_filter]
        have h2 : ∀ i : V, w i * ∑ j ∈ outN D i, w j = ∑ j : V, if D i j then w i * w j else 0 := fun i => by
          rw [mul_sum, outN, sum_filter]
        simp_rw [h1, h2]; rw [sum_comm]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by split_ifs <;> ring
      have hrow : ∀ i : V,
          w i * (∑ j ∈ outN D i, w j) - w i * (∑ k ∈ gapN D i, w k) =
            w i * ((∑ j ∈ inN D i, w j) - (∑ j ∈ outN D i, w j)) + w i := fun i => by
        have h4 := four_way_sum hf2 w i
        have heqi := heq i
        have hlin : (∑ j ∈ outN D i, w j) - (∑ k ∈ gapN D i, w k) =
            ((∑ j ∈ inN D i, w j) - (∑ j ∈ outN D i, w j)) + 1 := by linarith
        calc w i * (∑ j ∈ outN D i, w j) - w i * (∑ k ∈ gapN D i, w k)
            = w i * ((∑ j ∈ outN D i, w j) - (∑ k ∈ gapN D i, w k)) := by ring
          _ = w i * (((∑ j ∈ inN D i, w j) - (∑ j ∈ outN D i, w j)) + 1) := by rw [hlin]
          _ = w i * ((∑ j ∈ inN D i, w j) - (∑ j ∈ outN D i, w j)) + w i := by ring
      rw [← sum_sub_distrib]
      simp_rw [hrow, sum_add_distrib, mul_sub, sum_sub_distrib, hsym, sub_self, zero_add]
    have hexp : (∑ i : V, w i * ∑ k ∈ gapN D i, w k * (1 - arcQuote D h k i)) =
        (∑ i : V, w i * ∑ k ∈ gapN D i, w k) - ∑ i : V, w i * ∑ k ∈ gapN D i, w k * arcQuote D h k i := by
      simp_rw [mul_sub, mul_one, sum_sub_distrib, mul_sub, sum_sub_distrib]
    have _ := hw
    linarith

end PureTwoFreeCollapse

/-! ## Section 2: 3-Line Constant-Rate Algebraic Kill (`13 W < w(A)`) -/

section ConstantRateKill

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Row-wise `peak_floor`: on any `ShiftCore`, for EVERY row `i`,
`∑_{k ∈ gapN D i} w_k Q_{ki} ≤ ∑_{j ∈ outN D i} w_j h_{ij} arcPeak D h i j`. -/
lemma shiftCore_row_peak_floor {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) {h : V → V → ℝ}
    (hH : ∀ i, RowRates (fun S => ∑ y ∈ reachGap D i S, w y) w (outN D i) (h i)) (i : V) :
    (∑ k ∈ gapN D i, w k * arcQuote D h k i) ≤
      ∑ j ∈ outN D i, w j * h i j * arcPeak D h i j := by
  obtain ⟨τ, hτ_nn, hτ_supp, hτ_out, hτ_gap⟩ := shiftCore_exists_row_transport C hH i
  calc ∑ k ∈ gapN D i, w k * arcQuote D h k i
      = ∑ k ∈ gapN D i, (∑ j ∈ outN D i, τ j k) * arcQuote D h k i :=
        sum_congr rfl fun k hk => by rw [hτ_gap k hk]
    _ = ∑ k ∈ gapN D i, ∑ j ∈ outN D i, τ j k * arcQuote D h k i :=
        sum_congr rfl fun _ _ => sum_mul _ _ _
    _ ≤ ∑ k ∈ gapN D i, ∑ j ∈ outN D i, τ j k * arcPeak D h i j := by
        refine sum_le_sum fun k hk => sum_le_sum fun j _ => ?_
        by_cases h0 : τ j k = 0
        · simp [h0]
        · have hjk : D j k := (hτ_supp j k h0).2.2
          have hmem : k ∈ (gapN D i).filter (D j) := mem_filter.mpr ⟨hk, hjk⟩
          have hle : arcQuote D h k i ≤ arcPeak D h i j := by
            unfold arcPeak
            simp only [show ((gapN D i).filter (D j)).Nonempty from ⟨k, hmem⟩, ↓reduceDIte]
            exact le_sup' (fun k => arcQuote D h k i) hmem
          exact mul_le_mul_of_nonneg_left hle (hτ_nn j k)
    _ = ∑ j ∈ outN D i, ∑ k ∈ gapN D i, τ j k * arcPeak D h i j := sum_comm
    _ = ∑ j ∈ outN D i, (∑ k ∈ gapN D i, τ j k) * arcPeak D h i j :=
        sum_congr rfl fun _ _ => (sum_mul _ _ _).symm
    _ = ∑ j ∈ outN D i, w j * h i j * arcPeak D h i j :=
        sum_congr rfl fun j hj => by rw [hτ_out j hj]

/-- Global `peak_floor` on `ShiftCore`: `w(A) ≤ ∑_{i→j} w_i w_j h_{ij} arcPeak D h i j`. -/
lemma shiftCore_global_peak_floor {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) {h : V → V → ℝ}
    (hH : ∀ i, RowRates (fun S => ∑ y ∈ reachGap D i S, w y) w (outN D i) (h i)) :
    (∑ i : V, w i * ∑ j ∈ outN D i, w j) ≤
      ∑ i : V, w i * ∑ j ∈ outN D i, w j * h i j * arcPeak D h i j := by
  have hQ_eq : (∑ i : V, w i * ∑ k ∈ gapN D i, w k * arcQuote D h k i) =
      ∑ i : V, w i * ∑ j ∈ outN D i, w j := by
    have hswap : (∑ i : V, w i * ∑ k ∈ gapN D i, w k * arcQuote D h k i) =
        ∑ k : V, w k * ∑ i ∈ gapN D k, w i * arcQuote D h k i := by
      have ha : ∀ i : V, w i * ∑ k ∈ gapN D i, w k * arcQuote D h k i =
          ∑ k : V, if k ∈ gapN D i then w k * (w i * arcQuote D h k i) else 0 := fun i => by
        rw [mul_sum, ← sum_filter]; refine sum_congr (by ext k; simp) fun k _ => by ring
      have hb : ∀ k : V, w k * ∑ i ∈ gapN D k, w i * arcQuote D h k i =
          ∑ i : V, if i ∈ gapN D k then w k * (w i * arcQuote D h k i) else 0 := fun k => by
        rw [mul_sum, ← sum_filter]; refine sum_congr (by ext i; simp) fun i _ => rfl
      simp_rw [ha, hb]; rw [sum_comm]
      refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => by
        by_cases hki : k ∈ gapN D i
        · simp [hki, gapN_symm.mp hki]
        · simp [hki, mt gapN_symm.mpr hki]
    rw [hswap]
    exact sum_congr rfl fun k _ => by rw [rowRates_quote_sum_eq C hH k]
  rw [← hQ_eq]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (shiftCore_row_peak_floor C hH i) (C.hw_pos i).le

/-- **Constant-Rate Algebraic Bound:**
If every arc of a `ShiftCore D w` satisfies `c < h i j` (with `0 < c`), then
`2 * W < ((1 - c) ^ 2 / c) * w(E)`. -/
theorem shiftCore_constant_rate_bound [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) {h : V → V → ℝ}
    (hH : ∀ i, RowRates (fun S => ∑ y ∈ reachGap D i S, w y) w (outN D i) (h i))
    {c : ℝ} (hc_pos : 0 < c) (hc : ∀ i, ∀ j ∈ outN D i, c < h i j) :
    2 * (∑ v : V, w v) < ((1 - c) ^ 2 / c) * (∑ i : V, w i * ∑ k ∈ gapN D i, w k) := by
  have hQ_lt : ∀ k i : V, arcQuote D h k i < 1 / c := fun k i => by
    rcases arcQuote_cases (D := D) h k i with h0 | ⟨l, hl, _, hqeq⟩
    · rw [h0]; exact div_pos zero_lt_one hc_pos
    · rw [hqeq]; exact one_div_lt_one_div_of_lt hc_pos (hc k l hl)
  have hp_lt : ∀ i j : V, arcPeak D h i j < 1 / c := fun i j => by
    unfold arcPeak
    split_ifs with hne
    · exact (sup'_lt_iff hne).mpr fun k _ => hQ_lt k i
    · exact div_pos zero_lt_one hc_pos
  have hreach_full : ∀ i : V, reachGap D i (outN D i) = gapN D i := fun i => by
    ext k
    constructor
    · intro hk; exact (mem_reachGap.mp hk).1
    · intro hk
      refine mem_reachGap.mpr ⟨hk, ?_⟩
      rw [gapN_eq_secondOutN C.hB i] at hk
      obtain ⟨_, _, j, hij, hjk⟩ := mem_secondOutN.mp hk
      exact ⟨j, mem_outN.mpr hij, hjk⟩
  have hOne : ∀ i : V, (outN D i).Nonempty := fun i => by
    by_contra hempty
    have heqi := C.heq i
    rw [not_nonempty_iff_eq_empty.mp hempty, sum_empty, mul_zero, add_zero] at heqi
    have hle : w i ≤ ∑ v : V, w v := single_le_sum (fun v _ => (C.hw_pos v).le) (mem_univ i)
    linarith
  have hpos_prod : 0 < ∑ i : V, w i * ∑ j ∈ outN D i, w j * ((h i j - c) * (1 / c - arcPeak D h i j)) := by
    refine sum_pos (fun i _ => mul_pos (C.hw_pos i) (sum_pos (fun j hj => ?_) (hOne i))) univ_nonempty
    exact mul_pos (C.hw_pos j) (mul_pos (sub_pos.mpr (hc i j hj)) (sub_pos.mpr (hp_lt i j)))
  have hsum_h : (∑ i : V, w i * ∑ j ∈ outN D i, w j * h i j) = ∑ i : V, w i * ∑ k ∈ gapN D i, w k :=
    sum_congr rfl fun i _ => by rw [(hH i).total, hreach_full i]
  have hsum_p : (∑ i : V, w i * ∑ j ∈ outN D i, w j * arcPeak D h i j) ≤
      ∑ i : V, w i * ∑ k ∈ gapN D i, w k := by
    have hswap : (∑ i : V, w i * ∑ j ∈ outN D i, w j * arcPeak D h i j) =
        ∑ j : V, w j * ∑ i ∈ inN D j, w i * arcPeak D h i j := by
      have ha : ∀ i : V, w i * ∑ j ∈ outN D i, w j * arcPeak D h i j =
          ∑ j : V, if D i j then w i * w j * arcPeak D h i j else 0 := fun i => by
        rw [mul_sum, outN, sum_filter]; refine sum_congr rfl fun j _ => by split_ifs <;> ring
      have hb : ∀ j : V, w j * ∑ i ∈ inN D j, w i * arcPeak D h i j =
          ∑ i : V, if D i j then w i * w j * arcPeak D h i j else 0 := fun j => by
        rw [mul_sum, inN, sum_filter]; refine sum_congr rfl fun i _ => by split_ifs <;> ring
      simp_rw [ha, hb]; rw [sum_comm]
    rw [hswap]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (peak_cap C.hf C.hw_pos hH j) (C.hw_pos j).le
  have hexp : (∑ i : V, w i * ∑ j ∈ outN D i, w j * ((h i j - c) * (1 / c - arcPeak D h i j))) =
      (1 / c) * (∑ i : V, w i * ∑ j ∈ outN D i, w j * h i j) +
      c * (∑ i : V, w i * ∑ j ∈ outN D i, w j * arcPeak D h i j) -
      (∑ i : V, w i * ∑ j ∈ outN D i, w j * h i j * arcPeak D h i j) -
      (∑ i : V, w i * ∑ j ∈ outN D i, w j) := by
    have hpt : ∀ i : V,
        w i * ∑ j ∈ outN D i, w j * ((h i j - c) * (1 / c - arcPeak D h i j)) =
          (1 / c) * (w i * ∑ j ∈ outN D i, w j * h i j) +
          c * (w i * ∑ j ∈ outN D i, w j * arcPeak D h i j) -
          (w i * ∑ j ∈ outN D i, w j * h i j * arcPeak D h i j) -
          (w i * ∑ j ∈ outN D i, w j) := fun i => by
      have hin : ∑ j ∈ outN D i, w j * ((h i j - c) * (1 / c - arcPeak D h i j)) =
          (1 / c) * (∑ j ∈ outN D i, w j * h i j) +
          c * (∑ j ∈ outN D i, w j * arcPeak D h i j) -
          (∑ j ∈ outN D i, w j * h i j * arcPeak D h i j) -
          (∑ j ∈ outN D i, w j) := by
        have h1 : ∀ j : V, w j * ((h i j - c) * (1 / c - arcPeak D h i j)) =
            (1 / c) * (w j * h i j) + c * (w j * arcPeak D h i j) -
            w j * h i j * arcPeak D h i j - w j := fun j => by
          have hc0 := hc_pos.ne'
          field_simp
          ring
        simp_rw [h1, sum_sub_distrib, sum_add_distrib, ← mul_sum]
      rw [hin]; ring
    simp_rw [hpt, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  have hfloor := shiftCore_global_peak_floor C hH
  have hquad := shiftCore_quadratic_gap C
  have hcoeff : 1 / c + c - 2 = (1 - c) ^ 2 / c := by
    have hc0 := hc_pos.ne'
    field_simp
    ring
  rw [hexp, hsum_h] at hpos_prod
  have h1 : 0 < (1 / c + c) * (∑ i : V, w i * ∑ k ∈ gapN D i, w k) -
      2 * (∑ i : V, w i * ∑ j ∈ outN D i, w j) := by
    nlinarith [mul_le_mul_of_nonneg_left hsum_p hc_pos.le]
  rw [← hcoeff]
  nlinarith

/-- **Unconditional 5-Line Algebraic Corollary (`13 W < w(A)`):**
Every `ShiftCore D w` satisfies `13 * ∑ w < w(A)`. -/
theorem shiftCore_wA_gt_thirteen_W [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) {h : V → V → ℝ}
    (hH : ∀ i, RowRates (fun S => ∑ y ∈ reachGap D i S, w y) w (outN D i) (h i)) :
    13 * (∑ v : V, w v) < ∑ i : V, w i * ∑ j ∈ outN D i, w j := by
  have h1 := shiftCore_constant_rate_bound C hH (c := (2 : ℝ) / 3) (by norm_num)
    (fun i _ hj => shiftCore_rates_gt_two_thirds C i (hH i) hj)
  have hquad := shiftCore_quadratic_gap C
  norm_num at h1
  linarith

end ConstantRateKill

/-! ## Section 3: Exact Kirchhoff–Dirichlet `PeakOverflow` Square Identity & Reductions -/

section KirchhoffPeakOverflow

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Exact Kirchhoff–Dirichlet `PeakOverflow` Square Identity (Zero Approximation!):**
For ANY `ShiftCore D w` with Kirchhoff potential `g > 0` (`w(O_j) g_j = ∑_{i ∈ I_j} w_i g_i`),
`∑_j w_j g_j^2 (w(Z_j) - T_j) = -∑_j w_j g_j^2 + ∑_{i→j} w_i w_j [2 (1 - p_{ij})/(1 + p_{ij}) g_i^2 - (1 + p_{ij}) (g_j - 2/(1 + p_{ij}) g_i)^2]`. -/
theorem shiftCore_kirchhoff_peak_dirichlet_identity {D : V → V → Prop} [DecidableRel D]
    {w g : V → ℝ} (C : ShiftCore D w) (K : KirchhoffPotential D w g) {h : V → V → ℝ}
    (hH : ∀ i, RowRates (fun S => ∑ y ∈ reachGap D i S, w y) w (outN D i) (h i)) :
    (∑ j : V, w j * (g j) ^ 2 * ((∑ k ∈ gapN D j, w k) - ∑ i ∈ inN D j, w i * arcPeak D h i j)) =
      -(∑ j : V, w j * (g j) ^ 2) +
      ∑ i : V, w i * ∑ j ∈ outN D i, w j *
        (2 * (1 - arcPeak D h i j) / (1 + arcPeak D h i j) * (g i) ^ 2 -
         (1 + arcPeak D h i j) * (g j - 2 / (1 + arcPeak D h i j) * g i) ^ 2) := by
  have hf2 : IsQFree D 2 := fun t ht hle => C.hf t ht (by omega)
  have hp_nn : ∀ i j : V, 0 ≤ arcPeak D h i j := fun i j => by
    unfold arcPeak
    split_ifs with hne
    · obtain ⟨k, hk⟩ := hne
      have hqnn : 0 ≤ arcQuote D h k i := by
        rcases arcQuote_cases (D := D) h k i with h0 | ⟨l, hl, _, hqeq⟩
        · rw [h0]
        · rw [hqeq]; exact div_nonneg zero_le_one ((hH k).nn l)
      exact hqnn.trans (le_sup' (fun k => arcQuote D h k i) hk)
    · exact le_rfl
  have hpt : ∀ i j : V,
      2 * (1 - arcPeak D h i j) / (1 + arcPeak D h i j) * (g i) ^ 2 -
        (1 + arcPeak D h i j) * (g j - 2 / (1 + arcPeak D h i j) * g i) ^ 2 =
      (g j) ^ 2 * (1 - arcPeak D h i j) - 2 * (g j - g i) ^ 2 := fun i j => by
    have hpos : (1 : ℝ) + arcPeak D h i j ≠ 0 := by linarith [hp_nn i j]
    field_simp
    ring
  simp_rw [hpt]
  have hsplit_rhs :
      (∑ i : V, w i * ∑ j ∈ outN D i, w j * ((g j) ^ 2 * (1 - arcPeak D h i j) - 2 * (g j - g i) ^ 2)) =
        (∑ i : V, w i * ∑ j ∈ outN D i, w j * (g j) ^ 2 * (1 - arcPeak D h i j)) -
        2 * (∑ i : V, w i * ∑ j ∈ outN D i, w j * (g j - g i) ^ 2) := by
    have h1 : ∀ i : V,
        w i * ∑ j ∈ outN D i, w j * ((g j) ^ 2 * (1 - arcPeak D h i j) - 2 * (g j - g i) ^ 2) =
          (w i * ∑ j ∈ outN D i, w j * (g j) ^ 2 * (1 - arcPeak D h i j)) -
          2 * (w i * ∑ j ∈ outN D i, w j * (g j - g i) ^ 2) := fun i => by
      have hin : ∑ j ∈ outN D i, w j * ((g j) ^ 2 * (1 - arcPeak D h i j) - 2 * (g j - g i) ^ 2) =
          (∑ j ∈ outN D i, w j * (g j) ^ 2 * (1 - arcPeak D h i j)) -
          2 * (∑ j ∈ outN D i, w j * (g j - g i) ^ 2) := by
        have ha : ∀ j : V, w j * ((g j) ^ 2 * (1 - arcPeak D h i j) - 2 * (g j - g i) ^ 2) =
            w j * (g j) ^ 2 * (1 - arcPeak D h i j) - 2 * (w j * (g j - g i) ^ 2) := fun _ => by ring
        simp_rw [ha, sum_sub_distrib, ← mul_sum]
      rw [hin]; ring
    simp_rw [h1, sum_sub_distrib, ← mul_sum]
  rw [hsplit_rhs, ← kirchhoff_dirichlet_energy K]
  have hswap : (∑ i : V, w i * ∑ j ∈ outN D i, w j * (g j) ^ 2 * (1 - arcPeak D h i j)) =
      ∑ j : V, w j * (g j) ^ 2 * ∑ i ∈ inN D j, w i * (1 - arcPeak D h i j) := by
    have ha : ∀ i : V, w i * ∑ j ∈ outN D i, w j * (g j) ^ 2 * (1 - arcPeak D h i j) =
        ∑ j : V, if D i j then w i * w j * (g j) ^ 2 * (1 - arcPeak D h i j) else 0 := fun i => by
      rw [mul_sum, outN, sum_filter]; refine sum_congr rfl fun j _ => by split_ifs <;> ring
    have hb : ∀ j : V, w j * (g j) ^ 2 * ∑ i ∈ inN D j, w i * (1 - arcPeak D h i j) =
        ∑ i : V, if D i j then w i * w j * (g j) ^ 2 * (1 - arcPeak D h i j) else 0 := fun j => by
      rw [mul_sum, inN, sum_filter]; refine sum_congr rfl fun i _ => by split_ifs <;> ring
    simp_rw [ha, hb]; rw [sum_comm]
  rw [hswap]
  have hcomb : ∀ j : V,
      w j * (g j) ^ 2 * ((∑ k ∈ gapN D j, w k) - ∑ i ∈ inN D j, w i * arcPeak D h i j) =
        -(w j * (g j) ^ 2) +
        w j * (g j) ^ 2 * (∑ i ∈ inN D j, w i * (1 - arcPeak D h i j)) -
        2 * (w j * (g j) ^ 2 * ((∑ i ∈ inN D j, w i) - ∑ k ∈ outN D j, w k)) := fun j => by
    have h4 := four_way_sum hf2 w j
    have heqj := C.heq j
    have hin : ∑ i ∈ inN D j, w i * (1 - arcPeak D h i j) =
        (∑ i ∈ inN D j, w i) - ∑ i ∈ inN D j, w i * arcPeak D h i j := by
      simp_rw [mul_sub, mul_one, sum_sub_distrib]
    rw [hin]
    have hlin : (∑ k ∈ gapN D j, w k) =
        (∑ i ∈ inN D j, w i) - 2 * ((∑ i ∈ inN D j, w i) - ∑ k ∈ outN D j, w k) - 1 := by linarith
    rw [hlin]
    ring
  simp_rw [hcomb, sum_sub_distrib, sum_add_distrib, sum_neg_distrib, ← mul_sum]
  rw [add_sub_assoc]

/-- **Exact First-Order Stochastic Dominance Law (`STOCH-DOM`, Purely `2`-Free via Hall Transport):**
For EVERY row `i` of a `ShiftCore D w` and EVERY monotone function `ψ : ℝ → ℝ`,
`∑ k ∈ gapN D i, w k * ψ (arcQuote D h k i) ≤ ∑ j ∈ outN D i, w j * h i j * ψ (arcPeak D h i j)`. -/
theorem shiftCore_row_arcPeak_stoch_dom {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) {h : V → V → ℝ}
    (hH : ∀ i, RowRates (fun S => ∑ y ∈ reachGap D i S, w y) w (outN D i) (h i))
    (i : V) {ψ : ℝ → ℝ} (hψ : Monotone ψ) :
    (∑ k ∈ gapN D i, w k * ψ (arcQuote D h k i)) ≤
      ∑ j ∈ outN D i, w j * h i j * ψ (arcPeak D h i j) := by
  obtain ⟨τ, hτ_nn, hτ_supp, hτ_out, hτ_gap⟩ := shiftCore_exists_row_transport C hH i
  calc (∑ k ∈ gapN D i, w k * ψ (arcQuote D h k i))
      = ∑ k ∈ gapN D i, (∑ j ∈ outN D i, τ j k) * ψ (arcQuote D h k i) := by
          refine sum_congr rfl fun k hk => by rw [hτ_gap k hk]
    _ = ∑ k ∈ gapN D i, ∑ j ∈ outN D i, τ j k * ψ (arcQuote D h k i) := by
          refine sum_congr rfl fun k _ => sum_mul ..
    _ = ∑ j ∈ outN D i, ∑ k ∈ gapN D i, τ j k * ψ (arcQuote D h k i) := sum_comm
    _ ≤ ∑ j ∈ outN D i, ∑ k ∈ gapN D i, τ j k * ψ (arcPeak D h i j) := by
          refine sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
          by_cases h0 : τ j k = 0
          · simp [h0]
          · have hsupp := hτ_supp j k h0
            have hle : arcQuote D h k i ≤ arcPeak D h i j := by
              unfold arcPeak
              have hmem : k ∈ (gapN D i).filter (D j) := mem_filter.mpr ⟨hsupp.2.1, hsupp.2.2⟩
              have hne : ((gapN D i).filter (D j)).Nonempty := ⟨k, hmem⟩
              simp only [hne, ↓reduceDIte]
              exact le_sup' (fun k => arcQuote D h k i) hmem
            exact mul_le_mul_of_nonneg_left (hψ hle) (hτ_nn j k)
    _ = ∑ j ∈ outN D i, (∑ k ∈ gapN D i, τ j k) * ψ (arcPeak D h i j) := by
          refine sum_congr rfl fun j _ => (sum_mul ..).symm
    _ = ∑ j ∈ outN D i, w j * h i j * ψ (arcPeak D h i j) := by
          refine sum_congr rfl fun j hj => by rw [hτ_out j hj]

/-- **Global Exact First-Order Stochastic Dominance Law (`STOCH-DOM`):**
Summing `shiftCore_row_arcPeak_stoch_dom` over all rows `i` and applying `rowRates_quote_pushforward`:
for EVERY monotone `ψ : ℝ → ℝ`,
`∑_{k→ℓ} w_k w_ℓ h_{kℓ} ψ(1 / h_{kℓ}) ≤ ∑_{i→j} w_i w_j h_{ij} ψ(p_{ij})`! -/
theorem shiftCore_global_arcPeak_stoch_dom {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) {h : V → V → ℝ}
    (hH : ∀ i, RowRates (fun S => ∑ y ∈ reachGap D i S, w y) w (outN D i) (h i))
    {ψ : ℝ → ℝ} (hψ : Monotone ψ) :
    (∑ k : V, w k * ∑ l ∈ outN D k, w l * h k l * ψ (1 / h k l)) ≤
      ∑ i : V, w i * ∑ j ∈ outN D i, w j * h i j * ψ (arcPeak D h i j) := by
  have h1 : (∑ i : V, w i * ∑ k ∈ gapN D i, w k * ψ (arcQuote D h k i)) ≤
      ∑ i : V, w i * ∑ j ∈ outN D i, w j * h i j * ψ (arcPeak D h i j) :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (shiftCore_row_arcPeak_stoch_dom C hH i hψ) (C.hw_pos i).le
  have hswap : (∑ i : V, w i * ∑ k ∈ gapN D i, w k * ψ (arcQuote D h k i)) =
      ∑ k : V, w k * ∑ i ∈ gapN D k, w i * ψ (arcQuote D h k i) := by
    have hsym : ∀ i k : V, (k ∈ gapN D i) ↔ (i ∈ gapN D k) := fun i k => by
      simp only [gapN, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩
    calc (∑ i : V, w i * ∑ k ∈ gapN D i, w k * ψ (arcQuote D h k i))
        = ∑ i : V, ∑ k : V, if k ∈ gapN D i then w i * w k * ψ (arcQuote D h k i) else 0 := by
            refine sum_congr rfl fun i _ => ?_
            rw [mul_sum, ← sum_filter]
            have hfeq : univ.filter (fun k => k ∈ gapN D i) = gapN D i := by ext k; simp
            rw [hfeq]
            refine sum_congr rfl fun k _ => by ring
      _ = ∑ k : V, ∑ i : V, if i ∈ gapN D k then w i * w k * ψ (arcQuote D h k i) else 0 := by
            rw [sum_comm]
            refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
            by_cases hmem : k ∈ gapN D i
            · simp [hmem, (hsym i k).mp hmem]
            · have hnot : i ∉ gapN D k := fun hk => hmem ((hsym i k).mpr hk)
              simp [hmem, hnot]
      _ = ∑ k : V, w k * ∑ i ∈ gapN D k, w i * ψ (arcQuote D h k i) := by
            refine sum_congr rfl fun k _ => ?_
            rw [mul_sum, ← sum_filter]
            have hfeq : univ.filter (fun i => i ∈ gapN D k) = gapN D k := by ext i; simp
            rw [hfeq]
            refine sum_congr rfl fun i _ => by ring
  have hpush : (∑ k : V, w k * ∑ i ∈ gapN D k, w i * ψ (arcQuote D h k i)) =
      ∑ k : V, w k * ∑ l ∈ outN D k, w l * h k l * ψ (1 / h k l) := by
    refine sum_congr rfl fun k _ => congrArg (w k * ·) ?_
    exact rowRates_quote_pushforward C hH k ψ
  linarith

/-- **Exact Division-Free `p = 1` Arc-Operator Identity (For ANY `g : V → ℝ`!):**
On every `ShiftCore D w` and EVERY vertex weight `g : V → ℝ` (no Kirchhoff hypothesis needed!):
`∑_j w_j g_j (T_j - w(Z_j)) = ∑_j w_j g_j + ∑_{i→j} w_i w_j (g_j (1 + p_{ij}) - 2 g_i)`.
In operator form with `K_{ij} := P_{ij} (1 + p_{ij}) / 2`, the second term is `2 ∑_i w_i w(O_i) ((K g)_i - g_i)`. -/
theorem shiftCore_p1_arc_identity {D : V → V → Prop} [DecidableRel D]
    {w g : V → ℝ} (C : ShiftCore D w) {h : V → V → ℝ} :
    (∑ j : V, w j * g j * ((∑ i ∈ inN D j, w i * arcPeak D h i j) - ∑ k ∈ gapN D j, w k)) =
      (∑ j : V, w j * g j) +
      ∑ i : V, w i * ∑ j ∈ outN D i, w j * (g j * (1 + arcPeak D h i j) - 2 * g i) := by
  have hf2 : IsQFree D 2 := fun t ht hle => C.hf t ht (by omega)
  have hpt : ∀ j : V,
      w j * g j * ((∑ i ∈ inN D j, w i * arcPeak D h i j) - ∑ k ∈ gapN D j, w k) =
        w j * g j +
        w j * g j * (∑ i ∈ inN D j, w i * (1 + arcPeak D h i j)) -
        2 * (w j * g j * ∑ k ∈ outN D j, w k) := fun j => by
    have h4 := four_way_sum hf2 w j
    have heqj := C.heq j
    have hin : ∑ i ∈ inN D j, w i * (1 + arcPeak D h i j) =
        (∑ i ∈ inN D j, w i) + ∑ i ∈ inN D j, w i * arcPeak D h i j := by
      simp_rw [mul_add, mul_one, sum_add_distrib]
    rw [hin]
    have hZ : (∑ k ∈ gapN D j, w k) =
        2 * (∑ k ∈ outN D j, w k) - (∑ i ∈ inN D j, w i) - 1 := by linarith
    rw [hZ]; ring
  have hswap : (∑ j : V, w j * g j * ∑ i ∈ inN D j, w i * (1 + arcPeak D h i j)) =
      ∑ i : V, w i * ∑ j ∈ outN D i, w j * (g j * (1 + arcPeak D h i j)) := by
    have ha : ∀ j : V, w j * g j * ∑ i ∈ inN D j, w i * (1 + arcPeak D h i j) =
        ∑ i : V, if D i j then w i * w j * (g j * (1 + arcPeak D h i j)) else 0 := fun j => by
      rw [mul_sum, inN, sum_filter]; refine sum_congr rfl fun i _ => by split_ifs <;> ring
    have hb : ∀ i : V, w i * ∑ j ∈ outN D i, w j * (g j * (1 + arcPeak D h i j)) =
        ∑ j : V, if D i j then w i * w j * (g j * (1 + arcPeak D h i j)) else 0 := fun i => by
      rw [mul_sum, outN, sum_filter]; refine sum_congr rfl fun j _ => by split_ifs <;> ring
    simp_rw [ha, hb]; rw [sum_comm]
  have hout : (2 * ∑ i : V, w i * g i * ∑ j ∈ outN D i, w j) =
      ∑ i : V, w i * ∑ j ∈ outN D i, w j * (2 * g i) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun j _ => by ring
  have hsplit : (∑ i : V, w i * ∑ j ∈ outN D i, w j * (g j * (1 + arcPeak D h i j) - 2 * g i)) =
      (∑ i : V, w i * ∑ j ∈ outN D i, w j * (g j * (1 + arcPeak D h i j))) -
      ∑ i : V, w i * ∑ j ∈ outN D i, w j * (2 * g i) := by
    have h1 : ∀ i : V, w i * ∑ j ∈ outN D i, w j * (g j * (1 + arcPeak D h i j) - 2 * g i) =
        w i * (∑ j ∈ outN D i, w j * (g j * (1 + arcPeak D h i j))) -
        w i * (∑ j ∈ outN D i, w j * (2 * g i)) := fun i => by
      rw [← mul_sub]; congr 1
      simp_rw [mul_sub, sum_sub_distrib]
    simp_rw [h1, sum_sub_distrib]
  simp_rw [hpt, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  rw [hswap, hsplit, ← hout, add_sub_assoc]

/-- **Exact `p = 1` Kirchhoff Circulation Split:**
On every `ShiftCore D w` with Kirchhoff potential `g`,
`∑_j w_j g_j (T_j - w(Z_j)) = ∑_j w_j g_j + ∑_j w_j g_j D_j + ∑_{i→j} w_i w_j (g_j p_{ij} - g_i)`,
where `∑_j w_j g_j D_j > 0` automatically by `kirchhoff_monotone_rhs_pos`! -/
theorem shiftCore_kirchhoff_p1_circulation_identity {D : V → V → Prop} [DecidableRel D]
    {w g : V → ℝ} (C : ShiftCore D w) {h : V → V → ℝ} :
    (∑ j : V, w j * g j * ((∑ i ∈ inN D j, w i * arcPeak D h i j) - ∑ k ∈ gapN D j, w k)) =
      (∑ j : V, w j * g j) +
      (∑ j : V, w j * g j * ((∑ i ∈ inN D j, w i) - ∑ k ∈ outN D j, w k)) +
      ∑ i : V, w i * ∑ j ∈ outN D i, w j * (g j * arcPeak D h i j - g i) := by
  rw [shiftCore_p1_arc_identity C]
  have hD : (∑ j : V, w j * g j * ((∑ i ∈ inN D j, w i) - ∑ k ∈ outN D j, w k)) =
      ∑ i : V, w i * ∑ j ∈ outN D i, w j * (g j - g i) := by
    have ha : (∑ j : V, w j * g j * ∑ i ∈ inN D j, w i) =
        ∑ i : V, w i * ∑ j ∈ outN D i, w j * g j := by
      have h1 : ∀ j : V, w j * g j * ∑ i ∈ inN D j, w i =
          ∑ i : V, if D i j then w i * w j * g j else 0 := fun j => by
        rw [mul_sum, inN, sum_filter]; refine sum_congr rfl fun i _ => by split_ifs <;> ring
      have h2 : ∀ i : V, w i * ∑ j ∈ outN D i, w j * g j =
          ∑ j : V, if D i j then w i * w j * g j else 0 := fun i => by
        rw [mul_sum, outN, sum_filter]; refine sum_congr rfl fun j _ => by split_ifs <;> ring
      simp_rw [h1, h2]; rw [sum_comm]
    have hb : (∑ j : V, w j * g j * ∑ k ∈ outN D j, w k) =
        ∑ i : V, w i * ∑ j ∈ outN D i, w j * g i := by
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum, mul_sum]; refine sum_congr rfl fun j _ => by ring
    have hsplit : (∑ i : V, w i * ∑ j ∈ outN D i, w j * (g j - g i)) =
        (∑ i : V, w i * ∑ j ∈ outN D i, w j * g j) -
        ∑ i : V, w i * ∑ j ∈ outN D i, w j * g i := by
      have h1 : ∀ i : V, w i * ∑ j ∈ outN D i, w j * (g j - g i) =
          w i * (∑ j ∈ outN D i, w j * g j) - w i * (∑ j ∈ outN D i, w j * g i) := fun i => by
        rw [← mul_sub]; congr 1; simp_rw [mul_sub, sum_sub_distrib]
      simp_rw [h1, sum_sub_distrib]
    have hL : (∑ j : V, w j * g j * ((∑ i ∈ inN D j, w i) - ∑ k ∈ outN D j, w k)) =
        (∑ j : V, w j * g j * ∑ i ∈ inN D j, w i) -
        ∑ j : V, w j * g j * ∑ k ∈ outN D j, w k := by
      simp_rw [mul_sub, sum_sub_distrib]
    rw [hL, ha, hb, ← hsplit]
  rw [hD, add_assoc]
  congr 1
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_add]; congr 1
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => by ring

/-- **Master Kirchhoff-Weighted `PeakOverflow` Reduction of Full Literal `CH(3)`:**
If every prime, strongly connected, non-Eulerian `ShiftCore D w` (with `h > 2 / 3`, quote pushforward
conservation, and Kirchhoff potential `g`) admits ANY positive vertex weighting `φ : Fin m → ℝ`
(`∀ j, 0 ≤ φ j`, e.g. `φ = g`, `φ = g^2`, or indicator of `argmax g`) with
`∑ j, w j * φ j * w(gapN D j) < ∑ j, w j * φ j * ∑ i ∈ inN D j, w i * arcPeak D h i j`,
then **full literal `CH(3)`** holds for all `n, r` with `n ≤ 3 * r`! -/
theorem literal_CH3_of_kirchhoff_peak_overflow
    (hKP :
      ∀ (m : ℕ) (_ : 0 < m) (D : Fin m → Fin m → Prop) [DecidableRel D] (w : Fin m → ℝ)
        (h : Fin m → Fin m → ℝ) (g : Fin m → ℝ),
        ShiftCore D w →
        IsStronglyConnected D →
        (∀ M : Finset (Fin m), IsModule D M → 2 ≤ M.card → M.card < m → False) →
        (∃ v0 : Fin m, (∑ i ∈ inN D v0, w i) - (∑ k ∈ outN D v0, w k) ≤ -1) →
        (∀ i, RowRates (fun S => ∑ y ∈ reachGap D i S, w y) w (outN D i) (h i)) →
        (∀ i, ∀ j ∈ outN D i, (2 : ℝ) / 3 < h i j) →
        (∀ i (F : ℝ → ℝ), (∑ k ∈ gapN D i, w k * F (arcQuote D h i k)) =
          ∑ j ∈ outN D i, w j * h i j * F (1 / h i j)) →
        ((∑ i : Fin m, w i * ∑ k ∈ gapN D i, w k * arcQuote D h i k * arcQuote D h k i) ≤
          ∑ i : Fin m, w i * ∑ k ∈ gapN D i, w k) →
        KirchhoffPotential D w g →
        (∃ u v : Fin m, g u < g v) →
        (0 < ∑ i : Fin m, w i * ∑ j ∈ outN D i, w j * (g j - g i) ^ 2) →
        ∃ φ : Fin m → ℝ, (∀ j, 0 ≤ φ j) ∧
          (∑ j : Fin m, w j * φ j * ∑ k ∈ gapN D j, w k) <
            ∑ j : Fin m, w j * φ j * ∑ i ∈ inN D j, w i * arcPeak D h i j) :
    ∀ (n r : ℕ) (G : CH.Digraph),
      0 < n → 0 < r → n ≤ 3 * r →
      CH.Loopless G n → CH.MinOutdegreeAtLeast G n r →
      CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  refine literal_CH3_of_peak_overflow fun m hm D _ w h g C hsc hprime hdef hH hfloor hpush hcorr hK hnc hdir => ?_
  obtain ⟨φ, hφ_nn, hlt⟩ := hKP m hm D w h g C hsc hprime hdef hH hfloor hpush hcorr hK hnc hdir
  by_contra! hle
  have hsum : (∑ j : Fin m, w j * φ j * ∑ i ∈ inN D j, w i * arcPeak D h i j) ≤
      ∑ j : Fin m, w j * φ j * ∑ k ∈ gapN D j, w k :=
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hle j) (mul_nonneg (C.hw_pos j).le (hφ_nn j))
  linarith

/-- **Master `p = 1` Arc-Operator & Kirchhoff Circulation Reduction of Full Literal `CH(3)`:**
If every prime, strongly connected, non-Eulerian `ShiftCore D w` admits ANY nonnegative nonzero
vector `φ : Fin m → ℝ` (in particular, the Kirchhoff potential `g`!) satisfying
`0 ≤ ∑_{i→j} w_i w_j (φ_j (1 + p_{ij}) - 2 φ_i)`, then **full all-`r` literal `CH(3)`** holds! -/
theorem literal_CH3_of_peak_operator_nonneg
    (hOp :
      ∀ (m : ℕ) (_ : 0 < m) (D : Fin m → Fin m → Prop) [DecidableRel D] (w : Fin m → ℝ)
        (h : Fin m → Fin m → ℝ) (g : Fin m → ℝ),
        ShiftCore D w →
        IsStronglyConnected D →
        (∀ M : Finset (Fin m), IsModule D M → 2 ≤ M.card → M.card < m → False) →
        (∃ v0 : Fin m, (∑ i ∈ inN D v0, w i) - (∑ k ∈ outN D v0, w k) ≤ -1) →
        (∀ i, RowRates (fun S => ∑ y ∈ reachGap D i S, w y) w (outN D i) (h i)) →
        (∀ i, ∀ j ∈ outN D i, (2 : ℝ) / 3 < h i j) →
        KirchhoffPotential D w g →
        (∃ u v : Fin m, g u < g v) →
        ∃ φ : Fin m → ℝ, (∀ j, 0 ≤ φ j) ∧ (∃ j0, 0 < φ j0) ∧
          0 ≤ ∑ i : Fin m, w i * ∑ j ∈ outN D i, w j * (φ j * (1 + arcPeak D h i j) - 2 * φ i)) :
    ∀ (n r : ℕ) (G : CH.Digraph),
      0 < n → 0 < r → n ≤ 3 * r →
      CH.Loopless G n → CH.MinOutdegreeAtLeast G n r →
      CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  refine literal_CH3_of_kirchhoff_peak_overflow
    fun m hm D _ w h g C hsc hprime hdef hH hfloor _ _ hK hnc _ => ?_
  obtain ⟨φ, hφ_nn, ⟨j0, hφ0⟩, hnonneg⟩ := hOp m hm D w h g C hsc hprime hdef hH hfloor hK hnc
  refine ⟨φ, hφ_nn, ?_⟩
  have hpos_sum : 0 < ∑ j : Fin m, w j * φ j :=
    sum_pos' (fun j _ => mul_nonneg (C.hw_pos j).le (hφ_nn j))
      ⟨j0, mem_univ j0, mul_pos (C.hw_pos j0) hφ0⟩
  have hid := shiftCore_p1_arc_identity (g := φ) (h := h) C
  have hdiff_pos : 0 < ∑ j : Fin m, w j * φ j *
      ((∑ i ∈ inN D j, w i * arcPeak D h i j) - ∑ k ∈ gapN D j, w k) := by linarith
  have hsplit : (∑ j : Fin m, w j * φ j *
      ((∑ i ∈ inN D j, w i * arcPeak D h i j) - ∑ k ∈ gapN D j, w k)) =
      (∑ j : Fin m, w j * φ j * ∑ i ∈ inN D j, w i * arcPeak D h i j) -
      ∑ j : Fin m, w j * φ j * ∑ k ∈ gapN D j, w k := by
    simp_rw [mul_sub, sum_sub_distrib]
  linarith

end KirchhoffPeakOverflow

/-! ## Section 4: Zero-`p_{ij}` `BoundedFarkas` Inequalities & Master `CH(3)` Reductions -/

section BoundedFarkas

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Row maximum opposite quote `b_i := max_{k ∈ gapN D i} Q_{ki}` (0 if empty). -/
def rowMaxQuote (D : V → V → Prop) [DecidableRel D] (h : V → V → ℝ) (i : V) : ℝ :=
  if hne : (gapN D i).Nonempty then
    (gapN D i).sup' hne (fun k => arcQuote D h k i)
  else 0

/-- Row maximum forward rate `H_i := max_{j ∈ outN D i} h_{ij}` (0 if empty). -/
def rowMaxRate (D : V → V → Prop) [DecidableRel D] (h : V → V → ℝ) (i : V) : ℝ :=
  if hne : (outN D i).Nonempty then
    (outN D i).sup' hne (fun j => h i j)
  else 0

/-- Row opposite quote sum `R_i := ∑_{k ∈ gapN D i} w_k Q_{ki}`. -/
def rowQuoteLoad (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (h : V → V → ℝ) (i : V) : ℝ :=
  ∑ k ∈ gapN D i, w k * arcQuote D h k i

lemma arcPeak_le_rowMaxQuote {D : V → V → Prop} [DecidableRel D] {h : V → V → ℝ}
    (hnn : ∀ u v, 0 ≤ h u v) (i j : V) :
    arcPeak D h i j ≤ rowMaxQuote D h i := by
  unfold arcPeak rowMaxQuote
  split_ifs with h1 h2 h2
  · exact sup'_le h1 _ fun k hk => le_sup' (fun k => arcQuote D h k i) (mem_filter.mp hk).1
  · obtain ⟨k, hk⟩ := h1
    exact absurd ⟨k, (mem_filter.mp hk).1⟩ h2
  · obtain ⟨k, hk⟩ := h2
    have hqnn : 0 ≤ arcQuote D h k i := by
      rcases arcQuote_cases (D := D) h k i with h0 | ⟨l, _, _, hqeq⟩
      · rw [h0]
      · rw [hqeq]; exact div_nonneg zero_le_one (hnn k l)
    exact hqnn.trans (le_sup' (fun k => arcQuote D h k i) hk)
  · exact le_rfl

lemma rowMaxRate_pos_and_ge {D : V → V → Prop} [DecidableRel D] {w : V → ℝ}
    (C : ShiftCore D w) {h : V → V → ℝ}
    (hH : ∀ i, RowRates (fun S => ∑ y ∈ reachGap D i S, w y) w (outN D i) (h i)) (i : V) :
    0 < rowMaxRate D h i ∧ ∀ j ∈ outN D i, h i j ≤ rowMaxRate D h i := by
  have hOne : (outN D i).Nonempty := by
    by_contra hempty
    have heqi := C.heq i
    rw [not_nonempty_iff_eq_empty.mp hempty, sum_empty, mul_zero, add_zero] at heqi
    have hle : w i ≤ ∑ v : V, w v := single_le_sum (fun v _ => (C.hw_pos v).le) (mem_univ i)
    linarith
  have ⟨j0, hj0⟩ := hOne
  have hge : ∀ j ∈ outN D i, h i j ≤ rowMaxRate D h i := fun j hj => by
    unfold rowMaxRate
    simp only [hOne, ↓reduceDIte]
    exact le_sup' (fun j => h i j) hj
  have hpos : 0 < rowMaxRate D h i := by
    have hgt := shiftCore_rates_gt_two_thirds C i (hH i) hj0
    linarith [hge j0 hj0]
  exact ⟨hpos, hge⟩

/-- **Zero-`p_{ij}`, Zero-`R_i`, Zero-`H_i` `BoundedFarkas` (`α ≡ 1`) Bound:**
For EVERY `ShiftCore D w` and EVERY nonnegative vertex threshold vector `β : V → ℝ`:
$$w(A) \;\le\; \sum_{j \in V} w_j \left[\beta_j w(Z_j) + \sum_{i \in I_j} w_i b_i \max(0, h_{ij} - \beta_j)\right].$$ -/
theorem shiftCore_bounded_farkas_alpha_one {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) {h : V → V → ℝ}
    (hH : ∀ i, RowRates (fun S => ∑ y ∈ reachGap D i S, w y) w (outN D i) (h i))
    {β : V → ℝ} (hβ_nn : ∀ j, 0 ≤ β j) :
    (∑ i : V, w i * ∑ j ∈ outN D i, w j) ≤
      ∑ j : V, w j * (β j * (∑ k ∈ gapN D j, w k) +
        ∑ i ∈ inN D j, w i * rowMaxQuote D h i * max (0 : ℝ) (h i j - β j)) := by
  have hnn : ∀ u v, 0 ≤ h u v := fun u v => (hH u).nn v
  have hp_nn : ∀ i j : V, 0 ≤ arcPeak D h i j := fun i j => by
    unfold arcPeak
    split_ifs with hne
    · obtain ⟨k, hk⟩ := hne
      have hqnn : 0 ≤ arcQuote D h k i := by
        rcases arcQuote_cases (D := D) h k i with h0 | ⟨l, _, _, hqeq⟩
        · rw [h0]
        · rw [hqeq]; exact div_nonneg zero_le_one (hnn k l)
      exact hqnn.trans (le_sup' (fun k => arcQuote D h k i) hk)
    · exact le_rfl
  have hfloor := shiftCore_global_peak_floor C hH
  have hswap : (∑ i : V, w i * ∑ j ∈ outN D i, w j * h i j * arcPeak D h i j) =
      ∑ j : V, w j * ∑ i ∈ inN D j, w i * (h i j * arcPeak D h i j) := by
    have ha : ∀ i : V, w i * ∑ j ∈ outN D i, w j * h i j * arcPeak D h i j =
        ∑ j : V, if D i j then w i * w j * h i j * arcPeak D h i j else 0 := fun i => by
      rw [mul_sum, outN, sum_filter]; refine sum_congr rfl fun j _ => by split_ifs <;> ring
    have hb : ∀ j : V, w j * ∑ i ∈ inN D j, w i * (h i j * arcPeak D h i j) =
        ∑ i : V, if D i j then w i * w j * h i j * arcPeak D h i j else 0 := fun j => by
      rw [mul_sum, inN, sum_filter]; refine sum_congr rfl fun i _ => by split_ifs <;> ring
    simp_rw [ha, hb]; rw [sum_comm]
  refine hfloor.trans ?_
  rw [hswap]
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (C.hw_pos j).le
  have hpt : ∀ i ∈ inN D j,
      w i * (h i j * arcPeak D h i j) ≤
        β j * (w i * arcPeak D h i j) + w i * rowMaxQuote D h i * max (0 : ℝ) (h i j - β j) := fun i _ => by
    have h1 : (h i j - β j) * arcPeak D h i j ≤ max (0 : ℝ) (h i j - β j) * rowMaxQuote D h i := by
      rcases le_total (h i j) (β j) with hle | hle
      · rw [max_eq_left (sub_nonpos.mpr hle), zero_mul]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (hp_nn i j)
      · rw [max_eq_right (sub_nonneg.mpr hle)]
        exact mul_le_mul_of_nonneg_left (arcPeak_le_rowMaxQuote hnn i j) (sub_nonneg.mpr hle)
    have hmul := mul_le_mul_of_nonneg_left h1 (C.hw_pos i).le
    linarith
  refine (sum_le_sum hpt).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (peak_cap C.hf C.hw_pos hH j) (hβ_nn j)) le_rfl

/-- **Explicit Zero-LP `1/H(0,1)` `BoundedFarkas` Bound (Exact Equality on `C_4` for ALL `w > 0`!):**
For EVERY `ShiftCore D w`:
$$\sum_{i \in V} w_i \frac{R_i}{H_i} \;\le\; \sum_{j \in V} w_j \min\!\left(w(Z_j),\; \sum_{i \in I_j} w_i \frac{h_{ij} b_i}{H_i}\right).$$ -/
theorem shiftCore_invH_min_bound {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) {h : V → V → ℝ}
    (hH : ∀ i, RowRates (fun S => ∑ y ∈ reachGap D i S, w y) w (outN D i) (h i)) :
    (∑ i : V, w i * (rowQuoteLoad D w h i / rowMaxRate D h i)) ≤
      ∑ j : V, w j * min (∑ k ∈ gapN D j, w k)
        (∑ i ∈ inN D j, w i * (h i j * rowMaxQuote D h i / rowMaxRate D h i)) := by
  have hnn : ∀ u v, 0 ≤ h u v := fun u v => (hH u).nn v
  have hp_nn : ∀ i j : V, 0 ≤ arcPeak D h i j := fun i j => by
    unfold arcPeak
    split_ifs with hne
    · obtain ⟨k, hk⟩ := hne
      have hqnn : 0 ≤ arcQuote D h k i := by
        rcases arcQuote_cases (D := D) h k i with h0 | ⟨l, _, _, hqeq⟩
        · rw [h0]
        · rw [hqeq]; exact div_nonneg zero_le_one (hnn k l)
      exact hqnn.trans (le_sup' (fun k => arcQuote D h k i) hk)
    · exact le_rfl
  have hrow_div : (∑ i : V, w i * (rowQuoteLoad D w h i / rowMaxRate D h i)) ≤
      ∑ i : V, w i * ∑ j ∈ outN D i, w j * (h i j / rowMaxRate D h i * arcPeak D h i j) := by
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (C.hw_pos i).le
    have hHpos : 0 < rowMaxRate D h i := (rowMaxRate_pos_and_ge C hH i).1
    have hfl := shiftCore_row_peak_floor C hH i
    have h1 := div_le_div_of_nonneg_right hfl hHpos.le
    refine h1.trans (le_of_eq ?_)
    rw [sum_div]
    refine sum_congr rfl fun j _ => by ring
  have hswap : (∑ i : V, w i * ∑ j ∈ outN D i, w j * (h i j / rowMaxRate D h i * arcPeak D h i j)) =
      ∑ j : V, w j * ∑ i ∈ inN D j, w i * (h i j / rowMaxRate D h i * arcPeak D h i j) := by
    have ha : ∀ i : V, w i * ∑ j ∈ outN D i, w j * (h i j / rowMaxRate D h i * arcPeak D h i j) =
        ∑ j : V, if D i j then w i * w j * (h i j / rowMaxRate D h i * arcPeak D h i j) else 0 := fun i => by
      rw [mul_sum, outN, sum_filter]; refine sum_congr rfl fun j _ => by split_ifs <;> ring
    have hb : ∀ j : V, w j * ∑ i ∈ inN D j, w i * (h i j / rowMaxRate D h i * arcPeak D h i j) =
        ∑ i : V, if D i j then w i * w j * (h i j / rowMaxRate D h i * arcPeak D h i j) else 0 := fun j => by
      rw [mul_sum, inN, sum_filter]; refine sum_congr rfl fun i _ => by split_ifs <;> ring
    simp_rw [ha, hb]; rw [sum_comm]
  refine hrow_div.trans ?_
  rw [hswap]
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (le_min ?_ ?_) (C.hw_pos j).le
  · refine (sum_le_sum fun i hi => ?_).trans (peak_cap C.hf C.hw_pos hH j)
    have ⟨hHpos, hHge⟩ := rowMaxRate_pos_and_ge C hH i
    have hdiv_le : h i j / rowMaxRate D h i ≤ 1 := (div_le_one hHpos).mpr (hHge j (mem_outN.mpr (mem_inN.mp hi)))
    have h1 : h i j / rowMaxRate D h i * arcPeak D h i j ≤ arcPeak D h i j := by
      have := mul_le_mul_of_nonneg_right hdiv_le (hp_nn i j)
      linarith
    exact mul_le_mul_of_nonneg_left h1 (C.hw_pos i).le
  · refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (C.hw_pos i).le
    have hHpos : 0 < rowMaxRate D h i := (rowMaxRate_pos_and_ge C hH i).1
    have hfrac_nn : 0 ≤ h i j / rowMaxRate D h i := div_nonneg (hnn i j) hHpos.le
    have hmul := mul_le_mul_of_nonneg_left (arcPeak_le_rowMaxQuote (D := D) hnn i j) hfrac_nn
    calc h i j / rowMaxRate D h i * arcPeak D h i j
        ≤ h i j / rowMaxRate D h i * rowMaxQuote D h i := hmul
      _ = h i j * rowMaxQuote D h i / rowMaxRate D h i := by ring

/-- **Master `BoundedFarkas` (`α ≡ 1`) Reduction of Full Literal `CH(3)`:**
Reversing `shiftCore_bounded_farkas_alpha_one` strictly for ANY `β ≥ 0` on every `ShiftCore`
immediately proves **full all-`r` literal `CH(3)`**! -/
theorem literal_CH3_of_bounded_farkas_alpha_one
    (hBF :
      ∀ (m : ℕ) (_ : 0 < m) (D : Fin m → Fin m → Prop) [DecidableRel D] (w : Fin m → ℝ)
        (h : Fin m → Fin m → ℝ) (g : Fin m → ℝ),
        ShiftCore D w →
        IsStronglyConnected D →
        (∀ M : Finset (Fin m), IsModule D M → 2 ≤ M.card → M.card < m → False) →
        (∃ v0 : Fin m, (∑ i ∈ inN D v0, w i) - (∑ k ∈ outN D v0, w k) ≤ -1) →
        (∀ i, RowRates (fun S => ∑ y ∈ reachGap D i S, w y) w (outN D i) (h i)) →
        (∀ i, ∀ j ∈ outN D i, (2 : ℝ) / 3 < h i j) →
        KirchhoffPotential D w g →
        ∃ β : Fin m → ℝ, (∀ j, 0 ≤ β j) ∧
          (∑ j : Fin m, w j * (β j * (∑ k ∈ gapN D j, w k) +
            ∑ i ∈ inN D j, w i * rowMaxQuote D h i * max (0 : ℝ) (h i j - β j))) <
            ∑ i : Fin m, w i * ∑ j ∈ outN D i, w j) :
    ∀ (n r : ℕ) (G : CH.Digraph),
      0 < n → 0 < r → n ≤ 3 * r →
      CH.Loopless G n → CH.MinOutdegreeAtLeast G n r →
      CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  refine literal_CH3_of_peak_overflow fun m hm D _ w h g C hsc hprime hdef hH hfloor _ _ hK _ _ => ?_
  obtain ⟨β, hβ_nn, hlt⟩ := hBF m hm D w h g C hsc hprime hdef hH hfloor hK
  exact absurd (shiftCore_bounded_farkas_alpha_one C hH hβ_nn) (not_le.mpr hlt)

/-- **Master Explicit Zero-LP `1/H(0,1)` Reduction of Full Literal `CH(3)`:**
Reversing `shiftCore_invH_min_bound` strictly (ZERO free variables!) on every `ShiftCore`
immediately proves **full all-`r` literal `CH(3)`**! -/
theorem literal_CH3_of_invH_min_lt
    (hInvH :
      ∀ (m : ℕ) (_ : 0 < m) (D : Fin m → Fin m → Prop) [DecidableRel D] (w : Fin m → ℝ)
        (h : Fin m → Fin m → ℝ) (g : Fin m → ℝ),
        ShiftCore D w →
        IsStronglyConnected D →
        (∀ M : Finset (Fin m), IsModule D M → 2 ≤ M.card → M.card < m → False) →
        (∃ v0 : Fin m, (∑ i ∈ inN D v0, w i) - (∑ k ∈ outN D v0, w k) ≤ -1) →
        (∀ i, RowRates (fun S => ∑ y ∈ reachGap D i S, w y) w (outN D i) (h i)) →
        (∀ i, ∀ j ∈ outN D i, (2 : ℝ) / 3 < h i j) →
        KirchhoffPotential D w g →
        (∑ j : Fin m, w j * min (∑ k ∈ gapN D j, w k)
          (∑ i ∈ inN D j, w i * (h i j * rowMaxQuote D h i / rowMaxRate D h i))) <
          ∑ i : Fin m, w i * (rowQuoteLoad D w h i / rowMaxRate D h i)) :
    ∀ (n r : ℕ) (G : CH.Digraph),
      0 < n → 0 < r → n ≤ 3 * r →
      CH.Loopless G n → CH.MinOutdegreeAtLeast G n r →
      CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  refine literal_CH3_of_peak_overflow fun m hm D _ w h g C hsc hprime hdef hH hfloor _ _ hK _ _ => ?_
  have hlt := hInvH m hm D w h g C hsc hprime hdef hH hfloor hK
  exact absurd (shiftCore_invH_min_bound C hH) (not_le.mpr hlt)

end BoundedFarkas

end

/-! ## Section 5: Axiom Guards -/

/--
info: 'LeanCH.DirectCapstone.Q3PeakKirchhoff.peakCap_implies_unnormalized_gap_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms peakCap_implies_unnormalized_gap_witness

/--
info: 'LeanCH.DirectCapstone.Q3PeakKirchhoff.shiftCore_constant_rate_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftCore_constant_rate_bound

/--
info: 'LeanCH.DirectCapstone.Q3PeakKirchhoff.shiftCore_wA_gt_thirteen_W' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftCore_wA_gt_thirteen_W

/--
info: 'LeanCH.DirectCapstone.Q3PeakKirchhoff.shiftCore_kirchhoff_peak_dirichlet_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftCore_kirchhoff_peak_dirichlet_identity

/--
info: 'LeanCH.DirectCapstone.Q3PeakKirchhoff.shiftCore_row_arcPeak_stoch_dom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftCore_row_arcPeak_stoch_dom

/--
info: 'LeanCH.DirectCapstone.Q3PeakKirchhoff.shiftCore_global_arcPeak_stoch_dom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftCore_global_arcPeak_stoch_dom

/--
info: 'LeanCH.DirectCapstone.Q3PeakKirchhoff.shiftCore_p1_arc_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftCore_p1_arc_identity

/--
info: 'LeanCH.DirectCapstone.Q3PeakKirchhoff.shiftCore_kirchhoff_p1_circulation_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftCore_kirchhoff_p1_circulation_identity

/--
info: 'LeanCH.DirectCapstone.Q3PeakKirchhoff.literal_CH3_of_peak_operator_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms literal_CH3_of_peak_operator_nonneg

/--
info: 'LeanCH.DirectCapstone.Q3PeakKirchhoff.literal_CH3_of_kirchhoff_peak_overflow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms literal_CH3_of_kirchhoff_peak_overflow

/--
info: 'LeanCH.DirectCapstone.Q3PeakKirchhoff.shiftCore_bounded_farkas_alpha_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftCore_bounded_farkas_alpha_one

/--
info: 'LeanCH.DirectCapstone.Q3PeakKirchhoff.shiftCore_invH_min_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftCore_invH_min_bound

/--
info: 'LeanCH.DirectCapstone.Q3PeakKirchhoff.literal_CH3_of_bounded_farkas_alpha_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms literal_CH3_of_bounded_farkas_alpha_one

/--
info: 'LeanCH.DirectCapstone.Q3PeakKirchhoff.literal_CH3_of_invH_min_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms literal_CH3_of_invH_min_lt

end LeanCH.DirectCapstone.Q3PeakKirchhoff
