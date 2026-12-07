import checkpoints.subdiagonal.BallWalkCH45

/-!
# Universal All-`q` Ball-Walk Discharging Theorem, `peel_q_plus_2_le_one`, & Unconditional `CHdegAt 5 6`
(`checkpoints/subdiagonal/BallWalkAllQ.lean`)

Extends `BallWalkCH45.lean` to ALL `q ≥ 4` (both even `q = 2b` and odd `q = 2b + 1`), with ZERO
bi-regularity assumptions:

1. **`ballWalk_asymm_order_lower` (ALL `q = a + b`, ALL `M₁, M₂ > 0`):**
   Unifies even and odd cutoffs:
   `1 + M₁ + M₂ + ∑ v ∈ V, μ v * ((|P(v, b)| - M₂) + M₁ * log(|P(v, a)| / M₁)) ≤ |V|`.
2. **Theorem D (`ballWalk_fan_potential_chdegAt`, ALL `q ≥ 4`, EVEN AND ODD!):**
   With the **1-value nonnegative potential** `φ(v) = (q - 1) · 1_{fanN}(v)`, EVERY `q`-free
   digraph satisfying the fan-count puncture floors
   - `v ∉ fanN`: `|P(v, b)| ≥ M_b - c`, `|P(v, b_hi)| ≥ M_hi - c`, `|P(v, b) ∩ fanN| ≥ (q + 1) * c`,
   - `w ∈ fanN`: `|P(w, b)| ≥ M_b + (b - 1) - c`, `|P(w, b_hi)| ≥ M_hi + (b_hi - 1) - c`,
     `|P(w, b) ∩ fanN| ≥ b + (q + 1) * c`
   (for some `c ≤ b_hi / 2`, where `b = q / 2`, `b_hi = q - b`) satisfies strictly
   `-1 < ψ(v) + (K_b φ)(v) - φ(v)` at EVERY `v ∈ V`, proving unconditionally **`q * (q + 1) < V.card`**!
   Zero `-β` penalty on `bad`, zero crossing point as `q → ∞`!
3. **`peel_q_plus_2_le_one` (ALL `q ≥ 2`, `2 ≤ h ≤ q + 2`):**
   Every `q`-free subset `N` of size `q + 2` admits `S ⊆ N` of size `h` sending at most `1`
   cross-arc into `N \ S` (sharpening `peelCap q (q + 2)` from `2` down to `1`!).
4. **Unconditional Analytic `CHdegAt 5 6` (`chdegAt_5_6_analytic`):**
   Every nonempty `5`-free `6`-out-regular digraph (NO bi-regularity!) satisfies `30 < V.card`,
   proved as a direct instantiation of Theorem D (`q = 5`)!
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.Subdiagonal

open Finset Filter Topology
open LeanCH.BR.BRq2 LeanCH.BR.BRq3 LeanCH.AboveDiagonal LeanCH.Results

/-! ### 1. Asymmetric All-`q` Ball-Walk Order Lower Bound (`q = a + b`) -/

/-- **Asymmetric Ball-Walk Order Lower Bound (ALL `q = a + b`, ALL `M₁, M₂ > 0`):**
For any `1 ≤ a`, `1 ≤ b`, `free : QFree D V (a + b)`, and stationary probability measure `μ` of
`ballKernel D V a`:
`1 + M₁ + M₂ + ∑ v ∈ V, μ v * ((|P(v, b)| - M₂) + M₁ * log(|P(v, a)| / M₁)) ≤ V.card`! -/
theorem ballWalk_asymm_order_lower {D : CH.Digraph} {V : Finset ℕ} {a b : ℕ} {M₁ M₂ : ℝ} {μ : ℕ → ℝ}
    (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hM₁pos : 0 < M₁) (free : QFree D V (a + b))
    (hppos : ∀ v ∈ V, 0 < (puncture D V v a).card)
    (hnn : ∀ v ∈ V, 0 ≤ μ v) (hsum : ∑ v ∈ V, μ v = 1)
    (hstat : ∀ w ∈ V, μ w = ∑ v ∈ V, μ v * ballKernel D V a v w) :
    1 + M₁ + M₂ + ∑ v ∈ V, μ v *
        ((((puncture D V v b).card : ℝ) - M₂) + M₁ * Real.log (((puncture D V v a).card : ℝ) / M₁)) ≤
      (V.card : ℝ) := by
  classical
  have hpair : ∀ u ∈ V,
      1 + ((puncture D V u b).card : ℝ) + ((revPuncture D V u a).card : ℝ) ≤ (V.card : ℝ) := by
    intro u hu
    have hu_notPb : u ∉ puncture D V u b := by
      intro hm
      obtain ⟨j, hj, hju⟩ := mem_biUnion.mp hm
      have hj1 := (mem_Icc.mp hj).1
      have hj2 := (mem_Icc.mp hj).2
      rw [bfs_pos (by omega)] at hju
      obtain ⟨_, m, hm_le, w⟩ := mem_ball.mp (Finset.mem_sdiff.mp hju).1
      have hm_pos : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        subst hm0
        exact (Finset.mem_sdiff.mp hju).2 (mem_ball.mpr ⟨hu, 0, Nat.zero_le _, .refl u⟩)
      exact free u m hm_pos (by omega) w
    have hu_notRa : u ∉ revPuncture D V u a := by
      intro hm
      have hpu := (mem_filter.mp hm).2
      obtain ⟨j, hj, hju⟩ := mem_biUnion.mp hpu
      have hj1 := (mem_Icc.mp hj).1
      have hj2 := (mem_Icc.mp hj).2
      rw [bfs_pos (by omega)] at hju
      obtain ⟨_, m, hm_le, w⟩ := mem_ball.mp (Finset.mem_sdiff.mp hju).1
      have hm_pos : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        subst hm0
        exact (Finset.mem_sdiff.mp hju).2 (mem_ball.mpr ⟨hu, 0, Nat.zero_le _, .refl u⟩)
      exact free u m hm_pos (by omega) w
    have hdisj : Disjoint (puncture D V u b) (revPuncture D V u a) := by
      apply disjoint_left.mpr
      intro v hvP hvR
      have hvV : v ∈ V := puncture_sub hu hvP
      have h1 : ∃ m1, 1 ≤ m1 ∧ m1 ≤ b ∧ Walk D V u v m1 := by
        obtain ⟨j, hj, hjv⟩ := mem_biUnion.mp hvP
        have hj1 := (mem_Icc.mp hj).1
        have hj2 := (mem_Icc.mp hj).2
        rw [bfs_pos (by omega)] at hjv
        obtain ⟨_, m1, hm1_le, w1⟩ := mem_ball.mp (Finset.mem_sdiff.mp hjv).1
        have hm1_pos : 1 ≤ m1 := by
          by_contra h0
          have hm0 : m1 = 0 := by omega
          subst hm0
          exact (Finset.mem_sdiff.mp hjv).2 (mem_ball.mpr ⟨hvV, 0, Nat.zero_le _, w1⟩)
        exact ⟨m1, hm1_pos, by omega, w1⟩
      have h2 : ∃ m2, 1 ≤ m2 ∧ m2 ≤ a ∧ Walk D V v u m2 := by
        have hpu := (mem_filter.mp hvR).2
        obtain ⟨j, hj, hju⟩ := mem_biUnion.mp hpu
        have hj1 := (mem_Icc.mp hj).1
        have hj2 := (mem_Icc.mp hj).2
        rw [bfs_pos (by omega)] at hju
        obtain ⟨_, m2, hm2_le, w2⟩ := mem_ball.mp (Finset.mem_sdiff.mp hju).1
        have hm2_pos : 1 ≤ m2 := by
          by_contra h0
          have hm0 : m2 = 0 := by omega
          subst hm0
          exact (Finset.mem_sdiff.mp hju).2 (mem_ball.mpr ⟨hu, 0, Nat.zero_le _, w2⟩)
        exact ⟨m2, hm2_pos, by omega, w2⟩
      obtain ⟨m1, hm1, hm1b, w1⟩ := h1
      obtain ⟨m2, hm2, hm2a, w2⟩ := h2
      exact free u (m1 + m2) (by omega) (by omega) (w1.append w2)
    have hsub : insert u (puncture D V u b ∪ revPuncture D V u a) ⊆ V :=
      insert_subset hu (union_subset (puncture_sub hu) (filter_subset _ V))
    have hc := card_le_card hsub
    rw [card_insert_of_notMem (by simp [hu_notPb, hu_notRa]), card_union_of_disjoint hdisj] at hc
    exact_mod_cast (show 1 + (puncture D V u b).card + (revPuncture D V u a).card ≤ V.card by omega)
  have havg : 1 + (∑ u ∈ V, μ u * ((puncture D V u b).card : ℝ)) +
      (∑ u ∈ V, μ u * ((revPuncture D V u a).card : ℝ)) ≤ (V.card : ℝ) := by
    have h1 := sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hpair u hu) (hnn u hu)
    simp only [mul_add, mul_one, sum_add_distrib, ← sum_mul, hsum, one_mul] at h1
    linarith only [h1]
  have hrev_lb : M₁ + M₁ * ∑ w ∈ V, μ w * Real.log (((revPuncture D V w a).card : ℝ) / M₁) ≤
      ∑ w ∈ V, μ w * ((revPuncture D V w a).card : ℝ) := by
    have hpt : ∀ w ∈ V,
        M₁ * μ w + M₁ * (μ w * Real.log (((revPuncture D V w a).card : ℝ) / M₁)) ≤
          μ w * ((revPuncture D V w a).card : ℝ) := by
      intro w hw
      by_cases hμw : μ w = 0
      · simp [hμw]
      · have hμw_pos : 0 < μ w := lt_of_le_of_ne (hnn w hw) (Ne.symm hμw)
        have hrev_pos : 0 < (revPuncture D V w a).card := by
          by_contra h0
          have hemp : revPuncture D V w a = ∅ := card_eq_zero.mp (by omega)
          have hst := hstat w hw
          have hzero : ∑ v ∈ V, μ v * ballKernel D V a v w = 0 := by
            refine sum_eq_zero fun v hv => ?_
            have hnot : w ∉ puncture D V v a := fun hm => by
              have : v ∈ revPuncture D V w a := mem_filter.mpr ⟨hv, hm⟩
              rw [hemp] at this; exact notMem_empty v this
            unfold ballKernel; simp [hnot]
          rw [hzero] at hst; linarith
        have hrevR : (0 : ℝ) < ((revPuncture D V w a).card : ℝ) := Nat.cast_pos.mpr hrev_pos
        have hlog := Real.log_le_sub_one_of_pos (div_pos hrevR hM₁pos)
        have hmul := mul_le_mul_of_nonneg_left hlog (mul_pos hM₁pos hμw_pos).le
        have hrhs : M₁ * μ w * (((revPuncture D V w a).card : ℝ) / M₁ - 1) =
            μ w * ((revPuncture D V w a).card : ℝ) - M₁ * μ w := by
          field_simp [hM₁pos.ne']
        linarith only [hmul, hrhs]
    have hs := sum_le_sum hpt
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hsum, mul_one] at hs
    exact hs
  have hKL := ballWalk_log_rev_ge hppos hnn hstat
  have hlog_div : ∑ v ∈ V, μ v * Real.log (((puncture D V v a).card : ℝ) / M₁) ≤
      ∑ w ∈ V, μ w * Real.log (((revPuncture D V w a).card : ℝ) / M₁) := by
    have hL : ∀ v ∈ V, μ v * Real.log (((puncture D V v a).card : ℝ) / M₁) =
        μ v * Real.log ((puncture D V v a).card : ℝ) - μ v * Real.log M₁ := by
      intro v hv
      rw [Real.log_div (Nat.cast_pos.mpr (hppos v hv)).ne' hM₁pos.ne']; ring
    have hR : ∀ w ∈ V, μ w * Real.log (((revPuncture D V w a).card : ℝ) / M₁) =
        μ w * Real.log ((revPuncture D V w a).card : ℝ) - μ w * Real.log M₁ := by
      intro w hw
      by_cases hμw : μ w = 0
      · simp [hμw]
      · have hμw_pos : 0 < μ w := lt_of_le_of_ne (hnn w hw) (Ne.symm hμw)
        have hrev_pos : 0 < (revPuncture D V w a).card := by
          by_contra h0
          have hemp : revPuncture D V w a = ∅ := card_eq_zero.mp (by omega)
          have hst := hstat w hw
          have hzero : ∑ v ∈ V, μ v * ballKernel D V a v w = 0 := by
            refine sum_eq_zero fun v hv => ?_
            have hnot : w ∉ puncture D V v a := fun hm => by
              have : v ∈ revPuncture D V w a := mem_filter.mpr ⟨hv, hm⟩
              rw [hemp] at this; exact notMem_empty v this
            unfold ballKernel; simp [hnot]
          rw [hzero] at hst; linarith
        rw [Real.log_div (Nat.cast_pos.mpr hrev_pos).ne' hM₁pos.ne']; ring
    rw [sum_congr rfl hL, sum_congr rfl hR, sum_sub_distrib, sum_sub_distrib]
    linarith only [hKL]
  have hMlog := mul_le_mul_of_nonneg_left hlog_div hM₁pos.le
  have hexpand : ∑ v ∈ V, μ v * ((((puncture D V v b).card : ℝ) - M₂) +
        M₁ * Real.log (((puncture D V v a).card : ℝ) / M₁)) =
      (∑ v ∈ V, μ v * ((puncture D V v b).card : ℝ)) - M₂ +
        M₁ * ∑ v ∈ V, μ v * Real.log (((puncture D V v a).card : ℝ) / M₁) := by
    have hpt : ∀ v ∈ V, μ v * ((((puncture D V v b).card : ℝ) - M₂) +
          M₁ * Real.log (((puncture D V v a).card : ℝ) / M₁)) =
        μ v * ((puncture D V v b).card : ℝ) - M₂ * μ v +
          M₁ * (μ v * Real.log (((puncture D V v a).card : ℝ) / M₁)) := fun _ _ => by ring
    rw [sum_congr rfl hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hsum, mul_one]
  linarith only [havg, hrev_lb, hMlog, hexpand]

/-! ### 2. Theorem D: Universal All-`q` (`q ≥ 4`) 1-Value Fan-Potential Closure -/

/-- **Theorem D (Universal All-`q` Ball-Walk Fan-Discharging Theorem, ALL `q ≥ 4`, Even & Odd!):**
For ANY `q ≥ 4`, ANY `q`-free digraph `(D, V)` (NO bi-regularity!) and ANY subset `fanN : Finset ℕ`
satisfying the fan-count puncture floors at `b = q / 2`, `b_hi = q - q / 2`, the 1-value nonnegative
potential `φ(v) = (q - 1) · 1_{fanN}(v)` proves unconditionally **`q * (q + 1) < V.card`**! -/
theorem ballWalk_fan_potential_chdegAt {D : CH.Digraph} {V fanN : Finset ℕ} {q : ℕ}
    (hq4 : 4 ≤ q) (ne : V.Nonempty) (free : QFree D V q)
    (hppos : ∀ v ∈ V, 0 < (puncture D V v (q / 2)).card)
    (hnonfan : ∀ v ∈ V, v ∉ fanN → ∃ c : ℕ, c ≤ (q - q / 2) / 2 ∧
      (q + 1) * c ≤ (puncture D V v (q / 2) ∩ fanN).card ∧
      (q + 1) * (q / 2) - c ≤ (puncture D V v (q / 2)).card ∧
      (q + 1) * (q - q / 2) - c ≤ (puncture D V v (q - q / 2)).card)
    (hfan : ∀ w ∈ V, w ∈ fanN → ∃ c : ℕ, c ≤ (q - q / 2) / 2 ∧
      q / 2 + (q + 1) * c ≤ (puncture D V w (q / 2) ∩ fanN).card ∧
      (q + 1) * (q / 2) + (q / 2 - 1) - c ≤ (puncture D V w (q / 2)).card ∧
      (q + 1) * (q - q / 2) + (q - q / 2 - 1) - c ≤ (puncture D V w (q - q / 2)).card) :
    q * (q + 1) < V.card := by
  classical
  set b := q / 2
  set b_hi := q - b
  set r := q + 1
  set Mb : ℕ := r * b
  set Mhi : ℕ := r * b_hi
  have hb2 : 2 ≤ b := by dsimp only [b]; omega
  have hb_le : b ≤ b_hi := by dsimp only [b, b_hi]; omega
  have hq_eq : b + b_hi = q := by dsimp only [b, b_hi]; omega
  have hMsum : Mb + Mhi = q * r := by
    dsimp only [Mb, Mhi]; rw [← Nat.mul_add, hq_eq, Nat.mul_comm]
  have hMb_pos : (0 : ℝ) < (Mb : ℝ) := Nat.cast_pos.mpr (by dsimp only [Mb, r]; nlinarith)
  have hMhi_pos : (0 : ℝ) < (Mhi : ℝ) := Nat.cast_pos.mpr (by dsimp only [Mhi, r]; nlinarith)
  -- Construct stationary probability measure `μ` of `ballKernel D V b`.
  have hKnn : ∀ v ∈ V, ∀ w ∈ V, 0 ≤ ballKernel D V b v w := by
    intro v _ w _; unfold ballKernel; split_ifs
    · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
    · exact le_rfl
  have hKsum : ∀ v ∈ V, ∑ w ∈ V, ballKernel D V b v w = 1 := by
    intro v hv
    unfold ballKernel
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hflt : V.filter (fun w => w ∈ puncture D V v b) = puncture D V v b := by
      ext w; simp only [mem_filter, and_iff_right_iff_imp]; exact fun hm => puncture_sub hv hm
    have hpR : ((puncture D V v b).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hppos v hv).ne'
    rw [hflt, mul_one_div_cancel hpR]
  obtain ⟨μ, hnn, hsum, hstat⟩ := exists_markov_stationary ne hKnn hKsum
  -- 1-value nonnegative potential `φ(x) = (q - 1) · 1_{fanN}(x)`.
  let aR : ℝ := ((q - 1 : ℕ) : ℝ)
  have haR_eq : aR = (q : ℝ) - 1 := by
    dsimp only [aR]; rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  have haR_nn : (0 : ℝ) ≤ aR := Nat.cast_nonneg _
  let φ : ℕ → ℝ := fun x => if x ∈ fanN then aR else 0
  have hφ_nn : ∀ x, 0 ≤ φ x := fun x => by dsimp only [φ]; split_ifs <;> [exact haR_nn; exact le_rfl]
  have hKφ_eq : ∀ v ∈ V, ∑ w ∈ V, ballKernel D V b v w * φ w =
      (∑ x ∈ puncture D V v b, φ x) / ((puncture D V v b).card : ℝ) := by
    intro v hv
    have h1 : ∀ w ∈ V, ballKernel D V b v w * φ w =
        if w ∈ puncture D V v b then φ w / ((puncture D V v b).card : ℝ) else 0 := by
      intro w _; unfold ballKernel; split_ifs <;> ring
    rw [sum_congr rfl h1, ← sum_filter, ← sum_div]
    congr 2
    ext w; simp only [mem_filter, and_iff_right_iff_imp]; exact fun hm => puncture_sub hv hm
  have hsum_φ_lb : ∀ v ∈ V,
      ((puncture D V v b ∩ fanN).card : ℝ) * aR ≤ ∑ x ∈ puncture D V v b, φ x := by
    intro v _
    calc ((puncture D V v b ∩ fanN).card : ℝ) * aR
        = ∑ _x ∈ puncture D V v b ∩ fanN, aR := by rw [sum_const, nsmul_eq_mul]
      _ = ∑ x ∈ puncture D V v b ∩ fanN, φ x :=
          sum_congr rfl fun x hx => by dsimp only [φ]; rw [ite_eq_left (mem_inter.mp hx).2]
      _ ≤ ∑ x ∈ puncture D V v b, φ x :=
          sum_le_sum_of_subset_of_nonneg inter_subset_left fun x _ _ => hφ_nn x
  -- Pointwise strict bound `-1 < ψ(v) + (K_b φ)(v) - φ(v)` at EVERY `v ∈ V`!
  have hlocal : ∀ v ∈ V,
      (-1 : ℝ) < ((((puncture D V v b_hi).card : ℝ) - (Mhi : ℝ)) +
          (Mb : ℝ) * Real.log (((puncture D V v b).card : ℝ) / (Mb : ℝ))) +
        ((∑ w ∈ V, ballKernel D V b v w * φ w) - φ v) := by
    intro v hv
    rw [hKφ_eq v hv]
    set m := (puncture D V v b).card
    set mhi := (puncture D V v b_hi).card
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (hppos v hv)
    have hm_le_mhi : m ≤ mhi := card_le_card (puncture_mono hb_le)
    have hlog_lb : 1 - (Mb : ℝ) / (m : ℝ) ≤ Real.log ((m : ℝ) / (Mb : ℝ)) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hMb_pos hm_pos)
      have hinv : Real.log ((m : ℝ) / (Mb : ℝ)) = -Real.log ((Mb : ℝ) / (m : ℝ)) := by
        rw [← Real.log_inv, inv_div]
      linarith only [h1, hinv]
    have hK_lb : ((puncture D V v b ∩ fanN).card : ℝ) * aR / (m : ℝ) ≤
        (∑ x ∈ puncture D V v b, φ x) / (m : ℝ) :=
      div_le_div_of_nonneg_right (hsum_φ_lb v hv) hm_pos.le
    have hMbR : (Mb : ℝ) = (r : ℝ) * (b : ℝ) := by dsimp only [Mb]; push_cast; rfl
    have hMhiR : (Mhi : ℝ) = (r : ℝ) * (b_hi : ℝ) := by dsimp only [Mhi]; push_cast; rfl
    have hrR : (r : ℝ) = (q : ℝ) + 1 := by dsimp only [r]; push_cast; rfl
    have hqR : (q : ℝ) = (b : ℝ) + (b_hi : ℝ) := by exact_mod_cast hq_eq.symm
    by_cases hvf : v ∈ fanN
    · -- Case 2: `v ∈ fanN` (`φ v = aR`).
      obtain ⟨c, hc_le, hcap, hm_lo, hmhi_lo⟩ := hfan v hv hvf
      have hφv : φ v = aR := by dsimp only [φ]; rw [ite_eq_left hvf]
      have hc2_le : 2 * c ≤ b_hi := by omega
      have hK_c : (((b : ℝ) + (r : ℝ) * (c : ℝ)) * aR) / (m : ℝ) ≤
          (∑ x ∈ puncture D V v b, φ x) / (m : ℝ) := by
        have h1 : ((b : ℝ) + (r : ℝ) * (c : ℝ)) ≤ ((puncture D V v b ∩ fanN).card : ℝ) := by
          exact_mod_cast hcap
        exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 haR_nn) hm_pos.le).trans hK_lb
      have hm_lbR : (Mb : ℝ) + ((b : ℝ) - 1) - (c : ℝ) ≤ (m : ℝ) := by
        have hsub : c ≤ Mb + (b - 1) := by dsimp only [Mb, r]; nlinarith
        have hcast : ((Mb + (b - 1) - c : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_lo
        rw [Nat.cast_sub hsub, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one] at hcast
        linarith only [hcast]
      have hmhi_lbR : (Mhi : ℝ) + ((b_hi : ℝ) - 1) - (c : ℝ) ≤ (mhi : ℝ) := by
        have hsub : c ≤ Mhi + (b_hi - 1) := by dsimp only [Mhi, r]; nlinarith
        have hcast : ((Mhi + (b_hi - 1) - c : ℕ) : ℝ) ≤ (mhi : ℝ) := by exact_mod_cast hmhi_lo
        rw [Nat.cast_sub hsub, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ b_hi), Nat.cast_one] at hcast
        linarith only [hcast]
      have hbR2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb2
      have hcR0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
      have hc2R : 2 * (c : ℝ) ≤ (b_hi : ℝ) := by exact_mod_cast hc2_le
      have hnum_pos : (0 : ℝ) < (m : ℝ) * (((b_hi : ℝ) - 1 - (c : ℝ)) + (Mb : ℝ) - aR + 1) -
          (Mb : ℝ) * (Mb : ℝ) + ((b : ℝ) + (r : ℝ) * (c : ℝ)) * aR := by
        -- Coefficient of `m` is `Mb - b + 1 - c > 0`, so plug in `m ≥ Mb + b - 1 - c`!
        have hcoeff_pos : (0 : ℝ) < ((b_hi : ℝ) - 1 - (c : ℝ)) + (Mb : ℝ) - aR + 1 := by
          nlinarith only [hMbR, hrR, hqR, haR_eq, hbR2, hc2R, hb_le]
        have hstep1 : ((Mb : ℝ) + ((b : ℝ) - 1) - (c : ℝ)) *
              (((b_hi : ℝ) - 1 - (c : ℝ)) + (Mb : ℝ) - aR + 1) ≤
            (m : ℝ) * (((b_hi : ℝ) - 1 - (c : ℝ)) + (Mb : ℝ) - aR + 1) :=
          mul_le_mul_of_nonneg_right hm_lbR hcoeff_pos.le
        have hdiff : ((Mb : ℝ) + ((b : ℝ) - 1) - (c : ℝ)) *
              (((b_hi : ℝ) - 1 - (c : ℝ)) + (Mb : ℝ) - aR + 1) -
            (Mb : ℝ) * (Mb : ℝ) + ((b : ℝ) + (r : ℝ) * (c : ℝ)) * aR =
            (c : ℝ) * ((r : ℝ) * aR - 2 * (Mb : ℝ)) + (c : ℝ) * (c : ℝ) +
              (b : ℝ) * aR - ((b : ℝ) - 1) * ((b : ℝ) - 1) := by
          rw [haR_eq, hqR]; ring
        have hparity : b_hi = b ∨ b_hi = b + 1 := by dsimp only [b, b_hi]; omega
        rcases hparity with heven | hodd
        · have hbhiR : (b_hi : ℝ) = (b : ℝ) := by exact_mod_cast heven
          have h4pos : (0 : ℝ) < 4 * ((c : ℝ) * ((r : ℝ) * aR - 2 * (Mb : ℝ)) +
              (c : ℝ) * (c : ℝ) + (b : ℝ) * aR - ((b : ℝ) - 1) * ((b : ℝ) - 1)) := by
            rw [hMbR, hrR, haR_eq, hqR, hbhiR]
            have hsq : (0 : ℝ) ≤ ((b : ℝ) - 2 * (c : ℝ)) * ((b : ℝ) - 2 * (c : ℝ)) := mul_self_nonneg _
            nlinarith only [hbR2, hcR0, hc2R, hbhiR, hsq]
          linarith only [hstep1, hdiff, h4pos]
        · have hbhiR : (b_hi : ℝ) = (b : ℝ) + 1 := by exact_mod_cast hodd
          have hpos : (0 : ℝ) < (c : ℝ) * ((r : ℝ) * aR - 2 * (Mb : ℝ)) +
              (c : ℝ) * (c : ℝ) + (b : ℝ) * aR - ((b : ℝ) - 1) * ((b : ℝ) - 1) := by
            rw [hMbR, hrR, haR_eq, hqR, hbhiR]
            nlinarith only [hbR2, hcR0]
          linarith only [hstep1, hdiff, hpos]
      have hdiv_pos : (0 : ℝ) < (((b_hi : ℝ) - 1 - (c : ℝ)) +
          (Mb : ℝ) * (1 - (Mb : ℝ) / (m : ℝ)) +
          (((b : ℝ) + (r : ℝ) * (c : ℝ)) * aR) / (m : ℝ) - aR + 1) := by
        have heq : (((b_hi : ℝ) - 1 - (c : ℝ)) +
            (Mb : ℝ) * (1 - (Mb : ℝ) / (m : ℝ)) +
            (((b : ℝ) + (r : ℝ) * (c : ℝ)) * aR) / (m : ℝ) - aR + 1) =
            ((m : ℝ) * (((b_hi : ℝ) - 1 - (c : ℝ)) + (Mb : ℝ) - aR + 1) -
              (Mb : ℝ) * (Mb : ℝ) + ((b : ℝ) + (r : ℝ) * (c : ℝ)) * aR) / (m : ℝ) := by
          field_simp [hm_pos.ne']; ring
        rw [heq]; exact div_pos hnum_pos hm_pos
      have hmul_log := mul_le_mul_of_nonneg_left hlog_lb hMb_pos.le
      rw [hφv]
      linarith only [hdiv_pos, hmhi_lbR, hmul_log, hK_c]
    · -- Case 1: `v ∉ fanN` (`φ v = 0`).
      obtain ⟨c, hc_le, hcap, hm_lo, hmhi_lo⟩ := hnonfan v hv hvf
      have hφv : φ v = 0 := by dsimp only [φ]; rw [ite_eq_right hvf]
      have hc2_le : 2 * c ≤ b_hi := by omega
      have hK_c : ((r : ℝ) * (c : ℝ) * aR) / (m : ℝ) ≤
          (∑ x ∈ puncture D V v b, φ x) / (m : ℝ) := by
        have h1 : (r : ℝ) * (c : ℝ) ≤ ((puncture D V v b ∩ fanN).card : ℝ) := by exact_mod_cast hcap
        exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 haR_nn) hm_pos.le).trans hK_lb
      have hK_nn : (0 : ℝ) ≤ (∑ x ∈ puncture D V v b, φ x) / (m : ℝ) :=
        div_nonneg (sum_nonneg fun x _ => hφ_nn x) hm_pos.le
      by_cases hgood : Mhi ≤ mhi ∧ Mb ≤ m
      · -- Subcase 1a: `Mhi ≤ mhi` and `Mb ≤ m` ⇒ `ψ(v) ≥ 0` and `(K_b φ)(v) ≥ 0`.
        have hmhiR : (Mhi : ℝ) ≤ (mhi : ℝ) := by exact_mod_cast hgood.1
        have hmR : (Mb : ℝ) ≤ (m : ℝ) := by exact_mod_cast hgood.2
        have hlog_nn : 0 ≤ Real.log ((m : ℝ) / (Mb : ℝ)) :=
          Real.log_nonneg ((one_le_div hMb_pos).mpr hmR)
        have hMlog_nn : 0 ≤ (Mb : ℝ) * Real.log ((m : ℝ) / (Mb : ℝ)) := mul_nonneg hMb_pos.le hlog_nn
        rw [hφv]; linarith only [hmhiR, hMlog_nn, hK_nn]
      · have hm_lbR : (Mb : ℝ) - (c : ℝ) ≤ (m : ℝ) := by
          have hsub : c ≤ Mb := by dsimp only [Mb, r]; nlinarith
          have hcast : ((Mb - c : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_lo
          rw [Nat.cast_sub hsub] at hcast; exact hcast
        have hmhi_lbR : (Mhi : ℝ) - (c : ℝ) ≤ (mhi : ℝ) := by
          have hsub : c ≤ Mhi := by dsimp only [Mhi, r]; nlinarith
          have hcast : ((Mhi - c : ℕ) : ℝ) ≤ (mhi : ℝ) := by exact_mod_cast hmhi_lo
          rw [Nat.cast_sub hsub] at hcast; exact hcast
        have hbR2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb2
        have hc2R : 2 * (c : ℝ) ≤ (b_hi : ℝ) := by exact_mod_cast hc2_le
        have hparity : b_hi = b ∨ b_hi = b + 1 := by dsimp only [b, b_hi]; omega
        by_cases hmlt : m < Mb
        · -- Subcase 1b: `m < Mb` (forces `1 ≤ c`).
          have hc1 : 1 ≤ c := by omega
          have hcR1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc1
          have hm_le_MbR : (m : ℝ) ≤ (Mb : ℝ) := by exact_mod_cast hmlt.le
          have hnum_pos : (0 : ℝ) < (m : ℝ) * (1 - (c : ℝ)) - (Mb : ℝ) * (c : ℝ) +
              (r : ℝ) * (c : ℝ) * aR := by
            have h1 : (Mb : ℝ) * (1 - (c : ℝ)) ≤ (m : ℝ) * (1 - (c : ℝ)) := by nlinarith only [hm_le_MbR, hcR1]
            have h2 : (0 : ℝ) < (Mb : ℝ) * (1 - (c : ℝ)) - (Mb : ℝ) * (c : ℝ) + (r : ℝ) * (c : ℝ) * aR := by
              rcases hparity with heven | hodd
              · have hbhiR : (b_hi : ℝ) = (b : ℝ) := by exact_mod_cast heven
                rw [hMbR, hrR, haR_eq, hqR, hbhiR]
                nlinarith only [hbR2, hcR1, hc2R, hbhiR]
              · have hbhiR : (b_hi : ℝ) = (b : ℝ) + 1 := by exact_mod_cast hodd
                rw [hMbR, hrR, haR_eq, hqR, hbhiR]
                nlinarith only [hbR2, hcR1]
            linarith only [h1, h2]
          have hlog_c : -(Mb : ℝ) * (c : ℝ) / (m : ℝ) ≤ (Mb : ℝ) * Real.log ((m : ℝ) / (Mb : ℝ)) := by
            have h1 := mul_le_mul_of_nonneg_left hlog_lb hMb_pos.le
            have h2 : -(Mb : ℝ) * (c : ℝ) / (m : ℝ) ≤ (Mb : ℝ) * (1 - (Mb : ℝ) / (m : ℝ)) := by
              rw [show (Mb : ℝ) * (1 - (Mb : ℝ) / (m : ℝ)) = (Mb : ℝ) * ((m : ℝ) - (Mb : ℝ)) / (m : ℝ)
                by field_simp [hm_pos.ne']]
              refine div_le_div_of_nonneg_right ?_ hm_pos.le
              nlinarith only [hm_lbR, hMb_pos]
            exact h2.trans h1
          have hdiv_pos : (0 : ℝ) < -(c : ℝ) + (-(Mb : ℝ) * (c : ℝ) / (m : ℝ)) +
              ((r : ℝ) * (c : ℝ) * aR) / (m : ℝ) + 1 := by
            have heq : -(c : ℝ) + (-(Mb : ℝ) * (c : ℝ) / (m : ℝ)) +
                ((r : ℝ) * (c : ℝ) * aR) / (m : ℝ) + 1 =
                ((m : ℝ) * (1 - (c : ℝ)) - (Mb : ℝ) * (c : ℝ) + (r : ℝ) * (c : ℝ) * aR) / (m : ℝ) := by
              field_simp [hm_pos.ne']; ring
            rw [heq]; exact div_pos hnum_pos hm_pos
          rw [hφv]; linarith only [hdiv_pos, hmhi_lbR, hlog_c, hK_c]
        · -- Subcase 1c: `Mb ≤ m` and `mhi < Mhi` (only possible when odd `b_hi = b + 1`!).
          have hmge : Mb ≤ m := by omega
          have hmhilt : mhi < Mhi := by omega
          have hc1 : 1 ≤ c := by omega
          have hodd : b_hi = b + 1 := by
            rcases hparity with heven | hodd
            · have : Mb = Mhi := by dsimp only [Mb, Mhi]; rw [heven]
              omega
            · exact hodd
          have hbhiR : (b_hi : ℝ) = (b : ℝ) + 1 := by exact_mod_cast hodd
          have hmR : (Mb : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmge
          have hmltR : (m : ℝ) < (Mhi : ℝ) := by exact_mod_cast (lt_of_le_of_lt hm_le_mhi hmhilt)
          have hcR1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc1
          have hlog_nn : 0 ≤ (Mb : ℝ) * Real.log ((m : ℝ) / (Mb : ℝ)) :=
            mul_nonneg hMb_pos.le (Real.log_nonneg ((one_le_div hMb_pos).mpr hmR))
          have hnum_pos : (0 : ℝ) < (m : ℝ) * (1 - (c : ℝ)) + (r : ℝ) * (c : ℝ) * aR := by
            have h1 : (Mhi : ℝ) < (r : ℝ) * aR := by
              rw [hMhiR, hrR, haR_eq, hqR, hbhiR]; nlinarith only [hbR2]
            have h2 : (m : ℝ) < (r : ℝ) * aR := lt_trans hmltR h1
            nlinarith only [h2, hcR1, hm_pos]
          have hdiv_pos : (0 : ℝ) < -(c : ℝ) + ((r : ℝ) * (c : ℝ) * aR) / (m : ℝ) + 1 := by
            have heq : -(c : ℝ) + ((r : ℝ) * (c : ℝ) * aR) / (m : ℝ) + 1 =
                ((m : ℝ) * (1 - (c : ℝ)) + (r : ℝ) * (c : ℝ) * aR) / (m : ℝ) := by
              field_simp [hm_pos.ne']; ring
            rw [heq]; exact div_pos hnum_pos hm_pos
          rw [hφv]; linarith only [hdiv_pos, hmhi_lbR, hlog_nn, hK_c]
  -- Average `hlocal` against `μ`, cancel `∑ μ * (K_b φ - φ) = 0`, and apply `ballWalk_asymm_order_lower`!
  have hex_pos : ∃ v₀ ∈ V, 0 < μ v₀ := by
    by_contra! hall
    have h0 : ∑ v ∈ V, μ v = 0 := sum_eq_zero fun v hv => le_antisymm (hall v hv) (hnn v hv)
    linarith only [hsum, h0]
  have havg_strict : (-1 : ℝ) < ∑ v ∈ V, μ v *
      (((((puncture D V v b_hi).card : ℝ) - (Mhi : ℝ)) +
          (Mb : ℝ) * Real.log (((puncture D V v b).card : ℝ) / (Mb : ℝ))) +
        ((∑ w ∈ V, ballKernel D V b v w * φ w) - φ v)) := by
    have h1 : ∑ v ∈ V, μ v * (-1 : ℝ) < ∑ v ∈ V, μ v *
        (((((puncture D V v b_hi).card : ℝ) - (Mhi : ℝ)) +
            (Mb : ℝ) * Real.log (((puncture D V v b).card : ℝ) / (Mb : ℝ))) +
          ((∑ w ∈ V, ballKernel D V b v w * φ w) - φ v)) := by
      refine sum_lt_sum (fun v hv => mul_le_mul_of_nonneg_left (hlocal v hv).le (hnn v hv)) ?_
      obtain ⟨v₀, hv₀, hμ₀⟩ := hex_pos
      exact ⟨v₀, hv₀, mul_lt_mul_of_pos_left (hlocal v₀ hv₀) hμ₀⟩
    rw [← sum_mul, hsum, one_mul] at h1
    exact h1
  have hcancel : ∑ v ∈ V, μ v * ((∑ w ∈ V, ballKernel D V b v w * φ w) - φ v) = 0 := by
    have hpt : ∀ v ∈ V, μ v * ((∑ w ∈ V, ballKernel D V b v w * φ w) - φ v) =
        (∑ w ∈ V, μ v * ballKernel D V b v w * φ w) - μ v * φ v := by
      intro v _; rw [mul_sub, mul_sum]; congr 1
      refine sum_congr rfl fun w _ => by ring
    rw [sum_congr rfl hpt, sum_sub_distrib, sum_comm]
    have hcol : ∀ w ∈ V, ∑ v ∈ V, μ v * ballKernel D V b v w * φ w = μ w * φ w := by
      intro w hw; rw [← sum_mul, ← hstat w hw]
    rw [sum_congr rfl hcol, sub_self]
  have hsplit : ∑ v ∈ V, μ v *
      (((((puncture D V v b_hi).card : ℝ) - (Mhi : ℝ)) +
          (Mb : ℝ) * Real.log (((puncture D V v b).card : ℝ) / (Mb : ℝ))) +
        ((∑ w ∈ V, ballKernel D V b v w * φ w) - φ v)) =
      (∑ v ∈ V, μ v * ((((puncture D V v b_hi).card : ℝ) - (Mhi : ℝ)) +
          (Mb : ℝ) * Real.log (((puncture D V v b).card : ℝ) / (Mb : ℝ)))) +
      ∑ v ∈ V, μ v * ((∑ w ∈ V, ballKernel D V b v w * φ w) - φ v) := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun v _ => by ring
  rw [hsplit, hcancel, add_zero] at havg_strict
  have hfree_ab : QFree D V (b + b_hi) := hq_eq.symm ▸ free
  have hbound := ballWalk_asymm_order_lower (a := b) (b := b_hi) (M₁ := (Mb : ℝ)) (M₂ := (Mhi : ℝ))
    (by omega) (by omega) hMb_pos hfree_ab hppos hnn hsum hstat
  have hMsumR : (Mb : ℝ) + (Mhi : ℝ) = ((q * r : ℕ) : ℝ) := by exact_mod_cast hMsum
  have hV_gt : ((q * r : ℕ) : ℝ) < (V.card : ℝ) := by linarith only [havg_strict, hbound, hMsumR]
  exact_mod_cast hV_gt

/-! ### 3. Universal Sharp Peeling at `|N| = q + 2` (`peel_q_plus_2_le_one`, ALL `q ≥ 2`) -/

/-- **Universal Sharp `|N| = q + 2` Peeling Lemma (ALL `q ≥ 2`, `2 ≤ h ≤ q + 2`):**
Every `q`-free subset `N` of size `q + 2` admits `S ⊆ N` of size `h` sending at most `1` cross-arc
into `N \ S` (sharpening `peelCap q (q + 2)` from `2` down to `1`!). -/
theorem peel_q_plus_2_le_one {D : CH.Digraph} {N : Finset ℕ} {q h : ℕ}
    (hq2 : 2 ≤ q) (free : QFree D N q) (hN : N.card = q + 2)
    (hh2 : 2 ≤ h) (hhle : h ≤ q + 2) :
    ∃ S ⊆ N, S.card = h ∧
      (∀ z ∈ S, (outN D (N \ S) z).card ≤ 1) ∧
      (∑ z ∈ S, (outN D (N \ S) z).card) ≤ 1 := by
  classical
  -- Step 1: Pick `s₁ ∈ N` with `|outN D N s₁| ≤ 1` (else `CHdegAt q 2` gives `|N| ≥ 2q + 1 > q + 2`!).
  have hs1_ex : ∃ s₁ ∈ N, (outN D N s₁).card ≤ 1 := by
    by_contra! hall
    have hch2 := above_diagonal_all (q := q) (r := 2) hq2 D N (card_pos.mp (by omega)) hall free
    omega
  obtain ⟨s₁, hs₁N, hs₁_le1⟩ := hs1_ex
  let N₁ := N.erase s₁
  have hN₁_card : N₁.card = q + 1 := by rw [card_erase_of_mem hs₁N, hN]; omega
  -- Step 2: Pick `s₂ ∈ N₁` such that `S₂ = {s₁, s₂}` sends at most `1` arc into `N \ S₂`!
  have hs2_ex : ∃ s₂ ∈ N₁,
      (outN D (N \ {s₁, s₂}) s₁).card + (outN D (N \ {s₁, s₂}) s₂).card ≤ 1 := by
    by_cases hsink : ∃ s₂ ∈ N₁, (outN D N₁ s₂).card = 0
    · obtain ⟨s₂, hs₂N₁, hs₂0⟩ := hsink
      refine ⟨s₂, hs₂N₁, ?_⟩
      have hsub1 : outN D (N \ {s₁, s₂}) s₁ ⊆ outN D N s₁ := fun y hy =>
        mem_outN.mpr ⟨(mem_sdiff.mp (mem_outN.mp hy).1).1, (mem_outN.mp hy).2⟩
      have hsub2 : outN D (N \ {s₁, s₂}) s₂ ⊆ outN D N₁ s₂ := fun y hy => by
        obtain ⟨hyN, hynot⟩ := mem_sdiff.mp (mem_outN.mp hy).1
        have hys1 : y ≠ s₁ := fun he => hynot (by simp [he])
        exact mem_outN.mpr ⟨mem_erase.mpr ⟨hys1, hyN⟩, (mem_outN.mp hy).2⟩
      have hc1 := (card_le_card hsub1).trans hs₁_le1
      have hc2 := (card_le_card hsub2).trans hs₂0.le
      omega
    · push Not at hsink
      have hmin1 : ∀ x ∈ N₁, 1 ≤ (outN D N₁ x).card := fun x hx => Nat.pos_of_ne_zero (hsink x hx)
      have hdeg1 := qfree_card_succ_outdeg_one (by omega : 1 ≤ q)
        (free.mono_set (erase_subset s₁ N)) hN₁_card hmin1
      by_cases hs1_zero : (outN D N s₁).card = 0
      · obtain ⟨s₂, hs₂N₁⟩ := card_pos.mp (by omega : 0 < N₁.card)
        refine ⟨s₂, hs₂N₁, ?_⟩
        have hsub1 : outN D (N \ {s₁, s₂}) s₁ ⊆ outN D N s₁ := fun y hy =>
          mem_outN.mpr ⟨(mem_sdiff.mp (mem_outN.mp hy).1).1, (mem_outN.mp hy).2⟩
        have hsub2 : outN D (N \ {s₁, s₂}) s₂ ⊆ outN D N₁ s₂ := fun y hy => by
          obtain ⟨hyN, hynot⟩ := mem_sdiff.mp (mem_outN.mp hy).1
          exact mem_outN.mpr ⟨mem_erase.mpr ⟨fun he => hynot (by simp [he]), hyN⟩, (mem_outN.mp hy).2⟩
        have hc1 := (card_le_card hsub1).trans hs1_zero.le
        have hc2 := (card_le_card hsub2).trans (hdeg1 s₂ hs₂N₁).le
        omega
      · obtain ⟨s₂, hs₂_eq⟩ := card_eq_one.mp (by omega : (outN D N s₁).card = 1)
        have hs₂_out : s₂ ∈ outN D N s₁ := by rw [hs₂_eq]; exact mem_singleton_self s₂
        have hs₂_ne : s₂ ≠ s₁ := fun he =>
          loopfree free (by omega : 1 ≤ q) hs₁N (he ▸ (mem_outN.mp hs₂_out).2)
        have hs₂N₁ : s₂ ∈ N₁ := mem_erase.mpr ⟨hs₂_ne, (mem_outN.mp hs₂_out).1⟩
        refine ⟨s₂, hs₂N₁, ?_⟩
        have h1_emp : outN D (N \ {s₁, s₂}) s₁ = ∅ := by
          ext y
          simp only [mem_outN, notMem_empty, iff_false, not_and]
          intro hy hs1y
          obtain ⟨hyN, hynot⟩ := Finset.mem_sdiff.mp hy
          have hy_in : y ∈ outN D N s₁ := mem_outN.mpr ⟨hyN, hs1y⟩
          rw [hs₂_eq, mem_singleton] at hy_in
          exact hynot (by simp [hy_in])
        have hsub2 : outN D (N \ {s₁, s₂}) s₂ ⊆ outN D N₁ s₂ := fun y hy => by
          obtain ⟨hyN, hynot⟩ := mem_sdiff.mp (mem_outN.mp hy).1
          exact mem_outN.mpr ⟨mem_erase.mpr ⟨fun he => hynot (by simp [he]), hyN⟩, (mem_outN.mp hy).2⟩
        have hc2 := (card_le_card hsub2).trans (hdeg1 s₂ hs₂N₁).le
        rw [h1_emp, card_empty]; omega
  obtain ⟨s₂, hs₂N₁, h12_sum⟩ := hs2_ex
  have hs₂_ne : s₂ ≠ s₁ := (mem_erase.mp hs₂N₁).1
  have hs₂N : s₂ ∈ N := mem_of_mem_erase hs₂N₁
  -- Step 3: `N₂ = N \ {s₁, s₂}` has size `q` (acyclic!), so peel `h - 2` sinks with 0 cross-arcs!
  let N₂ := N \ {s₁, s₂}
  have hpair_sub : ({s₁, s₂} : Finset ℕ) ⊆ N := by
    intro x hx; rcases mem_insert.mp hx with rfl | hx'
    · exact hs₁N
    · rw [mem_singleton.mp hx']; exact hs₂N
  have hN₂_card : N₂.card = q := by
    have := card_sdiff_add_card_eq_card hpair_sub
    rw [card_pair hs₂_ne.symm, hN] at this; dsimp only [N₂]; omega
  have hN₂_le_sq : N₂.card ≤ q * q := by rw [hN₂_card]; exact Nat.le_mul_of_pos_left q (by omega)
  obtain ⟨S', hS'sub, hS'card, hS'pt, _⟩ :=
    cheap_segment_le_sq (N := N₂) (by omega : 1 ≤ q) (free.mono_set sdiff_subset) hN₂_le_sq (h - 2) (by omega)
  have hdisj_pS : Disjoint ({s₁, s₂} : Finset ℕ) S' := by
    apply disjoint_left.mpr; intro x hxp hxS'
    exact (Finset.mem_sdiff.mp (hS'sub hxS')).2 hxp
  let S := {s₁, s₂} ∪ S'
  have hSsub : S ⊆ N := union_subset hpair_sub (hS'sub.trans sdiff_subset)
  have hScard : S.card = h := by
    rw [card_union_of_disjoint hdisj_pS, card_pair hs₂_ne.symm, hS'card]; omega
  have hrem_eq : N \ S = N₂ \ S' := by
    ext y; simp only [S, N₂, Finset.mem_sdiff, Finset.mem_union]; tauto
  have hS'_zero : ∀ z ∈ S', (outN D (N \ S) z).card = 0 := by
    intro z hz
    rw [hrem_eq]
    have h1 := hS'pt z hz
    rw [hN₂_card, Nat.div_eq_of_lt (by omega : q - 1 < q)] at h1
    omega
  have hs1_sub : outN D (N \ S) s₁ ⊆ outN D N₂ s₁ := fun y hy =>
    mem_outN.mpr ⟨(Finset.mem_sdiff.mp (hrem_eq ▸ (mem_outN.mp hy).1)).1, (mem_outN.mp hy).2⟩
  have hs2_sub : outN D (N \ S) s₂ ⊆ outN D N₂ s₂ := fun y hy =>
    mem_outN.mpr ⟨(Finset.mem_sdiff.mp (hrem_eq ▸ (mem_outN.mp hy).1)).1, (mem_outN.mp hy).2⟩
  have h12_sub : (outN D (N \ S) s₁).card + (outN D (N \ S) s₂).card ≤ 1 := by
    have h1 := card_le_card hs1_sub; have h2 := card_le_card hs2_sub
    dsimp only [N₂] at h1 h2; omega
  refine ⟨S, hSsub, hScard, ?_, ?_⟩
  · intro z hz
    rcases mem_union.mp hz with hp | hzS'
    · rcases mem_insert.mp hp with rfl | hp'
      · omega
      · rw [mem_singleton.mp hp']; omega
    · have := hS'_zero z hzS'; omega
  · change (∑ z ∈ {s₁, s₂} ∪ S', (outN D (N \ S) z).card) ≤ 1
    rw [sum_union hdisj_pS, sum_pair hs₂_ne.symm, sum_eq_zero hS'_zero, add_zero]
    exact h12_sub

/-! ### 4. Unconditional Analytic `CHdegAt 5 6` (`|V| ≥ 31`, Non-Bi-Regular Included!) -/

/-- Helper: in any `5`-free `6`-out-regular digraph, every closed 3-layer system `(U, N, T)`
(`|U| ≤ 6`, `|N| ≥ 6`) satisfies `12 ≤ |N| + |T|` UNLESS `(N, T)` is a complete `C_6`-fan
(in which case `|N| = 6`, `|T| = 5`, so `|N| + |T| = 11`). -/
private theorem ch56_layer3_char {D : CH.Digraph} {V U N T : Finset ℕ}
    (free : QFree D V 5) (reg : ∀ v ∈ V, (outN D V v).card = 6)
    (hUV : U ⊆ V) (hNV : N ⊆ V) (hTV : T ⊆ V)
    (hUN : Disjoint U N) (_hUT : Disjoint U T) (hNT : Disjoint N T)
    (hclosedU : ∀ v ∈ U, outN D V v ⊆ U ∪ N)
    (hclosedN : ∀ z ∈ N, outN D V z ⊆ U ∪ N ∪ T)
    (hUle : U.card ≤ 6) (hNge : 6 ≤ N.card) :
    11 ≤ N.card + T.card ∧
      (N.card + T.card = 11 → IsCompleteFan D V 5 N T) := by
  classical
  have hch3 : CHdegAt 5 3 := above_diagonal_all (q := 5) (r := 3) (by decide)
  have hch4 : CHdegAt 5 4 := above_diagonal_all (q := 5) (r := 4) (by decide)
  have hch2 : CHdegAt 5 2 := above_diagonal_all (q := 5) (r := 2) (by decide)
  -- Helper: peeling `S ⊆ N` of size `h` with `d = 4` (`5 * 4 = 20`) or `d = 3` (`5 * 3 = 15`) or `d = 2` (`5 * 2 = 10`)!
  have hpeel_kill : ∀ (d : ℕ) (S : Finset ℕ), 2 ≤ d → d ≤ 4 → S ⊆ N →
      N.card + d ≤ 6 + S.card →
      (∀ z ∈ S, 1 ≤ (outN D (U ∪ S) z).card) →
      (U ∪ S).card + ∑ z ∈ S, (d - (outN D (U ∪ S) z).card) ≤ 5 * d → False := by
    intro d S hd2 hd4 hSsub hwidth hposS hbudget
    have hUS_sub : U ∪ S ⊆ V := union_subset hUV (hSsub.trans hNV)
    have hUS_ne : (U ∪ S).Nonempty := by
      rcases S.eq_empty_or_nonempty with rfl | hne
      · simp at hwidth; omega
      · exact hne.mono subset_union_right
    have hcore : ∀ v ∈ U, d ≤ (outN D (U ∪ S) v).card := by
      intro v hv
      have hsub : outN D V v \ (N \ S) ⊆ outN D (U ∪ S) v := by
        intro x hx
        obtain ⟨xa, xmiss⟩ := mem_sdiff.mp hx
        refine mem_outN.mpr ⟨?_, (mem_outN.mp xa).2⟩
        rcases mem_union.mp (hclosedU v hv xa) with a | a
        · exact mem_union_left _ a
        · by_cases xs : x ∈ S
          · exact mem_union_right _ xs
          · exact (xmiss (mem_sdiff.mpr ⟨a, xs⟩)).elim
      have hc1 := card_le_card hsub
      have hc2 := card_le_card_sdiff_add_card (s := outN D V v) (t := N \ S)
      have hc3 := card_sdiff_add_card_eq_card hSsub
      have := reg v (hUV hv)
      omega
    have hmin1 : ∀ v ∈ U ∪ S, 1 ≤ (outN D (U ∪ S) v).card := by
      intro v hv
      rcases mem_union.mp hv with hvU | hvS
      · have := hcore v hvU; omega
      · exact hposS v hvS
    have hchd : CHdegAt 5 d := above_diagonal_all (q := 5) (r := d) (by omega)
    have hdef := deficiency_bound_of_size hchd (free.mono_set hUS_sub) hmin1 hUS_ne
    have hdisj : Disjoint U S := hUN.mono_right hSsub
    have hzero : ∑ v ∈ U, (d - (outN D (U ∪ S) v).card) = 0 :=
      sum_eq_zero fun v hv => Nat.sub_eq_zero_of_le (hcore v hv)
    rw [sum_union hdisj, hzero, zero_add] at hdef
    omega
  -- Common out-degree conservation on `z ∈ S`: `|out_{U ∪ S}(z)| + |out_{N \ S}(z)| + |T| ≥ 6`.
  have hkeep : ∀ (S : Finset ℕ), S ⊆ N → ∀ z ∈ S,
      6 ≤ (outN D (U ∪ S) z).card + (outN D (N \ S) z).card + T.card := by
    intro S hSsub z hz
    have hsplit : outN D V z ⊆ (outN D (U ∪ S) z ∪ outN D (N \ S) z) ∪ T := by
      intro x hx
      rcases mem_union.mp (hclosedN z (hSsub hz) hx) with a | xt
      · apply mem_union_left
        rcases mem_union.mp a with xu | xn
        · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_left _ xu, (mem_outN.mp hx).2⟩)
        · by_cases xs : x ∈ S
          · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_right _ xs, (mem_outN.mp hx).2⟩)
          · exact mem_union_right _ (mem_outN.mpr ⟨mem_sdiff.mpr ⟨xn, xs⟩, (mem_outN.mp hx).2⟩)
      · exact mem_union_right _ xt
    have hc1 := (reg z (hNV (hSsub hz))).symm.le.trans ((card_le_card hsplit).trans (card_union_le _ _))
    have hc2 := card_union_le (outN D (U ∪ S) z) (outN D (N \ S) z)
    omega
  -- First rule out `N.card + T.card ≤ 11` whenever `N.card ≥ 7`!
  have hN7_ge12 : 7 ≤ N.card → 12 ≤ N.card + T.card := by
    intro hN7
    by_contra hlt
    have hNT11 : N.card + T.card ≤ 11 := by omega
    by_cases hN7eq : N.card = 7
    · -- `|N| = 7`, `|T| ≤ 4`: `peel_q_plus_2_le_one` with `d = 2, h = 3` (`5 * 2 = 10`)!
      obtain ⟨S, hSsub, hScard, hSpt, hSsum⟩ :=
        peel_q_plus_2_le_one (q := 5) (h := 3) (by decide) (free.mono_set hNV) hN7eq (by decide) (by decide)
      have hposS : ∀ z ∈ S, 1 ≤ (outN D (U ∪ S) z).card := fun z hz => by
        have := hkeep S hSsub z hz; have := hSpt z hz; omega
      have hcost : ∑ z ∈ S, (2 - (outN D (U ∪ S) z).card) ≤ 1 := by
        calc _ ≤ ∑ z ∈ S, (outN D (N \ S) z).card := sum_le_sum fun z hz => by
              have := hkeep S hSsub z hz; omega
          _ ≤ 1 := hSsum
      have hdisj := hUN.mono_right hSsub
      have hbud : (U ∪ S).card + ∑ z ∈ S, (2 - (outN D (U ∪ S) z).card) ≤ 5 * 2 := by
        rw [card_union_of_disjoint hdisj, hScard]; omega
      exact hpeel_kill 2 S (by decide) (by decide) hSsub (by omega) hposS hbud
    · -- `8 ≤ |N| ≤ 11`, `|T| ≤ 11 - |N|`: handle `|N| = 8` (`d=3, h=5`), `|N| = 9` (`d=4, h=7`), `|N| = 10` (`d=4, h=8`), `|N| = 11` (`|T|=0` closed!).
      have hNle25 : N.card ≤ 5 * 5 := by omega
      rcases (by omega : N.card = 8 ∨ N.card = 9 ∨ N.card = 10 ∨ N.card = 11) with h8 | h9 | h10 | h11
      · -- `|N| = 8, |T| ≤ 3`: `d = 3, h = 5`, `6 + 5 + 0 + 3 = 14 ≤ 15`!
        obtain ⟨S, hSsub, hScard, hSpt, hSsum⟩ :=
          cheap_segment_le_sq (q := 5) (by decide) (free.mono_set hNV) hNle25 5 (by omega)
        have hposS : ∀ z ∈ S, 1 ≤ (outN D (U ∪ S) z).card := fun z hz => by
          have := hkeep S hSsub z hz; have := hSpt z hz; omega
        have hpeel3 : peelCap 5 8 - peelCap 5 (8 - 5) = 3 := by decide
        have hcost : ∑ z ∈ S, (3 - (outN D (U ∪ S) z).card) ≤ 3 := by
          calc _ ≤ ∑ z ∈ S, (outN D (N \ S) z).card := sum_le_sum fun z hz => by
                have := hkeep S hSsub z hz; omega
            _ ≤ peelCap 5 N.card - peelCap 5 (N.card - 5) := hSsum
            _ = 3 := by rw [h8, hpeel3]
        have hdisj := hUN.mono_right hSsub
        have hbud : (U ∪ S).card + ∑ z ∈ S, (3 - (outN D (U ∪ S) z).card) ≤ 5 * 3 := by
          rw [card_union_of_disjoint hdisj, hScard]; omega
        exact hpeel_kill 3 S (by decide) (by decide) hSsub (by omega) hposS hbud
      · -- `|N| = 9, |T| ≤ 2`: `d = 4, h = 7`, `6 + 7 + 0 + 4 = 17 ≤ 20`!
        obtain ⟨S, hSsub, hScard, hSpt, hSsum⟩ :=
          cheap_segment_le_sq (q := 5) (by decide) (free.mono_set hNV) hNle25 7 (by omega)
        have hposS : ∀ z ∈ S, 1 ≤ (outN D (U ∪ S) z).card := fun z hz => by
          have := hkeep S hSsub z hz; have := hSpt z hz; omega
        have hpeel4 : peelCap 5 9 - peelCap 5 (9 - 7) = 4 := by decide
        have hcost : ∑ z ∈ S, (4 - (outN D (U ∪ S) z).card) ≤ 4 := by
          calc _ ≤ ∑ z ∈ S, (outN D (N \ S) z).card := sum_le_sum fun z hz => by
                have := hkeep S hSsub z hz; omega
            _ ≤ peelCap 5 N.card - peelCap 5 (N.card - 7) := hSsum
            _ = 4 := by rw [h9, hpeel4]
        have hdisj := hUN.mono_right hSsub
        have hbud : (U ∪ S).card + ∑ z ∈ S, (4 - (outN D (U ∪ S) z).card) ≤ 5 * 4 := by
          rw [card_union_of_disjoint hdisj, hScard]; omega
        exact hpeel_kill 4 S (by decide) (by decide) hSsub (by omega) hposS hbud
      · -- `|N| = 10, |T| ≤ 1`: `d = 4, h = 8`, `6 + 8 + 0 + 5 = 19 ≤ 20`!
        obtain ⟨S, hSsub, hScard, hSpt, hSsum⟩ :=
          cheap_segment_le_sq (q := 5) (by decide) (free.mono_set hNV) hNle25 8 (by omega)
        have hposS : ∀ z ∈ S, 1 ≤ (outN D (U ∪ S) z).card := fun z hz => by
          have := hkeep S hSsub z hz; have := hSpt z hz; omega
        have hpeel5 : peelCap 5 10 - peelCap 5 (10 - 8) = 5 := by decide
        have hcost : ∑ z ∈ S, (4 - (outN D (U ∪ S) z).card) ≤ 5 := by
          calc _ ≤ ∑ z ∈ S, (outN D (N \ S) z).card := sum_le_sum fun z hz => by
                have := hkeep S hSsub z hz; omega
            _ ≤ peelCap 5 N.card - peelCap 5 (N.card - 8) := hSsum
            _ = 5 := by rw [h10, hpeel5]
        have hdisj := hUN.mono_right hSsub
        have hbud : (U ∪ S).card + ∑ z ∈ S, (4 - (outN D (U ∪ S) z).card) ≤ 5 * 4 := by
          rw [card_union_of_disjoint hdisj, hScard]; omega
        exact hpeel_kill 4 S (by decide) (by decide) hSsub (by omega) hposS hbud
      · -- `|N| = 11, |T| = 0`: `U ∪ N` is closed with `deg ≥ 6 ≥ 5`, contradicting `CHdegAt 5 5` (`|U ∪ N| ≥ 26 > 17`)!
        have hT0 : T = ∅ := card_eq_zero.mp (by omega)
        have hdeg5 : ∀ v ∈ U ∪ N, 5 ≤ (outN D (U ∪ N) v).card := by
          intro v hv
          have hsub : outN D V v ⊆ outN D (U ∪ N) v := by
            intro x hx
            rcases mem_union.mp hv with hvU | hvN
            · exact mem_outN.mpr ⟨hclosedU v hvU hx, (mem_outN.mp hx).2⟩
            · have hx' := hclosedN v hvN hx
              rw [hT0, union_empty] at hx'
              exact mem_outN.mpr ⟨hx', (mem_outN.mp hx).2⟩
          have hvV : v ∈ V := (union_subset hUV hNV) hv
          have := reg v hvV; have := card_le_card hsub; omega
        have hch5 : CHdegAt 5 5 := above_diagonal_all (q := 5) (r := 5) le_rfl
        have hbig := hch5 D (U ∪ N) ((card_pos.mp (by omega : 0 < N.card)).mono subset_union_right)
          hdeg5 (free.mono_set (union_subset hUV hNV))
        rw [card_union_of_disjoint hUN] at hbig; omega
  -- Now handle `|N| = 6`: `|T| ≤ 4` killed at `d = 3, h = 3` (`5 * 3 = 15`), and `|T| = 5` forces a complete `C_6`-fan!
  by_cases hN6 : N.card = 6
  · have hTge5 : 5 ≤ T.card := by
      by_contra hlt
      -- `|N| = 6`, `|T| ≤ 4` (`loss ≥ 1`): `cheap_segment_le_sq` at `d = 3, h = 3` (`|U| + 3 + 3*1 + 1 = 13 ≤ 15`)!
      obtain ⟨S, hSsub, hScard, hSpt, hSsum⟩ :=
        cheap_segment_le_sq (q := 5) (by decide) (free.mono_set hNV) (by omega) 3 (by omega)
      have hposS : ∀ z ∈ S, 1 ≤ (outN D (U ∪ S) z).card := fun z hz => by
        have := hkeep S hSsub z hz; have := hSpt z hz; omega
      have hpeel1 : peelCap 5 6 - peelCap 5 (6 - 3) = 1 := by decide
      have hcost : ∑ z ∈ S, (3 - (outN D (U ∪ S) z).card) ≤ 3 * 1 + 1 := by
        calc _ ≤ ∑ z ∈ S, (1 + (outN D (N \ S) z).card) := sum_le_sum fun z hz => by
              have := hkeep S hSsub z hz; omega
          _ = 3 * 1 + ∑ z ∈ S, (outN D (N \ S) z).card := by
              rw [sum_add_distrib, sum_const_nat (fun _ _ => rfl), hScard]
          _ ≤ 3 * 1 + (peelCap 5 6 - peelCap 5 (6 - 3)) := by
              rw [← hN6]; exact Nat.add_le_add_left hSsum _
          _ = 3 * 1 + 1 := by rw [hpeel1]
      have hdisj := hUN.mono_right hSsub
      have hbud : (U ∪ S).card + ∑ z ∈ S, (3 - (outN D (U ∪ S) z).card) ≤ 5 * 3 := by
        rw [card_union_of_disjoint hdisj, hScard]; omega
      exact hpeel_kill 3 S (by decide) (by decide) hSsub (by omega) hposS hbud
    refine ⟨by omega, fun h11 => ?_⟩
    have hT5 : T.card = 5 := by omega
    by_contra hnoFan
    -- If `(N, T)` is NOT a complete `C_6`-fan, `closed_shell_retained_budget_of_no_complete_fan`-style pivot at `d = 3, h = 3` gives `6 + 3 + 3*2 = 15 = 5*3`!
    have hpivot : ∃ w0 ∈ N, (outN D N w0).card ≤ 1 ∧
        ((outN D N w0).card = 0 ∨ 1 ≤ (outN D U w0).card) := by
      by_cases hsink : ∃ w0 ∈ N, (outN D N w0).card = 0
      · obtain ⟨w0, hw0, hz⟩ := hsink; exact ⟨w0, hw0, by omega, Or.inl hz⟩
      · push Not at hsink
        have hmin1 : ∀ x ∈ N, 1 ≤ (outN D N x).card := fun x hx => Nat.pos_of_ne_zero (hsink x hx)
        have hdeg1 := qfree_card_succ_outdeg_one (q := 5) (by decide) (free.mono_set hNV) hN6 hmin1
        by_cases htoU : ∃ w0 ∈ N, 1 ≤ (outN D U w0).card
        · obtain ⟨w0, hw0, hUpos⟩ := htoU; exact ⟨w0, hw0, by rw [hdeg1 w0 hw0], Or.inr hUpos⟩
        · push Not at htoU
          exfalso
          have hTfull : ∀ x ∈ N, T ⊆ outN D V x := by
            intro x hx
            have hU0 : outN D U x = ∅ := card_eq_zero.mp (Nat.lt_one_iff.mp (htoU x hx))
            have hsplit : outN D V x ⊆ outN D N x ∪ outN D T x := by
              intro y hy
              rcases mem_union.mp (hclosedN x hx hy) with hun | hyT
              · rcases mem_union.mp hun with hyU | hyN
                · have : y ∈ outN D U x := mem_outN.mpr ⟨hyU, (mem_outN.mp hy).2⟩
                  rw [hU0] at this; exact absurd this (notMem_empty y)
                · exact mem_union_left _ (mem_outN.mpr ⟨hyN, (mem_outN.mp hy).2⟩)
              · exact mem_union_right _ (mem_outN.mpr ⟨hyT, (mem_outN.mp hy).2⟩)
            have hc1 := (reg x (hNV hx)).symm.le.trans ((card_le_card hsplit).trans (card_union_le _ _))
            rw [hdeg1 x hx] at hc1
            have hTsub : outN D T x ⊆ T := fun y hy => (mem_outN.mp hy).1
            have hTeq : outN D T x = T := eq_of_subset_of_card_le hTsub (by have := card_le_card hTsub; omega)
            intro y hy; rw [← hTeq] at hy; exact mem_outN.mpr ⟨hTV (mem_outN.mp hy).1, (mem_outN.mp hy).2⟩
          exact hnoFan ⟨hNV, hTV, hNT, hN6, hT5, fun x hx => ⟨hdeg1 x hx, hTfull x hx⟩⟩
    obtain ⟨w0, hw0N, hw0_le1, hw0_ok⟩ := hpivot
    let N' := N.erase w0
    have hN'card : N'.card = 5 := by dsimp only [N']; rw [card_erase_of_mem hw0N, hN6]
    obtain ⟨S', hS'sub, hS'card, hS'pt, _⟩ :=
      cheap_segment_le_sq (N := N') (q := 5) (by decide) (free.mono_set ((erase_subset w0 N).trans hNV))
        (by rw [hN'card]; decide) 2 (by rw [hN'card]; decide)
    have hw0_notS' : w0 ∉ S' := fun hm => (mem_erase.mp (hS'sub hm)).1 rfl
    let S := insert w0 S'
    have hSsub : S ⊆ N := insert_subset hw0N (hS'sub.trans (erase_subset w0 N))
    have hScard : S.card = 3 := by rw [card_insert_of_notMem hw0_notS', hS'card]
    have hdiff_eq : N \ S = N' \ S' := by
      ext y; simp only [S, N', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
    have hS'_zero : ∀ z ∈ S', (outN D (N \ S) z).card = 0 := by
      intro z hz; rw [hdiff_eq]; have h1 := hS'pt z hz; rw [hN'card] at h1; omega
    have hposS : ∀ z ∈ S, 1 ≤ (outN D (U ∪ S) z).card := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz'
      · rcases hw0_ok with hw0_0 | hw0_U
        · have hsub : outN D (N \ S) z ⊆ outN D N z := fun y hy =>
            mem_outN.mpr ⟨(mem_sdiff.mp (mem_outN.mp hy).1).1, (mem_outN.mp hy).2⟩
          have := card_le_card hsub; have := hkeep S hSsub z hz; omega
        · have hsub : outN D U z ⊆ outN D (U ∪ S) z := fun y hy =>
            mem_outN.mpr ⟨mem_union_left _ (mem_outN.mp hy).1, (mem_outN.mp hy).2⟩
          exact hw0_U.trans (card_le_card hsub)
      · have := hS'_zero z hz'; have := hkeep S hSsub z hz; omega
    -- Every `z ∈ S` has `1 ≤ |out_{U ∪ S}(z)|`, so `3 - |out_{U ∪ S}(z)| ≤ 2`, sum ≤ 6, `(U ∪ S).card + 6 ≤ 6 + 3 + 6 = 15 = 5 * 3`!
    have hcost : ∑ z ∈ S, (3 - (outN D (U ∪ S) z).card) ≤ 6 := by
      calc _ ≤ ∑ _z ∈ S, 2 := sum_le_sum fun z hz => by have := hposS z hz; omega
        _ = 3 * 2 := by rw [sum_const_nat (fun _ _ => rfl), hScard]
    have hdisj := hUN.mono_right hSsub
    have hbud : (U ∪ S).card + ∑ z ∈ S, (3 - (outN D (U ∪ S) z).card) ≤ 5 * 3 := by
      rw [card_union_of_disjoint hdisj, hScard]; omega
    exact hpeel_kill 3 S (by decide) (by decide) hSsub (by omega) hposS hbud
  · have := hN7_ge12 (by omega)
    exact ⟨by omega, fun h => by omega⟩

/-- **Unconditional Analytic `CHdegAt 5 6` (`q = 5, r = 6`, Non-Bi-Regular Included!):**
Every nonempty `5`-free `6`-out-regular digraph has strictly more than `30` vertices (`|V| ≥ 31`),
proved cleanly via Theorem D (`ballWalk_fan_potential_chdegAt`) with `φ = 4 · 1_{fanN}`! -/
theorem chdegAt_5_6_analytic {D : CH.Digraph} {V : Finset ℕ}
    (ne : V.Nonempty) (free : QFree D V 5)
    (reg : ∀ v ∈ V, (outN D V v).card = 6) :
    30 < V.card := by
  classical
  -- `fanN` = union of `N` over ALL complete `C_6`-fans `(N, T)` inside `(D, V)`.
  let fanN : Finset ℕ := V.filter (fun w => ∃ N T, IsCompleteFan D V 5 N T ∧ w ∈ N)
  have hmem_fanN : ∀ {w N T}, IsCompleteFan D V 5 N T → w ∈ N → w ∈ fanN := fun {_ N T} hfan hw =>
    mem_filter.mpr ⟨hfan.1 hw, N, T, hfan, hw⟩
  have hpunc2_eq : ∀ v ∈ V, (puncture D V v 2).card = 6 + (bfs D V v 2).card := by
    intro v hv
    rw [puncture_card, show Icc 1 2 = {1, 2} by decide, sum_pair (by decide : (1 : ℕ) ≠ 2),
        bfs_one_eq_outN free (by decide : 1 ≤ 5) hv, reg v hv]
  have hpunc3_eq : ∀ v ∈ V, (puncture D V v 3).card = 6 + (bfs D V v 2).card + (bfs D V v 3).card := by
    intro v hv
    rw [puncture_next_card, hpunc2_eq v hv]
  have hL2_ge5 : ∀ v ∈ V, 5 ≤ (bfs D V v 2).card := fun v hv =>
    bfs_layer2_ge_subdiag (q := 5) (r := 6) free (by decide) (by decide) (by decide) hv reg
  have hppos : ∀ v ∈ V, 0 < (puncture D V v (5 / 2)).card := by
    intro v hv; change 0 < (puncture D V v 2).card
    have := hpunc2_eq v hv; have := hL2_ge5 v hv; omega
  -- Helper: standard BFS layer closure for `L_1, L_2, L_3` at any root `v ∈ V`.
  have hbfs_closed1 : ∀ v ∈ V, ∀ x ∈ bfs D V v 1, outN D V x ⊆ bfs D V v 1 ∪ bfs D V v 2 := by
    intro v hv x hx y hy
    have hxy : y ∈ puncture D V v 2 := puncture_step free hv (by decide)
      (mem_biUnion.mpr ⟨1, by decide, hx⟩) hy
    obtain ⟨j, hj, hjy⟩ := mem_biUnion.mp hxy
    rcases (by have := mem_Icc.mp hj; omega : j = 1 ∨ j = 2) with rfl | rfl
    · exact mem_union_left _ hjy
    · exact mem_union_right _ hjy
  have hbfs_closed2 : ∀ v ∈ V, ∀ x ∈ bfs D V v 2,
      outN D V x ⊆ bfs D V v 1 ∪ bfs D V v 2 ∪ bfs D V v 3 := by
    intro v hv x hx y hy
    have hxy : y ∈ puncture D V v 3 := puncture_step free hv (by decide)
      (mem_biUnion.mpr ⟨2, by decide, hx⟩) hy
    obtain ⟨j, hj, hjy⟩ := mem_biUnion.mp hxy
    rcases (by have := mem_Icc.mp hj; omega : j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl
    · exact mem_union_left _ (mem_union_left _ hjy)
    · exact mem_union_left _ (mem_union_right _ hjy)
    · exact mem_union_right _ hjy
  -- Helper: `|L_2(v)| = 5` implies `6 ≤ |L_3(v)|` (since `T = L_2(v)` has a sink with `out_N = ∅`!).
  have hL2_5_L3_ge6 : ∀ v ∈ V, (bfs D V v 2).card = 5 →
      IsCompleteFan D V 5 (outN D V v) (bfs D V v 2) ∧ 6 ≤ (bfs D V v 3).card := by
    intro v hv h5
    have hfan := (bfs2_lt_implies_completeFan (q := 5) (by decide) free hv reg (by omega)).1
    obtain ⟨t0, ht0, hsink⟩ := exists_sink (q := 5) (free.mono_set (bfs_sub hv 2))
      (card_pos.mp (by rw [h5]; decide)) (by rw [h5])
    have hsub : outN D V t0 ⊆ bfs D V v 3 := by
      intro y hy
      have hy123 := hbfs_closed2 v hv t0 ht0 hy
      rcases mem_union.mp hy123 with h12 | h3
      · rcases mem_union.mp h12 with h1 | h2
        · exfalso
          rw [bfs_one_eq_outN free (by decide : 1 ≤ 5) hv] at h1
          exact completeFan_no_short_walk_T_to_N free hfan ht0 h1 (by decide : 1 < 5)
            (.step (hfan.1 h1) (mem_outN.mp hy).2 (.refl y))
        · exact (hsink y h2 (mem_outN.mp hy).2).elim
      · exact h3
    exact ⟨hfan, (reg t0 (bfs_sub hv 2 ht0)).symm.le.trans (card_le_card hsub)⟩
  -- Apply Theorem D (`ballWalk_fan_potential_chdegAt`) at `q = 5`!
  refine ballWalk_fan_potential_chdegAt (q := 5) (fanN := fanN) (by decide) ne free hppos ?_ ?_
  · -- Non-fan vertices `v ∉ fanN`: check `c ∈ {0, 1}`.
    intro v hv _
    change ∃ c ≤ 1, 6 * c ≤ (puncture D V v 2 ∩ fanN).card ∧
      12 - c ≤ (puncture D V v 2).card ∧ 18 - c ≤ (puncture D V v 3).card
    by_cases hL2_5 : (bfs D V v 2).card = 5
    · -- `|L_2(v)| = 5` ⇒ `(L_1(v), L_2(v))` is a complete fan, so `L_1(v) ⊆ P(v, 2) ∩ fanN`, `|P_2| = 11`, `|P_3| ≥ 17` (`c = 1`)!
      obtain ⟨hfan, hL3⟩ := hL2_5_L3_ge6 v hv hL2_5
      have hsub : outN D V v ⊆ puncture D V v 2 ∩ fanN := fun x hx =>
        mem_inter.mpr ⟨mem_biUnion.mpr ⟨1, by decide, by rwa [bfs_one_eq_outN free (by decide : 1 ≤ 5) hv]⟩,
          hmem_fanN hfan hx⟩
      have hcap := (reg v hv).symm.le.trans (card_le_card hsub)
      have h2 := hpunc2_eq v hv; have h3 := hpunc3_eq v hv
      exact ⟨1, le_rfl, by omega, by omega, by omega⟩
    · -- `|L_2(v)| ≥ 6`: apply `ch56_layer3_char` to `(L_1(v), L_2(v), L_3(v))`!
      have hL2_6 : 6 ≤ (bfs D V v 2).card := by have := hL2_ge5 v hv; omega
      have hL1_card : (bfs D V v 1).card = 6 := by
        rw [bfs_one_eq_outN free (by decide : 1 ≤ 5) hv, reg v hv]
      obtain ⟨h11, hchar⟩ := ch56_layer3_char free reg (bfs_sub hv 1) (bfs_sub hv 2) (bfs_sub hv 3)
        (bfs_disj 1 2 (by decide)) (bfs_disj 1 3 (by decide)) (bfs_disj 2 3 (by decide))
        (hbfs_closed1 v hv) (hbfs_closed2 v hv) (by omega) hL2_6
      have h2 := hpunc2_eq v hv; have h3 := hpunc3_eq v hv
      by_cases h12 : 12 ≤ (bfs D V v 2).card + (bfs D V v 3).card
      · exact ⟨0, by decide, by omega, by omega, by omega⟩
      · have hfan := hchar (by omega)
        have hsub : bfs D V v 2 ⊆ puncture D V v 2 ∩ fanN := fun x hx =>
          mem_inter.mpr ⟨mem_biUnion.mpr ⟨2, by decide, hx⟩, hmem_fanN hfan hx⟩
        have hcap := hfan.2.2.2.1.symm.le.trans (card_le_card hsub)
        exact ⟨1, le_rfl, by omega, by omega, by omega⟩
  · -- Fan vertices `w ∈ fanN`: `|P_2| ≥ 13`, and `{w₁, w₂, w₃} ⊆ N` disjoint from `ball(T, 2)`!
    intro w _ hwf
    change ∃ c ≤ 1, 2 + 6 * c ≤ (puncture D V w 2 ∩ fanN).card ∧
      13 - c ≤ (puncture D V w 2).card ∧ 20 - c ≤ (puncture D V w 3).card
    obtain ⟨hwV, N, T, hfan, hwN⟩ := mem_filter.mp hwf
    -- Extract `w₁, w₂, w₃` along the chordless `C_6` in `N`.
    obtain ⟨w₁, hw₁_eq⟩ := card_eq_one.mp (hfan.2.2.2.2.2 w hwN).1
    have hw₁_mem : w₁ ∈ outN D N w := by rw [hw₁_eq]; exact mem_singleton_self w₁
    have hw₁N : w₁ ∈ N := (mem_outN.mp hw₁_mem).1
    have hww₁ : D w w₁ = true := (mem_outN.mp hw₁_mem).2
    obtain ⟨w₂, hw₂_eq⟩ := card_eq_one.mp (hfan.2.2.2.2.2 w₁ hw₁N).1
    have hw₂_mem : w₂ ∈ outN D N w₁ := by rw [hw₂_eq]; exact mem_singleton_self w₂
    have hw₂N : w₂ ∈ N := (mem_outN.mp hw₂_mem).1
    have hw₁w₂ : D w₁ w₂ = true := (mem_outN.mp hw₂_mem).2
    obtain ⟨w₃, hw₃_eq⟩ := card_eq_one.mp (hfan.2.2.2.2.2 w₂ hw₂N).1
    have hw₃_mem : w₃ ∈ outN D N w₂ := by rw [hw₃_eq]; exact mem_singleton_self w₃
    have hw₃N : w₃ ∈ N := (mem_outN.mp hw₃_mem).1
    have hw₂w₃ : D w₂ w₃ = true := (mem_outN.mp hw₃_mem).2
    have hw₁V : w₁ ∈ V := hfan.1 hw₁N
    have hw₂V : w₂ ∈ V := hfan.1 hw₂N
    have hw₃V : w₃ ∈ V := hfan.1 hw₃N
    have hne12 : w₁ ≠ w₂ := fun he => loopfree free (by decide : 1 ≤ 5) hw₁V (he ▸ hw₁w₂)
    have hne23 : w₂ ≠ w₃ := fun he => loopfree free (by decide : 1 ≤ 5) hw₂V (he ▸ hw₂w₃)
    have hne13 : w₁ ≠ w₃ := fun he => free w₁ 2 (by decide) (by decide)
      (.step hw₂V hw₁w₂ (.step hw₁V (he ▸ hw₂w₃) (.refl w₁)))
    have hne01 : w ≠ w₁ := fun he => loopfree free (by decide : 1 ≤ 5) hwV (he ▸ hww₁)
    have hne02 : w ≠ w₂ := fun he => free w 2 (by decide) (by decide)
      (.step hw₁V hww₁ (.step hwV (he ▸ hw₁w₂) (.refl w)))
    have hne03 : w ≠ w₃ := fun he => free w 3 (by decide) (by decide)
      (.step hw₁V hww₁ (.step hw₂V hw₁w₂ (.step hwV (he ▸ hw₂w₃) (.refl w))))
    have hw₁_p2 : w₁ ∈ puncture D V w 2 :=
      mem_biUnion.mpr ⟨1, by decide, by rw [bfs_one_eq_outN free (by decide : 1 ≤ 5) hwV]; exact mem_outN.mpr ⟨hw₁V, hww₁⟩⟩
    have hw₂_p2 : w₂ ∈ puncture D V w 2 := by
      have hb : w₂ ∈ ball D V w 2 := mem_ball.mpr ⟨hw₂V, 2, le_rfl,
        .step hw₁V hww₁ (.step hw₂V hw₁w₂ (.refl w₂))⟩
      rw [ball_eq_insert_puncture hwV 2, mem_insert] at hb
      exact hb.resolve_left hne02.symm
    have hw₃_p3 : w₃ ∈ puncture D V w 3 := by
      have hb : w₃ ∈ ball D V w 3 := mem_ball.mpr ⟨hw₃V, 3, le_rfl,
        .step hw₁V hww₁ (.step hw₂V hw₁w₂ (.step hw₃V hw₂w₃ (.refl w₃)))⟩
      rw [ball_eq_insert_puncture hwV 3, mem_insert] at hb
      exact hb.resolve_left hne03.symm
    -- Build the `T`-rooted 3-layer system `U' = T`, `N' = out(T) \ T`, `T' = out(N') \ (T ∪ N')`!
    let U' := T
    let N' := V.filter (fun x => x ∉ U' ∧ ∃ t ∈ U', D t x = true)
    let T' := V.filter (fun x => x ∉ U' ∧ x ∉ N' ∧ ∃ y ∈ N', D y x = true)
    have hU'V : U' ⊆ V := hfan.2.1
    have hN'V : N' ⊆ V := filter_subset _ V
    have hT'V : T' ⊆ V := filter_subset _ V
    have hU'N' : Disjoint U' N' := disjoint_left.mpr fun x hxU hxN => (mem_filter.mp hxN).2.1 hxU
    have hU'T' : Disjoint U' T' := disjoint_left.mpr fun x hxU hxT => (mem_filter.mp hxT).2.1 hxU
    have hN'T' : Disjoint N' T' := disjoint_left.mpr fun x hxN hxT => (mem_filter.mp hxT).2.2.1 hxN
    have hclosedU' : ∀ v ∈ U', outN D V v ⊆ U' ∪ N' := by
      intro v hv x hx
      by_cases hxU : x ∈ U'
      · exact mem_union_left _ hxU
      · exact mem_union_right _ (mem_filter.mpr ⟨(mem_outN.mp hx).1, hxU, v, hv, (mem_outN.mp hx).2⟩)
    have hclosedN' : ∀ z ∈ N', outN D V z ⊆ U' ∪ N' ∪ T' := by
      intro z hz x hx
      by_cases hxU : x ∈ U'
      · exact mem_union_left _ (mem_union_left _ hxU)
      · by_cases hxN : x ∈ N'
        · exact mem_union_left _ (mem_union_right _ hxN)
        · exact mem_union_right _ (mem_filter.mpr ⟨(mem_outN.mp hx).1, hxU, hxN, z, hz, (mem_outN.mp hx).2⟩)
    -- `N'` has size `≥ 6` (sink of `T` sends all `6` out-arcs into `N'`)!
    have hN'ge6 : 6 ≤ N'.card := by
      obtain ⟨t0, ht0, hsink⟩ := exists_sink (free.mono_set hU'V) (card_pos.mp (by rw [hfan.2.2.2.2.1]; omega))
        (by rw [hfan.2.2.2.2.1])
      have hsub : outN D V t0 ⊆ N' := fun x hx =>
        mem_filter.mpr ⟨(mem_outN.mp hx).1, fun hxT => hsink x hxT (mem_outN.mp hx).2, t0, ht0, (mem_outN.mp hx).2⟩
      exact (reg t0 (hU'V ht0)).symm.le.trans (card_le_card hsub)
    -- Every `x ∈ U' ∪ N' ∪ T'` lies outside `N` (since `dist(T, N) ≥ 5`!) and inside `P(w, 3)` (`U' ∪ N' ⊆ P(w, 2)`)!
    have hdisj_N : Disjoint (U' ∪ N' ∪ T') N := by
      apply disjoint_left.mpr
      intro x hx hxN
      rcases mem_union.mp hx with hUN' | hxT'
      · rcases mem_union.mp hUN' with hxU' | hxN'
        · exact disjoint_right.mp hfan.2.2.1 hxU' hxN
        · obtain ⟨hxV, _, t, ht, htx⟩ := mem_filter.mp hxN'
          exact completeFan_no_short_walk_T_to_N free hfan ht hxN (by decide : 1 < 5)
            (.step hxV htx (.refl x))
      · obtain ⟨hxV, _, _, y, hyN', hyx⟩ := mem_filter.mp hxT'
        obtain ⟨hyV, _, t, ht, hty⟩ := mem_filter.mp hyN'
        exact completeFan_no_short_walk_T_to_N free hfan ht hxN (by decide : 2 < 5)
          (.step hyV hty (.step hxV hyx (.refl x)))
    have hU'N'_sub_p2 : U' ∪ N' ⊆ puncture D V w 2 := by
      intro x hx
      have hx_notN : x ∉ N := disjoint_left.mp hdisj_N (mem_union_left _ hx)
      have hx_ne_w : x ≠ w := fun he => hx_notN (he ▸ hwN)
      have hball : x ∈ ball D V w 2 := by
        rcases mem_union.mp hx with hxU' | hxN'
        · exact mem_ball.mpr ⟨hU'V hxU', 1, by decide,
            .step (hU'V hxU') (mem_outN.mp ((hfan.2.2.2.2.2 w hwN).2 hxU')).2 (.refl x)⟩
        · obtain ⟨hxV, _, t, ht, htx⟩ := mem_filter.mp hxN'
          exact mem_ball.mpr ⟨hxV, 2, le_rfl,
            .step (hU'V ht) (mem_outN.mp ((hfan.2.2.2.2.2 w hwN).2 ht)).2 (.step hxV htx (.refl x))⟩
      rw [ball_eq_insert_puncture hwV 2, mem_insert] at hball
      exact hball.resolve_left hx_ne_w
    have hT'_sub_p3 : T' ⊆ puncture D V w 3 := by
      intro x hx
      have hx_notN : x ∉ N := disjoint_left.mp hdisj_N (mem_union_right _ hx)
      have hx_ne_w : x ≠ w := fun he => hx_notN (he ▸ hwN)
      obtain ⟨hxV, _, _, y, hyN', hyx⟩ := mem_filter.mp hx
      obtain ⟨hyV, _, t, ht, hty⟩ := mem_filter.mp hyN'
      have hball : x ∈ ball D V w 3 := mem_ball.mpr ⟨hxV, 3, le_rfl,
        .step (hU'V ht) (mem_outN.mp ((hfan.2.2.2.2.2 w hwN).2 ht)).2
          (.step hyV hty (.step hxV hyx (.refl x)))⟩
      rw [ball_eq_insert_puncture hwV 3, mem_insert] at hball
      exact hball.resolve_left hx_ne_w
    have hp2_ge13 : 13 ≤ (puncture D V w 2).card := by
      have hsub : ({w₁, w₂} : Finset ℕ) ∪ (U' ∪ N') ⊆ puncture D V w 2 := by
        refine union_subset ?_ hU'N'_sub_p2
        intro x hx; rcases mem_insert.mp hx with rfl | hx'
        · exact hw₁_p2
        · rw [mem_singleton.mp hx']; exact hw₂_p2
      have hdisj : Disjoint ({w₁, w₂} : Finset ℕ) (U' ∪ N') := by
        apply disjoint_right.mpr; intro x hx hx12
        have hx_notN := disjoint_left.mp hdisj_N (mem_union_left _ hx)
        rcases mem_insert.mp hx12 with rfl | hx'
        · exact hx_notN hw₁N
        · rw [mem_singleton.mp hx'] at hx_notN; exact hx_notN hw₂N
      have hc := card_le_card hsub
      rw [card_union_of_disjoint hdisj, card_pair hne12, card_union_of_disjoint hU'N', hfan.2.2.2.2.1] at hc
      omega
    have hp3_lb : 8 + (N'.card + T'.card) ≤ (puncture D V w 3).card := by
      have hsub : ({w₁, w₂, w₃} : Finset ℕ) ∪ (U' ∪ N' ∪ T') ⊆ puncture D V w 3 := by
        refine union_subset ?_ (union_subset (hU'N'_sub_p2.trans (puncture_mono (by decide))) hT'_sub_p3)
        intro x hx
        rcases mem_insert.mp hx with rfl | hx'
        · exact puncture_mono (by decide : 2 ≤ 3) hw₁_p2
        · rcases mem_insert.mp hx' with rfl | hx''
          · exact puncture_mono (by decide : 2 ≤ 3) hw₂_p2
          · rw [mem_singleton.mp hx'']; exact hw₃_p3
      have hdisj : Disjoint ({w₁, w₂, w₃} : Finset ℕ) (U' ∪ N' ∪ T') := by
        apply disjoint_right.mpr; intro x hx hx123
        have hx_notN := disjoint_left.mp hdisj_N hx
        rcases mem_insert.mp hx123 with rfl | hx'
        · exact hx_notN hw₁N
        · rcases mem_insert.mp hx' with rfl | hx''
          · exact hx_notN hw₂N
          · rw [mem_singleton.mp hx''] at hx_notN; exact hx_notN hw₃N
      have hc3 : ({w₁, w₂, w₃} : Finset ℕ).card = 3 := by
        rw [card_insert_of_notMem (by simp [hne12, hne13]), card_pair hne23]
      have hU'N'T' : (U' ∪ N' ∪ T').card = U'.card + N'.card + T'.card := by
        rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hU'T', hN'T'⟩), card_union_of_disjoint hU'N']
      have hc := card_le_card hsub
      rw [card_union_of_disjoint hdisj, hc3, hU'N'T', hfan.2.2.2.2.1] at hc
      omega
    -- Apply `ch56_layer3_char` to `(U', N', T')`!
    obtain ⟨h11, hchar⟩ := ch56_layer3_char free reg hU'V hN'V hT'V hU'N' hU'T' hN'T'
      hclosedU' hclosedN' (by rw [hfan.2.2.2.2.1]; decide) hN'ge6
    by_cases h12 : 12 ≤ N'.card + T'.card
    · -- `c = 0`: `|P_2 ∩ fanN| ≥ 2` (`{w₁, w₂}`), `|P_2| ≥ 13`, `|P_3| ≥ 20`!
      have hpair_sub : ({w₁, w₂} : Finset ℕ) ⊆ puncture D V w 2 ∩ fanN := by
        intro x hx; rcases mem_insert.mp hx with rfl | hx'
        · exact mem_inter.mpr ⟨hw₁_p2, hmem_fanN hfan hw₁N⟩
        · rw [mem_singleton.mp hx']; exact mem_inter.mpr ⟨hw₂_p2, hmem_fanN hfan hw₂N⟩
      have hcap := card_le_card hpair_sub
      rw [card_pair hne12] at hcap
      exact ⟨0, by decide, by omega, by omega, by omega⟩
    · -- `c = 1`: `(N', T')` is a complete `C_6`-fan disjoint from `{w₁, w₂}` ⇒ `|P_2 ∩ fanN| ≥ 8`, `|P_2| ≥ 13`, `|P_3| ≥ 19`!
      have hfan' := hchar (by omega)
      have hsub : ({w₁, w₂} : Finset ℕ) ∪ N' ⊆ puncture D V w 2 ∩ fanN := by
        refine union_subset ?_ (fun x hx => mem_inter.mpr ⟨hU'N'_sub_p2 (mem_union_right _ hx), hmem_fanN hfan' hx⟩)
        intro x hx; rcases mem_insert.mp hx with rfl | hx'
        · exact mem_inter.mpr ⟨hw₁_p2, hmem_fanN hfan hw₁N⟩
        · rw [mem_singleton.mp hx']; exact mem_inter.mpr ⟨hw₂_p2, hmem_fanN hfan hw₂N⟩
      have hdisj : Disjoint ({w₁, w₂} : Finset ℕ) N' := by
        apply disjoint_right.mpr; intro x hx hx12
        have hx_notN := disjoint_left.mp hdisj_N (mem_union_left _ (mem_union_right _ hx))
        rcases mem_insert.mp hx12 with rfl | hx'
        · exact hx_notN hw₁N
        · rw [mem_singleton.mp hx'] at hx_notN; exact hx_notN hw₂N
      have hcap := card_le_card hsub
      rw [card_union_of_disjoint hdisj, card_pair hne12, hfan'.2.2.2.1] at hcap
      exact ⟨1, le_rfl, by omega, by omega, by omega⟩

end LeanCH.Subdiagonal
