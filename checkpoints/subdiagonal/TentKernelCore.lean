import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Tent-kernel (mixed-radius) tilted walk: abstract core
(`checkpoints/subdiagonal/TentKernelCore.lean`)

Mathlib-only. No digraph definitions are used here; the wrapper
`checkpoints/subdiagonal/TentKernelWalk.lean` instantiates the ball family with `puncture D V`.

1. `weighted_log_rev_ge`: for a nonnegative weight matrix `a`, forward tilt `ψ`, backward tilt `φ`
   and a stationary `μ` of the kernel `a v w * ψ w / Z v`,
   `∑ μ (log Z - log ψ) ≤ ∑ μ (log Y - log φ)` with `Z v = ∑ a v u ψ u`, `Y w = ∑ a v w φ v`.
2. `weighted_ratio_ge`: the log-free form `∑ μ ≤ ∑ μ · ψ Y / (φ Z)`.
3. `tent_master`, `tent_no_margin`: depth weights `lam i` on walk balls `B i v`, each paired with an
   exclusion ball `E i v` through one packing inequality.
4. `tent_uniform_no_margin`, `tent_uniform_no_host`: uniform weights on `m` consecutive radii
   `a, …, a + m - 1` with `q = 2a + m + 1` (exclusion radii `a + 2, …, a + m + 1`).
5. `tent_clean_margin_nonfan`, `tent_clean_margin_fan`: in the clean drop profile the scaled margin
   is at least `m - 1`, the same bound for fan and non-fan vertices and for both parities of `q`.
6. `tent_clean_no_small_host`: clean profiles at every vertex and `m ≥ 2` contradict `|V| ≤ q r`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.Subdiagonal

open Finset

/-! ### 1. Two-sided weighted log-reversibility -/

/-- Two-sided tilted log-reversibility for an arbitrary nonnegative weight matrix. -/
theorem weighted_log_rev_ge {V : Finset ℕ} {a : ℕ → ℕ → ℝ} {ψ φ μ : ℕ → ℝ}
    (ha : ∀ v ∈ V, ∀ u ∈ V, 0 ≤ a v u)
    (hψ : ∀ w ∈ V, 0 < ψ w) (hφ : ∀ w ∈ V, 0 < φ w)
    (hZ : ∀ v ∈ V, 0 < ∑ u ∈ V, a v u * ψ u)
    (hnn : ∀ v ∈ V, 0 ≤ μ v)
    (hstat : ∀ w ∈ V, ∑ v ∈ V, μ v * (a v w * ψ w / ∑ u ∈ V, a v u * ψ u) = μ w) :
    ∑ v ∈ V, μ v * (Real.log (∑ u ∈ V, a v u * ψ u) - Real.log (ψ v)) ≤
      ∑ w ∈ V, μ w * (Real.log (∑ v ∈ V, a v w * φ v) - Real.log (φ w)) := by
  obtain ⟨Z, hZeq⟩ : ∃ Z : ℕ → ℝ, ∀ v, Z v = ∑ u ∈ V, a v u * ψ u := ⟨_, fun _ => rfl⟩
  obtain ⟨Y, hYeq⟩ : ∃ Y : ℕ → ℝ, ∀ w, Y w = ∑ v ∈ V, a v w * φ v := ⟨_, fun _ => rfl⟩
  obtain ⟨p, hpeq⟩ : ∃ p : ℕ → ℕ → ℝ, ∀ v w, p v w = μ v * (a v w * ψ w / Z v) :=
    ⟨_, fun _ _ => rfl⟩
  have hZpos : ∀ v ∈ V, 0 < Z v := fun v hv => by rw [hZeq]; exact hZ v hv
  have hYnn : ∀ w ∈ V, 0 ≤ Y w := fun w hw => by
    rw [hYeq]; exact sum_nonneg fun v hv => mul_nonneg (ha v hv w hw) (hφ v hv).le
  have hpnn : ∀ v ∈ V, ∀ w ∈ V, 0 ≤ p v w := fun v hv w hw => by
    rw [hpeq]
    exact mul_nonneg (hnn v hv)
      (div_nonneg (mul_nonneg (ha v hv w hw) (hψ w hw).le) (hZpos v hv).le)
  have hcol : ∀ w ∈ V, ∑ v ∈ V, p v w = μ w := fun w hw => by
    simp only [hpeq, hZeq]; exact hstat w hw
  have hrowsum : ∀ v ∈ V, ∑ w ∈ V, p v w = μ v := fun v hv => by
    simp only [hpeq]
    rw [← mul_sum, ← sum_div, ← hZeq v, div_self (hZpos v hv).ne', mul_one]
  have hpt : ∀ v ∈ V, ∀ w ∈ V,
      p v w * (Real.log (μ w) - Real.log (Y w) - Real.log (ψ w) + Real.log (φ v) +
        Real.log (Z v) - Real.log (μ v)) ≤ a v w * φ v * (μ w / Y w) - p v w := by
    intro v hv w hw
    by_cases hp : p v w = 0
    · rw [hp, zero_mul, sub_zero]
      exact mul_nonneg (mul_nonneg (ha v hv w hw) (hφ v hv).le)
        (div_nonneg (hnn w hw) (hYnn w hw))
    · have hp_pos : 0 < p v w := lt_of_le_of_ne (hpnn v hv w hw) (Ne.symm hp)
      have hμv_pos : 0 < μ v := by
        refine lt_of_le_of_ne (hnn v hv) (fun h0 => hp ?_)
        rw [hpeq, ← h0, zero_mul]
      have ha_pos : 0 < a v w := by
        refine lt_of_le_of_ne (ha v hv w hw) (fun h0 => hp ?_)
        rw [hpeq, ← h0, zero_mul, zero_div, mul_zero]
      have hY_pos : 0 < Y w := by
        rw [hYeq]
        exact lt_of_lt_of_le (mul_pos ha_pos (hφ v hv))
          (single_le_sum (f := fun v => a v w * φ v)
            (fun u hu => mul_nonneg (ha u hu w hw) (hφ u hu).le) hv)
      have hμw_pos : 0 < μ w := by
        rw [← hcol w hw]
        exact lt_of_lt_of_le hp_pos
          (single_le_sum (f := fun v => p v w) (fun u hu => hpnn u hu w hw) hv)
      have hZv := hZpos v hv
      have hψw := hψ w hw
      have hφv := hφ v hv
      have hnum : 0 < μ w * φ v * Z v := mul_pos (mul_pos hμw_pos hφv) hZv
      have hden : 0 < Y w * μ v * ψ w := mul_pos (mul_pos hY_pos hμv_pos) hψw
      have hlog := Real.log_le_sub_one_of_pos (div_pos hnum hden)
      have hlog_eq : Real.log (μ w * φ v * Z v / (Y w * μ v * ψ w)) =
          Real.log (μ w) - Real.log (Y w) - Real.log (ψ w) + Real.log (φ v) +
            Real.log (Z v) - Real.log (μ v) := by
        rw [Real.log_div hnum.ne' hden.ne',
          Real.log_mul (mul_pos hμw_pos hφv).ne' hZv.ne',
          Real.log_mul hμw_pos.ne' hφv.ne',
          Real.log_mul (mul_pos hY_pos hμv_pos).ne' hψw.ne',
          Real.log_mul hY_pos.ne' hμv_pos.ne']
        ring
      rw [hlog_eq] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
      have hrhs : p v w * (μ w * φ v * Z v / (Y w * μ v * ψ w) - 1) =
          a v w * φ v * (μ w / Y w) - p v w := by
        rw [hpeq]
        field_simp [hμv_pos.ne', hZv.ne', hY_pos.ne', hψw.ne']
      linarith only [hmul, hrhs]
  have hrow : ∀ w ∈ V,
      μ w * (Real.log (μ w) - Real.log (Y w) - Real.log (ψ w)) +
        ∑ v ∈ V, p v w * (Real.log (φ v) + Real.log (Z v) - Real.log (μ v)) ≤ 0 := by
    intro w hw
    have hs := sum_le_sum (fun v hv => hpt v hv w hw)
    have hL : ∑ v ∈ V, p v w * (Real.log (μ w) - Real.log (Y w) - Real.log (ψ w) +
          Real.log (φ v) + Real.log (Z v) - Real.log (μ v)) =
        μ w * (Real.log (μ w) - Real.log (Y w) - Real.log (ψ w)) +
          ∑ v ∈ V, p v w * (Real.log (φ v) + Real.log (Z v) - Real.log (μ v)) := by
      have hsplit : ∀ v ∈ V, p v w * (Real.log (μ w) - Real.log (Y w) - Real.log (ψ w) +
            Real.log (φ v) + Real.log (Z v) - Real.log (μ v)) =
          p v w * (Real.log (μ w) - Real.log (Y w) - Real.log (ψ w)) +
            p v w * (Real.log (φ v) + Real.log (Z v) - Real.log (μ v)) := fun v _ => by ring
      rw [sum_congr rfl hsplit, sum_add_distrib, ← sum_mul, hcol w hw]
    have hR : ∑ v ∈ V, (a v w * φ v * (μ w / Y w) - p v w) ≤ 0 := by
      rw [sum_sub_distrib, ← sum_mul, hcol w hw, ← hYeq w]
      by_cases hY0 : Y w = 0
      · rw [hY0, zero_mul]; linarith only [hnn w hw]
      · have hcancel : Y w * (μ w / Y w) = μ w := by field_simp
        linarith only [hcancel]
    linarith only [hs, hL, hR]
  have htot := sum_le_sum hrow
  rw [sum_const_zero, sum_add_distrib] at htot
  have hswap : ∑ w ∈ V, ∑ v ∈ V, p v w * (Real.log (φ v) + Real.log (Z v) - Real.log (μ v)) =
      ∑ v ∈ V, μ v * (Real.log (φ v) + Real.log (Z v) - Real.log (μ v)) := by
    rw [sum_comm]
    refine sum_congr rfl fun v hv => ?_
    rw [← sum_mul, hrowsum v hv]
  rw [hswap] at htot
  have hfinal : ∑ w ∈ V, (μ w * (Real.log (Z w) - Real.log (ψ w)) -
      μ w * (Real.log (Y w) - Real.log (φ w))) ≤ 0 := by
    have hre : ∀ w ∈ V, μ w * (Real.log (Z w) - Real.log (ψ w)) -
          μ w * (Real.log (Y w) - Real.log (φ w)) =
        μ w * (Real.log (μ w) - Real.log (Y w) - Real.log (ψ w)) +
          μ w * (Real.log (φ w) + Real.log (Z w) - Real.log (μ w)) := fun w _ => by ring
    rw [sum_congr rfl hre, sum_add_distrib]; exact htot
  rw [sum_sub_distrib] at hfinal
  have hgoal : ∑ v ∈ V, μ v * (Real.log (Z v) - Real.log (ψ v)) ≤
      ∑ w ∈ V, μ w * (Real.log (Y w) - Real.log (φ w)) := by linarith only [hfinal]
  simpa only [hZeq, hYeq] using hgoal

/-- Log-free form: `∑ μ ≤ ∑ μ · ψ Y / (φ Z)`. -/
theorem weighted_ratio_ge {V : Finset ℕ} {a : ℕ → ℕ → ℝ} {ψ φ μ : ℕ → ℝ}
    (ha : ∀ v ∈ V, ∀ u ∈ V, 0 ≤ a v u)
    (hψ : ∀ w ∈ V, 0 < ψ w) (hφ : ∀ w ∈ V, 0 < φ w)
    (hZ : ∀ v ∈ V, 0 < ∑ u ∈ V, a v u * ψ u)
    (hnn : ∀ v ∈ V, 0 ≤ μ v)
    (hstat : ∀ w ∈ V, ∑ v ∈ V, μ v * (a v w * ψ w / ∑ u ∈ V, a v u * ψ u) = μ w) :
    ∑ w ∈ V, μ w ≤
      ∑ w ∈ V, μ w * (ψ w * (∑ v ∈ V, a v w * φ v) / (φ w * ∑ u ∈ V, a w u * ψ u)) := by
  have hlog := weighted_log_rev_ge ha hψ hφ hZ hnn hstat
  have hpt : ∀ w ∈ V,
      μ w * (Real.log (∑ v ∈ V, a v w * φ v) - Real.log (φ w)) -
        μ w * (Real.log (∑ u ∈ V, a w u * ψ u) - Real.log (ψ w)) ≤
      μ w * (ψ w * (∑ v ∈ V, a v w * φ v) / (φ w * ∑ u ∈ V, a w u * ψ u)) - μ w := by
    intro w hw
    by_cases hμw : μ w = 0
    · rw [hμw]; simp
    · have hμw_pos : 0 < μ w := lt_of_le_of_ne (hnn w hw) (Ne.symm hμw)
      have hYnn : 0 ≤ ∑ v ∈ V, a v w * φ v :=
        sum_nonneg fun v hv => mul_nonneg (ha v hv w hw) (hφ v hv).le
      have hYpos : 0 < ∑ v ∈ V, a v w * φ v := by
        refine lt_of_le_of_ne hYnn (fun h0 => hμw ?_)
        have hall : ∀ v ∈ V, a v w * φ v = 0 :=
          (sum_eq_zero_iff_of_nonneg fun v hv =>
            mul_nonneg (ha v hv w hw) (hφ v hv).le).mp h0.symm
        rw [← hstat w hw]
        refine sum_eq_zero fun v hv => ?_
        have hav : a v w = 0 := by
          rcases mul_eq_zero.mp (hall v hv) with h | h
          · exact h
          · exact absurd h (hφ v hv).ne'
        rw [hav, zero_mul, zero_div, mul_zero]
      have hZw := hZ w hw
      have hψw := hψ w hw
      have hφw := hφ w hw
      have h1 := Real.log_le_sub_one_of_pos
        (div_pos (mul_pos hψw hYpos) (mul_pos hφw hZw))
      rw [Real.log_div (mul_pos hψw hYpos).ne' (mul_pos hφw hZw).ne',
        Real.log_mul hψw.ne' hYpos.ne', Real.log_mul hφw.ne' hZw.ne'] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hμw_pos.le
      linarith only [h2]
  have hs := sum_le_sum hpt
  rw [sum_sub_distrib, sum_sub_distrib] at hs
  linarith only [hs, hlog]

/-! ### 2. Depth-weighted (tent) kernels on a family of balls -/

/-- Depth weight of `u` seen from `v`: total weight of the index balls of `v` that contain `u`. -/
noncomputable def tentA (I : Finset ℕ) (lam : ℕ → ℝ) (B : ℕ → ℕ → Finset ℕ) (v u : ℕ) : ℝ :=
  ∑ i ∈ I, if u ∈ B i v then lam i else 0

/-- Weighted tilted ball mass `Z_λ(v) = ∑ i, lam i * ψ(B i v)`. -/
noncomputable def tentZ (I : Finset ℕ) (lam : ℕ → ℝ) (B : ℕ → ℕ → Finset ℕ) (ψ : ℕ → ℝ)
    (v : ℕ) : ℝ :=
  ∑ i ∈ I, lam i * ∑ u ∈ B i v, ψ u

/-- The tent kernel `K(v, w) = A(v, w) ψ(w) / Z_λ(v)`. -/
noncomputable def tentK (I : Finset ℕ) (lam : ℕ → ℝ) (B : ℕ → ℕ → Finset ℕ) (ψ : ℕ → ℝ)
    (v w : ℕ) : ℝ :=
  tentA I lam B v w * ψ w / tentZ I lam B ψ v

theorem tentA_nonneg {I : Finset ℕ} {lam : ℕ → ℝ} {B : ℕ → ℕ → Finset ℕ} {v u : ℕ}
    (hlam : ∀ i ∈ I, 0 ≤ lam i) : 0 ≤ tentA I lam B v u := by
  unfold tentA
  refine sum_nonneg fun i hi => ?_
  split_ifs
  · exact hlam i hi
  · exact le_rfl

theorem tentA_sum_mul {V I : Finset ℕ} {lam : ℕ → ℝ} {B : ℕ → ℕ → Finset ℕ} {ψ : ℕ → ℝ} {v : ℕ}
    (hBsub : ∀ i ∈ I, B i v ⊆ V) :
    ∑ u ∈ V, tentA I lam B v u * ψ u = tentZ I lam B ψ v := by
  unfold tentA tentZ
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have hflt : V.filter (fun u => u ∈ B i v) = B i v := by
    ext u; simp only [mem_filter, and_iff_right_iff_imp]; exact fun h => hBsub i hi h
  have hterm : ∀ u ∈ V, (if u ∈ B i v then lam i else 0) * ψ u =
      if u ∈ B i v then lam i * ψ u else 0 := fun u _ => by split_ifs <;> simp
  rw [sum_congr rfl hterm, ← sum_filter, hflt, mul_sum]

theorem tentA_sum_col {V I : Finset ℕ} {lam : ℕ → ℝ} {B : ℕ → ℕ → Finset ℕ} {w : ℕ} :
    ∑ v ∈ V, tentA I lam B v w =
      ∑ i ∈ I, lam i * ((V.filter fun v => w ∈ B i v).card : ℝ) := by
  unfold tentA
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

theorem tentK_row_sum {V I : Finset ℕ} {lam : ℕ → ℝ} {B : ℕ → ℕ → Finset ℕ} {ψ : ℕ → ℝ} {v : ℕ}
    (hBsub : ∀ i ∈ I, B i v ⊆ V) (hZ : tentZ I lam B ψ v ≠ 0) :
    ∑ w ∈ V, tentK I lam B ψ v w = 1 := by
  unfold tentK
  rw [← sum_div, tentA_sum_mul hBsub, div_self hZ]

/-- **Tent master inequality.** Weights `lam i ≥ 0` summing to one, walk balls `B i v`, exclusion
balls `E i v`, and one packing inequality per index:
`|{v : w ∈ B i v}| + |E i w| + 1 ≤ |V|`. For every stationary `μ` of the tent kernel,
`1 ≤ ∑ μ(v) ψ(v) U(v) / Z_λ(v)` with `U(v) = |V| - 1 - ∑ i, lam i |E i v|`. -/
theorem tent_master {V I : Finset ℕ} {lam : ℕ → ℝ} {B E : ℕ → ℕ → Finset ℕ} {ψ μ : ℕ → ℝ}
    (hlam : ∀ i ∈ I, 0 ≤ lam i) (hsum : ∑ i ∈ I, lam i = 1)
    (hBsub : ∀ i ∈ I, ∀ v ∈ V, B i v ⊆ V)
    (hpack : ∀ i ∈ I, ∀ w ∈ V,
      ((V.filter fun v => w ∈ B i v).card : ℝ) + ((E i w).card : ℝ) + 1 ≤ (V.card : ℝ))
    (hψ : ∀ w ∈ V, 0 < ψ w)
    (hZ : ∀ v ∈ V, 0 < tentZ I lam B ψ v)
    (hnn : ∀ v ∈ V, 0 ≤ μ v) (hμ : ∑ v ∈ V, μ v = 1)
    (hstat : ∀ w ∈ V, μ w = ∑ v ∈ V, μ v * tentK I lam B ψ v w) :
    1 ≤ ∑ v ∈ V, μ v *
      (ψ v * ((V.card : ℝ) - 1 - ∑ i ∈ I, lam i * ((E i v).card : ℝ)) / tentZ I lam B ψ v) := by
  have hZa : ∀ v ∈ V, ∑ u ∈ V, tentA I lam B v u * ψ u = tentZ I lam B ψ v :=
    fun v hv => tentA_sum_mul (fun i hi => hBsub i hi v hv)
  have h := weighted_ratio_ge (V := V) (a := tentA I lam B) (ψ := ψ) (φ := fun _ => (1 : ℝ))
    (μ := μ) (fun v _ u _ => tentA_nonneg hlam) hψ (fun _ _ => one_pos)
    (fun v hv => by rw [hZa v hv]; exact hZ v hv) hnn
    (fun w hw => (sum_congr rfl fun v hv => by rw [hZa v hv]; rfl).trans (hstat w hw).symm)
  simp only [mul_one, one_mul] at h
  calc (1 : ℝ) = ∑ v ∈ V, μ v := hμ.symm
    _ ≤ ∑ w ∈ V, μ w * (ψ w * (∑ v ∈ V, tentA I lam B v w) /
          ∑ u ∈ V, tentA I lam B w u * ψ u) := h
    _ ≤ _ := sum_le_sum fun w hw => by
        rw [hZa w hw, tentA_sum_col]
        have hYU : ∑ i ∈ I, lam i * ((V.filter fun v => w ∈ B i v).card : ℝ) ≤
            (V.card : ℝ) - 1 - ∑ i ∈ I, lam i * ((E i w).card : ℝ) := by
          have hterm : ∀ i ∈ I, lam i * ((V.filter fun v => w ∈ B i v).card : ℝ) ≤
              lam i * ((V.card : ℝ) - 1) - lam i * ((E i w).card : ℝ) := fun i hi => by
            have h1 := hpack i hi w hw
            have h2 := mul_le_mul_of_nonneg_left
              (show ((V.filter fun v => w ∈ B i v).card : ℝ) ≤
                (V.card : ℝ) - 1 - ((E i w).card : ℝ) by linarith only [h1]) (hlam i hi)
            linarith only [h2]
          calc ∑ i ∈ I, lam i * ((V.filter fun v => w ∈ B i v).card : ℝ)
              ≤ ∑ i ∈ I, (lam i * ((V.card : ℝ) - 1) - lam i * ((E i w).card : ℝ)) :=
                sum_le_sum hterm
            _ = (V.card : ℝ) - 1 - ∑ i ∈ I, lam i * ((E i w).card : ℝ) := by
                rw [sum_sub_distrib, ← sum_mul, hsum, one_mul]
        have h1 := hnn w hw
        have h2 := (hψ w hw).le
        have h3 := hZ w hw
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hYU h2) h3.le) h1

/-- If every vertex has positive margin `ψ(v) U(v) < Z_λ(v)`, no stationary measure exists. -/
theorem tent_no_margin {V I : Finset ℕ} {lam : ℕ → ℝ} {B E : ℕ → ℕ → Finset ℕ} {ψ μ : ℕ → ℝ}
    (hlam : ∀ i ∈ I, 0 ≤ lam i) (hsum : ∑ i ∈ I, lam i = 1)
    (hBsub : ∀ i ∈ I, ∀ v ∈ V, B i v ⊆ V)
    (hpack : ∀ i ∈ I, ∀ w ∈ V,
      ((V.filter fun v => w ∈ B i v).card : ℝ) + ((E i w).card : ℝ) + 1 ≤ (V.card : ℝ))
    (hψ : ∀ w ∈ V, 0 < ψ w)
    (hmargin : ∀ v ∈ V,
      ψ v * ((V.card : ℝ) - 1 - ∑ i ∈ I, lam i * ((E i v).card : ℝ)) < tentZ I lam B ψ v)
    (hnn : ∀ v ∈ V, 0 ≤ μ v) (hμ : ∑ v ∈ V, μ v = 1)
    (hstat : ∀ w ∈ V, μ w = ∑ v ∈ V, μ v * tentK I lam B ψ v w) : False := by
  have hU : ∀ v ∈ V, 0 ≤ (V.card : ℝ) - 1 - ∑ i ∈ I, lam i * ((E i v).card : ℝ) := by
    intro v hv
    have hterm : ∀ i ∈ I, lam i * ((E i v).card : ℝ) ≤ lam i * ((V.card : ℝ) - 1) :=
      fun i hi => by
        have h1 := hpack i hi v hv
        have h0 : (0 : ℝ) ≤ ((V.filter fun u => v ∈ B i u).card : ℝ) := Nat.cast_nonneg _
        exact mul_le_mul_of_nonneg_left (by linarith only [h1, h0]) (hlam i hi)
    have hs := sum_le_sum hterm
    rw [← sum_mul, hsum, one_mul] at hs
    linarith only [hs]
  have hZ : ∀ v ∈ V, 0 < tentZ I lam B ψ v := fun v hv =>
    lt_of_le_of_lt (mul_nonneg (hψ v hv).le (hU v hv)) (hmargin v hv)
  have h := tent_master hlam hsum hBsub hpack hψ hZ hnn hμ hstat
  have hlt : ∑ v ∈ V, μ v *
      (ψ v * ((V.card : ℝ) - 1 - ∑ i ∈ I, lam i * ((E i v).card : ℝ)) / tentZ I lam B ψ v) <
      ∑ v ∈ V, μ v := by
    obtain ⟨w, hw, hμw⟩ : ∃ w ∈ V, 0 < μ w := by
      by_contra hcon
      push Not at hcon
      have h0 : ∑ v ∈ V, μ v = 0 :=
        sum_eq_zero fun v hv => le_antisymm (hcon v hv) (hnn v hv)
      rw [hμ] at h0; exact one_ne_zero h0
    refine sum_lt_sum (fun v hv => ?_) ⟨w, hw, ?_⟩
    · exact mul_le_of_le_one_right (hnn v hv) ((div_le_one (hZ v hv)).mpr (hmargin v hv).le)
    · exact mul_lt_of_lt_one_right hμw ((div_lt_one (hZ w hw)).mpr (hmargin w hw))
  linarith only [h, hlt, hμ]

/-! ### 3. Uniform weights on `m` consecutive radii -/

/-- Uniform tent on walk radii `a, …, a + m - 1` with `q = 2a + m + 1`: radius `a + i` is paired
with exclusion radius `a + 2 + (m - 1 - i)`. The margin is stated scaled by `m`. -/
theorem tent_uniform_no_margin {V : Finset ℕ} {Pk : ℕ → ℕ → Finset ℕ} {q a m : ℕ}
    {ψ μ : ℕ → ℝ}
    (hm : 0 < m) (hq : q = 2 * a + m + 1)
    (hsub : ∀ k, ∀ v ∈ V, Pk k v ⊆ V)
    (hpack : ∀ j k, j + k ≤ q → ∀ w ∈ V,
      ((V.filter fun v => w ∈ Pk j v).card : ℝ) + ((Pk k w).card : ℝ) + 1 ≤ (V.card : ℝ))
    (hψ : ∀ w ∈ V, 0 < ψ w)
    (hmargin : ∀ v ∈ V,
      ψ v * ((m : ℝ) * ((V.card : ℝ) - 1) - ∑ i ∈ range m, ((Pk (a + 2 + i) v).card : ℝ)) <
        ∑ i ∈ range m, ∑ u ∈ Pk (a + i) v, ψ u)
    (hnn : ∀ v ∈ V, 0 ≤ μ v) (hμ : ∑ v ∈ V, μ v = 1)
    (hstat : ∀ w ∈ V, μ w = ∑ v ∈ V, μ v *
      tentK (range m) (fun _ => 1 / (m : ℝ)) (fun i v => Pk (a + i) v) ψ v w) : False := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm0 : (m : ℝ) ≠ 0 := hmR.ne'
  refine tent_no_margin (V := V) (I := range m) (lam := fun _ => 1 / (m : ℝ))
    (B := fun i v => Pk (a + i) v) (E := fun i v => Pk (a + 2 + (m - 1 - i)) v) (ψ := ψ) (μ := μ)
    (fun _ _ => (one_div_pos.mpr hmR).le) ?_ (fun i _ v hv => hsub (a + i) v hv) ?_ hψ ?_
    hnn hμ hstat
  · simp only [sum_const, card_range, nsmul_eq_mul]
    field_simp
  · intro i hi w hw
    have hi' := mem_range.mp hi
    exact hpack (a + i) (a + 2 + (m - 1 - i)) (by omega) w hw
  · intro v hv
    have hrefl : ∑ i ∈ range m, 1 / (m : ℝ) * ((Pk (a + 2 + (m - 1 - i)) v).card : ℝ) =
        1 / (m : ℝ) * ∑ i ∈ range m, ((Pk (a + 2 + i) v).card : ℝ) := by
      rw [← mul_sum]
      congr 1
      exact sum_range_reflect (fun j => ((Pk (a + 2 + j) v).card : ℝ)) m
    have hZeq : tentZ (range m) (fun _ => 1 / (m : ℝ)) (fun i v => Pk (a + i) v) ψ v =
        1 / (m : ℝ) * ∑ i ∈ range m, ∑ u ∈ Pk (a + i) v, ψ u := by
      unfold tentZ; rw [mul_sum]
    have hscaled := mul_lt_mul_of_pos_left (hmargin v hv) (one_div_pos.mpr hmR)
    have hre : ψ v * ((V.card : ℝ) - 1 -
          1 / (m : ℝ) * ∑ i ∈ range m, ((Pk (a + 2 + i) v).card : ℝ)) =
        1 / (m : ℝ) * (ψ v * ((m : ℝ) * ((V.card : ℝ) - 1) -
          ∑ i ∈ range m, ((Pk (a + 2 + i) v).card : ℝ))) := by
      field_simp
    rw [hrefl, hZeq, hre]
    exact hscaled

/-- Same as `tent_uniform_no_margin`, with the stationary measure obtained from a Markov
existence statement `hex` (supplied by `exists_markov_stationary` in the wrapper). -/
theorem tent_uniform_no_host {V : Finset ℕ} {Pk : ℕ → ℕ → Finset ℕ} {q a m : ℕ} {ψ : ℕ → ℝ}
    (hm : 0 < m) (hq : q = 2 * a + m + 1)
    (hsub : ∀ k, ∀ v ∈ V, Pk k v ⊆ V)
    (hpack : ∀ j k, j + k ≤ q → ∀ w ∈ V,
      ((V.filter fun v => w ∈ Pk j v).card : ℝ) + ((Pk k w).card : ℝ) + 1 ≤ (V.card : ℝ))
    (hex : ∀ K : ℕ → ℕ → ℝ, (∀ v ∈ V, ∀ w ∈ V, 0 ≤ K v w) → (∀ v ∈ V, ∑ w ∈ V, K v w = 1) →
      ∃ μ : ℕ → ℝ, (∀ v ∈ V, 0 ≤ μ v) ∧ (∑ v ∈ V, μ v = 1) ∧
        (∀ w ∈ V, μ w = ∑ v ∈ V, μ v * K v w))
    (hψ : ∀ w ∈ V, 0 < ψ w)
    (hmargin : ∀ v ∈ V,
      ψ v * ((m : ℝ) * ((V.card : ℝ) - 1) - ∑ i ∈ range m, ((Pk (a + 2 + i) v).card : ℝ)) <
        ∑ i ∈ range m, ∑ u ∈ Pk (a + i) v, ψ u) : False := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hZeq : ∀ v, tentZ (range m) (fun _ => 1 / (m : ℝ)) (fun i v => Pk (a + i) v) ψ v =
      1 / (m : ℝ) * ∑ i ∈ range m, ∑ u ∈ Pk (a + i) v, ψ u := fun v => by
    unfold tentZ; rw [mul_sum]
  have hS2 : ∀ v ∈ V, ∑ i ∈ range m, ((Pk (a + 2 + i) v).card : ℝ) ≤
      (m : ℝ) * ((V.card : ℝ) - 1) := by
    intro v hv
    have hterm : ∀ i ∈ range m, ((Pk (a + 2 + i) v).card : ℝ) ≤ (V.card : ℝ) - 1 :=
      fun i hi => by
        have hi' := mem_range.mp hi
        have h := hpack (a + (m - 1 - i)) (a + 2 + i) (by omega) v hv
        have h0 : (0 : ℝ) ≤ ((V.filter fun u => v ∈ Pk (a + (m - 1 - i)) u).card : ℝ) :=
          Nat.cast_nonneg _
        linarith only [h, h0]
    calc ∑ i ∈ range m, ((Pk (a + 2 + i) v).card : ℝ)
        ≤ ∑ _i ∈ range m, ((V.card : ℝ) - 1) := sum_le_sum hterm
      _ = (m : ℝ) * ((V.card : ℝ) - 1) := by rw [sum_const, card_range, nsmul_eq_mul]
  have hZpos : ∀ v ∈ V,
      0 < tentZ (range m) (fun _ => 1 / (m : ℝ)) (fun i v => Pk (a + i) v) ψ v := by
    intro v hv
    rw [hZeq]
    have h1 : 0 ≤ ψ v * ((m : ℝ) * ((V.card : ℝ) - 1) -
        ∑ i ∈ range m, ((Pk (a + 2 + i) v).card : ℝ)) :=
      mul_nonneg (hψ v hv).le (by linarith only [hS2 v hv])
    exact mul_pos (one_div_pos.mpr hmR) (lt_of_le_of_lt h1 (hmargin v hv))
  obtain ⟨μ, hnn, hμ, hstat⟩ :=
    hex (tentK (range m) (fun _ => 1 / (m : ℝ)) (fun i v => Pk (a + i) v) ψ)
      (fun v hv w hw => by
        unfold tentK
        exact div_nonneg (mul_nonneg (tentA_nonneg (fun _ _ => (one_div_pos.mpr hmR).le))
          (hψ w hw).le) (hZpos v hv).le)
      (fun v hv => tentK_row_sum (fun i _ => hsub (a + i) v hv) (hZpos v hv).ne')
  exact tent_uniform_no_margin hm hq hsub hpack hψ hmargin hnn hμ hstat

/-! ### 4. Arithmetic of the clean drop profile -/

theorem tent_sum_radii (a m : ℕ) :
    2 * ∑ i ∈ range m, ((a + i : ℕ) : ℝ) = (m : ℝ) * (2 * (a : ℝ) + (m : ℝ) - 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

theorem tent_sum_radii_shift (a m : ℕ) :
    ∑ i ∈ range m, ((a + 2 + i : ℕ) : ℝ) = ∑ i ∈ range m, ((a + i : ℕ) : ℝ) + 2 * (m : ℝ) := by
  have h : ∀ i ∈ range m, ((a + 2 + i : ℕ) : ℝ) = ((a + i : ℕ) : ℝ) + 2 := fun i _ => by
    push_cast; ring
  rw [sum_congr rfl h, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]; ring

/-- The drop terms telescope: only the two boundary layers of the window survive. -/
theorem tent_telescope (D : ℕ → ℝ) (a m : ℕ) :
    ∑ i ∈ range m, (2 * D (a + i + 1) - D (a + i) - D (a + 2 + i)) =
      D (a + 1) - D a - D (a + m + 1) + D (a + m) := by
  induction m with
  | zero => simp only [sum_range_zero, Nat.add_zero]; ring
  | succ m ih =>
    rw [sum_range_succ, ih]
    have e1 : a + (m + 1) + 1 = a + 2 + m := by omega
    have e2 : a + (m + 1) = a + m + 1 := by omega
    rw [e1, e2]; ring

/-- **Clean margin, non-fan vertex.** Ball sizes `P k ≥ r k - D k`, fan counts
`F k ≥ (r - 1) D (k + 1)`, tilt `ε (r - 1) = 2`. The scaled margin is at least `m - 1`. -/
theorem tent_clean_margin_nonfan {a m : ℕ} {r ε : ℝ} {P F D : ℕ → ℝ}
    (hε0 : 0 ≤ ε) (hεr : ε * (r - 1) = 2)
    (hP : ∀ k, a ≤ k → k ≤ a + m + 1 → r * (k : ℝ) - D k ≤ P k)
    (hF : ∀ k, a ≤ k → k < a + m → (r - 1) * D (k + 1) ≤ F k)
    (hD0 : D a ≤ D (a + 1)) (hD1 : D (a + m + 1) ≤ D (a + m) + 1) :
    (m : ℝ) - 1 ≤ ∑ i ∈ range m, (P (a + i) + ε * F (a + i)) + ∑ i ∈ range m, P (a + 2 + i)
      - (m : ℝ) * ((2 * (a : ℝ) + (m : ℝ) + 1) * r - 1) := by
  have h1 : ∑ i ∈ range m, (r * ((a + i : ℕ) : ℝ) - D (a + i) + 2 * D (a + i + 1)) ≤
      ∑ i ∈ range m, (P (a + i) + ε * F (a + i)) := sum_le_sum fun i hi => by
    have hi' := mem_range.mp hi
    have hp := hP (a + i) (by omega) (by omega)
    have hf := mul_le_mul_of_nonneg_left (hF (a + i) (by omega) (by omega)) hε0
    have he : ε * ((r - 1) * D (a + i + 1)) = 2 * D (a + i + 1) := by rw [← mul_assoc, hεr]
    linarith only [hp, hf, he]
  have h2 : ∑ i ∈ range m, (r * ((a + 2 + i : ℕ) : ℝ) - D (a + 2 + i)) ≤
      ∑ i ∈ range m, P (a + 2 + i) := sum_le_sum fun i hi => by
    have hi' := mem_range.mp hi
    exact hP (a + 2 + i) (by omega) (by omega)
  have hsplit : ∑ i ∈ range m, (r * ((a + i : ℕ) : ℝ) - D (a + i) + 2 * D (a + i + 1)) +
      ∑ i ∈ range m, (r * ((a + 2 + i : ℕ) : ℝ) - D (a + 2 + i)) =
      r * ∑ i ∈ range m, ((a + i : ℕ) : ℝ) + r * ∑ i ∈ range m, ((a + 2 + i : ℕ) : ℝ) +
        ∑ i ∈ range m, (2 * D (a + i + 1) - D (a + i) - D (a + 2 + i)) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hs := tent_sum_radii a m
  rw [tent_sum_radii_shift, tent_telescope] at hsplit
  have hr : r * (2 * ∑ i ∈ range m, ((a + i : ℕ) : ℝ)) =
      r * ((m : ℝ) * (2 * (a : ℝ) + (m : ℝ) - 1)) := by rw [hs]
  linarith only [h1, h2, hsplit, hr, hD0, hD1]

/-- Polynomial identity behind the fan margin. -/
theorem tent_fan_algebra {r ε m Q S1 d0 d1 d2 : ℝ}
    (h1 : 2 * S1 = m * (Q - 2)) (hεr : ε * r = 2 + ε) :
    (r * S1 + S1 - m - d0 + ε * S1 + 2 * d1) -
        (1 + ε) * (m * (Q * r - 1) - (r * S1 + 2 * r * m + S1 + m - d2)) =
      m + (2 * d1 - d0 - d2) + ε * (S1 + 2 * m - d2) := by
  linear_combination (r + ε * r) * h1 - S1 * hεr

/-- **Clean margin, fan vertex.** Ball sizes `P k ≥ r k + (k - 1) - D k`, fan counts
`F k ≥ k + (r - 1) D (k + 1)`, own tilt `1 + ε`. The scaled margin is again at least `m - 1`. -/
theorem tent_clean_margin_fan {a m : ℕ} {r ε : ℝ} {P F D : ℕ → ℝ}
    (hε0 : 0 ≤ ε) (hεr : ε * (r - 1) = 2)
    (hP : ∀ k, a ≤ k → k ≤ a + m + 1 → r * (k : ℝ) + ((k : ℝ) - 1) - D k ≤ P k)
    (hF : ∀ k, a ≤ k → k < a + m → (k : ℝ) + (r - 1) * D (k + 1) ≤ F k)
    (hD0 : D a ≤ D (a + 1)) (hD1 : D (a + m + 1) ≤ D (a + m) + 1)
    (hDk : ∀ k, a + 2 ≤ k → k ≤ a + m + 1 → D k ≤ (k : ℝ)) :
    (m : ℝ) - 1 ≤ ∑ i ∈ range m, (P (a + i) + ε * F (a + i))
      - (1 + ε) * ((m : ℝ) * ((2 * (a : ℝ) + (m : ℝ) + 1) * r - 1) -
          ∑ i ∈ range m, P (a + 2 + i)) := by
  have h1 : ∑ i ∈ range m, (r * ((a + i : ℕ) : ℝ) + (((a + i : ℕ) : ℝ) - 1) - D (a + i) +
        ε * ((a + i : ℕ) : ℝ) + 2 * D (a + i + 1)) ≤
      ∑ i ∈ range m, (P (a + i) + ε * F (a + i)) := sum_le_sum fun i hi => by
    have hi' := mem_range.mp hi
    have hp := hP (a + i) (by omega) (by omega)
    have hf := mul_le_mul_of_nonneg_left (hF (a + i) (by omega) (by omega)) hε0
    have he : ε * ((r - 1) * D (a + i + 1)) = 2 * D (a + i + 1) := by rw [← mul_assoc, hεr]
    linarith only [hp, hf, he]
  have h2 : ∑ i ∈ range m, (r * ((a + 2 + i : ℕ) : ℝ) + (((a + 2 + i : ℕ) : ℝ) - 1) -
        D (a + 2 + i)) ≤ ∑ i ∈ range m, P (a + 2 + i) := sum_le_sum fun i hi => by
    have hi' := mem_range.mp hi
    exact hP (a + 2 + i) (by omega) (by omega)
  have hd2 : ∑ i ∈ range m, D (a + 2 + i) ≤ ∑ i ∈ range m, ((a + 2 + i : ℕ) : ℝ) :=
    sum_le_sum fun i hi => by
      have hi' := mem_range.mp hi
      exact hDk (a + 2 + i) (by omega) (by omega)
  have e1 : ∑ i ∈ range m, (r * ((a + i : ℕ) : ℝ) + (((a + i : ℕ) : ℝ) - 1) - D (a + i) +
        ε * ((a + i : ℕ) : ℝ) + 2 * D (a + i + 1)) =
      r * ∑ i ∈ range m, ((a + i : ℕ) : ℝ) + ∑ i ∈ range m, ((a + i : ℕ) : ℝ) - (m : ℝ) -
        ∑ i ∈ range m, D (a + i) + ε * ∑ i ∈ range m, ((a + i : ℕ) : ℝ) +
        2 * ∑ i ∈ range m, D (a + i + 1) := by
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul,
      mul_one]
    ring
  have e2 : ∑ i ∈ range m, (r * ((a + 2 + i : ℕ) : ℝ) + (((a + 2 + i : ℕ) : ℝ) - 1) -
        D (a + 2 + i)) =
      r * ∑ i ∈ range m, ((a + 2 + i : ℕ) : ℝ) + ∑ i ∈ range m, ((a + 2 + i : ℕ) : ℝ) - (m : ℝ) -
        ∑ i ∈ range m, D (a + 2 + i) := by
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul,
      mul_one]
    ring
  have e3 : ∑ i ∈ range m, (2 * D (a + i + 1) - D (a + i) - D (a + 2 + i)) =
      2 * ∑ i ∈ range m, D (a + i + 1) - ∑ i ∈ range m, D (a + i) -
        ∑ i ∈ range m, D (a + 2 + i) := by
    simp only [sum_sub_distrib, ← mul_sum]
  have hsh := tent_sum_radii_shift a m
  have htel := tent_telescope D a m
  have hS : 2 * ∑ i ∈ range m, ((a + i : ℕ) : ℝ) =
      (m : ℝ) * ((2 * (a : ℝ) + (m : ℝ) + 1) - 2) := by
    rw [tent_sum_radii]; ring
  have hεr' : ε * r = 2 + ε := by linarith only [hεr]
  have key := tent_fan_algebra (r := r) (ε := ε) (m := (m : ℝ))
    (Q := 2 * (a : ℝ) + (m : ℝ) + 1) (S1 := ∑ i ∈ range m, ((a + i : ℕ) : ℝ))
    (d0 := ∑ i ∈ range m, D (a + i)) (d1 := ∑ i ∈ range m, D (a + i + 1))
    (d2 := ∑ i ∈ range m, D (a + 2 + i)) hS hεr'
  have h1ε : 0 ≤ 1 + ε := by linarith only [hε0]
  have hLB2 : r * ∑ i ∈ range m, ((a + i : ℕ) : ℝ) + 2 * r * (m : ℝ) +
      ∑ i ∈ range m, ((a + i : ℕ) : ℝ) + (m : ℝ) - ∑ i ∈ range m, D (a + 2 + i) ≤
      ∑ i ∈ range m, P (a + 2 + i) := by
    rw [e2, hsh] at h2
    linarith only [h2]
  have hmono := mul_le_mul_of_nonneg_left
    (show (m : ℝ) * ((2 * (a : ℝ) + (m : ℝ) + 1) * r - 1) - ∑ i ∈ range m, P (a + 2 + i) ≤
      (m : ℝ) * ((2 * (a : ℝ) + (m : ℝ) + 1) * r - 1) -
        (r * ∑ i ∈ range m, ((a + i : ℕ) : ℝ) + 2 * r * (m : ℝ) +
          ∑ i ∈ range m, ((a + i : ℕ) : ℝ) + (m : ℝ) - ∑ i ∈ range m, D (a + 2 + i)) by
      linarith only [hLB2]) h1ε
  have hεnn : 0 ≤ ε * (∑ i ∈ range m, ((a + i : ℕ) : ℝ) + 2 * (m : ℝ) -
      ∑ i ∈ range m, D (a + 2 + i)) :=
    mul_nonneg hε0 (by rw [hsh] at hd2; linarith only [hd2])
  rw [e1] at h1
  rw [e3] at htel
  linarith only [h1, hmono, key, hεnn, htel, hD0, hD1]

/-! ### 5. Clean profiles for a family of balls and the one-bit tilt -/

/-- One-bit tilt `1 + 2 / (r - 1)` on `F`. -/
noncomputable def tentTilt (r : ℝ) (F : Finset ℕ) (w : ℕ) : ℝ :=
  if w ∈ F then 1 + 2 / (r - 1) else 1

theorem tentTilt_pos {r : ℝ} {F : Finset ℕ} (hr : 1 < r) (w : ℕ) : 0 < tentTilt r F w := by
  have hr1 : 0 < r - 1 := by linarith only [hr]
  unfold tentTilt
  split_ifs
  · positivity
  · exact one_pos

theorem tentTilt_sum (r : ℝ) (F S : Finset ℕ) :
    ∑ u ∈ S, tentTilt r F u = (S.card : ℝ) + 2 / (r - 1) * ((S ∩ F).card : ℝ) := by
  have hsplit : ∀ u ∈ S, tentTilt r F u = 1 + (if u ∈ F then 2 / (r - 1) else 0) := fun u _ => by
    unfold tentTilt; split_ifs <;> ring
  rw [sum_congr rfl hsplit, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, ← sum_filter,
    sum_const, nsmul_eq_mul, filter_mem_eq_inter]
  ring

/-- Clean non-fan profile of `v` on radii `a, …, a + m + 1`: there are drop counts `D k` with
`|P_k(v)| ≥ r k - D k`, with `(r - 1) D (k + 1)` fan vertices inside `P_k(v)`, and with the two
boundary increments in `[0, 1]`. -/
def TentNonfanProfile (Pk : ℕ → ℕ → Finset ℕ) (F : Finset ℕ) (a m : ℕ) (r : ℝ) (v : ℕ) : Prop :=
  ∃ D : ℕ → ℝ,
    (∀ k, a ≤ k → k ≤ a + m + 1 → r * (k : ℝ) - D k ≤ ((Pk k v).card : ℝ)) ∧
    (∀ k, a ≤ k → k < a + m → (r - 1) * D (k + 1) ≤ ((Pk k v ∩ F).card : ℝ)) ∧
    D a ≤ D (a + 1) ∧ D (a + m + 1) ≤ D (a + m) + 1

/-- Clean fan profile of `v`: as `TentNonfanProfile`, with the chain bonus `k - 1` in the ball
sizes, `k` extra fan vertices in `P_k(v)`, and `D k ≤ k`. -/
def TentFanProfile (Pk : ℕ → ℕ → Finset ℕ) (F : Finset ℕ) (a m : ℕ) (r : ℝ) (v : ℕ) : Prop :=
  ∃ D : ℕ → ℝ,
    (∀ k, a ≤ k → k ≤ a + m + 1 →
      r * (k : ℝ) + ((k : ℝ) - 1) - D k ≤ ((Pk k v).card : ℝ)) ∧
    (∀ k, a ≤ k → k < a + m → (k : ℝ) + (r - 1) * D (k + 1) ≤ ((Pk k v ∩ F).card : ℝ)) ∧
    D a ≤ D (a + 1) ∧ D (a + m + 1) ≤ D (a + m) + 1 ∧
    (∀ k, a + 2 ≤ k → k ≤ a + m + 1 → D k ≤ (k : ℝ))

/-- A clean profile gives a strictly positive scaled margin as soon as `m ≥ 2` and
`n ≤ (2a + m + 1) r`. -/
theorem tent_clean_margin {Pk : ℕ → ℕ → Finset ℕ} {F : Finset ℕ} {a m v : ℕ} {r n : ℝ}
    (hm : 2 ≤ m) (hr : 1 < r) (hn : n ≤ (2 * (a : ℝ) + (m : ℝ) + 1) * r)
    (hprof : (v ∉ F ∧ TentNonfanProfile Pk F a m r v) ∨ (v ∈ F ∧ TentFanProfile Pk F a m r v)) :
    tentTilt r F v * ((m : ℝ) * (n - 1) - ∑ i ∈ range m, ((Pk (a + 2 + i) v).card : ℝ)) <
      ∑ i ∈ range m, ∑ u ∈ Pk (a + i) v, tentTilt r F u := by
  have hr1 : 0 < r - 1 := by linarith only [hr]
  have hε0 : (0 : ℝ) ≤ 2 / (r - 1) := by positivity
  have hεr : 2 / (r - 1) * (r - 1) = 2 := by field_simp
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hsumZ : ∑ i ∈ range m, ∑ u ∈ Pk (a + i) v, tentTilt r F u =
      ∑ i ∈ range m, (((Pk (a + i) v).card : ℝ) +
        2 / (r - 1) * ((Pk (a + i) v ∩ F).card : ℝ)) :=
    sum_congr rfl fun i _ => tentTilt_sum r F _
  have hmn : (m : ℝ) * n ≤ (m : ℝ) * ((2 * (a : ℝ) + (m : ℝ) + 1) * r) :=
    mul_le_mul_of_nonneg_left hn (by linarith only [hmR])
  rw [hsumZ]
  rcases hprof with ⟨hvF, D, hP, hF, hD0, hD1⟩ | ⟨hvF, D, hP, hF, hD0, hD1, hDk⟩
  · have hψ : tentTilt r F v = 1 := by unfold tentTilt; rw [ite_eq_right hvF]
    have h := tent_clean_margin_nonfan (P := fun k => ((Pk k v).card : ℝ))
      (F := fun k => ((Pk k v ∩ F).card : ℝ)) hε0 hεr hP hF hD0 hD1
    rw [hψ, one_mul]
    linarith only [h, hmn, hmR]
  · have hψ : tentTilt r F v = 1 + 2 / (r - 1) := by unfold tentTilt; rw [ite_eq_left hvF]
    have h := tent_clean_margin_fan (P := fun k => ((Pk k v).card : ℝ))
      (F := fun k => ((Pk k v ∩ F).card : ℝ)) hε0 hεr hP hF hD0 hD1 hDk
    have h1ε : (0 : ℝ) ≤ 1 + 2 / (r - 1) := by linarith only [hε0]
    have hmono := mul_le_mul_of_nonneg_left
      (show (m : ℝ) * (n - 1) - ∑ i ∈ range m, ((Pk (a + 2 + i) v).card : ℝ) ≤
        (m : ℝ) * ((2 * (a : ℝ) + (m : ℝ) + 1) * r - 1) -
          ∑ i ∈ range m, ((Pk (a + 2 + i) v).card : ℝ) by linarith only [hmn]) h1ε
    rw [hψ]
    linarith only [h, hmono, hmR]

/-- **Clean profiles exclude a small host.** If every vertex has a clean fan or non-fan profile on
the window `a, …, a + m + 1` with `m ≥ 2`, `q = 2a + m + 1`, and the ball family packs at total
radius `q`, then `|V| ≤ q r` is impossible. No conservation hypothesis and no parity case. -/
theorem tent_clean_no_small_host {V F : Finset ℕ} {Pk : ℕ → ℕ → Finset ℕ} {q a m : ℕ} {r : ℝ}
    (hm : 2 ≤ m) (hq : q = 2 * a + m + 1) (hr : 1 < r) (hV : (V.card : ℝ) ≤ (q : ℝ) * r)
    (hsub : ∀ k, ∀ v ∈ V, Pk k v ⊆ V)
    (hpack : ∀ j k, j + k ≤ q → ∀ w ∈ V,
      ((V.filter fun v => w ∈ Pk j v).card : ℝ) + ((Pk k w).card : ℝ) + 1 ≤ (V.card : ℝ))
    (hex : ∀ K : ℕ → ℕ → ℝ, (∀ v ∈ V, ∀ w ∈ V, 0 ≤ K v w) → (∀ v ∈ V, ∑ w ∈ V, K v w = 1) →
      ∃ μ : ℕ → ℝ, (∀ v ∈ V, 0 ≤ μ v) ∧ (∑ v ∈ V, μ v = 1) ∧
        (∀ w ∈ V, μ w = ∑ v ∈ V, μ v * K v w))
    (hprof : ∀ v ∈ V,
      (v ∉ F ∧ TentNonfanProfile Pk F a m r v) ∨ (v ∈ F ∧ TentFanProfile Pk F a m r v)) :
    False := by
  have hqR : (q : ℝ) = 2 * (a : ℝ) + (m : ℝ) + 1 := by rw [hq]; push_cast; ring
  have hn : (V.card : ℝ) ≤ (2 * (a : ℝ) + (m : ℝ) + 1) * r := by rw [← hqR]; exact hV
  exact tent_uniform_no_host (by omega) hq hsub hpack hex (fun w _ => tentTilt_pos hr w)
    (fun v hv => tent_clean_margin hm hr hn (hprof v hv))

end LeanCH.Subdiagonal

/-- info: 'LeanCH.Subdiagonal.weighted_log_rev_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.weighted_log_rev_ge
/-- info: 'LeanCH.Subdiagonal.tent_master' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.tent_master
/-- info: 'LeanCH.Subdiagonal.tent_uniform_no_host' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.tent_uniform_no_host
/-- info: 'LeanCH.Subdiagonal.tent_clean_no_small_host' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.tent_clean_no_small_host
