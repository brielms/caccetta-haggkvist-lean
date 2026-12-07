import checkpoints.subdiagonal.Route1BConservation
import checkpoints.subdiagonal.TiltedBallWalkQ3Odd
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Even-`q` Third Subdiagonal Closure (`EvenSubdiag3`) via Route 1B Conservation

Formalizes Wave 4A of the third subdiagonal program (`r = q + 3`, even `q = 2 * b`):
1. **Elementary `Real.exp` / `Real.log` Rational Bounds:** Pure 10-step repeated squaring from
   `Real.add_one_le_exp` (`exp 1 ≤ 2724 / 1000`, `exp (4 / 5) ≤ 2230 / 1000`, `geomWeight b k₀ ≥ 2220 / 1000`
   for `b ≥ 1500`) and quadratic log bounds from `TiltedBallWalkQ2.log_one_sub_ge_quad` / `log_ge_half_sub_inv`.
2. **Canonical Fan Target Uniqueness & `Layer-Locking Dichotomy`:** Proves every `V_1`-core vertex
   has a unique minimal-fan target `T_v` (`minFan3_V1_target_unique`), exact internal/external
   ball partition `puncture D V v b = P_int v ⊔ P_ext v`, and the 10-line `Finset.sdiff_subset_sdiff`
   `layer_locking_dichotomy` (both exact layer agreement AND zero backward pairs `hno_back` on `F_0`!).
3. **`Universal Monotone Rank` (Zero Measure Theory):** Exact discrete right-Riemann sum and convex
   tangent-line Jensen bounds for `gQuarter(s) := s - s ^ 2 / 4 - (3 / 4) * min s (1 - s)` and
   its globally convex antiderivative `GQuarter(q)`.
4. **Theorem 4 (Exact Net Run-End Absorption, Convex Penalty & Pointwise `L_ψ` Bounds):**
   Pointwise `F_0` cancellation `gQuarter s - (1 / 4 + ρ) * u ≤ s - s ^ 2 / 4 - (1 + ρ) * u`,
   convex `V \ F_0` penalty `(1 / 4) * x ^ 2 + (1 + ρ) * u ≤ 1 / 4 + (5 / 8 + ρ) * u`, exact
   `(M_F, M_V)` elimination (`b4`, `b5`), and non-circular `F_weak_even` (`α_w = 1 - 7 / b`).
5. **Theorem 5 (Zero-`d_out`-Split 3-Branch Univariate Quadratic Certificate & Grand Closure):**
   - `discharging_poly_cert_general`: Parameterized 3-branch univariate quadratic discharging theorem.
   - `discharging_poly_cert_ge_3000` (and `discharging_poly_cert_ge_800_clean`).
   - `even_interior_no_backarc_ge_80`: Parity-free even-`q` Pillar 1 (`q ≥ 80`).
   - `ballWalk_tilted_q3_even_ge_6000`: Complete end-to-end Route 1B even-`q` discharging closure
     wiring `Route1BConservation` (`diag_mono_super_relV_h_eq_d`, `diag_mono_noncompounding`,
     `geom_potential_step_in_bound`, `geom_series_lagrange_upper`, `triangular_lagrange_upper`),
     `VnV1lo` via `Vbig` stationarity, `layer_locking_dichotomy`, `universal_monotone_rank_finite`,
     Theorem 4, and Theorem 5!
   - `chdegAt_subdiag3_even_ge_6000_of_bundle` and `chdegAt_subdiag3_ge_6000_of_bundle` (combining
     with `TiltedBallWalkQ3Odd.chdegAt_subdiag3_odd_ge_77`).
-/

set_option autoImplicit false
set_option linter.style.longLine false

open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3 LeanCH.AboveDiagonal LeanCH.Results

namespace LeanCH.Subdiagonal

/-! ### 1. Elementary `Real.exp` & `Real.log` Rational Bounds -/

private theorem sq_chain_10 {x c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 : ℝ}
    (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3) (hc4 : 0 ≤ c4)
    (hc5 : 0 ≤ c5) (hc6 : 0 ≤ c6) (hc7 : 0 ≤ c7) (hc8 : 0 ≤ c8) (hc9 : 0 ≤ c9)
    (h0 : c0 ≤ x)
    (h1 : c1 ≤ c0 ^ 2) (h2 : c2 ≤ c1 ^ 2) (h3 : c3 ≤ c2 ^ 2) (h4 : c4 ≤ c3 ^ 2) (h5 : c5 ≤ c4 ^ 2)
    (h6 : c6 ≤ c5 ^ 2) (h7 : c7 ≤ c6 ^ 2) (h8 : c8 ≤ c7 ^ 2) (h9 : c9 ≤ c8 ^ 2) (h10 : c10 ≤ c9 ^ 2) :
    c10 ≤ x ^ 1024 := by
  have step : ∀ {a b : ℝ} {n : ℕ}, 0 ≤ a → a ≤ b ^ n → a ^ 2 ≤ b ^ (2 * n) := by
    intro a b n ha hab
    calc a ^ 2 ≤ (b ^ n) ^ 2 := pow_le_pow_left₀ ha hab 2
      _ = b ^ (2 * n) := by rw [← pow_mul, Nat.mul_comm]
  have s0 : c0 ≤ x ^ 1 := by simpa using h0
  have s1 : c1 ≤ x ^ 2 := h1.trans (step hc0 s0)
  have s2 : c2 ≤ x ^ 4 := h2.trans (step hc1 s1)
  have s3 : c3 ≤ x ^ 8 := h3.trans (step hc2 s2)
  have s4 : c4 ≤ x ^ 16 := h4.trans (step hc3 s3)
  have s5 : c5 ≤ x ^ 32 := h5.trans (step hc4 s4)
  have s6 : c6 ≤ x ^ 64 := h6.trans (step hc5 s5)
  have s7 : c7 ≤ x ^ 128 := h7.trans (step hc6 s6)
  have s8 : c8 ≤ x ^ 256 := h8.trans (step hc7 s7)
  have s9 : c9 ≤ x ^ 512 := h9.trans (step hc8 s8)
  exact h10.trans (step hc9 s9)

/-- Pure elementary bound `Real.exp 1 ≤ 2724 / 1000` (10-step squaring from `Real.add_one_le_exp`). -/
theorem exp_one_le_2724 : Real.exp 1 ≤ 2724 / 1000 := by
  have hbase : (1023 / 1024 : ℝ) ≤ Real.exp (-1 / 1024) := by
    have h := Real.add_one_le_exp (-1 / 1024 : ℝ)
    linarith
  have hpow : (367239 / 1000000 : ℝ) ≤ (Real.exp (-1 / 1024)) ^ 1024 :=
    sq_chain_10
      (c0 := 999023 / 1000000) (c1 := 499023 / 500000) (c2 := 199219 / 200000)
      (c3 := 198441 / 200000) (c4 := 98447 / 100000) (c5 := 969181 / 1000000)
      (c6 := 939311 / 1000000) (c7 := 176461 / 200000) (c8 := 389231 / 500000)
      (c9 := 606003 / 1000000) (c10 := 367239 / 1000000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have heq : (Real.exp (-1 / 1024 : ℝ)) ^ 1024 = Real.exp (-1) := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [heq, Real.exp_neg] at hpow
  have hpos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hmul := mul_le_mul_of_nonneg_right hpow hpos.le
  rw [inv_mul_cancel₀ hpos.ne'] at hmul
  linarith

/-- Pure elementary bound `Real.exp (4 / 5) ≤ 2230 / 1000` (10-step squaring from `Real.add_one_le_exp`). -/
theorem exp_four_fifths_le_2230 : Real.exp (4 / 5 : ℝ) ≤ 2230 / 1000 := by
  have hbase : (1279 / 1280 : ℝ) ≤ Real.exp (-1 / 1280) := by
    have h := Real.add_one_le_exp (-1 / 1280 : ℝ)
    linarith
  have hpow : (224279 / 500000 : ℝ) ≤ (Real.exp (-1 / 1280)) ^ 1024 :=
    sq_chain_10
      (c0 := 499609 / 500000) (c1 := 249609 / 250000) (c2 := 498437 / 500000)
      (c3 := 993757 / 1000000) (c4 := 30861 / 31250) (c5 := 487629 / 500000)
      (c6 := 118891 / 125000) (c7 := 226161 / 250000) (c8 := 40919 / 50000)
      (c9 := 133949 / 200000) (c10 := 224279 / 500000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have heq : (Real.exp (-1 / 1280 : ℝ)) ^ 1024 = Real.exp (-(4 / 5 : ℝ)) := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [heq, Real.exp_neg] at hpow
  have hpos : (0 : ℝ) < Real.exp (4 / 5 : ℝ) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_right hpow hpos.le
  rw [inv_mul_cancel₀ hpos.ne'] at hmul
  linarith

/-- Elementary Padé lower bound `2 * y / (2 + y) ≤ Real.log (1 + y)` for `0 ≤ y`
(via `monotoneOn_of_deriv_nonneg` on `t ↦ Real.log (1 + t) - 2 * t / (2 + t)`). -/
theorem log_one_add_ge_pade_even {y : ℝ} (hy : 0 ≤ y) :
    2 * y / (2 + y) ≤ Real.log (1 + y) := by
  let f : ℝ → ℝ := fun t => Real.log (1 + t) - 2 * t / (2 + t)
  have hf_cont : ContinuousOn f (Set.Ici 0) := by
    refine ContinuousOn.sub ?_ ?_
    · exact ContinuousOn.log (continuousOn_const.add continuousOn_id) fun t ht => by
        have : 0 ≤ t := ht; linarith
    · exact (continuousOn_const.mul continuousOn_id).div (continuousOn_const.add continuousOn_id) fun t ht => by
        have : 0 ≤ t := ht; linarith
  have hf_deriv : ∀ t ∈ interior (Set.Ici (0 : ℝ)), 0 ≤ deriv f t := by
    intro t ht
    rw [interior_Ici] at ht
    have ht0 : 0 < t := ht
    have h1t : (1 + t) ≠ 0 := by linarith
    have h2t : (2 + t) ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + t)) t :=
      ((hasDerivAt_id t).const_add (1 : ℝ)).log h1t
    have hd2 : HasDerivAt (fun s => 2 * s / (2 + s)) (4 / (2 + t) ^ 2) t := by
      have hnum : HasDerivAt (fun s => 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      have hden : HasDerivAt (fun s => 2 + s) 1 t := (hasDerivAt_id t).const_add (2 : ℝ)
      have hq := hnum.div hden h2t
      convert hq using 1; ring
    have hdf : HasDerivAt f (1 / (1 + t) - 4 / (2 + t) ^ 2) t := hd1.sub hd2
    rw [hdf.deriv]
    have hdiff : 1 / (1 + t) - 4 / (2 + t) ^ 2 = t ^ 2 / ((1 + t) * (2 + t) ^ 2) := by
      field_simp [h1t, h2t]; ring
    rw [hdiff]
    positivity
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hf_cont
      (fun t ht => by
        rw [interior_Ici] at ht
        have ht0 : 0 < t := ht
        have h1t : (1 + t) ≠ 0 := by linarith
        have h2t : (2 + t) ≠ 0 := by linarith
        have hd1 : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + t)) t :=
          ((hasDerivAt_id t).const_add (1 : ℝ)).log h1t
        have hd2 : HasDerivAt (fun s => 2 * s / (2 + s)) (4 / (2 + t) ^ 2) t := by
          have hnum : HasDerivAt (fun s => 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
          have hden : HasDerivAt (fun s => 2 + s) 1 t := (hasDerivAt_id t).const_add (2 : ℝ)
          convert hnum.div hden h2t using 1; ring
        exact (hd1.sub hd2).differentiableAt.differentiableWithinAt)
      hf_deriv
  have h0y := hmono Set.self_mem_Ici hy hy
  dsimp only [f] at h0y
  simp only [add_zero, Real.log_one, mul_zero, zero_div, sub_zero] at h0y
  linarith

/-- Quadratic lower bound `y - y ^ 2 / 2 ≤ Real.log (1 + y)` for `0 ≤ y` (1 line from Padé!). -/
theorem log_one_add_ge_quad_even {y : ℝ} (hy : 0 ≤ y) :
    y - y ^ 2 / 2 ≤ Real.log (1 + y) := by
  have hp := log_one_add_ge_pade_even hy
  have h2y : 0 < 2 + y := by linarith
  have hdiff : 2 * y / (2 + y) - (y - y ^ 2 / 2) = y ^ 3 / (2 * (2 + y)) := by
    field_simp [h2y.ne']; ring
  have hnn : 0 ≤ y ^ 3 / (2 * (2 + y)) := by positivity
  linarith

/-- Quadratic upper bound `Real.log (1 + y) ≤ y - y ^ 2 / (2 * (1 + y))` for `0 ≤ y`
(1 line from `TiltedBallWalkQ2.log_one_sub_ge_quad`!). -/
theorem log_one_add_le_quad_even {y : ℝ} (hy : 0 ≤ y) :
    Real.log (1 + y) ≤ y - y ^ 2 / (2 * (1 + y)) := by
  have h1y : 0 < 1 + y := by linarith
  set u : ℝ := y / (1 + y)
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u < 1 := by
    dsimp only [u]; rw [div_lt_one h1y]; linarith
  have hsub : 1 - u = 1 / (1 + y) := by
    dsimp only [u]; field_simp [h1y.ne']; ring
  have hq := log_one_sub_ge_quad hu0 hu1
  rw [hsub, one_div, Real.log_inv] at hq
  have hrhs : -u - u ^ 2 / (2 * (1 / (1 + y))) = -(y - y ^ 2 / (2 * (1 + y))) := by
    dsimp only [u]; field_simp [h1y.ne']; ring
  rw [one_div] at hrhs
  linarith

/-- Uniform lower bound `2220 / 1000 ≤ geomWeight b (4 * b / 5 + 1)` for ALL `1500 ≤ b`! -/
theorem geomWeight_k0_ge_1500 {b : ℕ} (hb : 1500 ≤ b) :
    (2220 / 1000 : ℝ) ≤ geomWeight b (4 * b / 5 + 1) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb1500 : (1500 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  set m : ℕ := 4 * b / 5
  have hm_ge : (4 * (b : ℝ) - 4) / 5 ≤ (m : ℝ) := by
    have hnat : 4 * b - 4 ≤ 5 * m := by dsimp only [m]; omega
    have hR : ((4 * b - 4 : ℕ) : ℝ) ≤ ((5 * m : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_sub (by omega : 4 ≤ 4 * b)] at hR; push_cast at hR; linarith
  have hlog_step : 2 / (2 * (b : ℝ) + 1) ≤ Real.log (1 + 1 / (b : ℝ)) := by
    have h := log_one_add_ge_pade_even (by positivity : (0 : ℝ) ≤ 1 / (b : ℝ))
    have heq : 2 * (1 / (b : ℝ)) / (2 + 1 / (b : ℝ)) = 2 / (2 * (b : ℝ) + 1) := by
      field_simp [hbpos.ne']
    linarith
  have hxlo : (11992 / 15005 : ℝ) ≤ (m : ℝ) * Real.log (1 + 1 / (b : ℝ)) := by
    have h1 : ((4 * (b : ℝ) - 4) / 5) * (2 / (2 * (b : ℝ) + 1)) ≤ (m : ℝ) * Real.log (1 + 1 / (b : ℝ)) :=
      mul_le_mul hm_ge hlog_step (by positivity) (Nat.cast_nonneg m)
    have h2 : (11992 / 15005 : ℝ) ≤ ((4 * (b : ℝ) - 4) / 5) * (2 / (2 * (b : ℝ) + 1)) := by
      have hden : (0 : ℝ) < 5 * (2 * (b : ℝ) + 1) := by linarith
      rw [show ((4 * (b : ℝ) - 4) / 5) * (2 / (2 * (b : ℝ) + 1)) =
        (8 * (b : ℝ) - 8) / (5 * (2 * (b : ℝ) + 1)) by rw [div_mul_div_comm]; ring]
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 15005) hden]
      linarith
    linarith
  have hbase : (1 + (11992 / 15005 : ℝ) / 1024) ≤ Real.exp ((11992 / 15005 : ℝ) / 1024) := by
    linarith [Real.add_one_le_exp ((11992 / 15005 : ℝ) / 1024)]
  have hpow : (444157 / 200000 : ℝ) ≤ (Real.exp ((11992 / 15005 : ℝ) / 1024)) ^ 1024 :=
    sq_chain_10
      (c0 := 50039 / 50000) (c1 := 25039 / 25000) (c2 := 501561 / 500000)
      (c3 := 1006253 / 1000000) (c4 := 202509 / 200000) (c5 := 1025247 / 1000000)
      (c6 := 1051131 / 1000000) (c7 := 276219 / 250000) (c8 := 4883 / 4000)
      (c9 := 149023 / 100000) (c10 := 444157 / 200000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have heq_exp : (Real.exp ((11992 / 15005 : ℝ) / 1024)) ^ 1024 = Real.exp (11992 / 15005 : ℝ) := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [heq_exp] at hpow
  have hexp_mono : Real.exp (11992 / 15005 : ℝ) ≤ Real.exp ((m : ℝ) * Real.log (1 + 1 / (b : ℝ))) :=
    Real.exp_le_exp.mpr hxlo
  have hgw_eq : geomWeight b (m + 1) = Real.exp ((m : ℝ) * Real.log (1 + 1 / (b : ℝ))) := by
    unfold geomWeight
    rw [Nat.add_sub_cancel, Real.exp_nat_mul, Real.exp_log (by positivity)]
  rw [hgw_eq]
  linarith

/-- Uniform upper bound `geomWeight b (4 * b / 5 + 1) ≤ 2230 / 1000` for ALL `1 ≤ b`! -/
theorem geomWeight_k0_le_2230 {b : ℕ} (hb : 1 ≤ b) :
    geomWeight b (4 * b / 5 + 1) ≤ 2230 / 1000 := by
  have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  set m : ℕ := 4 * b / 5
  have hm_le : (m : ℝ) ≤ (4 / 5 : ℝ) * (b : ℝ) := by
    have hnat : 5 * m ≤ 4 * b := by dsimp only [m]; omega
    have hR : ((5 * m : ℕ) : ℝ) ≤ ((4 * b : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hR; linarith
  have h1 : 1 + 1 / (b : ℝ) ≤ Real.exp (1 / (b : ℝ)) := by linarith [Real.add_one_le_exp (1 / (b : ℝ))]
  have hpow : geomWeight b (m + 1) ≤ Real.exp ((m : ℝ) / (b : ℝ)) := by
    unfold geomWeight
    rw [Nat.add_sub_cancel]
    calc (1 + 1 / (b : ℝ)) ^ m
        ≤ (Real.exp (1 / (b : ℝ))) ^ m := pow_le_pow_left₀ (by positivity) h1 m
      _ = Real.exp ((m : ℝ) * (1 / (b : ℝ))) := (Real.exp_nat_mul _ m).symm
      _ = Real.exp ((m : ℝ) / (b : ℝ)) := by congr 1; ring
  have hdiv : (m : ℝ) / (b : ℝ) ≤ 4 / 5 := by
    rw [div_le_iff₀ hbpos]; linarith
  exact (hpow.trans (Real.exp_le_exp.mpr hdiv)).trans exp_four_fifths_le_2230

/-! ### 2. Canonical Fan Target Uniqueness & `Layer-Locking Dichotomy` -/

/-- `V_1`-core minimal fan vertices `V1Clean D V q ⊆ fanN3 D V q ⊆ F_full D V q`. -/
noncomputable def V1Clean (D : CH.Digraph) (V : Finset ℕ) (q : ℕ) : Finset ℕ := by
  classical exact V.filter (fun w => ∃ N₀ T₀, IsMinFanDelta D V q 3 N₀ T₀ ∧ w ∈ N₀ ∧ (outN D N₀ w).card = 1)

theorem V1Clean_subset_fanN3 (D : CH.Digraph) (V : Finset ℕ) (q : ℕ) :
    V1Clean D V q ⊆ fanN3 D V q := by
  classical
  intro w hw
  obtain ⟨_, N₀, T₀, hfan, hwN, _⟩ := mem_filter.mp hw
  exact mem_fanN3 hfan hwN

theorem V1Clean_subset_F_full (D : CH.Digraph) (V : Finset ℕ) (q : ℕ) :
    V1Clean D V q ⊆ F_full D V q :=
  (V1Clean_subset_fanN3 D V q).trans (fanN3_subset_F_full D V q)

/-- **Canonical Fan Target Uniqueness (`minFan3_V1_target_unique`, 6-Line `QFree` Proof):**
If `u ∈ V₁(N₁) ∩ V₁(N₂)` for ANY two minimal `Δ = 3` fans `(N₁, T₁)` and `(N₂, T₂)` (`15 ≤ q`),
then `T₁ = T₂` UNIQUELY! -/
theorem minFan3_V1_target_unique {D : CH.Digraph} {V N₁ T₁ N₂ T₂ : Finset ℕ} {q u : ℕ}
    (hq15 : 15 ≤ q) (free : QFree D V q) (reg : ∀ v ∈ V, (outN D V v).card = q + 3)
    (hfan1 : IsMinFanDelta D V q 3 N₁ T₁) (hu1 : u ∈ N₁) (hd1 : (outN D N₁ u).card = 1)
    (hfan2 : IsMinFanDelta D V q 3 N₂ T₂) (hu2 : u ∈ N₂) (hd2 : (outN D N₂ u).card = 1) :
    T₁ = T₂ := by
  classical
  have hT1sub : T₁ ⊆ outN D V u := minFan3_V1_complete_T hfan1 reg hu1 hd1
  have hT2sub : T₂ ⊆ outN D V u := minFan3_V1_complete_T hfan2 reg hu2 hd2
  have hT1card : T₁.card = q + 2 := by have := hfan1.2.2.2.2.2.1; omega
  have hT2card : T₂.card = q + 2 := by have := hfan2.2.2.2.2.2.1; omega
  by_contra hne
  have h12 : (T₁ \ T₂).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hemp
    exact hne (eq_of_subset_of_card_le hemp (by omega))
  have h21 : (T₂ \ T₁).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hemp
    exact hne (eq_of_subset_of_card_le hemp (by omega)).symm
  obtain ⟨t₁, ht₁⟩ := h12
  obtain ⟨t₂, ht₂⟩ := h21
  obtain ⟨ht₁T1, ht₁NotT2⟩ := mem_sdiff.mp ht₁
  obtain ⟨ht₂T2, ht₂NotT1⟩ := mem_sdiff.mp ht₂
  -- `t₁ ∈ outN D V u \ T₂ ⊆ N₂` and `t₂ ∈ outN D V u \ T₁ ⊆ N₁`!
  have ht₁N2 : t₁ ∈ N₂ := by
    rcases mem_union.mp (hfan2.2.2.2.2.2.2.2 u hu2 (hT1sub ht₁T1)) with h | h
    · exact h
    · exact (ht₁NotT2 h).elim
  have ht₂N1 : t₂ ∈ N₁ := by
    rcases mem_union.mp (hfan1.2.2.2.2.2.2.2 u hu1 (hT2sub ht₂T2)) with h | h
    · exact h
    · exact (ht₂NotT1 h).elim
  -- `t₂ ∈ N₁` reaches `V₁(N₁)` in `≤ 6` steps, then `t₁ ∈ T₁` in `1` step; symmetrically `t₁` reaches `t₂` in `≤ 7` steps!
  obtain ⟨v₁, hv₁N1, hv₁d1, r₁, hr₁, wk₁⟩ := minFan3_dist_V1_le (by omega) free hfan1 ht₂N1
  obtain ⟨v₂, hv₂N2, hv₂d2, r₂, hr₂, wk₂⟩ := minFan3_dist_V1_le (by omega) free hfan2 ht₁N2
  have hv₁t₁ : D v₁ t₁ = true := (mem_outN.mp (minFan3_V1_complete_T hfan1 reg hv₁N1 hv₁d1 ht₁T1)).2
  have hv₂t₂ : D v₂ t₂ = true := (mem_outN.mp (minFan3_V1_complete_T hfan2 reg hv₂N2 hv₂d2 ht₂T2)).2
  have hcyc := ((wk₁.mono hfan1.1).snoc (hfan1.2.1 ht₁T1) hv₁t₁).append
    ((wk₂.mono hfan2.1).snoc (hfan2.2.1 ht₂T2) hv₂t₂)
  exact free t₂ ((r₁ + 1) + (r₂ + 1)) (by omega) (by omega) hcyc

theorem setBall2_of_walk_even {D : CH.Digraph} {V T₀ : Finset ℕ} {t x l m : ℕ}
    (ht : t ∈ T₀) (hl : l ≤ m) (wk : Walk D V t x l) :
    x ∈ setBall2 D V T₀ m := by
  classical
  have haux : ∀ {a c k : ℕ}, Walk D V a c k → ∀ j, a ∈ setBall2 D V T₀ j → c ∈ setBall2 D V T₀ (j + k) := by
    intro a c k wk'
    induction wk' with
    | refl _ => intro j hj; simpa using hj
    | @step a₀ b₀ c₀ k₀ hb₀V ha0b _ ih =>
      intro j ha₀
      have hb₀ : b₀ ∈ setBall2 D V T₀ (j + 1) := by
        unfold setBall2
        exact mem_union_right _ (mem_filter.mpr ⟨hb₀V, a₀, ha₀, ha0b⟩)
      have hres := ih (j + 1) hb₀
      rwa [show j + 1 + k₀ = j + (k₀ + 1) by omega] at hres
  exact setBall2_mono D V T₀ hl (by simpa using haux wk 0 ht)

/-- Exact disjoint decomposition of `puncture D V v b` for any `v ∈ V₁(N₀)`:
`puncture D V v b = puncture D N₀ v b ∪ setBall2 D V T₀ (b - 1)` (disjoint!). -/
theorem puncture_eq_int_union_ext_V1 {D : CH.Digraph} {V N₀ T₀ : Finset ℕ} {q b v : ℕ}
    (hq13 : 13 ≤ q) (free : QFree D V q) (reg : ∀ u ∈ V, (outN D V u).card = q + 3)
    (hb1 : 1 ≤ b) (hbq : b ≤ q / 2 + 1)
    (hfan : IsMinFanDelta D V q 3 N₀ T₀) (hvN : v ∈ N₀) (hvd1 : (outN D N₀ v).card = 1) :
    Disjoint (puncture D N₀ v b) (setBall2 D V T₀ (b - 1)) ∧
    puncture D V v b = puncture D N₀ v b ∪ setBall2 D V T₀ (b - 1) := by
  classical
  have hvV : v ∈ V := hfan.1 hvN
  have hTsub : T₀ ⊆ outN D V v := minFan3_V1_complete_T hfan reg hvN hvd1
  have hdisj_NT : Disjoint (setBall2 D V T₀ (b - 1)) N₀ :=
    minFan3_ball_disj hq13 free reg hfan Subset.rfl hb1 hbq
  have hdisj : Disjoint (puncture D N₀ v b) (setBall2 D V T₀ (b - 1)) :=
    hdisj_NT.symm.mono (fun x hx => puncture_sub hvN hx) Subset.rfl
  refine ⟨hdisj, ?_⟩
  ext x
  simp only [mem_union]
  constructor
  · intro hx
    obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hx
    have hwk := bfs_depth m x hxm
    -- Clean walk induction from any `a ∈ N₀`: either every step stays in `N₀`, or it first exits into `T₀`!
    have hexit : ∀ {a w l : ℕ}, a ∈ N₀ → l ≤ b → Walk D V a w l →
        Walk D N₀ a w l ∨ ∃ t ∈ T₀, ∃ l' ≤ l - 1, Walk D V t w l' := by
      intro a w l ha hl wk
      induction wk with
      | refl _ => exact Or.inl (.refl _)
      | @step a₀ c d k hcV ha0c wk' ih =>
        have hcNT := hfan.2.2.2.2.2.2.2 a₀ ha (mem_outN.mpr ⟨hcV, ha0c⟩)
        rcases mem_union.mp hcNT with hcN | hcT
        · rcases ih hcN (by omega) with hN | ⟨t, ht, l', hl', wkt⟩
          · exact Or.inl (.step hcN ha0c hN)
          · exact Or.inr ⟨t, ht, l', by omega, wkt⟩
        · exact Or.inr ⟨c, hcT, k, by omega, wk'⟩
    rcases hexit hvN (mem_Icc.mp hm).2 hwk with hN | ⟨t, ht, l', hl', wkt⟩
    · left
      have hxN : x ∈ N₀ := by
        rcases hN.end_mem_or with rfl | hxN
        · exact hvN
        · exact hxN
      have hxne : x ≠ v := fun he => by
        subst he
        exact free x m (mem_Icc.mp hm).1 (by have := (mem_Icc.mp hm).2; omega) hwk
      have hxb : x ∈ ball D N₀ v b := mem_ball.mpr ⟨hxN, m, (mem_Icc.mp hm).2, hN⟩
      rw [ball_eq_insert_puncture hvN b, mem_insert] at hxb
      exact hxb.resolve_left hxne
    · right
      exact setBall2_of_walk_even ht (by have := (mem_Icc.mp hm).2; omega) wkt
  · rintro (hxN | hxT)
    · exact (mem_inter.mp (minFan2_internal_puncture_sub hfan.1 hvN hxN)).1
    · obtain ⟨t, ht, l, hl, wkt⟩ := setBall2_walk hfan.2.1 (b - 1) x hxT
      have hvt : D v t = true := (mem_outN.mp (hTsub ht)).2
      have hxne : x ≠ v := fun he => disjoint_left.mp hdisj_NT hxT (he ▸ hvN)
      have hxV : x ∈ V := setBall2_sub hfan.2.1 (b - 1) hxT
      have hxb : x ∈ ball D V v b := mem_ball.mpr ⟨hxV, l + 1, by omega, .step (hfan.2.1 ht) hvt wkt⟩
      rw [ball_eq_insert_puncture hvV b, mem_insert] at hxb
      exact hxb.resolve_left hxne

/-- **Theorem 3.2 (`Layer-Locking Dichotomy`, 10 Lines of `Finset.sdiff_subset_sdiff`!):**
Let `B 1 .. B b` be any clean `b`-layer system (`|B i| ∈ {r - 1, r}`, `2 * b = q`, `r = q + 3`),
let `i₁ ∈ Icc 1 (b - 1)` be a drop-base (`|B (i₁ + 1)| = r - 1`, `N₁` minimal fan with target
`B (i₁ + 1)`), and let `u₁ ∈ V₁(N₁)` have a clean external layer system `B_u₁ s := setLayer2 D V (B (i₁ + 1)) s`
(`|B_u₁ s| ∈ {r - 1, r}` for `1 ≤ s ≤ b`, and no non-drop layer `s < b` with `|B_u₁ (s + 1)| = r`
and `(B_u₁ s ∩ fanN3 D V q).card > q`). Then:
1. **Exact Layer Identity:** `B_u₁ s = B (i₁ + s)` for EVERY `1 ≤ s ≤ b - i₁`!
2. **Exact Zero Backward Pairs (`hno_back`):** For EVERY `j ∈ Icc (i₁ + 1) b` and EVERY `w ∈ B j`,
   `u₁ ∉ puncture D V w (b - j)`! -/
theorem layer_locking_dichotomy
    {D : CH.Digraph} {V N₁ : Finset ℕ} {B : ℕ → Finset ℕ} {q b i₁ u₁ : ℕ}
    (free : QFree D V q) (reg : ∀ v ∈ V, (outN D V v).card = q + 3)
    (hb_eq : 2 * b = q)
    (sub : ∀ i, 1 ≤ i → i ≤ b → B i ⊆ V)
    (hnext_exact : ∀ i, 1 ≤ i → i ≤ b - 1 →
      B (i + 1) = (V.filter (fun y => ∃ x ∈ B i, D x y = true)) \ (Icc 1 i).biUnion B)
    (hB_sz : ∀ i, 1 ≤ i → i ≤ b → (B i).card = q + 2 ∨ (B i).card = q + 3)
    (hB_drop_fan : ∀ i, 1 ≤ i → i ≤ b - 1 → (B (i + 1)).card = q + 2 →
      HasMinFanDelta D V q 3 (B i) (B (i + 1)))
    (hi₁1 : 1 ≤ i₁) (hi₁b : i₁ ≤ b - 1)
    (hfan1 : IsMinFanDelta D V q 3 N₁ (B (i₁ + 1)))
    (hu₁N : u₁ ∈ N₁) (hu₁d1 : (outN D N₁ u₁).card = 1)
    (hBu_sz : ∀ s, 1 ≤ s → s ≤ b →
      (setLayer2 D V (B (i₁ + 1)) s).card = q + 2 ∨ (setLayer2 D V (B (i₁ + 1)) s).card = q + 3)
    (hBu_nondrop : ∀ s, 1 ≤ s → s ≤ b - 1 →
      (setLayer2 D V (B (i₁ + 1)) (s + 1)).card = q + 3 →
      (setLayer2 D V (B (i₁ + 1)) s ∩ fanN3 D V q).card ≤ q) :
    (∀ s, 1 ≤ s → s ≤ b - i₁ → setLayer2 D V (B (i₁ + 1)) s = B (i₁ + s)) ∧
    (∀ j ∈ Icc (i₁ + 1) b, ∀ w ∈ B j, u₁ ∉ puncture D V w (b - j)) := by
  classical
  set T₁ := B (i₁ + 1)
  set Bu := setLayer2 D V T₁
  have hT₁V : T₁ ⊆ V := sub (i₁ + 1) (by omega) (by omega)
  -- Clean strong induction on `s`:
  have hlock' : ∀ s, s ≤ b - i₁ → ∀ t, 1 ≤ t → t ≤ s → Bu t = B (i₁ + t) := by
    intro s
    induction s with
    | zero => intro _ t ht1 ht0; omega
    | succ s' ih =>
      intro hsle t ht1 hts
      by_cases hlt : t ≤ s'
      · exact ih (by omega) t ht1 hlt
      · have hteq : t = s' + 1 := by omega
        subst hteq
        rcases Nat.eq_zero_or_pos s' with rfl | hs'p
        · simp [Bu, setLayer2, T₁]
        · have hprev : Bu s' = B (i₁ + s') := ih (by omega) s' hs'p le_rfl
          have hUsub : setBall2 D V T₁ (s' - 1) ⊆ (Icc 1 (i₁ + s')).biUnion B := by
            rw [← biUnion_setLayer2 D V T₁ s' hs'p]
            intro x hx
            obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hx
            have haeq := ih (by omega) a (mem_Icc.mp ha).1 (mem_Icc.mp ha).2
            change x ∈ Bu a at hxa
            rw [haeq] at hxa
            exact mem_biUnion.mpr ⟨i₁ + a, mem_Icc.mpr ⟨by omega, by have := (mem_Icc.mp ha).2; omega⟩, hxa⟩
          have hsub_layer : B (i₁ + (s' + 1)) ⊆ Bu (s' + 1) := by
            have hnextB := hnext_exact (i₁ + s') (by omega) (by omega)
            rw [show i₁ + (s' + 1) = (i₁ + s') + 1 by omega, hnextB]
            intro y hy
            obtain ⟨hyF, hyNotU⟩ := mem_sdiff.mp hy
            obtain ⟨hyV, x, hxB, hxy⟩ := mem_filter.mp hyF
            have hxBu : x ∈ Bu s' := hprev.symm ▸ hxB
            have hxBall : x ∈ setBall2 D V T₁ (s' - 1) := by
              rw [← biUnion_setLayer2 D V T₁ s' hs'p]
              exact mem_biUnion.mpr ⟨s', mem_Icc.mpr ⟨hs'p, le_rfl⟩, hxBu⟩
            have hyNotBall : y ∉ setBall2 D V T₁ (s' - 1) := fun h => hyNotU (hUsub h)
            have hyBallS : y ∈ setBall2 D V T₁ s' := by
              rw [show s' = (s' - 1) + 1 by omega]
              unfold setBall2
              exact mem_union_right _ (mem_filter.mpr ⟨hyV, x, hxBall, hxy⟩)
            obtain ⟨m, hm⟩ : ∃ m, s' = m + 1 := ⟨s' - 1, by omega⟩
            rw [hm] at hyBallS hyNotBall ⊢
            simp only [Nat.add_sub_cancel] at hyNotBall
            exact mem_sdiff.mpr ⟨hyBallS, hyNotBall⟩
          -- Now eliminate strict inclusion `|B (i₁ + s' + 1)| < |Bu (s' + 1)|`:
          rcases hB_sz (i₁ + (s' + 1)) (by omega) (by omega) with hB2 | hB3
          · -- `|B (i₁ + s' + 1)| = q + 2`: so `B (i₁ + s') = Bu s'` has a minimal fan of size `≥ q + 1`!
            obtain ⟨N', hN'sub, hN'fan⟩ := hB_drop_fan (i₁ + s') (by omega) (by omega)
              (by rwa [show (i₁ + s') + 1 = i₁ + (s' + 1) by omega])
            have hfan_ge : q + 1 ≤ (Bu s' ∩ fanN3 D V q).card := by
              have hsubN : N' ⊆ Bu s' ∩ fanN3 D V q := fun z hz =>
                mem_inter.mpr ⟨hprev.symm ▸ hN'sub hz, mem_fanN3 hN'fan hz⟩
              exact hN'fan.2.2.2.1.trans (card_le_card hsubN)
            rcases hBu_sz (s' + 1) (by omega) (by omega) with hBu2 | hBu3
            · exact (eq_of_subset_of_card_le hsub_layer (by omega)).symm
            · exfalso
              have hle := hBu_nondrop s' hs'p (by omega) hBu3
              omega
          · rcases hBu_sz (s' + 1) (by omega) (by omega) with hBu2 | hBu3
            · have := card_le_card hsub_layer; omega
            · exact (eq_of_subset_of_card_le hsub_layer (by omega)).symm
  have hlock_final : ∀ s, 1 ≤ s → s ≤ b - i₁ → Bu s = B (i₁ + s) :=
    fun s hs1 hsle => hlock' (b - i₁) le_rfl s hs1 hsle
  refine ⟨hlock_final, ?_⟩
  -- Part 2: Zero backward pairs (`u₁ ∉ puncture D V w (b - j)` for `j ∈ Icc (i₁ + 1) b`, `w ∈ B j`)!
  intro j hj w hw hu₁_punc
  have hjlo := (mem_Icc.mp hj).1; have hjhi := (mem_Icc.mp hj).2
  have hwBu : w ∈ Bu (j - i₁) := by
    rw [hlock_final (j - i₁) (by omega) (by omega), show i₁ + (j - i₁) = j by omega]; exact hw
  have hwBall : w ∈ setBall2 D V T₁ (j - i₁ - 1) := by
    rw [← biUnion_setLayer2 D V T₁ (j - i₁) (by omega)]
    exact mem_biUnion.mpr ⟨j - i₁, mem_Icc.mpr ⟨by omega, le_rfl⟩, hwBu⟩
  obtain ⟨t, htT1, l₁, hl₁, wk₁⟩ := setBall2_walk hT₁V (j - i₁ - 1) w hwBall
  have hu₁t : D u₁ t = true := (mem_outN.mp (minFan3_V1_complete_T hfan1 reg hu₁N hu₁d1 htT1)).2
  obtain ⟨l₂, hl₂, hu₁_bfs⟩ := mem_biUnion.mp hu₁_punc
  have wk₂ := bfs_depth l₂ u₁ hu₁_bfs
  have hcyc := (Walk.step (hT₁V htT1) hu₁t wk₁).append wk₂
  exact free u₁ ((l₁ + 1) + l₂) (by have := (mem_Icc.mp hl₂).1; omega)
    (by have := (mem_Icc.mp hl₂).2; omega) hcyc

/-! ### 3. `Universal Monotone Rank` (Zero Measure Theory!) -/

/-- Strictly increasing nonnegative piecewise-quadratic function on `[0, 1]`:
`gQuarter s := s - s ^ 2 / 4 - (3 / 4) * min s (1 - s)`. -/
noncomputable def gQuarter (s : ℝ) : ℝ :=
  s - s ^ 2 / 4 - (3 / 4) * min s (1 - s)

/-- Globally convex antiderivative of `gQuarter` on `[0, 1]` (`GQuarter 0 = 0`, `GQuarter 1 = 11 / 48`). -/
noncomputable def GQuarter (q : ℝ) : ℝ :=
  if q ≤ 1 / 2 then (1 / 8) * q ^ 2 - q ^ 3 / 12
  else (7 / 8) * q ^ 2 - (3 / 4) * q + 3 / 16 - q ^ 3 / 12

theorem gQuarter_eq_lo {s : ℝ} (hs : s ≤ 1 / 2) :
    gQuarter s = (1 / 4) * s - s ^ 2 / 4 := by
  unfold gQuarter; rw [min_eq_left (by linarith)]; ring

theorem gQuarter_eq_hi {s : ℝ} (hs : 1 / 2 ≤ s) :
    gQuarter s = (7 / 4) * s - s ^ 2 / 4 - 3 / 4 := by
  unfold gQuarter; rw [min_eq_right (by linarith)]; ring

theorem gQuarter_nonneg {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : 0 ≤ gQuarter s := by
  by_cases h : s ≤ 1 / 2
  · rw [gQuarter_eq_lo h]; nlinarith
  · rw [gQuarter_eq_hi (by linarith)]; nlinarith

theorem gQuarter_mono {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    gQuarter a ≤ gQuarter b := by
  by_cases hb : b ≤ 1 / 2
  · rw [gQuarter_eq_lo (hab.trans hb), gQuarter_eq_lo hb]
    have : (1 / 4) * b - b ^ 2 / 4 - ((1 / 4) * a - a ^ 2 / 4) = (b - a) * (1 - a - b) / 4 := by ring
    nlinarith
  · by_cases ha : 1 / 2 ≤ a
    · rw [gQuarter_eq_hi ha, gQuarter_eq_hi (ha.trans hab)]
      have : (7 / 4) * b - b ^ 2 / 4 - 3 / 4 - ((7 / 4) * a - a ^ 2 / 4 - 3 / 4) =
          (b - a) * (7 - a - b) / 4 := by ring
      nlinarith
    · rw [gQuarter_eq_lo (by linarith), gQuarter_eq_hi (by linarith)]
      have h1 : (1 / 4) * a - a ^ 2 / 4 ≤ 1 / 16 := by nlinarith [sq_nonneg (a - 1 / 2)]
      have h2 : 1 / 16 ≤ (7 / 4) * b - b ^ 2 / 4 - 3 / 4 := by nlinarith [sq_nonneg (b - 1 / 2)]
      linarith

theorem gQuarter_lipschitz {a b : ℝ} (ha0 : 0 ≤ a) (_ha1 : a ≤ 1) (hb0 : 0 ≤ b) (_hb1 : b ≤ 1)
    (hab : a ≤ b) : gQuarter b - gQuarter a ≤ 2 * (b - a) := by
  by_cases hb : b ≤ 1 / 2
  · rw [gQuarter_eq_lo (hab.trans hb), gQuarter_eq_lo hb]; nlinarith
  · by_cases ha : 1 / 2 ≤ a
    · rw [gQuarter_eq_hi ha, gQuarter_eq_hi (ha.trans hab)]; nlinarith
    · rw [gQuarter_eq_hi (by linarith), gQuarter_eq_lo (by linarith)]
      have h1 : (1 / 16 : ℝ) - ((1 / 4) * a - a ^ 2 / 4) ≤ 2 * (1 / 2 - a) := by nlinarith
      have h2 : (7 / 4) * b - b ^ 2 / 4 - 3 / 4 - 1 / 16 ≤ 2 * (b - 1 / 2) := by nlinarith
      linarith

/-- Exact discrete right-Riemann step inequality: `GQuarter b - GQuarter a ≤ (b - a) * gQuarter b`! -/
theorem GQuarter_step_le {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    GQuarter b - GQuarter a ≤ (b - a) * gQuarter b := by
  by_cases hb : b ≤ 1 / 2
  · unfold GQuarter
    rw [ite_eq_left hb, ite_eq_left (hab.trans hb), gQuarter_eq_lo hb]
    have hid : (b - a) * ((1 / 4) * b - b ^ 2 / 4) - (((1 / 8) * b ^ 2 - b ^ 3 / 12) -
        ((1 / 8) * a ^ 2 - a ^ 3 / 12)) = (b - a) ^ 2 * (3 - 4 * b - 2 * a) / 24 := by ring
    have hnn : 0 ≤ (b - a) ^ 2 * (3 - 4 * b - 2 * a) / 24 := by
      have : 0 ≤ 3 - 4 * b - 2 * a := by linarith
      positivity
    linarith
  · by_cases ha : 1 / 2 ≤ a
    · by_cases ha_eq : a = 1 / 2
      · subst ha_eq
        unfold GQuarter
        rw [ite_eq_right hb, ite_eq_left le_rfl, gQuarter_eq_hi (by linarith)]
        have hid : (b - 1 / 2) * ((7 / 4) * b - b ^ 2 / 4 - 3 / 4) -
            (((7 / 8) * b ^ 2 - (3 / 4) * b + 3 / 16 - b ^ 3 / 12) -
             ((1 / 8) * (1 / 2) ^ 2 - (1 / 2) ^ 3 / 12)) =
            (b - 1 / 2) ^ 2 * (20 - 4 * b) / 24 := by ring
        have hnn : 0 ≤ (b - 1 / 2) ^ 2 * (20 - 4 * b) / 24 := by
          have : 0 ≤ 20 - 4 * b := by linarith
          positivity
        linarith
      · have ha_gt : 1 / 2 < a := lt_of_le_of_ne ha (Ne.symm ha_eq)
        unfold GQuarter
        rw [ite_eq_right hb, ite_eq_right (by linarith : ¬ a ≤ 1 / 2), gQuarter_eq_hi (by linarith)]
        have hid : (b - a) * ((7 / 4) * b - b ^ 2 / 4 - 3 / 4) -
            (((7 / 8) * b ^ 2 - (3 / 4) * b + 3 / 16 - b ^ 3 / 12) -
             ((7 / 8) * a ^ 2 - (3 / 4) * a + 3 / 16 - a ^ 3 / 12)) =
            (b - a) ^ 2 * (21 - 4 * b - 2 * a) / 24 := by ring
        have hnn : 0 ≤ (b - a) ^ 2 * (21 - 4 * b - 2 * a) / 24 := by
          have : 0 ≤ 21 - 4 * b - 2 * a := by linarith
          positivity
        linarith
    · -- Split at `1 / 2`: `G(b) - G(a) = (G(b) - G(1/2)) + (G(1/2) - G(a))`!
      have hlo : GQuarter (1 / 2) - GQuarter a ≤ (1 / 2 - a) * gQuarter (1 / 2) := by
        unfold GQuarter
        rw [ite_eq_left le_rfl, ite_eq_left (by linarith : a ≤ 1 / 2), gQuarter_eq_lo le_rfl]
        have hid : (1 / 2 - a) * ((1 / 4) * (1 / 2) - (1 / 2) ^ 2 / 4) -
            (((1 / 8) * (1 / 2) ^ 2 - (1 / 2) ^ 3 / 12) - ((1 / 8) * a ^ 2 - a ^ 3 / 12)) =
            (1 / 2 - a) ^ 2 * (1 - 2 * a) / 24 := by ring
        have hnn : 0 ≤ (1 / 2 - a) ^ 2 * (1 - 2 * a) / 24 := by
          have : 0 ≤ 1 - 2 * a := by linarith
          positivity
        linarith
      have hhi : GQuarter b - GQuarter (1 / 2) ≤ (b - 1 / 2) * gQuarter b := by
        unfold GQuarter
        rw [ite_eq_right hb, ite_eq_left le_rfl, gQuarter_eq_hi (by linarith)]
        have hid : (b - 1 / 2) * ((7 / 4) * b - b ^ 2 / 4 - 3 / 4) -
            (((7 / 8) * b ^ 2 - (3 / 4) * b + 3 / 16 - b ^ 3 / 12) -
             ((1 / 8) * (1 / 2) ^ 2 - (1 / 2) ^ 3 / 12)) =
            (b - 1 / 2) ^ 2 * (20 - 4 * b) / 24 := by ring
        have hnn : 0 ≤ (b - 1 / 2) ^ 2 * (20 - 4 * b) / 24 := by
          have : 0 ≤ 20 - 4 * b := by linarith
          positivity
        linarith
      have hgm := gQuarter_mono (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith : (1 / 2 : ℝ) ≤ b) hb1
      nlinarith

/-- Global convexity supporting-tangent inequality for `GQuarter` on `[0, 1]` (zero calculus!). -/
theorem GQuarter_tangent {x x₀ : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (h0 : 0 ≤ x₀) (h1 : x₀ ≤ 1) :
    GQuarter x₀ + gQuarter x₀ * (x - x₀) ≤ GQuarter x := by
  by_cases hle : x ≤ x₀
  · have hstep := GQuarter_step_le hx0 hle h1
    linarith
  · -- `x₀ < x`: check `G(x) - G(x₀) ≥ (x - x₀) * gQuarter x₀`!
    by_cases hx_lo : x ≤ 1 / 2
    · unfold GQuarter
      rw [ite_eq_left hx_lo, ite_eq_left (by linarith : x₀ ≤ 1 / 2), gQuarter_eq_lo (by linarith)]
      have hid : (((1 / 8) * x ^ 2 - x ^ 3 / 12) - ((1 / 8) * x₀ ^ 2 - x₀ ^ 3 / 12)) -
          ((1 / 4) * x₀ - x₀ ^ 2 / 4) * (x - x₀) = (x - x₀) ^ 2 * (3 - 2 * x - 4 * x₀) / 24 := by ring
      have hnn : 0 ≤ (x - x₀) ^ 2 * (3 - 2 * x - 4 * x₀) / 24 := by
        have : 0 ≤ 3 - 2 * x - 4 * x₀ := by linarith
        positivity
      linarith
    · by_cases hx0_hi : 1 / 2 ≤ x₀
      · by_cases hx0_eq : x₀ = 1 / 2
        · subst hx0_eq
          unfold GQuarter
          rw [ite_eq_right hx_lo, ite_eq_left le_rfl, gQuarter_eq_lo le_rfl]
          have hid : (((7 / 8) * x ^ 2 - (3 / 4) * x + 3 / 16 - x ^ 3 / 12) -
              ((1 / 8) * (1 / 2) ^ 2 - (1 / 2) ^ 3 / 12)) -
              ((1 / 4) * (1 / 2) - (1 / 2) ^ 2 / 4) * (x - 1 / 2) =
              (x - 1 / 2) ^ 2 * (19 - 2 * x) / 24 := by ring
          have hnn : 0 ≤ (x - 1 / 2) ^ 2 * (19 - 2 * x) / 24 := by
            have : 0 ≤ 19 - 2 * x := by linarith
            positivity
          linarith
        · have hx0_gt : 1 / 2 < x₀ := lt_of_le_of_ne hx0_hi (Ne.symm hx0_eq)
          unfold GQuarter
          rw [ite_eq_right hx_lo, ite_eq_right (by linarith : ¬ x₀ ≤ 1 / 2), gQuarter_eq_hi hx0_hi]
          have hid : (((7 / 8) * x ^ 2 - (3 / 4) * x + 3 / 16 - x ^ 3 / 12) -
              ((7 / 8) * x₀ ^ 2 - (3 / 4) * x₀ + 3 / 16 - x₀ ^ 3 / 12)) -
              ((7 / 4) * x₀ - x₀ ^ 2 / 4 - 3 / 4) * (x - x₀) =
              (x - x₀) ^ 2 * (21 - 2 * x - 4 * x₀) / 24 := by ring
          have hnn : 0 ≤ (x - x₀) ^ 2 * (21 - 2 * x - 4 * x₀) / 24 := by
            have : 0 ≤ 21 - 2 * x - 4 * x₀ := by linarith
            positivity
          linarith
      · -- `x₀ < 1 / 2 < x`: split at `1 / 2`!
        have hlo : GQuarter x₀ + gQuarter x₀ * (1 / 2 - x₀) ≤ GQuarter (1 / 2) := by
          unfold GQuarter
          rw [ite_eq_left le_rfl, ite_eq_left (by linarith : x₀ ≤ 1 / 2), gQuarter_eq_lo (by linarith)]
          have hid : (((1 / 8) * (1 / 2) ^ 2 - (1 / 2) ^ 3 / 12) - ((1 / 8) * x₀ ^ 2 - x₀ ^ 3 / 12)) -
              ((1 / 4) * x₀ - x₀ ^ 2 / 4) * (1 / 2 - x₀) = (1 / 2 - x₀) ^ 2 * (2 - 4 * x₀) / 24 := by ring
          have hnn : 0 ≤ (1 / 2 - x₀) ^ 2 * (2 - 4 * x₀) / 24 := by
            have : 0 ≤ 2 - 4 * x₀ := by linarith
            positivity
          linarith
        have hhi : GQuarter (1 / 2) + gQuarter (1 / 2) * (x - 1 / 2) ≤ GQuarter x := by
          unfold GQuarter
          rw [ite_eq_right hx_lo, ite_eq_left le_rfl, gQuarter_eq_lo le_rfl]
          have hid : (((7 / 8) * x ^ 2 - (3 / 4) * x + 3 / 16 - x ^ 3 / 12) -
              ((1 / 8) * (1 / 2) ^ 2 - (1 / 2) ^ 3 / 12)) -
              ((1 / 4) * (1 / 2) - (1 / 2) ^ 2 / 4) * (x - 1 / 2) =
              (x - 1 / 2) ^ 2 * (19 - 2 * x) / 24 := by ring
          have hnn : 0 ≤ (x - 1 / 2) ^ 2 * (19 - 2 * x) / 24 := by
            have : 0 ≤ 19 - 2 * x := by linarith
            positivity
          linarith
        have hgm := gQuarter_mono h0 (by linarith : x₀ ≤ 1 / 2) (by norm_num)
        nlinarith

/-- Discrete Jensen inequality for `GQuarter` over any finite probability measure `μ` on `V`! -/
theorem GQuarter_jensen {V : Finset ℕ} {μ q : ℕ → ℝ}
    (hnn : ∀ v ∈ V, 0 ≤ μ v) (hsum : ∑ v ∈ V, μ v = 1)
    (hq0 : ∀ v ∈ V, 0 ≤ q v) (hq1 : ∀ v ∈ V, q v ≤ 1) :
    GQuarter (∑ v ∈ V, μ v * q v) ≤ ∑ v ∈ V, μ v * GQuarter (q v) := by
  set qbar := ∑ v ∈ V, μ v * q v
  have hqb0 : 0 ≤ qbar := sum_nonneg fun v hv => mul_nonneg (hnn v hv) (hq0 v hv)
  have hqb1 : qbar ≤ 1 := by
    calc qbar ≤ ∑ v ∈ V, μ v * 1 := sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hq1 v hv) (hnn v hv)
      _ = 1 := by simp [hsum]
  have hpt : ∀ v ∈ V, μ v * (GQuarter qbar + gQuarter qbar * (q v - qbar)) ≤ μ v * GQuarter (q v) :=
    fun v hv => mul_le_mul_of_nonneg_left (GQuarter_tangent (hq0 v hv) (hq1 v hv) hqb0 hqb1) (hnn v hv)
  have htot := sum_le_sum hpt
  have hlhs : ∑ v ∈ V, μ v * (GQuarter qbar + gQuarter qbar * (q v - qbar)) = GQuarter qbar := by
    have hrew : ∀ v ∈ V, μ v * (GQuarter qbar + gQuarter qbar * (q v - qbar)) =
        μ v * GQuarter qbar + gQuarter qbar * (μ v * q v) - gQuarter qbar * qbar * μ v := fun _ _ => by ring
    rw [sum_congr rfl hrew, sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, ← mul_sum, hsum]
    dsimp only [qbar]; ring
  linarith

/-- Discrete Jensen inequality for `q ↦ q ^ 2 / 2` over any finite probability measure `μ` on `V`! -/
theorem half_sq_jensen {V : Finset ℕ} {μ q : ℕ → ℝ}
    (hnn : ∀ v ∈ V, 0 ≤ μ v) (hsum : ∑ v ∈ V, μ v = 1) :
    (∑ v ∈ V, μ v * q v) ^ 2 / 2 ≤ ∑ v ∈ V, μ v * ((q v) ^ 2 / 2) := by
  set qbar := ∑ v ∈ V, μ v * q v
  have hpt : ∀ v ∈ V, 0 ≤ μ v * ((q v - qbar) ^ 2 / 2) := fun v hv => by
    have := hnn v hv; positivity
  have htot : 0 ≤ ∑ v ∈ V, μ v * ((q v - qbar) ^ 2 / 2) := sum_nonneg hpt
  have hexp : ∑ v ∈ V, μ v * ((q v - qbar) ^ 2 / 2) =
      (∑ v ∈ V, μ v * ((q v) ^ 2 / 2)) - qbar * (∑ v ∈ V, μ v * q v) + (qbar ^ 2 / 2) * (∑ v ∈ V, μ v) := by
    have hrew : ∀ v ∈ V, μ v * ((q v - qbar) ^ 2 / 2) =
        μ v * ((q v) ^ 2 / 2) - qbar * (μ v * q v) + (qbar ^ 2 / 2) * μ v := fun _ _ => by ring
    rw [sum_congr rfl hrew, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
  rw [hexp, hsum] at htot
  dsimp only [qbar] at htot ⊢
  linarith

/-- **Finite `Universal Monotone Rank` Theorem (Zero Measure Theory!):**
Given any ordered finite chain `a 1, ..., a m` and `w 1, ..., w m` with `0 ≤ a t ≤ w t`,
cumulative sums `S t := ∑_{r=1}^t a r`, `q_v := S m ≤ 1`, and monotone lower bounds
`S t / (1 + ε) ≤ s t ≤ 1` (`0 ≤ ε`):
1. `q_v ^ 2 / 2 - ε / 2 ≤ ∑ t ∈ Icc 1 m, w t * s t`, AND
2. `GQuarter q_v - 2 * ε ≤ ∑ t ∈ Icc 1 m, w t * gQuarter (s t)`! -/
theorem universal_monotone_rank_finite {m : ℕ} {a w s : ℕ → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε)
    (ha_nn : ∀ t ∈ Icc 1 m, 0 ≤ a t)
    (haw : ∀ t ∈ Icc 1 m, a t ≤ w t)
    (hs0 : ∀ t ∈ Icc 1 m, 0 ≤ s t)
    (hs1 : ∀ t ∈ Icc 1 m, s t ≤ 1)
    (hq1 : ∑ t ∈ Icc 1 m, a t ≤ 1)
    (hdom : ∀ t ∈ Icc 1 m, (∑ r ∈ Icc 1 t, a r) / (1 + ε) ≤ s t) :
    let q_v := ∑ t ∈ Icc 1 m, a t
    (q_v ^ 2 / 2 - ε / 2 ≤ ∑ t ∈ Icc 1 m, w t * s t) ∧
    (GQuarter q_v - 2 * ε ≤ ∑ t ∈ Icc 1 m, w t * gQuarter (s t)) := by
  intro q_v
  have h1ε : (0 : ℝ) < 1 + ε := by linarith
  let S : ℕ → ℝ := fun k => ∑ r ∈ Icc 1 k, a r
  have hS_nn : ∀ k ≤ m, 0 ≤ S k := fun k hk =>
    sum_nonneg fun r hr => ha_nn r (mem_Icc.mpr ⟨(mem_Icc.mp hr).1, (mem_Icc.mp hr).2.trans hk⟩)
  have hS_le1 : ∀ k ≤ m, S k ≤ 1 := fun k hk =>
    (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hk) fun r hr _ => ha_nn r hr).trans hq1
  have hS_step : ∀ t, 1 ≤ t → S t = S (t - 1) + a t := fun t ht => by
    dsimp only [S]
    have heq : Icc 1 t = insert t (Icc 1 (t - 1)) := by
      ext r; simp only [mem_Icc, mem_insert]; omega
    rw [heq, sum_insert (by simp only [mem_Icc]; omega)]; ring
  -- Part 1: `∑ a_t * S_t ≥ q_v ^ 2 / 2`:
  have hsum_S : ∀ k ≤ m, (S k) ^ 2 / 2 ≤ ∑ t ∈ Icc 1 k, a t * S t := by
    intro k hk
    induction k with
    | zero => simp [S]
    | succ k' ih =>
      rw [sum_Icc_succ_top (by omega : 1 ≤ k' + 1)]
      have hst := hS_step (k' + 1) (by omega)
      rw [show k' + 1 - 1 = k' by omega] at hst
      have hih := ih (by omega)
      have hsq : 0 ≤ (a (k' + 1)) ^ 2 / 2 := by positivity
      have hid : (S k' + a (k' + 1)) ^ 2 / 2 =
          (S k') ^ 2 / 2 + a (k' + 1) * (S k' + a (k' + 1)) - (a (k' + 1)) ^ 2 / 2 := by ring
      rw [hst]
      linarith
  have hpart1 : q_v ^ 2 / 2 - ε / 2 ≤ ∑ t ∈ Icc 1 m, w t * s t := by
    have h1 : (1 / (1 + ε)) * ∑ t ∈ Icc 1 m, a t * S t ≤ ∑ t ∈ Icc 1 m, w t * s t := by
      rw [mul_sum]
      refine sum_le_sum fun t ht => ?_
      have hdom_t := hdom t ht
      have ha_t := ha_nn t ht
      have haw_t := haw t ht
      have hs_t := hs0 t ht
      calc (1 / (1 + ε)) * (a t * S t) = a t * (S t / (1 + ε)) := by ring
        _ ≤ a t * s t := mul_le_mul_of_nonneg_left hdom_t ha_t
        _ ≤ w t * s t := mul_le_mul_of_nonneg_right haw_t hs_t
    have h2 : q_v ^ 2 / 2 ≤ ∑ t ∈ Icc 1 m, a t * S t := hsum_S m le_rfl
    have hqv0 : 0 ≤ q_v := hS_nn m le_rfl
    have hqv1 : q_v ≤ 1 := hS_le1 m le_rfl
    have h3 : q_v ^ 2 / 2 - ε / 2 ≤ (1 / (1 + ε)) * (q_v ^ 2 / 2) := by
      have hdiff : (1 / (1 + ε)) * (q_v ^ 2 / 2) - (q_v ^ 2 / 2 - ε / 2) =
          ε * (1 + ε - q_v ^ 2) / (2 * (1 + ε)) := by field_simp [h1ε.ne']; ring
      have hnn : 0 ≤ ε * (1 + ε - q_v ^ 2) / (2 * (1 + ε)) := by
        have : q_v ^ 2 ≤ 1 := by nlinarith
        have : 0 ≤ 1 + ε - q_v ^ 2 := by linarith
        positivity
      linarith
    have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 1 / (1 + ε))
    linarith
  -- Part 2: `∑ a_t * gQuarter (S_t) ≥ GQuarter q_v`, and `gQuarter (S_t / (1 + ε)) ≥ gQuarter (S_t) - 2 * ε`:
  have hsum_G : ∀ k ≤ m, GQuarter (S k) ≤ ∑ t ∈ Icc 1 k, a t * gQuarter (S t) := by
    intro k hk
    induction k with
    | zero => simp [S, GQuarter]
    | succ k' ih =>
      rw [sum_Icc_succ_top (by omega : 1 ≤ k' + 1)]
      have hst := hS_step (k' + 1) (by omega)
      rw [show k' + 1 - 1 = k' by omega] at hst
      have ha_nn' := ha_nn (k' + 1) (mem_Icc.mpr ⟨by omega, hk⟩)
      have hstep := GQuarter_step_le (hS_nn k' (by omega)) (by linarith : S k' ≤ S (k' + 1)) (hS_le1 (k' + 1) hk)
      rw [show S (k' + 1) - S k' = a (k' + 1) by linarith] at hstep
      have hih := ih (by omega)
      linarith
  have hpart2 : GQuarter q_v - 2 * ε ≤ ∑ t ∈ Icc 1 m, w t * gQuarter (s t) := by
    have hpt : ∀ t ∈ Icc 1 m, a t * gQuarter (S t) - 2 * ε * a t ≤ w t * gQuarter (s t) := by
      intro t ht
      have ht1 := (mem_Icc.mp ht).1; have htm := (mem_Icc.mp ht).2
      have hSt0 := hS_nn t htm; have hSt1 := hS_le1 t htm
      have hdiv0 : 0 ≤ S t / (1 + ε) := by positivity
      have hdiv_le : S t / (1 + ε) ≤ S t := by
        rw [div_le_iff₀ h1ε]; nlinarith
      have hlip := gQuarter_lipschitz hdiv0 (hdiv_le.trans hSt1) hSt0 hSt1 hdiv_le
      have hdiff_le : S t - S t / (1 + ε) ≤ ε := by
        have hid : S t - S t / (1 + ε) = ε * S t / (1 + ε) := by field_simp [h1ε.ne']; ring
        rw [hid, div_le_iff₀ h1ε]; nlinarith
      have hmono_s := gQuarter_mono hdiv0 (hdom t ht) (hs1 t ht)
      have hgs_nn := gQuarter_nonneg (hs0 t ht) (hs1 t ht)
      have ha_t := ha_nn t ht
      have haw_t := haw t ht
      have hstep1 : gQuarter (S t) - 2 * ε ≤ gQuarter (s t) := by linarith
      calc a t * gQuarter (S t) - 2 * ε * a t = a t * (gQuarter (S t) - 2 * ε) := by ring
        _ ≤ a t * gQuarter (s t) := mul_le_mul_of_nonneg_left hstep1 ha_t
        _ ≤ w t * gQuarter (s t) := mul_le_mul_of_nonneg_right haw_t hgs_nn
    have hsum_pt := sum_le_sum hpt
    rw [sum_sub_distrib, ← mul_sum] at hsum_pt
    have hG := hsum_G m le_rfl
    have hqv1 : q_v ≤ 1 := hS_le1 m le_rfl
    have : 2 * ε * q_v ≤ 2 * ε := by nlinarith
    linarith
  exact ⟨hpart1, hpart2⟩

/-! ### 4. Theorem 4 — Net Run-End Absorption, Convex Penalty & Pointwise `L_ψ` Bounds -/

/-- **Theorem 4(1) — Pointwise `F_0` Run-End Cancellation:**
For every `s ∈ [0, 1]`, `0 ≤ u ≤ min s (1 - s)`, and `0 ≤ ρ`:
`gQuarter s - (1 / 4 + ρ) * u ≤ s - s ^ 2 / 4 - (1 + ρ) * u`! -/
theorem pointwise_F0_cancel {s u ρ : ℝ}
    (hu_le : u ≤ min s (1 - s)) :
    gQuarter s - (1 / 4 + ρ) * u ≤ s - s ^ 2 / 4 - (1 + ρ) * u := by
  unfold gQuarter; linarith

/-- **Theorem 4(2) — Exact Convex Penalty Bound on `V \ F_0`:**
For every `x ∈ [0, 1]`, `0 ≤ u ≤ min x (1 - x)`, and `0 ≤ ρ`:
`(1 / 4) * x ^ 2 + (1 + ρ) * u ≤ 1 / 4 + (5 / 8 + ρ) * u` (exact at `u = 0` and `u = 1 / 2`!)
AND `(1 / 4) * x ^ 2 + (1 + ρ) * u ≤ (1 / 4) * x + (1 + ρ) * u`! -/
theorem convex_penalty_nonfan {x u ρ : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hu0 : 0 ≤ u) (hu_le : u ≤ min x (1 - x)) :
    ((1 / 4) * x ^ 2 + (1 + ρ) * u ≤ 1 / 4 + (5 / 8 + ρ) * u) ∧
    ((1 / 4) * x ^ 2 + (1 + ρ) * u ≤ (1 / 4) * x + (1 + ρ) * u) := by
  have hux : u ≤ x := hu_le.trans (min_le_left _ _)
  have hu1x : u ≤ 1 - x := hu_le.trans (min_le_right _ _)
  have hu_half : u ≤ 1 / 2 := by linarith
  constructor
  · have hx_le : x ≤ 1 - u := by linarith
    have hsq : x ^ 2 ≤ (1 - u) ^ 2 := by nlinarith
    have hconv : (1 / 4) * (1 - u) ^ 2 + u - (1 / 4 + (5 / 8) * u) = -(1 / 4) * u * (1 / 2 - u) := by ring
    have hnp : -(1 / 4) * u * (1 / 2 - u) ≤ 0 := by nlinarith
    linarith
  · nlinarith

/-- **Theorem 4(3) — Exact `(M_F, M_V)` Elimination (`b4` and `b5`):**
Eliminates run-end masses `(M_F, M_V)` completely from the global discharging penalty,
yielding TWO pure `(p, q_var)` upper bounds (`(11 / 16 + ρ) * (1 - p)` and `(7 / 8 + ρ) * (1 - p) - (3 / 16) * q_var ^ 2`)! -/
theorem net_run_end_elim {p q_var M_F M_V S_cut ρ err_s err_m : ℝ}
    (hρ : 0 ≤ ρ) (hq_cut : q_var ^ 2 / 2 - err_s ≤ S_cut)
    (hMV_cut : S_cut + M_V ≤ 1 - p + err_m)
    (hMV_half : M_V ≤ (1 - p) / 2 + err_m)
    (hMFV_sum : M_F + M_V ≤ 1 - p + err_m) :
    ((1 / 4 + ρ) * M_F + (1 / 4) * (1 - p) + (5 / 8 + ρ) * M_V ≤
      (11 / 16 + ρ) * (1 - p) + (5 / 8 + ρ) * err_m) ∧
    ((1 / 4 + ρ) * M_F + (1 / 4) * (1 - p) + (5 / 8 + ρ) * M_V ≤
      (7 / 8 + ρ) * (1 - p) - (3 / 16) * q_var ^ 2 + (3 / 8) * err_s + (5 / 8 + ρ) * err_m) := by
  have hid : (1 / 4 + ρ) * M_F + (1 / 4) * (1 - p) + (5 / 8 + ρ) * M_V =
      (1 / 4) * (1 - p) + (1 / 4 + ρ) * (M_F + M_V) + (3 / 8) * M_V := by ring
  constructor
  · have h1 : (1 / 4 + ρ) * (M_F + M_V) ≤ (1 / 4 + ρ) * (1 - p + err_m) :=
      mul_le_mul_of_nonneg_left hMFV_sum (by linarith)
    linarith
  · have h1 : (1 / 4 + ρ) * (M_F + M_V) ≤ (1 / 4 + ρ) * (1 - p + err_m) :=
      mul_le_mul_of_nonneg_left hMFV_sum (by linarith)
    have hMV_q : M_V ≤ 1 - p - q_var ^ 2 / 2 + err_s + err_m := by linarith
    linarith

/-- Non-circular `F_weak_even D V q ⊆ V \ F_full D V q` (`α_w = 1 - 13 / b`, depends ONLY on `F_full` & `V1Clean`!).
Every `z ∈ F_weak_even` automatically satisfies `2 * δfull z + (1 / 2) * δexc z + 11 ≤ L_ψ(z)` in 3 lines
(placing ALL weak fans directly in `Vbig` so `V \ (F_full ∪ Vbig)` has `ψ = 1` identically!). -/
noncomputable def F_weak_even (D : CH.Digraph) (V : Finset ℕ) (q : ℕ) : Finset ℕ := by
  classical
  let b := q / 2
  let r := q + 3
  let M : ℝ := ((b * r : ℕ) : ℝ)
  let eps : ℝ := 1 / ((b : ℝ) + 1)
  let αw : ℝ := 1 - 13 / (b : ℝ)
  exact (V \ F_full D V q).filter (fun z =>
    let δfull : ℝ := ((bfs D V z b ∩ F_full D V q).card : ℝ) / (r : ℝ)
    let δcore : ℝ := ((bfs D V z b ∩ V1Clean D V q).card : ℝ) / (r : ℝ)
    let δexc : ℝ := δcore - min 1 δcore
    2 * δfull + (1 / 2) * δexc + 11 ≤
      (((puncture D V z b).card : ℝ) - M) +
      M * (Real.log ((((puncture D V z b).card : ℝ) +
        eps * ((puncture D V z b ∩ F_full D V q).card : ℝ)) / M) -
        Real.log (1 + αw * eps)))

theorem F_weak_even_subset (D : CH.Digraph) (V : Finset ℕ) (q : ℕ) :
    F_weak_even D V q ⊆ V := by
  classical exact (filter_subset _ _).trans sdiff_subset

theorem F_full_disjoint_F_weak_even (D : CH.Digraph) (V : Finset ℕ) (q : ℕ) :
    Disjoint (F_full D V q) (F_weak_even D V q) := by
  classical exact disjoint_right.mpr fun z hz => (mem_sdiff.mp (mem_filter.mp hz).1).2

/-- **3-Line Non-Circular `F_weak_even` Bound:**
Every `z ∈ F_weak_even` satisfies `2 * δfull z + (1 / 2) * δexc z + 11 ≤ L_ψ(z)` unconditionally! -/
theorem L_psi_Fweak_even_lb {D : CH.Digraph} {V : Finset ℕ} {q z : ℕ}
    (hq30 : 30 ≤ q) (hz : z ∈ F_weak_even D V q)
    (hppos : 0 < (puncture D V z (q / 2)).card) :
    let b := q / 2
    let r := q + 3
    let M : ℝ := ((b * r : ℕ) : ℝ)
    let eps : ℝ := 1 / ((b : ℝ) + 1)
    let αw : ℝ := 1 - 13 / (b : ℝ)
    let ψ : ℕ → ℝ := fun w => if w ∈ F_full D V q then 1 + eps else if w ∈ F_weak_even D V q then 1 + αw * eps else 1
    let Z : ℝ := ∑ u ∈ puncture D V z b, ψ u
    let δfull : ℝ := ((bfs D V z b ∩ F_full D V q).card : ℝ) / (r : ℝ)
    let δcore : ℝ := ((bfs D V z b ∩ V1Clean D V q).card : ℝ) / (r : ℝ)
    let δexc : ℝ := δcore - min 1 δcore
    2 * δfull + (1 / 2) * δexc + 11 ≤
      (((puncture D V z b).card : ℝ) - M) + M * (Real.log (Z / M) - Real.log (ψ z)) := by
  classical
  intro b r M eps αw ψ Z δfull δcore δexc
  have hb15 : 15 ≤ b := by dsimp only [b]; omega
  have heps : 0 < eps := by dsimp only [eps]; positivity
  have hαw : 0 ≤ αw := by
    dsimp only [αw]
    have : (13 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 13 ≤ b)
    have hbpos : (0 : ℝ) < (b : ℝ) := by linarith
    rw [sub_nonneg, div_le_one hbpos]; exact this
  have hMpos : 0 < M := by
    dsimp only [M, b, r]; exact_mod_cast Nat.mul_pos (by omega) (by omega)
  have hspec := (mem_filter.mp hz).2
  have hzNotF : z ∉ F_full D V q := (mem_sdiff.mp (mem_filter.mp hz).1).2
  have hψz : ψ z = 1 + αw * eps := by simp [ψ, hzNotF, hz]
  have hZf_le_Z : ((puncture D V z b).card : ℝ) + eps * ((puncture D V z b ∩ F_full D V q).card : ℝ) ≤ Z := by
    have h1 : ∀ u ∈ puncture D V z b, (1 : ℝ) + (if u ∈ F_full D V q then eps else 0) ≤ ψ u := fun u _ => by
      dsimp only [ψ]; split_ifs <;> nlinarith
    have h2 := sum_le_sum h1
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, ← sum_filter, sum_const, nsmul_eq_mul] at h2
    have hflt : (puncture D V z b).filter (fun u => u ∈ F_full D V q) = puncture D V z b ∩ F_full D V q := by
      ext u; simp [mem_filter, mem_inter]
    rw [hflt] at h2; linarith
  have hZf_pos : 0 < ((puncture D V z b).card : ℝ) + eps * ((puncture D V z b ∩ F_full D V q).card : ℝ) := by
    have : (0 : ℝ) < ((puncture D V z b).card : ℝ) := Nat.cast_pos.mpr hppos
    have : (0 : ℝ) ≤ eps * ((puncture D V z b ∩ F_full D V q).card : ℝ) :=
      mul_nonneg heps.le (Nat.cast_nonneg _)
    linarith
  have hlog_mono : Real.log ((((puncture D V z b).card : ℝ) + eps * ((puncture D V z b ∩ F_full D V q).card : ℝ)) / M) ≤
      Real.log (Z / M) :=
    Real.log_le_log (div_pos hZf_pos hMpos) (div_le_div_of_nonneg_right hZf_le_Z hMpos.le)
  rw [hψz]
  nlinarith

/-- Pointwise `L_ψ` lower bound on a clean `v ∈ F_0` (`|P_D(v, b)| ≥ M + (b - 1) - c`,
`Z(v) ≥ M + b + c + 2 * δ_b - (1 + 13 / b) * u - 2 / b`, where `b` includes `+1 = ε * |P_int|`):
proves `-2 * (1 - δ_b) + s_c - s_c ^ 2 / 4 - (1 + 13 / b) * u - 5 / b ≤ L_ψ(v)`! -/
theorem L_psi_F0_clean_lb {b c : ℕ} {P_card Z_val δ_b u : ℝ}
    (hb100 : 100 ≤ b) (hcb : c ≤ b - 1) (hδ0 : 0 ≤ δ_b) (hδ1 : δ_b ≤ 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hP_lb : ((b * (2 * b + 3) : ℕ) : ℝ) + ((b : ℝ) - 1) - (c : ℝ) ≤ P_card)
    (hZ_lb : ((b * (2 * b + 3) : ℕ) : ℝ) + (b : ℝ) + (c : ℝ) + 2 * δ_b -
      (1 + 13 / (b : ℝ)) * u - 2 / (b : ℝ) ≤ Z_val) :
    let M : ℝ := ((b * (2 * b + 3) : ℕ) : ℝ)
    let eps : ℝ := 1 / ((b : ℝ) + 1)
    let s_c : ℝ := ((b : ℝ) - (c : ℝ)) / (b : ℝ)
    (-2 : ℝ) * (1 - δ_b) + s_c - s_c ^ 2 / 4 - (1 + 13 / (b : ℝ)) * u - 5 / (b : ℝ) ≤
      (P_card - M) + M * (Real.log (Z_val / M) - Real.log (1 + eps)) := by
  intro M eps s_c
  have hbR : (100 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb100
  have hbpos : (0 : ℝ) < (b : ℝ) := by linarith
  have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  have hcbR : (c : ℝ) ≤ (b : ℝ) - 1 := by
    have : ((c : ℕ) : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by exact_mod_cast hcb
    rw [Nat.cast_sub (by omega : 1 ≤ b)] at this; push_cast at this; exact this
  have hMeq : M = (b : ℝ) * (2 * (b : ℝ) + 3) := by dsimp only [M]; push_cast; ring
  have hMpos : 0 < M := by rw [hMeq]; positivity
  -- Bound `-M * log (1 + eps) ≥ -(2 * b) - 2 / b`:
  have hlog_eps : Real.log (1 + eps) ≤ eps - eps ^ 2 / (2 * (1 + eps)) :=
    log_one_add_le_quad_even (by dsimp only [eps]; positivity)
  have hMeps : -M * Real.log (1 + eps) ≥ -(2 * (b : ℝ)) - 2 / (b : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hlog_eps hMpos.le
    have hcalc : M * (eps - eps ^ 2 / (2 * (1 + eps))) ≤ 2 * (b : ℝ) + 2 / (b : ℝ) := by
      rw [hMeq]; dsimp only [eps]
      have hden1 : (0 : ℝ) < (b : ℝ) + 1 := by linarith
      have hden2 : (0 : ℝ) < (b : ℝ) + 2 := by linarith
      have hid : (b : ℝ) * (2 * (b : ℝ) + 3) * (1 / ((b : ℝ) + 1) - (1 / ((b : ℝ) + 1)) ^ 2 / (2 * (1 + 1 / ((b : ℝ) + 1)))) =
          (b : ℝ) * (2 * (b : ℝ) + 3) * (2 * (b : ℝ) + 3) / (2 * ((b : ℝ) + 1) * ((b : ℝ) + 2)) := by
        field_simp [hden1.ne', hden2.ne']; ring
      rw [hid, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ((b : ℝ) + 1) * ((b : ℝ) + 2))]
      have hdiff : (2 * (b : ℝ) + 2 / (b : ℝ)) * (2 * ((b : ℝ) + 1) * ((b : ℝ) + 2)) -
          (b : ℝ) * (2 * (b : ℝ) + 3) * (2 * (b : ℝ) + 3) =
          3 * (b : ℝ) + 12 + 8 / (b : ℝ) := by field_simp [hbpos.ne']; ring
      have : 0 ≤ 3 * (b : ℝ) + 12 + 8 / (b : ℝ) := by positivity
      linarith
    linarith
  -- Bound `M * log (Z_val / M) ≥ ΔZ - ΔZ ^ 2 / (2 * M)`:
  set ΔZ : ℝ := (b : ℝ) + (c : ℝ) + 2 * δ_b - (1 + 13 / (b : ℝ)) * u - 2 / (b : ℝ)
  have hΔZ0 : 0 ≤ ΔZ := by
    dsimp only [ΔZ]
    have : (1 + 13 / (b : ℝ)) * u ≤ 2 := by
      have : 13 / (b : ℝ) ≤ 1 := by rw [div_le_one hbpos]; linarith
      nlinarith
    have : 2 / (b : ℝ) ≤ 1 := by rw [div_le_one hbpos]; linarith
    linarith
  have hZ_ge : M + ΔZ ≤ Z_val := by dsimp only [M, ΔZ]; linarith
  have hlog_Z : ΔZ - ΔZ ^ 2 / (2 * M) ≤ M * Real.log (Z_val / M) := by
    have h1 : Real.log (1 + ΔZ / M) ≤ Real.log (Z_val / M) := by
      refine Real.log_le_log (by positivity) ?_
      rw [show 1 + ΔZ / M = (M + ΔZ) / M by field_simp [hMpos.ne']]
      exact div_le_div_of_nonneg_right hZ_ge hMpos.le
    have h2 := log_one_add_ge_quad_even (by positivity : 0 ≤ ΔZ / M)
    have h3 := mul_le_mul_of_nonneg_left (h2.trans h1) hMpos.le
    have hid : M * (ΔZ / M - (ΔZ / M) ^ 2 / 2) = ΔZ - ΔZ ^ 2 / (2 * M) := by
      field_simp [hMpos.ne']
    linarith
  -- Bound `ΔZ ^ 2 / (2 * M) ≤ (2 - s_c) ^ 2 / 4 + 1 / b` keeping exact `2 * M = 4 * b ^ 2 + 6 * b`!
  have hquad_le : ΔZ ^ 2 / (2 * M) ≤ (2 - s_c) ^ 2 / 4 + 1 / (b : ℝ) := by
    have hΔZ_ub : ΔZ ≤ (2 - s_c) * (b : ℝ) + 2 := by
      dsimp only [ΔZ, s_c]
      have hsc_id : (2 - ((b : ℝ) - (c : ℝ)) / (b : ℝ)) * (b : ℝ) = (b : ℝ) + (c : ℝ) := by
        field_simp [hbpos.ne']; ring
      rw [hsc_id]
      have : 0 ≤ (1 + 13 / (b : ℝ)) * u := by positivity
      have : 0 ≤ 2 / (b : ℝ) := by positivity
      linarith
    have h2sc : 0 ≤ 2 - s_c := by
      dsimp only [s_c]; rw [sub_nonneg, div_le_iff₀ hbpos]; linarith
    have h2sc_ub : 2 - s_c ≤ 2 := by
      dsimp only [s_c]; have : 0 ≤ ((b : ℝ) - (c : ℝ)) / (b : ℝ) := div_nonneg (by linarith) hbpos.le; linarith
    have hsq1 : ΔZ ^ 2 ≤ ((2 - s_c) * (b : ℝ) + 2) ^ 2 := by nlinarith
    have h1 : ΔZ ^ 2 / (2 * M) ≤ ((2 - s_c) * (b : ℝ) + 2) ^ 2 / (2 * M) :=
      div_le_div_of_nonneg_right hsq1 (by positivity)
    have h2 : ((2 - s_c) * (b : ℝ) + 2) ^ 2 / (2 * M) ≤ (2 - s_c) ^ 2 / 4 + 1 / (b : ℝ) := by
      rw [hMeq, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ((b : ℝ) * (2 * (b : ℝ) + 3)))]
      have hdiff : ((2 - s_c) ^ 2 / 4 + 1 / (b : ℝ)) * (2 * ((b : ℝ) * (2 * (b : ℝ) + 3))) -
          ((2 - s_c) * (b : ℝ) + 2) ^ 2 =
          ((3 / 2) * (2 - s_c - 4 / 3) ^ 2 + 4 / 3) * (b : ℝ) + 2 := by
        field_simp [hbpos.ne']; ring
      have hnn : 0 ≤ ((3 / 2) * (2 - s_c - 4 / 3) ^ 2 + 4 / 3) * (b : ℝ) + 2 := by positivity
      linarith
    exact h1.trans h2
  have hsc_id : (2 - s_c) ^ 2 / 4 = 1 - s_c + s_c ^ 2 / 4 := by ring
  have hlog_Z' : ΔZ - ((2 - s_c) ^ 2 / 4 + 1 / (b : ℝ)) ≤ M * Real.log (Z_val / M) := by linarith
  have hP_lb' : M + ((b : ℝ) - 1) - (c : ℝ) ≤ P_card := hP_lb
  have hdiv5 : 2 / (b : ℝ) + 1 / (b : ℝ) + 2 / (b : ℝ) = 5 / (b : ℝ) := by ring
  have hMeps' : -(M * Real.log (1 + eps)) ≥ -(2 * (b : ℝ)) - 2 / (b : ℝ) := by linarith
  rw [mul_sub]
  dsimp only [ΔZ] at hlog_Z'
  linarith

/-- Pointwise `L_ψ` lower bound on a clean non-fan `v ∈ V_0 \ (F_0 ∪ F_weak_even)`:
`|P_D(v, b)| ≥ M - c`, `Z(v) ≥ M + c + 2 * δ_b - (1 + 13 / b) * u - 2 / b` (`ψ(v) = 1`),
proving `2 * δ_b - x_c ^ 2 / 4 - (1 + 13 / b) * u - 3 / b ≤ L_ψ(v)`! -/
theorem L_psi_nonfan_clean_lb {b c : ℕ} {P_card Z_val δ_b u : ℝ}
    (hb100 : 100 ≤ b) (hcb : c ≤ b - 1) (hδ0 : 0 ≤ δ_b) (hδ1 : δ_b ≤ 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hP_lb : ((b * (2 * b + 3) : ℕ) : ℝ) - (c : ℝ) ≤ P_card)
    (hZ_lb : ((b * (2 * b + 3) : ℕ) : ℝ) + (c : ℝ) + 2 * δ_b -
      (1 + 13 / (b : ℝ)) * u - 2 / (b : ℝ) ≤ Z_val) :
    let M : ℝ := ((b * (2 * b + 3) : ℕ) : ℝ)
    let x_c : ℝ := (c : ℝ) / (b : ℝ)
    2 * δ_b - x_c ^ 2 / 4 - (1 + 13 / (b : ℝ)) * u - 3 / (b : ℝ) ≤
      (P_card - M) + M * (Real.log (Z_val / M) - Real.log 1) := by
  intro M x_c
  rw [Real.log_one, sub_zero]
  have hbR : (100 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb100
  have hbpos : (0 : ℝ) < (b : ℝ) := by linarith
  have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  have hcbR : (c : ℝ) ≤ (b : ℝ) - 1 := by
    have : ((c : ℕ) : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by exact_mod_cast hcb
    rw [Nat.cast_sub (by omega : 1 ≤ b)] at this; push_cast at this; exact this
  have hMeq : M = (b : ℝ) * (2 * (b : ℝ) + 3) := by dsimp only [M]; push_cast; ring
  have hMpos : 0 < M := by rw [hMeq]; positivity
  set ΔZ : ℝ := (c : ℝ) + 2 * δ_b - (1 + 13 / (b : ℝ)) * u - 2 / (b : ℝ)
  have hZ_ge : M + ΔZ ≤ Z_val := by dsimp only [M, ΔZ]; linarith
  -- Split on `0 ≤ ΔZ` vs `ΔZ < 0`!
  by_cases hΔ : 0 ≤ ΔZ
  · have hlog_Z : ΔZ - ΔZ ^ 2 / (2 * M) ≤ M * Real.log (Z_val / M) := by
      have h1 : Real.log (1 + ΔZ / M) ≤ Real.log (Z_val / M) := by
        refine Real.log_le_log (by positivity) ?_
        rw [show 1 + ΔZ / M = (M + ΔZ) / M by field_simp [hMpos.ne']]
        exact div_le_div_of_nonneg_right hZ_ge hMpos.le
      have h2 := log_one_add_ge_quad_even (by positivity : 0 ≤ ΔZ / M)
      have h3 := mul_le_mul_of_nonneg_left (h2.trans h1) hMpos.le
      have hid : M * (ΔZ / M - (ΔZ / M) ^ 2 / 2) = ΔZ - ΔZ ^ 2 / (2 * M) := by
        field_simp [hMpos.ne']
      linarith
    have hΔ_ub : ΔZ ≤ (c : ℝ) + 2 := by
      dsimp only [ΔZ]
      have : 0 ≤ (1 + 13 / (b : ℝ)) * u := by positivity
      have : 0 ≤ 2 / (b : ℝ) := by positivity
      linarith
    have hquad : ΔZ ^ 2 / (2 * M) ≤ x_c ^ 2 / 4 + 1 / (b : ℝ) := by
      have hsq : ΔZ ^ 2 ≤ ((c : ℝ) + 2) ^ 2 := by nlinarith
      have h1 : ΔZ ^ 2 / (2 * M) ≤ ((c : ℝ) + 2) ^ 2 / (2 * M) :=
        div_le_div_of_nonneg_right hsq (by positivity)
      have h2 : ((c : ℝ) + 2) ^ 2 / (2 * M) ≤ x_c ^ 2 / 4 + 1 / (b : ℝ) := by
        dsimp only [x_c]; rw [hMeq]
        rw [show ((c : ℝ) / (b : ℝ)) ^ 2 / 4 + 1 / (b : ℝ) = ((c : ℝ) ^ 2 + 4 * (b : ℝ)) / (4 * (b : ℝ) ^ 2) by
          field_simp [hbpos.ne']]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
    have hlog_Z' : ΔZ - (x_c ^ 2 / 4 + 1 / (b : ℝ)) ≤ M * Real.log (Z_val / M) := by linarith
    have hP_lb' : M - (c : ℝ) ≤ P_card := hP_lb
    have hdiv3 : 2 / (b : ℝ) + 1 / (b : ℝ) = 3 / (b : ℝ) := by ring
    dsimp only [ΔZ] at hlog_Z'
    linarith
  · -- `ΔZ < 0`: then `-3 ≤ ΔZ < 0`, so `M * log (1 - (-ΔZ)/M) ≥ ΔZ - ΔZ^2 / (2*(M + ΔZ)) ≥ ΔZ - 1 / b`!
    push Not at hΔ
    have hΔ_lo : -3 ≤ ΔZ := by
      dsimp only [ΔZ]
      have : (1 + 13 / (b : ℝ)) * u ≤ 2 := by
        have : 13 / (b : ℝ) ≤ 1 := by rw [div_le_one hbpos]; linarith
        nlinarith
      have : 2 / (b : ℝ) ≤ 1 := by rw [div_le_one hbpos]; linarith
      linarith
    set v : ℝ := (-ΔZ) / M
    have hv0 : 0 ≤ v := by dsimp only [v]; exact div_nonneg (by linarith) hMpos.le
    have hv1 : v < 1 := by
      dsimp only [v]; rw [div_lt_one hMpos, hMeq]; nlinarith
    have hlog_v := log_one_sub_ge_quad hv0 hv1
    have hsub : 1 - v = (M + ΔZ) / M := by dsimp only [v]; field_simp [hMpos.ne']; ring
    have h1 : Real.log (1 - v) ≤ Real.log (Z_val / M) := by
      rw [hsub]
      refine Real.log_le_log (div_pos (by rw [hMeq]; nlinarith) hMpos)
        (div_le_div_of_nonneg_right hZ_ge hMpos.le)
    have h2 := mul_le_mul_of_nonneg_left (hlog_v.trans h1) hMpos.le
    have hsmall : M * (v ^ 2 / (2 * (1 - v))) ≤ 1 / (b : ℝ) := by
      rw [hsub]; dsimp only [v]
      have hMp : 0 < M + ΔZ := by rw [hMeq]; nlinarith
      rw [show M * (((-ΔZ) / M) ^ 2 / (2 * ((M + ΔZ) / M))) = ΔZ ^ 2 / (2 * (M + ΔZ)) by
        field_simp [hMpos.ne', hMp.ne']]
      rw [div_le_div_iff₀ (by positivity) hbpos, hMeq]
      have : ΔZ ^ 2 ≤ 9 := by nlinarith
      nlinarith
    have hid : M * (-v - v ^ 2 / (2 * (1 - v))) = ΔZ - M * (v ^ 2 / (2 * (1 - v))) := by
      dsimp only [v]; field_simp [hMpos.ne']
    have hxc_nn : 0 ≤ x_c ^ 2 / 4 := by positivity
    have hP_lb' : M - (c : ℝ) ≤ P_card := hP_lb
    have hlog_Z' : ΔZ - 1 / (b : ℝ) ≤ M * Real.log (Z_val / M) := by linarith
    have hdiv3 : 2 / (b : ℝ) + 1 / (b : ℝ) = 3 / (b : ℝ) := by ring
    dsimp only [ΔZ] at hlog_Z'
    linarith

/-! ### 5. Theorem 5 — Zero-`d_out`-Split 3-Branch Univariate Quadratic Certificate & Grand Closure -/

/-- **Theorem 5A — Parameterized Zero-`d_out`-Split 3-Branch Univariate Quadratic Certificate:**
For ANY `(al, be, eta, rho)` with `0 ≤ rho`, `al ≤ 9 / 16 - rho / 2`, and ANY
`(p, q_var, d_out, L_avg)` satisfying:
- `0 ≤ p ≤ 1`, `0 ≤ q_var ≤ p`, `0 ≤ d_out`, `q_var - (1 - al) * p - be ≤ d_out`,
- `2 * d_out - 2 * q_var + GQuarter q_var - (11 / 16 + rho) * (1 - p) - eta ≤ L_avg` (`b4`),
- `2 * d_out - 2 * q_var + GQuarter q_var - (7 / 8 + rho) * (1 - p) + (3 / 16) * q_var ^ 2 - eta ≤ L_avg` (`b5`),
and the 3 positive rational branch conditions (`hbr1, hbr2_0, hbr2_1, hbr3_B, hbr3_C`),
concludes **`-1 < L_avg`** (ZERO case split on `d_out`, ZERO grids, ZERO calculus)! -/
theorem discharging_poly_cert_general
    {al be eta rho p q_var d_out L_avg : ℝ}
    (hρ : 0 ≤ rho) (hal_lt : al < 1) (hal_elim : al ≤ 9 / 16 - rho / 2)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q_var) (hqp : q_var ≤ p)
    (hd0 : 0 ≤ d_out) (hd_lb : q_var - (1 - al) * p - be ≤ d_out)
    (hb4 : 2 * d_out - 2 * q_var + GQuarter q_var - (11 / 16 + rho) * (1 - p) - eta ≤ L_avg)
    (hb5 : 2 * d_out - 2 * q_var + GQuarter q_var - (7 / 8 + rho) * (1 - p) + (3 / 16) * q_var ^ 2 - eta ≤ L_avg)
    (hbr1 : let c5 := 7 / 8 + rho; let k5 := c5 / (1 - al)
      let B1 := -3 / 4 + 10449 / 120000 + k5 - 2
      let C1 := 3 / 16 - 1849 / 120000 - c5 - k5 * be - eta + 1
      0 < C1 - B1 ^ 2 / (4 * (363 / 400)))
    (hbr2_0 : let c4 := 11 / 16 + rho; let k4 := c4 / (1 - al)
      0 < -1849 / 120000 - c4 - k4 * be - eta + 1)
    (hbr2_1 : let c4 := 11 / 16 + rho; let k4 := c4 / (1 - al)
      0 < (-3 / 100) * (439 / 1000) ^ 2 + (10449 / 120000 + k4 - 2) * (439 / 1000) +
        (-1849 / 120000 - c4 - k4 * be - eta + 1))
    (hbr3_B : let c5 := 7 / 8 + rho; let k5 := c5 / (1 - al)
      0 ≤ 2 * (63 / 400) * (439 / 1000) + (10449 / 120000 + k5 - 2))
    (hbr3_C : let c5 := 7 / 8 + rho; let k5 := c5 / (1 - al)
      0 < (63 / 400) * (439 / 1000) ^ 2 + (10449 / 120000 + k5 - 2) * (439 / 1000) +
        (-1849 / 120000 - c5 - k5 * be - eta + 1)) :
    -1 < L_avg := by
  have h1al : 0 < 1 - al := by linarith
  have hq1 : q_var ≤ 1 := hqp.trans hp1
  -- Simultaneous elimination of `p` and `d_out` in ONE line for both `c4` and `c5`!
  set c4 : ℝ := 11 / 16 + rho
  set c5 : ℝ := 7 / 8 + rho
  set k4 : ℝ := c4 / (1 - al)
  set k5 : ℝ := c5 / (1 - al)
  have hk4_nn : 0 ≤ k4 := by dsimp only [k4, c4]; positivity
  have hk5_nn : 0 ≤ k5 := by dsimp only [k5, c5]; positivity
  have hk5_le2 : k5 ≤ 2 := by
    dsimp only [k5, c5]; rw [div_le_iff₀ h1al]; linarith
  have hk4_le2 : k4 ≤ 2 := by
    dsimp only [k4, c4]; rw [div_le_iff₀ h1al]; linarith
  have helim4 : k4 * (q_var - be) ≤ 2 * d_out + c4 * p := by
    have h1 := mul_le_mul_of_nonneg_left hd_lb hk4_nn
    have h2 : k4 * (1 - al) = c4 := by dsimp only [k4]; field_simp [h1al.ne']
    nlinarith
  have helim5 : k5 * (q_var - be) ≤ 2 * d_out + c5 * p := by
    have h1 := mul_le_mul_of_nonneg_left hd_lb hk5_nn
    have h2 : k5 * (1 - al) = c5 := by dsimp only [k5]; field_simp [h1al.ne']
    nlinarith
  -- Universal 1-line quadratic upper bound on `q_var ^ 3` on `[0, 1]` via `(1 - q) * (q - 43/100)^2 ≥ 0`!
  have hq3_ub : q_var ^ 3 / 12 ≤
      (186 / 1200) * q_var ^ 2 - (10449 / 120000) * q_var + 1849 / 120000 := by
    have hnn : 0 ≤ (1 - q_var) * (q_var - 43 / 100) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    linarith [show (1 - q_var) * (q_var - 43 / 100) ^ 2 =
      (186 / 100) * q_var ^ 2 - (10449 / 10000) * q_var + 1849 / 10000 - q_var ^ 3 by ring]
  -- 3 Pure Univariate Quadratic Branches in `q_var`:
  by_cases hq_hi : 1 / 2 < q_var
  · -- Branch 1 (`1 / 2 < q_var ≤ 1`): use `b5` + complete square over ALL `ℝ`!
    have hGQ : GQuarter q_var = (7 / 8) * q_var ^ 2 - (3 / 4) * q_var + 3 / 16 - q_var ^ 3 / 12 := by
      unfold GQuarter; rw [ite_eq_right (by linarith)]
    set B1 : ℝ := -3 / 4 + 10449 / 120000 + k5 - 2
    set C1 : ℝ := 3 / 16 - 1849 / 120000 - c5 - k5 * be - eta + 1
    have hpoly : (363 / 400) * q_var ^ 2 + B1 * q_var + C1 ≤ L_avg + 1 := by
      rw [hGQ] at hb5
      dsimp only [B1, C1]
      linarith only [hb5, helim5, hq3_ub]
    have hcs : (363 / 400) * q_var ^ 2 + B1 * q_var + C1 =
        (363 / 400) * (q_var + B1 / (2 * (363 / 400))) ^ 2 + (C1 - B1 ^ 2 / (4 * (363 / 400))) := by ring
    have hsq : 0 ≤ (363 / 400 : ℝ) * (q_var + B1 / (2 * (363 / 400))) ^ 2 := by positivity
    have hbr1' : 0 < C1 - B1 ^ 2 / (4 * (363 / 400)) := hbr1
    linarith only [hpoly, hcs, hsq, hbr1']
  · push Not at hq_hi
    have hGQ : GQuarter q_var = (1 / 8) * q_var ^ 2 - q_var ^ 3 / 12 := by
      unfold GQuarter; rw [ite_eq_left hq_hi]
    by_cases hq_mid : q_var ≤ 439 / 1000
    · -- Branch 2 (`0 ≤ q_var ≤ 439 / 1000`): use `b4` -> CONCAVE quadratic, positive at both endpoints!
      set B2 : ℝ := 10449 / 120000 + k4 - 2
      set C2 : ℝ := -1849 / 120000 - c4 - k4 * be - eta + 1
      have hpoly : (-3 / 100) * q_var ^ 2 + B2 * q_var + C2 ≤ L_avg + 1 := by
        rw [hGQ] at hb4
        dsimp only [B2, C2]
        linarith only [hb4, helim4, hq3_ub]
      set v0 : ℝ := C2
      set v1 : ℝ := (-3 / 100) * (439 / 1000) ^ 2 + B2 * (439 / 1000) + C2
      have hv0 : 0 < v0 := hbr2_0
      have hv1 : 0 < v1 := hbr2_1
      have hconc : (-3 / 100) * q_var ^ 2 + B2 * q_var + C2 =
          (v0 / (439 / 1000)) * (439 / 1000 - q_var) + (v1 / (439 / 1000)) * q_var +
          (3 / 100) * q_var * (439 / 1000 - q_var) := by
        dsimp only [v0, v1]; ring
      have hpos : 0 < (v0 / (439 / 1000)) * (439 / 1000 - q_var) + (v1 / (439 / 1000)) * q_var := by
        have h1 : 0 ≤ (v0 / (439 / 1000)) * (439 / 1000 - q_var) :=
          mul_nonneg (div_nonneg hv0.le (by norm_num)) (by linarith only [hq_mid])
        have h2 : 0 ≤ (v1 / (439 / 1000)) * q_var :=
          mul_nonneg (div_nonneg hv1.le (by norm_num)) hq0
        by_cases hqz : q_var = 0
        · subst hqz; linarith only [hv0]
        · have hqp' : 0 < q_var := lt_of_le_of_ne hq0 (Ne.symm hqz)
          have h2p : 0 < (v1 / (439 / 1000)) * q_var := mul_pos (div_pos hv1 (by norm_num)) hqp'
          linarith only [h1, h2p]
      have hquad_nn : 0 ≤ (3 / 100 : ℝ) * q_var * (439 / 1000 - q_var) :=
        mul_nonneg (mul_nonneg (by norm_num) hq0) (by linarith only [hq_mid])
      linarith only [hpoly, hconc, hpos, hquad_nn]
    · -- Branch 3 (`439 / 1000 < q_var ≤ 1 / 2`): use `b5` -> CONVEX & INCREASING in `t = q_var - 439 / 1000`!
      set B3_raw : ℝ := 10449 / 120000 + k5 - 2
      set C3_raw : ℝ := -1849 / 120000 - c5 - k5 * be - eta + 1
      have hpoly : (63 / 400) * q_var ^ 2 + B3_raw * q_var + C3_raw ≤ L_avg + 1 := by
        rw [hGQ] at hb5
        dsimp only [B3_raw, C3_raw]
        linarith only [hb5, helim5, hq3_ub]
      set t : ℝ := q_var - 439 / 1000
      have ht0 : 0 ≤ t := by dsimp only [t]; linarith only [hq_mid]
      have hexp : (63 / 400) * q_var ^ 2 + B3_raw * q_var + C3_raw =
          (63 / 400) * t ^ 2 +
          (2 * (63 / 400) * (439 / 1000) + B3_raw) * t +
          ((63 / 400) * (439 / 1000) ^ 2 + B3_raw * (439 / 1000) + C3_raw) := by
        dsimp only [t]; ring
      have h1 : 0 ≤ (63 / 400 : ℝ) * t ^ 2 := by positivity
      have hbr3_B' : 0 ≤ 2 * (63 / 400) * (439 / 1000) + B3_raw := hbr3_B
      have hbr3_C' : 0 < (63 / 400) * (439 / 1000) ^ 2 + B3_raw * (439 / 1000) + C3_raw := hbr3_C
      have h2 : 0 ≤ (2 * (63 / 400) * (439 / 1000) + B3_raw) * t := mul_nonneg hbr3_B' ht0
      linarith only [hpoly, hexp, h1, h2, hbr3_C']

/-- **Theorem 5B — Concrete Uniform Certificate for ALL Even `q ≥ 3000` (`al = 0.5475, be = 0.0576, eta = 0.0235, rho = 0.0047`):**
Clears `-1` with `+0.0067` to `+0.0145` margin on ALL 3 branches! -/
theorem discharging_poly_cert_ge_3000
    {p q_var d_out L_avg : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q_var) (hqp : q_var ≤ p)
    (hd0 : 0 ≤ d_out) (hd_lb : q_var - (1 - 5475 / 10000) * p - 576 / 10000 ≤ d_out)
    (hb4 : 2 * d_out - 2 * q_var + GQuarter q_var - (11 / 16 + 47 / 10000) * (1 - p) - 235 / 10000 ≤ L_avg)
    (hb5 : 2 * d_out - 2 * q_var + GQuarter q_var - (7 / 8 + 47 / 10000) * (1 - p) +
      (3 / 16) * q_var ^ 2 - 235 / 10000 ≤ L_avg) :
    -1 < L_avg :=
  discharging_poly_cert_general
    (al := 5475 / 10000) (be := 576 / 10000) (eta := 235 / 10000) (rho := 47 / 10000)
    (by norm_num) (by norm_num) (by norm_num)
    hp0 hp1 hq0 hqp hd0 hd_lb hb4 hb5
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Theorem 5C — Sharp Uniform Certificate for ALL Even `q ≥ 800` (Clean `η_in ≤ 7.3 / b, η_L ≤ 2.5 / b` Regime):**
Clears `-1` on ALL 3 branches with `al = 0.5343, be = 0.0610, eta = 0.0063, rho = 0.0150`! -/
theorem discharging_poly_cert_ge_800_clean
    {p q_var d_out L_avg : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q_var) (hqp : q_var ≤ p)
    (hd0 : 0 ≤ d_out) (hd_lb : q_var - (1 - 5343 / 10000) * p - 610 / 10000 ≤ d_out)
    (hb4 : 2 * d_out - 2 * q_var + GQuarter q_var - (11 / 16 + 150 / 10000) * (1 - p) - 63 / 10000 ≤ L_avg)
    (hb5 : 2 * d_out - 2 * q_var + GQuarter q_var - (7 / 8 + 150 / 10000) * (1 - p) +
      (3 / 16) * q_var ^ 2 - 63 / 10000 ≤ L_avg) :
    -1 < L_avg :=
  discharging_poly_cert_general
    (al := 5343 / 10000) (be := 610 / 10000) (eta := 63 / 10000) (rho := 150 / 10000)
    (by norm_num) (by norm_num) (by norm_num)
    hp0 hp1 hq0 hqp hd0 hd_lb hb4 hb5
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ### 6. Even-`q` Pillar 1 (`q ≥ 80`) & Grand Route 1B Even-`q` Closure (`q ≥ 6000`) -/

theorem binomial_three_term_nat_even {q : ℕ} (hq1 : 1 ≤ q) :
    ∀ m, 3 ≤ m →
      (q - 1) ^ (m - 3) *
        (6 * (q - 1) ^ 3 + 6 * m * (q - 1) ^ 2 + 3 * m * (m - 1) * (q - 1) + m * (m - 1) * (m - 2)) ≤
        6 * q ^ m := by
  intro m hm3
  induction m, hm3 using Nat.le_induction with
  | base =>
    simp only [Nat.sub_self, pow_zero, one_mul]
    set a := q - 1
    have hq_eq : q = a + 1 := by dsimp only [a]; omega
    rw [hq_eq]; ring_nf; exact le_rfl
  | succ m hm3 ih =>
    set a := q - 1
    have hq_eq : q = a + 1 := by dsimp only [a]; omega
    have hstep_poly :
        a * (6 * a ^ 3 + 6 * (m + 1) * a ^ 2 + 3 * (m + 1) * (m + 1 - 1) * a +
              (m + 1) * (m + 1 - 1) * (m + 1 - 2)) ≤
          q * (6 * a ^ 3 + 6 * m * a ^ 2 + 3 * m * (m - 1) * a + m * (m - 1) * (m - 2)) := by
      have hm1 : m + 1 - 1 = m := by omega
      have hm2 : m + 1 - 2 = m - 1 := by omega
      rw [hm1, hm2, hq_eq]
      zify [show 1 ≤ m by omega, show 2 ≤ m by omega]
      have hmnn : (0 : ℤ) ≤ (m : ℤ) * ((m : ℤ) - 1) * ((m : ℤ) - 2) := by
        have h1 : (0 : ℤ) ≤ (m : ℤ) := Nat.cast_nonneg m
        have h2 : (0 : ℤ) ≤ (m : ℤ) - 1 := by omega
        have h3 : (0 : ℤ) ≤ (m : ℤ) - 2 := by omega
        positivity
      have hid : ((a : ℤ) + 1) * (6 * (a : ℤ) ^ 3 + 6 * (m : ℤ) * (a : ℤ) ^ 2 +
            3 * (m : ℤ) * ((m : ℤ) - 1) * (a : ℤ) + (m : ℤ) * ((m : ℤ) - 1) * ((m : ℤ) - 2)) -
          (a : ℤ) * (6 * (a : ℤ) ^ 3 + 6 * ((m : ℤ) + 1) * (a : ℤ) ^ 2 +
            3 * ((m : ℤ) + 1) * (m : ℤ) * (a : ℤ) + ((m : ℤ) + 1) * (m : ℤ) * ((m : ℤ) - 1)) =
          (m : ℤ) * ((m : ℤ) - 1) * ((m : ℤ) - 2) := by ring
      linarith
    have hpow : a ^ (m + 1 - 3) = a ^ (m - 3) * a := by
      rw [show m + 1 - 3 = (m - 3) + 1 by omega, pow_succ]
    calc a ^ (m + 1 - 3) *
          (6 * a ^ 3 + 6 * (m + 1) * a ^ 2 + 3 * (m + 1) * (m + 1 - 1) * a +
            (m + 1) * (m + 1 - 1) * (m + 1 - 2))
        = a ^ (m - 3) * (a * (6 * a ^ 3 + 6 * (m + 1) * a ^ 2 + 3 * (m + 1) * (m + 1 - 1) * a +
            (m + 1) * (m + 1 - 1) * (m + 1 - 2))) := by rw [hpow, Nat.mul_assoc]
      _ ≤ a ^ (m - 3) * (q * (6 * a ^ 3 + 6 * m * a ^ 2 + 3 * m * (m - 1) * a + m * (m - 1) * (m - 2))) :=
          Nat.mul_le_mul_left _ hstep_poly
      _ = q * (a ^ (m - 3) * (6 * a ^ 3 + 6 * m * a ^ 2 + 3 * m * (m - 1) * a + m * (m - 1) * (m - 2))) := by ring
      _ ≤ q * (6 * q ^ m) := Nat.mul_le_mul_left q ih
      _ = 6 * q ^ (m + 1) := by rw [pow_succ]; ring

theorem above_diag_ball_recurrence_even {D : CH.Digraph} {W : Finset ℕ} {q u₀ t_max : ℕ}
    (hq2 : 2 ≤ q) (htq : t_max < q) (free : QFree D W q) (hu₀ : u₀ ∈ W)
    (hdeg : ∀ s < t_max, ∀ x ∈ ball D W u₀ s, q + 1 ≤ (outN D W x).card) :
    ∀ t < t_max,
      q ^ t * (q * q - (puncture D W u₀ (t + 1)).card) ≤
        (q - 1) ^ t * ((q - 1) * q) := by
  classical
  intro t
  induction t with
  | zero =>
    intro h0
    simp only [pow_zero, one_mul, Nat.zero_add]
    have h1 : (puncture D W u₀ 1).card = (outN D W u₀).card := by
      rw [puncture_card, Icc_self, sum_singleton, bfs_one_eq_outN free (by omega) hu₀]
    have hdu := hdeg 0 h0 u₀ (self_mem_ball hu₀)
    have hmul : (q - 1) * q + q = q * q := by
      cases q with
      | zero => omega
      | succ q' => simp only [Nat.add_sub_cancel]; ring
    rw [h1]; omega
  | succ t ih =>
    intro ht1
    have ih' := ih (by omega)
    set S := puncture D W u₀ (t + 1)
    set Lnxt := bfs D W u₀ (t + 2)
    have hcard_next : (puncture D W u₀ (t + 2)).card = S.card + Lnxt.card :=
      puncture_next_card D W u₀ (t + 1)
    by_cases hfull : q * q ≤ (puncture D W u₀ (t + 2)).card
    · have h0 : q * q - (puncture D W u₀ (t + 2)).card = 0 := by omega
      rw [h0, Nat.mul_zero]; exact Nat.zero_le _
    · have hstep_ineq : q * (q * q - (S.card + Lnxt.card)) ≤
          (q - 1) * (q * q - S.card) := by
        by_cases ha_big : q ≤ Lnxt.card
        · zify [show S.card + Lnxt.card ≤ q * q by omega,
                show S.card ≤ q * q by omega, show 1 ≤ q by omega]
          have h1 : (q : ℤ) ≤ (Lnxt.card : ℤ) := by exact_mod_cast ha_big
          have hS0 : (0 : ℤ) ≤ (S.card : ℤ) := Nat.cast_nonneg _
          have hq0 : (0 : ℤ) ≤ (q : ℤ) := Nat.cast_nonneg _
          nlinarith only [h1, hS0, hq0]
        · have ha_lt : Lnxt.card < q := by omega
          have hSne : S.Nonempty := by
            have h1 : (puncture D W u₀ 1).card ≤ S.card := card_le_card (puncture_mono (by omega))
            have h2 : (puncture D W u₀ 1).card = (outN D W u₀).card := by
              rw [puncture_card, Icc_self, sum_singleton, bfs_one_eq_outN free (by omega) hu₀]
            have h3 := hdeg 0 (by omega) u₀ (self_mem_ball hu₀)
            exact card_pos.mp (by omega)
          have hSV : S ⊆ W := fun x hx => puncture_sub hu₀ hx
          have hpu : puncture D W u₀ (t + 2) = S ∪ Lnxt := by
            dsimp only [S, Lnxt]; unfold puncture
            have hIcc : Icc 1 (t + 2) = insert (t + 2) (Icc 1 (t + 1)) := by
              ext i; simp only [mem_Icc, mem_insert]; omega
            rw [hIcc, biUnion_insert, union_comm]
          have hSdeg : ∀ x ∈ S, q - Lnxt.card ≤ (outN D S x).card := by
            intro x hx
            have hxB : x ∈ ball D W u₀ (t + 1) := by
              rw [ball_eq_insert_puncture hu₀ (t + 1)]; exact mem_insert_of_mem hx
            have hdx := hdeg (t + 1) ht1 x hxB
            have hsplit : outN D W x ⊆ outN D S x ∪ Lnxt := by
              intro y hy
              have hy2 : y ∈ puncture D W u₀ (t + 2) :=
                puncture_step (k := t + 1) free hu₀ (by omega) hx hy
              rw [hpu] at hy2
              rcases mem_union.mp hy2 with hyS | hyL
              · exact mem_union_left _ (mem_outN.mpr ⟨hyS, (mem_outN.mp hy).2⟩)
              · exact mem_union_right _ hyL
            have hc := hdx.trans ((card_le_card hsplit).trans (card_union_le _ _))
            omega
          have hbig := above_diagonal_all (q := q) (r := q - Lnxt.card) (by omega)
            D S hSne hSdeg (free.mono_set hSV)
          zify [show S.card + Lnxt.card ≤ q * q by omega,
                show S.card ≤ q * q by omega, show 1 ≤ q by omega,
                show Lnxt.card ≤ q by omega] at hbig ⊢
          nlinarith only [hbig]
      calc q ^ (t + 1) * (q * q - (puncture D W u₀ (t + 2)).card)
          = q ^ t * (q * (q * q - (S.card + Lnxt.card))) := by rw [hcard_next, pow_succ]; ring
        _ ≤ q ^ t * ((q - 1) * (q * q - S.card)) := Nat.mul_le_mul_left _ hstep_ineq
        _ = (q - 1) * (q ^ t * (q * q - S.card)) := by ring
        _ ≤ (q - 1) * ((q - 1) ^ t * ((q - 1) * q)) := Nat.mul_le_mul_left _ ih'
        _ = (q - 1) ^ (t + 1) * ((q - 1) * q) := by rw [pow_succ]; ring

/-- **Even-`q` Pillar 1 (`even_interior_no_backarc_ge_80`):**
Exact even-`q` counterpart of `Subdiag3Struct.interior_no_backarc_q3_ge_77` (using `2 * (q / 2 - 2) = q - 4`
and our verified all-positive degree-5 polynomial in `v = q - 80`). -/
theorem even_interior_no_backarc_ge_80 {D : CH.Digraph} {V M_j : Finset ℕ} {L : ℕ → Finset ℕ}
    {q j z0 : ℕ}
    (hq80 : 80 ≤ q) (heven : q % 2 = 0) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 3)
    (hj2 : 2 ≤ j) (_hjb : j ≤ q / 2)
    (sub : ∀ i, 1 ≤ i → i ≤ j + 1 → L i ⊆ V)
    (stepL : ∀ i, 1 ≤ i → i ≤ j → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (hU_prev_card : ((Icc 1 (j - 2)).biUnion L).card ≤ (q / 2 - 2) * (q + 3))
    (hprev_card : (L (j - 1)).card ≤ q + 3)
    (hprev_fan : HasMinFanDelta D V q 3 (L (j - 1)) (L j))
    (hLj_card : (L j).card = q + 2)
    (hMj_sub : M_j ⊆ L j) (hMj_card : M_j.card = q + 1)
    (hz0 : z0 ∈ L j \ M_j) :
    Disjoint (outN D V z0) ((Icc 1 (j - 1)).biUnion L) := by
  classical
  obtain ⟨Nprev, hNprev_sub, hNprev_fan⟩ := hprev_fan
  have hz0_Lj : z0 ∈ L j := (mem_sdiff.mp hz0).1
  have hz0_V : z0 ∈ V := sub j (by omega) (by omega) hz0_Lj
  have hLj_eq : L j = insert z0 M_j := by
    have hsub_ins : insert z0 M_j ⊆ L j := insert_subset hz0_Lj hMj_sub
    have hcard_ins : (insert z0 M_j).card = q + 2 := by
      rw [card_insert_of_notMem (mem_sdiff.mp hz0).2, hMj_card]
    exact (eq_of_subset_of_card_le hsub_ins (by omega)).symm
  have hno_hit_Nprev : ∀ x ∈ Nprev, ∀ m, m + 7 ≤ q → ¬ Walk D V z0 x m := fun x hx m hm wk =>
    minFan3_no_short_walk_T_to_N' (by omega) free reg hNprev_fan hz0_Lj hx (by omega) wk
  set U_prev := (Icc 1 (j - 2)).biUnion L
  set R_prev := L (j - 1) \ Nprev
  have hR_le2 : R_prev.card ≤ 2 := by
    have := card_sdiff_add_card_eq_card hNprev_sub
    have := hNprev_fan.2.2.2.1; dsimp only [R_prev]; omega
  refine disjoint_left.mpr fun u1 hu1_out hu1_Uj => ?_
  have hz0_u1 : D z0 u1 = true := (mem_outN.mp hu1_out).2
  have hu1_V : u1 ∈ V := (mem_outN.mp hu1_out).1
  have hu1_not_Nprev : u1 ∉ Nprev := fun hm =>
    hno_hit_Nprev u1 hm 1 (by omega) (.step hu1_V hz0_u1 (.refl u1))
  have hex_uStar : ∃ uStar ∈ U_prev, ∃ l ≤ 2, Walk D V z0 uStar l := by
    obtain ⟨i, hi, hu1i⟩ := mem_biUnion.mp hu1_Uj
    obtain ⟨hi1, hij1⟩ := mem_Icc.mp hi
    by_cases hi_lt : i ≤ j - 2
    · exact ⟨u1, mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hi1, hi_lt⟩, hu1i⟩, 1, by omega,
        .step hu1_V hz0_u1 (.refl u1)⟩
    · have hi_eq : i = j - 1 := by omega
      have hu1_Lprev : u1 ∈ L (j - 1) := hi_eq ▸ hu1i
      have hu1_R : u1 ∈ R_prev := mem_sdiff.mpr ⟨hu1_Lprev, hu1_not_Nprev⟩
      have hsub_out : outN D V u1 \ U_prev ⊆ R_prev.erase u1 ∪ M_j := by
        intro y hy
        obtain ⟨hy_out, hy_notU⟩ := mem_sdiff.mp hy
        have hyV : y ∈ V := (mem_outN.mp hy_out).1
        have hu1y : D u1 y = true := (mem_outN.mp hy_out).2
        obtain ⟨a, ha, hya⟩ := mem_biUnion.mp (stepL (j - 1) (by omega) (by omega) u1 hu1_Lprev hy_out)
        obtain ⟨ha1, haj⟩ := mem_Icc.mp ha
        by_cases ha_prev : a ≤ j - 2
        · exact (hy_notU (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨ha1, ha_prev⟩, hya⟩)).elim
        · by_cases ha_j1 : a = j - 1
          · have hyL : y ∈ L (j - 1) := ha_j1 ▸ hya
            have hyne : y ≠ u1 := fun he => loopfree free (by omega) hu1_V (he ▸ hu1y)
            have hyNotN : y ∉ Nprev := fun hm =>
              hno_hit_Nprev y hm 2 (by omega) (.step hu1_V hz0_u1 (.step hyV hu1y (.refl y)))
            exact mem_union_left _ (mem_erase.mpr ⟨hyne, mem_sdiff.mpr ⟨hyL, hyNotN⟩⟩)
          · have hyLj : y ∈ L j := (show a = j by omega) ▸ hya
            rw [hLj_eq, mem_insert] at hyLj
            rcases hyLj with hyz | hyM
            · rw [hyz] at hu1y
              exact (free z0 2 (by omega) (by omega)
                (Walk.step hu1_V hz0_u1 (Walk.step hz0_V hu1y (.refl z0)))).elim
            · exact mem_union_right _ hyM
      have hcard_rhs : (R_prev.erase u1 ∪ M_j).card ≤ q + 2 := by
        have h1 := card_union_le (R_prev.erase u1) M_j
        have h2 : (R_prev.erase u1).card = R_prev.card - 1 := card_erase_of_mem hu1_R
        omega
      have hex_in : (outN D V u1 ∩ U_prev).Nonempty := by
        by_contra h0
        rw [not_nonempty_iff_eq_empty] at h0
        have hsub_s : outN D V u1 ⊆ outN D V u1 \ U_prev := fun y hy =>
          mem_sdiff.mpr ⟨hy, fun hU => by
            have : y ∈ outN D V u1 ∩ U_prev := mem_inter.mpr ⟨hy, hU⟩
            rw [h0] at this; exact notMem_empty y this⟩
        have := (reg u1 hu1_V).ge.trans ((card_le_card (hsub_s.trans hsub_out)).trans hcard_rhs)
        omega
      obtain ⟨uStar, huStar⟩ := hex_in
      obtain ⟨huStar_out, huStar_U⟩ := mem_inter.mp huStar
      exact ⟨uStar, huStar_U, 2, le_rfl,
        .step hu1_V hz0_u1 (.step (mem_outN.mp huStar_out).1 (mem_outN.mp huStar_out).2 (.refl uStar))⟩
  obtain ⟨uStar, huStar_U, lStar, hlStar, wkStar⟩ := hex_uStar
  have hU_sub_V : U_prev ⊆ V := biUnion_subset.mpr fun i hi =>
    sub i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
  have hdeg_U : ∀ s < q - 10, ∀ x ∈ ball D U_prev uStar s, q + 1 ≤ (outN D U_prev x).card := by
    intro s hs x hxB
    obtain ⟨hxU, m, hms, wk_x⟩ := mem_ball.mp hxB
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hxU
    have hxV : x ∈ V := hU_sub_V hxU
    have hsplit : outN D V x ⊆ outN D U_prev x ∪ R_prev := by
      intro y hy
      have hyV : y ∈ V := (mem_outN.mp hy).1
      have hxy : D x y = true := (mem_outN.mp hy).2
      obtain ⟨a, ha, hya⟩ := mem_biUnion.mp (stepL i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) x hxi hy)
      obtain ⟨ha1, _⟩ := mem_Icc.mp ha
      by_cases ha_prev : a ≤ j - 2
      · exact mem_union_left _ (mem_outN.mpr ⟨mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨ha1, ha_prev⟩, hya⟩, hxy⟩)
      · have hyL : y ∈ L (j - 1) := (show a = j - 1 by have := (mem_Icc.mp hi).2; have := (mem_Icc.mp ha).2; omega) ▸ hya
        have hyNotN : y ∉ Nprev := fun hm =>
          hno_hit_Nprev y hm (lStar + m + 1) (by omega) ((wkStar.append (wk_x.mono hU_sub_V)).snoc hyV hxy)
        exact mem_union_right _ (mem_sdiff.mpr ⟨hyL, hyNotN⟩)
    have hc := (reg x hxV).ge.trans ((card_le_card hsplit).trans (card_union_le _ _))
    omega
  have hrec := above_diag_ball_recurrence_even (D := D) (W := U_prev) (q := q) (u₀ := uStar) (t_max := q - 10)
    (by omega) (by omega) (free.mono_set hU_sub_V) huStar_U hdeg_U (q - 11) (by omega)
  rw [show q - 11 + 1 = q - 10 by omega] at hrec
  have hSp_le : (puncture D U_prev uStar (q - 10)).card ≤ U_prev.card :=
    card_le_card fun x hx => puncture_sub huStar_U hx
  set m := q - 11
  set Den := 6 * (q - 1) ^ 3 + 6 * m * (q - 1) ^ 2 + 3 * m * (m - 1) * (q - 1) + m * (m - 1) * (m - 2)
  have hbin := binomial_three_term_nat_even (q := q) (by omega) m (by dsimp only [m]; omega)
  have hrec' : q ^ m * (q * q - U_prev.card) ≤ (q - 1) ^ m * ((q - 1) * q) :=
    (Nat.mul_le_mul_left (q ^ m) (Nat.sub_le_sub_left hSp_le _)).trans hrec
  have hmul6 : (q - 1) ^ (m - 3) * (Den * (q * q - U_prev.card)) ≤
      (q - 1) ^ (m - 3) * (6 * (q - 1) ^ 3 * ((q - 1) * q)) := by
    calc (q - 1) ^ (m - 3) * (Den * (q * q - U_prev.card))
        = ((q - 1) ^ (m - 3) * Den) * (q * q - U_prev.card) := by ring
      _ ≤ (6 * q ^ m) * (q * q - U_prev.card) := Nat.mul_le_mul_right _ hbin
      _ = 6 * (q ^ m * (q * q - U_prev.card)) := by ring
      _ ≤ 6 * ((q - 1) ^ m * ((q - 1) * q)) := Nat.mul_le_mul_left 6 hrec'
      _ = (q - 1) ^ (m - 3) * (6 * (q - 1) ^ 3 * ((q - 1) * q)) := by
          have hp : (q - 1) ^ m = (q - 1) ^ (m - 3) * (q - 1) ^ 3 := by
            rw [← pow_add, Nat.sub_add_cancel (by dsimp only [m]; omega)]
          rw [hp]; ring
  have hDen_le : Den * (q * q - U_prev.card) ≤ 6 * (q - 1) ^ 3 * ((q - 1) * q) :=
    Nat.le_of_mul_le_mul_left hmul6 (pow_pos (by omega) _)
  have h2U_le : 2 * U_prev.card ≤ (q - 4) * (q + 3) := by
    have : 2 * (q / 2 - 2) = q - 4 := by omega
    calc 2 * U_prev.card ≤ 2 * ((q / 2 - 2) * (q + 3)) := Nat.mul_le_mul_left 2 hU_prev_card
      _ = (2 * (q / 2 - 2)) * (q + 3) := by ring
      _ = (q - 4) * (q + 3) := by rw [this]
  have h2UZ : 2 * (U_prev.card : ℤ) ≤ ((q : ℤ) - 4) * ((q : ℤ) + 3) := by
    have hZ : ((2 * U_prev.card : ℕ) : ℤ) ≤ (((q - 4) * (q + 3) : ℕ) : ℤ) := by exact_mod_cast h2U_le
    push_cast [Nat.cast_sub (by omega : 4 ≤ q)] at hZ; exact hZ
  have hU_lt : U_prev.card ≤ q * q := by zify; nlinarith
  have hDenZ : (Den : ℤ) * (2 * (q : ℤ) * (q : ℤ) - ((q : ℤ) - 4) * ((q : ℤ) + 3)) ≤
      12 * ((q : ℤ) - 1) ^ 4 * (q : ℤ) := by
    have h1 : (Den : ℤ) * (2 * ((q * q - U_prev.card : ℕ) : ℤ)) ≤
        12 * (((q - 1 : ℕ) : ℤ) ^ 3 * (((q - 1 : ℕ) : ℤ) * (q : ℤ))) := by
      have hZ : ((Den * (q * q - U_prev.card) : ℕ) : ℤ) ≤
          ((6 * (q - 1) ^ 3 * ((q - 1) * q) : ℕ) : ℤ) := by exact_mod_cast hDen_le
      push_cast at hZ; linarith
    have h2 : 2 * (q : ℤ) * (q : ℤ) - ((q : ℤ) - 4) * ((q : ℤ) + 3) ≤
        2 * ((q * q - U_prev.card : ℕ) : ℤ) := by
      rw [Nat.cast_sub hU_lt]; push_cast; linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg Den)
    have hq1Z : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub (by omega)
    rw [hq1Z] at h1
    have hid : 12 * (((q : ℤ) - 1) ^ 3 * (((q : ℤ) - 1) * (q : ℤ))) =
        12 * ((q : ℤ) - 1) ^ 4 * (q : ℤ) := by ring
    linarith
  set v : ℤ := (q : ℤ) - 80
  have hv : 0 ≤ v := by dsimp only [v]; omega
  have hDen_cast : (Den : ℤ) = 6 * ((q : ℤ) - 1) ^ 3 + 6 * ((q : ℤ) - 11) * ((q : ℤ) - 1) ^ 2 +
      3 * ((q : ℤ) - 11) * ((q : ℤ) - 12) * ((q : ℤ) - 1) +
      ((q : ℤ) - 11) * ((q : ℤ) - 12) * ((q : ℤ) - 13) := by
    dsimp only [Den, m]
    have h1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub (by omega)
    have h2 : ((q - 11 : ℕ) : ℤ) = (q : ℤ) - 11 := Nat.cast_sub (by omega)
    have h3 : ((q - 11 - 1 : ℕ) : ℤ) = (q : ℤ) - 12 := by omega
    have h4 : ((q - 11 - 2 : ℕ) : ℤ) = (q : ℤ) - 13 := by omega
    push_cast [h1, h2, h3, h4]; ring
  have hqZ : (q : ℤ) = v + 80 := by dsimp only [v]; ring
  have hpoly : (Den : ℤ) * (2 * (q : ℤ) * (q : ℤ) - ((q : ℤ) - 4) * ((q : ℤ) + 3)) -
      12 * ((q : ℤ) - 1) ^ 4 * (q : ℤ) =
      4 * v ^ 5 + 1460 * v ^ 4 + 212168 * v ^ 3 + 15332788 * v ^ 2 + 550510908 * v + 7846619232 := by
    rw [hDen_cast, hqZ]; ring
  have hpos : (0 : ℤ) < (Den : ℤ) * (2 * (q : ℤ) * (q : ℤ) - ((q : ℤ) - 4) * ((q : ℤ) + 3)) -
      12 * ((q : ℤ) - 1) ^ 4 * (q : ℤ) := by rw [hpoly]; positivity
  linarith

/-- **Theorem 5D — Concrete Uniform Certificate for ALL Even `q ≥ 6000` (Zero-Gap Full `V_mid / V_hi / V_big / V_nonV1` Regime):**
With `al = 0.5515, be = 0.0580, eta = 0.0320, rho = 0.0024`, clears `-1` by `+0.0032` to `+0.0117` on ALL 3 branches! -/
theorem discharging_poly_cert_ge_6000
    {p q_var d_out L_avg : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q_var) (hqp : q_var ≤ p)
    (hd0 : 0 ≤ d_out) (hd_lb : q_var - (1 - 5515 / 10000) * p - 580 / 10000 ≤ d_out)
    (hb4 : 2 * d_out - 2 * q_var + GQuarter q_var - (11 / 16 + 24 / 10000) * (1 - p) - 320 / 10000 ≤ L_avg)
    (hb5 : 2 * d_out - 2 * q_var + GQuarter q_var - (7 / 8 + 24 / 10000) * (1 - p) +
      (3 / 16) * q_var ^ 2 - 320 / 10000 ≤ L_avg) :
    -1 < L_avg :=
  discharging_poly_cert_general
    (al := 5515 / 10000) (be := 580 / 10000) (eta := 320 / 10000) (rho := 24 / 10000)
    (by norm_num) (by norm_num) (by norm_num)
    hp0 hp1 hq0 hqp hd0 hd_lb hb4 hb5
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Theorem 5D-Uncond — Parameterized Zero-`T_mid` 3-Branch Univariate Quadratic Certificate (with `pmf`):**
Simultaneously eliminates `(p, pmf, d_out)` via `(k4, k5)` with ZERO `d_out` case-split,
concluding **`-1 < L_avg`** for every `(p, pmf, q_var, d_out, L_avg)`! -/
theorem discharging_poly_cert_even_uncond
    {al c_mf be eta rho pmf_loss qs k4 k5 p pmf q_var d_out L_avg : ℝ}
    (hqs0 : 0 < qs)
    (_hp0 : 0 ≤ p) (hpmf0 : 0 ≤ pmf) (hppmf1 : p + pmf ≤ 1)
    (hq0 : 0 ≤ q_var) (hqp : q_var ≤ p)
    (hd0 : 0 ≤ d_out) (hd_lb : q_var - (1 - al) * p - c_mf * pmf - be ≤ d_out)
    (hb4 : 2 * d_out - 2 * q_var + GQuarter q_var - (11 / 16 + rho) * (1 - p - pmf) -
      pmf_loss * pmf - eta ≤ L_avg)
    (hb5 : 2 * d_out - 2 * q_var + GQuarter q_var - (7 / 8 + rho) * (1 - p - pmf) -
      pmf_loss * pmf + (3 / 16) * q_var ^ 2 - eta ≤ L_avg)
    (hk4_nn : 0 ≤ k4) (hk4_2 : k4 ≤ 2)
    (hk4_p : k4 * (1 - al) ≤ 11 / 16 + rho) (hk4_mf : k4 * c_mf ≤ 11 / 16 + rho - pmf_loss)
    (hk5_nn : 0 ≤ k5) (hk5_2 : k5 ≤ 2)
    (hk5_p : k5 * (1 - al) ≤ 7 / 8 + rho) (hk5_mf : k5 * c_mf ≤ 7 / 8 + rho - pmf_loss)
    (hbr1 : let c5 := 7 / 8 + rho; let k5_q := c5 + al * k5
      let B1 := -3 / 4 + 10449 / 120000 + k5_q - 2
      let C1 := 3 / 16 - 1849 / 120000 - c5 - k5 * be - eta + 1
      0 < C1 - B1 ^ 2 / (4 * (363 / 400)))
    (hbr2_0 : let c4 := 11 / 16 + rho
      0 < -1849 / 120000 - c4 - k4 * be - eta + 1)
    (hbr2_1 : let c4 := 11 / 16 + rho; let k4_q := c4 + al * k4
      0 < (-3 / 100) * qs ^ 2 + (10449 / 120000 + k4_q - 2) * qs +
        (-1849 / 120000 - c4 - k4 * be - eta + 1))
    (hbr3_B : let c5 := 7 / 8 + rho; let k5_q := c5 + al * k5
      0 ≤ 2 * (63 / 400) * qs + (10449 / 120000 + k5_q - 2))
    (hbr3_C : let c5 := 7 / 8 + rho; let k5_q := c5 + al * k5
      0 < (63 / 400) * qs ^ 2 + (10449 / 120000 + k5_q - 2) * qs +
        (-1849 / 120000 - c5 - k5 * be - eta + 1)) :
    -1 < L_avg := by
  have hp1 : p ≤ 1 := by linarith
  have hq1 : q_var ≤ 1 := hqp.trans hp1
  set c4 : ℝ := 11 / 16 + rho
  set c5 : ℝ := 7 / 8 + rho
  set k4_q : ℝ := c4 + al * k4
  set k5_q : ℝ := c5 + al * k5
  have helim4 : k4_q * q_var - k4 * be ≤ 2 * d_out + c4 * p + (c4 - pmf_loss) * pmf := by
    have h1 := mul_le_mul_of_nonneg_left hd_lb hk4_nn
    have h2 : k4 * d_out ≤ 2 * d_out := mul_le_mul_of_nonneg_right hk4_2 hd0
    have h3 : (c4 - k4 * (1 - al)) * q_var ≤ (c4 - k4 * (1 - al)) * p :=
      mul_le_mul_of_nonneg_left hqp (by linarith only [hk4_p])
    have h4 : k4 * (c_mf * pmf) ≤ (c4 - pmf_loss) * pmf := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hk4_mf hpmf0
    have hid : k4_q * q_var = k4 * q_var + (c4 - k4 * (1 - al)) * q_var := by dsimp only [k4_q]; ring
    have hidp : c4 * p = k4 * ((1 - al) * p) + (c4 - k4 * (1 - al)) * p := by ring
    linarith only [h1, h2, h3, h4, hid, hidp]
  have helim5 : k5_q * q_var - k5 * be ≤ 2 * d_out + c5 * p + (c5 - pmf_loss) * pmf := by
    have h1 := mul_le_mul_of_nonneg_left hd_lb hk5_nn
    have h2 : k5 * d_out ≤ 2 * d_out := mul_le_mul_of_nonneg_right hk5_2 hd0
    have h3 : (c5 - k5 * (1 - al)) * q_var ≤ (c5 - k5 * (1 - al)) * p :=
      mul_le_mul_of_nonneg_left hqp (by linarith only [hk5_p])
    have h4 : k5 * (c_mf * pmf) ≤ (c5 - pmf_loss) * pmf := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hk5_mf hpmf0
    have hid : k5_q * q_var = k5 * q_var + (c5 - k5 * (1 - al)) * q_var := by dsimp only [k5_q]; ring
    have hidp : c5 * p = k5 * ((1 - al) * p) + (c5 - k5 * (1 - al)) * p := by ring
    linarith only [h1, h2, h3, h4, hid, hidp]
  have hq3_ub : q_var ^ 3 / 12 ≤
      (186 / 1200) * q_var ^ 2 - (10449 / 120000) * q_var + 1849 / 120000 := by
    have hnn : 0 ≤ (1 - q_var) * (q_var - 43 / 100) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    linarith [show (1 - q_var) * (q_var - 43 / 100) ^ 2 =
      (186 / 100) * q_var ^ 2 - (10449 / 10000) * q_var + 1849 / 10000 - q_var ^ 3 by ring]
  by_cases hq_hi : 1 / 2 < q_var
  · have hGQ : GQuarter q_var = (7 / 8) * q_var ^ 2 - (3 / 4) * q_var + 3 / 16 - q_var ^ 3 / 12 := by
      unfold GQuarter; rw [ite_eq_right (by linarith)]
    set B1 : ℝ := -3 / 4 + 10449 / 120000 + k5_q - 2
    set C1 : ℝ := 3 / 16 - 1849 / 120000 - c5 - k5 * be - eta + 1
    have hpoly : (363 / 400) * q_var ^ 2 + B1 * q_var + C1 ≤ L_avg + 1 := by
      rw [hGQ] at hb5
      dsimp only [B1, C1]
      linarith only [hb5, helim5, hq3_ub]
    have hcs : (363 / 400) * q_var ^ 2 + B1 * q_var + C1 =
        (363 / 400) * (q_var + B1 / (2 * (363 / 400))) ^ 2 + (C1 - B1 ^ 2 / (4 * (363 / 400))) := by ring
    have hsq : 0 ≤ (363 / 400 : ℝ) * (q_var + B1 / (2 * (363 / 400))) ^ 2 := by positivity
    have hbr1' : 0 < C1 - B1 ^ 2 / (4 * (363 / 400)) := hbr1
    linarith only [hpoly, hcs, hsq, hbr1']
  · push Not at hq_hi
    have hGQ : GQuarter q_var = (1 / 8) * q_var ^ 2 - q_var ^ 3 / 12 := by
      unfold GQuarter; rw [ite_eq_left hq_hi]
    by_cases hq_mid : q_var ≤ qs
    · set B2 : ℝ := 10449 / 120000 + k4_q - 2
      set C2 : ℝ := -1849 / 120000 - c4 - k4 * be - eta + 1
      have hpoly : (-3 / 100) * q_var ^ 2 + B2 * q_var + C2 ≤ L_avg + 1 := by
        rw [hGQ] at hb4
        dsimp only [B2, C2]
        linarith only [hb4, helim4, hq3_ub]
      set v0 : ℝ := C2
      set v1 : ℝ := (-3 / 100) * qs ^ 2 + B2 * qs + C2
      have hv0 : 0 < v0 := hbr2_0
      have hv1 : 0 < v1 := hbr2_1
      have hconc : (-3 / 100) * q_var ^ 2 + B2 * q_var + C2 =
          (v0 / qs) * (qs - q_var) + (v1 / qs) * q_var +
          (3 / 100) * q_var * (qs - q_var) := by
        dsimp only [v0, v1]; field_simp [hqs0.ne']; ring
      have hpos : 0 < (v0 / qs) * (qs - q_var) + (v1 / qs) * q_var := by
        have h1 : 0 ≤ (v0 / qs) * (qs - q_var) :=
          mul_nonneg (div_nonneg hv0.le hqs0.le) (by linarith only [hq_mid])
        have h2 : 0 ≤ (v1 / qs) * q_var :=
          mul_nonneg (div_nonneg hv1.le hqs0.le) hq0
        by_cases hqz : q_var = 0
        · subst hqz; rw [sub_zero, mul_zero, add_zero, div_mul_cancel₀ _ hqs0.ne']; exact hv0
        · have hqp' : 0 < q_var := lt_of_le_of_ne hq0 (Ne.symm hqz)
          have h2p : 0 < (v1 / qs) * q_var := mul_pos (div_pos hv1 hqs0) hqp'
          linarith only [h1, h2p]
      have hquad_nn : 0 ≤ (3 / 100 : ℝ) * q_var * (qs - q_var) :=
        mul_nonneg (mul_nonneg (by norm_num) hq0) (by linarith only [hq_mid])
      linarith only [hpoly, hconc, hpos, hquad_nn]
    · set B3_raw : ℝ := 10449 / 120000 + k5_q - 2
      set C3_raw : ℝ := -1849 / 120000 - c5 - k5 * be - eta + 1
      have hpoly : (63 / 400) * q_var ^ 2 + B3_raw * q_var + C3_raw ≤ L_avg + 1 := by
        rw [hGQ] at hb5
        dsimp only [B3_raw, C3_raw]
        linarith only [hb5, helim5, hq3_ub]
      set t : ℝ := q_var - qs
      have ht0 : 0 ≤ t := by dsimp only [t]; linarith only [hq_mid]
      have hexp : (63 / 400) * q_var ^ 2 + B3_raw * q_var + C3_raw =
          (63 / 400) * t ^ 2 +
          (2 * (63 / 400) * qs + B3_raw) * t +
          ((63 / 400) * qs ^ 2 + B3_raw * qs + C3_raw) := by
        dsimp only [t]; ring
      have h1 : 0 ≤ (63 / 400 : ℝ) * t ^ 2 := by positivity
      have hbr3_B' : 0 ≤ 2 * (63 / 400) * qs + B3_raw := hbr3_B
      have hbr3_C' : 0 < (63 / 400) * qs ^ 2 + B3_raw * qs + C3_raw := hbr3_C
      have h2 : 0 ≤ (2 * (63 / 400) * qs + B3_raw) * t := mul_nonneg hbr3_B' ht0
      linarith only [hpoly, hexp, h1, h2, hbr3_C']

/-- **Concrete Unconditional Certificate for ALL Even `q ≥ 6000` (Zero-`T_mid`, 6-Bucket Partition):**
With `al = 0.5515, c_mf = 0.408, be = 0.0555, eta = 0.0365, rho = 0.0044, pmf_loss = 1/16 + 0.025, qs = 0.410`,
clears `-1` on ALL 3 branches with `+0.0025` to `+0.1739` margin! -/
theorem discharging_poly_cert_uncond_ge_6000
    {p pmf q_var d_out L_avg : ℝ}
    (hp0 : 0 ≤ p) (hpmf0 : 0 ≤ pmf) (hppmf1 : p + pmf ≤ 1)
    (hq0 : 0 ≤ q_var) (hqp : q_var ≤ p)
    (hd0 : 0 ≤ d_out) (hd_lb : q_var - (1 - 5515 / 10000) * p - (408 / 1000) * pmf - 555 / 10000 ≤ d_out)
    (hb4 : 2 * d_out - 2 * q_var + GQuarter q_var - (11 / 16 + 44 / 10000) * (1 - p - pmf) -
      (1 / 16 + 25 / 1000) * pmf - 365 / 10000 ≤ L_avg)
    (hb5 : 2 * d_out - 2 * q_var + GQuarter q_var - (7 / 8 + 44 / 10000) * (1 - p - pmf) -
      (1 / 16 + 25 / 1000) * pmf + (3 / 16) * q_var ^ 2 - 365 / 10000 ≤ L_avg) :
    -1 < L_avg :=
  discharging_poly_cert_even_uncond
    (al := 5515 / 10000) (c_mf := 408 / 1000) (be := 555 / 10000) (eta := 365 / 10000)
    (rho := 44 / 10000) (pmf_loss := 1 / 16 + 25 / 1000) (qs := 410 / 1000)
    (k4 := 1511 / 1020) (k5 := 7919 / 4080)
    (by norm_num)
    hp0 hpmf0 hppmf1 hq0 hqp hd0 hd_lb hb4 hb5
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Clean Parity-Free, Zero-`T_mid` Structural Interface for Even-`q` Layer Profiles (`EvenQ3DischargingBundle`):**
Packages the exact local/structural layer-system properties produced by Pillars 0–3 on an even-`q`
`(q + 3)`-out-regular `q`-free digraph (`b = q / 2`, `r = q + 3`, `M = b * r`, `ε = 1 / (b + 1)`,
`α_w = 1 - 13 / b`), with ZERO `T_mid` / `D_mid` requirements and `Φ` tracking `F_core := V1Clean D V q`:
- `V0`: strictly clean vertices (`E_card = 0`, `k_wide = 0`, `N_nd ≤ 2 * b`, `∉ F_full \ V1Clean`, `∉ F_weak_even`), `F0 := V0 ∩ V1Clean`,
- `Vmid_fan ⊆ V1Clean`: mildly excess `V1Clean` vertices (`E_card ≤ 3`, `k_wide ≤ 3`, `E_fan < 7 * b`),
- `Vmid_nonfan ⊆ V \ F_full`: mildly excess non-fan vertices (`E_card ≤ 3`, `k_wide ≤ 3`, `E_fan < 7 * b`, `∉ F_weak_even`),
- `Vhi`: moderate excess vertices (`E_card ∈ [4, 7]`, `k_wide ≥ 4`, or `E_fan ∈ [7 * b, 14 * b)`, `∉ F_full \ V1Clean`, `∉ F_weak_even`),
- `Vbig`: large excess & weak-fan vertices (`F_weak_even`, `E_card ≥ 8`, or `E_fan ≥ 14 * b`, ANY `v ∈ V`),
- `VnV1lo := (F_full \ V1Clean) \ Vbig`, bounded via stationarity by `111 / (10 * b) + μ(Vbig)`. -/
structure EvenQ3DischargingBundle (D : CH.Digraph) (V : Finset ℕ) (q : ℕ) : Type where
  V0 : Finset ℕ
  Vmid_fan : Finset ℕ
  Vmid_nonfan : Finset ℕ
  Vhi : Finset ℕ
  Vbig : Finset ℕ
  hV0_sub : V0 ⊆ V \ (F_full D V q \ V1Clean D V q)
  hVmf_sub : Vmid_fan ⊆ V1Clean D V q
  hVmn_sub : Vmid_nonfan ⊆ V \ F_full D V q
  hVhi_sub : Vhi ⊆ V \ (F_full D V q \ V1Clean D V q)
  hVbig_sub : Vbig ⊆ V
  hpart_disj : Disjoint V0 (Vmid_fan ∪ Vmid_nonfan ∪ Vhi ∪ Vbig) ∧
    Disjoint Vmid_fan (Vmid_nonfan ∪ Vhi ∪ Vbig) ∧
    Disjoint Vmid_nonfan (Vhi ∪ Vbig) ∧
    Disjoint Vhi Vbig
  hpart_cover : V ⊆ V0 ∪ Vmid_fan ∪ Vmid_nonfan ∪ Vhi ∪ Vbig ∪ ((F_full D V q \ V1Clean D V q) \ Vbig)
  /-- Canonical external `b`-layer system `extB v` (`1 ≤ j ≤ b`), internal piece `P_int v`, and exception set `X_exc v` on `V0`. -/
  extB : ℕ → ℕ → Finset ℕ
  P_int : ℕ → Finset ℕ
  X_exc : ℕ → Finset ℕ
  hext_sub : ∀ v ∈ V0, ∀ j, 1 ≤ j → j ≤ q / 2 → extB v j ⊆ V
  hext_disj : ∀ v ∈ V0, ∀ a c, 1 ≤ a → a ≤ q / 2 → 1 ≤ c → c ≤ q / 2 → a ≠ c → Disjoint (extB v a) (extB v c)
  hext_step : ∀ v ∈ V0, ∀ j, 1 ≤ j → j ≤ q / 2 - 1 → ∀ x ∈ extB v j, outN D V x ⊆ (Icc 1 (j + 1)).biUnion (extB v)
  hext_Blo : ∀ v ∈ V0, ∀ j, 1 ≤ j → j ≤ q / 2 → q + 2 ≤ (extB v j).card
  hext_Bhi : ∀ v ∈ V0, ∀ j, 1 ≤ j → j ≤ q / 2 → (extB v j).card ≤ q + 3
  hext_nondrop : ∀ v ∈ V0, ∀ j, 1 ≤ j → j ≤ q / 2 - 1 → (extB v (j + 1)).card = q + 3 →
    (extB v j ∩ fanNDelta D V q 3).card ≤ q
  hext_punc_eq : ∀ v ∈ V0, Disjoint ((Icc 1 (q / 2)).biUnion (extB v)) (P_int v) ∧
    puncture D V v (q / 2) = ((Icc 1 (q / 2)).biUnion (extB v)) ∪ P_int v
  hext_Xexc_card : ∀ v ∈ V0, (X_exc v).card ≤ 7 * (q / 2)
  hext_no_back : ∀ v ∈ V0, ∀ t ∈ Icc 1 (q / 2), ∀ x ∈ (extB v t ∩ V1Clean D V q) \ X_exc v,
    ∀ j ∈ Icc (t + 1) (q / 2), ∀ u ∈ extB v j, x ∉ puncture D V u (q / 2 - j)
  /-- Run-end mass `u : ℕ → ℝ` on `F0 ∪ (V0 \ F0) ∪ Vmid_nonfan`. -/
  u : ℕ → ℝ
  hu_nn : ∀ v ∈ V, 0 ≤ u v
  /-- Pointwise `L_ψ`, `Φ_{V1Clean}` lower bounds, `VnV1lo` stationarity, and `Universal Monotone Rank` bounds
  at any stationary distribution `μ` of the `(ε = 1 / (b + 1), α_w = 1 - 13 / b)` tilted ball walk! -/
  hL_all : ∀ (μ : ℕ → ℝ),
    let b := q / 2
    let r := q + 3
    let M : ℝ := ((b * r : ℕ) : ℝ)
    let eps : ℝ := 1 / ((b : ℝ) + 1)
    let αw : ℝ := 1 - 13 / (b : ℝ)
    let ψ : ℕ → ℝ := fun w => if w ∈ F_full D V q then 1 + eps else if w ∈ F_weak_even D V q then 1 + αw * eps else 1
    let Z : ℕ → ℝ := fun v => ∑ u ∈ puncture D V v b, ψ u
    let K : ℕ → ℕ → ℝ := fun v w => if w ∈ puncture D V v b then ψ w / Z v else 0
    let L : ℕ → ℝ := fun v => (((puncture D V v b).card : ℝ) - M) + M * (Real.log (Z v / M) - Real.log (ψ v))
    let F_core := V1Clean D V q
    let F0 := V0 ∩ F_core
    let VnV1lo := (F_full D V q \ F_core) \ Vbig
    let yF := fun v => 1 - ((extB v b ∩ F_full D V q).card : ℝ) / (r : ℝ)
    let δfull := fun v => ((bfs D V v b ∩ F_full D V q).card : ℝ) / (r : ℝ)
    let δcore := fun v => ((bfs D V v b ∩ F_core).card : ℝ) / (r : ℝ)
    let δexc := fun v => δcore v - min 1 (δcore v)
    (∀ v ∈ V, 0 ≤ μ v) → (∑ v ∈ V, μ v = 1) → (∀ w ∈ V, ∑ v ∈ V, μ v * K v w = μ w) →
    (∀ v ∈ V0, M ≤ Z v) ∧
    (∀ v ∈ V0, ∑ w ∈ P_int v, K v w ≤ (1 + eps) / (2 * (b : ℝ))) ∧
    (∀ v ∈ V0, (∑ w ∈ F_core, K v w) - 1 / (b : ℝ) ≤
      (1 / (b : ℝ)) * ∑ t ∈ Icc 1 b, ((extB v t ∩ F_core).card : ℝ) / (r : ℝ)) ∧
    (∀ v ∈ V0, ∑ t ∈ Icc 1 b, geomWeight b t * (((extB v t ∩ F_core).card : ℝ) / (r : ℝ)) ≤
      geomPot D V F_core b r v) ∧
    -- Elementary `Φ_{V1Clean}` lower bounds on `Vmid_fan` & `Vmid_nonfan` (ZERO `T_mid` / `D_mid`!):
    (∀ v ∈ Vmid_fan, (∑ w ∈ F_core, K v w) - 10 / (b : ℝ) ≤
      (1 / (b : ℝ)) * geomPot D V F_core b r v) ∧
    (∀ v ∈ Vmid_nonfan, (∑ w ∈ F_core, K v w) - 10 / (b : ℝ) ≤
      (1 / (b : ℝ)) * geomPot D V F_core b r v) ∧
    -- Pointwise `L_ψ` bounds on all 6 buckets:
    (∀ v ∈ F0, -2 * yF v + gQuarter (∑ w ∈ V \ F_full D V q, K v w) -
      (1 / 4 + 13 / (b : ℝ)) * u v - 10 / (b : ℝ) ≤ L v) ∧
    (∀ v ∈ F0, u v ≤ (∑ w ∈ V \ F_full D V q, K v w) + 4 / (b : ℝ)) ∧
    (∀ v ∈ V0 \ F0, 2 * δfull v - 1 / 4 - (5 / 8 + 13 / (b : ℝ)) * u v - 5 / (b : ℝ) ≤ L v) ∧
    (∀ v ∈ Vmid_nonfan, 2 * δfull v + 7 / 4 - (5 / 8 + 13 / (b : ℝ)) * u v - 75 / (b : ℝ) ≤ L v) ∧
    (∀ v ∈ (V0 \ F0) ∪ Vmid_nonfan,
      u v ≤ min (∑ w ∈ F_full D V q, K v w) (1 - ∑ w ∈ F_full D V q, K v w) + 8 / (b : ℝ)) ∧
    (∀ v ∈ Vmid_fan, 2 * δfull v - 1 / 16 - 75 / (b : ℝ) ≤ L v) ∧
    (∀ v ∈ Vhi, 2 * δfull v + (4 - 12 / (r : ℝ)) ≤ L v) ∧
    (∀ v ∈ Vbig, 2 * δfull v + (1 / 2) * δexc v + (11 - 130 / (b : ℝ)) ≤ L v) ∧
    (∀ v ∈ VnV1lo, 2 * δfull v - 3 - 8 / (b : ℝ) ≤ L v) ∧
    -- Excess `δexc` small outside `Vbig`, and `VnV1lo` stationarity:
    (∀ v ∈ V \ Vbig, δexc v ≤ 4 / (b : ℝ)) ∧
    (∑ v ∈ VnV1lo, μ v ≤ (111 / (10 * (b : ℝ))) + ∑ v ∈ Vbig, μ v) ∧
    -- `Universal Monotone Rank` & `F0` boundary cap:
    (let q_var := ∑ v ∈ F0, μ v * yF v
     let S_cut := ∑ v ∈ F0, μ v * (∑ w ∈ V \ F_full D V q, K v w)
     q_var ^ 2 / 2 - 10 / (b : ℝ) - (1 / 2) * (∑ v ∈ Vhi ∪ Vbig ∪ VnV1lo, μ v) ≤ S_cut ∧
     GQuarter q_var - 18 / (b : ℝ) - (11 / 48) * (∑ v ∈ Vhi ∪ Vbig ∪ VnV1lo, μ v) ≤
       ∑ v ∈ F0, μ v * gQuarter (∑ w ∈ V \ F_full D V q, K v w)) ∧
    (∑ v ∈ F0, μ v * δcore v ≤ ∑ v ∈ F0, μ v * (1 - yF v) + 1 / (2 * (b : ℝ)))

/-- Global tilted average inequality at `r = q + 3` (`M₁R + M₂R = q * (q + 3)`), symmetric or asymmetric radii. -/
theorem tilted_global_avg_le_q3_even {D : CH.Digraph} {V : Finset ℕ} {q b₁ b₂ : ℕ}
    {M₁R M₂R : ℝ} {ψ μ : ℕ → ℝ}
    (free : QFree D V q) (hbsum : b₁ + b₂ = q)
    (hppos : ∀ v ∈ V, 0 < (puncture D V v b₁).card)
    (hψpos : ∀ w ∈ V, 0 < ψ w)
    (hnn : ∀ v ∈ V, 0 ≤ μ v) (hsum : ∑ v ∈ V, μ v = 1)
    (hstat : ∀ w ∈ V, μ w = ∑ v ∈ V, μ v *
      (if w ∈ puncture D V v b₁ then ψ w / (∑ u ∈ puncture D V v b₁, ψ u) else 0))
    (hM1R_pos : 0 < M₁R) (hMsumR : M₁R + M₂R = ((q * (q + 3) : ℕ) : ℝ)) :
    let Z : ℕ → ℝ := fun v => ∑ u ∈ puncture D V v b₁, ψ u
    let L : ℕ → ℝ := fun v =>
      (((puncture D V v b₂).card : ℝ) - M₂R) + M₁R * (Real.log (Z v / M₁R) - Real.log (ψ v))
    ∑ v ∈ V, μ v * L v ≤ ((V.card : ℝ) - 1) - ((q * (q + 3) : ℕ) : ℝ) := by
  classical
  intro Z L
  have hZpos : ∀ v ∈ V, 0 < Z v := fun v hv => by
    obtain ⟨u0, hu0⟩ := card_pos.mp (hppos v hv)
    exact sum_pos' (fun u hu => (hψpos u (puncture_sub hv hu)).le)
      ⟨u0, hu0, hψpos u0 (puncture_sub hv hu0)⟩
  have hkl := tilted_ballWalk_log_rev_ge hppos hψpos hnn (fun w hw => (hstat w hw).symm)
  have hrev_le : ∀ w ∈ V, μ w * (M₁R * Real.log ((revPuncture D V w b₁).card : ℝ) -
        M₁R * Real.log M₁R) ≤
      μ w * (((V.card : ℝ) - 1 - ((puncture D V w b₂).card : ℝ)) - M₁R) := by
    intro w hw
    by_cases hμw : μ w = 0
    · rw [hμw, zero_mul, zero_mul]
    · have hμw_pos : 0 < μ w := lt_of_le_of_ne (hnn w hw) (Ne.symm hμw)
      have hrev_pos : 0 < (revPuncture D V w b₁).card := by
        by_contra h0
        have hemp : revPuncture D V w b₁ = ∅ := card_eq_zero.mp (by omega)
        have hst := hstat w hw
        have hst0 : ∑ v ∈ V, μ v * (if w ∈ puncture D V v b₁ then ψ w / Z v else 0) = 0 := by
          refine sum_eq_zero fun v hv => ?_
          split_ifs with hm
          · exfalso
            have : v ∈ revPuncture D V w b₁ := mem_filter.mpr ⟨hv, hm⟩
            rw [hemp] at this; exact notMem_empty v this
          · ring
        dsimp only [Z] at hst0; linarith
      have hrevR : (0 : ℝ) < ((revPuncture D V w b₁).card : ℝ) := Nat.cast_pos.mpr hrev_pos
      have hlog1 : Real.log (((revPuncture D V w b₁).card : ℝ) / M₁R) ≤
          ((revPuncture D V w b₁).card : ℝ) / M₁R - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hrevR hM1R_pos)
      rw [Real.log_div hrevR.ne' hM1R_pos.ne'] at hlog1
      have hmul1 : M₁R * (Real.log ((revPuncture D V w b₁).card : ℝ) - Real.log M₁R) ≤
          ((revPuncture D V w b₁).card : ℝ) - M₁R := by
        have := mul_le_mul_of_nonneg_left hlog1 hM1R_pos.le
        have hr : M₁R * (((revPuncture D V w b₁).card : ℝ) / M₁R - 1) =
            ((revPuncture D V w b₁).card : ℝ) - M₁R := by field_simp [hM1R_pos.ne']
        linarith only [this, hr]
      have hdisj_rp : Disjoint (revPuncture D V w b₁) (puncture D V w b₂) :=
        disjoint_left.mpr fun u h1 h2 => by
          obtain ⟨m1, hm1, hum1⟩ := mem_biUnion.mp (mem_filter.mp h1).2
          obtain ⟨m2, hm2, hum2⟩ := mem_biUnion.mp h2
          have hw1 := bfs_depth m1 w hum1
          have hw2 := bfs_depth m2 u hum2
          exact free u (m1 + m2) (by have := (mem_Icc.mp hm1).1; omega)
            (by have := (mem_Icc.mp hm1).2; have := (mem_Icc.mp hm2).2; omega)
            (hw1.append hw2)
      have hnot1 : w ∉ revPuncture D V w b₁ := fun hm => root_not_mem_puncture (mem_filter.mp hm).2
      have hnot2 : w ∉ puncture D V w b₂ := root_not_mem_puncture
      have hsubV : insert w (revPuncture D V w b₁ ∪ puncture D V w b₂) ⊆ V :=
        insert_subset hw (union_subset (filter_subset _ _) (fun _ hx => puncture_sub hw hx))
      have hcardV := card_le_card hsubV
      rw [card_insert_of_notMem (by simp [hnot1, hnot2]), card_union_of_disjoint hdisj_rp] at hcardV
      have hcardR : ((revPuncture D V w b₁).card : ℝ) + ((puncture D V w b₂).card : ℝ) + 1 ≤
          (V.card : ℝ) := by exact_mod_cast hcardV
      exact mul_le_mul_of_nonneg_left (by linarith only [hmul1, hcardR]) hμw_pos.le
  have hsum_rev := sum_le_sum hrev_le
  have hlhs_eq : ∑ v ∈ V, μ v * (M₁R * (Real.log (Z v / M₁R) - Real.log (ψ v))) =
      M₁R * (∑ v ∈ V, μ v * (Real.log (Z v) - Real.log (ψ v))) - M₁R * Real.log M₁R := by
    have h1 : ∀ v ∈ V, μ v * (M₁R * (Real.log (Z v / M₁R) - Real.log (ψ v))) =
        M₁R * (μ v * (Real.log (Z v) - Real.log (ψ v))) - μ v * (M₁R * Real.log M₁R) := by
      intro v hv; rw [Real.log_div (hZpos v hv).ne' hM1R_pos.ne']; ring
    rw [sum_congr rfl h1, sum_sub_distrib, ← mul_sum, ← sum_mul, hsum, one_mul]
  have hmid_eq : ∑ w ∈ V, μ w * (M₁R * Real.log ((revPuncture D V w b₁).card : ℝ) -
        M₁R * Real.log M₁R) =
      M₁R * (∑ w ∈ V, μ w * Real.log ((revPuncture D V w b₁).card : ℝ)) - M₁R * Real.log M₁R := by
    have h1 : ∀ w ∈ V, μ w * (M₁R * Real.log ((revPuncture D V w b₁).card : ℝ) -
          M₁R * Real.log M₁R) =
        M₁R * (μ w * Real.log ((revPuncture D V w b₁).card : ℝ)) -
          μ w * (M₁R * Real.log M₁R) := fun _ _ => by ring
    rw [sum_congr rfl h1, sum_sub_distrib, ← mul_sum, ← sum_mul, hsum, one_mul]
  have hkl_mul := mul_le_mul_of_nonneg_left hkl hM1R_pos.le
  have hsum_L : ∑ v ∈ V, μ v * L v =
      (∑ v ∈ V, μ v * ((puncture D V v b₂).card : ℝ)) - M₂R +
        ∑ v ∈ V, μ v * (M₁R * (Real.log (Z v / M₁R) - Real.log (ψ v))) := by
    have h1 : ∀ v ∈ V, μ v * L v =
        μ v * ((puncture D V v b₂).card : ℝ) - μ v * M₂R +
          μ v * (M₁R * (Real.log (Z v / M₁R) - Real.log (ψ v))) := fun _ _ => by
      dsimp only [L]; ring
    rw [sum_congr rfl h1, sum_add_distrib, sum_sub_distrib, ← sum_mul, hsum, one_mul]
  have hrhs_eq : ∑ w ∈ V, μ w * (((V.card : ℝ) - 1 - ((puncture D V w b₂).card : ℝ)) - M₁R) =
      ((V.card : ℝ) - 1 - M₁R) - ∑ w ∈ V, μ w * ((puncture D V w b₂).card : ℝ) := by
    have h1 : ∀ w ∈ V, μ w * (((V.card : ℝ) - 1 - ((puncture D V w b₂).card : ℝ)) - M₁R) =
        μ w * ((V.card : ℝ) - 1 - M₁R) - μ w * ((puncture D V w b₂).card : ℝ) := fun _ _ => by ring
    rw [sum_congr rfl h1, sum_sub_distrib, ← sum_mul, hsum, one_mul]
  linarith only [hsum_L, hlhs_eq, hmid_eq, hkl_mul, hsum_rev, hrhs_eq, hMsumR]

set_option maxHeartbeats 2000000 in
/-- **Theorem 5E — Grand Route 1B Even-`q` Tilted Ball-Walk Discharging Closure (`6000 ≤ q` Even):**
Wires:
- `tilted_global_avg_le_q3_even` (symmetric `(b, b)` radii),
- `Route1BConservation.diag_mono_super_relV_h_eq_d` + `diag_mono_noncompounding` (Theorem 1 on `V0`!),
- `Route1BConservation.geom_potential_step_in_bound` (Theorem 2(4) with `X_exc` on `V0` + `Φ_{V1Clean}` on `Vmid`!),
- `Route1BConservation.geom_series_lagrange_upper` + `triangular_lagrange_upper` (Theorem 3 Double-Lagrange `(k₀ = 4 * b / 5 + 1, m₀ = b / 5)`!),
- `net_run_end_elim` (Theorem 4 `(M_F, M_V)` elimination via `F_full` stationarity + exact 6-bucket absorption!),
- `discharging_poly_cert_uncond_ge_6000` (Theorem 5 zero-`d_out`-split 3-branch univariate quadratic cert!),
to prove unconditionally **`q * (q + 3) < V.card`**! -/
theorem ballWalk_tilted_q3_even_ge_6000 {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    (hq6000 : 6000 ≤ q) (heven : q % 2 = 0)
    (ne : V.Nonempty) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 3)
    (hB : EvenQ3DischargingBundle D V q) :
    q * (q + 3) < V.card := by
  classical
  set b := q / 2
  set r := q + 3
  set M_nat : ℕ := b * r
  have hb3000 : 3000 ≤ b := by dsimp only [b]; omega
  have hb1 : 1 ≤ b := by omega
  have hb_eq : 2 * b = q := by dsimp only [b]; omega
  have hr_eq : r = 2 * b + 3 := by dsimp only [r]; omega
  have hMsum : M_nat + M_nat = q * (q + 3) := by
    dsimp only [M_nat, r]; rw [← two_mul, ← Nat.mul_assoc, hb_eq]
  have hppos : ∀ v ∈ V, 0 < (puncture D V v b).card := fun v hv => by
    have h1 : q + 3 ≤ (puncture D V v 1).card := by
      rw [puncture_card, Icc_self, sum_singleton, bfs_one_eq_outN free (by omega) hv, reg v hv]
    have h2 : (puncture D V v 1).card ≤ (puncture D V v b).card := card_le_card (puncture_mono (by omega))
    omega
  have hlow_plus1 : ∀ u ∈ V, ∀ s, s ≤ b → (if s = 0 then 0 else s * (q + 3 - 1) + 1) ≤ (puncture D V u s).card := by
    have hwedge : 70 * (q + 3) ^ 2 < q ^ 3 := by
      have hqZ : (6000 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq6000
      nlinarith
    have hraw := subdiag_pLin_collar_floor_70 (q := q) (r := q + 3) (by omega) (by omega) hwedge free reg
    intro u hu s hs
    cases s with
    | zero => simp
    | succ s' =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have h := hraw (s' + 1) (by omega) (by omega) u hu
      rw [Nat.mul_comm] at h; exact h
  have hlow_rs : ∀ u ∈ V, ∀ m, m ≤ b → m * (r - 1) ≤ (puncture D V u m).card := fun u hu m hm => by
    have h := hlow_plus1 u hu m hm
    cases m with
    | zero => simp
    | succ m' =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at h
      dsimp only [r]; omega
  -- Exact `(ε = 1 / (b + 1), α_w = 1 - 13 / b)` Markov chain & stationary distribution `μ`:
  set bR : ℝ := (b : ℝ)
  set rR : ℝ := (r : ℝ)
  set MR : ℝ := (M_nat : ℝ)
  set eps : ℝ := 1 / (bR + 1)
  set αw : ℝ := 1 - 13 / bR
  have hbR3000 : (3000 : ℝ) ≤ bR := by dsimp only [bR]; exact_mod_cast hb3000
  have hbpos : 0 < bR := by linarith
  have hrR_eq : rR = 2 * bR + 3 := by dsimp only [rR, bR]; rw [hr_eq]; push_cast; ring
  have hrpos : 0 < rR := by linarith
  have hMR_eq : MR = bR * rR := by dsimp only [MR, M_nat, bR, rR]; push_cast; ring
  have hMR_pos : 0 < MR := by rw [hMR_eq]; positivity
  have heps_pos : 0 < eps := by dsimp only [eps]; positivity
  have heps_ub : eps ≤ 1 / 3000 := by
    dsimp only [eps]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hαw_pos : 0 < αw := by
    dsimp only [αw]; rw [sub_pos, div_lt_one hbpos]; linarith
  let ψ : ℕ → ℝ := fun w =>
    if w ∈ F_full D V q then 1 + eps else if w ∈ F_weak_even D V q then 1 + αw * eps else 1
  have hψpos : ∀ w ∈ V, 0 < ψ w := fun w _ => by dsimp only [ψ]; split_ifs <;> positivity
  have hψ_ge1 : ∀ w, 1 ≤ ψ w := fun w => by dsimp only [ψ]; split_ifs <;> linarith [mul_nonneg hαw_pos.le heps_pos.le]
  have hψ_le : ∀ w, ψ w ≤ 1 + eps := fun w => by
    dsimp only [ψ]; split_ifs
    · exact le_rfl
    · have : αw ≤ 1 := by dsimp only [αw]; linarith [div_pos (by norm_num : (0 : ℝ) < 13) hbpos]
      nlinarith
    · linarith
  let Z : ℕ → ℝ := fun v => ∑ u ∈ puncture D V v b, ψ u
  have hZpos : ∀ v ∈ V, 0 < Z v := fun v hv => by
    obtain ⟨u, hu⟩ := card_pos.mp (hppos v hv)
    exact lt_of_lt_of_le (hψpos u (puncture_sub hv hu))
      (single_le_sum (fun w hw => (hψpos w (puncture_sub hv hw)).le) hu)
  let K : ℕ → ℕ → ℝ := fun v w => if w ∈ puncture D V v b then ψ w / Z v else 0
  have hKnn : ∀ v ∈ V, ∀ w ∈ V, 0 ≤ K v w := fun v hv w hw => by
    dsimp only [K]; split_ifs
    · exact div_nonneg (hψpos w hw).le (hZpos v hv).le
    · exact le_rfl
  have hKsum : ∀ v ∈ V, ∑ w ∈ V, K v w = 1 := fun v hv => by
    dsimp only [K]; rw [← sum_filter]
    have hflt : V.filter (fun w => w ∈ puncture D V v b) = puncture D V v b := by
      ext w; simp only [mem_filter, and_iff_right_iff_imp]; exact fun hm => puncture_sub hv hm
    rw [hflt, ← sum_div]; exact div_self (hZpos v hv).ne'
  obtain ⟨μ, hnn, hsum, hstat_raw⟩ := exists_markov_stationary ne hKnn hKsum
  have hstat : ∀ w ∈ V, ∑ v ∈ V, μ v * K v w = μ w := fun w hw => (hstat_raw w hw).symm
  let L : ℕ → ℝ := fun v =>
    (((puncture D V v b).card : ℝ) - MR) + MR * (Real.log (Z v / MR) - Real.log (ψ v))
  have hglobal : ∑ v ∈ V, μ v * L v ≤ ((V.card : ℝ) - 1) - ((q * (q + 3) : ℕ) : ℝ) :=
    tilted_global_avg_le_q3_even free (by omega : b + b = q) hppos hψpos hnn hsum hstat_raw hMR_pos
      (by dsimp only [MR]; exact_mod_cast hMsum)
  -- Unpack zero-`T_mid` 6-bucket structural bundle at stationary `μ`:
  set F_core : Finset ℕ := V1Clean D V q
  set F0 : Finset ℕ := hB.V0 ∩ F_core
  set V_nonfan : Finset ℕ := (hB.V0 \ F0) ∪ hB.Vmid_nonfan
  set VnV1lo : Finset ℕ := (F_full D V q \ F_core) \ hB.Vbig
  have hbundle := hB.hL_all μ hnn hsum hstat
  obtain ⟨hZ_V0, hKint_V0, hfL_V0, hPhi_V0, hPhi_Vmf, hPhi_Vmn,
    hL_F0, hu_F0_cut, hL_V0n, hL_Vmn, hu_Vnf, hL_Vmf, hL_Vhi, hL_Vbig, hL_VnV1,
    hδexc_lo, hmu_VnV1, hrank, hδ_F0⟩ := hbundle
  -- Subset & disjointness bookkeeping for the 6 disjoint parts of `V`:
  have hFcore_sub_Ffull : F_core ⊆ F_full D V q := V1Clean_subset_F_full D V q
  have hFcore_sub_V : F_core ⊆ V := hFcore_sub_Ffull.trans (F_full_subset D V q)
  have hV0_sub_V : hB.V0 ⊆ V := hB.hV0_sub.trans sdiff_subset
  have hVmf_sub_V : hB.Vmid_fan ⊆ V := hB.hVmf_sub.trans hFcore_sub_V
  have hVmn_sub_V : hB.Vmid_nonfan ⊆ V := hB.hVmn_sub.trans sdiff_subset
  have hVhi_sub_V : hB.Vhi ⊆ V := hB.hVhi_sub.trans sdiff_subset
  have hVbig_sub_V : hB.Vbig ⊆ V := hB.hVbig_sub
  have hVnV1_sub_V : VnV1lo ⊆ V := sdiff_subset.trans (sdiff_subset.trans (F_full_subset D V q))
  have hF0_sub_V0 : F0 ⊆ hB.V0 := inter_subset_left
  have hF0_sub_Fcore : F0 ⊆ F_core := inter_subset_right
  have hF0_sub_V : F0 ⊆ V := hF0_sub_V0.trans hV0_sub_V
  have hF0_sub_Ffull : F0 ⊆ F_full D V q := hF0_sub_Fcore.trans hFcore_sub_Ffull
  have hV0n_sub_sdiff_Ffull : hB.V0 \ F0 ⊆ V \ F_full D V q := fun v hv => by
    obtain ⟨hv0, hvNotF0⟩ := mem_sdiff.mp hv
    have hvNotNV1 := (mem_sdiff.mp (hB.hV0_sub hv0)).2
    refine mem_sdiff.mpr ⟨hV0_sub_V hv0, fun hvF => ?_⟩
    by_cases hvC : v ∈ F_core
    · exact hvNotF0 (mem_inter.mpr ⟨hv0, hvC⟩)
    · exact hvNotNV1 (mem_sdiff.mpr ⟨hvF, hvC⟩)
  have hVnf_sub_sdiff_Ffull : V_nonfan ⊆ V \ F_full D V q :=
    union_subset hV0n_sub_sdiff_Ffull hB.hVmn_sub
  have hdj_V0_Vmf : Disjoint hB.V0 hB.Vmid_fan :=
    hB.hpart_disj.1.mono_right (subset_union_left.trans (subset_union_left.trans subset_union_left))
  have hdj_V0_Vmn : Disjoint hB.V0 hB.Vmid_nonfan :=
    hB.hpart_disj.1.mono_right (subset_union_right.trans (subset_union_left.trans subset_union_left))
  have hdj_V0n_Vmn : Disjoint (hB.V0 \ F0) hB.Vmid_nonfan := hdj_V0_Vmn.mono_left sdiff_subset
  have hdj_F0_Vmf : Disjoint F0 hB.Vmid_fan := hdj_V0_Vmf.mono_left hF0_sub_V0
  have hdj_V0_VnV1 : Disjoint hB.V0 VnV1lo :=
    disjoint_left.mpr fun v hv0 hv1 => (mem_sdiff.mp (hB.hV0_sub hv0)).2 (mem_sdiff.mp hv1).1
  have hdj_Vmf_VnV1 : Disjoint hB.Vmid_fan VnV1lo :=
    disjoint_left.mpr fun v hvm hv1 => (mem_sdiff.mp (mem_sdiff.mp hv1).1).2 (hB.hVmf_sub hvm)
  have hdj_Vmn_VnV1 : Disjoint hB.Vmid_nonfan VnV1lo :=
    disjoint_left.mpr fun v hvm hv1 => (mem_sdiff.mp (hB.hVmn_sub hvm)).2 (mem_sdiff.mp (mem_sdiff.mp hv1).1).1
  have hdj_Vhi_VnV1 : Disjoint hB.Vhi VnV1lo :=
    disjoint_left.mpr fun v hvh hv1 => (mem_sdiff.mp (hB.hVhi_sub hvh)).2 (mem_sdiff.mp hv1).1
  have hdj_Vbig_VnV1 : Disjoint hB.Vbig VnV1lo :=
    disjoint_left.mpr fun v hvb hv1 => (mem_sdiff.mp hv1).2 hvb
  have hV_eq_6 : V = hB.V0 ∪ hB.Vmid_fan ∪ hB.Vmid_nonfan ∪ hB.Vhi ∪ hB.Vbig ∪ VnV1lo := by
    refine Subset.antisymm hB.hpart_cover ?_
    exact union_subset (union_subset (union_subset (union_subset (union_subset hV0_sub_V hVmf_sub_V) hVmn_sub_V)
      hVhi_sub_V) hVbig_sub_V) hVnV1_sub_V
  have hdj_12 : Disjoint (hB.V0 ∪ hB.Vmid_fan) hB.Vmid_nonfan :=
    disjoint_union_left.mpr ⟨hdj_V0_Vmn, hB.hpart_disj.2.1.mono_right (subset_union_left.trans subset_union_left)⟩
  have hdj_123 : Disjoint (hB.V0 ∪ hB.Vmid_fan ∪ hB.Vmid_nonfan) hB.Vhi :=
    disjoint_union_left.mpr ⟨disjoint_union_left.mpr
      ⟨hB.hpart_disj.1.mono_right (subset_union_right.trans subset_union_left),
       hB.hpart_disj.2.1.mono_right (subset_union_right.trans subset_union_left)⟩,
      hB.hpart_disj.2.2.1.mono_right subset_union_left⟩
  have hdj_1234 : Disjoint (hB.V0 ∪ hB.Vmid_fan ∪ hB.Vmid_nonfan ∪ hB.Vhi) hB.Vbig :=
    disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr
      ⟨hB.hpart_disj.1.mono_right subset_union_right,
       hB.hpart_disj.2.1.mono_right subset_union_right⟩,
      hB.hpart_disj.2.2.1.mono_right subset_union_right⟩, hB.hpart_disj.2.2.2⟩
  have hdj_5_nV1 : Disjoint (hB.V0 ∪ hB.Vmid_fan ∪ hB.Vmid_nonfan ∪ hB.Vhi ∪ hB.Vbig) VnV1lo :=
    disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr
      ⟨hdj_V0_VnV1, hdj_Vmf_VnV1⟩, hdj_Vmn_VnV1⟩, hdj_Vhi_VnV1⟩, hdj_Vbig_VnV1⟩
  have hsum_6 : ∀ f : ℕ → ℝ, ∑ v ∈ V, f v =
      (∑ v ∈ hB.V0, f v) + (∑ v ∈ hB.Vmid_fan, f v) + (∑ v ∈ hB.Vmid_nonfan, f v) +
      (∑ v ∈ hB.Vhi, f v) + (∑ v ∈ hB.Vbig, f v) + (∑ v ∈ VnV1lo, f v) := fun f => by
    conv_lhs => rw [hV_eq_6]
    rw [sum_union hdj_5_nV1, sum_union hdj_1234, sum_union hdj_123, sum_union hdj_12, sum_union hdj_V0_Vmf]
  have hV0_split : ∀ f : ℕ → ℝ, ∑ v ∈ hB.V0, f v = (∑ v ∈ F0, f v) + (∑ v ∈ hB.V0 \ F0, f v) := fun f => by
    have hun : hB.V0 = F0 ∪ (hB.V0 \ F0) := (union_sdiff_of_subset hF0_sub_V0).symm
    conv_lhs => rw [hun]
    exact sum_union disjoint_sdiff
  have hVsdiff_F0 : ∀ f : ℕ → ℝ, ∑ v ∈ V \ F0, f v =
      (∑ v ∈ hB.V0 \ F0, f v) + (∑ v ∈ hB.Vmid_fan, f v) + (∑ v ∈ hB.Vmid_nonfan, f v) +
      (∑ v ∈ hB.Vhi, f v) + (∑ v ∈ hB.Vbig, f v) + (∑ v ∈ VnV1lo, f v) := fun f => by
    have h1 := hsum_6 f
    have h2 : ∑ v ∈ V, f v = (∑ v ∈ F0, f v) + (∑ v ∈ V \ F0, f v) := by
      conv_lhs => rw [(union_sdiff_of_subset hF0_sub_V).symm]
      exact sum_union disjoint_sdiff
    rw [hV0_split f] at h1; linarith
  -- Aggregate expectations:
  set p : ℝ := ∑ v ∈ F0, μ v
  set pmf : ℝ := ∑ v ∈ hB.Vmid_fan, μ v
  set pmn : ℝ := ∑ v ∈ hB.Vmid_nonfan, μ v
  set Ehi : ℝ := ∑ v ∈ hB.Vhi, μ v
  set Ebig : ℝ := ∑ v ∈ hB.Vbig, μ v
  set EnV1 : ℝ := ∑ v ∈ VnV1lo, μ v
  set yF : ℕ → ℝ := fun v => 1 - ((hB.extB v b ∩ F_full D V q).card : ℝ) / rR
  set δfull : ℕ → ℝ := fun v => ((bfs D V v b ∩ F_full D V q).card : ℝ) / rR
  set δcore : ℕ → ℝ := fun v => ((bfs D V v b ∩ F_core).card : ℝ) / rR
  set δcap : ℕ → ℝ := fun v => min 1 (δcore v)
  set δexc : ℕ → ℝ := fun v => δcore v - δcap v
  set q_var : ℝ := ∑ v ∈ F0, μ v * yF v
  set d_out : ℝ := ∑ v ∈ V \ F0, μ v * δfull v
  set delta_core : ℝ := ∑ v ∈ V, μ v * δcore v
  set delta_cap : ℝ := ∑ v ∈ V, μ v * δcap v
  set delta_exc_big : ℝ := ∑ v ∈ hB.Vbig, μ v * δexc v
  set S_cut : ℝ := ∑ v ∈ F0, μ v * (∑ w ∈ V \ F_full D V q, K v w)
  have hp0 : 0 ≤ p := sum_nonneg fun v hv => hnn v (hF0_sub_V hv)
  have hpmf0 : 0 ≤ pmf := sum_nonneg fun v hv => hnn v (hVmf_sub_V hv)
  have hpmn0 : 0 ≤ pmn := sum_nonneg fun v hv => hnn v (hVmn_sub_V hv)
  have hEhi0 : 0 ≤ Ehi := sum_nonneg fun v hv => hnn v (hVhi_sub_V hv)
  have hEbig0 : 0 ≤ Ebig := sum_nonneg fun v hv => hnn v (hVbig_sub_V hv)
  have hEnV10 : 0 ≤ EnV1 := sum_nonneg fun v hv => hnn v (hVnV1_sub_V hv)
  have hppmf1 : p + pmf ≤ 1 := by
    have hun : p + pmf = ∑ v ∈ F0 ∪ hB.Vmid_fan, μ v := (sum_union hdj_F0_Vmf).symm
    rw [hun, ← hsum]
    exact sum_le_sum_of_subset_of_nonneg (union_subset hF0_sub_V hVmf_sub_V) fun v hv _ => hnn v hv
  have hp1 : p ≤ 1 := by linarith
  have hq0 : 0 ≤ q_var := sum_nonneg fun v hv => mul_nonneg (hnn v (hF0_sub_V hv)) (by
    dsimp only [yF]; rw [sub_nonneg, div_le_one hrpos]
    dsimp only [rR, r]
    have hle : (hB.extB v b ∩ F_full D V q).card ≤ q + 3 :=
      (card_le_card inter_subset_left).trans (hB.hext_Bhi v (hF0_sub_V0 hv) b hb1 le_rfl)
    exact_mod_cast hle)
  have hqp : q_var ≤ p := sum_le_sum fun v hv => by
    have hy1 : yF v ≤ 1 := by dsimp only [yF]; linarith [div_nonneg (Nat.cast_nonneg (hB.extB v b ∩ F_full D V q).card) hrpos.le]
    nlinarith [hnn v (hF0_sub_V hv)]
  have hδexc_nn : ∀ v, 0 ≤ δexc v := fun v => by dsimp only [δexc, δcap]; linarith [min_le_right (1 : ℝ) (δcore v)]
  have hδcap_nn : ∀ v, 0 ≤ δcap v := fun v => le_min zero_le_one (div_nonneg (Nat.cast_nonneg _) hrpos.le)
  have hδcap_le1 : ∀ v, δcap v ≤ 1 := fun v => min_le_left _ _
  have hd_out0 : 0 ≤ d_out := sum_nonneg fun v hv => mul_nonneg (hnn v (sdiff_subset hv)) (div_nonneg (Nat.cast_nonneg _) hrpos.le)
  have hδ_exc_big0 : 0 ≤ delta_exc_big := sum_nonneg fun v hv => mul_nonneg (hnn v (hVbig_sub_V hv)) (hδexc_nn v)
  -- `delta_core ≤ (p - q_var) + d_out + 1 / (2 * b)` (1 line from `F_core ⊆ F_full` + `hδ_F0`!):
  have hδcore_le_out : delta_core ≤ (p - q_var) + d_out + 1 / (2 * bR) := by
    have hsplit : delta_core = (∑ v ∈ F0, μ v * δcore v) + (∑ v ∈ V \ F0, μ v * δcore v) := by
      dsimp only [delta_core]; conv_lhs => rw [(union_sdiff_of_subset hF0_sub_V).symm]
      exact sum_union disjoint_sdiff
    have h1 : ∑ v ∈ F0, μ v * (1 - yF v) = p - q_var := by
      simp_rw [mul_sub, mul_one, sum_sub_distrib]; rfl
    have h2 : ∑ v ∈ V \ F0, μ v * δcore v ≤ d_out := sum_le_sum fun v hv =>
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (by exact_mod_cast card_le_card (inter_subset_inter_left (s := bfs D V v b) hFcore_sub_Ffull)) hrpos.le)
        (hnn v (sdiff_subset hv))
    have h1_le : ∑ v ∈ F0, μ v * δcore v ≤ ∑ v ∈ F0, μ v * (1 - yF v) + 1 / (2 * bR) := hδ_F0
    linarith
  -- ===== STEP 1: ROUTE 1B DOUBLE-LAGRANGE CONSERVATION ON `F_core := V1Clean` (ZERO `T_mid`!) =====
  set d := dSym q
  set R_cap := r - d
  have hd_bds := dSym_bounds (by omega : 300 ≤ q) hb_eq
  have hd_ratio : (d : ℝ) ≤ (150 / 10000 : ℝ) * rR := by
    have hd_sq : 2 * ((d : ℝ) - 3) ^ 2 ≤ 5 * bR := by
      have h1 : ((2 * (d - 3) ^ 2 : ℕ) : ℝ) ≤ ((5 * b : ℕ) : ℝ) := by exact_mod_cast hd_bds.2.2.1
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega : 3 ≤ d)] at h1
      push_cast at h1; dsimp only [bR]; linarith
    have hcont : 5 * bR ≤ 2 * ((150 / 10000 : ℝ) * rR - 3) ^ 2 := by rw [hrR_eq]; nlinarith
    have hpos_r : 0 ≤ (150 / 10000 : ℝ) * rR - 3 := by rw [hrR_eq]; linarith
    have hpos_d : 0 ≤ (d : ℝ) - 3 := by
      have : (22 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_bds.1
      linarith
    nlinarith
  have hd_lt_r : d < r := by
    have : (d : ℝ) < rR := by linarith
    dsimp only [rR] at this; exact_mod_cast this
  have hR_pos : 0 < R_cap := by dsimp only [R_cap]; omega
  set M_cap : ℝ := rR / (R_cap : ℝ)
  set M_eff : ℝ := (1 + eps) * M_cap
  have hMcap_ge1 : 1 ≤ M_cap := by
    dsimp only [M_cap, rR]; rw [one_le_div (Nat.cast_pos.mpr hR_pos)]
    dsimp only [R_cap]; exact_mod_cast Nat.sub_le r d
  have hMcap_ub : M_cap ≤ 1 / (1 - 150 / 10000) := by
    dsimp only [M_cap]
    have hR_eq : (R_cap : ℝ) = rR - (d : ℝ) := by dsimp only [R_cap, rR]; exact Nat.cast_sub hd_lt_r.le
    rw [hR_eq, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hMeff_pos : 0 < M_eff := by dsimp only [M_eff]; positivity
  have hMeff_ge1 : 1 ≤ M_eff := by dsimp only [M_eff]; nlinarith
  have hMeff_ub : M_eff ≤ (3001 / 3000 : ℝ) * (1 / (1 - 150 / 10000)) := by
    dsimp only [M_eff]
    exact mul_le_mul (by linarith) hMcap_ub (by positivity) (by norm_num)
  -- Per-step outgoing `F_core` mass `T_V0` and capped depth-`b` mass `D_V0` on `V0` ONLY (ZERO `T_mid`!):
  let fOut_v : ℕ → ℕ → ℕ → ℝ := fun v u s =>
    min 1 (((bfs D V u s ∩ (F_core \ (Icc 1 b).biUnion (hB.extB v))).card : ℝ) / rR)
  let T_V0 : ℕ → ℝ := fun s => ∑ v ∈ hB.V0, μ v * (∑ u ∈ (Icc 1 b).biUnion (hB.extB v), K v u * fOut_v v u s)
  let D_V0 : ℕ → ℝ := fun j => ∑ v ∈ hB.V0, μ v * (∑ u ∈ hB.extB v j, K v u * δcap u)
  -- Step 1a: Triangle cap `0 ≤ T_V0 s ≤ (s / b) * (1 + eps)`:
  have hT_nn : ∀ s ∈ Icc 1 b, 0 ≤ T_V0 s := fun s _ =>
    sum_nonneg fun v hv => mul_nonneg (hnn v (hV0_sub_V hv))
      (sum_nonneg fun u hu => mul_nonneg (hKnn v (hV0_sub_V hv) u (by
        obtain ⟨j, hj, huj⟩ := mem_biUnion.mp hu
        exact hB.hext_sub v hv j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 huj))
        (le_min zero_le_one (div_nonneg (Nat.cast_nonneg _) hrpos.le)))
  have hT_cap : ∀ s ∈ Icc 1 b, T_V0 s ≤ ((s : ℝ) / bR) * (1 + eps) := by
    intro s hs
    have hs1 := (mem_Icc.mp hs).1; have hsb := (mem_Icc.mp hs).2
    have hpt_v : ∀ v ∈ hB.V0, ∑ u ∈ (Icc 1 b).biUnion (hB.extB v), K v u * fOut_v v u s ≤
        ((s : ℝ) / bR) * (1 + eps) := by
      intro v hv
      have hdj_B : Set.PairwiseDisjoint (Icc 1 b : Set ℕ) (hB.extB v) := fun a ha c hc hne =>
        hB.hext_disj v hv a c (mem_Icc.mp ha).1 (mem_Icc.mp ha).2 (mem_Icc.mp hc).1 (mem_Icc.mp hc).2 hne
      rw [sum_biUnion hdj_B]
      have hzero_early : ∀ j ∈ Icc 1 (b - s), ∑ u ∈ hB.extB v j, K v u * fOut_v v u s = 0 := by
        intro j hj
        refine sum_eq_zero fun u hu => ?_
        have hj1 := (mem_Icc.mp hj).1; have hjbs := (mem_Icc.mp hj).2
        have hbfs_in : bfs D V u s ⊆ (Icc 1 b).biUnion (hB.extB v) := by
          have hstep_m : ∀ m ≤ s, ∀ w ∈ bfs D V u m, w ∈ (Icc 1 (j + m)).biUnion (hB.extB v) := by
            intro m hm
            induction m with
            | zero =>
              intro w hw
              have hw' : w = u := by simpa [bfs] using hw
              subst hw'; exact mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, by omega⟩, hu⟩
            | succ m' ih =>
              intro w hw
              obtain ⟨y, hy, hyw⟩ := bfs_parent (hB.hext_sub v hv j hj1 (by omega) hu) (by omega) hw
              obtain ⟨i, hi, hyi⟩ := mem_biUnion.mp (ih (by omega) y hy)
              have hwV : w ∈ V := bfs_sub (hB.hext_sub v hv j hj1 (by omega) hu) (m' + 1) hw
              obtain ⟨i', hi', hwi'⟩ := mem_biUnion.mp (hB.hext_step v hv i (mem_Icc.mp hi).1
                (by have := (mem_Icc.mp hi).2; omega) y hyi (mem_outN.mpr ⟨hwV, hyw⟩))
              exact mem_biUnion.mpr ⟨i', mem_Icc.mpr ⟨(mem_Icc.mp hi').1,
                by have := (mem_Icc.mp hi').2; have := (mem_Icc.mp hi).2; omega⟩, hwi'⟩
          intro w hw
          obtain ⟨i, hi, hwi⟩ := mem_biUnion.mp (hstep_m s le_rfl w hw)
          exact mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨(mem_Icc.mp hi).1, by have := (mem_Icc.mp hi).2; omega⟩, hwi⟩
        have hemp : bfs D V u s ∩ (F_core \ (Icc 1 b).biUnion (hB.extB v)) = ∅ := by
          ext w; simp only [mem_inter, mem_sdiff, notMem_empty, iff_false, not_and]
          intro hwb _ hwn; exact hwn (hbfs_in hwb)
        dsimp only [fOut_v]; rw [hemp, card_empty]; simp
      have hsplit_I : Icc 1 b = Icc 1 (b - s) ∪ Icc (b - s + 1) b := by
        ext j; simp only [mem_Icc, mem_union]; omega
      have hdj_I : Disjoint (Icc 1 (b - s)) (Icc (b - s + 1) b) :=
        disjoint_left.mpr fun j h1 h2 => by have := (mem_Icc.mp h1).2; have := (mem_Icc.mp h2).1; omega
      rw [hsplit_I, sum_union hdj_I, sum_eq_zero hzero_early, zero_add]
      calc ∑ j ∈ Icc (b - s + 1) b, ∑ u ∈ hB.extB v j, K v u * fOut_v v u s
          ≤ ∑ j ∈ Icc (b - s + 1) b, ∑ u ∈ hB.extB v j, ((1 + eps) / MR) * 1 :=
            sum_le_sum fun j hj => sum_le_sum fun u hu => by
              have huP : u ∈ puncture D V v b := by
                rw [(hB.hext_punc_eq v hv).2]
                exact mem_union_left _ (mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨by have := (mem_Icc.mp hj).1; omega, (mem_Icc.mp hj).2⟩, hu⟩)
              have hKu : K v u ≤ (1 + eps) / MR := by
                dsimp only [K]; rw [ite_eq_left huP]
                exact div_le_div₀ (by linarith) (hψ_le u) hMR_pos (hZ_V0 v hv)
              exact mul_le_mul hKu (min_le_left _ _)
                (le_min zero_le_one (div_nonneg (Nat.cast_nonneg _) hrpos.le))
                (div_nonneg (by linarith) hMR_pos.le)
        _ = ∑ j ∈ Icc (b - s + 1) b, ((hB.extB v j).card : ℝ) * ((1 + eps) / MR) :=
            sum_congr rfl fun _ _ => by rw [sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ∑ _j ∈ Icc (b - s + 1) b, rR * ((1 + eps) / MR) := sum_le_sum fun j hj =>
            mul_le_mul_of_nonneg_right
              (by dsimp only [rR]; exact_mod_cast hB.hext_Bhi v hv j (by have := (mem_Icc.mp hj).1; omega) (mem_Icc.mp hj).2)
              (by positivity)
        _ = ((s : ℝ) / bR) * (1 + eps) := by
            rw [sum_const, Nat.card_Icc, nsmul_eq_mul, hMR_eq]
            rw [show b + 1 - (b - s + 1) = s by omega]; field_simp [hbpos.ne', hrpos.ne']
    have hV0_cap : T_V0 s ≤ (∑ v ∈ hB.V0, μ v) * (((s : ℝ) / bR) * (1 + eps)) := by
      rw [sum_mul]; exact sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hpt_v v hv) (hnn v (hV0_sub_V hv))
    have hV0_le1 : ∑ v ∈ hB.V0, μ v ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg hV0_sub_V fun v hv _ => hnn v hv).trans hsum.le
    have hnn_f : 0 ≤ ((s : ℝ) / bR) * (1 + eps) := by positivity
    nlinarith
  -- Step 1b: `D_V0` bounds (`0 ≤ D_V0 j ≤ (1 + eps) / b` and `∑ D_V0 j ≤ delta_cap`)!
  have hD_nn : ∀ j ∈ Icc 1 b, 0 ≤ D_V0 j := fun j hj =>
    sum_nonneg fun v hv => mul_nonneg (hnn v (hV0_sub_V hv))
      (sum_nonneg fun u hu => mul_nonneg
        (hKnn v (hV0_sub_V hv) u (hB.hext_sub v hv j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 hu))
        (hδcap_nn u))
  have hD_cap : ∀ j ∈ Icc 1 b, D_V0 j ≤ (1 + eps) / bR := by
    intro j hj
    have hpt : ∀ v ∈ hB.V0, ∑ u ∈ hB.extB v j, K v u * δcap u ≤ (1 + eps) / bR := fun v hv => by
      calc ∑ u ∈ hB.extB v j, K v u * δcap u
          ≤ ∑ u ∈ hB.extB v j, ((1 + eps) / MR) * 1 := sum_le_sum fun u hu => by
            have huP : u ∈ puncture D V v b := by
              rw [(hB.hext_punc_eq v hv).2]; exact mem_union_left _ (mem_biUnion.mpr ⟨j, hj, hu⟩)
            have hKu : K v u ≤ (1 + eps) / MR := by
              dsimp only [K]; rw [ite_eq_left huP]
              exact div_le_div₀ (by positivity) (hψ_le u) hMR_pos (hZ_V0 v hv)
            exact mul_le_mul hKu (hδcap_le1 u) (hδcap_nn u) (by positivity)
        _ = ((hB.extB v j).card : ℝ) * ((1 + eps) / MR) := by rw [sum_const, nsmul_eq_mul, mul_one]
        _ ≤ rR * ((1 + eps) / MR) := mul_le_mul_of_nonneg_right
            (by dsimp only [rR]; exact_mod_cast hB.hext_Bhi v hv j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2) (by positivity)
        _ = (1 + eps) / bR := by rw [hMR_eq]; field_simp [hbpos.ne', hrpos.ne']
    have hV0_d : D_V0 j ≤ (∑ v ∈ hB.V0, μ v) * ((1 + eps) / bR) := by
      rw [sum_mul]; exact sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hpt v hv) (hnn v (hV0_sub_V hv))
    have hV0_le1 : ∑ v ∈ hB.V0, μ v ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg hV0_sub_V fun v hv _ => hnn v hv).trans hsum.le
    have hnn_f : 0 ≤ (1 + eps) / bR := by positivity
    nlinarith
  have hD_sum : ∑ j ∈ Icc 1 b, D_V0 j ≤ delta_cap := by
    have hV0_sum : ∑ j ∈ Icc 1 b, D_V0 j ≤ ∑ v ∈ hB.V0, μ v * (∑ u ∈ V, K v u * δcap u) := by
      dsimp only [D_V0]
      rw [sum_comm]
      refine sum_le_sum fun v hv => ?_
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (hnn v (hV0_sub_V hv))
      have hdj_B : Set.PairwiseDisjoint (Icc 1 b : Set ℕ) (hB.extB v) := fun a ha c hc hne =>
        hB.hext_disj v hv a c (mem_Icc.mp ha).1 (mem_Icc.mp ha).2 (mem_Icc.mp hc).1 (mem_Icc.mp hc).2 hne
      rw [← sum_biUnion hdj_B]
      refine sum_le_sum_of_subset_of_nonneg (biUnion_subset.mpr fun j hj =>
        hB.hext_sub v hv j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2) fun u hu _ =>
          mul_nonneg (hKnn v (hV0_sub_V hv) u hu) (hδcap_nn u)
    have hsub_le : ∑ v ∈ hB.V0, μ v * (∑ u ∈ V, K v u * δcap u) ≤
        ∑ v ∈ V, μ v * (∑ u ∈ V, K v u * δcap u) :=
      sum_le_sum_of_subset_of_nonneg hV0_sub_V fun v hv _ =>
        mul_nonneg (hnn v hv) (sum_nonneg fun u hu => mul_nonneg (hKnn v hv u hu) (hδcap_nn u))
    have hstat_cap : ∑ v ∈ V, μ v * (∑ u ∈ V, K v u * δcap u) = delta_cap := by
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun u hu => ?_
      have hrew : ∑ v ∈ V, μ v * (K v u * δcap u) = (∑ v ∈ V, μ v * K v u) * δcap u := by
        rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring
      rw [hrew, hstat u hu]
    linarith
  -- Step 1c: Theorem 1 (`diag_mono_super_relV_h_eq_d` + `diag_mono_noncompounding`) triangular bound on `T_V0`!
  have hTV0_tri : (1 / bR) * ∑ s ∈ Icc 1 b, T_V0 s ≤
      M_eff * (∑ j ∈ Icc 1 b, (((b - j + 1 : ℕ) : ℝ) / bR) * D_V0 j +
        ∑ v ∈ hB.V0, μ v * (∑ u ∈ V, K v u * δexc u)) := by
    have hpt_v : ∀ v ∈ hB.V0, (1 / bR) * ∑ s ∈ Icc 1 b, ∑ u ∈ (Icc 1 b).biUnion (hB.extB v), K v u * fOut_v v u s ≤
        M_eff * (∑ j ∈ Icc 1 b, (((b - j + 1 : ℕ) : ℝ) / bR) * (∑ u ∈ hB.extB v j, K v u * δcap u) +
          ∑ u ∈ V, K v u * δexc u) := by
      intro v hv
      set Pv := (Icc 1 b).biUnion (hB.extB v)
      have hZv_pos : 0 < Z v := hZpos v (hV0_sub_V hv)
      -- Apply Theorem 1(1) + 1(2) for EVERY `x ∈ F_core \ Pv`:
      have hmono_x : ∀ x ∈ F_core \ Pv,
          ∑ k ∈ Icc 1 b, ((hB.extB v k ∩ revPuncture D V x b).card : ℝ) ≤
            M_cap * ∑ j' ∈ Icc 1 b, ((b - j' + 1 : ℕ) : ℝ) * (((hB.extB v j').filter (fun u => x ∈ bfs D V u b)).card : ℝ) := by
        intro x hx
        have hxNotP : x ∉ Pv := (mem_sdiff.mp hx).2
        let c : ℕ → ℕ → ℕ := fun k s => (hB.extB v k ∩ revPuncture D V x s).card
        let dL : ℕ → ℕ := fun k => ((hB.extB v k).filter (fun u => x ∈ bfs D V u b)).card
        have hc1 : c 1 (b - 1) = 0 := by
          dsimp only [c]; rw [card_eq_zero, eq_empty_iff_forall_notMem]
          intro u hu
          obtain ⟨hu1, hurev⟩ := mem_inter.mp hu
          obtain ⟨_, hxpu⟩ := mem_filter.mp hurev
          obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hxpu
          have hstep_m : ∀ s ≤ b - 1, ∀ w ∈ bfs D V u s, w ∈ (Icc 1 (1 + s)).biUnion (hB.extB v) := by
            intro s hs
            induction s with
            | zero =>
              intro w hw
              have hw' : w = u := by simpa [bfs] using hw
              subst hw'; exact mem_biUnion.mpr ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩, hu1⟩
            | succ s' ih =>
              intro w hw
              obtain ⟨y, hy, hyw⟩ := bfs_parent (hB.hext_sub v hv 1 le_rfl hb1 hu1) (by omega) hw
              obtain ⟨i, hi, hyi⟩ := mem_biUnion.mp (ih (by omega) y hy)
              have hwV : w ∈ V := bfs_sub (hB.hext_sub v hv 1 le_rfl hb1 hu1) (s' + 1) hw
              obtain ⟨i', hi', hwi'⟩ := mem_biUnion.mp (hB.hext_step v hv i (mem_Icc.mp hi).1
                (by have := (mem_Icc.mp hi).2; omega) y hyi (mem_outN.mpr ⟨hwV, hyw⟩))
              exact mem_biUnion.mpr ⟨i', mem_Icc.mpr ⟨(mem_Icc.mp hi').1,
                by have := (mem_Icc.mp hi').2; have := (mem_Icc.mp hi).2; omega⟩, hwi'⟩
          obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp (hstep_m m (mem_Icc.mp hm).2 x hxm)
          exact hxNotP (mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨(mem_Icc.mp hi).1,
            by have := (mem_Icc.mp hi).2; have := (mem_Icc.mp hm).2; omega⟩, hxi⟩)
        have hsplit : ∀ k, 1 ≤ k → k ≤ b → c k b ≤ c k (b - 1) + dL k := by
          intro k hk1 hkb
          have hsub : hB.extB v k ∩ revPuncture D V x b ⊆
              (hB.extB v k ∩ revPuncture D V x (b - 1)) ∪ ((hB.extB v k).filter (fun u => x ∈ bfs D V u b)) := by
            intro u hu
            obtain ⟨huk, hurev⟩ := mem_inter.mp hu
            obtain ⟨huV, hxp⟩ := mem_filter.mp hurev
            obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hxp
            by_cases hmb : m = b
            · subst hmb; exact mem_union_right _ (mem_filter.mpr ⟨huk, hxm⟩)
            · exact mem_union_left _ (mem_inter.mpr ⟨huk, mem_filter.mpr ⟨huV,
                mem_biUnion.mpr ⟨m, mem_Icc.mpr ⟨(mem_Icc.mp hm).1, by have := (mem_Icc.mp hm).2; omega⟩, hxm⟩⟩⟩)
          exact (card_le_card hsub).trans (card_union_le _ _)
        have hstep_dm : ∀ k', 1 ≤ k' → k' < b → min (c (k' + 1) (b - 1)) R_cap ≤ c k' b := by
          intro k' hk'1 hk'b
          have hdm := diag_mono_super_relV_h_eq_d (D := D) (V := V) (B := hB.extB v)
            (q := q) (Δ := 3) (b := b) (d := d) (x := x) (j := k' + 1) (s := b - 1)
            free (by omega) hb_eq (by omega) (by omega)
            (by have := hd_bds.1; omega) (by have := hd_bds.2.1; omega) (by have := hd_bds.2.1; omega)
            (by omega) (by omega) (by omega) le_rfl
            (hB.hext_sub v hv) (hB.hext_disj v hv) (hB.hext_step v hv)
            (fun i hi1 hib => by have := hB.hext_Blo v hv i hi1 hib; omega)
            (hB.hext_Bhi v hv) (fun u hu => (reg u hu).ge) (hB.hext_nondrop v hv)
            (fun k hk1 hkb T T_target loss hTB hTtv hTTt hclT hdT hsh hnoF => by
              have hc3 := super_relV_h_eq_d_contra_q3 (by omega : 300 ≤ q) hb_eq hk1 hkb
              have hsum_le := super_relV_h_eq_d_sum (D := D) (V := V) (T := T) (T_target := T_target)
                (B := hB.extB v) (q := q) (Δ := 3) (b := b) (k := k) (d := d) (loss := loss)
                (m₀ := d / 2 - 1) (m₁ := d - 5)
                free (by omega) hb_eq (by omega) (by omega) hk1 hkb
                (by have := hd_bds.1; omega) (by have := hd_bds.2.1; omega) (by have := hd_bds.2.1; omega)
                hc3.1 hc3.2.1
                (fun i hi1 hik => hB.hext_sub v hv i hi1 (by omega))
                (fun i₁ i₂ h1 h2 h3 h4 hne => hB.hext_disj v hv i₁ i₂ h1 (by omega) h3 (by omega) hne)
                (fun i hi1 hik => hB.hext_step v hv i hi1 (by omega))
                (fun i hi1 hik => by have := hB.hext_Blo v hv i hi1 (by omega); omega)
                (fun i hi1 hik => hB.hext_Bhi v hv i hi1 (by omega))
                hTB hTtv hTTt hclT (fun u hu => (reg u hu).ge) hdT hsh hnoF hlow_plus1
              have hbill_eq : d * d + 3 * (3 + 1) / 2 = d * d + 6 := by omega
              rw [hbill_eq] at hsum_le
              exact absurd hsum_le (not_le_of_gt hc3.2.2))
          rw [show k' + 1 - 1 = k' by omega, show b - 1 + 1 = b by omega] at hdm
          exact hdm
        exact (diag_mono_noncompounding hb1 hR_pos (Nat.sub_le r d) hc1 hsplit
          (fun k hk1 hkb => (card_le_card inter_subset_left).trans (hB.hext_Bhi v hv k hk1 hkb)) hstep_dm).2
      -- Connect `∑_s ∑_{u ∈ Pv} K v u * fOut_v v u s` to `∑_{x ∈ F_core \ Pv} ∑_k c k b`:
      have hLHS_le : ∑ s ∈ Icc 1 b, ∑ u ∈ Pv, K v u * fOut_v v u s ≤
          ((1 + eps) / (rR * Z v)) * ∑ x ∈ F_core \ Pv, ∑ k ∈ Icc 1 b, ((hB.extB v k ∩ revPuncture D V x b).card : ℝ) := by
        have h1 : ∑ s ∈ Icc 1 b, ∑ u ∈ Pv, K v u * fOut_v v u s ≤
            ((1 + eps) / (rR * Z v)) * ∑ u ∈ Pv, ((puncture D V u b ∩ (F_core \ Pv)).card : ℝ) := by
          rw [sum_comm]
          have hpt_u : ∀ u ∈ Pv, ∑ s ∈ Icc 1 b, K v u * fOut_v v u s ≤
              ((1 + eps) / (rR * Z v)) * ((puncture D V u b ∩ (F_core \ Pv)).card : ℝ) := by
            intro u hu
            have huP : u ∈ puncture D V v b := by rw [(hB.hext_punc_eq v hv).2]; exact mem_union_left _ hu
            have hKu : K v u ≤ (1 + eps) / Z v := by
              dsimp only [K]; rw [ite_eq_left huP]; exact div_le_div_of_nonneg_right (hψ_le u) hZv_pos.le
            have hdj_bfs : Set.PairwiseDisjoint (Icc 1 b : Set ℕ) (fun s => bfs D V u s ∩ (F_core \ Pv)) :=
              fun s₁ _ s₂ _ hne => (bfs_disj s₁ s₂ hne).mono inter_subset_left inter_subset_left
            have hcard_eq : (puncture D V u b ∩ (F_core \ Pv)).card = ∑ s ∈ Icc 1 b, (bfs D V u s ∩ (F_core \ Pv)).card := by
              have heq : puncture D V u b ∩ (F_core \ Pv) = (Icc 1 b).biUnion (fun s => bfs D V u s ∩ (F_core \ Pv)) := by
                ext x; simp only [puncture, mem_inter, mem_biUnion]; tauto
              rw [heq, card_biUnion hdj_bfs]
            calc ∑ s ∈ Icc 1 b, K v u * fOut_v v u s
                ≤ ∑ s ∈ Icc 1 b, ((1 + eps) / Z v) * (((bfs D V u s ∩ (F_core \ Pv)).card : ℝ) / rR) :=
                  sum_le_sum fun s _ => mul_le_mul hKu (min_le_right _ _)
                    (le_min zero_le_one (div_nonneg (Nat.cast_nonneg _) hrpos.le))
                    (div_nonneg (by linarith) hZv_pos.le)
              _ = ((1 + eps) / (rR * Z v)) * ∑ s ∈ Icc 1 b, ((bfs D V u s ∩ (F_core \ Pv)).card : ℝ) := by
                  rw [mul_sum]; refine sum_congr rfl fun _ _ => by ring
              _ = ((1 + eps) / (rR * Z v)) * ((puncture D V u b ∩ (F_core \ Pv)).card : ℝ) := by
                  rw [hcard_eq]; push_cast; rfl
          rw [mul_sum]; exact sum_le_sum hpt_u
        refine h1.trans (le_of_eq ?_)
        congr 1
        have hdj_B : Set.PairwiseDisjoint (Icc 1 b : Set ℕ) (hB.extB v) := fun a ha c hc hne =>
          hB.hext_disj v hv a c (mem_Icc.mp ha).1 (mem_Icc.mp ha).2 (mem_Icc.mp hc).1 (mem_Icc.mp hc).2 hne
        have hswap : ∑ u ∈ Pv, ((puncture D V u b ∩ (F_core \ Pv)).card : ℝ) =
            ∑ x ∈ F_core \ Pv, ∑ k ∈ Icc 1 b, ((hB.extB v k ∩ revPuncture D V x b).card : ℝ) := by
          have hL : ∑ u ∈ Pv, ((puncture D V u b ∩ (F_core \ Pv)).card : ℝ) =
              ∑ u ∈ Pv, ∑ x ∈ F_core \ Pv, if x ∈ puncture D V u b then (1 : ℝ) else 0 :=
            sum_congr rfl fun u _ => by
              rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
              congr 2; ext x; simp only [mem_filter, mem_inter]; tauto
          rw [hL, sum_comm]
          refine sum_congr rfl fun x _ => ?_
          dsimp only [Pv]; rw [sum_biUnion hdj_B]
          refine sum_congr rfl fun k hk => ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
          congr 2; ext u
          simp only [mem_filter, mem_inter, revPuncture]
          constructor
          · rintro ⟨huk, hxp⟩; exact ⟨huk, hB.hext_sub v hv k (mem_Icc.mp hk).1 (mem_Icc.mp hk).2 huk, hxp⟩
          · rintro ⟨huk, _, hxp⟩; exact ⟨huk, hxp⟩
        exact hswap
      have hRHS_eq : ∑ x ∈ F_core \ Pv, ∑ j' ∈ Icc 1 b, ((b - j' + 1 : ℕ) : ℝ) *
            (((hB.extB v j').filter (fun u => x ∈ bfs D V u b)).card : ℝ) =
          ∑ j' ∈ Icc 1 b, ((b - j' + 1 : ℕ) : ℝ) *
            ∑ u ∈ hB.extB v j', ((bfs D V u b ∩ (F_core \ Pv)).card : ℝ) := by
        rw [sum_comm]
        refine sum_congr rfl fun j' _ => ?_
        rw [← mul_sum]; congr 1
        have h1 : ∀ x ∈ F_core \ Pv, (((hB.extB v j').filter (fun u => x ∈ bfs D V u b)).card : ℝ) =
            ∑ u ∈ hB.extB v j', if x ∈ bfs D V u b then (1 : ℝ) else 0 := fun _ _ => by
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        rw [sum_congr rfl h1, sum_comm]
        refine sum_congr rfl fun u _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext x; simp only [mem_filter, mem_inter]; tauto
      have hmain : (1 / bR) * ∑ s ∈ Icc 1 b, ∑ u ∈ Pv, K v u * fOut_v v u s ≤
          M_eff * ∑ j' ∈ Icc 1 b, (((b - j' + 1 : ℕ) : ℝ) / bR) * ∑ u ∈ hB.extB v j', K v u * δcore u := by
        have hstep1 := mul_le_mul_of_nonneg_left (hLHS_le.trans (mul_le_mul_of_nonneg_left
          (sum_le_sum hmono_x) (div_nonneg (by linarith) (mul_pos hrpos hZv_pos).le)))
          (div_nonneg zero_le_one hbpos.le)
        rw [← mul_sum, hRHS_eq] at hstep1
        refine hstep1.trans ?_
        have hstep1_eq : (1 / bR) * (((1 + eps) / (rR * Z v)) * (M_cap *
            ∑ j' ∈ Icc 1 b, ((b - j' + 1 : ℕ) : ℝ) * ∑ u ∈ hB.extB v j', ((bfs D V u b ∩ (F_core \ Pv)).card : ℝ))) =
            ∑ j' ∈ Icc 1 b, (M_eff / (bR * rR * Z v)) * (((b - j' + 1 : ℕ) : ℝ) *
              ∑ u ∈ hB.extB v j', ((bfs D V u b ∩ (F_core \ Pv)).card : ℝ)) := by
          rw [← mul_sum]; dsimp only [M_eff]; ring
        rw [hstep1_eq]
        conv_rhs => rw [mul_sum]
        refine sum_le_sum fun j' hj' => ?_
        have hfactor : (M_eff / (bR * rR * Z v)) * (((b - j' + 1 : ℕ) : ℝ) *
            ∑ u ∈ hB.extB v j', ((bfs D V u b ∩ (F_core \ Pv)).card : ℝ)) =
            M_eff * ((((b - j' + 1 : ℕ) : ℝ) / bR) *
              ∑ u ∈ hB.extB v j', (1 / Z v) * (((bfs D V u b ∩ (F_core \ Pv)).card : ℝ) / rR)) := by
          conv_lhs => rw [← mul_assoc, mul_sum]
          conv_rhs => rw [← mul_assoc, mul_sum]
          refine sum_congr rfl fun u _ => by simp only [div_eq_mul_inv, mul_inv]; ring
        rw [hfactor]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_le_sum fun u hu => ?_)
          (div_nonneg (Nat.cast_nonneg _) hbpos.le)) hMeff_pos.le
        have huP : u ∈ puncture D V v b := by
          rw [(hB.hext_punc_eq v hv).2]; exact mem_union_left _ (mem_biUnion.mpr ⟨j', hj', hu⟩)
        have h1Z : 1 / Z v ≤ K v u := by
          dsimp only [K]; rw [ite_eq_left huP]; exact div_le_div_of_nonneg_right (hψ_ge1 u) hZv_pos.le
        have hsub_f : ((bfs D V u b ∩ (F_core \ Pv)).card : ℝ) / rR ≤ δcore u :=
          div_le_div_of_nonneg_right
            (by exact_mod_cast card_le_card (inter_subset_inter_left (s := bfs D V u b) sdiff_subset)) hrpos.le
        exact mul_le_mul h1Z hsub_f (div_nonneg (Nat.cast_nonneg _) hrpos.le)
          (hKnn v (hV0_sub_V hv) u (hB.hext_sub v hv j' (mem_Icc.mp hj').1 (mem_Icc.mp hj').2 hu))
      have hsplit_d : ∑ j' ∈ Icc 1 b, (((b - j' + 1 : ℕ) : ℝ) / bR) * ∑ u ∈ hB.extB v j', K v u * δcore u ≤
          (∑ j' ∈ Icc 1 b, (((b - j' + 1 : ℕ) : ℝ) / bR) * ∑ u ∈ hB.extB v j', K v u * δcap u) +
          ∑ u ∈ V, K v u * δexc u := by
        have hrew : ∀ j' ∈ Icc 1 b, ∑ u ∈ hB.extB v j', K v u * δcore u =
            (∑ u ∈ hB.extB v j', K v u * δcap u) + (∑ u ∈ hB.extB v j', K v u * δexc u) := fun j' _ => by
          rw [← sum_add_distrib]; refine sum_congr rfl fun u _ => by dsimp only [δexc]; ring
        have hrew2 : ∀ j' ∈ Icc 1 b, (((b - j' + 1 : ℕ) : ℝ) / bR) * ∑ u ∈ hB.extB v j', K v u * δcore u =
            (((b - j' + 1 : ℕ) : ℝ) / bR) * (∑ u ∈ hB.extB v j', K v u * δcap u) +
            (((b - j' + 1 : ℕ) : ℝ) / bR) * (∑ u ∈ hB.extB v j', K v u * δexc u) := fun j' hj' => by
          rw [hrew j' hj', mul_add]
        rw [sum_congr rfl hrew2, sum_add_distrib]
        have hexc_le : ∑ j' ∈ Icc 1 b, (((b - j' + 1 : ℕ) : ℝ) / bR) * ∑ u ∈ hB.extB v j', K v u * δexc u ≤
            ∑ u ∈ V, K v u * δexc u := by
          have h1 : ∑ j' ∈ Icc 1 b, (((b - j' + 1 : ℕ) : ℝ) / bR) * ∑ u ∈ hB.extB v j', K v u * δexc u ≤
              ∑ j' ∈ Icc 1 b, ∑ u ∈ hB.extB v j', K v u * δexc u := sum_le_sum fun j' hj' => by
            have hle1 : ((b - j' + 1 : ℕ) : ℝ) / bR ≤ 1 := by
              rw [div_le_one hbpos]; dsimp only [bR]
              exact_mod_cast (show b - j' + 1 ≤ b by have := (mem_Icc.mp hj').1; omega)
            have hnn_s : 0 ≤ ∑ u ∈ hB.extB v j', K v u * δexc u := sum_nonneg fun u hu =>
              mul_nonneg (hKnn v (hV0_sub_V hv) u (hB.hext_sub v hv j' (mem_Icc.mp hj').1 (mem_Icc.mp hj').2 hu))
                (hδexc_nn u)
            nlinarith
          have hdj_B : Set.PairwiseDisjoint (Icc 1 b : Set ℕ) (hB.extB v) := fun a ha c hc hne =>
            hB.hext_disj v hv a c (mem_Icc.mp ha).1 (mem_Icc.mp ha).2 (mem_Icc.mp hc).1 (mem_Icc.mp hc).2 hne
          rw [← sum_biUnion hdj_B] at h1
          exact h1.trans (sum_le_sum_of_subset_of_nonneg (biUnion_subset.mpr fun j' hj' =>
            hB.hext_sub v hv j' (mem_Icc.mp hj').1 (mem_Icc.mp hj').2) fun u hu _ =>
              mul_nonneg (hKnn v (hV0_sub_V hv) u hu) (hδexc_nn u))
        linarith
      exact hmain.trans (mul_le_mul_of_nonneg_left hsplit_d hMeff_pos.le)
    have hsum_v := sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hpt_v v hv) (hnn v (hV0_sub_V hv))
    have hlhs : ∑ v ∈ hB.V0, μ v * ((1 / bR) * ∑ s ∈ Icc 1 b, ∑ u ∈ (Icc 1 b).biUnion (hB.extB v), K v u * fOut_v v u s) =
        (1 / bR) * ∑ s ∈ Icc 1 b, T_V0 s := by
      dsimp only [T_V0]
      have h1 : ∀ v ∈ hB.V0, μ v * ((1 / bR) * ∑ s ∈ Icc 1 b, ∑ u ∈ (Icc 1 b).biUnion (hB.extB v), K v u * fOut_v v u s) =
          ∑ s ∈ Icc 1 b, (1 / bR) * (μ v * ∑ u ∈ (Icc 1 b).biUnion (hB.extB v), K v u * fOut_v v u s) := fun v _ => by
        rw [mul_sum, mul_sum]; exact sum_congr rfl fun _ _ => by ring
      rw [sum_congr rfl h1, sum_comm, mul_sum]
      exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm
    have hrhs : ∑ v ∈ hB.V0, μ v * (M_eff * (∑ j ∈ Icc 1 b, (((b - j + 1 : ℕ) : ℝ) / bR) *
          (∑ u ∈ hB.extB v j, K v u * δcap u) + ∑ u ∈ V, K v u * δexc u)) =
        M_eff * (∑ j ∈ Icc 1 b, (((b - j + 1 : ℕ) : ℝ) / bR) * D_V0 j +
          ∑ v ∈ hB.V0, μ v * (∑ u ∈ V, K v u * δexc u)) := by
      have h1 : ∀ v ∈ hB.V0, μ v * (M_eff * (∑ j ∈ Icc 1 b, (((b - j + 1 : ℕ) : ℝ) / bR) *
            (∑ u ∈ hB.extB v j, K v u * δcap u) + ∑ u ∈ V, K v u * δexc u)) =
          M_eff * (∑ j ∈ Icc 1 b, (((b - j + 1 : ℕ) : ℝ) / bR) * (μ v * ∑ u ∈ hB.extB v j, K v u * δcap u)) +
          M_eff * (μ v * ∑ u ∈ V, K v u * δexc u) := fun v _ => by
        rw [mul_add, mul_add, ← mul_assoc (μ v) M_eff, mul_comm (μ v) M_eff, mul_assoc M_eff,
          ← mul_assoc (μ v) M_eff, mul_comm (μ v) M_eff, mul_assoc M_eff]
        congr 1; congr 1
        rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
      rw [sum_congr rfl h1, sum_add_distrib, ← mul_sum, ← mul_sum, sum_comm]
      rw [← mul_add]; congr 1; congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [← mul_sum]
    linarith
  -- Step 1d: Combine `hstep_V0` (Theorem 2(4)) + `hPhi_Vmf` + `hPhi_Vmn` + stationarity `μ K = μ`!
  set wb : ℝ := (1 + 1 / bR) ^ b
  have hwb_le : wb ≤ 2724 / 1000 := (geomWeight_pow_b_le_exp hb1).trans exp_one_le_2724
  have hwb_ge1 : 1 ≤ wb := one_le_pow₀ (by linarith [div_pos zero_lt_one hbpos])
  have hstep_V0 : (1 / bR) * ∑ v ∈ hB.V0, μ v * ((∑ u ∈ V, K v u * geomPot D V F_core b r u) - geomPot D V F_core b r v) ≤
      (1 / bR) * ∑ s ∈ Icc 1 b, geomWeight b s * T_V0 s -
      (∑ v ∈ hB.V0, μ v * (∑ w ∈ F_core, K v w)) + (∑ v ∈ hB.V0, μ v) * (18 / bR) := by
    have hpt_v : ∀ v ∈ hB.V0,
        (1 / bR) * ((∑ u ∈ V, K v u * geomPot D V F_core b r u) - geomPot D V F_core b r v) ≤
        (1 / bR) * (∑ s ∈ Icc 1 b, geomWeight b s * ∑ u ∈ (Icc 1 b).biUnion (hB.extB v), K v u * fOut_v v u s) -
        (∑ w ∈ F_core, K v w) + 18 / bR := by
      intro v hv
      have hsup_eq : ∑ u ∈ V, K v u * geomPot D V F_core b r u =
          ∑ u ∈ (Icc 1 b).biUnion (hB.extB v) ∪ hB.P_int v, K v u * geomPot D V F_core b r u := by
        rw [← (hB.hext_punc_eq v hv).2]
        have hsub_p : puncture D V v b ⊆ V := fun u hu => puncture_sub (hV0_sub_V hv) hu
        rw [← sum_subset hsub_p]
        intro u _ huNot; dsimp only [K]; rw [ite_eq_right huNot, zero_mul]
      have hK_ub_v : ∀ u ∈ (Icc 1 b).biUnion (hB.extB v), K v u ≤ (1 + eps) / (bR * rR) := fun u hu => by
        have huP : u ∈ puncture D V v b := by rw [(hB.hext_punc_eq v hv).2]; exact mem_union_left _ hu
        dsimp only [K]; rw [ite_eq_left huP, ← hMR_eq]
        exact div_le_div₀ (by positivity) (hψ_le u) hMR_pos (hZ_V0 v hv)
      have hgp := geom_potential_step_in_bound (D := D) (V := V) (S := F_core)
        (P_int := hB.P_int v) (X_exc := hB.X_exc v) (B := hB.extB v) (K := K v)
        (q := q) (b := b) (r := r) (ε := eps)
        free hb1 hb_eq (by omega) heps_pos.le
        (hB.hext_sub v hv) (hB.hext_disj v hv) (hB.hext_step v hv)
        (fun i hi1 hib => by have := hB.hext_Blo v hv i hi1 hib; dsimp only [r]; omega)
        (hB.hext_Bhi v hv)
        (fun u hu m hm => hlow_rs u (by
          obtain ⟨j, hj, huj⟩ := mem_biUnion.mp hu
          exact hB.hext_sub v hv j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 huj) m hm)
        (hB.hext_no_back v hv) (hB.hext_punc_eq v hv).1
        (fun u hu => hKnn v (hV0_sub_V hv) u (puncture_sub (hV0_sub_V hv) ((hB.hext_punc_eq v hv).2 ▸ hu)))
        hK_ub_v (hKint_V0 v hv)
      have hPhi_le := mul_le_mul_of_nonneg_left (hPhi_V0 v hv) (by positivity : (0 : ℝ) ≤ 1 / bR)
      have hfL := hfL_V0 v hv
      have hbr_le : bR / rR ≤ 1 / 2 := by rw [div_le_div_iff₀ hrpos (by norm_num), hrR_eq]; linarith
      have hX_le : ((hB.X_exc v).card : ℝ) / rR ≤ 7 / 2 := by
        rw [div_le_div_iff₀ hrpos (by norm_num), hrR_eq]
        have : ((hB.X_exc v).card : ℝ) ≤ 7 * bR := by dsimp only [bR]; exact_mod_cast hB.hext_Xexc_card v hv
        linarith
      have heps_b : eps ≤ 1 / bR := by dsimp only [eps]; exact one_div_le_one_div_of_le hbpos (by linarith)
      have herr_le : eps * (wb - 2) +
          ((1 + eps) / bR) * (wb * (3 / 2 + (7 / 6) * (bR / rR) + ((hB.X_exc v).card : ℝ) / rR) + (wb - 1) / 2) +
          1 / bR ≤ 18 / bR := by
        have h1 : eps * (wb - 2) ≤ (1 / bR) * (724 / 1000) := by
          have : wb - 2 ≤ 724 / 1000 := by linarith
          by_cases hw2 : 0 ≤ wb - 2
          · exact mul_le_mul heps_b this hw2 (by positivity)
          · have : eps * (wb - 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos heps_pos.le (by linarith)
            linarith [show (0 : ℝ) ≤ (1 / bR) * (724 / 1000) by positivity]
        have h2 : wb * (3 / 2 + (7 / 6) * (bR / rR) + ((hB.X_exc v).card : ℝ) / rR) + (wb - 1) / 2 ≤
            (2724 / 1000) * (3 / 2 + (7 / 6) * (1 / 2) + 7 / 2) + (1724 / 1000) / 2 := by nlinarith
        have h3 : (1 + eps) / bR ≤ (3001 / 3000) / bR := div_le_div_of_nonneg_right (by linarith) hbpos.le
        have h4 : ((1 + eps) / bR) * (wb * (3 / 2 + (7 / 6) * (bR / rR) + ((hB.X_exc v).card : ℝ) / rR) + (wb - 1) / 2) ≤
            ((3001 / 3000) / bR) * ((2724 / 1000) * (3 / 2 + (7 / 6) * (1 / 2) + 7 / 2) + (1724 / 1000) / 2) :=
          mul_le_mul h3 h2
            (add_nonneg (mul_nonneg (by linarith) (add_nonneg (add_nonneg (by norm_num)
              (mul_nonneg (by norm_num) (div_nonneg hbpos.le hrpos.le)))
              (div_nonneg (Nat.cast_nonneg _) hrpos.le))) (div_nonneg (by linarith) (by norm_num)))
            (div_nonneg (by norm_num) hbpos.le)
        have hnum : (724 / 1000 : ℝ) + (3001 / 3000) * ((2724 / 1000) * (3 / 2 + (7 / 6) * (1 / 2) + 7 / 2) + (1724 / 1000) / 2) + 1 ≤ 18 := by
          norm_num
        have hmul := mul_le_mul_of_nonneg_right hnum (div_nonneg zero_le_one hbpos.le)
        have hrew1 : ((3001 / 3000 : ℝ) / bR) * ((2724 / 1000) * (3 / 2 + (7 / 6) * (1 / 2) + 7 / 2) + (1724 / 1000) / 2) =
            (3001 / 3000) * ((2724 / 1000) * (3 / 2 + (7 / 6) * (1 / 2) + 7 / 2) + (1724 / 1000) / 2) * (1 / bR) := by ring
        have hrew2 : (18 : ℝ) * (1 / bR) = 18 / bR := by ring
        linarith only [h1, h4, hmul, hrew1, hrew2]
      rw [hsup_eq, mul_sub]; dsimp only [bR, rR, wb, fOut_v] at *; linarith
    have hsum_v := sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hpt_v v hv) (hnn v (hV0_sub_V hv))
    have hL_eq : ∑ v ∈ hB.V0, μ v * ((1 / bR) * ((∑ u ∈ V, K v u * geomPot D V F_core b r u) - geomPot D V F_core b r v)) =
        (1 / bR) * ∑ v ∈ hB.V0, μ v * ((∑ u ∈ V, K v u * geomPot D V F_core b r u) - geomPot D V F_core b r v) := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    have hR_eq : ∑ v ∈ hB.V0, μ v * ((1 / bR) * (∑ s ∈ Icc 1 b, geomWeight b s *
          ∑ u ∈ (Icc 1 b).biUnion (hB.extB v), K v u * fOut_v v u s) - (∑ w ∈ F_core, K v w) + 18 / bR) =
        (1 / bR) * ∑ s ∈ Icc 1 b, geomWeight b s * T_V0 s -
        (∑ v ∈ hB.V0, μ v * (∑ w ∈ F_core, K v w)) + (∑ v ∈ hB.V0, μ v) * (18 / bR) := by
      simp_rw [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul]
      congr 2; dsimp only [T_V0]
      have h1 : ∀ v ∈ hB.V0, μ v * ((1 / bR) * ∑ s ∈ Icc 1 b, geomWeight b s *
            ∑ u ∈ (Icc 1 b).biUnion (hB.extB v), K v u * fOut_v v u s) =
          ∑ s ∈ Icc 1 b, (1 / bR) * (geomWeight b s *
            (μ v * ∑ u ∈ (Icc 1 b).biUnion (hB.extB v), K v u * fOut_v v u s)) := fun v _ => by
        rw [mul_sum, mul_sum]; exact sum_congr rfl fun _ _ => by ring
      rw [sum_congr rfl h1, sum_comm, mul_sum]
      refine sum_congr rfl fun s _ => ?_
      rw [mul_sum, mul_sum]
    linarith
  -- Elementary `Φ_{V1Clean}` step on `Vmid_fan` & `Vmid_nonfan` (ZERO `T_mid`!):
  have hstep_mid_gen : ∀ S ⊆ V,
      (∀ v ∈ S, (∑ w ∈ F_core, K v w) - 10 / bR ≤ (1 / bR) * geomPot D V F_core b r v) →
      (1 / bR) * ∑ v ∈ S, μ v * ((∑ u ∈ V, K v u * geomPot D V F_core b r u) - geomPot D V F_core b r v) ≤
        (wb - 1) * (∑ v ∈ S, μ v) - (∑ v ∈ S, μ v * (∑ w ∈ F_core, K v w)) + (∑ v ∈ S, μ v) * (10 / bR) := by
    intro S hSV hPhiS
    have hpt : ∀ v ∈ S,
        (1 / bR) * (μ v * ((∑ u ∈ V, K v u * geomPot D V F_core b r u) - geomPot D V F_core b r v)) ≤
        μ v * (wb - 1) - μ v * (∑ w ∈ F_core, K v w) + μ v * (10 / bR) := fun v hv => by
      have hK_ub : ∑ u ∈ V, K v u * geomPot D V F_core b r u ≤ bR * (wb - 1) := by
        calc ∑ u ∈ V, K v u * geomPot D V F_core b r u
            ≤ ∑ u ∈ V, K v u * (bR * (wb - 1)) := sum_le_sum fun u hu =>
              mul_le_mul_of_nonneg_left (geomPot_le_bound hb1) (hKnn v (hSV hv) u hu)
          _ = (∑ u ∈ V, K v u) * (bR * (wb - 1)) := (sum_mul _ _ _).symm
          _ = bR * (wb - 1) := by rw [hKsum v (hSV hv), one_mul]
      have h1 : (1 / bR) * (∑ u ∈ V, K v u * geomPot D V F_core b r u) ≤ wb - 1 := by
        have := mul_le_mul_of_nonneg_left hK_ub (by positivity : (0 : ℝ) ≤ 1 / bR)
        have heq : (1 / bR) * (bR * (wb - 1)) = wb - 1 := by field_simp [hbpos.ne']
        linarith
      have h2 := hPhiS v hv
      have hdiff : (1 / bR) * ((∑ u ∈ V, K v u * geomPot D V F_core b r u) - geomPot D V F_core b r v) ≤
          (wb - 1) - (∑ w ∈ F_core, K v w) + 10 / bR := by linarith
      have hmul := mul_le_mul_of_nonneg_left hdiff (hnn v (hSV hv))
      linarith
    have hsum_pt := sum_le_sum hpt
    rw [← mul_sum] at hsum_pt
    simp_rw [sum_add_distrib, sum_sub_distrib, ← sum_mul] at hsum_pt
    rw [mul_comm (∑ v ∈ S, μ v) (wb - 1)] at hsum_pt
    linarith
  have hstat_Phi : ∑ v ∈ V, μ v * ((∑ u ∈ V, K v u * geomPot D V F_core b r u) - geomPot D V F_core b r v) = 0 := by
    simp_rw [mul_sub, sum_sub_distrib, mul_sum]
    rw [sum_comm]
    have h1 : ∑ u ∈ V, ∑ v ∈ V, μ v * (K v u * geomPot D V F_core b r u) = ∑ u ∈ V, μ u * geomPot D V F_core b r u := by
      refine sum_congr rfl fun u hu => ?_
      have hrew : ∑ v ∈ V, μ v * (K v u * geomPot D V F_core b r u) = (∑ v ∈ V, μ v * K v u) * geomPot D V F_core b r u := by
        rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring
      rw [hrew, hstat u hu]
    rw [h1, sub_self]
  have hstat_Fcore : p + pmf ≤ ∑ v ∈ V, μ v * (∑ w ∈ F_core, K v w) := by
    have heq : ∑ v ∈ V, μ v * (∑ w ∈ F_core, K v w) = ∑ w ∈ F_core, μ w := by
      simp_rw [mul_sum]; rw [sum_comm]
      exact sum_congr rfl fun w hw => hstat w (hFcore_sub_V hw)
    rw [heq]
    have hun : p + pmf = ∑ v ∈ F0 ∪ hB.Vmid_fan, μ v := (sum_union hdj_F0_Vmf).symm
    rw [hun]
    exact sum_le_sum_of_subset_of_nonneg (union_subset hF0_sub_Fcore hB.hVmf_sub) fun w hw _ => hnn w (hFcore_sub_V hw)
  have htail_step : ∀ S ⊆ V, (1 / bR) * ∑ v ∈ S, μ v * ((∑ u ∈ V, K v u * geomPot D V F_core b r u) - geomPot D V F_core b r v) ≤
      (wb - 1) * (∑ v ∈ S, μ v) := by
    intro S hSV
    have hpt : ∀ v ∈ S, μ v * ((∑ u ∈ V, K v u * geomPot D V F_core b r u) - geomPot D V F_core b r v) ≤
        μ v * (bR * (wb - 1)) := fun v hv => by
      refine mul_le_mul_of_nonneg_left ?_ (hnn v (hSV hv))
      have h1 : ∑ u ∈ V, K v u * geomPot D V F_core b r u ≤ bR * (wb - 1) := by
        calc ∑ u ∈ V, K v u * geomPot D V F_core b r u
            ≤ ∑ u ∈ V, K v u * (bR * (wb - 1)) := sum_le_sum fun u hu =>
              mul_le_mul_of_nonneg_left (geomPot_le_bound hb1) (hKnn v (hSV hv) u hu)
          _ = (∑ u ∈ V, K v u) * (bR * (wb - 1)) := (sum_mul _ _ _).symm
          _ = bR * (wb - 1) := by rw [hKsum v (hSV hv), one_mul]
      linarith [geomPot_nonneg (D := D) (V := V) (S := F_core) (r := r) (u := v) hb1]
    have h1 := mul_le_mul_of_nonneg_left (sum_le_sum hpt) (by positivity : (0 : ℝ) ≤ 1 / bR)
    rw [← sum_mul] at h1
    have h2 : (1 / bR) * ((∑ v ∈ S, μ v) * (bR * (wb - 1))) = (wb - 1) * (∑ v ∈ S, μ v) := by
      field_simp [hbpos.ne']
    linarith
  have htail_KFcore : ∀ S ⊆ V, ∑ v ∈ S, μ v * (∑ w ∈ F_core, K v w) ≤ ∑ v ∈ S, μ v := fun S hSV =>
    sum_le_sum fun v hv => by
      have h1 : ∑ w ∈ F_core, K v w ≤ 1 := by
        calc ∑ w ∈ F_core, K v w ≤ ∑ w ∈ V, K v w := sum_le_sum_of_subset_of_nonneg hFcore_sub_V fun w hw _ => hKnn v (hSV hv) w hw
          _ = 1 := hKsum v (hSV hv)
      nlinarith [hnn v (hSV hv)]
  have hstep_avg : p - (wb - 2) * pmf - (wb - 1) * pmn - wb * (Ehi + Ebig + EnV1) - 18 / bR ≤
      (1 / bR) * ∑ s ∈ Icc 1 b, geomWeight b s * T_V0 s := by
    have h0 : (1 / bR) * ∑ v ∈ V, μ v * ((∑ u ∈ V, K v u * geomPot D V F_core b r u) - geomPot D V F_core b r v) = 0 := by
      rw [hstat_Phi, mul_zero]
    rw [hsum_6] at h0
    have hmf := hstep_mid_gen hB.Vmid_fan hVmf_sub_V hPhi_Vmf
    have hmn := hstep_mid_gen hB.Vmid_nonfan hVmn_sub_V hPhi_Vmn
    have hhi := htail_step hB.Vhi hVhi_sub_V
    have hbg := htail_step hB.Vbig hVbig_sub_V
    have hnv := htail_step VnV1lo hVnV1_sub_V
    have hF_hi := htail_KFcore hB.Vhi hVhi_sub_V
    have hF_bg := htail_KFcore hB.Vbig hVbig_sub_V
    have hF_nv := htail_KFcore VnV1lo hVnV1_sub_V
    have hp_split := hsum_6 (fun v => μ v * ∑ w ∈ F_core, K v w)
    have hV0m_le1 : (∑ v ∈ hB.V0, μ v) + pmf + pmn ≤ 1 := by have h1 := hsum_6 μ; linarith
    have h18 : (∑ v ∈ hB.V0, μ v) * (18 / bR) + pmf * (10 / bR) + pmn * (10 / bR) ≤ 18 / bR := by
      have h1 : pmf * (10 / bR) ≤ pmf * (18 / bR) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by norm_num) hbpos.le) hpmf0
      have h2 : pmn * (10 / bR) ≤ pmn * (18 / bR) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by norm_num) hbpos.le) hpmn0
      have h3 : ((∑ v ∈ hB.V0, μ v) + pmf + pmn) * (18 / bR) ≤ 1 * (18 / bR) :=
        mul_le_mul_of_nonneg_right hV0m_le1 (div_nonneg (by norm_num) hbpos.le)
      have h3_exp : ((∑ v ∈ hB.V0, μ v) + pmf + pmn) * (18 / bR) =
          (∑ v ∈ hB.V0, μ v) * (18 / bR) + pmf * (18 / bR) + pmn * (18 / bR) := by ring
      linarith only [h1, h2, h3, h3_exp]
    rw [mul_add, mul_add, mul_add, mul_add, mul_add] at h0
    have hwb_id : (wb - 1) * pmf - pmf = (wb - 2) * pmf := by ring
    have hwb_e : (wb - 1) * Ehi + Ehi + ((wb - 1) * Ebig + Ebig) + ((wb - 1) * EnV1 + EnV1) =
        wb * (Ehi + Ebig + EnV1) := by ring
    change (1 / bR) * ∑ v ∈ hB.Vmid_fan, _ ≤ (wb - 1) * pmf - _ + pmf * (10 / bR) at hmf
    change (1 / bR) * ∑ v ∈ hB.Vmid_nonfan, _ ≤ (wb - 1) * pmn - _ + pmn * (10 / bR) at hmn
    change (1 / bR) * ∑ v ∈ hB.Vhi, _ ≤ (wb - 1) * Ehi at hhi
    change (1 / bR) * ∑ v ∈ hB.Vbig, _ ≤ (wb - 1) * Ebig at hbg
    change (1 / bR) * ∑ v ∈ VnV1lo, _ ≤ (wb - 1) * EnV1 at hnv
    change _ ≤ Ehi at hF_hi
    change _ ≤ Ebig at hF_bg
    change _ ≤ EnV1 at hF_nv
    linarith only [h0, hstep_V0, hmf, hmn, hhi, hbg, hnv, hF_hi, hF_bg, hF_nv, hp_split, hstat_Fcore, h18, hwb_id, hwb_e]
  -- Step 1e: Apply Double-Lagrange (`k₀ = 4 * b / 5 + 1, m₀ = b / 5`)!
  set k₀ : ℕ := 4 * b / 5 + 1
  set m₀ : ℕ := b / 5
  have hk0_1 : 1 ≤ k₀ := by dsimp only [k₀]; omega
  have hk0_b : k₀ ≤ b := by dsimp only [k₀]; omega
  have hm0_lt : m₀ < b := by dsimp only [m₀]; omega
  have hδexc_tot : ∑ v ∈ hB.V0, μ v * (∑ u ∈ V, K v u * δexc u) ≤ delta_exc_big + 4 / bR := by
    have h1 : ∑ v ∈ hB.V0, μ v * (∑ u ∈ V, K v u * δexc u) ≤ ∑ v ∈ V, μ v * (∑ u ∈ V, K v u * δexc u) :=
      sum_le_sum_of_subset_of_nonneg hV0_sub_V fun v hv _ =>
        mul_nonneg (hnn v hv) (sum_nonneg fun u hu => mul_nonneg (hKnn v hv u hu) (hδexc_nn u))
    have hstat_exc : ∑ v ∈ V, μ v * (∑ u ∈ V, K v u * δexc u) = ∑ u ∈ V, μ u * δexc u := by
      simp_rw [mul_sum]; rw [sum_comm]
      refine sum_congr rfl fun u hu => ?_
      have hrew : ∑ v ∈ V, μ v * (K v u * δexc u) = (∑ v ∈ V, μ v * K v u) * δexc u := by
        rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring
      rw [hrew, hstat u hu]
    have hsplit_u : ∑ u ∈ V, μ u * δexc u = delta_exc_big + ∑ u ∈ V \ hB.Vbig, μ u * δexc u := by
      conv_lhs => rw [(union_sdiff_of_subset hVbig_sub_V).symm]
      exact sum_union disjoint_sdiff
    have hlo_u : ∑ u ∈ V \ hB.Vbig, μ u * δexc u ≤ 4 / bR := by
      calc ∑ u ∈ V \ hB.Vbig, μ u * δexc u
          ≤ ∑ u ∈ V \ hB.Vbig, μ u * (4 / bR) := sum_le_sum fun u hu =>
            mul_le_mul_of_nonneg_left (hδexc_lo u hu) (hnn u (sdiff_subset hu))
        _ = (∑ u ∈ V \ hB.Vbig, μ u) * (4 / bR) := (sum_mul _ _ _).symm
        _ ≤ 1 * (4 / bR) := mul_le_mul_of_nonneg_right
            ((sum_le_sum_of_subset_of_nonneg sdiff_subset fun u hu _ => hnn u hu).trans hsum.le) (by positivity)
        _ = 4 / bR := one_mul _
    linarith
  set lam : ℝ := geomWeight b k₀
  set fac : ℝ := ((b - m₀ : ℕ) : ℝ) / bR
  have hlam_ge : (2220 / 1000 : ℝ) ≤ lam := geomWeight_k0_ge_1500 (by omega)
  have hlam_le : lam ≤ 2230 / 1000 := geomWeight_k0_le_2230 hb1
  have hlam_pos : 0 < lam := by linarith
  have hfac_ge : (4 / 5 : ℝ) ≤ fac := by
    dsimp only [fac, m₀, bR]
    rw [div_le_div_iff₀ (by norm_num) hbpos, Nat.cast_sub (by omega : b / 5 ≤ b)]
    have : ((b / 5 : ℕ) : ℝ) * 5 ≤ (b : ℝ) := by exact_mod_cast Nat.div_mul_le_self b 5
    linarith
  have hfac_le : fac ≤ 4 / 5 + 4 / (5 * 3000) := by
    dsimp only [fac, m₀, bR]
    have hnat : b - 4 ≤ 5 * (b / 5) := by omega
    have hR : ((b - 4 : ℕ) : ℝ) ≤ ((5 * (b / 5) : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_sub (by omega : 4 ≤ b)] at hR; push_cast at hR
    rw [Nat.cast_sub (by omega : b / 5 ≤ b), div_le_iff₀ hbpos]
    nlinarith only [hR, hbR3000]
  have hfac_pos : 0 < fac := by linarith
  have hT_tri_all : (1 / bR) * ∑ s ∈ Icc 1 b, T_V0 s ≤
      M_eff * (fac * delta_cap + (1 + eps) * ((m₀ : ℝ) * ((m₀ : ℝ) + 1) / (2 * bR ^ 2)) +
        delta_exc_big + 4 / bR) := by
    have htri := triangular_lagrange_upper hb1 hm0_lt.le hD_nn hD_cap hD_sum
    have h2 := mul_le_mul_of_nonneg_left htri hMeff_pos.le
    have h3 := mul_le_mul_of_nonneg_left hδexc_tot hMeff_pos.le
    linarith
  have hlag := geom_series_lagrange_upper hb1 hk0_1 hk0_b hT_nn hT_cap hT_tri_all
  -- Divide by `lam * M_eff * fac` and plug in our verified `b ≥ 3000` uniform bounds!
  set d_out_eff : ℝ := d_out + (1 / 4) * delta_exc_big + (98 / 100) * pmn + (154 / 100) * (Ehi + Ebig + EnV1)
  have hd_eff0 : 0 ≤ d_out_eff := by dsimp only [d_out_eff]; positivity
  have hd_eff_lb : q_var - (1 - 5515 / 10000) * p - (408 / 1000) * pmf - 555 / 10000 ≤ d_out_eff := by
    have htk_le : ((b - k₀ : ℕ) : ℝ) * (((b - k₀ : ℕ) : ℝ) + 1) / (2 * bR ^ 2) ≤ 3003 / (50 * 3000) := by
      have hbk : ((b - k₀ : ℕ) : ℝ) ≤ (bR - 1) / 5 := by
        have hnat : 5 * (b - k₀) ≤ b - 1 := by dsimp only [k₀]; omega
        have hR : ((5 * (b - k₀) : ℕ) : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        rw [Nat.cast_sub hb1] at hR; push_cast at hR; dsimp only [bR]; linarith
      have hnn1 : 0 ≤ ((b - k₀ : ℕ) : ℝ) := Nat.cast_nonneg _
      have hprod : ((b - k₀ : ℕ) : ℝ) * (((b - k₀ : ℕ) : ℝ) + 1) ≤ ((bR - 1) / 5) * ((bR + 4) / 5) := by
        nlinarith only [hbk, hnn1, hbR3000]
      rw [div_le_div_iff₀ (mul_pos (by norm_num) (pow_pos hbpos 2)) (by norm_num)]
      nlinarith only [hprod, hbR3000]
    have htm_le : (m₀ : ℝ) * ((m₀ : ℝ) + 1) / (2 * bR ^ 2) ≤ 3005 / (50 * 3000) := by
      have hm_le : (m₀ : ℝ) ≤ bR / 5 := by
        have hnat : 5 * m₀ ≤ b := by dsimp only [m₀]; omega
        have hR : ((5 * m₀ : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast hnat
        push_cast at hR; dsimp only [bR]; linarith
      have hprod : (m₀ : ℝ) * ((m₀ : ℝ) + 1) ≤ (bR / 5) * (bR / 5 + 1) := by
        have hmnn : 0 ≤ (m₀ : ℝ) := Nat.cast_nonneg m₀
        nlinarith only [hm_le, hmnn, hbR3000]
      rw [div_le_div_iff₀ (mul_pos (by norm_num) (pow_pos hbpos 2)) (by norm_num)]
      nlinarith only [hprod, hbR3000]
    have hden_pos : 0 < lam * M_eff * fac := mul_pos (mul_pos hlam_pos hMeff_pos) hfac_pos
    have hden_ub : lam * M_eff * fac ≤ 1 / (5515 / 10000) := by
      have h1 : lam * M_eff ≤ (2230 / 1000) * ((3001 / 3000) * (1 / (1 - 150 / 10000))) :=
        mul_le_mul hlam_le hMeff_ub hMeff_pos.le (by norm_num)
      have h2 : (lam * M_eff) * fac ≤
          ((2230 / 1000) * ((3001 / 3000) * (1 / (1 - 150 / 10000)))) * (4 / 5 + 4 / (5 * 3000)) :=
        mul_le_mul h1 hfac_le hfac_pos.le (by norm_num)
      linarith [show ((2230 / 1000 : ℝ) * ((3001 / 3000) * (1 / (1 - 150 / 10000)))) *
        (4 / 5 + 4 / (5 * 3000)) ≤ 1 / (5515 / 10000) by norm_num]
    have hden_lb : (2220 / 1000) * (4 / 5) ≤ lam * M_eff * fac := by
      have h1 : (2220 / 1000 : ℝ) ≤ lam * M_eff := by nlinarith only [hlam_ge, hMeff_ge1]
      nlinarith only [h1, hfac_ge]
    have hcap_exc : delta_cap + (1 / fac) * delta_exc_big ≤ delta_core + (1 / 4) * delta_exc_big := by
      have hcap_le_core : delta_cap + delta_exc_big ≤ delta_core := by
        have h1 : delta_core = delta_cap + ∑ v ∈ V, μ v * δexc v := by
          dsimp only [delta_core, delta_cap, δexc]; simp_rw [mul_sub, sum_sub_distrib]; ring
        have h2 : delta_exc_big ≤ ∑ v ∈ V, μ v * δexc v :=
          sum_le_sum_of_subset_of_nonneg hVbig_sub_V fun v hv _ => mul_nonneg (hnn v hv) (hδexc_nn v)
        linarith
      have h1fac : 1 / fac ≤ 5 / 4 := by rw [div_le_div_iff₀ hfac_pos (by norm_num)]; linarith
      have : (1 / fac - 1) * delta_exc_big ≤ (1 / 4) * delta_exc_big :=
        mul_le_mul_of_nonneg_right (by linarith) hδ_exc_big0
      linarith
    have hCmf : wb - 2 ≤ (408 / 1000) * (lam * M_eff * fac) := by linarith only [hwb_le, hden_lb]
    have hCmn : wb - 1 ≤ (98 / 100) * (lam * M_eff * fac) := by linarith only [hwb_le, hden_lb]
    have hCE2 : wb ≤ (154 / 100) * (lam * M_eff * fac) := by linarith only [hwb_le, hden_lb]
    have h18_term : 18 / bR ≤ 18 / 3000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hbR3000
    have h4_term : 4 / bR ≤ 4 / 3000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hbR3000
    have h12b_term : 1 / (2 * bR) ≤ 1 / 6000 := div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    have hal_p : (5515 / 10000) * (lam * M_eff * fac) * p ≤ p := by
      have h1 : (5515 / 10000 : ℝ) * (lam * M_eff * fac) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hden_ub (by norm_num : (0 : ℝ) ≤ 5515 / 10000)
        linarith [show (5515 / 10000 : ℝ) * (1 / (5515 / 10000)) = 1 by norm_num]
      nlinarith only [h1, hp0]
    have hbe_bound : 18 / bR + lam * M_eff * ((1 + eps) * ((m₀ : ℝ) * ((m₀ : ℝ) + 1) / (2 * bR ^ 2)) + 4 / bR) +
        (1 + eps) * lam * (((b - k₀ : ℕ) : ℝ) * (((b - k₀ : ℕ) : ℝ) + 1) / (2 * bR ^ 2)) +
        (lam * M_eff * fac) * (1 / (2 * bR)) ≤ (555 / 10000) * (lam * M_eff * fac) := by
      have h1 : (1 + eps) * ((m₀ : ℝ) * ((m₀ : ℝ) + 1) / (2 * bR ^ 2)) ≤ (3001 / 3000) * (3005 / (50 * 3000)) :=
        mul_le_mul (by linarith) htm_le (by positivity) (by norm_num)
      have h2 : (1 + eps) * (((b - k₀ : ℕ) : ℝ) * (((b - k₀ : ℕ) : ℝ) + 1) / (2 * bR ^ 2)) ≤
          (3001 / 3000) * (3003 / (50 * 3000)) :=
        mul_le_mul (by linarith) htk_le (by positivity) (by norm_num)
      have hA : 18 / bR + (1 + eps) * lam * (((b - k₀ : ℕ) : ℝ) * (((b - k₀ : ℕ) : ℝ) + 1) / (2 * bR ^ 2)) ≤
          (18 / 3000 + (2230 / 1000) * ((3001 / 3000) * (3003 / (50 * 3000)))) := by
        have hm2 : (1 + eps) * lam * (((b - k₀ : ℕ) : ℝ) * (((b - k₀ : ℕ) : ℝ) + 1) / (2 * bR ^ 2)) ≤
            (2230 / 1000) * ((3001 / 3000) * (3003 / (50 * 3000))) := by
          have := mul_le_mul hlam_le h2 (by positivity) (by norm_num)
          linarith [show (1 + eps) * lam * (((b - k₀ : ℕ) : ℝ) * (((b - k₀ : ℕ) : ℝ) + 1) / (2 * bR ^ 2)) =
            lam * ((1 + eps) * (((b - k₀ : ℕ) : ℝ) * (((b - k₀ : ℕ) : ℝ) + 1) / (2 * bR ^ 2))) by ring]
        linarith
      have hB : lam * M_eff * ((1 + eps) * ((m₀ : ℝ) * ((m₀ : ℝ) + 1) / (2 * bR ^ 2)) + 4 / bR) ≤
          (lam * M_eff * fac) * (((3001 / 3000) * (3005 / (50 * 3000)) + 4 / 3000) / (4 / 5)) := by
        have hsum1 : (1 + eps) * ((m₀ : ℝ) * ((m₀ : ℝ) + 1) / (2 * bR ^ 2)) + 4 / bR ≤
            (3001 / 3000) * (3005 / (50 * 3000)) + 4 / 3000 := by linarith
        have hfac1 : (1 : ℝ) ≤ fac / (4 / 5) := by rw [one_le_div (by norm_num)]; exact hfac_ge
        have hprod := mul_le_mul_of_nonneg_left hsum1 (by positivity : 0 ≤ lam * M_eff)
        have hmul_fac := mul_le_mul_of_nonneg_right hfac1
          (by positivity : 0 ≤ lam * M_eff * ((3001 / 3000) * (3005 / (50 * 3000)) + 4 / 3000))
        linarith [show (fac / (4 / 5)) * (lam * M_eff * ((3001 / 3000) * (3005 / (50 * 3000)) + 4 / 3000)) =
          (lam * M_eff * fac) * (((3001 / 3000) * (3005 / (50 * 3000)) + 4 / 3000) / (4 / 5)) by ring]
      have hnum_tot : ((18 / 3000 : ℝ) + (2230 / 1000) * ((3001 / 3000) * (3003 / (50 * 3000)))) /
            ((2220 / 1000) * (4 / 5)) +
            ((3001 / 3000) * (3005 / (50 * 3000)) + 4 / 3000) / (4 / 5) + 1 / 6000 ≤ 555 / 10000 := by norm_num
      have hA_sc : (18 / 3000 + (2230 / 1000) * ((3001 / 3000) * (3003 / (50 * 3000)))) ≤
          (lam * M_eff * fac) * ((18 / 3000 + (2230 / 1000) * ((3001 / 3000) * (3003 / (50 * 3000)))) /
            ((2220 / 1000) * (4 / 5))) := by
        have := mul_le_mul_of_nonneg_right hden_lb (by norm_num : (0 : ℝ) ≤
          (18 / 3000 + (2230 / 1000) * ((3001 / 3000) * (3003 / (50 * 3000)))) / ((2220 / 1000) * (4 / 5)))
        linarith [show ((2220 / 1000 : ℝ) * (4 / 5)) * ((18 / 3000 +
            (2230 / 1000) * ((3001 / 3000) * (3003 / (50 * 3000)))) / ((2220 / 1000) * (4 / 5))) =
            18 / 3000 + (2230 / 1000) * ((3001 / 3000) * (3003 / (50 * 3000))) by norm_num]
      have hC : (lam * M_eff * fac) * (1 / (2 * bR)) ≤ (lam * M_eff * fac) * (1 / 6000) :=
        mul_le_mul_of_nonneg_left h12b_term hden_pos.le
      have hnum_sc := mul_le_mul_of_nonneg_left hnum_tot hden_pos.le
      have hnum_exp : (lam * M_eff * fac) * (((18 / 3000 + (2230 / 1000) * ((3001 / 3000) * (3003 / (50 * 3000)))) /
            ((2220 / 1000) * (4 / 5)) +
            ((3001 / 3000) * (3005 / (50 * 3000)) + 4 / 3000) / (4 / 5) + 1 / 6000)) =
          (lam * M_eff * fac) * ((18 / 3000 + (2230 / 1000) * ((3001 / 3000) * (3003 / (50 * 3000)))) /
            ((2220 / 1000) * (4 / 5))) +
          (lam * M_eff * fac) * (((3001 / 3000) * (3005 / (50 * 3000)) + 4 / 3000) / (4 / 5)) +
          (lam * M_eff * fac) * (1 / 6000) := by ring
      linarith only [hA, hB, hA_sc, hC, hnum_sc, hnum_exp]
    have hmul_main : (lam * M_eff * fac) * ((5515 / 10000) * p - (408 / 1000) * pmf - 555 / 10000) ≤
        (lam * M_eff * fac) * (delta_core - 1 / (2 * bR) + (1 / 4) * delta_exc_big +
          (98 / 100) * pmn + (154 / 100) * (Ehi + Ebig + EnV1)) := by
      have h1 : lam * M_eff * delta_exc_big = (lam * M_eff * fac) * ((1 / fac) * delta_exc_big) := by
        field_simp [hfac_pos.ne']
      have h2 := mul_le_mul_of_nonneg_left hcap_exc hden_pos.le
      have h3 := mul_le_mul_of_nonneg_right hCmf hpmf0
      have h4 := mul_le_mul_of_nonneg_right hCmn hpmn0
      have h5 := mul_le_mul_of_nonneg_right hCE2 (add_nonneg (add_nonneg hEhi0 hEbig0) hEnV10)
      have hlag_exp : lam * (M_eff * (fac * delta_cap + (1 + eps) * ((m₀ : ℝ) * ((m₀ : ℝ) + 1) / (2 * bR ^ 2)) +
            delta_exc_big + 4 / bR)) =
          (lam * M_eff * fac) * delta_cap +
          lam * M_eff * ((1 + eps) * ((m₀ : ℝ) * ((m₀ : ℝ) + 1) / (2 * bR ^ 2)) + 4 / bR) +
          lam * M_eff * delta_exc_big := by ring
      have h2L : (lam * M_eff * fac) * (delta_cap + (1 / fac) * delta_exc_big) =
          (lam * M_eff * fac) * delta_cap + (lam * M_eff * fac) * ((1 / fac) * delta_exc_big) := by ring
      have hlhs_exp : (lam * M_eff * fac) * ((5515 / 10000) * p - (408 / 1000) * pmf - 555 / 10000) =
          (5515 / 10000) * (lam * M_eff * fac) * p - ((408 / 1000) * (lam * M_eff * fac)) * pmf -
          (555 / 10000) * (lam * M_eff * fac) := by ring
      have hrhs_exp : (lam * M_eff * fac) * (delta_core - 1 / (2 * bR) + (1 / 4) * delta_exc_big +
            (98 / 100) * pmn + (154 / 100) * (Ehi + Ebig + EnV1)) =
          (lam * M_eff * fac) * (delta_core + (1 / 4) * delta_exc_big) - (lam * M_eff * fac) * (1 / (2 * bR)) +
          ((98 / 100) * (lam * M_eff * fac)) * pmn + ((154 / 100) * (lam * M_eff * fac)) * (Ehi + Ebig + EnV1) := by ring
      linarith only [hstep_avg, hlag, hlag_exp, hal_p, hbe_bound, h1, h2, h2L, h3, h4, h5, hlhs_exp, hrhs_exp]
    have hdiv_main := le_of_mul_le_mul_left hmul_main hden_pos
    dsimp only [d_out_eff]; linarith
  -- ===== STEP 2: THEOREM 4 (`(M_F, M_V)` ELIMINATION VIA `F_full` STATIONARITY) + 6-BUCKET ABSORPTION =====
  set M_F : ℝ := ∑ v ∈ F0, μ v * hB.u v
  set M_V : ℝ := ∑ v ∈ V_nonfan, μ v * hB.u v
  -- Exact `F_full` stationary cut-flow (ZERO `pmf` leakage!):
  have hScut_le_x : S_cut ≤ ∑ v ∈ V \ F_full D V q, μ v * (∑ w ∈ F_full D V q, K v w) := by
    have h1 : S_cut ≤ ∑ v ∈ F_full D V q, μ v * (∑ w ∈ V \ F_full D V q, K v w) :=
      sum_le_sum_of_subset_of_nonneg hF0_sub_Ffull fun v hv _ =>
        mul_nonneg (hnn v (F_full_subset D V q hv))
          (sum_nonneg fun w hw => hKnn v (F_full_subset D V q hv) w (sdiff_subset hw))
    have hstat_Ff : ∑ v ∈ V, μ v * (∑ w ∈ F_full D V q, K v w) = ∑ w ∈ F_full D V q, μ w := by
      simp_rw [mul_sum]; rw [sum_comm]
      exact sum_congr rfl fun w hw => hstat w (F_full_subset D V q hw)
    have hcut_eq : ∑ v ∈ F_full D V q, μ v * (∑ w ∈ V \ F_full D V q, K v w) =
        ∑ v ∈ V \ F_full D V q, μ v * (∑ w ∈ F_full D V q, K v w) := by
      have hL : ∑ v ∈ F_full D V q, μ v * (∑ w ∈ V \ F_full D V q, K v w) =
          (∑ v ∈ F_full D V q, μ v) - ∑ v ∈ F_full D V q, μ v * (∑ w ∈ F_full D V q, K v w) := by
        have hpt : ∀ v ∈ F_full D V q, μ v * (∑ w ∈ V \ F_full D V q, K v w) =
            μ v - μ v * (∑ w ∈ F_full D V q, K v w) := fun v hv => by
          have hK1 := hKsum v (F_full_subset D V q hv)
          have hsp : ∑ w ∈ V, K v w = (∑ w ∈ F_full D V q, K v w) + (∑ w ∈ V \ F_full D V q, K v w) := by
            conv_lhs => rw [(union_sdiff_of_subset (F_full_subset D V q)).symm]; exact sum_union disjoint_sdiff
          have hB : ∑ w ∈ V \ F_full D V q, K v w = 1 - ∑ w ∈ F_full D V q, K v w := by linarith only [hK1, hsp]
          rw [hB, mul_sub, mul_one]
        rw [sum_congr rfl hpt, sum_sub_distrib]
      have hR : ∑ v ∈ V \ F_full D V q, μ v * (∑ w ∈ F_full D V q, K v w) =
          (∑ v ∈ F_full D V q, μ v) - ∑ v ∈ F_full D V q, μ v * (∑ w ∈ F_full D V q, K v w) := by
        have htot : ∑ v ∈ V, μ v * (∑ w ∈ F_full D V q, K v w) =
            (∑ v ∈ F_full D V q, μ v * (∑ w ∈ F_full D V q, K v w)) +
            (∑ v ∈ V \ F_full D V q, μ v * (∑ w ∈ F_full D V q, K v w)) := by
          linarith [Finset.sum_sdiff (f := fun v => μ v * ∑ w ∈ F_full D V q, K v w) (F_full_subset D V q)]
        linarith only [hstat_Ff, htot]
      linarith
    linarith
  have hmu_sdiff_Ffull : ∑ v ∈ V \ F_full D V q, μ v ≤ 1 - p - pmf := by
    have h1 : ∑ v ∈ V, μ v = (∑ v ∈ F_full D V q, μ v) + ∑ v ∈ V \ F_full D V q, μ v := by
      conv_lhs => rw [(union_sdiff_of_subset (F_full_subset D V q)).symm]; exact sum_union disjoint_sdiff
    have h2 : p + pmf ≤ ∑ v ∈ F_full D V q, μ v := by
      have hun : p + pmf = ∑ v ∈ F0 ∪ hB.Vmid_fan, μ v := (sum_union hdj_F0_Vmf).symm
      rw [hun]
      exact sum_le_sum_of_subset_of_nonneg (union_subset hF0_sub_Ffull (hB.hVmf_sub.trans hFcore_sub_Ffull))
        fun v hv _ => hnn v (F_full_subset D V q hv)
    linarith
  have hMF_le_Scut : M_F ≤ S_cut + 4 / bR := by
    calc M_F ≤ ∑ v ∈ F0, μ v * ((∑ w ∈ V \ F_full D V q, K v w) + 4 / bR) :=
          sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hu_F0_cut v hv) (hnn v (hF0_sub_V hv))
      _ = S_cut + p * (4 / bR) := by simp_rw [mul_add, sum_add_distrib, ← sum_mul]; rfl
      _ ≤ S_cut + 4 / bR := by
          have h1 := mul_le_mul_of_nonneg_right hp1 (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) hbpos.le)
          linarith only [h1]
  have hMV_le_1mx : M_V ≤ (1 - p - pmf) - S_cut + 8 / bR := by
    have h1 : M_V ≤ ∑ v ∈ V_nonfan, μ v * ((1 - ∑ w ∈ F_full D V q, K v w) + 8 / bR) :=
      sum_le_sum fun v hv => mul_le_mul_of_nonneg_left
        (by linarith [hu_Vnf v hv, min_le_right (∑ w ∈ F_full D V q, K v w) (1 - ∑ w ∈ F_full D V q, K v w)])
        (hnn v (sdiff_subset (hVnf_sub_sdiff_Ffull hv)))
    have h2 : ∑ v ∈ V_nonfan, μ v * (1 - ∑ w ∈ F_full D V q, K v w) ≤
        ∑ v ∈ V \ F_full D V q, μ v * (1 - ∑ w ∈ F_full D V q, K v w) :=
      sum_le_sum_of_subset_of_nonneg hVnf_sub_sdiff_Ffull fun v hv _ =>
        mul_nonneg (hnn v (sdiff_subset hv)) (by
          have hle1 : ∑ w ∈ F_full D V q, K v w ≤ 1 :=
            (sum_le_sum_of_subset_of_nonneg (F_full_subset D V q) fun w hw _ => hKnn v (sdiff_subset hv) w hw).trans
              (hKsum v (sdiff_subset hv)).le
          linarith)
    have h3 : ∑ v ∈ V \ F_full D V q, μ v * (1 - ∑ w ∈ F_full D V q, K v w) =
        (∑ v ∈ V \ F_full D V q, μ v) - ∑ v ∈ V \ F_full D V q, μ v * (∑ w ∈ F_full D V q, K v w) := by
      simp_rw [mul_sub, mul_one, sum_sub_distrib]
    have h4 : ∑ v ∈ V_nonfan, μ v * (8 / bR) ≤ 8 / bR := by
      rw [← sum_mul]
      have hle1 : ∑ v ∈ V_nonfan, μ v ≤ 1 :=
        (sum_le_sum_of_subset_of_nonneg (hVnf_sub_sdiff_Ffull.trans sdiff_subset) fun v hv _ => hnn v hv).trans hsum.le
      have hmul := mul_le_mul_of_nonneg_right hle1 (div_nonneg (by norm_num : (0 : ℝ) ≤ 8) hbpos.le)
      linarith only [hmul]
    simp_rw [mul_add, sum_add_distrib] at h1
    linarith
  have hMV_half : M_V ≤ (1 - p - pmf) / 2 + 8 / bR := by
    have h1 : M_V ≤ ∑ v ∈ V_nonfan, μ v * ((1 / 2 : ℝ) + 8 / bR) := sum_le_sum fun v hv => by
      have hm : min (∑ w ∈ F_full D V q, K v w) (1 - ∑ w ∈ F_full D V q, K v w) ≤ 1 / 2 := by
        linarith [min_le_left (∑ w ∈ F_full D V q, K v w) (1 - ∑ w ∈ F_full D V q, K v w),
          min_le_right (∑ w ∈ F_full D V q, K v w) (1 - ∑ w ∈ F_full D V q, K v w)]
      exact mul_le_mul_of_nonneg_left ((hu_Vnf v hv).trans (by linarith)) (hnn v (sdiff_subset (hVnf_sub_sdiff_Ffull hv)))
    rw [← sum_mul] at h1
    have hsub : ∑ v ∈ V_nonfan, μ v ≤ 1 - p - pmf :=
      (sum_le_sum_of_subset_of_nonneg hVnf_sub_sdiff_Ffull fun v hv _ => hnn v (sdiff_subset hv)).trans hmu_sdiff_Ffull
    have h1p_le1 : 1 - p - pmf ≤ 1 := by linarith only [hp0, hpmf0]
    have hprod1 := mul_le_mul_of_nonneg_right hsub (add_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (div_nonneg (by norm_num : (0 : ℝ) ≤ 8) hbpos.le))
    have hprod2 := mul_le_mul_of_nonneg_right h1p_le1 (div_nonneg (by norm_num : (0 : ℝ) ≤ 8) hbpos.le)
    have hexp : (1 - p - pmf) * (1 / 2 + 8 / bR) = (1 - p - pmf) / 2 + (1 - p - pmf) * (8 / bR) := by ring
    linarith only [h1, hprod1, hprod2, hexp]
  -- Apply Theorem 4(3) (`net_run_end_elim`) with `p' = p + pmf`, `ρ = 13 / bR`, `err_s = 10 / bR + (1/2)*(Ehi + Ebig + EnV1)`, `err_m = 12 / bR`!
  have hE3_eq : ∑ v ∈ hB.Vhi ∪ hB.Vbig ∪ VnV1lo, μ v = Ehi + Ebig + EnV1 := by
    have hdj1 : Disjoint hB.Vhi hB.Vbig := hB.hpart_disj.2.2.2
    have hdj2 : Disjoint (hB.Vhi ∪ hB.Vbig) VnV1lo := disjoint_union_left.mpr ⟨hdj_Vhi_VnV1, hdj_Vbig_VnV1⟩
    rw [sum_union hdj2, sum_union hdj1]
  rw [hE3_eq] at hrank
  have h4_8_12 : 4 / bR + 8 / bR = 12 / bR := by ring
  have h8_le_12 : 8 / bR ≤ 12 / bR := div_le_div_of_nonneg_right (by norm_num) hbpos.le
  obtain ⟨hb4_pen, hb5_pen⟩ := net_run_end_elim (p := p + pmf) (q_var := q_var) (M_F := M_F) (M_V := M_V)
    (S_cut := S_cut) (ρ := 13 / bR) (err_s := 10 / bR + (1 / 2) * (Ehi + Ebig + EnV1)) (err_m := 12 / bR)
    (div_nonneg (by norm_num) hbpos.le) (by linarith only [hrank.1])
    (by linarith only [hMV_le_1mx, h8_le_12]) (by linarith only [hMV_half, h8_le_12])
    (by linarith only [hMF_le_Scut, hMV_le_1mx, h4_8_12])
  -- Assemble the global lower bound on `L_avg := ∑ v ∈ V, μ v * L v` across all 6 buckets!
  set L_avg : ℝ := ∑ v ∈ V, μ v * L v
  have hL_core : 2 * d_out_eff - 2 * q_var + GQuarter q_var -
      ((1 / 4 + 13 / bR) * M_F + (1 / 4) * (1 - p - pmf) + (5 / 8 + 13 / bR) * M_V) -
      (1 / 16 + 25 / 1000) * pmf + (3 / 16) * (Ehi + Ebig + EnV1) -
      (28 / bR + (626 / 100) * (111 / (10 * bR))) ≤ L_avg := by
    have hF0_sum : -2 * q_var + (∑ v ∈ F0, μ v * gQuarter (∑ w ∈ V \ F_full D V q, K v w)) -
        (1 / 4 + 13 / bR) * M_F - p * (10 / bR) ≤ ∑ v ∈ F0, μ v * L v := by
      have h1 := sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hL_F0 v hv) (hnn v (hF0_sub_V hv))
      have hrew : ∑ v ∈ F0, μ v * (-2 * yF v + gQuarter (∑ w ∈ V \ F_full D V q, K v w) -
            (1 / 4 + 13 / bR) * hB.u v - 10 / bR) =
          -2 * q_var + (∑ v ∈ F0, μ v * gQuarter (∑ w ∈ V \ F_full D V q, K v w)) -
          (1 / 4 + 13 / bR) * M_F - p * (10 / bR) := by
        simp_rw [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, ← sum_mul]
        have : ∑ v ∈ F0, μ v * (-2 * yF v) = -2 * q_var := by
          dsimp only [q_var]; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
        have : ∑ v ∈ F0, μ v * ((1 / 4 + 13 / bR) * hB.u v) = (1 / 4 + 13 / bR) * M_F := by
          dsimp only [M_F]; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
        linarith
      linarith
    have hMV_split : M_V = (∑ v ∈ hB.V0 \ F0, μ v * hB.u v) + (∑ v ∈ hB.Vmid_nonfan, μ v * hB.u v) :=
      sum_union hdj_V0n_Vmn
    have hV0n_sum : 2 * (∑ v ∈ hB.V0 \ F0, μ v * δfull v) - (1 / 4) * (∑ v ∈ hB.V0 \ F0, μ v) -
        (5 / 8 + 13 / bR) * (∑ v ∈ hB.V0 \ F0, μ v * hB.u v) - (∑ v ∈ hB.V0 \ F0, μ v) * (5 / bR) ≤
        ∑ v ∈ hB.V0 \ F0, μ v * L v := by
      have h1 := sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hL_V0n v hv) (hnn v (hV0_sub_V (sdiff_subset hv)))
      have hrew : ∑ v ∈ hB.V0 \ F0, μ v * (2 * δfull v - 1 / 4 - (5 / 8 + 13 / bR) * hB.u v - 5 / bR) =
          2 * (∑ v ∈ hB.V0 \ F0, μ v * δfull v) - (1 / 4) * (∑ v ∈ hB.V0 \ F0, μ v) -
          (5 / 8 + 13 / bR) * (∑ v ∈ hB.V0 \ F0, μ v * hB.u v) - (∑ v ∈ hB.V0 \ F0, μ v) * (5 / bR) := by
        simp_rw [mul_sub, sum_sub_distrib, ← sum_mul]
        have : ∑ v ∈ hB.V0 \ F0, μ v * (2 * δfull v) = 2 * ∑ v ∈ hB.V0 \ F0, μ v * δfull v := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
        have : ∑ v ∈ hB.V0 \ F0, μ v * ((5 / 8 + 13 / bR) * hB.u v) =
            (5 / 8 + 13 / bR) * ∑ v ∈ hB.V0 \ F0, μ v * hB.u v := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
        linarith
      linarith
    have hVmn_sum : 2 * (∑ v ∈ hB.Vmid_nonfan, μ v * δfull v) + (7 / 4) * pmn -
        (5 / 8 + 13 / bR) * (∑ v ∈ hB.Vmid_nonfan, μ v * hB.u v) - pmn * (75 / bR) ≤
        ∑ v ∈ hB.Vmid_nonfan, μ v * L v := by
      have h1 := sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hL_Vmn v hv) (hnn v (hVmn_sub_V hv))
      have hrew : ∑ v ∈ hB.Vmid_nonfan, μ v * (2 * δfull v + 7 / 4 - (5 / 8 + 13 / bR) * hB.u v - 75 / bR) =
          2 * (∑ v ∈ hB.Vmid_nonfan, μ v * δfull v) + (7 / 4) * pmn -
          (5 / 8 + 13 / bR) * (∑ v ∈ hB.Vmid_nonfan, μ v * hB.u v) - pmn * (75 / bR) := by
        simp_rw [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, ← sum_mul]
        have : ∑ v ∈ hB.Vmid_nonfan, μ v * (2 * δfull v) = 2 * ∑ v ∈ hB.Vmid_nonfan, μ v * δfull v := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
        have : ∑ v ∈ hB.Vmid_nonfan, μ v * ((5 / 8 + 13 / bR) * hB.u v) =
            (5 / 8 + 13 / bR) * ∑ v ∈ hB.Vmid_nonfan, μ v * hB.u v := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
        linarith
      linarith
    have hVmf_sum : 2 * (∑ v ∈ hB.Vmid_fan, μ v * δfull v) - (1 / 16 + 25 / 1000) * pmf ≤
        ∑ v ∈ hB.Vmid_fan, μ v * L v := by
      have h75 : 75 / bR ≤ 25 / 1000 := by rw [div_le_div_iff₀ hbpos (by norm_num)]; linarith
      have h1 := sum_le_sum fun v hv => mul_le_mul_of_nonneg_left
        ((show 2 * δfull v - 1 / 16 - 25 / 1000 ≤ 2 * δfull v - 1 / 16 - 75 / bR by linarith).trans (hL_Vmf v hv))
        (hnn v (hVmf_sub_V hv))
      have hrew : ∑ v ∈ hB.Vmid_fan, μ v * (2 * δfull v - 1 / 16 - 25 / 1000) =
          2 * (∑ v ∈ hB.Vmid_fan, μ v * δfull v) - (1 / 16 + 25 / 1000) * pmf := by
        simp_rw [mul_sub, sum_sub_distrib, ← sum_mul]
        have : ∑ v ∈ hB.Vmid_fan, μ v * (2 * δfull v) = 2 * ∑ v ∈ hB.Vmid_fan, μ v * δfull v := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
        linarith
      linarith
    have hVhi_sum : 2 * (∑ v ∈ hB.Vhi, μ v * δfull v) + (4 - 12 / rR) * Ehi ≤ ∑ v ∈ hB.Vhi, μ v * L v := by
      have h1 := sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hL_Vhi v hv) (hnn v (hVhi_sub_V hv))
      have hrew : ∑ v ∈ hB.Vhi, μ v * (2 * δfull v + (4 - 12 / rR)) =
          2 * (∑ v ∈ hB.Vhi, μ v * δfull v) + (4 - 12 / rR) * Ehi := by
        simp_rw [mul_add, sum_add_distrib, ← sum_mul]
        have : ∑ v ∈ hB.Vhi, μ v * (2 * δfull v) = 2 * ∑ v ∈ hB.Vhi, μ v * δfull v := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
        linarith
      linarith
    have hVbig_sum : 2 * (∑ v ∈ hB.Vbig, μ v * δfull v) + (1 / 2) * delta_exc_big +
        (11 - 130 / bR) * Ebig ≤ ∑ v ∈ hB.Vbig, μ v * L v := by
      have h1 := sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hL_Vbig v hv) (hnn v (hVbig_sub_V hv))
      have hrew : ∑ v ∈ hB.Vbig, μ v * (2 * δfull v + (1 / 2) * δexc v + (11 - 130 / bR)) =
          2 * (∑ v ∈ hB.Vbig, μ v * δfull v) + (1 / 2) * delta_exc_big + (11 - 130 / bR) * Ebig := by
        simp_rw [mul_add, sum_add_distrib, ← sum_mul]
        have : ∑ v ∈ hB.Vbig, μ v * (2 * δfull v) = 2 * ∑ v ∈ hB.Vbig, μ v * δfull v := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
        have : ∑ v ∈ hB.Vbig, μ v * ((1 / 2) * δexc v) = (1 / 2) * delta_exc_big := by
          dsimp only [delta_exc_big]; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
        linarith
      linarith
    have hVnV1_sum : 2 * (∑ v ∈ VnV1lo, μ v * δfull v) - (3 + 8 / bR) * EnV1 ≤ ∑ v ∈ VnV1lo, μ v * L v := by
      have h1 := sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hL_VnV1 v hv) (hnn v (hVnV1_sub_V hv))
      have hrew : ∑ v ∈ VnV1lo, μ v * (2 * δfull v - 3 - 8 / bR) =
          2 * (∑ v ∈ VnV1lo, μ v * δfull v) - (3 + 8 / bR) * EnV1 := by
        simp_rw [mul_sub, sum_sub_distrib, ← sum_mul]
        have : ∑ v ∈ VnV1lo, μ v * (2 * δfull v) = 2 * ∑ v ∈ VnV1lo, μ v * δfull v := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
        linarith
      linarith
    -- Combine all 6 buckets and absorb `pmn`, `Ehi`, `Ebig`, `EnV1`!
    have hL_sum_all := hsum_6 (fun v => μ v * L v)
    rw [hV0_split (fun v => μ v * L v)] at hL_sum_all
    have hdout_split := hVsdiff_F0 (fun v => μ v * δfull v)
    have h1p_split := hsum_6 μ
    rw [hV0_split μ, hsum] at h1p_split
    have h12r : 12 / rR ≤ 1 / 100 := by rw [div_le_div_iff₀ hrpos (by norm_num), hrR_eq]; linarith
    have h130b : 130 / bR ≤ 5 / 100 := by rw [div_le_div_iff₀ hbpos (by norm_num)]; linarith
    have h75b : 75 / bR ≤ 3 / 100 := by rw [div_le_div_iff₀ hbpos (by norm_num)]; linarith
    have h8b : 8 / bR ≤ 1 / 100 := by rw [div_le_div_iff₀ hbpos (by norm_num)]; linarith
    have hpmn_absorb : (196 / 100) * pmn + pmn * (75 / bR) ≤ 2 * pmn := by
      have := mul_le_mul_of_nonneg_left h75b hpmn0
      linarith only [this, hpmn0]
    have hpen_absorb :
        (308 / 100 + 11 / 48 + 3 / 16) * (Ehi + Ebig + EnV1) + (3 + 8 / bR) * EnV1 ≤
        (4 - 12 / rR + 1 / 4) * Ehi + (11 - 130 / bR + 1 / 4) * Ebig + (1 / 4) * EnV1 +
        (626 / 100) * (111 / (10 * bR)) := by
      have hEnV1_c : (308 / 100 + 11 / 48 + 3 / 16 + 3 + 8 / bR - 1 / 4) * EnV1 ≤
          (626 / 100) * (111 / (10 * bR) + Ebig) := by
        have hc : (308 / 100 + 11 / 48 + 3 / 16 + 3 + 8 / bR - 1 / 4 : ℝ) ≤ 626 / 100 := by linarith only [h8b]
        have h1 := mul_le_mul_of_nonneg_right hc hEnV10
        have h2 := mul_le_mul_of_nonneg_left hmu_VnV1 (by norm_num : (0 : ℝ) ≤ 626 / 100)
        linarith only [h1, h2]
      have hEhi_c : (308 / 100 + 11 / 48 + 3 / 16) * Ehi ≤ (4 - 12 / rR + 1 / 4) * Ehi :=
        mul_le_mul_of_nonneg_right (by linarith only [h12r]) hEhi0
      have hEbig_c : (308 / 100 + 11 / 48 + 3 / 16 + 626 / 100) * Ebig ≤ (11 - 130 / bR + 1 / 4) * Ebig :=
        mul_le_mul_of_nonneg_right (by linarith only [h130b]) hEbig0
      linarith only [hEnV1_c, hEhi_c, hEbig_c]
    have herr_V0 : (∑ v ∈ hB.V0 \ F0, μ v) * (5 / bR) + p * (10 / bR) ≤ 10 / bR := by
      have hV0_sum_le1 : p + (∑ v ∈ hB.V0 \ F0, μ v) ≤ 1 := by
        rw [← hV0_split μ]; exact (sum_le_sum_of_subset_of_nonneg hV0_sub_V fun v hv _ => hnn v hv).trans hsum.le
      have hV0n_nn : 0 ≤ ∑ v ∈ hB.V0 \ F0, μ v := sum_nonneg fun v hv => hnn v (hV0_sub_V (sdiff_subset hv))
      have h510 : (∑ v ∈ hB.V0 \ F0, μ v) * (5 / bR) ≤ (∑ v ∈ hB.V0 \ F0, μ v) * (10 / bR) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by norm_num) hbpos.le) hV0n_nn
      have hmul := mul_le_mul_of_nonneg_right hV0_sum_le1 (div_nonneg (by norm_num : (0 : ℝ) ≤ 10) hbpos.le)
      linarith only [h510, hmul]
    have hdeff_id : 2 * d_out_eff = 2 * d_out + (1 / 2) * delta_exc_big + (196 / 100) * pmn +
        (308 / 100) * (Ehi + Ebig + EnV1) := by
      dsimp only [d_out_eff]; ring
    have hMV_sc : (5 / 8 + 13 / bR) * M_V =
        (5 / 8 + 13 / bR) * (∑ v ∈ hB.V0 \ F0, μ v * hB.u v) +
        (5 / 8 + 13 / bR) * (∑ v ∈ hB.Vmid_nonfan, μ v * hB.u v) := by rw [hMV_split, mul_add]
    have h1p_q : (1 / 4 : ℝ) * (1 - p - pmf) =
        (1 / 4) * (∑ v ∈ hB.V0 \ F0, μ v) + (1 / 4) * pmn + (1 / 4) * Ehi + (1 / 4) * Ebig + (1 / 4) * EnV1 := by
      change (1 : ℝ) = p + (∑ v ∈ hB.V0 \ F0, μ v) + pmf + pmn + Ehi + Ebig + EnV1 at h1p_split
      linarith only [h1p_split]
    have hdout_2 : 2 * d_out =
        2 * (∑ v ∈ hB.V0 \ F0, μ v * δfull v) + 2 * (∑ v ∈ hB.Vmid_fan, μ v * δfull v) +
        2 * (∑ v ∈ hB.Vmid_nonfan, μ v * δfull v) + 2 * (∑ v ∈ hB.Vhi, μ v * δfull v) +
        2 * (∑ v ∈ hB.Vbig, μ v * δfull v) + 2 * (∑ v ∈ VnV1lo, μ v * δfull v) := by
      change d_out = _ at hdout_split; linarith only [hdout_split]
    have h18_10 : 18 / bR + 10 / bR = 28 / bR := by ring
    change L_avg = _ at hL_sum_all
    linarith only [hL_sum_all, hF0_sum, hV0n_sum, hVmn_sum, hVmf_sum, hVhi_sum, hVbig_sum, hVnV1_sum,
      hdout_2, h1p_q, hMV_sc, hpmn_absorb, hpen_absorb, herr_V0, hdeff_id, h18_10, hrank.2]
  -- Bound ALL `O(1 / b)` error terms cleanly by `365 / 10000`, and `13 / bR ≤ 44 / 10000`:
  have hrho_le : 13 / bR ≤ 44 / 10000 := by rw [div_le_div_iff₀ hbpos (by norm_num)]; linarith
  have heta_tot : 28 / bR + (626 / 100) * (111 / (10 * bR)) + (3 / 8) * (10 / bR) + (5 / 8 + 13 / bR) * (12 / bR) ≤
      365 / 10000 := by
    have h13b : 13 / bR ≤ 1 / 100 := by rw [div_le_div_iff₀ hbpos (by norm_num)]; linarith
    have h1b : 1 / bR ≤ 1 / 3000 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hbR3000
    have hid : 28 / bR + (626 / 100) * (111 / (10 * bR)) + (3 / 8) * (10 / bR) + (5 / 8 + 13 / bR) * (12 / bR) =
        (28 + (626 / 100) * 111 / 10 + 15 / 4 + 15 / 2 + 12 * (13 / bR)) * (1 / bR) := by
      field_simp [hbpos.ne']; ring
    rw [hid]
    have hcoef : (28 + (626 / 100) * 111 / 10 + 15 / 4 + 15 / 2 + 12 * (13 / bR) : ℝ) ≤ 109 := by linarith
    have hprod := mul_le_mul hcoef h1b (by positivity) (by norm_num)
    linarith [show (109 : ℝ) * (1 / 3000) ≤ 365 / 10000 by norm_num]
  have hb4_final : 2 * d_out_eff - 2 * q_var + GQuarter q_var - (11 / 16 + 44 / 10000) * (1 - p - pmf) -
      (1 / 16 + 25 / 1000) * pmf - 365 / 10000 ≤ L_avg := by
    have h1 : (11 / 16 + 13 / bR) * (1 - p - pmf) ≤ (11 / 16 + 44 / 10000) * (1 - p - pmf) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h2 : 0 ≤ (3 / 16) * (Ehi + Ebig + EnV1) := by positivity
    have h3 : 0 ≤ (3 / 8) * (10 / bR) := by positivity
    have h1p : 1 - (p + pmf) = 1 - p - pmf := by ring
    rw [h1p] at hb4_pen
    linarith
  have hb5_final : 2 * d_out_eff - 2 * q_var + GQuarter q_var - (7 / 8 + 44 / 10000) * (1 - p - pmf) -
      (1 / 16 + 25 / 1000) * pmf + (3 / 16) * q_var ^ 2 - 365 / 10000 ≤ L_avg := by
    have h1 : (7 / 8 + 13 / bR) * (1 - p - pmf) ≤ (7 / 8 + 44 / 10000) * (1 - p - pmf) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h1p : 1 - (p + pmf) = 1 - p - pmf := by ring
    rw [h1p] at hb5_pen
    linarith
  -- ===== STEP 3: APPLY THEOREM 5 (`discharging_poly_cert_uncond_ge_6000`) -> `-1 < L_avg` -> `q * (q + 3) < V.card`! =====
  have hstrict : -1 < L_avg :=
    discharging_poly_cert_uncond_ge_6000 hp0 hpmf0 hppmf1 hq0 hqp hd_eff0 hd_eff_lb hb4_final hb5_final
  have hcardR : ((q * (q + 3) : ℕ) : ℝ) < (V.card : ℝ) := by linarith
  exact_mod_cast hcardR

/-- **Even-`q` Third Subdiagonal Wrapper (`6000 ≤ q` Even):**
Given any `EvenQ3DischargingBundle` constructor for `q`-free `(q + 3)`-out-regular digraphs,
proves `CHdegAt q (q + 3)` for every even `q ≥ 6000`! -/
theorem chdegAt_subdiag3_even_ge_6000_of_bundle {q : ℕ} (hq6000 : 6000 ≤ q) (heven : Even q)
    (hB_all : ∀ (D : CH.Digraph) (V : Finset ℕ), V.Nonempty → QFree D V q →
      (∀ v ∈ V, (outN D V v).card = q + 3) → EvenQ3DischargingBundle D V q) :
    CHdegAt q (q + 3) := by
  intro D V ne deg free
  classical
  have heven_mod : q % 2 = 0 := Nat.even_iff.mp heven
  obtain ⟨D', hsub, reg'⟩ := exists_outEq deg
  have free' : QFree D' V q := qfree_sub hsub free
  exact ballWalk_tilted_q3_even_ge_6000 hq6000 heven_mod ne free' reg' (hB_all D' V ne free' reg')

/-- **Combined Odd + Even Third Subdiagonal Wrapper (`6000 ≤ q`, BOTH Odd AND Even!):**
Combines Wave 3 (`TiltedBallWalkQ3Odd.chdegAt_subdiag3_odd_ge_77`) with Wave 4A
(`chdegAt_subdiag3_even_ge_6000_of_bundle`)! -/
theorem chdegAt_subdiag3_ge_6000_of_bundle {q : ℕ} (hq6000 : 6000 ≤ q)
    (hB_even : Even q → ∀ (D : CH.Digraph) (V : Finset ℕ), V.Nonempty → QFree D V q →
      (∀ v ∈ V, (outN D V v).card = q + 3) → EvenQ3DischargingBundle D V q) :
    CHdegAt q (q + 3) := by
  rcases Nat.even_or_odd q with heven | hodd
  · exact chdegAt_subdiag3_even_ge_6000_of_bundle hq6000 heven (hB_even heven)
  · exact chdegAt_subdiag3_odd_ge_77 (by omega) hodd

/-- info: 'LeanCH.Subdiagonal.minFan3_V1_target_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms minFan3_V1_target_unique

/-- info: 'LeanCH.Subdiagonal.layer_locking_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms layer_locking_dichotomy

/-- info: 'LeanCH.Subdiagonal.even_interior_no_backarc_ge_80' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms even_interior_no_backarc_ge_80

/-- info: 'LeanCH.Subdiagonal.ballWalk_tilted_q3_even_ge_6000' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ballWalk_tilted_q3_even_ge_6000

/-- info: 'LeanCH.Subdiagonal.chdegAt_subdiag3_ge_6000_of_bundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chdegAt_subdiag3_ge_6000_of_bundle

end LeanCH.Subdiagonal
