import checkpoints.subdiagonal.StationaryCH34

/-!
# Universal Ball-Walk KL Theorem & Analytic Unconditional `CHdegAt 4 5`
(`checkpoints/subdiagonal/BallWalkCH45.lean`)

Zero-compute, zero-casework analytic proof of **unconditional (non-bi-regular!) `CHdegAt 4 5`**
(`20 < V.card` for every nonempty `4`-free `5`-out-regular digraph), together with the general
all-`q`, all-`b` **Ball-Walk KL Theorem**:

1. **`exists_markov_stationary`:** Every row-stochastic kernel `K : ℕ → ℕ → ℝ` on a nonempty
   finite vertex set `V` admits a stationary probability measure `μ` (`0 ≤ μ v`, `∑ v ∈ V, μ v = 1`,
   `μ w = ∑ v ∈ V, μ v * K v w`).
2. **Theorem C (`ballWalk_log_rev_ge`, ALL `q, r, b`):**
   For the uniform radius-`b` ball walk `K_b(v, w) = 1 / |puncture(v, b)|` (`w ∈ puncture(v, b)`)
   with stationary probability measure `μ_b`:
   `∑ v ∈ V, μ_b v * Real.log |puncture(v, b)| ≤ ∑ w ∈ V, μ_b w * Real.log |revPuncture(w, b)|`,
   proved via `Real.log_le_sub_one_of_pos` (identical KL cancellation as Theorem A).
3. **`ballWalk_even_order_lower` (ALL even `q = 2b`, ALL `M > 0`):**
   `1 + 2 * M + ∑ v ∈ V, μ_b v * ((|P(v, b)| - M) + M * log(|P(v, b)| / M)) ≤ V.card`.
4. **Unconditional Analytic `CHdegAt 4 5` (`chdegAt_4_5_analytic`):**
   With the 2-value potential `φ(v) = 2` on `fanN`, `φ(v) = -1` on `bad`, `φ(v) = 0` elsewhere,
   every vertex `v ∈ V` satisfies strictly `-1 < ψ(v) + (K_2 φ)(v) - φ(v)`.
   Averaging against `μ_2` cancels `(K_2 φ) - φ` identically and yields `20 < V.card`!
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.Subdiagonal

open Finset Filter Topology
open LeanCH.BR.BRq2 LeanCH.BR.BRq3 LeanCH.AboveDiagonal LeanCH.Results

/-! ### 1. General Finite-State Markov Stationary Existence -/

private noncomputable def markovStep (V : Finset ℕ) (K : ℕ → ℕ → ℝ) (f : ↥V → ℝ) (w : ↥V) : ℝ :=
  ∑ v : ↥V, f v * K v.1 w.1

private theorem markovStep_continuous (V : Finset ℕ) (K : ℕ → ℕ → ℝ) :
    Continuous (markovStep V K) := by
  refine continuous_pi fun w => ?_
  unfold markovStep
  refine continuous_finsetSum Finset.univ fun v _ => ?_
  exact (continuous_apply v).mul continuous_const

private theorem markovStep_nonneg {V : Finset ℕ} {K : ℕ → ℕ → ℝ}
    (hKnn : ∀ v ∈ V, ∀ w ∈ V, 0 ≤ K v w) {f : ↥V → ℝ} (hf : ∀ v, 0 ≤ f v) (w : ↥V) :
    0 ≤ markovStep V K f w :=
  sum_nonneg fun v _ => mul_nonneg (hf v) (hKnn v.1 v.2 w.1 w.2)

private theorem markovStep_sum_eq {V : Finset ℕ} {K : ℕ → ℕ → ℝ}
    (hKsum : ∀ v ∈ V, ∑ w ∈ V, K v w = 1) (f : ↥V → ℝ) :
    ∑ w : ↥V, markovStep V K f w = ∑ v : ↥V, f v := by
  unfold markovStep
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [← mul_sum]
  have h1 : ∑ w : ↥V, K v.1 w.1 = ∑ w ∈ V, K v.1 w := Finset.sum_attach V (fun w => K v.1 w)
  rw [h1, hKsum v.1 v.2, mul_one]

private theorem markovStep_linear_sum (V : Finset ℕ) (K : ℕ → ℕ → ℝ)
    {ι : Type*} (s : Finset ι) (g : ι → ↥V → ℝ) (c : ℝ) (w : ↥V) :
    markovStep V K (fun v => (∑ i ∈ s, g i v) / c) w =
      (∑ i ∈ s, markovStep V K (g i) w) / c := by
  unfold markovStep
  have h1 : ∀ v : ↥V, ((∑ i ∈ s, g i v) / c) * K v.1 w.1 =
      (∑ i ∈ s, g i v * K v.1 w.1) / c := by
    intro v; rw [div_mul_eq_mul_div, sum_mul]
  simp_rw [h1, ← sum_div]
  rw [sum_comm]

/-- Every row-stochastic kernel `K` on a nonempty finite vertex set `V` admits a stationary
probability distribution `μ`. -/
theorem exists_markov_stationary {V : Finset ℕ} {K : ℕ → ℕ → ℝ}
    (ne : V.Nonempty) (hKnn : ∀ v ∈ V, ∀ w ∈ V, 0 ≤ K v w)
    (hKsum : ∀ v ∈ V, ∑ w ∈ V, K v w = 1) :
    ∃ μ : ℕ → ℝ,
      (∀ v ∈ V, 0 ≤ μ v) ∧
      (∑ v ∈ V, μ v = 1) ∧
      (∀ w ∈ V, μ w = ∑ v ∈ V, μ v * K v w) := by
  classical
  have hVpos : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ne)
  let p : ℕ → ↥V → ℝ := Nat.rec (fun _ => 1 / (V.card : ℝ)) (fun _ prev => markovStep V K prev)
  have hp_nonneg : ∀ n v, 0 ≤ p n v := by
    intro n; induction n with
    | zero => intro _; exact div_nonneg zero_le_one hVpos.le
    | succ n ih => exact markovStep_nonneg hKnn ih
  have hp_sum : ∀ n, ∑ v : ↥V, p n v = 1 := by
    intro n; induction n with
    | zero =>
      change ∑ _v : ↥V, (1 / (V.card : ℝ)) = 1
      rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one_div_cancel hVpos.ne']
    | succ n ih => exact (markovStep_sum_eq hKsum (p n)).trans ih
  have hp_le_one : ∀ n v, p n v ≤ 1 := fun n v =>
    (single_le_sum (f := p n) (fun u _ => hp_nonneg n u) (mem_univ v)).trans (hp_sum n).le
  let ces : ℕ → ↥V → ℝ := fun N v => (∑ k ∈ Finset.range (N + 1), p k v) / ((N + 1 : ℕ) : ℝ)
  let S : Set (↥V → ℝ) := {f | (∀ v, 0 ≤ f v ∧ f v ≤ 1) ∧ ∑ v : ↥V, f v = 1}
  have hS_compact : IsCompact S := by
    have hbox : IsCompact (Set.pi Set.univ fun _ : ↥V => Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hclosed : IsClosed {f : ↥V → ℝ | ∑ v : ↥V, f v = 1} :=
      isClosed_eq (continuous_finsetSum Finset.univ fun v _ => continuous_apply v) continuous_const
    have hSeq : S = (Set.pi Set.univ fun _ : ↥V => Set.Icc (0 : ℝ) 1) ∩
        {f : ↥V → ℝ | ∑ v : ↥V, f v = 1} := by
      ext f; simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ,
        Set.mem_Icc, forall_true_left]
    rw [hSeq]; exact hbox.inter_right hclosed
  have hces_mem : ∀ N, ces N ∈ S := by
    intro N
    have hNpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
    have hnn : ∀ v, 0 ≤ ces N v := fun v =>
      div_nonneg (sum_nonneg fun k _ => hp_nonneg k v) hNpos.le
    have hsum : ∑ v : ↥V, ces N v = 1 := by
      change ∑ v : ↥V, (∑ k ∈ Finset.range (N + 1), p k v) / ((N + 1 : ℕ) : ℝ) = 1
      rw [← sum_div, sum_comm]
      simp_rw [hp_sum]
      rw [sum_const, card_range, nsmul_eq_mul, mul_one, div_self hNpos.ne']
    exact ⟨fun v => ⟨hnn v, (single_le_sum (fun u _ => hnn u) (mem_univ v)).trans hsum.le⟩, hsum⟩
  obtain ⟨μ₀, hμ₀_mem, φ, hφ_mono, hφ_lim⟩ := hS_compact.tendsto_subseq hces_mem
  have hstep_lim : Tendsto (fun n => markovStep V K (ces (φ n))) atTop (𝓝 (markovStep V K μ₀)) :=
    (markovStep_continuous V K).continuousAt.tendsto.comp hφ_lim
  have hfix : markovStep V K μ₀ = μ₀ := by
    ext w
    have hlim1 : Tendsto (fun n => markovStep V K (ces (φ n)) w) atTop (𝓝 (markovStep V K μ₀ w)) :=
      (continuous_apply w).continuousAt.tendsto.comp hstep_lim
    have hlim2 : Tendsto (fun n => ces (φ n) w) atTop (𝓝 (μ₀ w)) :=
      (continuous_apply w).continuousAt.tendsto.comp hφ_lim
    have hdiff_lim : Tendsto (fun n => markovStep V K (ces (φ n)) w - ces (φ n) w) atTop (𝓝 0) := by
      have htele : ∀ N, markovStep V K (ces N) w - ces N w =
          (p (N + 1) w - p 0 w) / ((N + 1 : ℕ) : ℝ) := by
        intro N
        have hlin := markovStep_linear_sum V K (Finset.range (N + 1)) p ((N + 1 : ℕ) : ℝ) w
        change markovStep V K (fun u => (∑ k ∈ Finset.range (N + 1), p k u) / ((N + 1 : ℕ) : ℝ)) w -
          (∑ k ∈ Finset.range (N + 1), p k w) / ((N + 1 : ℕ) : ℝ) = _
        rw [hlin, ← sub_div, ← sum_sub_distrib]
        have hsucc : ∀ k, markovStep V K (p k) w = p (k + 1) w := fun _ => rfl
        simp_rw [hsucc]
        rw [Finset.sum_range_sub (fun k => p k w) (N + 1)]
      have hbound : ∀ n, |markovStep V K (ces (φ n)) w - ces (φ n) w| ≤ 1 / ((φ n + 1 : ℕ) : ℝ) := by
        intro n
        rw [htele (φ n), abs_div,
            abs_of_pos (a := ((φ n + 1 : ℕ) : ℝ)) (Nat.cast_pos.mpr (Nat.succ_pos (φ n)))]
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        rw [abs_le]
        have h00 := hp_nonneg 0 w
        have h01 := hp_le_one 0 w
        have h10 := hp_nonneg (φ n + 1) w
        have h11 := hp_le_one (φ n + 1) w
        constructor <;> linarith
      have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((φ n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
        have hnat : Tendsto (fun n : ℕ => ((φ n + 1 : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp
            ((tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop)
        exact (tendsto_inv_atTop_zero.comp hnat).congr fun n => (one_div _).symm
      exact squeeze_zero_norm hbound hinv
    have hzero : markovStep V K μ₀ w - μ₀ w = 0 := tendsto_nhds_unique (hlim1.sub hlim2) hdiff_lim
    linarith
  refine ⟨fun v => if h : v ∈ V then μ₀ ⟨v, h⟩ else 0, ?_, ?_, ?_⟩
  · intro v hv; dsimp only; rw [dite_eq_left hv]; exact (hμ₀_mem.1 ⟨v, hv⟩).1
  · rw [← hμ₀_mem.2, ← Finset.sum_attach V]
    refine sum_congr rfl fun v _ => by rw [dite_eq_left v.2]
  · intro w hw
    have hw_eq := congr_fun hfix ⟨w, hw⟩
    unfold markovStep at hw_eq
    dsimp only; rw [dite_eq_left hw, ← hw_eq, ← Finset.sum_attach V]
    refine sum_congr rfl fun v _ => by rw [dite_eq_left v.2]

/-! ### 2. Theorem C: Universal Ball-Walk KL Inequality (ALL `q, r, b`) -/

/-- Reverse punctured ball of radius `b` at `w`: vertices `v ∈ V` whose radius-`b` punctured ball
contains `w`. -/
noncomputable def revPuncture (D : CH.Digraph) (V : Finset ℕ) (w b : ℕ) : Finset ℕ := by
  classical exact V.filter (fun v => w ∈ puncture D V v b)

/-- Uniform radius-`b` ball-walk transition kernel `K_b(v, w) = 1 / |P(v, b)|` for `w ∈ P(v, b)`. -/
noncomputable def ballKernel (D : CH.Digraph) (V : Finset ℕ) (b v w : ℕ) : ℝ := by
  classical exact if w ∈ puncture D V v b then (1 : ℝ) / ((puncture D V v b).card : ℝ) else 0

/-- **Theorem C (Universal All-`q`, All-`b` Ball-Walk KL Theorem):**
For ANY finite vertex set `V` where every `v ∈ V` has nonempty `puncture D V v b ⊆ V`, and ANY
stationary probability measure `μ` of `ballKernel D V b`:
`∑ v ∈ V, μ v * log |puncture(v, b)| ≤ ∑ w ∈ V, μ w * log |revPuncture(w, b)|`! -/
theorem ballWalk_log_rev_ge {D : CH.Digraph} {V : Finset ℕ} {b : ℕ} {μ : ℕ → ℝ}
    (hppos : ∀ v ∈ V, 0 < (puncture D V v b).card)
    (hnn : ∀ v ∈ V, 0 ≤ μ v)
    (hstat : ∀ w ∈ V, μ w = ∑ v ∈ V, μ v * ballKernel D V b v w) :
    ∑ v ∈ V, μ v * Real.log ((puncture D V v b).card : ℝ) ≤
      ∑ w ∈ V, μ w * Real.log ((revPuncture D V w b).card : ℝ) := by
  classical
  have hstat_rev : ∀ w ∈ V, μ w = ∑ v ∈ revPuncture D V w b, μ v / ((puncture D V v b).card : ℝ) := by
    intro w hw
    rw [hstat w hw]
    have h1 : ∀ v ∈ V, μ v * ballKernel D V b v w =
        if w ∈ puncture D V v b then μ v / ((puncture D V v b).card : ℝ) else 0 := by
      intro v _
      unfold ballKernel; split_ifs <;> ring
    rw [sum_congr rfl h1, ← sum_filter]; rfl
  -- Per-vertex KL nonnegativity via `Real.log_le_sub_one_of_pos`.
  have hstep : ∀ w ∈ V,
      μ w * Real.log (μ w) - μ w * Real.log ((revPuncture D V w b).card : ℝ) +
        ∑ v ∈ revPuncture D V w b,
          (μ v / ((puncture D V v b).card : ℝ)) *
            (Real.log ((puncture D V v b).card : ℝ) - Real.log (μ v)) ≤ 0 := by
    intro w hw
    by_cases hμw : μ w = 0
    · have hv0 : ∀ v ∈ revPuncture D V w b, μ v = 0 := by
        have hzero : ∑ v ∈ revPuncture D V w b, μ v / ((puncture D V v b).card : ℝ) = 0 := by
          rw [← hstat_rev w hw, hμw]
        intro v hv
        have hvV := (mem_filter.mp hv).1
        have hterm0 := (sum_eq_zero_iff_of_nonneg fun u hu =>
          div_nonneg (hnn u (mem_filter.mp hu).1) (Nat.cast_nonneg _)).mp hzero v hv
        have hpR : ((puncture D V v b).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hppos v hvV).ne'
        exact (div_eq_zero_iff.mp hterm0).resolve_right hpR
      have hsum0 : ∑ v ∈ revPuncture D V w b,
          (μ v / ((puncture D V v b).card : ℝ)) *
            (Real.log ((puncture D V v b).card : ℝ) - Real.log (μ v)) = 0 :=
        sum_eq_zero fun v hv => by rw [hv0 v hv, zero_div, zero_mul]
      rw [hμw, hsum0]; simp
    · have hμw_pos : 0 < μ w := lt_of_le_of_ne (hnn w hw) (Ne.symm hμw)
      have hrev_pos : 0 < (revPuncture D V w b).card := by
        by_contra h0
        have hemp : revPuncture D V w b = ∅ := card_eq_zero.mp (by omega)
        have hst := hstat_rev w hw
        rw [hemp, sum_empty] at hst; linarith
      have hrevR : (0 : ℝ) < ((revPuncture D V w b).card : ℝ) := Nat.cast_pos.mpr hrev_pos
      have hpt : ∀ v ∈ revPuncture D V w b,
          (μ v / ((puncture D V v b).card : ℝ)) *
            (Real.log (μ w) - Real.log ((revPuncture D V w b).card : ℝ) +
              Real.log ((puncture D V v b).card : ℝ) - Real.log (μ v)) ≤
            μ w / ((revPuncture D V w b).card : ℝ) - μ v / ((puncture D V v b).card : ℝ) := by
        intro v hv
        have hvV := (mem_filter.mp hv).1
        have hpR : (0 : ℝ) < ((puncture D V v b).card : ℝ) := Nat.cast_pos.mpr (hppos v hvV)
        by_cases hμv : μ v = 0
        · rw [hμv, zero_div, zero_mul, sub_zero]
          exact div_nonneg hμw_pos.le hrevR.le
        · have hμv_pos : 0 < μ v := lt_of_le_of_ne (hnn v hvV) (Ne.symm hμv)
          have harg_pos : 0 < (μ w * ((puncture D V v b).card : ℝ)) /
              (((revPuncture D V w b).card : ℝ) * μ v) :=
            div_pos (mul_pos hμw_pos hpR) (mul_pos hrevR hμv_pos)
          have hlog := Real.log_le_sub_one_of_pos harg_pos
          have hlog_eq : Real.log ((μ w * ((puncture D V v b).card : ℝ)) /
              (((revPuncture D V w b).card : ℝ) * μ v)) =
              Real.log (μ w) - Real.log ((revPuncture D V w b).card : ℝ) +
                Real.log ((puncture D V v b).card : ℝ) - Real.log (μ v) := by
            rw [Real.log_div (mul_pos hμw_pos hpR).ne' (mul_pos hrevR hμv_pos).ne',
                Real.log_mul hμw_pos.ne' hpR.ne', Real.log_mul hrevR.ne' hμv_pos.ne']
            ring
          rw [hlog_eq] at hlog
          have hmul := mul_le_mul_of_nonneg_left hlog (div_pos hμv_pos hpR).le
          have hrhs : (μ v / ((puncture D V v b).card : ℝ)) *
              ((μ w * ((puncture D V v b).card : ℝ)) / (((revPuncture D V w b).card : ℝ) * μ v) - 1) =
              μ w / ((revPuncture D V w b).card : ℝ) - μ v / ((puncture D V v b).card : ℝ) := by
            field_simp [hμv_pos.ne', hpR.ne', hrevR.ne']
          linarith only [hmul, hrhs]
      have hsum_pt := sum_le_sum hpt
      have hlhs : ∑ v ∈ revPuncture D V w b, (μ v / ((puncture D V v b).card : ℝ)) *
            (Real.log (μ w) - Real.log ((revPuncture D V w b).card : ℝ) +
              Real.log ((puncture D V v b).card : ℝ) - Real.log (μ v)) =
          μ w * Real.log (μ w) - μ w * Real.log ((revPuncture D V w b).card : ℝ) +
            ∑ v ∈ revPuncture D V w b, (μ v / ((puncture D V v b).card : ℝ)) *
              (Real.log ((puncture D V v b).card : ℝ) - Real.log (μ v)) := by
        have hsplit : ∀ v ∈ revPuncture D V w b,
            (μ v / ((puncture D V v b).card : ℝ)) *
              (Real.log (μ w) - Real.log ((revPuncture D V w b).card : ℝ) +
                Real.log ((puncture D V v b).card : ℝ) - Real.log (μ v)) =
            (μ v / ((puncture D V v b).card : ℝ)) *
              (Real.log (μ w) - Real.log ((revPuncture D V w b).card : ℝ)) +
            (μ v / ((puncture D V v b).card : ℝ)) *
              (Real.log ((puncture D V v b).card : ℝ) - Real.log (μ v)) := fun _ _ => by ring
        rw [sum_congr rfl hsplit, sum_add_distrib, ← sum_mul, ← hstat_rev w hw]
        ring
      have hrhs : ∑ v ∈ revPuncture D V w b,
            (μ w / ((revPuncture D V w b).card : ℝ) - μ v / ((puncture D V v b).card : ℝ)) = 0 := by
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hrevR.ne',
            ← hstat_rev w hw, sub_self]
      linarith only [hsum_pt, hlhs, hrhs]
  have htot := (sum_le_sum hstep).trans (by simp : ∑ _w ∈ V, (0 : ℝ) ≤ 0)
  -- Swap the double sum over `w ∈ V`, `v ∈ revPuncture D V w b`.
  have hswap : ∑ w ∈ V, ∑ v ∈ revPuncture D V w b,
        (μ v / ((puncture D V v b).card : ℝ)) *
          (Real.log ((puncture D V v b).card : ℝ) - Real.log (μ v)) =
      ∑ v ∈ V, μ v * (Real.log ((puncture D V v b).card : ℝ) - Real.log (μ v)) := by
    have h1 : ∀ w ∈ V, ∑ v ∈ revPuncture D V w b,
          (μ v / ((puncture D V v b).card : ℝ)) *
            (Real.log ((puncture D V v b).card : ℝ) - Real.log (μ v)) =
        ∑ v ∈ V, if w ∈ puncture D V v b then
          (μ v / ((puncture D V v b).card : ℝ)) *
            (Real.log ((puncture D V v b).card : ℝ) - Real.log (μ v)) else 0 := by
      intro w _; rw [← sum_filter]; rfl
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun v hv => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hflt : V.filter (fun w => w ∈ puncture D V v b) = puncture D V v b := by
      ext w; simp only [mem_filter, and_iff_right_iff_imp]
      intro hm; exact puncture_sub hv hm
    have hpR : ((puncture D V v b).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hppos v hv).ne'
    rw [hflt]; field_simp [hpR]
  simp only [sum_add_distrib, sum_sub_distrib] at htot
  rw [hswap] at htot
  simp only [mul_sub, sum_sub_distrib] at htot
  linarith only [htot]

/-- **Even-Cutoff Ball-Walk Order Lower Bound (ALL even `q = 2b`, ALL `M > 0`):**
`1 + 2*M + ∑ v ∈ V, μ v * ((|P(v, b)| - M) + M * log(|P(v, b)| / M)) ≤ |V|`! -/
theorem ballWalk_even_order_lower {D : CH.Digraph} {V : Finset ℕ} {b : ℕ} {M : ℝ} {μ : ℕ → ℝ}
    (hb1 : 1 ≤ b) (hMpos : 0 < M) (free : QFree D V (2 * b))
    (hppos : ∀ v ∈ V, 0 < (puncture D V v b).card)
    (hnn : ∀ v ∈ V, 0 ≤ μ v) (hsum : ∑ v ∈ V, μ v = 1)
    (hstat : ∀ w ∈ V, μ w = ∑ v ∈ V, μ v * ballKernel D V b v w) :
    1 + 2 * M + ∑ v ∈ V, μ v *
        ((((puncture D V v b).card : ℝ) - M) + M * Real.log (((puncture D V v b).card : ℝ) / M)) ≤
      (V.card : ℝ) := by
  classical
  -- Step 1: For every `u ∈ V`, `{u}`, `puncture(u, b)`, and `revPuncture(u, b)` are pairwise disjoint.
  have hpair : ∀ u ∈ V,
      1 + ((puncture D V u b).card : ℝ) + ((revPuncture D V u b).card : ℝ) ≤ (V.card : ℝ) := by
    intro u hu
    have hu_notP : u ∉ puncture D V u b := by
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
    have hu_notR : u ∉ revPuncture D V u b := fun hm => hu_notP (mem_filter.mp hm).2
    have hdisj : Disjoint (puncture D V u b) (revPuncture D V u b) := by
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
      have h2 : ∃ m2, 1 ≤ m2 ∧ m2 ≤ b ∧ Walk D V v u m2 := by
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
      obtain ⟨m2, hm2, hm2b, w2⟩ := h2
      exact free u (m1 + m2) (by omega) (by omega) (w1.append w2)
    have hsub : insert u (puncture D V u b ∪ revPuncture D V u b) ⊆ V :=
      insert_subset hu (union_subset (puncture_sub hu) (filter_subset _ V))
    have hc := card_le_card hsub
    rw [card_insert_of_notMem (by simp [hu_notP, hu_notR]), card_union_of_disjoint hdisj] at hc
    exact_mod_cast (show 1 + (puncture D V u b).card + (revPuncture D V u b).card ≤ V.card by omega)
  have havg : 1 + (∑ u ∈ V, μ u * ((puncture D V u b).card : ℝ)) +
      (∑ u ∈ V, μ u * ((revPuncture D V u b).card : ℝ)) ≤ (V.card : ℝ) := by
    have h1 := sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hpair u hu) (hnn u hu)
    simp only [mul_add, mul_one, sum_add_distrib, ← sum_mul, hsum, one_mul] at h1
    linarith only [h1]
  -- Step 2: `M + M * log(|revP(w, b)| / M) ≤ |revP(w, b)|` weighted by `μ w`.
  have hrev_lb : M + M * ∑ w ∈ V, μ w * Real.log (((revPuncture D V w b).card : ℝ) / M) ≤
      ∑ w ∈ V, μ w * ((revPuncture D V w b).card : ℝ) := by
    have hpt : ∀ w ∈ V,
        M * μ w + M * (μ w * Real.log (((revPuncture D V w b).card : ℝ) / M)) ≤
          μ w * ((revPuncture D V w b).card : ℝ) := by
      intro w hw
      by_cases hμw : μ w = 0
      · simp [hμw]
      · have hμw_pos : 0 < μ w := lt_of_le_of_ne (hnn w hw) (Ne.symm hμw)
        have hrev_pos : 0 < (revPuncture D V w b).card := by
          by_contra h0
          have hemp : revPuncture D V w b = ∅ := card_eq_zero.mp (by omega)
          have hst := hstat w hw
          have hzero : ∑ v ∈ V, μ v * ballKernel D V b v w = 0 := by
            refine sum_eq_zero fun v hv => ?_
            have hnot : w ∉ puncture D V v b := fun hm => by
              have : v ∈ revPuncture D V w b := mem_filter.mpr ⟨hv, hm⟩
              rw [hemp] at this; exact notMem_empty v this
            unfold ballKernel; simp [hnot]
          rw [hzero] at hst; linarith
        have hrevR : (0 : ℝ) < ((revPuncture D V w b).card : ℝ) := Nat.cast_pos.mpr hrev_pos
        have hlog := Real.log_le_sub_one_of_pos (div_pos hrevR hMpos)
        have hmul := mul_le_mul_of_nonneg_left hlog (mul_pos hMpos hμw_pos).le
        have hrhs : M * μ w * (((revPuncture D V w b).card : ℝ) / M - 1) =
            μ w * ((revPuncture D V w b).card : ℝ) - M * μ w := by
          field_simp [hMpos.ne']
        linarith only [hmul, hrhs]
    have hs := sum_le_sum hpt
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hsum, mul_one] at hs
    exact hs
  -- Step 3: Compare `∑ μ v * log(|P(v, b)| / M)` vs `∑ μ w * log(|revP(w, b)| / M)` via Theorem C.
  have hKL := ballWalk_log_rev_ge hppos hnn hstat
  have hlog_div : ∑ v ∈ V, μ v * Real.log (((puncture D V v b).card : ℝ) / M) ≤
      ∑ w ∈ V, μ w * Real.log (((revPuncture D V w b).card : ℝ) / M) := by
    have hL : ∀ v ∈ V, μ v * Real.log (((puncture D V v b).card : ℝ) / M) =
        μ v * Real.log ((puncture D V v b).card : ℝ) - μ v * Real.log M := by
      intro v hv
      rw [Real.log_div (Nat.cast_pos.mpr (hppos v hv)).ne' hMpos.ne']; ring
    have hR : ∀ w ∈ V, μ w * Real.log (((revPuncture D V w b).card : ℝ) / M) =
        μ w * Real.log ((revPuncture D V w b).card : ℝ) - μ w * Real.log M := by
      intro w hw
      by_cases hμw : μ w = 0
      · simp [hμw]
      · have hμw_pos : 0 < μ w := lt_of_le_of_ne (hnn w hw) (Ne.symm hμw)
        have hrev_pos : 0 < (revPuncture D V w b).card := by
          by_contra h0
          have hemp : revPuncture D V w b = ∅ := card_eq_zero.mp (by omega)
          have hst := hstat w hw
          have hzero : ∑ v ∈ V, μ v * ballKernel D V b v w = 0 := by
            refine sum_eq_zero fun v hv => ?_
            have hnot : w ∉ puncture D V v b := fun hm => by
              have : v ∈ revPuncture D V w b := mem_filter.mpr ⟨hv, hm⟩
              rw [hemp] at this; exact notMem_empty v this
            unfold ballKernel; simp [hnot]
          rw [hzero] at hst; linarith
        rw [Real.log_div (Nat.cast_pos.mpr hrev_pos).ne' hMpos.ne']; ring
    rw [sum_congr rfl hL, sum_congr rfl hR, sum_sub_distrib, sum_sub_distrib]
    linarith only [hKL]
  have hMlog := mul_le_mul_of_nonneg_left hlog_div hMpos.le
  have hexpand : ∑ v ∈ V, μ v * ((((puncture D V v b).card : ℝ) - M) +
        M * Real.log (((puncture D V v b).card : ℝ) / M)) =
      (∑ v ∈ V, μ v * ((puncture D V v b).card : ℝ)) - M +
        M * ∑ v ∈ V, μ v * Real.log (((puncture D V v b).card : ℝ) / M) := by
    have hpt : ∀ v ∈ V, μ v * ((((puncture D V v b).card : ℝ) - M) +
          M * Real.log (((puncture D V v b).card : ℝ) / M)) =
        μ v * ((puncture D V v b).card : ℝ) - M * μ v +
          M * (μ v * Real.log (((puncture D V v b).card : ℝ) / M)) := fun _ _ => by ring
    rw [sum_congr rfl hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hsum, mul_one]
  linarith only [havg, hrev_lb, hMlog, hexpand]

/-! ### 3. Unconditional Analytic Proof of `CHdegAt 4 5` (Non-Bi-Regular Included!) -/

/-- **Unconditional Analytic `CHdegAt 4 5` (`q = 4, r = 5`, Non-Bi-Regular Included!):**
Every nonempty `4`-free `5`-out-regular digraph has strictly more than `20` vertices (`|V| ≥ 21`).
Zero `RelV`, zero casework, zero finite computation, zero bi-regularity hypothesis! -/
theorem chdegAt_4_5_analytic {D : CH.Digraph} {V : Finset ℕ}
    (ne : V.Nonempty) (free : QFree D V 4)
    (reg : ∀ v ∈ V, (outN D V v).card = 5) :
    20 < V.card := by
  classical
  have hpunc_eq : ∀ v ∈ V, (puncture D V v 2).card = 5 + (bfs D V v 2).card := by
    intro v hv
    rw [puncture_card, show Icc 1 2 = {1, 2} by decide, sum_pair (by decide : (1 : ℕ) ≠ 2),
        bfs_one_eq_outN free (by decide : 1 ≤ 4) hv, reg v hv]
  have hpunc_ge9 : ∀ v ∈ V, 9 ≤ (puncture D V v 2).card := by
    intro v hv
    have hL2 := bfs_layer2_ge_subdiag (q := 4) (r := 5) free (by decide) (by decide) (by decide) hv reg
    have := hpunc_eq v hv; omega
  have hppos : ∀ v ∈ V, 0 < (puncture D V v 2).card := fun v hv => by have := hpunc_ge9 v hv; omega
  -- Construct stationary distribution `μ` for `ballKernel D V 2`.
  have hKnn : ∀ v ∈ V, ∀ w ∈ V, 0 ≤ ballKernel D V 2 v w := by
    intro v _ w _; unfold ballKernel; split_ifs
    · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
    · exact le_rfl
  have hKsum : ∀ v ∈ V, ∑ w ∈ V, ballKernel D V 2 v w = 1 := by
    intro v hv
    unfold ballKernel
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hflt : V.filter (fun w => w ∈ puncture D V v 2) = puncture D V v 2 := by
      ext w; simp only [mem_filter, and_iff_right_iff_imp]; exact fun hm => puncture_sub hv hm
    have hpR : ((puncture D V v 2).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hppos v hv).ne'
    rw [hflt, mul_one_div_cancel hpR]
  obtain ⟨μ, hnn, hsum, hstat⟩ := exists_markov_stationary ne hKnn hKsum
  -- Partition `V` into `fanN`, `bad`, and the remainder, with potential `φ ∈ {2, -1, 0}`.
  let bad : Finset ℕ := V.filter (fun z => (bfs D V z 2).card < 5)
  let fanN : Finset ℕ := bad.biUnion (fun z => outN D V z)
  have hbad_fan : ∀ z ∈ bad, IsCompleteFan D V 4 (outN D V z) (bfs D V z 2) ∧ (bfs D V z 2).card = 4 := by
    intro z hz
    obtain ⟨hzV, hzlt⟩ := mem_filter.mp hz
    exact bfs2_lt_implies_completeFan (q := 4) (by decide) free hzV reg hzlt
  have hfan_info : ∀ w ∈ fanN, 11 ≤ (puncture D V w 2).card ∧
      ∃ w₁ w₂, w₁ ≠ w₂ ∧ w₁ ∈ puncture D V w 2 ∧ w₂ ∈ puncture D V w 2 ∧ w₁ ∈ fanN ∧ w₂ ∈ fanN := by
    intro w hw
    obtain ⟨z, hz, hwN⟩ := mem_biUnion.mp hw
    have hfan := (hbad_fan z hz).1
    have hL2 := completeFan_bfs2_ge_succ (q := 4) (by decide) free reg hfan hwN
    have hwV : w ∈ V := hfan.1 hwN
    have h11 : 11 ≤ (puncture D V w 2).card := by have := hpunc_eq w hwV; omega
    obtain ⟨w₁, hw₁_eq⟩ := card_eq_one.mp (hfan.2.2.2.2.2 w hwN).1
    have hw₁_mem : w₁ ∈ outN D (outN D V z) w := by rw [hw₁_eq]; exact mem_singleton_self w₁
    have hw₁N : w₁ ∈ outN D V z := (mem_outN.mp hw₁_mem).1
    obtain ⟨w₂, hw₂_eq⟩ := card_eq_one.mp (hfan.2.2.2.2.2 w₁ hw₁N).1
    have hw₂_mem : w₂ ∈ outN D (outN D V z) w₁ := by rw [hw₂_eq]; exact mem_singleton_self w₂
    have hw₂N : w₂ ∈ outN D V z := (mem_outN.mp hw₂_mem).1
    have hw₁V : w₁ ∈ V := hfan.1 hw₁N
    have hw₂V : w₂ ∈ V := hfan.1 hw₂N
    have hww₁ : D w w₁ = true := (mem_outN.mp hw₁_mem).2
    have hw₁w₂ : D w₁ w₂ = true := (mem_outN.mp hw₂_mem).2
    have hne12 : w₁ ≠ w₂ := fun he => loopfree free (by decide : 1 ≤ 4) hw₁V (he ▸ hw₁w₂)
    have hw₁_punc : w₁ ∈ puncture D V w 2 := by
      refine mem_biUnion.mpr ⟨1, by decide, ?_⟩
      rw [bfs_one_eq_outN free (by decide : 1 ≤ 4) hwV]
      exact mem_outN.mpr ⟨hw₁V, hww₁⟩
    have hw₂_punc : w₂ ∈ puncture D V w 2 := by
      have hw₂_ne_w : w₂ ≠ w := by
        rintro rfl
        exact free w₂ 2 (by decide) (by decide) (.step hw₁V hww₁ (.step hw₂V hw₁w₂ (.refl w₂)))
      by_cases hw₂_out : w₂ ∈ outN D V w
      · refine mem_biUnion.mpr ⟨1, by decide, ?_⟩
        rwa [bfs_one_eq_outN free (by decide : 1 ≤ 4) hwV]
      · refine mem_biUnion.mpr ⟨2, by decide, ?_⟩
        rw [bfs_pos (by decide : (2 : ℕ) ≠ 0)]
        refine Finset.mem_sdiff.mpr ⟨mem_ball.mpr ⟨hw₂V, 2, le_rfl,
          .step hw₁V hww₁ (.step hw₂V hw₁w₂ (.refl w₂))⟩, ?_⟩
        intro hm1
        obtain ⟨_, m, hm, wk⟩ := mem_ball.mp hm1
        rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
        · cases wk; exact hw₂_ne_w rfl
        · cases wk with
          | step _ hwy w0 =>
            cases w0; exact hw₂_out (mem_outN.mpr ⟨hw₂V, hwy⟩)
    exact ⟨h11, w₁, w₂, hne12, hw₁_punc, hw₂_punc,
      mem_biUnion.mpr ⟨z, hz, hw₁N⟩, mem_biUnion.mpr ⟨z, hz, hw₂N⟩⟩
  have hdisj_fb : Disjoint fanN bad := by
    apply disjoint_left.mpr
    intro w hwf hwb
    have h1 := (hfan_info w hwf).1
    have h2 := (hbad_fan w hwb).2
    have h3 := hpunc_eq w (mem_filter.mp hwb).1
    omega
  -- 2-value potential `φ(w) = 2` on `fanN`, `φ(z) = -1` on `bad`, `φ(v) = 0` elsewhere.
  let φ : ℕ → ℝ := fun v => if v ∈ fanN then 2 else if v ∈ bad then -1 else 0
  have hφ_ge : ∀ x, (-1 : ℝ) ≤ φ x := by intro x; dsimp only [φ]; split_ifs <;> norm_num
  have hφ_nonneg : ∀ x, x ∉ bad → (0 : ℝ) ≤ φ x := by
    intro x hx; dsimp only [φ]
    by_cases h1 : x ∈ fanN
    · rw [ite_eq_left h1]; norm_num
    · rw [ite_eq_right h1, ite_eq_right hx]
  -- Helper: `(K_2 φ)(v) = (∑ x ∈ P(v, 2), φ x) / |P(v, 2)|`.
  have hKφ_eq : ∀ v ∈ V, ∑ w ∈ V, ballKernel D V 2 v w * φ w =
      (∑ x ∈ puncture D V v 2, φ x) / ((puncture D V v 2).card : ℝ) := by
    intro v hv
    have h1 : ∀ w ∈ V, ballKernel D V 2 v w * φ w =
        if w ∈ puncture D V v 2 then φ w / ((puncture D V v 2).card : ℝ) else 0 := by
      intro w _; unfold ballKernel; split_ifs <;> ring
    rw [sum_congr rfl h1, ← sum_filter, ← sum_div]
    congr 2
    ext w; simp only [mem_filter, and_iff_right_iff_imp]; exact fun hm => puncture_sub hv hm
  -- Strict local inequality: for EVERY `v ∈ V`, `-1 < ψ(v) + (K_2 φ)(v) - φ(v)`!
  have hlocal : ∀ v ∈ V,
      (-1 : ℝ) < ((((puncture D V v 2).card : ℝ) - 10) +
          10 * Real.log (((puncture D V v 2).card : ℝ) / 10)) +
        ((∑ w ∈ V, ballKernel D V 2 v w * φ w) - φ v) := by
    intro v hv
    rw [hKφ_eq v hv]
    set m := (puncture D V v 2).card
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (hppos v hv)
    by_cases hvb : v ∈ bad
    · -- Case 1: `v ∈ bad` (`m = 9`, `L_1(v) ⊆ fanN`, `φ(v) = -1`).
      have hm9 : m = 9 := by
        have := (hbad_fan v hvb).2; have := hpunc_eq v hv; omega
      have hnotF : v ∉ fanN := disjoint_right.mp hdisj_fb hvb
      have hφv : φ v = -1 := by dsimp only [φ]; rw [ite_eq_right hnotF, ite_eq_left hvb]
      have hout_sub : outN D V v ⊆ puncture D V v 2 := by
        intro x hx; refine mem_biUnion.mpr ⟨1, by decide, ?_⟩
        rwa [bfs_one_eq_outN free (by decide : 1 ≤ 4) hv]
      have hsum_ge : (6 : ℝ) ≤ ∑ x ∈ puncture D V v 2, φ x := by
        rw [← sum_sdiff hout_sub]
        have hA : (10 : ℝ) ≤ ∑ x ∈ outN D V v, φ x := by
          have hpt : ∀ x ∈ outN D V v, φ x = 2 := by
            intro x hx
            have hxF : x ∈ fanN := mem_biUnion.mpr ⟨v, hvb, hx⟩
            dsimp only [φ]; rw [ite_eq_left hxF]
          rw [sum_congr rfl hpt, sum_const, reg v hv, nsmul_eq_mul]; norm_num
        have hB : (-4 : ℝ) ≤ ∑ x ∈ puncture D V v 2 \ outN D V v, φ x := by
          have hc : (puncture D V v 2 \ outN D V v).card = 4 := by
            have := card_sdiff_add_card_eq_card hout_sub
            have := reg v hv; omega
          have h1 := sum_le_sum fun x (_ : x ∈ puncture D V v 2 \ outN D V v) => hφ_ge x
          rw [sum_const, hc, nsmul_eq_mul] at h1; push_cast at h1; linarith
        linarith only [hA, hB]
      have hlog : (-1 : ℝ) / 9 ≤ Real.log ((9 : ℝ) / 10) := by
        have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (10 : ℝ) / 9 by norm_num)
        have hinv : Real.log ((9 : ℝ) / 10) = -Real.log ((10 : ℝ) / 9) := by
          rw [← Real.log_inv]; norm_num
        linarith only [h1, hinv]
      rw [hφv, hm9]; push_cast
      linarith only [hsum_ge, hlog]
    · by_cases hvf : v ∈ fanN
      · -- Case 2: `v ∈ fanN` (`m ≥ 11`, `{w₁, w₂} ⊆ P(v, 2) ∩ fanN`, `φ(v) = 2`).
        obtain ⟨h11, w₁, w₂, hne12, hw₁p, hw₂p, hw₁F, hw₂F⟩ := hfan_info v hvf
        have hφv : φ v = 2 := by dsimp only [φ]; rw [ite_eq_left hvf]
        have hpair_sub : ({w₁, w₂} : Finset ℕ) ⊆ puncture D V v 2 := by
          intro x hx; rcases mem_insert.mp hx with rfl | hx'
          · exact hw₁p
          · rw [mem_singleton.mp hx']; exact hw₂p
        have hsum_ge : (6 : ℝ) - (m : ℝ) ≤ ∑ x ∈ puncture D V v 2, φ x := by
          rw [← sum_sdiff hpair_sub]
          have hA : ∑ x ∈ ({w₁, w₂} : Finset ℕ), φ x = 4 := by
            rw [sum_pair hne12]; dsimp only [φ]; rw [ite_eq_left hw₁F, ite_eq_left hw₂F]; norm_num
          have hB : -((m : ℝ) - 2) ≤ ∑ x ∈ puncture D V v 2 \ {w₁, w₂}, φ x := by
            have hc : (puncture D V v 2 \ {w₁, w₂}).card = m - 2 := by
              have := card_sdiff_add_card_eq_card hpair_sub
              rw [card_pair hne12] at this; omega
            have h1 := sum_le_sum fun x (_ : x ∈ puncture D V v 2 \ {w₁, w₂}) => hφ_ge x
            rw [sum_const, hc, nsmul_eq_mul, Nat.cast_sub (by omega : 2 ≤ m)] at h1
            push_cast at h1; linarith
          linarith only [hA, hB]
        have hlog : 1 - 10 / (m : ℝ) ≤ Real.log ((m : ℝ) / 10) := by
          have h1 := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 10) hm_pos)
          have hinv : Real.log ((m : ℝ) / 10) = -Real.log (10 / (m : ℝ)) := by
            rw [← Real.log_inv, inv_div]
          linarith only [h1, hinv]
        have hdiv : ((6 : ℝ) - (m : ℝ)) / (m : ℝ) ≤ (∑ x ∈ puncture D V v 2, φ x) / (m : ℝ) :=
          div_le_div_of_nonneg_right hsum_ge hm_pos.le
        have hm11R : (11 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h11
        have hquad : (0 : ℝ) < (m : ℝ) * ((m : ℝ) - 2) - 94 := by nlinarith only [hm11R]
        have hcomb : (-1 : ℝ) < ((m : ℝ) - 10) + 10 * (1 - 10 / (m : ℝ)) + (((6 : ℝ) - (m : ℝ)) / (m : ℝ) - 2) := by
          have heq : (((m : ℝ) - 10) + 10 * (1 - 10 / (m : ℝ)) + (((6 : ℝ) - (m : ℝ)) / (m : ℝ) - 2)) - (-1) =
              ((m : ℝ) * ((m : ℝ) - 2) - 94) / (m : ℝ) := by
            field_simp [hm_pos.ne']; ring
          have hpos' : 0 < ((m : ℝ) * ((m : ℝ) - 2) - 94) / (m : ℝ) := div_pos hquad hm_pos
          linarith only [heq, hpos']
        rw [hφv]
        linarith only [hcomb, hlog, hdiv]
      · -- Cases 3 & 4: `v ∉ fanN ∪ bad` (`m ≥ 10`, `φ(v) = 0`).
        have hφv : φ v = 0 := by dsimp only [φ]; rw [ite_eq_right hvf, ite_eq_right hvb]
        have hm10 : 10 ≤ m := by
          have h5 : 5 ≤ (bfs D V v 2).card := by
            by_contra hlt; exact hvb (mem_filter.mpr ⟨hv, by omega⟩)
          have := hpunc_eq v hv; omega
        have hm10R : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm10
        have hψ_nn : (0 : ℝ) ≤ ((m : ℝ) - 10) + 10 * Real.log ((m : ℝ) / 10) := by
          have hlog_nn : 0 ≤ Real.log ((m : ℝ) / 10) :=
            Real.log_nonneg ((one_le_div (by norm_num : (0 : ℝ) < 10)).mpr hm10R)
          linarith only [hm10R, hlog_nn]
        have hsum_gt : -(m : ℝ) < ∑ x ∈ puncture D V v 2, φ x := by
          by_cases hhit : ∃ z ∈ outN D V v, z ∈ bad
          · -- Case 3: `z ∈ outN(v) ∩ bad` ⇒ `outN(z) ⊆ P(v, 2) ∩ fanN` (`5` vertices with `φ = 2`).
            obtain ⟨z, hzv, hzb⟩ := hhit
            have hzV : z ∈ V := (mem_outN.mp hzv).1
            have hvz : D v z = true := (mem_outN.mp hzv).2
            have hN_sub : outN D V z ⊆ puncture D V v 2 := by
              intro x hx
              have hxV : x ∈ V := (mem_outN.mp hx).1
              have hzx : D z x = true := (mem_outN.mp hx).2
              have hx_ne_v : x ≠ v := by
                rintro rfl
                exact free x 2 (by decide) (by decide) (.step hzV hvz (.step hxV hzx (.refl x)))
              by_cases hx_out : x ∈ outN D V v
              · refine mem_biUnion.mpr ⟨1, by decide, ?_⟩
                rwa [bfs_one_eq_outN free (by decide : 1 ≤ 4) hv]
              · refine mem_biUnion.mpr ⟨2, by decide, ?_⟩
                rw [bfs_pos (by decide : (2 : ℕ) ≠ 0)]
                refine Finset.mem_sdiff.mpr ⟨mem_ball.mpr ⟨hxV, 2, le_rfl,
                  .step hzV hvz (.step hxV hzx (.refl x))⟩, ?_⟩
                intro hm1
                obtain ⟨_, l, hl, wk⟩ := mem_ball.mp hm1
                rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl
                · cases wk; exact hx_ne_v rfl
                · cases wk with
                  | step _ hvy w0 => cases w0; exact hx_out (mem_outN.mpr ⟨hxV, hvy⟩)
            rw [← sum_sdiff hN_sub]
            have hA : ∑ x ∈ outN D V z, φ x = 10 := by
              have hpt : ∀ x ∈ outN D V z, φ x = 2 := by
                intro x hx; dsimp only [φ]; rw [ite_eq_left (mem_biUnion.mpr ⟨z, hzb, hx⟩)]
              rw [sum_congr rfl hpt, sum_const, reg z hzV, nsmul_eq_mul]; norm_num
            have hB : -((m : ℝ) - 5) ≤ ∑ x ∈ puncture D V v 2 \ outN D V z, φ x := by
              have hc : (puncture D V v 2 \ outN D V z).card = m - 5 := by
                have := card_sdiff_add_card_eq_card hN_sub
                rw [reg z hzV] at this; omega
              have h1 := sum_le_sum fun x (_ : x ∈ puncture D V v 2 \ outN D V z) => hφ_ge x
              rw [sum_const, hc, nsmul_eq_mul, Nat.cast_sub (by omega : 5 ≤ m)] at h1
              push_cast at h1; linarith
            linarith only [hA, hB]
          · -- Case 4: `outN(v) ∩ bad = ∅` ⇒ all `5` vertices of `outN(v)` have `φ ≥ 0`!
            push Not at hhit
            have hout_sub : outN D V v ⊆ puncture D V v 2 := by
              intro x hx; refine mem_biUnion.mpr ⟨1, by decide, ?_⟩
              rwa [bfs_one_eq_outN free (by decide : 1 ≤ 4) hv]
            rw [← sum_sdiff hout_sub]
            have hA : (0 : ℝ) ≤ ∑ x ∈ outN D V v, φ x :=
              sum_nonneg fun x hx => hφ_nonneg x (hhit x hx)
            have hB : -((m : ℝ) - 5) ≤ ∑ x ∈ puncture D V v 2 \ outN D V v, φ x := by
              have hc : (puncture D V v 2 \ outN D V v).card = m - 5 := by
                have := card_sdiff_add_card_eq_card hout_sub
                rw [reg v hv] at this; omega
              have h1 := sum_le_sum fun x (_ : x ∈ puncture D V v 2 \ outN D V v) => hφ_ge x
              rw [sum_const, hc, nsmul_eq_mul, Nat.cast_sub (by omega : 5 ≤ m)] at h1
              push_cast at h1; linarith
            linarith only [hA, hB]
        have hdiv : (-1 : ℝ) < (∑ x ∈ puncture D V v 2, φ x) / (m : ℝ) := by
          rw [lt_div_iff₀ hm_pos]; linarith only [hsum_gt]
        rw [hφv]; linarith only [hψ_nn, hdiv]
  -- Average `hlocal` against `μ`: there exists `v₀ ∈ V` with `0 < μ v₀` (since `∑ μ = 1`).
  have hex_pos : ∃ v₀ ∈ V, 0 < μ v₀ := by
    by_contra! hall
    have h0 : ∑ v ∈ V, μ v = 0 := sum_eq_zero fun v hv => le_antisymm (hall v hv) (hnn v hv)
    linarith only [hsum, h0]
  have havg_strict : (-1 : ℝ) < ∑ v ∈ V, μ v *
      (((((puncture D V v 2).card : ℝ) - 10) +
          10 * Real.log (((puncture D V v 2).card : ℝ) / 10)) +
        ((∑ w ∈ V, ballKernel D V 2 v w * φ w) - φ v)) := by
    have h1 : ∑ v ∈ V, μ v * (-1 : ℝ) < ∑ v ∈ V, μ v *
        (((((puncture D V v 2).card : ℝ) - 10) +
            10 * Real.log (((puncture D V v 2).card : ℝ) / 10)) +
          ((∑ w ∈ V, ballKernel D V 2 v w * φ w) - φ v)) := by
      refine sum_lt_sum (fun v hv => mul_le_mul_of_nonneg_left (hlocal v hv).le (hnn v hv)) ?_
      obtain ⟨v₀, hv₀, hμ₀⟩ := hex_pos
      exact ⟨v₀, hv₀, mul_lt_mul_of_pos_left (hlocal v₀ hv₀) hμ₀⟩
    rw [← sum_mul, hsum, one_mul] at h1
    exact h1
  -- Cancel `∑_v μ v * ((K_2 φ)(v) - φ(v)) = 0` by stationarity `μ K_2 = μ`!
  have hcancel : ∑ v ∈ V, μ v * ((∑ w ∈ V, ballKernel D V 2 v w * φ w) - φ v) = 0 := by
    have hpt : ∀ v ∈ V, μ v * ((∑ w ∈ V, ballKernel D V 2 v w * φ w) - φ v) =
        (∑ w ∈ V, (μ v * ballKernel D V 2 v w) * φ w) - μ v * φ v := by
      intro v _; rw [mul_sub, mul_sum]; congr 1; refine sum_congr rfl fun w _ => by ring
    rw [sum_congr rfl hpt, sum_sub_distrib, sum_comm]
    have hswap : ∑ w ∈ V, ∑ v ∈ V, (μ v * ballKernel D V 2 v w) * φ w = ∑ w ∈ V, μ w * φ w := by
      refine sum_congr rfl fun w hw => ?_
      rw [← sum_mul, ← hstat w hw]
    rw [hswap, sub_self]
  have hψ_gt : (-1 : ℝ) < ∑ v ∈ V, μ v *
      ((((puncture D V v 2).card : ℝ) - 10) +
        10 * Real.log (((puncture D V v 2).card : ℝ) / 10)) := by
    simp only [mul_add, sum_add_distrib] at havg_strict ⊢
    linarith only [havg_strict, hcancel]
  have hord := ballWalk_even_order_lower (b := 2) (M := 10) (by decide) (by norm_num) free
    hppos hnn hsum hstat
  have h20 : (20 : ℝ) < (V.card : ℝ) := by linarith only [hψ_gt, hord]
  exact_mod_cast h20

end LeanCH.Subdiagonal

/-- info: 'LeanCH.Subdiagonal.exists_markov_stationary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.exists_markov_stationary
/-- info: 'LeanCH.Subdiagonal.ballWalk_log_rev_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.ballWalk_log_rev_ge
/-- info: 'LeanCH.Subdiagonal.ballWalk_even_order_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.ballWalk_even_order_lower
/-- info: 'LeanCH.Subdiagonal.chdegAt_4_5_analytic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.chdegAt_4_5_analytic
