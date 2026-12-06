import checkpoints.subdiagonal.CompleteFanDichotomy
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.MetricSpace.Basic

/-!
# Stationary Walk Measures, All-`q` `L_2` Surplus, and Unconditional Analytic `CHdegAt 3 4`
(`checkpoints/subdiagonal/StationaryCH34.lean`)

Zero-compute, zero-casework stationary-measure theorems extending the subdiagonal stack
(`CompleteFanDichotomy`) for ALL digraphs (NO bi-regularity assumption!):

1. **`exists_stationary_dist`:** Every nonempty `r`-out-regular digraph (`1 ≤ r`) admits a
   stationary probability measure `π : ℕ → ℝ` (`0 ≤ π v`, `∑ v ∈ V, π v = 1`,
   `(r : ℝ) * π v = ∑ u ∈ inN D V v, π u`), proved via Cesàro averaging on the compact simplex
   (`isCompact_univ_pi`, `IsCompact.tendsto_subseq`, telescoping `Finset.sum_range_sub`).
2. **Theorem A (`stationary_inDeg_ge`, ALL `r ≥ 1`):**
   `r ≤ ∑ v ∈ V, π v * (inN D V v).card`, proved directly from `Real.log_le_sub_one_of_pos`.
3. **Theorem B (`stationary_L2_ge`, ALL `q ≥ 2`, `r = q + 1`):**
   Distinct `C_{q+1}` complete fans are pairwise vertex-disjoint (`completeFan_disjoint_or_eq`),
   every fan vertex `w ∈ N` has `q + 2 ≤ |bfs D V w 2|` (`completeFan_bfs2_ge_succ`), and
   stationarity gives `π(S(N)) ≤ (q / (q + 1)) * π(N)`, yielding
   `(q + 1 : ℝ) ≤ ∑ v ∈ V, π v * (bfs D V v 2).card`.
4. **Unconditional Analytic `CHdegAt 3 4` (`chdegAt_3_4_stationary`):**
   Every nonempty `3`-free `4`-out-regular digraph (non-biregular included!) has `12 < V.card`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.Subdiagonal

open Finset Filter Topology
open LeanCH.BR.BRq2 LeanCH.BR.BRq3 LeanCH.AboveDiagonal LeanCH.Results

/-! ### 1. Existence of a Stationary Measure via Cesàro Compactness -/

/-- Transition operator on the finite vertex subtype `↥V`. -/
private noncomputable def walkStep (D : CH.Digraph) (V : Finset ℕ) (r : ℕ)
    (f : ↥V → ℝ) (v : ↥V) : ℝ :=
  (∑ u : ↥V, if D u.1 v.1 = true then f u else 0) / (r : ℝ)

private theorem walkStep_continuous (D : CH.Digraph) (V : Finset ℕ) (r : ℕ) :
    Continuous (walkStep D V r) := by
  refine continuous_pi fun v => ?_
  unfold walkStep
  refine Continuous.div_const ?_ (r : ℝ)
  refine continuous_finsetSum Finset.univ fun u _ => ?_
  by_cases h : D u.1 v.1 = true
  · simp only [h, ↓reduceIte]; exact continuous_apply u
  · simp only [h]; exact continuous_const

private theorem walkStep_nonneg {D : CH.Digraph} {V : Finset ℕ} {r : ℕ}
    {f : ↥V → ℝ} (hf : ∀ v, 0 ≤ f v) (v : ↥V) :
    0 ≤ walkStep D V r f v := by
  unfold walkStep
  exact div_nonneg (sum_nonneg fun u _ => by split_ifs <;> [exact hf u; exact le_rfl])
    (Nat.cast_nonneg r)

private theorem walkStep_sum_eq {D : CH.Digraph} {V : Finset ℕ} {r : ℕ}
    (hr : 1 ≤ r) (reg : ∀ v ∈ V, (outN D V v).card = r) (f : ↥V → ℝ) :
    ∑ v : ↥V, walkStep D V r f v = ∑ u : ↥V, f u := by
  unfold walkStep
  rw [← sum_div, sum_comm]
  have hinner : ∀ u : ↥V, ∑ v : ↥V, (if D u.1 v.1 = true then f u else 0) = (r : ℝ) * f u := by
    intro u
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    congr 1
    have hcard : (Finset.univ.filter fun v : ↥V => D u.1 v.1 = true).card = (outN D V u.1).card := by
      refine card_bij (fun v _ => v.1) ?_ ?_ ?_
      · intro v hv
        exact mem_outN.mpr ⟨v.2, (mem_filter.mp hv).2⟩
      · intro v1 _ v2 _ h; exact Subtype.ext h
      · intro y hy
        obtain ⟨hyV, hdy⟩ := mem_outN.mp hy
        exact ⟨⟨y, hyV⟩, mem_filter.mpr ⟨mem_univ _, hdy⟩, rfl⟩
    rw [hcard, reg u.1 u.2]
  simp_rw [hinner, ← mul_sum]
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact mul_div_cancel_left₀ _ hr0

private theorem walkStep_linear_sum (D : CH.Digraph) (V : Finset ℕ) (r : ℕ)
    {ι : Type*} (s : Finset ι) (g : ι → ↥V → ℝ) (c : ℝ) (v : ↥V) :
    walkStep D V r (fun u => (∑ i ∈ s, g i u) / c) v =
      (∑ i ∈ s, walkStep D V r (g i) v) / c := by
  unfold walkStep
  have hite : ∀ u : ↥V,
      (if D u.1 v.1 = true then (∑ i ∈ s, g i u) / c else 0) =
      (∑ i ∈ s, if D u.1 v.1 = true then g i u else 0) / c := by
    intro u; split_ifs <;> simp
  simp_rw [hite, ← sum_div]
  rw [sum_comm]
  ring

/-- Every nonempty `r`-out-regular digraph (`1 ≤ r`) admits a stationary probability measure `π`. -/
theorem exists_stationary_dist {D : CH.Digraph} {V : Finset ℕ} {r : ℕ}
    (hr : 1 ≤ r) (ne : V.Nonempty) (reg : ∀ v ∈ V, (outN D V v).card = r) :
    ∃ π : ℕ → ℝ,
      (∀ v ∈ V, 0 ≤ π v) ∧
      (∑ v ∈ V, π v = 1) ∧
      (∀ v ∈ V, (r : ℝ) * π v = ∑ u ∈ inN D V v, π u) := by
  classical
  have hVpos : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ne)
  let p : ℕ → ↥V → ℝ := Nat.rec (fun _ => 1 / (V.card : ℝ)) (fun _ prev => walkStep D V r prev)
  have hp_nonneg : ∀ n v, 0 ≤ p n v := by
    intro n; induction n with
    | zero => intro _; exact div_nonneg zero_le_one hVpos.le
    | succ n ih => exact walkStep_nonneg ih
  have hp_sum : ∀ n, ∑ v : ↥V, p n v = 1 := by
    intro n; induction n with
    | zero =>
      change ∑ _v : ↥V, (1 / (V.card : ℝ)) = 1
      rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one_div_cancel hVpos.ne']
    | succ n ih =>
      exact (walkStep_sum_eq hr reg (p n)).trans ih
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
    rw [hSeq]
    exact hbox.inter_right hclosed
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
  obtain ⟨π₀, hπ₀_mem, φ, hφ_mono, hφ_lim⟩ := hS_compact.tendsto_subseq hces_mem
  have hstep_lim : Tendsto (fun n => walkStep D V r (ces (φ n))) atTop (𝓝 (walkStep D V r π₀)) :=
    (walkStep_continuous D V r).continuousAt.tendsto.comp hφ_lim
  have hfix : walkStep D V r π₀ = π₀ := by
    ext v
    have hlim1 : Tendsto (fun n => walkStep D V r (ces (φ n)) v) atTop (𝓝 (walkStep D V r π₀ v)) :=
      (continuous_apply v).continuousAt.tendsto.comp hstep_lim
    have hlim2 : Tendsto (fun n => ces (φ n) v) atTop (𝓝 (π₀ v)) :=
      (continuous_apply v).continuousAt.tendsto.comp hφ_lim
    have hdiff_lim : Tendsto (fun n => walkStep D V r (ces (φ n)) v - ces (φ n) v) atTop (𝓝 0) := by
      have htele : ∀ N, walkStep D V r (ces N) v - ces N v =
          (p (N + 1) v - p 0 v) / ((N + 1 : ℕ) : ℝ) := by
        intro N
        have hlin := walkStep_linear_sum D V r (Finset.range (N + 1)) p ((N + 1 : ℕ) : ℝ) v
        change walkStep D V r (fun u => (∑ k ∈ Finset.range (N + 1), p k u) / ((N + 1 : ℕ) : ℝ)) v -
          (∑ k ∈ Finset.range (N + 1), p k v) / ((N + 1 : ℕ) : ℝ) = _
        rw [hlin, ← sub_div, ← sum_sub_distrib]
        have hsucc : ∀ k, walkStep D V r (p k) v = p (k + 1) v := fun _ => rfl
        simp_rw [hsucc]
        rw [Finset.sum_range_sub (fun k => p k v) (N + 1)]
      have hbound : ∀ n, |walkStep D V r (ces (φ n)) v - ces (φ n) v| ≤ 1 / ((φ n + 1 : ℕ) : ℝ) := by
        intro n
        rw [htele (φ n), abs_div,
            abs_of_pos (a := ((φ n + 1 : ℕ) : ℝ)) (Nat.cast_pos.mpr (Nat.succ_pos (φ n)))]
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        rw [abs_le]
        have h00 := hp_nonneg 0 v
        have h01 := hp_le_one 0 v
        have h10 := hp_nonneg (φ n + 1) v
        have h11 := hp_le_one (φ n + 1) v
        constructor <;> linarith
      have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((φ n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
        have hnat : Tendsto (fun n : ℕ => ((φ n + 1 : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp
            ((tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop)
        exact (tendsto_inv_atTop_zero.comp hnat).congr fun n => (one_div _).symm
      exact squeeze_zero_norm hbound hinv
    have hdiff_lim' := hlim1.sub hlim2
    have hzero : walkStep D V r π₀ v - π₀ v = 0 := tendsto_nhds_unique hdiff_lim' hdiff_lim
    linarith
  refine ⟨fun v => if h : v ∈ V then π₀ ⟨v, h⟩ else 0, ?_, ?_, ?_⟩
  · intro v hv; simp only [hv, ↓reduceDIte]; exact (hπ₀_mem.1 ⟨v, hv⟩).1
  · rw [← hπ₀_mem.2, ← Finset.sum_attach V]
    refine sum_congr rfl fun v _ => by simp only [v.2, ↓reduceDIte]
  · intro v hv
    have hv_eq := congr_fun hfix ⟨v, hv⟩
    unfold walkStep at hv_eq
    have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul : (r : ℝ) * π₀ ⟨v, hv⟩ = ∑ u : ↥V, if D u.1 v = true then π₀ u else 0 := by
      rw [← hv_eq, mul_div_cancel₀ _ hr0]
    simp only [hv, ↓reduceDIte]
    rw [hmul, ← sum_filter]
    refine sum_bij (fun u _ => u.1) ?_ ?_ ?_ ?_
    · intro u hu; exact mem_inN.mpr ⟨u.2, (mem_filter.mp hu).2⟩
    · intro u1 _ u2 _ h; exact Subtype.ext h
    · intro u hu
      obtain ⟨huV, hdu⟩ := mem_inN.mp hu
      exact ⟨⟨u, huV⟩, mem_filter.mpr ⟨mem_univ _, hdu⟩, rfl⟩
    · intro u _; simp only [u.2, ↓reduceDIte]

/-! ### 2. Theorem A: Stationary In-Degree Bound (`E_π[d_in] ≥ r`, ALL `r ≥ 1`) -/

/-- **Theorem A (All-`r` Stationary In-Degree Theorem):**
For EVERY `r`-out-regular digraph (`1 ≤ r`) and ANY stationary probability measure `π`,
`r ≤ ∑ v ∈ V, π v * (inN D V v).card`!
Proved cleanly via `Real.log_le_sub_one_of_pos` twice with zero convexity imports. -/
theorem stationary_inDeg_ge {D : CH.Digraph} {V : Finset ℕ} {r : ℕ} {π : ℕ → ℝ}
    (hr : 1 ≤ r) (reg : ∀ v ∈ V, (outN D V v).card = r)
    (hnn : ∀ v ∈ V, 0 ≤ π v) (hsum : ∑ v ∈ V, π v = 1)
    (hstat : ∀ v ∈ V, (r : ℝ) * π v = ∑ u ∈ inN D V v, π u) :
    (r : ℝ) ≤ ∑ v ∈ V, π v * ((inN D V v).card : ℝ) := by
  classical
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Step 1: Per-vertex log-sum inequality via `log x ≤ x - 1`.
  have hstep : ∀ v ∈ V,
      (r : ℝ) * π v * Real.log (r : ℝ) + (r : ℝ) * π v * Real.log (π v) -
        (r : ℝ) * π v * Real.log ((inN D V v).card : ℝ) -
        ∑ u ∈ inN D V v, π u * Real.log (π u) ≤ 0 := by
    intro v hv
    by_cases hπv : π v = 0
    · have hu0 : ∀ u ∈ inN D V v, π u = 0 := by
        have hzero : ∑ u ∈ inN D V v, π u = 0 := by rw [← hstat v hv, hπv, mul_zero]
        intro u hu
        exact (sum_eq_zero_iff_of_nonneg fun w hw => hnn w (mem_inN.mp hw).1).mp hzero u hu
      have hsum0 : ∑ u ∈ inN D V v, π u * Real.log (π u) = 0 :=
        sum_eq_zero fun u hu => by rw [hu0 u hu, zero_mul]
      rw [hπv, hsum0]; simp
    · have hπv_pos : 0 < π v := lt_of_le_of_ne (hnn v hv) (Ne.symm hπv)
      have hdin_pos : 0 < (inN D V v).card := by
        by_contra h0
        have hemp : inN D V v = ∅ := card_eq_zero.mp (by omega)
        have hst := hstat v hv
        rw [hemp, sum_empty] at hst
        have : 0 < (r : ℝ) * π v := mul_pos hrpos hπv_pos
        linarith
      have hdinR : (0 : ℝ) < ((inN D V v).card : ℝ) := Nat.cast_pos.mpr hdin_pos
      have hpt : ∀ u ∈ inN D V v,
          π u * (Real.log (r : ℝ) + Real.log (π v) - Real.log ((inN D V v).card : ℝ)) -
            π u * Real.log (π u) ≤ (r : ℝ) * π v / ((inN D V v).card : ℝ) - π u := by
        intro u hu
        have huV : u ∈ V := (mem_inN.mp hu).1
        by_cases hπu : π u = 0
        · rw [hπu, zero_mul, zero_mul, sub_zero, sub_zero]
          exact div_nonneg (mul_pos hrpos hπv_pos).le hdinR.le
        · have hπu_pos : 0 < π u := lt_of_le_of_ne (hnn u huV) (Ne.symm hπu)
          have harg_pos : 0 < ((r : ℝ) * π v) / (((inN D V v).card : ℝ) * π u) :=
            div_pos (mul_pos hrpos hπv_pos) (mul_pos hdinR hπu_pos)
          have hlog := Real.log_le_sub_one_of_pos harg_pos
          have hlog_eq : Real.log (((r : ℝ) * π v) / (((inN D V v).card : ℝ) * π u)) =
              Real.log (r : ℝ) + Real.log (π v) - Real.log ((inN D V v).card : ℝ) - Real.log (π u) := by
            rw [Real.log_div (mul_pos hrpos hπv_pos).ne' (mul_pos hdinR hπu_pos).ne',
                Real.log_mul hrpos.ne' hπv_pos.ne', Real.log_mul hdinR.ne' hπu_pos.ne']
            ring
          rw [hlog_eq] at hlog
          have hmul := mul_le_mul_of_nonneg_left hlog hπu_pos.le
          have hrhs : π u * (((r : ℝ) * π v) / (((inN D V v).card : ℝ) * π u) - 1) =
              (r : ℝ) * π v / ((inN D V v).card : ℝ) - π u := by
            field_simp [hπu_pos.ne', hdinR.ne']
          linarith only [hmul, hrhs]
      have hsum_pt := sum_le_sum hpt
      rw [sum_sub_distrib, ← sum_mul, ← hstat v hv, sum_sub_distrib, sum_const, nsmul_eq_mul,
          mul_div_cancel₀ _ hdinR.ne', ← hstat v hv, sub_self] at hsum_pt
      linarith only [hsum_pt]
  -- Step 2: Sum over `v ∈ V` and cancel `∑_v r * π(v) * log(π(v))`.
  have htot : ∑ v ∈ V, ((r : ℝ) * π v * Real.log (r : ℝ) + (r : ℝ) * π v * Real.log (π v) -
      (r : ℝ) * π v * Real.log ((inN D V v).card : ℝ) -
      ∑ u ∈ inN D V v, π u * Real.log (π u)) ≤ 0 :=
    (sum_le_sum hstep).trans (by simp)
  have hswap : ∑ v ∈ V, ∑ u ∈ inN D V v, π u * Real.log (π u) =
      ∑ u ∈ V, (r : ℝ) * π u * Real.log (π u) := by
    have h1 : ∀ v ∈ V, ∑ u ∈ inN D V v, π u * Real.log (π u) =
        ∑ u ∈ V, if D u v = true then π u * Real.log (π u) else 0 := by
      intro v _
      rw [← sum_filter]; rfl
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun u hu => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hflt : V.filter (fun v => D u v = true) = outN D V u := by
      ext v; simp [mem_outN]
    rw [hflt, reg u hu]; ring
  simp only [sum_sub_distrib, sum_add_distrib] at htot
  rw [hswap] at htot
  -- Step 3: Apply `log(d_in(v) / r) ≤ d_in(v) / r - 1` weighted by `π(v)`.
  have hlog_sum : 0 ≤ ∑ v ∈ V, (r : ℝ) * π v * (Real.log ((inN D V v).card : ℝ) - Real.log (r : ℝ)) := by
    have hrew : ∑ v ∈ V, (r : ℝ) * π v * (Real.log ((inN D V v).card : ℝ) - Real.log (r : ℝ)) =
        (∑ v ∈ V, (r : ℝ) * π v * Real.log ((inN D V v).card : ℝ)) -
        (∑ v ∈ V, (r : ℝ) * π v * Real.log (r : ℝ)) := by
      rw [← sum_sub_distrib]; refine sum_congr rfl fun v _ => by ring
    linarith only [htot, hrew]
  have hupper : ∑ v ∈ V, (r : ℝ) * π v * (Real.log ((inN D V v).card : ℝ) - Real.log (r : ℝ)) ≤
      ∑ v ∈ V, (π v * ((inN D V v).card : ℝ) - (r : ℝ) * π v) := by
    refine sum_le_sum fun v hv => ?_
    by_cases hπv : π v = 0
    · simp [hπv]
    · have hπv_pos : 0 < π v := lt_of_le_of_ne (hnn v hv) (Ne.symm hπv)
      have hdin_pos : 0 < (inN D V v).card := by
        by_contra h0
        have hemp : inN D V v = ∅ := card_eq_zero.mp (by omega)
        have hst := hstat v hv
        rw [hemp, sum_empty] at hst
        have : 0 < (r : ℝ) * π v := mul_pos hrpos hπv_pos
        linarith
      have hdinR : (0 : ℝ) < ((inN D V v).card : ℝ) := Nat.cast_pos.mpr hdin_pos
      have hlog := Real.log_le_sub_one_of_pos (div_pos hdinR hrpos)
      rw [Real.log_div hdinR.ne' hrpos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (mul_pos hrpos hπv_pos).le
      have hrhs : (r : ℝ) * π v * (((inN D V v).card : ℝ) / (r : ℝ) - 1) =
          π v * ((inN D V v).card : ℝ) - (r : ℝ) * π v := by
        field_simp [hrpos.ne']
      linarith only [hmul, hrhs]
  rw [sum_sub_distrib, ← mul_sum, hsum, mul_one] at hupper
  linarith only [hlog_sum, hupper]

/-! ### 3. Theorem B: Pairwise Disjoint `C_{q+1}` Fans & All-`q` Stationary `L_2` Surplus -/

private theorem walk_zero_eq {D : CH.Digraph} {V : Finset ℕ} {x y : ℕ} (w : Walk D V x y 0) :
    x = y := by
  cases w; rfl

/-- **Lemma B1 (Fan Characterization):** For `q ≥ 2` and `r = q + 1`, if `|L_2(z)| < q + 1`,
then `|L_2(z)| = q` and `(outN D V z, bfs D V z 2)` is a `C_{q+1}` complete fan! -/
theorem bfs2_lt_implies_completeFan {D : CH.Digraph} {V : Finset ℕ} {q z : ℕ}
    (hq2 : 2 ≤ q) (free : QFree D V q) (hz : z ∈ V)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (hlt : (bfs D V z 2).card < q + 1) :
    IsCompleteFan D V q (outN D V z) (bfs D V z 2) ∧ (bfs D V z 2).card = q := by
  classical
  set N := outN D V z
  set T := bfs D V z 2
  have hN_eq : bfs D V z 1 = N := bfs_one_eq_outN free (by omega) hz
  have hNsub : N ⊆ V := fun x hx => (mem_outN.mp hx).1
  have hTsub : T ⊆ V := bfs_sub hz 2
  have hdisj : Disjoint N T := by rw [← hN_eq]; exact bfs_disj 1 2 (by decide)
  have hNcard : N.card = q + 1 := reg z hz
  have hclosedN : ∀ x ∈ N, outN D V x ⊆ N ∪ T := by
    intro x hx y hy
    have hzx : D z x = true := (mem_outN.mp hx).2
    have hxy : D x y = true := (mem_outN.mp hy).2
    have hyV : y ∈ V := (mem_outN.mp hy).1
    have hy_ne_z : y ≠ z := by
      rintro rfl
      exact free y 2 (by decide) hq2 (.step (hNsub hx) hzx (.step hz hxy (.refl y)))
    have hy_ball : y ∈ ball D V z 2 :=
      mem_ball.mpr ⟨hyV, 2, le_rfl, .step (hNsub hx) hzx (.step hyV hxy (.refl y))⟩
    by_cases hyN : y ∈ N
    · exact mem_union_left _ hyN
    · apply mem_union_right
      refine Finset.mem_sdiff.mpr ⟨hy_ball, ?_⟩
      intro hy1
      obtain ⟨_, m, hm, w⟩ := mem_ball.mp hy1
      rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
      · exact hy_ne_z (walk_zero_eq w).symm
      · cases w with
        | step _ hzy w0 =>
          rw [walk_zero_eq w0] at hzy
          exact hyN (mem_outN.mpr ⟨hyV, hzy⟩)
  have hmin1 : ∀ x ∈ N, 1 ≤ (outN D N x).card := by
    intro x hx
    have hsub : outN D V x ⊆ outN D N x ∪ T := by
      intro y hy
      rcases mem_union.mp (hclosedN x hx hy) with hyN | hyT
      · exact mem_union_left _ (mem_outN.mpr ⟨hyN, (mem_outN.mp hy).2⟩)
      · exact mem_union_right _ hyT
    have hc := (card_le_card hsub).trans (card_union_le _ _)
    rw [reg x (hNsub hx)] at hc
    omega
  have hdeg1 := qfree_card_succ_outdeg_one (by omega) (free.mono_set hNsub) hNcard hmin1
  have hTfull : ∀ x ∈ N, T.card = q ∧ T ⊆ outN D V x := by
    intro x hx
    have hsub : outN D V x ⊆ outN D N x ∪ outN D T x := by
      intro y hy
      rcases mem_union.mp (hclosedN x hx hy) with hyN | hyT
      · exact mem_union_left _ (mem_outN.mpr ⟨hyN, (mem_outN.mp hy).2⟩)
      · exact mem_union_right _ (mem_outN.mpr ⟨hyT, (mem_outN.mp hy).2⟩)
    have hc := (card_le_card hsub).trans (card_union_le _ _)
    rw [reg x (hNsub hx), hdeg1 x hx] at hc
    have hTsub_out : outN D T x ⊆ T := fun y hy => (mem_outN.mp hy).1
    have hTcard_le : (outN D T x).card ≤ T.card := card_le_card hTsub_out
    have hTeq : outN D T x = T := eq_of_subset_of_card_le hTsub_out (by omega)
    refine ⟨by omega, fun y hy => ?_⟩
    rw [← hTeq] at hy
    exact mem_outN.mpr ⟨hTsub (mem_outN.mp hy).1, (mem_outN.mp hy).2⟩
  obtain ⟨x0, hx0⟩ := card_pos.mp (by omega : 0 < N.card)
  exact ⟨⟨hNsub, hTsub, hdisj, hNcard, (hTfull x0 hx0).1,
    fun x hx => ⟨hdeg1 x hx, (hTfull x hx).2⟩⟩, (hTfull x0 hx0).1⟩

/-- Helper: in a complete fan `(N, T)` of a `(q + 1)`-out-regular host, every `x ∈ N` has
`outN D V x = insert x₁ T` where `{x₁} = outN D N x`. -/
private theorem completeFan_outN_eq {D : CH.Digraph} {V N T : Finset ℕ} {q x x₁ : ℕ}
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (fan : IsCompleteFan D V q N T) (hx : x ∈ N) (hx₁ : x₁ ∈ outN D N x) :
    outN D V x = insert x₁ T := by
  classical
  obtain ⟨hNsub, _, hdisj, _, hTcard, hfan⟩ := fan
  have hx₁N : x₁ ∈ N := (mem_outN.mp hx₁).1
  have hx₁V : x₁ ∈ outN D V x := mem_outN.mpr ⟨hNsub hx₁N, (mem_outN.mp hx₁).2⟩
  have hsub : insert x₁ T ⊆ outN D V x := insert_subset hx₁V (hfan x hx).2
  have hx₁_notT : x₁ ∉ T := disjoint_left.mp hdisj hx₁N
  have hcard : (insert x₁ T).card = (outN D V x).card := by
    rw [card_insert_of_notMem hx₁_notT, hTcard, reg x (hNsub hx)]
  exact (eq_of_subset_of_card_le hsub hcard.ge).symm

/-- **Lemma B2 (Disjointness of Complete Fans):**
In any `q`-free `(q + 1)`-out-regular digraph (`2 ≤ q`), two `C_{q+1}` complete fans with a
common vertex in `N₁ ∩ N₂` are identical (`N₁ = N₂` and `T₁ = T₂`). -/
theorem completeFan_disjoint_or_eq {D : CH.Digraph} {V N₁ T₁ N₂ T₂ : Finset ℕ} {q : ℕ}
    (hq2 : 2 ≤ q) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (fan₁ : IsCompleteFan D V q N₁ T₁) (fan₂ : IsCompleteFan D V q N₂ T₂) :
    Disjoint N₁ N₂ ∨ N₁ = N₂ := by
  classical
  by_cases hdisj : Disjoint N₁ N₂
  · exact Or.inl hdisj
  · right
    rw [Finset.not_disjoint_iff] at hdisj
    obtain ⟨w, hw1, hw2⟩ := hdisj
    -- Step 1: `T₁ = T₂` (if the two `N`-successors of `w` differ, they form a 2-cycle!).
    obtain ⟨w1, hw1_eq⟩ := card_eq_one.mp (fan₁.2.2.2.2.2 w hw1).1
    obtain ⟨w2, hw2_eq⟩ := card_eq_one.mp (fan₂.2.2.2.2.2 w hw2).1
    have hw1_mem : w1 ∈ outN D N₁ w := by rw [hw1_eq]; exact mem_singleton_self w1
    have hw2_mem : w2 ∈ outN D N₂ w := by rw [hw2_eq]; exact mem_singleton_self w2
    have hout1 := completeFan_outN_eq reg fan₁ hw1 hw1_mem
    have hout2 := completeFan_outN_eq reg fan₂ hw2 hw2_mem
    have hw1_eq_w2 : w1 = w2 := by
      by_contra hne
      have hw1_T2 : w1 ∈ T₂ := by
        have hm : w1 ∈ insert w2 T₂ := by rw [← hout2, hout1]; exact mem_insert_self w1 T₁
        exact (mem_insert.mp hm).resolve_left hne
      have hw2_T1 : w2 ∈ T₁ := by
        have hm : w2 ∈ insert w1 T₁ := by rw [← hout1, hout2]; exact mem_insert_self w2 T₂
        exact (mem_insert.mp hm).resolve_left (Ne.symm hne)
      have h12 : D w1 w2 = true :=
        (mem_outN.mp ((fan₁.2.2.2.2.2 w1 (mem_outN.mp hw1_mem).1).2 hw2_T1)).2
      have h21 : D w2 w1 = true :=
        (mem_outN.mp ((fan₂.2.2.2.2.2 w2 (mem_outN.mp hw2_mem).1).2 hw1_T2)).2
      have hw1V : w1 ∈ V := fan₁.1 (mem_outN.mp hw1_mem).1
      have hw2V : w2 ∈ V := fan₂.1 (mem_outN.mp hw2_mem).1
      exact free w1 2 (by decide) hq2 (.step hw2V h12 (.step hw1V h21 (.refl w1)))
    have hT_eq : T₁ = T₂ := by
      have h1 : insert w1 T₁ = insert w1 T₂ := by rw [← hout1, hout2, hw1_eq_w2]
      have h1_not1 : w1 ∉ T₁ := disjoint_left.mp fan₁.2.2.1 (mem_outN.mp hw1_mem).1
      have h1_not2 : w1 ∉ T₂ := by
        rw [hw1_eq_w2]; exact disjoint_left.mp fan₂.2.2.1 (mem_outN.mp hw2_mem).1
      ext y
      have := Finset.ext_iff.mp h1 y
      simp only [mem_insert] at this
      constructor
      · intro hy
        have hne : y ≠ w1 := fun he => h1_not1 (he ▸ hy)
        exact (this.mp (Or.inr hy)).resolve_left hne
      · intro hy
        have hne : y ≠ w1 := fun he => h1_not2 (he ▸ hy)
        exact (this.mpr (Or.inr hy)).resolve_left hne
    -- Step 2: Follow the `C_{q+1}` successor map `f` from `w`: every iterate lies in `N₁ ∩ N₂`
    -- and the first `q + 1` iterates are pairwise distinct (otherwise a cycle of length `≤ q`).
    let f : ℕ → ℕ := fun x =>
      if hx : x ∈ N₁ then
        Classical.choose (card_pos.mp (by rw [(fan₁.2.2.2.2.2 x hx).1]; exact Nat.one_pos))
      else x
    have hf_step : ∀ x ∈ N₁, f x ∈ outN D N₁ x := by
      intro x hx
      dsimp only [f]
      rw [dite_eq_left hx]
      exact Classical.choose_spec
        (card_pos.mp (by rw [(fan₁.2.2.2.2.2 x hx).1]; exact Nat.one_pos))
    have hf_both : ∀ x, x ∈ N₁ → x ∈ N₂ → f x ∈ N₁ ∧ f x ∈ N₂ := by
      intro x hx1 hx2
      have hfx1 : f x ∈ outN D N₁ x := hf_step x hx1
      obtain ⟨y2, hy2_eq⟩ := card_eq_one.mp (fan₂.2.2.2.2.2 x hx2).1
      have hy2_mem : y2 ∈ outN D N₂ x := by rw [hy2_eq]; exact mem_singleton_self y2
      have ho1 := completeFan_outN_eq reg fan₁ hx1 hfx1
      have ho2 := completeFan_outN_eq reg fan₂ hx2 hy2_mem
      have hfx_notT1 : f x ∉ T₁ := disjoint_left.mp fan₁.2.2.1 (mem_outN.mp hfx1).1
      have hfx_in : f x ∈ insert y2 T₂ := by rw [← ho2, ho1]; exact mem_insert_self (f x) T₁
      have hfx_eq_y2 : f x = y2 := (mem_insert.mp hfx_in).resolve_right (by rw [← hT_eq]; exact hfx_notT1)
      exact ⟨(mem_outN.mp hfx1).1, hfx_eq_y2 ▸ (mem_outN.mp hy2_mem).1⟩
    have horb : ∀ k, f^[k] w ∈ N₁ ∧ f^[k] w ∈ N₂ := by
      intro k; induction k with
      | zero => exact ⟨hw1, hw2⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact hf_both (f^[k] w) ih.1 ih.2
    have hwalk : ∀ a m, Walk D V (f^[a] w) (f^[a + m] w) m := by
      intro a m; induction m generalizing a with
      | zero =>
        rw [Nat.add_zero]
        exact .refl (f^[a] w)
      | succ m ih =>
        have hst := hf_step (f^[a] w) (horb a).1
        have hnext : f^[a + 1] w = f (f^[a] w) := Function.iterate_succ_apply' f a w
        have hstep := ih (a + 1)
        rw [show a + 1 + m = a + (m + 1) by omega] at hstep
        exact .step (fan₁.1 (horb (a + 1)).1) (by rw [hnext]; exact (mem_outN.mp hst).2) hstep
    have hinj : Set.InjOn (fun k => f^[k] w) (Finset.range (q + 1)) := by
      intro a ha b hb hab
      dsimp only at hab
      simp only [Finset.coe_range, Set.mem_Iio] at ha hb
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hw' := hwalk a (b - a)
        rw [show a + (b - a) = b by omega, ← hab] at hw'
        exact free (f^[a] w) (b - a) (by omega) (by omega) hw'
      · have hw' := hwalk b (a - b)
        rw [show b + (a - b) = a by omega, hab] at hw'
        exact free (f^[b] w) (a - b) (by omega) (by omega) hw'
    let img := (Finset.range (q + 1)).image (fun k => f^[k] w)
    have himg_card : img.card = q + 1 := by
      rw [card_image_of_injOn hinj, card_range]
    have himg_sub1 : img ⊆ N₁ := by
      intro y hy; obtain ⟨k, _, rfl⟩ := mem_image.mp hy; exact (horb k).1
    have himg_sub2 : img ⊆ N₂ := by
      intro y hy; obtain ⟨k, _, rfl⟩ := mem_image.mp hy; exact (horb k).2
    have h1 : img = N₁ := eq_of_subset_of_card_le himg_sub1 (by rw [himg_card, fan₁.2.2.2.1])
    have h2 : img = N₂ := eq_of_subset_of_card_le himg_sub2 (by rw [himg_card, fan₂.2.2.2.1])
    rw [← h1, h2]

/-- **Lemma B3 (Fan Vertex `L_2` Surplus):**
In any `q`-free `(q + 1)`-out-regular digraph (`2 ≤ q`), every vertex `w ∈ N` of a
`C_{q+1}` complete fan `(N, T)` has `q + 2 ≤ (bfs D V w 2).card`. -/
theorem completeFan_bfs2_ge_succ {D : CH.Digraph} {V N T : Finset ℕ} {q w : ℕ}
    (hq2 : 2 ≤ q) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (fan : IsCompleteFan D V q N T) (hw : w ∈ N) :
    q + 2 ≤ (bfs D V w 2).card := by
  classical
  have ⟨hNsub, hTsub, hdisj, _, hTcard, hfan⟩ := fan
  -- 1. Pick a sink `s ∈ T` (`outN D T s = ∅`) using `cheap_segment_le_sq`.
  have hTsq : T.card ≤ q * q := by rw [hTcard]; exact Nat.le_mul_of_pos_left q (by omega)
  obtain ⟨S, hSsub, hScard, hSpt, _⟩ :=
    cheap_segment_le_sq (by omega) (free.mono_set hTsub) hTsq 1 (by omega)
  obtain ⟨s, rfl⟩ := card_eq_one.mp hScard
  have hsT : s ∈ T := hSsub (mem_singleton_self s)
  have hs_sink : outN D T s = ∅ := by
    have h0 := hSpt s (mem_singleton_self s)
    rw [hTcard, Nat.div_eq_of_lt (by omega : q - 1 < q)] at h0
    have hemp : outN D (T \ {s}) s = ∅ := card_eq_zero.mp (by omega)
    ext y
    simp only [mem_outN, notMem_empty, iff_false, not_and]
    intro hyT hsy
    by_cases hys : y = s
    · subst hys; exact loopfree free (by omega) (hTsub hsT) hsy
    · have : y ∈ outN D (T \ {s}) s := mem_outN.mpr ⟨mem_sdiff.mpr ⟨hyT, by simp [hys]⟩, hsy⟩
      rw [hemp] at this; exact notMem_empty y this
  -- 2. Get `w → w₁ → w₂` inside `N`.
  obtain ⟨w₁, hw₁_eq⟩ := card_eq_one.mp (hfan w hw).1
  have hw₁_mem : w₁ ∈ outN D N w := by rw [hw₁_eq]; exact mem_singleton_self w₁
  have hw₁N : w₁ ∈ N := (mem_outN.mp hw₁_mem).1
  obtain ⟨w₂, hw₂_eq⟩ := card_eq_one.mp (hfan w₁ hw₁N).1
  have hw₂_mem : w₂ ∈ outN D N w₁ := by rw [hw₂_eq]; exact mem_singleton_self w₂
  have hw₂N : w₂ ∈ N := (mem_outN.mp hw₂_mem).1
  have hout_w := completeFan_outN_eq reg fan hw hw₁_mem
  have hnot_ball1 : ∀ y, y ∈ V → y ≠ w → y ∉ outN D V w → y ∉ ball D V w 1 := by
    intro y _ hne hnout hy1
    obtain ⟨_, m, hm, wk⟩ := mem_ball.mp hy1
    rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
    · exact hne (walk_zero_eq wk).symm
    · cases wk with
      | step _ hwy w0 =>
        rw [walk_zero_eq w0] at hwy
        exact hnout (mem_outN.mpr ⟨‹y ∈ V›, hwy⟩)
  -- 3. `outN D V s ⊆ bfs D V w 2`.
  have hs_out_sub : outN D V s ⊆ bfs D V w 2 := by
    intro y hy
    have hyV : y ∈ V := (mem_outN.mp hy).1
    have hsy : D s y = true := (mem_outN.mp hy).2
    have hws : D w s = true := (mem_outN.mp ((hfan w hw).2 hsT)).2
    have hy_notN : y ∉ N := fun hyN =>
      completeFan_no_short_walk_T_to_N free fan hsT hyN (by omega : 1 < q)
        (.step hyV hsy (.refl y))
    have hy_notT : y ∉ T := fun hyT => by
      have : y ∈ outN D T s := mem_outN.mpr ⟨hyT, hsy⟩
      rw [hs_sink] at this; exact notMem_empty y this
    have hy_ne_w : y ≠ w := fun he => hy_notN (he ▸ hw)
    have hy_nout : y ∉ outN D V w := by
      rw [hout_w, mem_insert]; push Not; exact ⟨fun he => hy_notN (he ▸ hw₁N), hy_notT⟩
    refine Finset.mem_sdiff.mpr ⟨?_, hnot_ball1 y hyV hy_ne_w hy_nout⟩
    exact mem_ball.mpr ⟨hyV, 2, le_rfl, .step (hTsub hsT) hws (.step hyV hsy (.refl y))⟩
  -- 4. `w₂ ∈ bfs D V w 2` and `w₂ ∉ outN D V s`.
  have hw₂_mem2 : w₂ ∈ bfs D V w 2 := by
    have hww₁ : D w w₁ = true := (mem_outN.mp hw₁_mem).2
    have hw₁w₂ : D w₁ w₂ = true := (mem_outN.mp hw₂_mem).2
    have hw₂_ne_w : w₂ ≠ w := by
      rintro rfl
      exact free w₂ 2 (by decide) hq2 (.step (hNsub hw₁N) hww₁ (.step (hNsub hw) hw₁w₂ (.refl w₂)))
    have hw₂_ne_w₁ : w₂ ≠ w₁ := by
      rintro rfl
      exact loopfree free (by omega) (hNsub hw₁N) hw₁w₂
    have hw₂_notT : w₂ ∉ T := disjoint_left.mp hdisj hw₂N
    have hw₂_nout : w₂ ∉ outN D V w := by
      rw [hout_w, mem_insert]; push Not; exact ⟨hw₂_ne_w₁, hw₂_notT⟩
    refine Finset.mem_sdiff.mpr ⟨?_, hnot_ball1 w₂ (hNsub hw₂N) hw₂_ne_w hw₂_nout⟩
    exact mem_ball.mpr ⟨hNsub hw₂N, 2, le_rfl,
      .step (hNsub hw₁N) hww₁ (.step (hNsub hw₂N) hw₁w₂ (.refl w₂))⟩
  have hw₂_not_s : w₂ ∉ outN D V s := fun hm =>
    completeFan_no_short_walk_T_to_N free fan hsT hw₂N (by omega : 1 < q)
      (.step (hNsub hw₂N) (mem_outN.mp hm).2 (.refl w₂))
  have hsub : insert w₂ (outN D V s) ⊆ bfs D V w 2 := insert_subset hw₂_mem2 hs_out_sub
  have hc := card_le_card hsub
  rw [card_insert_of_notMem hw₂_not_s, reg s (hTsub hsT)] at hc
  omega

/-- **Theorem B (All-`q` Stationary `L_2` Surplus Theorem):**
In EVERY `q`-free `(q + 1)`-out-regular digraph (`2 ≤ q`) with stationary probability measure `π`,
`(q + 1 : ℝ) ≤ ∑ v ∈ V, π v * (bfs D V v 2).card`! -/
theorem stationary_L2_ge {D : CH.Digraph} {V : Finset ℕ} {q : ℕ} {π : ℕ → ℝ}
    (hq2 : 2 ≤ q) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (hnn : ∀ v ∈ V, 0 ≤ π v) (hsum : ∑ v ∈ V, π v = 1)
    (hstat : ∀ v ∈ V, ((q + 1 : ℕ) : ℝ) * π v = ∑ u ∈ inN D V v, π u) :
    ((q + 1 : ℕ) : ℝ) ≤ ∑ v ∈ V, π v * ((bfs D V v 2).card : ℝ) := by
  classical
  let bad := V.filter (fun z => (bfs D V z 2).card < q + 1)
  let fam : Finset (Finset ℕ) := bad.image (fun z => outN D V z)
  have hfam_fan : ∀ N ∈ fam, ∃ T, IsCompleteFan D V q N T := by
    intro N hN
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hN
    obtain ⟨hzV, hzlt⟩ := mem_filter.mp hz
    exact ⟨bfs D V z 2, (bfs2_lt_implies_completeFan hq2 free hzV reg hzlt).1⟩
  have hfam_disj : (fam : Set (Finset ℕ)).PairwiseDisjoint id := by
    intro N₁ hN₁ N₂ hN₂ hne
    obtain ⟨T₁, fan₁⟩ := hfam_fan N₁ hN₁
    obtain ⟨T₂, fan₂⟩ := hfam_fan N₂ hN₂
    exact (completeFan_disjoint_or_eq hq2 free reg fan₁ fan₂).resolve_right hne
  let fanVerts := fam.biUnion id
  have hfan_sub : fanVerts ⊆ V := by
    intro w hw
    obtain ⟨N, hN, hwN⟩ := mem_biUnion.mp hw
    obtain ⟨T, fan⟩ := hfam_fan N hN
    exact fan.1 hwN
  have hfan_L2 : ∀ w ∈ fanVerts, q + 2 ≤ (bfs D V w 2).card := by
    intro w hw
    obtain ⟨N, hN, hwN⟩ := mem_biUnion.mp hw
    obtain ⟨T, fan⟩ := hfam_fan N hN
    exact completeFan_bfs2_ge_succ hq2 free reg fan hwN
  have hdisj_fb : Disjoint fanVerts bad := by
    apply disjoint_left.mpr
    intro w hwf hwb
    have h1 := hfan_L2 w hwf
    have h2 := (mem_filter.mp hwb).2
    omega
  -- Partition `bad` by `N ∈ fam`: `S N := bad.filter (fun z => outN D V z = N)`.
  let S : Finset ℕ → Finset ℕ := fun N => bad.filter (fun z => outN D V z = N)
  have hbad_eq : bad = fam.biUnion S := by
    ext z
    simp only [mem_biUnion, S, mem_filter, fam, mem_image]
    constructor
    · intro hz; exact ⟨outN D V z, ⟨z, hz, rfl⟩, hz, rfl⟩
    · rintro ⟨_, _, hz, _⟩; exact hz
  have hS_disj : (fam : Set (Finset ℕ)).PairwiseDisjoint S := by
    intro N₁ _ N₂ _ hne
    apply disjoint_left.mpr
    intro z hz1 hz2
    exact hne ((mem_filter.mp hz1).2.symm.trans (mem_filter.mp hz2).2)
  -- Key stationary bound for each `N ∈ fam`: `π(S N) ≤ π(N)` (in fact `(q+1) π(S N) ≤ q π(N)`).
  have hSN_le : ∀ N ∈ fam, ∑ z ∈ S N, π z ≤ ∑ w ∈ N, π w := by
    intro N hN
    obtain ⟨T, fan⟩ := hfam_fan N hN
    have hSN_disj_N : Disjoint (S N) N := by
      apply disjoint_left.mpr
      intro z hzS hzN
      exact disjoint_left.mp hdisj_fb (mem_biUnion.mpr ⟨N, hN, hzN⟩) (mem_filter.mp hzS).1
    have hrow : ∀ w ∈ N,
        (∑ z ∈ S N, π z) + (∑ x ∈ inN D N w, π x) ≤ ((q + 1 : ℕ) : ℝ) * π w := by
      intro w hw
      rw [hstat w (fan.1 hw)]
      have hsub1 : S N ⊆ inN D V w := by
        intro z hz
        obtain ⟨hzb, hout⟩ := mem_filter.mp hz
        have hzV := (mem_filter.mp hzb).1
        have hw_out : w ∈ outN D V z := by rw [hout]; exact hw
        exact mem_inN.mpr ⟨hzV, (mem_outN.mp hw_out).2⟩
      have hsub2 : inN D N w ⊆ inN D V w := fun x hx =>
        mem_inN.mpr ⟨fan.1 (mem_inN.mp hx).1, (mem_inN.mp hx).2⟩
      have hdisj12 : Disjoint (S N) (inN D N w) :=
        hSN_disj_N.mono_right (fun x hx => (mem_inN.mp hx).1)
      rw [← sum_union hdisj12]
      exact sum_le_sum_of_subset_of_nonneg (union_subset hsub1 hsub2)
        (fun u hu _ => hnn u (mem_inN.mp hu).1)
    have hsum_row := sum_le_sum hrow
    rw [sum_add_distrib, sum_const, fan.2.2.2.1, nsmul_eq_mul, ← mul_sum] at hsum_row
    have hswapN : ∑ w ∈ N, ∑ x ∈ inN D N w, π x = ∑ x ∈ N, π x := by
      have h1 : ∀ w ∈ N, ∑ x ∈ inN D N w, π x = ∑ x ∈ N, if D x w = true then π x else 0 := by
        intro w _; rw [← sum_filter]; rfl
      rw [sum_congr rfl h1, sum_comm]
      refine sum_congr rfl fun x hx => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have hflt : N.filter (fun w => D x w = true) = outN D N x := by ext w; simp [mem_outN]
      rw [hflt, (fan.2.2.2.2.2 x hx).1, Nat.cast_one, one_mul]
    rw [hswapN] at hsum_row
    have hq_pos : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnonnegN : 0 ≤ ∑ w ∈ N, π w := sum_nonneg fun w hw => hnn w (fan.1 hw)
    nlinarith only [hsum_row, hq_pos, hnonnegN]
  -- Pointwise lower bound on `π v * (|L_2(v)| - (q + 1))` across `fanVerts`, `bad`, and the rest.
  have hdiff_ge : 0 ≤ ∑ v ∈ V, π v * (((bfs D V v 2).card : ℝ) - ((q + 1 : ℕ) : ℝ)) := by
    have hsub_u : fanVerts ∪ bad ⊆ V := union_subset hfan_sub (filter_subset _ V)
    have hsplit : ∑ v ∈ V, π v * (((bfs D V v 2).card : ℝ) - ((q + 1 : ℕ) : ℝ)) =
        (∑ v ∈ fanVerts, π v * (((bfs D V v 2).card : ℝ) - ((q + 1 : ℕ) : ℝ))) +
        (∑ v ∈ bad, π v * (((bfs D V v 2).card : ℝ) - ((q + 1 : ℕ) : ℝ))) +
        (∑ v ∈ V \ (fanVerts ∪ bad), π v * (((bfs D V v 2).card : ℝ) - ((q + 1 : ℕ) : ℝ))) := by
      rw [← sum_union hdisj_fb, ← sum_sdiff hsub_u, add_comm]
    rw [hsplit]
    have hA : ∑ v ∈ fanVerts, π v ≤
        ∑ v ∈ fanVerts, π v * (((bfs D V v 2).card : ℝ) - ((q + 1 : ℕ) : ℝ)) := by
      refine sum_le_sum fun w hw => ?_
      have hge : (1 : ℝ) ≤ ((bfs D V w 2).card : ℝ) - ((q + 1 : ℕ) : ℝ) := by
        have h1 : ((q + 2 : ℕ) : ℝ) ≤ ((bfs D V w 2).card : ℝ) :=
          Nat.cast_le.mpr (hfan_L2 w hw)
        push_cast at h1 ⊢; linarith
      nlinarith only [hge, hnn w (hfan_sub hw)]
    have hB : -(∑ v ∈ bad, π v) ≤
        ∑ v ∈ bad, π v * (((bfs D V v 2).card : ℝ) - ((q + 1 : ℕ) : ℝ)) := by
      rw [← sum_neg_distrib]
      refine sum_le_sum fun z hz => ?_
      obtain ⟨hzV, hzlt⟩ := mem_filter.mp hz
      have hqeq : (bfs D V z 2).card = q := (bfs2_lt_implies_completeFan hq2 free hzV reg hzlt).2
      rw [hqeq]; push_cast; linarith
    have hC : 0 ≤ ∑ v ∈ V \ (fanVerts ∪ bad),
        π v * (((bfs D V v 2).card : ℝ) - ((q + 1 : ℕ) : ℝ)) := by
      refine sum_nonneg fun v hv => ?_
      obtain ⟨hvV, hnot⟩ := Finset.mem_sdiff.mp hv
      have hnotb : v ∉ bad := fun hb => hnot (mem_union_right _ hb)
      have hge : q + 1 ≤ (bfs D V v 2).card := by
        by_contra hlt; exact hnotb (mem_filter.mpr ⟨hvV, by omega⟩)
      exact mul_nonneg (hnn v hvV) (sub_nonneg.mpr (Nat.cast_le.mpr hge))
    have hcomp : ∑ v ∈ bad, π v ≤ ∑ v ∈ fanVerts, π v := by
      rw [hbad_eq, sum_biUnion hS_disj]
      change _ ≤ ∑ v ∈ fam.biUnion id, π v
      rw [sum_biUnion hfam_disj]
      exact sum_le_sum hSN_le
    linarith only [hA, hB, hC, hcomp]
  have hrew : ∑ v ∈ V, π v * (((bfs D V v 2).card : ℝ) - ((q + 1 : ℕ) : ℝ)) =
      (∑ v ∈ V, π v * ((bfs D V v 2).card : ℝ)) - ((q + 1 : ℕ) : ℝ) * (∑ v ∈ V, π v) := by
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, mul_comm _ ((q + 1 : ℕ) : ℝ)]
  rw [hrew, hsum, mul_one] at hdiff_ge
  linarith only [hdiff_ge]

/-! ### 4. Unconditional Analytic Proof of `CHdegAt 3 4` (`|V| ≥ 13`, All Digraphs!) -/

/-- **Unconditional Analytic `CHdegAt 3 4` (`q = 3, r = 4`, Non-Biregular Included!):**
Every nonempty `3`-free `4`-out-regular digraph has strictly more than `12` vertices (`|V| ≥ 13`).
Zero `RelV`, zero casework, zero finite computation, zero bi-regularity hypothesis! -/
theorem chdegAt_3_4_stationary {D : CH.Digraph} {V : Finset ℕ}
    (ne : V.Nonempty) (free : QFree D V 3)
    (reg : ∀ v ∈ V, (outN D V v).card = 4) :
    12 < V.card := by
  classical
  obtain ⟨π, hnn, hsum, hstat⟩ := exists_stationary_dist (by omega : 1 ≤ 4) ne reg
  have hA : (4 : ℝ) ≤ ∑ v ∈ V, π v * ((inN D V v).card : ℝ) :=
    stationary_inDeg_ge (by omega : 1 ≤ 4) reg hnn hsum hstat
  have hB : (4 : ℝ) ≤ ∑ v ∈ V, π v * ((bfs D V v 2).card : ℝ) := by
    simpa only [show (3 + 1 : ℕ) = 4 by rfl, Nat.cast_ofNat] using
      stationary_L2_ge (q := 3) (by decide) free reg hnn hsum hstat
  -- For every `u ∈ V`, `{u}`, `A(u) = {v ∈ V | u ∈ puncture(v, 2)}`, and `outN(u)` are pairwise disjoint!
  let A : ℕ → Finset ℕ := fun u => V.filter (fun v => u ∈ puncture D V v 2)
  have hrow : ∀ u ∈ V,
      π u + (∑ v ∈ A u, π v) + (∑ v ∈ outN D V u, π v) ≤ 1 := by
    intro u hu
    have hu_notA : u ∉ A u := by
      intro hm
      have hp := (mem_filter.mp hm).2
      obtain ⟨j, hj, hju⟩ := mem_biUnion.mp hp
      have hj1 := (mem_Icc.mp hj).1
      have hj2 := (mem_Icc.mp hj).2
      rw [bfs_pos (by omega)] at hju
      have hb := (Finset.mem_sdiff.mp hju).1
      obtain ⟨_, m, hm_le, w⟩ := mem_ball.mp hb
      have hm_pos : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        subst hm0
        have hnot := (Finset.mem_sdiff.mp hju).2
        exact hnot (mem_ball.mpr ⟨hu, 0, Nat.zero_le _, .refl u⟩)
      exact free u m hm_pos (by omega) w
    have hu_notOut : u ∉ outN D V u := fun hm =>
      loopfree free (by decide : 1 ≤ 3) hu (mem_outN.mp hm).2
    have hdisj_AO : Disjoint (A u) (outN D V u) := by
      apply disjoint_left.mpr
      intro v hvA hvOut
      have hvV := (mem_outN.mp hvOut).1
      have huv := (mem_outN.mp hvOut).2
      have hpu := (mem_filter.mp hvA).2
      obtain ⟨j, hj, hju⟩ := mem_biUnion.mp hpu
      have hj1 := (mem_Icc.mp hj).1
      have hj2 := (mem_Icc.mp hj).2
      rw [bfs_pos (by omega)] at hju
      obtain ⟨_, m, hm_le, w⟩ := mem_ball.mp (Finset.mem_sdiff.mp hju).1
      have hm_pos : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        subst hm0
        have heq : v = u := walk_zero_eq w
        subst heq
        exact hu_notOut hvOut
      exact free u (m + 1) (by omega) (by omega) (.step hvV huv w)
    have hsub : insert u (A u ∪ outN D V u) ⊆ V :=
      insert_subset hu (union_subset (filter_subset _ V) (fun v hv => (mem_outN.mp hv).1))
    have hle := sum_le_sum_of_subset_of_nonneg hsub (fun v hv _ => hnn v hv)
    rw [hsum, sum_insert (by simp [hu_notA, hu_notOut]), sum_union hdisj_AO] at hle
    linarith only [hle]
  have hsum_row := sum_le_sum hrow
  rw [sum_add_distrib, sum_add_distrib, hsum, sum_const, nsmul_eq_mul, mul_one] at hsum_row
  -- Swap `∑_u ∑_{v ∈ A u} π v = ∑_v π v * |puncture(v, 2)|`.
  have hswapA : ∑ u ∈ V, ∑ v ∈ A u, π v = ∑ v ∈ V, π v * ((puncture D V v 2).card : ℝ) := by
    have h1 : ∀ u ∈ V, ∑ v ∈ A u, π v = ∑ v ∈ V, if u ∈ puncture D V v 2 then π v else 0 := by
      intro u _; rw [← sum_filter]
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun v hv => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    congr 2
    have hsub : puncture D V v 2 ⊆ V := by
      intro u hu
      obtain ⟨j, _, hju⟩ := mem_biUnion.mp hu
      exact bfs_sub hv j hju
    have hflt : V.filter (fun u => u ∈ puncture D V v 2) = puncture D V v 2 := by
      ext u; simp only [mem_filter, and_iff_right_iff_imp]; exact fun hm => hsub hm
    rw [hflt]
  -- Swap `∑_u ∑_{v ∈ outN u} π v = ∑_v π v * |inN(v)|`.
  have hswapO : ∑ u ∈ V, ∑ v ∈ outN D V u, π v = ∑ v ∈ V, π v * ((inN D V v).card : ℝ) := by
    have h1 : ∀ u ∈ V, ∑ v ∈ outN D V u, π v = ∑ v ∈ V, if D u v = true then π v else 0 := by
      intro u _
      rw [← sum_filter]; rfl
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun v hv => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    rfl
  -- Expand `|puncture(v, 2)| = 4 + |bfs(v, 2)|`.
  have hpunc_eq : ∑ v ∈ V, π v * ((puncture D V v 2).card : ℝ) =
      4 + ∑ v ∈ V, π v * ((bfs D V v 2).card : ℝ) := by
    have hpt : ∀ v ∈ V, π v * ((puncture D V v 2).card : ℝ) =
        4 * π v + π v * ((bfs D V v 2).card : ℝ) := by
      intro v hv
      have hc : (puncture D V v 2).card = 4 + (bfs D V v 2).card := by
        rw [puncture_card, show Icc 1 2 = {1, 2} by decide, sum_pair (by decide : (1 : ℕ) ≠ 2),
            bfs_one_eq_outN free (by decide : 1 ≤ 3) hv, reg v hv]
      rw [hc, Nat.cast_add, Nat.cast_ofNat]; ring
    rw [sum_congr rfl hpt, sum_add_distrib, ← mul_sum, hsum, mul_one]
  rw [hswapA, hswapO, hpunc_eq] at hsum_row
  have h13 : (13 : ℝ) ≤ (V.card : ℝ) := by linarith only [hsum_row, hA, hB]
  have h13N : 13 ≤ V.card := by exact_mod_cast h13
  omega

end LeanCH.Subdiagonal

/-- info: 'LeanCH.Subdiagonal.stationary_inDeg_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.stationary_inDeg_ge
/-- info: 'LeanCH.Subdiagonal.stationary_L2_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.stationary_L2_ge
/-- info: 'LeanCH.Subdiagonal.chdegAt_3_4_stationary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.chdegAt_3_4_stationary
