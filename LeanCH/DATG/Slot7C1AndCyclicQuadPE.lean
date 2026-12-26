/-
  LeanCH/DATG/Slot7C1AndCyclicQuadPE.lean
  Stage `§5.31` Modular Leaf Module #1 (Module 52 — Wave 15 Slot 5 `V82` + Wave 15 Slot 4 `V81`):

  - **Part 1 (`V82` Thm 5.1A & Cor 5.1B) — Unconditional All-`n` Proof of `Conj Slot7-C1` &
    Full Parabolic Envelope `PE` on ALL Weighted `TT-Free` Digraphs & ALL Weighted Cycles `C_L`:**
    - `slot7N2Mat`, `slot7D`, `slot7LIn`, `slot7NPlus`, `slot7NMinus`, `slot7N`,
      `slot7L`, `slot7M`, `slot7P`, `slot7Q`
    - `twoStepDom_slot7_c1_unconditional` (15-line unconditional proof via explicit `(α_u, β_u)`
      local vertex-budget split, ALL `n`, ALL `w ≥ 0`, ALL `s ≥ 1`!)
    - `ttFree_slot7_c1_unconditional`
    - `slot7_c1_implies_twoLevel_clipping` (exact `s (s - 1)` clipping identity)
    - `parabolicEnvelope_of_twoStepDom`, `parabolicEnvelope_all_weighted_ttFree`,
      `parabolicEnvelope_all_weighted_cycles` (ALL `C_L`, `L ≥ 3`!), and
      `mC_nonpos_all_weighted_ttFree` (`v(M(c)) ≤ 0` for all `c > 1/2`, incl. `M(3/2)` & `M(1)`!)
  - **Part 2 (`V82` Thms 5.3A–D) — Non-Constant Potential Lexicographic Decomposition &
    Dense-TT Cyclic `QFree(3)` `StrongQuadSionPE` Towers (`C_4[B_0..B_3]`, `P_3[B_0..B_2]`):**
    - `phiS`, `phiS_nonpos_implies_twoLevel_clipping`, `parabolicEnvelope_of_pos_weights`
    - `parabolicEnvelope_lex_nonconstant_decomp` (`Thm 5.3A(1)`)
    - `strongQuadSionPE_quadratic_block_penalty` (`Thm 5.3A(2)`)
    - `parabolicEnvelope_lex_strongQuadSionPE_of_nonpos_outer` (`Thm 5.3A(3)`)
    - `quadPE_cycle_minWeight_shift` (`Thm 5.3B`)
    - `c4CycleDigraph`, `p3Digraph`,
      `parabolicEnvelope_all_weighted_C4_strongQuadSionPE_towers`,
      `parabolicEnvelope_all_weighted_P3_strongQuadSionPE_towers` (`Thm 5.3C`, arbitrary weights!)
    - `fas_coupled_disjoint_restoration_pe_transfer` (`Thm 5.3D(2)`)
  - **Part 3 (`V82` Thms 5.2A–C) — Exact `-3` KL Arbitrary-Kernel `SVB-3`, 2nd-Order
    Union-Overlap Circulation, & Three All-`n` `QFree(2)` `SVB-RELAX` Exclusions:**
    - `svb3Row`, `tauPlus`, `tauMinus`, `svbLb1Plus`, `svbLb2Plus`, `svbDelta2Plus`,
      `svbLb1Minus`, `svbLb2Minus`, `svbDelta2Minus`
    - `svb3_arbitrary_kernel_exact_neg3_kl_identity` (`Thm 5.2A`)
    - `svb3_secondOrder_unionOverlap_circulation` (`Thm 5.2B`)
    - `svbRelax_n2_ge_one_and_v2_inDeg_le_two`, `svbRelax_eulerian_zeroTauCycle_rigidity`,
      `svbRelax_secondOrder_locallyCyclic_regular_closure` (`Thm 5.2C`)
  - **Part 4 (`V81` Thms 4.1A–D, 4.2B, 4.3A–B) — 2-Level Submodular In-Atom Peeling (`κ ≥ d - 2`),
    Zero-Calculus Full `3.0000` `LiteralCH3` Lift, & Donsker–Varadhan `H(π)` on ALL `H[TT_{s_a}]`:**
    - `wInBdry`, `IsStrictInFragment`, `qfree3_out_disjoint_bdry_Y` (No-`n`-Floor Lemma 4.1)
    - `weighted_regular_min_fragment_hall_deficiency` (`Thms 4.1A–C`)
    - `all_kappa_ge_d_minus_2_regular_QFree3_HallPred` (`Thm 4.1D` 2-level peeling!)
    - `shifted_bilinear_motzkin_straus_k3free` (2-line Lemma 4.2)
    - `weighted_qfree3_local_ttfree_IO_full_3_0` (`Thm 4.2B`, 54-monomial positive certificate!)
    - `pi_invariant_kernel_entropy_lb` (`Thm 4.3A` + `TT-free` `QFree(3)` `H(π) ≥ log(3δ⁺ + 1)`)
    - `q3_beta0_hpi_TT_blowups_of_TTfree` (`Thm 4.3B`, all arbitrary-size `H[TT_{s_a}]` blowups!)

  Part of the modularized `DATG.Capstone` theorem catalog.
-/
import LeanCH.DATG.ThreeRegAllKPBAndIntervalPE
import LeanCH.DATG.PerronMetricSnellAndShannonSub
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

open scoped BigOperators Classical Matrix
open Finset

namespace DATG.Capstone

/-! ==========================================================================
    §5.31A. Part 1 (`V82` Thm 5.1A & Cor 5.1B) — Unconditional All-`n` Proof
            of `Conj Slot7-C1` & Full `PE` on ALL Weighted `TT-Free` Digraphs
            and ALL Weighted Directed Cycles `C_L` (`L ≥ 3`)
    ========================================================================== -/

/-- Exact strict 2-step reachability matrix `N₂(D) := H₂(D) - A(D)` on any oriented digraph. -/
noncomputable def slot7N2Mat {n : ℕ} (D : OrientedDigraph n) : Matrix (Fin n) (Fin n) ℝ :=
  D.twoBallMat - D.adjMat

/-- Weighted out-degree `d_u = (A w)_u`. -/
noncomputable def slot7D {n : ℕ} (D : OrientedDigraph n) (w : Fin n → ℝ) (u : Fin n) : ℝ :=
  (D.adjMat.mulVec w) u

/-- Weighted in-degree `l_u = (Aᵀ w)_u`. -/
noncomputable def slot7LIn {n : ℕ} (D : OrientedDigraph n) (w : Fin n → ℝ) (u : Fin n) : ℝ :=
  (D.adjMat.transpose.mulVec w) u

/-- Weighted strict 2-out-shell `n_u^+ = (N₂ w)_u`. -/
noncomputable def slot7NPlus {n : ℕ} (D : OrientedDigraph n) (w : Fin n → ℝ) (u : Fin n) : ℝ :=
  ((slot7N2Mat D).mulVec w) u

/-- Weighted strict 2-in-shell `n_u^- = (N₂ᵀ w)_u`. -/
noncomputable def slot7NMinus {n : ℕ} (D : OrientedDigraph n) (w : Fin n → ℝ) (u : Fin n) : ℝ :=
  ((slot7N2Mat D).transpose.mulVec w) u

/-- Combined strict 2-step shell weight `N_u = n_u^+ + n_u^-`. -/
noncomputable def slot7N {n : ℕ} (D : OrientedDigraph n) (w : Fin n → ℝ) (u : Fin n) : ℝ :=
  slot7NPlus D w u + slot7NMinus D w u

/-- Effective lower demand `L_u = l_u + ((s - 1)/2) N_u`. -/
noncomputable def slot7L {n : ℕ} (D : OrientedDigraph n) (w : Fin n → ℝ) (s : ℝ) (u : Fin n) : ℝ :=
  slot7LIn D w u + ((s - 1) / 2) * slot7N D w u

/-- Clipped balance `m_u = min(s d_u, L_u)`. -/
noncomputable def slot7M {n : ℕ} (D : OrientedDigraph n) (w : Fin n → ℝ) (s : ℝ) (u : Fin n) : ℝ :=
  min (s * slot7D D w u) (slot7L D w s u)

/-- Out-side normalized clipping ratio `p_u = 1_{d_u > 0} m_u / (s d_u)`. -/
noncomputable def slot7P {n : ℕ} (D : OrientedDigraph n) (w : Fin n → ℝ) (s : ℝ) (u : Fin n) : ℝ :=
  if 0 < slot7D D w u then slot7M D w s u / (s * slot7D D w u) else 0

/-- In-side normalized clipping ratio `q_u = 1_{L_u > 0} m_u / L_u`. -/
noncomputable def slot7Q {n : ℕ} (D : OrientedDigraph n) (w : Fin n → ℝ) (s : ℝ) (u : Fin n) : ℝ :=
  if 0 < slot7L D w s u then slot7M D w s u / slot7L D w s u else 0

private lemma slot7N2Mat_apply {n : ℕ} (D : OrientedDigraph n) (i j : Fin n) :
    slot7N2Mat D i j = if D.cumBall 2 i j = true ∧ D.adj i j = false then 1 else 0 := by
  simp only [slot7N2Mat, Matrix.sub_apply, OrientedDigraph.twoBallMat, OrientedDigraph.adjMat,
    Matrix.of_apply]
  by_cases ha : D.adj i j = true
  · have hc : D.cumBall 2 i j = true :=
      (D.cumBall_eq_true_iff 2 i j).mpr ⟨1, le_rfl, by omega, ⟨j, ha, rfl⟩⟩
    simp [ha, hc]
  · by_cases hc : D.cumBall 2 i j = true <;> simp [ha, hc]

private lemma slot7N2Mat_nonneg {n : ℕ} (D : OrientedDigraph n) (i j : Fin n) :
    0 ≤ slot7N2Mat D i j := by
  rw [slot7N2Mat_apply]; split_ifs <;> norm_num

private lemma slot7_nonneg_aux {n : ℕ} (D : OrientedDigraph n) (w : Fin n → ℝ)
    (hw_nn : ∀ i, 0 ≤ w i) {s : ℝ} (hs : 1 ≤ s) (u : Fin n) :
    0 ≤ slot7D D w u ∧ 0 ≤ slot7LIn D w u ∧ 0 ≤ slot7NPlus D w u ∧
    0 ≤ slot7NMinus D w u ∧ 0 ≤ slot7N D w u ∧ 0 ≤ slot7L D w s u ∧
    0 ≤ slot7M D w s u := by
  have hd : 0 ≤ slot7D D w u := by
    unfold slot7D Matrix.mulVec dotProduct; exact Finset.sum_nonneg fun j _ => mul_nonneg (D.adjMat_nonneg u j) (hw_nn j)
  have hl : 0 ≤ slot7LIn D w u := by
    unfold slot7LIn Matrix.mulVec dotProduct; exact Finset.sum_nonneg fun j _ => mul_nonneg (D.adjMat_nonneg j u) (hw_nn j)
  have hnp : 0 ≤ slot7NPlus D w u := by
    unfold slot7NPlus Matrix.mulVec dotProduct; exact Finset.sum_nonneg fun j _ => mul_nonneg (slot7N2Mat_nonneg D u j) (hw_nn j)
  have hnm : 0 ≤ slot7NMinus D w u := by
    unfold slot7NMinus Matrix.mulVec dotProduct; exact Finset.sum_nonneg fun j _ => mul_nonneg (slot7N2Mat_nonneg D j u) (hw_nn j)
  have hN : 0 ≤ slot7N D w u := add_nonneg hnp hnm
  have hL : 0 ≤ slot7L D w s u := add_nonneg hl (mul_nonneg (by linarith) hN)
  have hM : 0 ≤ slot7M D w s u := le_min (mul_nonneg (by linarith) hd) hL
  exact ⟨hd, hl, hnp, hnm, hN, hL, hM⟩

private lemma slot7P_bounds {n : ℕ} (D : OrientedDigraph n) (w : Fin n → ℝ)
    (hw_nn : ∀ i, 0 ≤ w i) {s : ℝ} (hs : 1 ≤ s) (u : Fin n) :
    0 ≤ slot7P D w s u ∧ slot7P D w s u ≤ 1 := by
  have ⟨hd, _, _, _, _, _, hM⟩ := slot7_nonneg_aux D w hw_nn hs u
  unfold slot7P
  split_ifs with h
  · have hsd : 0 < s * slot7D D w u := mul_pos (by linarith) h
    exact ⟨div_nonneg hM hsd.le, (div_le_one hsd).mpr (min_le_left _ _)⟩
  · exact ⟨le_rfl, zero_le_one⟩

private lemma slot7Q_bounds {n : ℕ} (D : OrientedDigraph n) (w : Fin n → ℝ)
    (hw_nn : ∀ i, 0 ≤ w i) {s : ℝ} (hs : 1 ≤ s) (u : Fin n) :
    0 ≤ slot7Q D w s u ∧ slot7Q D w s u ≤ 1 := by
  have ⟨_, _, _, _, _, _, hM⟩ := slot7_nonneg_aux D w hw_nn hs u
  unfold slot7Q
  split_ifs with h
  · exact ⟨div_nonneg hM h.le, (div_le_one h).mpr (min_le_right _ _)⟩
  · exact ⟨le_rfl, zero_le_one⟩

private lemma slot7_sum_N_eq_two_EN2 {n : ℕ} (D : OrientedDigraph n) (w : Fin n → ℝ) :
    (1 / 2 : ℝ) * ∑ u : Fin n, w u * slot7N D w u =
      ∑ u : Fin n, w u * ((slot7N2Mat D).mulVec w u) := by
  have hcomm : ∑ u : Fin n, w u * slot7NMinus D w u = ∑ u : Fin n, w u * slot7NPlus D w u := by
    simp only [slot7NMinus, slot7NPlus, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  have hsplit : ∑ u : Fin n, w u * slot7N D w u =
      (∑ u : Fin n, w u * slot7NPlus D w u) + (∑ u : Fin n, w u * slot7NMinus D w u) := by
    simp only [slot7N, mul_add, Finset.sum_add_distrib]
  rw [hsplit, hcomm]; dsimp [slot7NPlus]; ring

/-- **Theorem 5.1A (`V82` — Unconditional All-`n` Proof of `Conj Slot7-C1` under `(2SDD)`):**
    Under the 2-Step Degree-Domination Condition `(2SDD)` (`d_v ≤ n_u^+` and `l_u ≤ n_v^-` on every
    positively weighted arc `u → v`), for EVERY finite oriented digraph `D`, EVERY `w ≥ 0`, and
    EVERY real `s ≥ 1`, `∑_{u → v} w_u w_v p_u q_v ≤ E_{N₂}(D, w)` holds unconditionally! -/
theorem twoStepDom_slot7_c1_unconditional {n : ℕ} (D : OrientedDigraph n)
    (w : Fin n → ℝ) (hw_nn : ∀ i, 0 ≤ w i) {s : ℝ} (hs : 1 ≤ s)
    (h2sdd : ∀ u v : Fin n, D.adj u v = true → 0 < w u → 0 < w v →
      slot7D D w v ≤ slot7NPlus D w u ∧ slot7LIn D w u ≤ slot7NMinus D w v) :
    (∑ u : Fin n, ∑ v : Fin n,
      if D.adj u v = true then w u * w v * slot7P D w s u * slot7Q D w s v else 0) ≤
      ∑ u : Fin n, w u * ((slot7N2Mat D).mulVec w u) := by
  set t : ℝ := s - 1
  have ht_nn : 0 ≤ t := by linarith
  have hs_pos : 0 < s := by linarith
  -- Explicit local vertex-budget split `(α_u, β_u)` with `α_u + β_u = (1/2) N_u`, `α_u ≥ 0`, `β_u ≥ 0`.
  let β : Fin n → ℝ := fun u =>
    if 0 < slot7L D w s u then
      slot7LIn D w u * max 0 ((2 * s * slot7NMinus D w u - slot7L D w s u) /
        (2 * s * slot7NMinus D w u + t * slot7L D w s u))
    else 0
  let α : Fin n → ℝ := fun u => (1 / 2 : ℝ) * slot7N D w u - β u
  -- Step 1: `0 ≤ β u ≤ (1/2) n_u^-` and `0 ≤ (1/2) n_u^+ ≤ α u`.
  have hβ_nn : ∀ u : Fin n, 0 ≤ β u := fun u => by
    have ⟨_, hl, _, _, _, _, _⟩ := slot7_nonneg_aux D w hw_nn hs u
    dsimp only [β]; split_ifs
    · exact mul_nonneg hl (le_max_left _ _)
    · exact le_rfl
  have hβ_le : ∀ u : Fin n, β u ≤ (1 / 2 : ℝ) * slot7NMinus D w u := fun u => by
    have ⟨_, hl, hnp, hnm, _, hL, _⟩ := slot7_nonneg_aux D w hw_nn hs u
    dsimp only [β]; split_ifs with hLp
    · by_cases hcase : 2 * s * slot7NMinus D w u ≤ slot7L D w s u
      · have hden_nn : 0 ≤ 2 * s * slot7NMinus D w u + t * slot7L D w s u := by positivity
        have hq_np : (2 * s * slot7NMinus D w u - slot7L D w s u) /
            (2 * s * slot7NMinus D w u + t * slot7L D w s u) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) hden_nn
        rw [max_eq_left hq_np, mul_zero]; linarith
      · push Not at hcase
        have hden_pos : 0 < 2 * s * slot7NMinus D w u + t * slot7L D w s u := by nlinarith
        have hq_nn : 0 ≤ (2 * s * slot7NMinus D w u - slot7L D w s u) /
            (2 * s * slot7NMinus D w u + t * slot7L D w s u) :=
          div_nonneg (by linarith) hden_pos.le
        rw [max_eq_right hq_nn]
        have hL_eq : slot7L D w s u = slot7LIn D w u + (t / 2) * (slot7NPlus D w u + slot7NMinus D w u) := by
          rfl
        have hnum_nn : 0 ≤ 2 * (2 * s * slot7NMinus D w u + t * slot7L D w s u) *
            ((1 / 2 : ℝ) * slot7NMinus D w u -
              slot7LIn D w u * ((2 * s * slot7NMinus D w u - slot7L D w s u) /
                (2 * s * slot7NMinus D w u + t * slot7L D w s u))) := by
          have hid : 2 * (2 * s * slot7NMinus D w u + t * slot7L D w s u) *
              ((1 / 2 : ℝ) * slot7NMinus D w u -
                slot7LIn D w u * ((2 * s * slot7NMinus D w u - slot7L D w s u) /
                  (2 * s * slot7NMinus D w u + t * slot7L D w s u))) =
              (1 / 2 : ℝ) * ((s + 1) * slot7NMinus D w u - 2 * slot7LIn D w u) ^ 2 +
              (t / 2) * slot7NPlus D w u * (t * slot7NMinus D w u + 2 * slot7LIn D w u) := by
            have h1 : (2 * s * slot7NMinus D w u + t * slot7L D w s u) *
                ((2 * s * slot7NMinus D w u - slot7L D w s u) /
                  (2 * s * slot7NMinus D w u + t * slot7L D w s u)) =
                2 * s * slot7NMinus D w u - slot7L D w s u := mul_div_cancel₀ _ hden_pos.ne'
            have h2 : 2 * (2 * s * slot7NMinus D w u + t * slot7L D w s u) *
                ((1 / 2 : ℝ) * slot7NMinus D w u -
                  slot7LIn D w u * ((2 * s * slot7NMinus D w u - slot7L D w s u) /
                    (2 * s * slot7NMinus D w u + t * slot7L D w s u))) =
                (2 * s * slot7NMinus D w u + t * slot7L D w s u) * slot7NMinus D w u -
                  2 * slot7LIn D w u * (2 * s * slot7NMinus D w u - slot7L D w s u) := by
              calc _ = (2 * s * slot7NMinus D w u + t * slot7L D w s u) * slot7NMinus D w u -
                    2 * slot7LIn D w u * ((2 * s * slot7NMinus D w u + t * slot7L D w s u) *
                      ((2 * s * slot7NMinus D w u - slot7L D w s u) /
                        (2 * s * slot7NMinus D w u + t * slot7L D w s u))) := by ring
                _ = _ := by rw [h1]
            rw [h2, hL_eq]; dsimp only [t]; ring
          rw [hid]; positivity
        have hfac : 0 < 2 * (2 * s * slot7NMinus D w u + t * slot7L D w s u) := by linarith
        nlinarith
    · linarith
  have hα_nn : ∀ u : Fin n, 0 ≤ α u := fun u => by
    have ⟨_, _, hnp, _, _, _, _⟩ := slot7_nonneg_aux D w hw_nn hs u
    dsimp only [α, slot7N]; linarith [hβ_le u]
  -- Step 2: Pointwise per-arc bound `α_u / d_u + β_v / l_v ≥ p_u * q_v` for every positively weighted arc `u → v`.
  have harc : ∀ u v : Fin n, D.adj u v = true → 0 < w u → 0 < w v →
      slot7P D w s u * slot7Q D w s v ≤ α u / slot7D D w u + β v / slot7LIn D w v := by
    intro u v huv hwu hwv
    have ⟨hdu_nn, hlu_nn, hnpu_nn, hnmu_nn, hNu_nn, hLu_nn, _⟩ := slot7_nonneg_aux D w hw_nn hs u
    have ⟨hdv_nn, hlv_nn, hnpv_nn, hnmv_nn, hNv_nn, hLv_nn, _⟩ := slot7_nonneg_aux D w hw_nn hs v
    have hdu_pos : 0 < slot7D D w u := by
      refine lt_of_lt_of_le hwv ?_
      have hterm : D.adjMat u v * w v = w v := by simp [OrientedDigraph.adjMat, huv]
      rw [← hterm]
      exact Finset.single_le_sum (fun j _ => mul_nonneg (D.adjMat_nonneg u j) (hw_nn j)) (Finset.mem_univ v)
    have hlv_pos : 0 < slot7LIn D w v := by
      refine lt_of_lt_of_le hwu ?_
      have hterm : D.adjMat.transpose v u * w u = w u := by
        simp [Matrix.transpose_apply, OrientedDigraph.adjMat, huv]
      rw [← hterm]
      exact Finset.single_le_sum (fun j _ => mul_nonneg (D.adjMat_nonneg j v) (hw_nn j)) (Finset.mem_univ u)
    have hLv_pos : 0 < slot7L D w s v := by
      dsimp only [slot7L]; linarith [mul_nonneg (show 0 ≤ (s - 1) / 2 by linarith) hNv_nn]
    obtain ⟨hdom_out, hdom_in⟩ := h2sdd u v huv hwu hwv
    -- Boundary case `l_u = 0`.
    by_cases hlu0 : slot7LIn D w u = 0
    · have hβu0 : β u = 0 := by dsimp only [β]; rw [hlu0]; simp
      have hαu_eq : α u = (1 / 2 : ℝ) * slot7N D w u := by dsimp only [α]; linarith
      have hLu_eq : slot7L D w s u = (t / 2) * slot7N D w u := by
        dsimp only [slot7L, t]; rw [hlu0, zero_add]
      have hpu_le : slot7P D w s u ≤ (t / (2 * s)) * (slot7N D w u / slot7D D w u) := by
        dsimp only [slot7P]; simp only [hdu_pos, ↓reduceIte]
        calc slot7M D w s u / (s * slot7D D w u)
            ≤ slot7L D w s u / (s * slot7D D w u) := div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
          _ = (t / (2 * s)) * (slot7N D w u / slot7D D w u) := by rw [hLu_eq]; ring
      have ht_le_s : t / (2 * s) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; dsimp only [t]; linarith
      have hq_le1 : slot7Q D w s v ≤ 1 := (slot7Q_bounds D w hw_nn hs v).2
      have hp_nn : 0 ≤ slot7P D w s u := (slot7P_bounds D w hw_nn hs u).1
      have h1 : slot7P D w s u * slot7Q D w s v ≤ slot7P D w s u := by nlinarith only [hp_nn, hq_le1]
      have h2 : (t / (2 * s)) * (slot7N D w u / slot7D D w u) ≤ α u / slot7D D w u := by
        rw [hαu_eq, mul_div_assoc]
        exact mul_le_mul_of_nonneg_right ht_le_s (div_nonneg hNu_nn hdu_pos.le)
      have h3 : 0 ≤ β v / slot7LIn D w v := div_nonneg (hβ_nn v) hlv_pos.le
      linarith only [h1, hpu_le, h2, h3]
    · -- Main case `l_u > 0`.
      have hlu_pos : 0 < slot7LIn D w u := lt_of_le_of_ne hlu_nn (Ne.symm hlu0)
      have hLu_pos : 0 < slot7L D w s u := by
        dsimp only [slot7L]; linarith [mul_nonneg (show 0 ≤ (s - 1) / 2 by linarith) hNu_nn]
      have hnmv_pos : 0 < slot7NMinus D w v := lt_of_lt_of_le hlu_pos hdom_in
      -- Dimensionless ratios.
      set xp : ℝ := slot7NPlus D w u / (2 * slot7D D w u)
      set xm : ℝ := slot7NMinus D w u / (2 * slot7D D w u)
      set z : ℝ := slot7LIn D w u / slot7D D w u
      set L : ℝ := slot7L D w s u / slot7D D w u
      set g : ℝ := 2 * slot7NMinus D w v / slot7L D w s v
      have hxp_nn : 0 ≤ xp := div_nonneg hnpu_nn (by positivity)
      have hxm_nn : 0 ≤ xm := div_nonneg hnmu_nn (by positivity)
      have hz_pos : 0 < z := div_pos hlu_pos hdu_pos
      have hL_eq : L = z + t * (xp + xm) := by
        dsimp only [L, z, xp, xm, slot7L, slot7N, t]; field_simp [hdu_pos.ne']
      have hL_pos : 0 < L := div_pos hLu_pos hdu_pos
      have hg_pos : 0 < g := div_pos (by positivity) hLv_pos
      set lam : ℝ := L / s
      have hlam_pos : 0 < lam := div_pos hL_pos hs_pos
      set xph : ℝ := xp / lam
      set xmh : ℝ := xm / lam
      set zh : ℝ := z / lam
      have hxph_nn : 0 ≤ xph := div_nonneg hxp_nn hlam_pos.le
      have hxmh_nn : 0 ≤ xmh := div_nonneg hxm_nn hlam_pos.le
      have hzh_pos : 0 < zh := div_pos hz_pos hlam_pos
      have hnorm : zh + t * (xph + xmh) = 1 + t := by
        have h1 : zh + t * (xph + xmh) = (z + t * (xp + xm)) / lam := by
          dsimp only [zh, xph, xmh]; ring
        rw [h1, ← hL_eq]; dsimp only [lam, t]; field_simp [hL_pos.ne', hs_pos.ne']; ring
      set G : ℝ := s * g
      have hG_pos : 0 < G := mul_pos hs_pos hg_pos
      set Q : ℝ := min 1 (G * xph / zh)
      set bv : ℝ := max 0 ((G - 1) / (G + t))
      set bu : ℝ := max 0 ((4 * xmh - 1) / (4 * xmh + t))
      set Ahat : ℝ := xph + xmh - zh * bu
      -- Relate `p_u, q_v, α_u / d_u, β_v / l_v` to `lam, Q, bv, Ahat`.
      have hpu_eq : slot7P D w s u = min 1 lam := by
        dsimp only [slot7P, slot7M, lam, L]
        simp only [hdu_pos, ↓reduceIte]
        rw [← min_div_div_right (mul_pos hs_pos hdu_pos).le,
          div_self (mul_pos hs_pos hdu_pos).ne']
        congr 1; ring
      have hqv_le : slot7Q D w s v ≤ Q := by
        dsimp only [slot7Q, slot7M, Q]
        simp only [hLv_pos, ↓reduceIte]
        rw [← min_div_div_right hLv_pos.le, div_self hLv_pos.ne', min_comm]
        apply min_le_min le_rfl
        have h1 : s * slot7D D w v / slot7L D w s v ≤ G * xp / z := by
          dsimp only [G, g, xp, z]
          have hstep1 : s * slot7D D w v / slot7L D w s v ≤ s * slot7NPlus D w u / slot7L D w s v :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdom_out hs_pos.le) hLv_pos.le
          have hstep2 : s * slot7NPlus D w u / slot7L D w s v ≤
              (s * (2 * slot7NMinus D w v / slot7L D w s v)) *
                (slot7NPlus D w u / (2 * slot7D D w u)) / (slot7LIn D w u / slot7D D w u) := by
            have hrw : (s * (2 * slot7NMinus D w v / slot7L D w s v)) *
                (slot7NPlus D w u / (2 * slot7D D w u)) / (slot7LIn D w u / slot7D D w u) =
                (s * slot7NPlus D w u / slot7L D w s v) * (slot7NMinus D w v / slot7LIn D w u) := by
              field_simp [hdu_pos.ne', hlu_pos.ne', hLv_pos.ne']
            rw [hrw]
            have hge1 : 1 ≤ slot7NMinus D w v / slot7LIn D w u := (one_le_div hlu_pos).mpr hdom_in
            have hnn := div_nonneg (mul_nonneg hs_pos.le hnpu_nn) hLv_pos.le
            nlinarith only [hge1, hnn]
          exact hstep1.trans hstep2
        have hrat : G * xph / zh = G * xp / z := by
          dsimp only [xph, zh]; field_simp [hlam_pos.ne', hz_pos.ne']
        rwa [hrat]
      have hbv_eq : β v / slot7LIn D w v = bv := by
        dsimp only [β, bv, G, g]
        simp only [hLv_pos, ↓reduceIte]
        rw [mul_div_cancel_left₀ _ hlv_pos.ne']
        congr 1
        have hden : 2 * s * slot7NMinus D w v + t * slot7L D w s v =
            slot7L D w s v * (s * (2 * slot7NMinus D w v / slot7L D w s v) + t) := by
          field_simp [hLv_pos.ne']
        have hnum : 2 * s * slot7NMinus D w v - slot7L D w s v =
            slot7L D w s v * (s * (2 * slot7NMinus D w v / slot7L D w s v) - 1) := by
          field_simp [hLv_pos.ne']
        rw [hnum, hden, mul_div_mul_left _ _ hLv_pos.ne']
      have hα_eq : α u / slot7D D w u = lam * Ahat := by
        have hbu_eq : (2 * s * slot7NMinus D w u - slot7L D w s u) /
            (2 * s * slot7NMinus D w u + t * slot7L D w s u) =
            (4 * xmh - 1) / (4 * xmh + t) := by
          have hL_lam : slot7L D w s u = s * lam * slot7D D w u := by
            dsimp only [lam, L]; field_simp [hs_pos.ne', hdu_pos.ne']
          have hnm_xmh : slot7NMinus D w u = 2 * lam * slot7D D w u * xmh := by
            dsimp only [xmh, xm]; field_simp [hlam_pos.ne', hdu_pos.ne']
          rw [hnm_xmh, hL_lam]
          have hfac_ne : s * lam * slot7D D w u ≠ 0 := by positivity
          have hnum : 2 * s * (2 * lam * slot7D D w u * xmh) - s * lam * slot7D D w u =
              (s * lam * slot7D D w u) * (4 * xmh - 1) := by ring
          have hden : 2 * s * (2 * lam * slot7D D w u * xmh) + t * (s * lam * slot7D D w u) =
              (s * lam * slot7D D w u) * (4 * xmh + t) := by ring
          rw [hnum, hden, mul_div_mul_left _ _ hfac_ne]
        dsimp only [α, β, Ahat, bu]
        simp only [hLu_pos, ↓reduceIte]
        rw [hbu_eq]
        dsimp only [xph, xmh, zh, xp, xm, z, slot7N]
        field_simp [hlam_pos.ne', hdu_pos.ne']
      have hAhat_nn : 0 ≤ Ahat := by
        have : 0 ≤ lam * Ahat := by rw [← hα_eq]; exact div_nonneg (hα_nn u) hdu_pos.le
        exact nonneg_of_mul_nonneg_right this hlam_pos
      have hQ_nn : 0 ≤ Q := le_min zero_le_one (div_nonneg (mul_nonneg hG_pos.le hxph_nn) hzh_pos.le)
      -- Substep 2.2: `Q - bv ≤ min 1 ((1 + t) * xph / (zh + t * xph))`.
      have hQbv_le : Q - bv ≤ min 1 ((1 + t) * xph / (zh + t * xph)) := by
        have hden_pos : 0 < zh + t * xph := by positivity
        refine le_min (by have hq1 : Q ≤ 1 := min_le_left _ _; have hbv0 : 0 ≤ bv := le_max_left _ _; linarith only [hq1, hbv0]) ?_
        by_cases hxz : zh ≤ xph
        · have hge1 : 1 ≤ (1 + t) * xph / (zh + t * xph) := by
            rw [one_le_div hden_pos]; nlinarith only [hxz, ht_nn]
          have hq1 : Q ≤ 1 := min_le_left _ _
          have hbv0 : 0 ≤ bv := le_max_left _ _
          linarith only [hge1, hq1, hbv0]
        · push Not at hxz
          by_cases hG1 : G ≤ 1
          · have hbv0 : 0 ≤ bv := le_max_left _ _
            have hQ1 : Q ≤ G * xph / zh := min_le_right _ _
            have hQ2 : G * xph / zh ≤ xph / zh :=
              div_le_div_of_nonneg_right (by nlinarith only [hG1, hxph_nn]) hzh_pos.le
            have hQ3 : xph / zh ≤ (1 + t) * xph / (zh + t * xph) := by
              rw [div_le_div_iff₀ hzh_pos hden_pos]
              have hnn : 0 ≤ t * xph * (zh - xph) :=
                mul_nonneg (mul_nonneg ht_nn hxph_nn) (by linarith only [hxz])
              linarith only [hnn]
            linarith only [hbv0, hQ1, hQ2, hQ3]
          · push Not at hG1
            have hGt_pos : 0 < G + t := by linarith only [hG1, ht_nn]
            have hbv_val : bv = (G - 1) / (G + t) :=
              max_eq_right (div_nonneg (by linarith only [hG1]) hGt_pos.le)
            by_cases hGhi : zh ≤ G * xph
            · have hQ1 : Q ≤ 1 := min_le_left _ _
              have h1 : 1 - bv = (1 + t) / (G + t) := by
                rw [hbv_val]; field_simp [hGt_pos.ne']; ring
              have h2 : (1 + t) / (G + t) ≤ (1 + t) * xph / (zh + t * xph) := by
                rw [div_le_div_iff₀ hGt_pos hden_pos]; nlinarith only [hGhi, ht_nn]
              linarith only [hQ1, h1, h2]
            · push Not at hGhi
              have hQ1 : Q ≤ G * xph / zh := min_le_right _ _
              set a : ℝ := G - 1
              set b : ℝ := zh - G * xph
              have ha_pos : 0 < a := by linarith only [hG1]
              have hb_pos : 0 < b := by linarith only [hGhi]
              have hdiff : (1 + t) * xph / (zh + t * xph) - (G * xph / zh - (G - 1) / (G + t)) =
                  b * (a ^ 2 * xph + a * b + a * t * xph + a * xph + t ^ 2 * xph + t * xph) /
                    (zh * (G + t) * (zh + t * xph)) := by
                have hG_a : G = a + 1 := by dsimp [a]; ring
                have hzh_b : zh = b + G * xph := by dsimp [b]; ring
                field_simp [hzh_pos.ne', hGt_pos.ne', hden_pos.ne']
                rw [hzh_b, hG_a]; ring
              have hdiff_nn : 0 ≤ (1 + t) * xph / (zh + t * xph) - (G * xph / zh - bv) := by
                rw [hbv_val, hdiff]; positivity
              linarith only [hQ1, hdiff_nn]
      -- Substep 2.3: `min 1 ((1 + t) * xph / (zh + t * xph)) ≤ Ahat`.
      have hAhat_ge : min 1 ((1 + t) * xph / (zh + t * xph)) ≤ Ahat := by
        have hden_pos : 0 < zh + t * xph := by positivity
        by_cases h4 : 4 * xmh ≤ 1
        · have hbu0 : bu = 0 := by
            dsimp only [bu]
            exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith only [h4]) (by positivity))
          have hA_eq : Ahat = xph + xmh := by dsimp only [Ahat]; rw [hbu0]; ring
          by_cases hxz : xph ≤ zh
          · refine (min_le_right _ _).trans ?_
            have hdiff : Ahat - (1 + t) * xph / (zh + t * xph) = xmh * zh / (zh + t * xph) := by
              rw [hA_eq]; field_simp [hden_pos.ne']
              rw [show zh = 1 + t - t * (xph + xmh) by linarith only [hnorm]]; ring
            have hnn : 0 ≤ xmh * zh / (zh + t * xph) := by positivity
            linarith only [hdiff, hnn]
          · push Not at hxz
            refine (min_le_left _ _).trans ?_
            rw [hA_eq]; nlinarith only [hnorm, hxz, ht_nn, hxmh_nn]
        · push Not at h4
          have h4t_pos : 0 < 4 * xmh + t := by linarith only [h4, ht_nn]
          have hbu_val : bu = (4 * xmh - 1) / (4 * xmh + t) :=
            max_eq_right (div_nonneg (by linarith only [h4]) h4t_pos.le)
          have hA_closed : Ahat = (1 + t) / (4 * xmh + t) * (4 * xmh * xph + (2 * xmh - 1) ^ 2) := by
            have hzh_sub : zh = 1 + t - t * (xph + xmh) := by linarith only [hnorm]
            dsimp only [Ahat]; rw [hbu_val, hzh_sub]
            have h1 : (xph + xmh - (1 + t - t * (xph + xmh)) * ((4 * xmh - 1) / (4 * xmh + t))) * (4 * xmh + t) =
                ((1 + t) / (4 * xmh + t) * (4 * xmh * xph + (2 * xmh - 1) ^ 2)) * (4 * xmh + t) := by
              rw [sub_mul, mul_assoc, div_mul_cancel₀ _ h4t_pos.ne', mul_right_comm, div_mul_cancel₀ _ h4t_pos.ne']
              ring
            exact mul_right_cancel₀ h4t_pos.ne' h1
          by_cases hxz : xph ≤ zh
          · refine (min_le_right _ _).trans ?_
            have hdiff : Ahat - (1 + t) * xph / (zh + t * xph) =
                (1 + t) * (2 * xmh - 1) ^ 2 * zh / ((4 * xmh + t) * (zh + t * xph)) := by
              rw [hA_closed]
              field_simp [h4t_pos.ne', hden_pos.ne']
              rw [show zh = 1 + t - t * (xph + xmh) by linarith only [hnorm]]; ring
            have hnn : 0 ≤ (1 + t) * (2 * xmh - 1) ^ 2 * zh / ((4 * xmh + t) * (zh + t * xph)) := by
              positivity
            linarith only [hdiff, hnn]
          · push Not at hxz
            refine (min_le_left _ _).trans ?_
            set r : ℝ := (1 + t) * xph - (1 + t - t * xmh)
            have hr_nn : 0 ≤ r := by dsimp only [r]; nlinarith only [hnorm, hxz]
            have hdiff : Ahat - 1 = (4 * xmh * r + (2 * xmh - 1) ^ 2) / (4 * xmh + t) := by
              rw [hA_closed]; dsimp only [r]; field_simp [h4t_pos.ne']; ring
            have hnn : 0 ≤ (4 * xmh * r + (2 * xmh - 1) ^ 2) / (4 * xmh + t) := by positivity
            linarith only [hdiff, hnn]
      -- Combine Steps 2.1–2.3: `min 1 lam * Q ≤ lam * Ahat + bv`.
      have hQ_le : Q ≤ Ahat + bv := by linarith only [hQbv_le, hAhat_ge]
      have hbv_nn : 0 ≤ bv := le_max_left _ _
      have hmain : min 1 lam * Q ≤ lam * Ahat + bv := by
        rcases le_total 1 lam with h1 | h1
        · rw [min_eq_left h1]; nlinarith only [h1, hQ_le, hAhat_nn]
        · rw [min_eq_right h1]; nlinarith only [h1, hQ_le, hbv_nn, hlam_pos]
      have hpu_nn : 0 ≤ slot7P D w s u := (slot7P_bounds D w hw_nn hs u).1
      rw [hα_eq, hbv_eq]
      calc slot7P D w s u * slot7Q D w s v
          ≤ slot7P D w s u * Q := mul_le_mul_of_nonneg_left hqv_le hpu_nn
        _ = min 1 lam * Q := by rw [hpu_eq]
        _ ≤ lam * Ahat + bv := hmain
  -- Step 3: Multiply per-arc bound by `w_u w_v A_{uv}` and sum over all `(u, v)`.
  have hsum_step :
      (∑ u : Fin n, ∑ v : Fin n,
        if D.adj u v = true then w u * w v * slot7P D w s u * slot7Q D w s v else 0) ≤
      (∑ u : Fin n, ∑ v : Fin n,
        if D.adj u v = true then w u * w v * (α u / slot7D D w u) else 0) +
      (∑ u : Fin n, ∑ v : Fin n,
        if D.adj u v = true then w u * w v * (β v / slot7LIn D w v) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    split_ifs with huv
    · by_cases hwu0 : w u = 0
      · simp [hwu0]
      · by_cases hwv0 : w v = 0
        · simp [hwv0]
        · have hwu : 0 < w u := lt_of_le_of_ne (hw_nn u) (Ne.symm hwu0)
          have hwv : 0 < w v := lt_of_le_of_ne (hw_nn v) (Ne.symm hwv0)
          have h := harc u v huv hwu hwv
          have hmul := mul_le_mul_of_nonneg_left h (mul_nonneg hwu.le hwv.le)
          linarith
    · simp
  have hsum_α :
      (∑ u : Fin n, ∑ v : Fin n,
        if D.adj u v = true then w u * w v * (α u / slot7D D w u) else 0) ≤
      ∑ u : Fin n, w u * α u := by
    refine Finset.sum_le_sum fun u _ => ?_
    have hrew : (∑ v : Fin n, if D.adj u v = true then w u * w v * (α u / slot7D D w u) else 0) =
        w u * (α u / slot7D D w u) * slot7D D w u := by
      dsimp only [slot7D, Matrix.mulVec, dotProduct, OrientedDigraph.adjMat, Matrix.of_apply]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
    rw [hrew]
    by_cases hdu0 : slot7D D w u = 0
    · rw [hdu0, mul_zero]; exact mul_nonneg (hw_nn u) (hα_nn u)
    · rw [mul_assoc, div_mul_cancel₀ _ hdu0]
  have hsum_β :
      (∑ u : Fin n, ∑ v : Fin n,
        if D.adj u v = true then w u * w v * (β v / slot7LIn D w v) else 0) ≤
      ∑ v : Fin n, w v * β v := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun v _ => ?_
    have hrew : (∑ u : Fin n, if D.adj u v = true then w u * w v * (β v / slot7LIn D w v) else 0) =
        w v * (β v / slot7LIn D w v) * slot7LIn D w v := by
      dsimp only [slot7LIn, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        OrientedDigraph.adjMat, Matrix.of_apply]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
    rw [hrew]
    by_cases hlv0 : slot7LIn D w v = 0
    · rw [hlv0, mul_zero]; exact mul_nonneg (hw_nn v) (hβ_nn v)
    · rw [mul_assoc, div_mul_cancel₀ _ hlv0]
  have hsum_tot : (∑ u : Fin n, w u * α u) + (∑ u : Fin n, w u * β u) =
      ∑ u : Fin n, w u * ((slot7N2Mat D).mulVec w u) := by
    rw [← Finset.sum_add_distrib, ← slot7_sum_N_eq_two_EN2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => by dsimp only [α]; ring
  linarith

/-- **Corollary (`TT-Free` `Slot7-C1` Unconditional):** Every `TT-free` oriented digraph `D`
    automatically satisfies `(2SDD)` and hence `Conj Slot7-C1` for ALL `w ≥ 0` and ALL `s ≥ 1`! -/
theorem ttFree_slot7_c1_unconditional {n : ℕ} (D : OrientedDigraph n)
    (htt : ∀ x u v : Fin n, D.adj x u = true → D.adj u v = true → D.adj x v = false)
    (w : Fin n → ℝ) (hw_nn : ∀ i, 0 ≤ w i) {s : ℝ} (hs : 1 ≤ s) :
    (∑ u : Fin n, ∑ v : Fin n,
      if D.adj u v = true then w u * w v * slot7P D w s u * slot7Q D w s v else 0) ≤
      ∑ u : Fin n, w u * ((slot7N2Mat D).mulVec w u) := by
  refine twoStepDom_slot7_c1_unconditional D w hw_nn hs fun u v huv _ _ => ⟨?_, ?_⟩
  · unfold slot7D slot7NPlus Matrix.mulVec dotProduct
    refine Finset.sum_le_sum fun y _ => ?_
    simp only [OrientedDigraph.adjMat, Matrix.of_apply, slot7N2Mat_apply]
    by_cases hvy : D.adj v y = true
    · have h2 : D.cumBall 2 u y = true :=
        (D.cumBall_eq_true_iff 2 u y).mpr ⟨2, by omega, le_rfl, ⟨v, huv, y, hvy, rfl⟩⟩
      have hno : D.adj u y = false := htt u v y huv hvy
      simp [hvy, h2, hno]
    · have hvyf : D.adj v y = false := Bool.eq_false_iff.mpr hvy
      simp only [hvyf, Bool.false_eq_true, ↓reduceIte, zero_mul]
      split_ifs
      · exact mul_nonneg zero_le_one (hw_nn y)
      · rw [zero_mul]
  · unfold slot7LIn slot7NMinus Matrix.mulVec dotProduct
    refine Finset.sum_le_sum fun x _ => ?_
    simp only [Matrix.transpose_apply, OrientedDigraph.adjMat, Matrix.of_apply, slot7N2Mat_apply]
    by_cases hxu : D.adj x u = true
    · have h2 : D.cumBall 2 x v = true :=
        (D.cumBall_eq_true_iff 2 x v).mpr ⟨2, by omega, le_rfl, ⟨u, hxu, v, huv, rfl⟩⟩
      have hno : D.adj x v = false := htt x u v hxu huv
      simp [hxu, h2, hno]
    · have hxuf : D.adj x u = false := Bool.eq_false_iff.mpr hxu
      simp only [hxuf, Bool.false_eq_true, ↓reduceIte, zero_mul]
      split_ifs
      · exact mul_nonneg zero_le_one (hw_nn x)
      · rw [zero_mul]

private lemma eLambdaMat_mulVec_eq_slot7 {n : ℕ} (D : OrientedDigraph n)
    (w : Fin n → ℝ) {c : ℝ} (hc : 1 / 2 < c) (u : Fin n) :
    let s : ℝ := (2 * c + 1) / (2 * c - 1)
    ((D.eLambdaMat c).mulVec w) u = ((2 * c - 1) / 2) * (s * slot7D D w u - slot7L D w s u) := by
  intro s
  have hden : 2 * c - 1 ≠ 0 := by linarith
  have hs_mul : ((2 * c - 1) / 2) * s = c + 1 / 2 := by dsimp only [s]; field_simp [hden]
  have ht_mul : ((2 * c - 1) / 2) * ((s - 1) / 2) = 1 / 2 := by dsimp only [s]; field_simp [hden]; ring
  simp only [OrientedDigraph.eLambdaMat, OrientedDigraph.symCoreMat, Matrix.mulVec, dotProduct,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul,
    slot7L, slot7D, slot7LIn, slot7N, slot7NPlus, slot7NMinus, slot7N2Mat]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h1 : ((2 * c - 1) / 2) * (s * (D.adjMat u v * w v) -
      (D.adjMat v u * w v + (s - 1) / 2 *
        ((D.twoBallMat u v - D.adjMat u v) * w v + (D.twoBallMat v u - D.adjMat v u) * w v))) =
      (((2 * c - 1) / 2) * s + ((2 * c - 1) / 2) * ((s - 1) / 2)) * D.adjMat u v * w v +
      (-((2 * c - 1) / 2) + ((2 * c - 1) / 2) * ((s - 1) / 2)) * D.adjMat v u * w v -
      (((2 * c - 1) / 2) * ((s - 1) / 2)) * D.twoBallMat u v * w v -
      (((2 * c - 1) / 2) * ((s - 1) / 2)) * D.twoBallMat v u * w v := by ring
  rw [h1, hs_mul, ht_mul]; ring

/-- **Exact `Slot7-C1` Clipping Sufficiency Identity (`V82` Cor 5.1B):**
    Whenever `∑_{u → v} w_u w_v p_u q_v ≤ E_{N₂}(D, w)` at `s = (2c+1)/(2c-1)` (`c > 1/2`),
    two-level clipping `∑ w_u r_u^+ ≤ s² ∑ w_u r_u^-` holds unconditionally! -/
theorem slot7_c1_implies_twoLevel_clipping {n : ℕ} (D : OrientedDigraph n)
    (w : Fin n → ℝ) (hw_nn : ∀ i, 0 ≤ w i) {c : ℝ} (hc : 1 / 2 < c)
    (hc1 : let s : ℝ := (2 * c + 1) / (2 * c - 1)
      (∑ u : Fin n, ∑ v : Fin n,
        if D.adj u v = true then w u * w v * slot7P D w s u * slot7Q D w s v else 0) ≤
        ∑ u : Fin n, w u * ((slot7N2Mat D).mulVec w u)) :
    let s : ℝ := (2 * c + 1) / (2 * c - 1)
    ∑ i : Fin n, w i * max ((D.eLambdaMat c).mulVec w i) 0 ≤
      s ^ 2 * ∑ i : Fin n, w i * max (-((D.eLambdaMat c).mulVec w i)) 0 := by
  intro s
  have hden_pos : 0 < (2 * c - 1) / 2 := by linarith
  have hs : 1 ≤ s := by dsimp only [s]; rw [le_div_iff₀ (by linarith)]; linarith
  have hs_pos : 0 < s := by linarith
  -- Rewrite clipping in terms of `s * d_u - L_u` by factoring out `(2c - 1) / 2 > 0`.
  have hmax_pos : ∀ u : Fin n,
      max ((D.eLambdaMat c).mulVec w u) 0 =
        ((2 * c - 1) / 2) * (s * slot7D D w u - slot7M D w s u) := fun u => by
    rw [eLambdaMat_mulVec_eq_slot7 D w hc u]
    have hsc : max (((2 * c - 1) / 2) * (s * slot7D D w u - slot7L D w s u)) 0 =
        ((2 * c - 1) / 2) * max (s * slot7D D w u - slot7L D w s u) 0 := by
      simpa [mul_zero] using (mul_max_of_nonneg (s * slot7D D w u - slot7L D w s u) 0 hden_pos.le).symm
    rw [hsc]; congr 1
    dsimp only [slot7M]
    rcases le_total (s * slot7D D w u) (slot7L D w s u) with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left (by linarith)]
  have hmax_neg : ∀ u : Fin n,
      max (-((D.eLambdaMat c).mulVec w u)) 0 =
        ((2 * c - 1) / 2) * (slot7L D w s u - slot7M D w s u) := fun u => by
    rw [eLambdaMat_mulVec_eq_slot7 D w hc u,
      show -(((2 * c - 1) / 2) * (s * slot7D D w u - slot7L D w s u)) =
        ((2 * c - 1) / 2) * (slot7L D w s u - s * slot7D D w u) by ring]
    have hsc : max (((2 * c - 1) / 2) * (slot7L D w s u - s * slot7D D w u)) 0 =
        ((2 * c - 1) / 2) * max (slot7L D w s u - s * slot7D D w u) 0 := by
      simpa [mul_zero] using (mul_max_of_nonneg (slot7L D w s u - s * slot7D D w u) 0 hden_pos.le).symm
    rw [hsc]; congr 1
    dsimp only [slot7M]
    rcases le_total (s * slot7D D w u) (slot7L D w s u) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring
  -- Key exact identity:
  -- `s² ∑ w_u (L_u - m_u) - ∑ w_u (s d_u - m_u)`
  --   `= s (s - 1) [ ∑_{u→v} w_u w_v (1 - p_u)(1 - q_v) + ((s-1)/2) ∑ w_u N_u (1 - q_u) + (E_{N₂} - ∑_{u→v} w_u w_v p_u q_v) ]`!
  have hpu_m : ∀ u : Fin n, slot7D D w u * slot7P D w s u = slot7M D w s u / s := fun u => by
    have ⟨hd, _, _, _, _, _, hM⟩ := slot7_nonneg_aux D w hw_nn hs u
    dsimp only [slot7P]
    split_ifs with h
    · field_simp [hs_pos.ne', h.ne']
    · have hd0 : slot7D D w u = 0 := le_antisymm (not_lt.mp h) hd
      have hM0 : slot7M D w s u = 0 := le_antisymm ((min_le_left _ _).trans (by rw [hd0, mul_zero])) hM
      rw [hd0, hM0]; ring
  have hqu_m : ∀ u : Fin n, slot7L D w s u * slot7Q D w s u = slot7M D w s u := fun u => by
    have ⟨_, _, _, _, _, hL, hM⟩ := slot7_nonneg_aux D w hw_nn hs u
    dsimp only [slot7Q]
    split_ifs with h
    · exact mul_div_cancel₀ _ h.ne'
    · have hL0 : slot7L D w s u = 0 := le_antisymm (not_lt.mp h) hL
      have hM0 : slot7M D w s u = 0 := le_antisymm ((min_le_right _ _).trans (by rw [hL0])) hM
      rw [hL0, hM0, zero_mul]
  have hE_A : ∑ u : Fin n, w u * slot7D D w u = ∑ u : Fin n, w u * slot7LIn D w u := by
    simp only [slot7D, slot7LIn, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  have hsum_1m : ∑ u : Fin n, ∑ v : Fin n,
        (if D.adj u v = true then w u * w v * (1 - slot7P D w s u) * (1 - slot7Q D w s v) else 0) =
      (∑ u : Fin n, w u * slot7D D w u) - (1 / s) * (∑ u : Fin n, w u * slot7M D w s u) -
      (∑ v : Fin n, w v * slot7LIn D w v * slot7Q D w s v) +
      (∑ u : Fin n, ∑ v : Fin n,
        if D.adj u v = true then w u * w v * slot7P D w s u * slot7Q D w s v else 0) := by
    have h1 : ∀ u v : Fin n,
        (if D.adj u v = true then w u * w v * (1 - slot7P D w s u) * (1 - slot7Q D w s v) else 0) =
        (if D.adj u v = true then w u * w v else 0) -
        (if D.adj u v = true then w u * w v * slot7P D w s u else 0) -
        (if D.adj u v = true then w u * w v * slot7Q D w s v else 0) +
        (if D.adj u v = true then w u * w v * slot7P D w s u * slot7Q D w s v else 0) := fun u v => by
      split_ifs <;> ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hA1 : ∑ u : Fin n, ∑ v : Fin n, (if D.adj u v = true then w u * w v else 0) =
        ∑ u : Fin n, w u * slot7D D w u := by
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only [slot7D, Matrix.mulVec, dotProduct, OrientedDigraph.adjMat, Matrix.of_apply]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
    have hA2 : ∑ u : Fin n, ∑ v : Fin n, (if D.adj u v = true then w u * w v * slot7P D w s u else 0) =
        (1 / s) * ∑ u : Fin n, w u * slot7M D w s u := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hrow : ∑ v : Fin n, (if D.adj u v = true then w u * w v * slot7P D w s u else 0) =
          w u * (slot7D D w u * slot7P D w s u) := by
        rw [mul_comm (slot7D D w u), ← mul_assoc]
        dsimp only [slot7D, Matrix.mulVec, dotProduct, OrientedDigraph.adjMat, Matrix.of_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
      rw [hrow, hpu_m u]; ring
    have hA3 : ∑ u : Fin n, ∑ v : Fin n, (if D.adj u v = true then w u * w v * slot7Q D w s v else 0) =
        ∑ v : Fin n, w v * slot7LIn D w v * slot7Q D w s v := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      dsimp only [slot7LIn, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        OrientedDigraph.adjMat, Matrix.of_apply]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
    rw [hA1, hA2, hA3]
  have hsum_L_split : ∑ u : Fin n, w u * slot7L D w s u * slot7Q D w s u =
      (∑ u : Fin n, w u * slot7LIn D w u * slot7Q D w s u) +
      ((s - 1) / 2) * ∑ u : Fin n, w u * slot7N D w u * slot7Q D w s u := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => by dsimp only [slot7L]; ring
  have hsum_Lq_eq_m : ∑ u : Fin n, w u * slot7L D w s u * slot7Q D w s u =
      ∑ u : Fin n, w u * slot7M D w s u :=
    Finset.sum_congr rfl fun u _ => by rw [mul_assoc, hqu_m u]
  have hmain_id :
      s ^ 2 * (∑ u : Fin n, w u * (slot7L D w s u - slot7M D w s u)) -
      (∑ u : Fin n, w u * (s * slot7D D w u - slot7M D w s u)) =
      s * (s - 1) *
        ((∑ u : Fin n, ∑ v : Fin n,
            if D.adj u v = true then w u * w v * (1 - slot7P D w s u) * (1 - slot7Q D w s v) else 0) +
         ((s - 1) / 2) * (∑ u : Fin n, w u * slot7N D w u * (1 - slot7Q D w s u)) +
         ((∑ u : Fin n, w u * ((slot7N2Mat D).mulVec w u)) -
          (∑ u : Fin n, ∑ v : Fin n,
            if D.adj u v = true then w u * w v * slot7P D w s u * slot7Q D w s v else 0))) := by
    rw [hsum_1m, ← slot7_sum_N_eq_two_EN2]
    have hL_tot : ∑ u : Fin n, w u * slot7L D w s u =
        (∑ u : Fin n, w u * slot7D D w u) + ((s - 1) / 2) * ∑ u : Fin n, w u * slot7N D w u := by
      rw [hE_A, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => by dsimp only [slot7L]; ring
    have hNq : ∑ u : Fin n, w u * slot7N D w u * (1 - slot7Q D w s u) =
        (∑ u : Fin n, w u * slot7N D w u) - (∑ u : Fin n, w u * slot7N D w u * slot7Q D w s u) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ => by ring
    have hsub1 : ∑ u : Fin n, w u * (slot7L D w s u - slot7M D w s u) =
        (∑ u : Fin n, w u * slot7L D w s u) - ∑ u : Fin n, w u * slot7M D w s u := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun u _ => by ring
    have hsub2 : ∑ u : Fin n, w u * (s * slot7D D w u - slot7M D w s u) =
        s * (∑ u : Fin n, w u * slot7D D w u) - ∑ u : Fin n, w u * slot7M D w s u := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun u _ => by ring
    rw [hsub1, hsub2, hL_tot, hNq]
    have hLinQ : ∑ u : Fin n, w u * slot7LIn D w u * slot7Q D w s u =
        (∑ u : Fin n, w u * slot7M D w s u) -
        ((s - 1) / 2) * ∑ u : Fin n, w u * slot7N D w u * slot7Q D w s u := by
      linarith [hsum_L_split, hsum_Lq_eq_m]
    rw [hLinQ]; field_simp [hs_pos.ne']; ring
  have hterm1_nn : 0 ≤ ∑ u : Fin n, ∑ v : Fin n,
      if D.adj u v = true then w u * w v * (1 - slot7P D w s u) * (1 - slot7Q D w s v) else 0 :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => by
      split_ifs
      · have hp := (slot7P_bounds D w hw_nn hs u).2
        have hq := (slot7Q_bounds D w hw_nn hs v).2
        have h1 : 0 ≤ 1 - slot7P D w s u := by linarith
        have h2 : 0 ≤ 1 - slot7Q D w s v := by linarith
        exact mul_nonneg (mul_nonneg (mul_nonneg (hw_nn u) (hw_nn v)) h1) h2
      · exact le_rfl
  have hterm2_nn : 0 ≤ ((s - 1) / 2) * ∑ u : Fin n, w u * slot7N D w u * (1 - slot7Q D w s u) :=
    mul_nonneg (by linarith) (Finset.sum_nonneg fun u _ => by
      have hN := (slot7_nonneg_aux D w hw_nn hs u).2.2.2.2.1
      have hq := (slot7Q_bounds D w hw_nn hs u).2
      exact mul_nonneg (mul_nonneg (hw_nn u) hN) (by linarith))
  have hterm3_nn : 0 ≤ (∑ u : Fin n, w u * ((slot7N2Mat D).mulVec w u)) -
      (∑ u : Fin n, ∑ v : Fin n,
        if D.adj u v = true then w u * w v * slot7P D w s u * slot7Q D w s v else 0) := by
    linarith [hc1]
  have hclip_scaled :
      (∑ u : Fin n, w u * (s * slot7D D w u - slot7M D w s u)) ≤
      s ^ 2 * (∑ u : Fin n, w u * (slot7L D w s u - slot7M D w s u)) := by
    have hnn : 0 ≤ s * (s - 1) *
        ((∑ u : Fin n, ∑ v : Fin n,
            if D.adj u v = true then w u * w v * (1 - slot7P D w s u) * (1 - slot7Q D w s v) else 0) +
         ((s - 1) / 2) * (∑ u : Fin n, w u * slot7N D w u * (1 - slot7Q D w s u)) +
         ((∑ u : Fin n, w u * ((slot7N2Mat D).mulVec w u)) -
          (∑ u : Fin n, ∑ v : Fin n,
            if D.adj u v = true then w u * w v * slot7P D w s u * slot7Q D w s v else 0))) :=
      mul_nonneg (mul_nonneg hs_pos.le (by linarith)) (by linarith)
    linarith
  have hL_rew : ∑ i : Fin n, w i * max ((D.eLambdaMat c).mulVec w i) 0 =
      ((2 * c - 1) / 2) * ∑ u : Fin n, w u * (s * slot7D D w u - slot7M D w s u) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by rw [hmax_pos u]; ring
  have hR_rew : ∑ i : Fin n, w i * max (-((D.eLambdaMat c).mulVec w i)) 0 =
      ((2 * c - 1) / 2) * ∑ u : Fin n, w u * (slot7L D w s u - slot7M D w s u) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by rw [hmax_neg u]; ring
  rw [hL_rew, hR_rew]
  have hmul := mul_le_mul_of_nonneg_left hclip_scaled hden_pos.le
  linarith

private lemma slot7_rev_hasWalk {n : ℕ} (D : OrientedDigraph n) :
    ∀ (t : ℕ) (u v : Fin n), D.rev.hasWalk t u v ↔ D.hasWalk t v u := by
  intro t; induction t with
  | zero => intro u v; exact ⟨fun h => h.symm, fun h => h.symm⟩
  | succ t ih =>
      intro u v; constructor
      · rintro ⟨w, huw, hwv⟩
        exact D.hasWalk_trans ((ih w v).mp hwv) ⟨u, huw, rfl⟩
      · intro hw
        have hlast : ∀ (s : ℕ) (a b : Fin n), D.hasWalk (s + 1) a b →
            ∃ z : Fin n, D.hasWalk s a z ∧ D.adj z b = true := by
          intro s; induction s with
          | zero => intro a b ⟨z, haz, hzb⟩; change z = b at hzb; subst z; exact ⟨a, rfl, haz⟩
          | succ s ihs =>
              intro a b ⟨z, haz, hzb⟩
              obtain ⟨w, hzw, hwb⟩ := ihs z b hzb
              exact ⟨w, ⟨z, haz, hzw⟩, hwb⟩
        obtain ⟨z, hvz, hzu⟩ := hlast t v u hw
        exact ⟨z, hzu, (ih z v).mpr hvz⟩

private lemma slot7_rev_2sdd {n : ℕ} (D : OrientedDigraph n) (w : Fin n → ℝ)
    (h2sdd : ∀ u v : Fin n, D.adj u v = true → 0 < w u → 0 < w v →
      slot7D D w v ≤ slot7NPlus D w u ∧ slot7LIn D w u ≤ slot7NMinus D w v) :
    ∀ u v : Fin n, D.rev.adj u v = true → 0 < w u → 0 < w v →
      slot7D D.rev w v ≤ slot7NPlus D.rev w u ∧ slot7LIn D.rev w u ≤ slot7NMinus D.rev w v := by
  have hN2_rev : ∀ a b : Fin n, slot7N2Mat D.rev a b = slot7N2Mat D b a := fun a b => by
    rw [slot7N2Mat_apply, slot7N2Mat_apply]
    have hcb : D.rev.cumBall 2 a b = true ↔ D.cumBall 2 b a = true := by
      rw [D.rev.cumBall_eq_true_iff, D.cumBall_eq_true_iff]
      exact ⟨fun ⟨t, h1, h2, hw⟩ => ⟨t, h1, h2, (slot7_rev_hasWalk D t a b).mp hw⟩,
             fun ⟨t, h1, h2, hw⟩ => ⟨t, h1, h2, (slot7_rev_hasWalk D t a b).mpr hw⟩⟩
    simp only [hcb]; rfl
  have hD_rev : ∀ x, slot7D D.rev w x = slot7LIn D w x := fun x => by
    unfold slot7D slot7LIn Matrix.mulVec dotProduct
    exact Finset.sum_congr rfl fun j _ => by
      simp only [OrientedDigraph.adjMat, OrientedDigraph.rev, Matrix.of_apply, Matrix.transpose_apply]; rfl
  have hL_rev : ∀ x, slot7LIn D.rev w x = slot7D D w x := fun x => by
    unfold slot7LIn slot7D Matrix.mulVec dotProduct
    exact Finset.sum_congr rfl fun j _ => by
      simp only [OrientedDigraph.adjMat, OrientedDigraph.rev, Matrix.of_apply, Matrix.transpose_apply]; rfl
  have hNp_rev : ∀ x, slot7NPlus D.rev w x = slot7NMinus D w x := fun x => by
    unfold slot7NPlus slot7NMinus Matrix.mulVec dotProduct
    exact Finset.sum_congr rfl fun j _ => by simp [hN2_rev]
  have hNm_rev : ∀ x, slot7NMinus D.rev w x = slot7NPlus D w x := fun x => by
    unfold slot7NMinus slot7NPlus Matrix.mulVec dotProduct
    exact Finset.sum_congr rfl fun j _ => by simp [hN2_rev]
  intro u v huv hwu hwv
  rw [hD_rev, hL_rev, hNp_rev, hNm_rev]
  exact ⟨(h2sdd v u huv hwv hwu).2, (h2sdd v u huv hwv hwu).1⟩

/-- **Theorem 5.1A / 5.3D(1) (`(2SDD)` ⇒ Full Parabolic Envelope `PE`):**
    Any weighted oriented digraph `(D, w)` satisfying `(2SDD)` — including dense-TT cyclic
    digraphs! — satisfies Full Parabolic Envelope `ParabolicEnvelopeHolds D w` (`∀ θ ∈ [-2, 2]`). -/
theorem parabolicEnvelope_of_twoStepDom {n : ℕ} (D : OrientedDigraph n)
    (w : Fin n → ℝ) (hw_nn : ∀ i, 0 ≤ w i)
    (h2sdd : ∀ u v : Fin n, D.adj u v = true → 0 < w u → 0 < w v →
      slot7D D w v ≤ slot7NPlus D w u ∧ slot7LIn D w u ≤ slot7NMinus D w v) :
    ParabolicEnvelopeHolds D w := by
  rw [parabolicEnvelope_iff_twoLevel_clipping D w hw_nn]
  intro c hc
  have hs : 1 ≤ (2 * c + 1) / (2 * c - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
  refine ⟨slot7_c1_implies_twoLevel_clipping D w hw_nn hc
      (twoStepDom_slot7_c1_unconditional D w hw_nn hs h2sdd), ?_⟩
  exact slot7_c1_implies_twoLevel_clipping D.rev w hw_nn hc
    (twoStepDom_slot7_c1_unconditional D.rev w hw_nn hs (slot7_rev_2sdd D w h2sdd))

/-- **Corollary 5.1B (`V82` — Unconditional Full `PE` on ALL Weighted `TT-Free` Digraphs):**
    EVERY finite `TT-free` oriented (`QFree(2)`) digraph `D` (arbitrary cycles, arbitrary height,
    even 3-cycles allowed!) and EVERY weight vector `w ≥ 0` satisfies `ParabolicEnvelopeHolds D w`! -/
theorem parabolicEnvelope_all_weighted_ttFree {n : ℕ} (D : OrientedDigraph n)
    (htt : ∀ x u v : Fin n, D.adj x u = true → D.adj u v = true → D.adj x v = false)
    (w : Fin n → ℝ) (hw_nn : ∀ i, 0 ≤ w i) :
    ParabolicEnvelopeHolds D w := by
  rw [parabolicEnvelope_iff_twoLevel_clipping D w hw_nn]
  intro c hc
  have hs : 1 ≤ (2 * c + 1) / (2 * c - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
  have htt_rev : ∀ x u v : Fin n, D.rev.adj x u = true → D.rev.adj u v = true →
      D.rev.adj x v = false := fun x u v h1 h2 => htt v u x h2 h1
  exact ⟨slot7_c1_implies_twoLevel_clipping D w hw_nn hc (ttFree_slot7_c1_unconditional D htt w hw_nn hs),
    slot7_c1_implies_twoLevel_clipping D.rev w hw_nn hc (ttFree_slot7_c1_unconditional D.rev htt_rev w hw_nn hs)⟩

/-- Directed cycle digraph `C_L` on `Fin L` (`L ≥ 3`). -/
def dirCycleDigraph (L : ℕ) (hL : 3 ≤ L) : OrientedDigraph L where
  adj i j := decide (j.val = (i.val + 1) % L)
  irrefl i := by
    simp only [decide_eq_false_iff_not]
    intro h
    have hi := i.isLt
    by_cases h1 : i.val + 1 < L
    · rw [Nat.mod_eq_of_lt h1] at h; omega
    · have : i.val + 1 = L := by omega
      rw [this, Nat.mod_self] at h; omega
  antisymm i j hij := by
    simp only [decide_eq_true_eq] at hij
    simp only [decide_eq_false_iff_not]
    intro hji
    have hi := i.isLt; have hj := j.isLt
    by_cases h1 : i.val + 1 < L
    · rw [Nat.mod_eq_of_lt h1] at hij
      by_cases h2 : j.val + 1 < L
      · rw [Nat.mod_eq_of_lt h2] at hji; omega
      · have : j.val + 1 = L := by omega
        rw [this, Nat.mod_self] at hji; omega
    · have : i.val + 1 = L := by omega
      rw [this, Nat.mod_self] at hij
      rw [hij] at hji; simp [Nat.mod_eq_of_lt (by omega : 1 < L)] at hji; omega

/-- **Corollary 5.1B(1) (Unconditional Full `PE` on ALL Weighted Directed Cycles `C_L`, `L ≥ 3`):**
    Completely bypasses `D46` and Carbon B's `C_7` 11-ramp wall! -/
theorem parabolicEnvelope_all_weighted_cycles (L : ℕ) (hL : 3 ≤ L)
    (w : Fin L → ℝ) (hw_nn : ∀ i, 0 ≤ w i) :
    ParabolicEnvelopeHolds (dirCycleDigraph L hL) w := by
  refine parabolicEnvelope_all_weighted_ttFree (dirCycleDigraph L hL) ?_ w hw_nn
  intro x u v hxu huv
  simp only [dirCycleDigraph, decide_eq_true_eq, decide_eq_false_iff_not] at hxu huv ⊢
  intro hxv
  have hx := x.isLt; have hu := u.isLt; have hv := v.isLt
  have hv_eq : v.val = (x.val + 2) % L := by
    rw [huv, hxu, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
  rw [hv_eq] at hxv
  have h1 : (x.val + 1) % L = (x.val + 2) % L := hxv.symm
  by_cases ha : x.val + 2 < L
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt ha] at h1; omega
  · by_cases hb : x.val + 1 < L
    · have : x.val + 2 = L := by omega
      rw [Nat.mod_eq_of_lt hb, this, Nat.mod_self] at h1; omega
    · have : x.val + 1 = L := by omega
      have h2 : x.val + 2 = L + 1 := by omega
      rw [this, Nat.mod_self, h2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : 1 < L)] at h1
      omega

/-- **Corollary 5.1B(2) (`v(M(c)) ≤ 0` for ALL `c > 1/2` on ALL `TT-Free` Oriented Digraphs):**
    Covers both `M_avg^(3) = M(3/2)` (`Live Gate 9`) and `E_1 = M(1)` (`CH(4)`) unconditionally! -/
theorem mC_nonpos_all_weighted_ttFree {n : ℕ} (D : OrientedDigraph n)
    (htt : ∀ x u v : Fin n, D.adj x u = true → D.adj u v = true → D.adj x v = false)
    {c : ℝ} (hc : 1 / 2 < c)
    (w : Fin n → ℝ) (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) :
    ∃ i : Fin n, ((D.eLambdaMat c).mulVec w) i ≤ 0 :=
  parabolicEnvelope_implies_mC_nonpos D hc w hw_nn hw_sum
    (parabolicEnvelope_all_weighted_ttFree D htt w hw_nn)

/-! ==========================================================================
    §5.31B. Part 2 (`V82` Thms 5.3A–D) — Non-Constant Potential Lexicographic
            Decomposition & Dense-TT Cyclic `QFree(3)` `StrongQuadSionPE`
            Towers (`C_4[B_0..B_3]` and `P_3[B_0..B_2]`)
    ========================================================================== -/

/-- Bilinear `s`-potential functional `Φ_s(γ; D, w) := ∑_i w_i γ_i (s d_i - L_i)`. -/
noncomputable def phiS {n : ℕ} (D : OrientedDigraph n) (w : Fin n → ℝ) (s : ℝ) (γ : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, w i * γ i * (s * slot7D D w i - slot7L D w s i)

private lemma phiS_eq_bilinear {n : ℕ} (D : OrientedDigraph n) (w : Fin n → ℝ) (s : ℝ) (γ : Fin n → ℝ) :
    phiS D w s γ =
      (∑ u : Fin n, ∑ v : Fin n, if D.adj u v = true then w u * w v * (s * γ u - γ v) else 0) -
      ((s - 1) / 2) * ∑ u : Fin n, ∑ v : Fin n,
        if slot7N2Mat D u v = 1 then w u * w v * (γ u + γ v) else 0 := by
  have hA1 : ∑ u : Fin n, w u * γ u * (s * slot7D D w u) =
      ∑ u : Fin n, ∑ v : Fin n, if D.adj u v = true then w u * w v * (s * γ u) else 0 := by
    refine Finset.sum_congr rfl fun u _ => ?_
    dsimp only [slot7D, Matrix.mulVec, dotProduct, OrientedDigraph.adjMat, Matrix.of_apply]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
  have hA2 : ∑ u : Fin n, w u * γ u * slot7LIn D w u =
      ∑ u : Fin n, ∑ v : Fin n, if D.adj u v = true then w u * w v * γ v else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp only [slot7LIn, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      OrientedDigraph.adjMat, Matrix.of_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
  have hN1 : ∑ u : Fin n, w u * γ u * slot7NPlus D w u =
      ∑ u : Fin n, ∑ v : Fin n, if slot7N2Mat D u v = 1 then w u * w v * γ u else 0 := by
    refine Finset.sum_congr rfl fun u _ => ?_
    dsimp only [slot7NPlus, Matrix.mulVec, dotProduct]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [slot7N2Mat_apply]
    by_cases h : D.cumBall 2 u v = true ∧ D.adj u v = false
    · simp [h]; ring
    · simp [h]
  have hN2 : ∑ u : Fin n, w u * γ u * slot7NMinus D w u =
      ∑ u : Fin n, ∑ v : Fin n, if slot7N2Mat D u v = 1 then w u * w v * γ v else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp only [slot7NMinus, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [slot7N2Mat_apply]
    by_cases h : D.cumBall 2 u v = true ∧ D.adj u v = false
    · simp [h]; ring
    · simp [h]
  unfold phiS
  have hsplit : ∑ i : Fin n, w i * γ i * (s * slot7D D w i - slot7L D w s i) =
      (∑ i : Fin n, w i * γ i * (s * slot7D D w i)) -
      (∑ i : Fin n, w i * γ i * slot7LIn D w i) -
      ((s - 1) / 2) * ((∑ i : Fin n, w i * γ i * slot7NPlus D w i) +
        (∑ i : Fin n, w i * γ i * slot7NMinus D w i)) := by
    simp only [slot7L, slot7N, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsplit, hA1, hA2, hN1, hN2]
  have hsubA : (∑ u : Fin n, ∑ v : Fin n, if D.adj u v = true then w u * w v * (s * γ u) else 0) -
      (∑ u : Fin n, ∑ v : Fin n, if D.adj u v = true then w u * w v * γ v else 0) =
      ∑ u : Fin n, ∑ v : Fin n, if D.adj u v = true then w u * w v * (s * γ u - γ v) else 0 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ => by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
  have haddN : (∑ u : Fin n, ∑ v : Fin n, if slot7N2Mat D u v = 1 then w u * w v * γ u else 0) +
      (∑ u : Fin n, ∑ v : Fin n, if slot7N2Mat D u v = 1 then w u * w v * γ v else 0) =
      ∑ u : Fin n, ∑ v : Fin n, if slot7N2Mat D u v = 1 then w u * w v * (γ u + γ v) else 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
  rw [hsubA, haddN]

/-- Existence of ANY box potential `γ ∈ [1, s²]^V` with `Φ_s(γ; D, w) ≤ 0` immediately certifies
    2-level clipping at `c = (s + 1) / (2 * (s - 1))`! -/
theorem phiS_nonpos_implies_twoLevel_clipping {n : ℕ} (D : OrientedDigraph n)
    (w : Fin n → ℝ) (hw_nn : ∀ i, 0 ≤ w i) {c : ℝ} (hc : 1 / 2 < c)
    (hγ : let s : ℝ := (2 * c + 1) / (2 * c - 1)
      ∃ γ : Fin n → ℝ, (∀ i, 1 ≤ γ i ∧ γ i ≤ s ^ 2) ∧ phiS D w s γ ≤ 0) :
    let s : ℝ := (2 * c + 1) / (2 * c - 1)
    ∑ i : Fin n, w i * max ((D.eLambdaMat c).mulVec w i) 0 ≤
      s ^ 2 * ∑ i : Fin n, w i * max (-((D.eLambdaMat c).mulVec w i)) 0 := by
  intro s
  obtain ⟨γ, hγ_box, hγ_le⟩ := hγ
  have hden_pos : 0 < (2 * c - 1) / 2 := by linarith
  have hpt : ∀ i : Fin n,
      w i * max ((D.eLambdaMat c).mulVec w i) 0 -
      s ^ 2 * (w i * max (-((D.eLambdaMat c).mulVec w i)) 0) ≤
      ((2 * c - 1) / 2) * (w i * γ i * (s * slot7D D w i - slot7L D w s i)) := fun i => by
    have hri := eLambdaMat_mulVec_eq_slot7 D w hc i
    set r : ℝ := (D.eLambdaMat c).mulVec w i
    have hrew : ((2 * c - 1) / 2) * (w i * γ i * (s * slot7D D w i - slot7L D w s i)) =
        w i * γ i * r := by rw [hri]; ring
    rw [hrew]
    rcases le_total 0 r with hr | hr
    · rw [max_eq_left hr, max_eq_right (by linarith)]
      nlinarith [(hγ_box i).1, mul_nonneg (hw_nn i) hr]
    · rw [max_eq_right hr, max_eq_left (by linarith)]
      nlinarith [(hγ_box i).2, mul_nonneg (hw_nn i) (show 0 ≤ -r by linarith)]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hrhs : ((2 * c - 1) / 2) * phiS D w s γ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hden_pos.le hγ_le
  change _ ≤ ((2 * c - 1) / 2) * phiS D w s γ at hsum
  linarith

/-- Continuity lift: proving `ParabolicEnvelopeHolds D w` for all strictly positive weights
    `w > 0` automatically implies `ParabolicEnvelopeHolds D w` for ALL nonnegative weights `w ≥ 0`! -/
theorem parabolicEnvelope_of_pos_weights {n : ℕ} (D : OrientedDigraph n)
    (hpos : ∀ w : Fin n → ℝ, (∀ i, 0 < w i) → ParabolicEnvelopeHolds D w) :
    ∀ w : Fin n → ℝ, (∀ i, 0 ≤ w i) → ParabolicEnvelopeHolds D w := by
  intro w hw_nn θ hlo hhi
  let wk : ℕ → Fin n → ℝ := fun k i => w i + 1 / ((k : ℝ) + 1)
  have hwk_pos : ∀ k i, 0 < wk k i := fun k i => by
    have hp : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    dsimp only [wk]; linarith [hw_nn i]
  have hwk_tend : Filter.Tendsto wk Filter.atTop (nhds w) := by
    rw [tendsto_pi_nhds]
    intro i
    simpa [wk] using (tendsto_const_nhds (x := w i)).add tendsto_one_div_add_atTop_nhds_zero_nat
  let fL : (Fin n → ℝ) → ℝ := fun u =>
    (1 + θ ^ 2 / 4) * (∑ i : Fin n, u i * (D.symCoreMat.mulVec u) i)
  let fR : (Fin n → ℝ) → ℝ := fun u =>
    ∑ i : Fin n, |u i * ((D.adjMat - D.adjMat.transpose).mulVec u) i +
      θ * (u i * (D.symCoreMat.mulVec u) i)|
  have hfL : Continuous fL := by
    unfold fL; simp only [Matrix.mulVec, dotProduct]; fun_prop
  have hfR : Continuous fR := by
    unfold fR; simp only [Matrix.mulVec, dotProduct]; fun_prop
  exact le_of_tendsto_of_tendsto (hfL.continuousAt.tendsto.comp hwk_tend)
    (hfR.continuousAt.tendsto.comp hwk_tend)
    (Filter.Eventually.of_forall fun k => hpos (wk k) (hwk_pos k) θ hlo hhi)

private lemma heteroSubst_N2_iff {n L : ℕ} (D : OrientedDigraph n) (H : OrientedDigraph L)
    (proj : Fin n → Fin L) (hsub : IsHeteroSubstitution D H proj) (u v : Fin n) :
    (D.cumBall 2 u v = true ∧ D.adj u v = false) ↔
      (proj u = proj v ∧ D.cumBall 2 u v = true ∧ D.adj u v = false) ∨
      (proj u ≠ proj v ∧ H.cumBall 2 (proj u) (proj v) = true ∧ H.adj (proj u) (proj v) = false) := by
  by_cases hp : proj u = proj v
  · simp [hp]
  · simp only [hp, false_and, false_or, ne_eq, not_false_eq_true, true_and]
    rw [hsub.2 u v hp]
    constructor
    · rintro ⟨hcb, hadj⟩
      refine ⟨?_, hadj⟩
      obtain ⟨t, ht1, ht2, hw⟩ := (D.cumBall_eq_true_iff 2 u v).mp hcb
      interval_cases t
      · rcases hw with ⟨z, huz, hzv⟩; change z = v at hzv; subst z
        rw [hsub.2 u v hp] at huz; rw [huz] at hadj; cases hadj
      · rcases hw with ⟨z, huz, y, hzy, hyv⟩; change y = v at hyv; subst y
        by_cases hzu : proj z = proj u
        · have hzv : proj z ≠ proj v := fun h => hp (hzu.symm.trans h)
          rw [hsub.2 z v hzv, hzu] at hzy; rw [hzy] at hadj; cases hadj
        · by_cases hzv : proj z = proj v
          · rw [hsub.2 u z (Ne.symm hzu), hzv] at huz; rw [huz] at hadj; cases hadj
          · rw [hsub.2 u z (Ne.symm hzu)] at huz
            rw [hsub.2 z v hzv] at hzy
            exact (H.cumBall_eq_true_iff 2 (proj u) (proj v)).mpr
              ⟨2, by omega, le_rfl, ⟨proj z, huz, proj v, hzy, rfl⟩⟩
    · rintro ⟨hcb, hadj⟩
      refine ⟨?_, hadj⟩
      obtain ⟨t, ht1, ht2, hw⟩ := (H.cumBall_eq_true_iff 2 (proj u) (proj v)).mp hcb
      interval_cases t
      · rcases hw with ⟨c, h1, h2⟩; change c = proj v at h2; subst c; rw [h1] at hadj; cases hadj
      · rcases hw with ⟨c, h1, d, h2, h3⟩; change d = proj v at h3; subst d
        obtain ⟨z, hz⟩ := hsub.1 c
        have hzu : proj u ≠ proj z := by
          intro heq; rw [← hz, ← heq, H.irrefl] at h1; cases h1
        have hzv : proj z ≠ proj v := by
          intro heq; rw [← hz, heq, H.irrefl] at h2; cases h2
        have huzD : D.adj u z = true := by rw [hsub.2 u z hzu, hz]; exact h1
        have hzvD : D.adj z v = true := by rw [hsub.2 z v hzv, hz]; exact h2
        exact (D.cumBall_eq_true_iff 2 u v).mpr ⟨2, by omega, le_rfl, ⟨z, huzD, v, hzvD, rfl⟩⟩

private lemma heteroSubst_inner_N2_iff {n L : ℕ} (D : OrientedDigraph n) (H : OrientedDigraph L)
    (proj : Fin n → Fin L) (hsub : IsHeteroSubstitution D H proj)
    {a : Fin L} {u v : Fin n} (hu : proj u = a) (hv : proj v = a) :
    (D.cumBall 2 u v = true ∧ D.adj u v = false) ↔
      ((fiberDigraph D proj a).cumBall 2
          ((Finset.univ.filter fun x : Fin n => proj x = a).equivFin ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩)
          ((Finset.univ.filter fun x : Fin n => proj x = a).equivFin ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩) = true ∧
        D.adj u v = false) := by
  let fib := Finset.univ.filter fun x : Fin n => proj x = a
  let iu := fib.equivFin ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
  let iv := fib.equivFin ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
  have hiu : (fib.equivFin.symm iu).1 = u := congrArg Subtype.val (fib.equivFin.symm_apply_apply _)
  have hiv : (fib.equivFin.symm iv).1 = v := congrArg Subtype.val (fib.equivFin.symm_apply_apply _)
  constructor
  · rintro ⟨hcb, hadj⟩
    refine ⟨?_, hadj⟩
    obtain ⟨t, ht1, ht2, hw⟩ := (D.cumBall_eq_true_iff 2 u v).mp hcb
    interval_cases t
    · rcases hw with ⟨z, huz, hzv⟩; change z = v at hzv; subst z; rw [huz] at hadj; cases hadj
    · rcases hw with ⟨z, huz, y, hzy, hyv⟩; change y = v at hyv; subst y
      have hza : proj z = a := by
        by_contra hne
        have h1 : H.adj a (proj z) = true := by rw [← hu, ← hsub.2 u z (by rw [hu]; exact Ne.symm hne)]; exact huz
        have h2 : H.adj (proj z) a = true := by rw [← hv, ← hsub.2 z v (by rw [hv]; exact hne)]; exact hzy
        rw [H.antisymm a (proj z) h1] at h2; cases h2
      let iz := fib.equivFin ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hza⟩⟩
      have hiz : (fib.equivFin.symm iz).1 = z := congrArg Subtype.val (fib.equivFin.symm_apply_apply _)
      exact ((fiberDigraph D proj a).cumBall_eq_true_iff 2 iu iv).mpr
        ⟨2, by omega, le_rfl, ⟨iz, by dsimp [fiberDigraph]; rw [hiu, hiz]; exact huz,
          iv, by dsimp [fiberDigraph]; rw [hiz, hiv]; exact hzy, rfl⟩⟩
  · rintro ⟨hcb, hadj⟩
    refine ⟨?_, hadj⟩
    obtain ⟨t, ht1, ht2, hw⟩ := ((fiberDigraph D proj a).cumBall_eq_true_iff 2 iu iv).mp hcb
    interval_cases t
    · rcases hw with ⟨z, h1, h2⟩; change z = iv at h2; subst z
      dsimp [fiberDigraph] at h1; rw [hiu, hiv] at h1; rw [h1] at hadj; cases hadj
    · rcases hw with ⟨z, h1, y, h2, h3⟩; change y = iv at h3; subst y
      dsimp [fiberDigraph] at h1 h2; rw [hiu] at h1; rw [hiv] at h2
      exact (D.cumBall_eq_true_iff 2 u v).mpr ⟨2, by omega, le_rfl, ⟨(fib.equivFin.symm z).1, h1, v, h2, rfl⟩⟩

/-- **Theorem 5.3A(1) (`V82` — Exact Non-Constant Potential Lexicographic Decomposition):**
    For any heterogeneous substitution `D = H[B_0, ..., B_{L-1}]` (`IsHeteroSubstitution D H proj`),
    positive weights `w > 0`, and arbitrary non-constant potential `γ : Fin n → ℝ`:
    `Φ_s(γ; D, w) = ∑_a Φ_s(γ^{(a)}; B_a, w^{(a)}) + Φ_s(γ̄; H, W)`. -/
theorem parabolicEnvelope_lex_nonconstant_decomp {n L : ℕ}
    (D : OrientedDigraph n) (H : OrientedDigraph L) (proj : Fin n → Fin L)
    (hsub : IsHeteroSubstitution D H proj)
    (w : Fin n → ℝ) (hw : ∀ u, 0 < w u) (s : ℝ) (γ : Fin n → ℝ) :
    let fiber (a : Fin L) : Finset (Fin n) := Finset.univ.filter fun u => proj u = a
    let W (a : Fin L) : ℝ := ∑ u ∈ fiber a, w u
    let wF (a : Fin L) : Fin (fiber a).card → ℝ := fun i => w ((fiber a).equivFin.symm i).1
    let γF (a : Fin L) : Fin (fiber a).card → ℝ := fun i => γ ((fiber a).equivFin.symm i).1
    let γbar (a : Fin L) : ℝ := (∑ u ∈ fiber a, w u * γ u) / W a
    phiS D w s γ =
      (∑ a : Fin L, phiS (fiberDigraph D proj a) (wF a) s (γF a)) + phiS H W s γbar := by
  intro fiber W wF γF γbar
  have hW_pos : ∀ a : Fin L, 0 < W a := fun a => by
    obtain ⟨u, hu⟩ := hsub.1 a
    exact Finset.sum_pos (fun x _ => hw x) ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
  have hW_γbar : ∀ a : Fin L, W a * γbar a = ∑ u ∈ fiber a, w u * γ u := fun a =>
    mul_div_cancel₀ _ (hW_pos a).ne'
  rw [phiS_eq_bilinear D w s γ, phiS_eq_bilinear H W s γbar]
  simp_rw [phiS_eq_bilinear]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  -- Split both the arc double-sum and the `N₂` double-sum by fibers `proj u = a`, `proj v = b`.
  have hpart : ∀ f : Fin n → Fin n → ℝ,
      ∑ u : Fin n, ∑ v : Fin n, f u v =
        ∑ a : Fin L, ∑ b : Fin L, ∑ u ∈ fiber a, ∑ v ∈ fiber b, f u v := fun f => by
    have h1 : ∀ g : Fin n → ℝ, ∑ u : Fin n, g u = ∑ a : Fin L, ∑ u ∈ fiber a, g u := fun g =>
      (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := proj)
        (fun _ _ => Finset.mem_univ _) g).symm
    rw [h1]
    refine Finset.sum_congr rfl fun a _ => ?_
    trans ∑ u ∈ fiber a, ∑ b : Fin L, ∑ v ∈ fiber b, f u v
    · exact Finset.sum_congr rfl fun u _ => h1 (f u)
    · exact Finset.sum_comm
  have hdiag_split : ∀ g : Fin L → Fin L → ℝ,
      ∑ a : Fin L, ∑ b : Fin L, g a b =
        (∑ a : Fin L, g a a) + ∑ a : Fin L, ∑ b : Fin L, if a ≠ b then g a b else 0 := fun g => by
    have h1 : ∀ a : Fin L, ∑ b : Fin L, g a b =
        g a a + ∑ b : Fin L, if a ≠ b then g a b else 0 := fun a => by
      have hs : ∑ b : Fin L, g a b =
          (∑ b : Fin L, if a = b then g a b else 0) + (∑ b : Fin L, if a ≠ b then g a b else 0) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun b _ => by by_cases h : a = b <;> simp [h]
      rw [hs]; simp
    simp_rw [h1, Finset.sum_add_distrib]
  -- Arc double-sum decomposition:
  have harc_eq :
      (∑ u : Fin n, ∑ v : Fin n, if D.adj u v = true then w u * w v * (s * γ u - γ v) else 0) =
      (∑ a : Fin L, ∑ i : Fin (fiber a).card, ∑ j : Fin (fiber a).card,
        if (fiberDigraph D proj a).adj i j = true then
          wF a i * wF a j * (s * γF a i - γF a j) else 0) +
      (∑ a : Fin L, ∑ b : Fin L, if H.adj a b = true then W a * W b * (s * γbar a - γbar b) else 0) := by
    rw [hpart, hdiag_split]
    congr 1
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_coe_sort (fiber a), ← Equiv.sum_comp (fiber a).equivFin.symm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_coe_sort (fiber a), ← Equiv.sum_comp (fiber a).equivFin.symm]
      rfl
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases hab : a = b
      · subst hab; simp [H.irrefl]
      · simp only [hab, ne_eq, not_false_eq_true, ↓reduceIte]
        by_cases hH : H.adj a b = true
        · simp only [hH, ↓reduceIte]
          have hpt : ∀ u ∈ fiber a, ∀ v ∈ fiber b,
              (if D.adj u v = true then w u * w v * (s * γ u - γ v) else 0) =
                s * (w u * γ u) * w v - w u * (w v * γ v) := fun u hu v hv => by
            have hpu := (Finset.mem_filter.mp hu).2
            have hpv := (Finset.mem_filter.mp hv).2
            have hne : proj u ≠ proj v := by rw [hpu, hpv]; exact hab
            have hD : D.adj u v = true := by rw [hsub.2 u v hne, hpu, hpv]; exact hH
            simp [hD]; ring
          calc ∑ u ∈ fiber a, ∑ v ∈ fiber b,
                (if D.adj u v = true then w u * w v * (s * γ u - γ v) else 0)
              = ∑ u ∈ fiber a, ∑ v ∈ fiber b, (s * (w u * γ u) * w v - w u * (w v * γ v)) :=
                  Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => hpt u hu v hv
            _ = (s * (∑ u ∈ fiber a, w u * γ u)) * (∑ v ∈ fiber b, w v) -
                (∑ u ∈ fiber a, w u) * (∑ v ∈ fiber b, w v * γ v) := by
                  simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.mul_sum]
            _ = W a * W b * (s * γbar a - γbar b) := by
                  change (s * (∑ u ∈ fiber a, w u * γ u)) * W b - W a * (∑ v ∈ fiber b, w v * γ v) = _
                  rw [← hW_γbar a, ← hW_γbar b]; ring
        · simp only [hH]
          refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => ?_
          have hpu := (Finset.mem_filter.mp hu).2
          have hpv := (Finset.mem_filter.mp hv).2
          have hne : proj u ≠ proj v := by rw [hpu, hpv]; exact hab
          have hD : D.adj u v ≠ true := by rw [hsub.2 u v hne, hpu, hpv]; exact hH
          simp [hD]
  -- `N₂` double-sum decomposition:
  have hN2_eq :
      (∑ u : Fin n, ∑ v : Fin n, if slot7N2Mat D u v = 1 then w u * w v * (γ u + γ v) else 0) =
      (∑ a : Fin L, ∑ i : Fin (fiber a).card, ∑ j : Fin (fiber a).card,
        if slot7N2Mat (fiberDigraph D proj a) i j = 1 then
          wF a i * wF a j * (γF a i + γF a j) else 0) +
      (∑ a : Fin L, ∑ b : Fin L, if slot7N2Mat H a b = 1 then W a * W b * (γbar a + γbar b) else 0) := by
    have hN2_one : ∀ {m : ℕ} (G : OrientedDigraph m) (x y : Fin m),
        slot7N2Mat G x y = 1 ↔ (G.cumBall 2 x y = true ∧ G.adj x y = false) := fun G x y => by
      rw [slot7N2Mat_apply]; split_ifs with h <;> simp [h]
    rw [hpart, hdiag_split]
    congr 1
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_coe_sort (fiber a), ← Equiv.sum_comp (fiber a).equivFin.symm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_coe_sort (fiber a), ← Equiv.sum_comp (fiber a).equivFin.symm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hu := (Finset.mem_filter.mp ((fiber a).equivFin.symm i).2).2
      have hv := (Finset.mem_filter.mp ((fiber a).equivFin.symm j).2).2
      have hiff := heteroSubst_inner_N2_iff D H proj hsub hu hv
      have hi_eq : (fiber a).equivFin ⟨((fiber a).equivFin.symm i).1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩ = i := by
        simp
      have hj_eq : (fiber a).equivFin ⟨((fiber a).equivFin.symm j).1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩ = j := by
        simp
      rw [hi_eq, hj_eq] at hiff
      have hcond : slot7N2Mat D ((fiber a).equivFin.symm i).1 ((fiber a).equivFin.symm j).1 = 1 ↔
          slot7N2Mat (fiberDigraph D proj a) i j = 1 := by
        rw [hN2_one, hN2_one]; exact hiff
      by_cases h1 : slot7N2Mat (fiberDigraph D proj a) i j = 1
      · simp [h1, hcond.mpr h1, wF, γF]
      · simp [h1, show ¬slot7N2Mat D _ _ = 1 from fun h => h1 (hcond.mp h)]
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases hab : a = b
      · subst hab
        have hdiag0 : slot7N2Mat H a a ≠ 1 := fun h => by
          obtain ⟨hcb, _⟩ := (hN2_one H a a).mp h
          obtain ⟨t, h1, h2, hw⟩ := (H.cumBall_eq_true_iff 2 a a).mp hcb
          exact H.not_hasDirectedCycleLe_two ⟨t, h1, h2, a, hw⟩
        simp [hdiag0]
      · simp only [hab, ne_eq, not_false_eq_true, ↓reduceIte]
        by_cases hH : slot7N2Mat H a b = 1
        · simp only [hH, ↓reduceIte]
          have hH' := (hN2_one H a b).mp hH
          have hpt : ∀ u ∈ fiber a, ∀ v ∈ fiber b,
              (if slot7N2Mat D u v = 1 then w u * w v * (γ u + γ v) else 0) =
                (w u * γ u) * w v + w u * (w v * γ v) := fun u hu v hv => by
            have hpu := (Finset.mem_filter.mp hu).2
            have hpv := (Finset.mem_filter.mp hv).2
            have hne : proj u ≠ proj v := by rw [hpu, hpv]; exact hab
            have hD : slot7N2Mat D u v = 1 := by
              rw [hN2_one, heteroSubst_N2_iff D H proj hsub]
              exact Or.inr ⟨hne, hpu.symm ▸ hpv.symm ▸ hH'.1, hpu.symm ▸ hpv.symm ▸ hH'.2⟩
            simp [hD]; ring
          calc ∑ u ∈ fiber a, ∑ v ∈ fiber b,
                (if slot7N2Mat D u v = 1 then w u * w v * (γ u + γ v) else 0)
              = ∑ u ∈ fiber a, ∑ v ∈ fiber b, ((w u * γ u) * w v + w u * (w v * γ v)) :=
                  Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => hpt u hu v hv
            _ = (∑ u ∈ fiber a, w u * γ u) * W b + W a * (∑ v ∈ fiber b, w v * γ v) := by
                  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]; rfl
            _ = W a * W b * (γbar a + γbar b) := by rw [← hW_γbar a, ← hW_γbar b]; ring
        · simp only [hH, ↓reduceIte]
          refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => ?_
          have hpu := (Finset.mem_filter.mp hu).2
          have hpv := (Finset.mem_filter.mp hv).2
          have hne : proj u ≠ proj v := by rw [hpu, hpv]; exact hab
          have hD : slot7N2Mat D u v ≠ 1 := fun h => by
            have h1 := (heteroSubst_N2_iff D H proj hsub u v).mp ((hN2_one D u v).mp h)
            rcases h1 with ⟨heq, _⟩ | ⟨_, hcb, hadj⟩
            · exact hne heq
            · rw [hpu, hpv] at hcb hadj; exact hH ((hN2_one H a b).mpr ⟨hcb, hadj⟩)
          simp [hD]
  rw [harc_eq, hN2_eq]; ring

/-- **Theorem 5.3A(2) (`V82` — `StrongQuadSionPE` Quadratic Block Penalty):**
    For any transitive poset `P` satisfying `StrongQuadSionPE P`, positive weights `w > 0`,
    real `s > 1`, and ANY prescribed block mean `γbar ∈ [1, s²]`, there exists a block potential
    `γ ∈ [1, s²]^V` with exact weighted mean `γbar` satisfying
    `Φ_s(γ; P, w) ≤ W² / (2 (s - 1)) * (γbar - s)²`! -/
theorem strongQuadSionPE_quadratic_block_penalty {m : ℕ} (P : OrientedDigraph m)
    (htrans : P.IsTransitive) (hSQ : StrongQuadSionPE P)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i) {s : ℝ} (hs : 1 < s)
    {γbar : ℝ} (hγlo : 1 ≤ γbar) (hγhi : γbar ≤ s ^ 2) :
    let W := ∑ i : Fin m, w i
    ∃ γ : Fin m → ℝ,
      (∀ i, 1 ≤ γ i ∧ γ i ≤ s ^ 2) ∧
      (∑ i : Fin m, w i * γ i = W * γbar) ∧
      phiS P w s γ ≤ W ^ 2 / (2 * (s - 1)) * (γbar - s) ^ 2 := by
  intro W
  have hsm1 : 0 < s - 1 := by linarith
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun i _ => (hw i).le
  let M : ℝ := ((γbar - 1) / (s - 1)) * W
  have hM0 : 0 ≤ M := mul_nonneg (div_nonneg (by linarith) hsm1.le) hW_nn
  have hMle : M ≤ (1 + s) * W := by
    have h1 : (γbar - 1) / (s - 1) ≤ 1 + s := by
      rw [div_le_iff₀ hsm1]; nlinarith
    exact mul_le_mul_of_nonneg_right h1 hW_nn
  obtain ⟨mv, hmv_box, hmv_sum, _, _, hQ_ge⟩ := hSQ w hw s hs.le M hM0 hMle
  let γ : Fin m → ℝ := fun i => 1 + (s - 1) * (mv i / w i)
  have hN2_zero : ∀ u v : Fin m, slot7N2Mat P u v ≠ 1 := fun u v h => by
    rw [slot7N2Mat_apply] at h
    split_ifs at h with hc
    · obtain ⟨t, h1, h2, hwlk⟩ := (P.cumBall_eq_true_iff 2 u v).mp hc.1
      interval_cases t
      · rcases hwlk with ⟨z, huz, hzv⟩; change z = v at hzv; subst z; rw [huz] at hc; cases hc.2
      · rcases hwlk with ⟨z, huz, y, hzy, hyv⟩; change y = v at hyv; subst y
        have huv := htrans u z v huz hzy; rw [huv] at hc; cases hc.2
    · norm_num at h
  refine ⟨γ, fun i => ⟨?_, ?_⟩, ?_, ?_⟩
  · dsimp only [γ]
    have : 0 ≤ mv i / w i := div_nonneg (hmv_box i).1 (hw i).le
    nlinarith
  · dsimp only [γ]
    have : mv i / w i ≤ 1 + s := (div_le_iff₀ (hw i)).mpr (hmv_box i).2
    nlinarith
  · have hpt : ∀ i : Fin m, w i * γ i = w i + (s - 1) * mv i := fun i => by
      dsimp only [γ]; field_simp [(hw i).ne']
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hmv_sum]
    dsimp only [M]; field_simp [hsm1.ne']; ring
  · -- Show `phiS P w s γ = -(s - 1) * posetQuadQ P w s mv`!
    have hphi_eq : phiS P w s γ = -(s - 1) * posetQuadQ P w s mv := by
      rw [phiS_eq_bilinear]
      have h0 : ∑ u : Fin m, ∑ v : Fin m,
          (if slot7N2Mat P u v = 1 then w u * w v * (γ u + γ v) else 0) = 0 :=
        Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => by simp [hN2_zero u v]
      rw [h0, mul_zero, sub_zero, posetQuadQ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs
      · dsimp only [γ]; field_simp [(hw u).ne', (hw v).ne']; ring
      · ring
    have hsq_nn : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin m, (mv i - w i) ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => sq_nonneg _)
    have hQ_lb : -(1 / 2 : ℝ) * (M - W) ^ 2 ≤ posetQuadQ P w s mv := by linarith
    have hMW : (s - 1) * ((1 / 2 : ℝ) * (M - W) ^ 2) = W ^ 2 / (2 * (s - 1)) * (γbar - s) ^ 2 := by
      dsimp only [M]; field_simp [hsm1.ne']; ring
    rw [hphi_eq]
    nlinarith [hQ_lb, hMW]

/-- **Theorem 5.3A(3) (`V82` — Unconditional Arbitrary-Internal-Weight Cyclic Tower `PE`):**
    If `D = H[B_0, ..., B_{L-1}]`, every block `B_a` is a transitive poset satisfying
    `StrongQuadSionPE B_a ∧ StrongQuadSionPE B_a.rev`, and the outer block totals `W` obey
    `Wᵀ E(H) W ≤ 0`, then Full `PE` (`ParabolicEnvelopeHolds D w`) holds for completely arbitrary
    internal weights `w ≥ 0`! -/
theorem parabolicEnvelope_lex_strongQuadSionPE_of_nonpos_outer {n L : ℕ}
    (D : OrientedDigraph n) (H : OrientedDigraph L) (proj : Fin n → Fin L)
    (hsub : IsHeteroSubstitution D H proj)
    (htrans : ∀ a : Fin L, (fiberDigraph D proj a).IsTransitive)
    (hSQ : ∀ a : Fin L, StrongQuadSionPE (fiberDigraph D proj a) ∧
      StrongQuadSionPE (fiberDigraph D proj a).rev)
    (w : Fin n → ℝ) (hw : ∀ u, 0 < w u)
    (houter : let W (a : Fin L) : ℝ := ∑ u ∈ Finset.univ.filter (fun u => proj u = a), w u
      ∑ a : Fin L, W a * (H.symCoreMat.mulVec W) a ≤ 0) :
    ParabolicEnvelopeHolds D w := by
  let fiber (a : Fin L) : Finset (Fin n) := Finset.univ.filter fun u => proj u = a
  let W (a : Fin L) : ℝ := ∑ u ∈ fiber a, w u
  have hdir : ∀ (D' : OrientedDigraph n) (H' : OrientedDigraph L),
      IsHeteroSubstitution D' H' proj →
      (∀ a : Fin L, (fiberDigraph D' proj a).IsTransitive) →
      (∀ a : Fin L, StrongQuadSionPE (fiberDigraph D' proj a)) →
      (∑ a : Fin L, W a * (H'.symCoreMat.mulVec W) a ≤ 0) →
      ∀ c : ℝ, 1 / 2 < c →
        let s : ℝ := (2 * c + 1) / (2 * c - 1)
        ∑ i : Fin n, w i * max ((D'.eLambdaMat c).mulVec w i) 0 ≤
          s ^ 2 * ∑ i : Fin n, w i * max (-((D'.eLambdaMat c).mulVec w i)) 0 := by
    intro D' H' hsub' htr' hSQ' hout' c hc s
    have hs1 : 1 < s := by dsimp only [s]; rw [lt_div_iff₀ (by linarith)]; linarith
    refine phiS_nonpos_implies_twoLevel_clipping D' w (fun u => (hw u).le) hc ?_
    have hblock : ∀ a : Fin L, ∃ γa : Fin (fiber a).card → ℝ,
        (∀ i, 1 ≤ γa i ∧ γa i ≤ s ^ 2) ∧
        (∑ i : Fin (fiber a).card, w ((fiber a).equivFin.symm i).1 * γa i = W a * s) ∧
        phiS (fiberDigraph D' proj a) (fun i => w ((fiber a).equivFin.symm i).1) s γa ≤ 0 := fun a => by
      have hW_eq : ∑ i : Fin (fiber a).card, w ((fiber a).equivFin.symm i).1 = W a := by
        rw [Equiv.sum_comp (fiber a).equivFin.symm (fun x : fiber a => w x.1), Finset.sum_coe_sort]
      obtain ⟨γa, h1, h2, h3⟩ := strongQuadSionPE_quadratic_block_penalty
        (fiberDigraph D' proj a) (htr' a) (hSQ' a) (fun i => w ((fiber a).equivFin.symm i).1)
        (fun i => hw _) hs1 (γbar := s) (by linarith) (by nlinarith)
      rw [hW_eq] at h2 h3
      simp only [sub_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero] at h3
      exact ⟨γa, h1, h2, h3⟩
    choose γa hγa_box hγa_mean hγa_le using hblock
    let γ : Fin n → ℝ := fun u =>
      γa (proj u) ((fiber (proj u)).equivFin ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)
    have hγF : ∀ (a : Fin L) (i : Fin (fiber a).card),
        γ ((fiber a).equivFin.symm i).1 = γa a i := fun a i => by
      have hp : proj ((fiber a).equivFin.symm i).1 = a :=
        (Finset.mem_filter.mp ((fiber a).equivFin.symm i).2).2
      dsimp only [γ]
      have hcast : ∀ (b : Fin L) (hb : b = a) (x : fiber b) (hx : x.1 = ((fiber a).equivFin.symm i).1),
          γa b ((fiber b).equivFin x) = γa a i := by
        rintro b rfl x hx
        have : x = (fiber b).equivFin.symm i := Subtype.ext hx
        rw [this, Equiv.apply_symm_apply]
      exact hcast _ hp _ rfl
    have hγbar_s : ∀ a : Fin L, (∑ u ∈ fiber a, w u * γ u) / W a = s := fun a => by
      have hW_pos : 0 < W a := by
        obtain ⟨u, hu⟩ := hsub'.1 a
        exact Finset.sum_pos (fun x _ => hw x) ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
      have hsum_eq : ∑ u ∈ fiber a, w u * γ u = W a * s := by
        rw [← Finset.sum_coe_sort (fiber a), ← Equiv.sum_comp (fiber a).equivFin.symm]
        simpa [hγF a] using hγa_mean a
      rw [hsum_eq, mul_div_cancel_left₀ _ hW_pos.ne']
    refine ⟨γ, fun u => hγa_box (proj u) _, ?_⟩
    have hdec := parabolicEnvelope_lex_nonconstant_decomp D' H' proj hsub' w hw s γ
    rw [hdec]
    have hsum_inner : ∑ a : Fin L, phiS (fiberDigraph D' proj a)
        (fun i => w ((fiber a).equivFin.symm i).1) s (fun i => γ ((fiber a).equivFin.symm i).1) ≤ 0 :=
      Finset.sum_nonpos fun a _ => by simpa [hγF a] using hγa_le a
    have houter_phi : phiS H' W s (fun a => (∑ u ∈ fiber a, w u * γ u) / W a) ≤ 0 := by
      simp_rw [hγbar_s]
      have h2c : 0 < 2 * c - 1 := by linarith
      have heq : phiS H' W s (fun _ => s) =
          (2 / (2 * c - 1)) * s * (∑ a : Fin L, W a * (H'.symCoreMat.mulVec W) a) := by
        rw [← eLambdaMat_quad_eq_symCore H' c W]
        unfold phiS
        have hpt : ∀ a : Fin L, W a * s * (s * slot7D H' W a - slot7L H' W s a) =
            (2 / (2 * c - 1)) * s * (W a * (H'.eLambdaMat c).mulVec W a) := fun a => by
          have he := eLambdaMat_mulVec_eq_slot7 H' W hc a
          change (H'.eLambdaMat c).mulVec W a = ((2 * c - 1) / 2) * (s * slot7D H' W a - slot7L H' W s a) at he
          rw [he]; field_simp [h2c.ne']
        simp_rw [hpt, ← Finset.mul_sum]
      rw [heq]
      have hs0 : 0 ≤ s := by linarith
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hout'
    linarith
  rw [parabolicEnvelope_iff_twoLevel_clipping D w (fun u => (hw u).le)]
  intro c hc
  refine ⟨hdir D H hsub htrans (fun a => (hSQ a).1) houter c hc, ?_⟩
  have hsub_rev : IsHeteroSubstitution D.rev H.rev proj :=
    ⟨hsub.1, fun u v hne => hsub.2 v u hne.symm⟩
  have htr_rev : ∀ a : Fin L, (fiberDigraph D.rev proj a).IsTransitive := fun a x y z h1 h2 =>
    htrans a z y x h2 h1
  have hSQ_rev : ∀ a : Fin L, StrongQuadSionPE (fiberDigraph D.rev proj a) := fun a => (hSQ a).2
  have hout_rev : ∑ a : Fin L, W a * (H.rev.symCoreMat.mulVec W) a ≤ 0 := by
    have hsc : H.rev.symCoreMat = H.symCoreMat := by
      have hcb : ∀ a b : Fin L, H.rev.cumBall 2 a b = H.cumBall 2 b a := fun a b => Bool.eq_iff_iff.mpr <| by
        rw [H.rev.cumBall_eq_true_iff, H.cumBall_eq_true_iff]
        exact ⟨fun ⟨t, h1, h2, hw⟩ => ⟨t, h1, h2, (slot7_rev_hasWalk H t a b).mp hw⟩,
               fun ⟨t, h1, h2, hw⟩ => ⟨t, h1, h2, (slot7_rev_hasWalk H t a b).mpr hw⟩⟩
      ext i j
      simp only [OrientedDigraph.symCoreMat, OrientedDigraph.adjMat, OrientedDigraph.twoBallMat,
        Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
        Matrix.of_apply, smul_eq_mul, hcb]
      dsimp only [OrientedDigraph.rev]
      by_cases h1 : H.adj i j = true <;> by_cases h2 : H.adj j i = true <;>
        by_cases h3 : H.cumBall 2 i j = true <;> by_cases h4 : H.cumBall 2 j i = true <;>
        simp [h1, h2, h3, h4]
    rwa [hsc]
  exact hdir D.rev H.rev hsub_rev htr_rev hSQ_rev hout_rev c hc

/-- `(QUAD-PE)` quadratic functional `F_quad(H, W, s, y)` in shifted variables `y_a ∈ [-s W_a, W_a]`. -/
noncomputable def quadPEObj {L : ℕ} (H : OrientedDigraph L) (W : Fin L → ℝ) (s : ℝ)
    (y : Fin L → ℝ) : ℝ :=
  s * (∑ a : Fin L, W a * (s * slot7D H W a - slot7L H W s a)) / (s - 1) -
    (∑ a : Fin L, y a * (s * slot7D H W a - slot7L H W s a)) +
    (1 / 2 : ℝ) * ∑ a : Fin L, (y a) ^ 2

/-- Bridge from `(QUAD-PE)` (`∃ y ∈ ∏ [-s W_a, W_a], quadPEObj ≤ 0`) to `Φ_s` on `H[B_0..B_{L-1}]`! -/
private lemma quadPE_implies_lex_clipping {n L : ℕ}
    (D : OrientedDigraph n) (H : OrientedDigraph L) (proj : Fin n → Fin L)
    (hsub : IsHeteroSubstitution D H proj)
    (htrans : ∀ a : Fin L, (fiberDigraph D proj a).IsTransitive)
    (hSQ : ∀ a : Fin L, StrongQuadSionPE (fiberDigraph D proj a))
    (w : Fin n → ℝ) (hw : ∀ u, 0 < w u) {c : ℝ} (hc : 1 / 2 < c)
    (hQPE : let s : ℝ := (2 * c + 1) / (2 * c - 1)
      let W (a : Fin L) : ℝ := ∑ u ∈ Finset.univ.filter (fun u => proj u = a), w u
      ∃ y : Fin L → ℝ, (∀ a, -(s * W a) ≤ y a ∧ y a ≤ W a) ∧ quadPEObj H W s y ≤ 0) :
    let s : ℝ := (2 * c + 1) / (2 * c - 1)
    ∑ i : Fin n, w i * max ((D.eLambdaMat c).mulVec w i) 0 ≤
      s ^ 2 * ∑ i : Fin n, w i * max (-((D.eLambdaMat c).mulVec w i)) 0 := by
  intro s
  let fiber (a : Fin L) : Finset (Fin n) := Finset.univ.filter fun u => proj u = a
  let W (a : Fin L) : ℝ := ∑ u ∈ fiber a, w u
  have hW_pos : ∀ a : Fin L, 0 < W a := fun a => by
    obtain ⟨u, hu⟩ := hsub.1 a
    exact Finset.sum_pos (fun x _ => hw x) ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
  have hs1 : 1 < s := by dsimp only [s]; rw [lt_div_iff₀ (by linarith)]; linarith
  have hsm1 : 0 < s - 1 := by linarith
  obtain ⟨y, hy_box, hy_le⟩ := hQPE
  let γbar : Fin L → ℝ := fun a => s - (s - 1) * (y a / W a)
  have hγbar_box : ∀ a : Fin L, 1 ≤ γbar a ∧ γbar a ≤ s ^ 2 := fun a => by
    have h1 : y a / W a ≤ 1 := (div_le_one (hW_pos a)).mpr (hy_box a).2
    have h2 : -s ≤ y a / W a := (le_div_iff₀ (hW_pos a)).mpr (by linarith [(hy_box a).1])
    dsimp only [γbar]; constructor <;> nlinarith
  have hblock : ∀ a : Fin L, ∃ γa : Fin (fiber a).card → ℝ,
      (∀ i, 1 ≤ γa i ∧ γa i ≤ s ^ 2) ∧
      (∑ i : Fin (fiber a).card, w ((fiber a).equivFin.symm i).1 * γa i = W a * γbar a) ∧
      phiS (fiberDigraph D proj a) (fun i => w ((fiber a).equivFin.symm i).1) s γa ≤
        ((s - 1) / 2) * (y a) ^ 2 := fun a => by
    have hW_eq : ∑ i : Fin (fiber a).card, w ((fiber a).equivFin.symm i).1 = W a := by
      rw [Equiv.sum_comp (fiber a).equivFin.symm (fun x : fiber a => w x.1), Finset.sum_coe_sort]
    obtain ⟨γa, h1, h2, h3⟩ := strongQuadSionPE_quadratic_block_penalty
      (fiberDigraph D proj a) (htrans a) (hSQ a) (fun i => w ((fiber a).equivFin.symm i).1)
      (fun i => hw _) hs1 (hγbar_box a).1 (hγbar_box a).2
    rw [hW_eq] at h2 h3
    have hpen : W a ^ 2 / (2 * (s - 1)) * (γbar a - s) ^ 2 = ((s - 1) / 2) * (y a) ^ 2 := by
      dsimp only [γbar]; field_simp [hsm1.ne', (hW_pos a).ne']; ring
    rw [hpen] at h3
    exact ⟨γa, h1, h2, h3⟩
  choose γa hγa_box hγa_mean hγa_le using hblock
  let γ : Fin n → ℝ := fun u =>
    γa (proj u) ((fiber (proj u)).equivFin ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)
  have hγF : ∀ (a : Fin L) (i : Fin (fiber a).card),
      γ ((fiber a).equivFin.symm i).1 = γa a i := fun a i => by
    have hp : proj ((fiber a).equivFin.symm i).1 = a :=
      (Finset.mem_filter.mp ((fiber a).equivFin.symm i).2).2
    dsimp only [γ]
    have hcast : ∀ (b : Fin L) (hb : b = a) (x : fiber b) (hx : x.1 = ((fiber a).equivFin.symm i).1),
        γa b ((fiber b).equivFin x) = γa a i := by
      rintro b rfl x hx
      have : x = (fiber b).equivFin.symm i := Subtype.ext hx
      rw [this, Equiv.apply_symm_apply]
    exact hcast _ hp _ rfl
  have hγbar_eq : ∀ a : Fin L, (∑ u ∈ fiber a, w u * γ u) / W a = γbar a := fun a => by
    have hsum_eq : ∑ u ∈ fiber a, w u * γ u = W a * γbar a := by
      rw [← Finset.sum_coe_sort (fiber a), ← Equiv.sum_comp (fiber a).equivFin.symm]
      simpa [hγF a] using hγa_mean a
    rw [hsum_eq, mul_div_cancel_left₀ _ (hW_pos a).ne']
  refine phiS_nonpos_implies_twoLevel_clipping D w (fun u => (hw u).le) hc ⟨γ, fun u => hγa_box (proj u) _, ?_⟩
  rw [parabolicEnvelope_lex_nonconstant_decomp D H proj hsub w hw s γ]
  dsimp only
  have hγbar_fun : (fun a => (∑ u ∈ fiber a, w u * γ u) / W a) = γbar := funext hγbar_eq
  rw [hγbar_fun]
  have hsum_in : ∑ a : Fin L, phiS (fiberDigraph D proj a)
      (fun i => w ((fiber a).equivFin.symm i).1) s (fun i => γ ((fiber a).equivFin.symm i).1) ≤
      ((s - 1) / 2) * ∑ a : Fin L, (y a) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => by simpa [hγF a] using hγa_le a
  have htot : ((s - 1) / 2) * (∑ a : Fin L, (y a) ^ 2) + phiS H W s γbar =
      (s - 1) * quadPEObj H W s y := by
    unfold phiS quadPEObj
    have hpt : ∀ a : Fin L, W a * γbar a * (s * slot7D H W a - slot7L H W s a) =
        s * (W a * (s * slot7D H W a - slot7L H W s a)) -
        (s - 1) * (y a * (s * slot7D H W a - slot7L H W s a)) := fun a => by
      dsimp only [γbar]; field_simp [(hW_pos a).ne']
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
    field_simp [hsm1.ne']; ring
  have hrhs : (s - 1) * quadPEObj H W s y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hsm1.le hy_le
  linarith

/-- **Theorem 5.3B (`V82` — 3-Line Minimum-Weight Shift for `(QUAD-PE)` on `C_L`):**
    On `H = C_L` (`L ≥ 3`), shifting all weights by any constant `c0` (`W' a = W a - c0`) leaves
    `s d_a - L_a` and `quadPEObj` identically invariant! -/
theorem quadPE_cycle_minWeight_shift (L : ℕ) (hL : 3 ≤ L)
    (W : Fin L → ℝ) (c0 : ℝ) {s : ℝ} (_hs : 1 < s) (y : Fin L → ℝ) :
    let H := dirCycleDigraph L hL
    let W' : Fin L → ℝ := fun a => W a - c0
    (∀ a : Fin L, s * slot7D H W a - slot7L H W s a = s * slot7D H W' a - slot7L H W' s a) ∧
    quadPEObj H W s y = quadPEObj H W' s y := by
  intro H W'
  have hL_pos : 0 < L := by omega
  have hnext : ∀ a : Fin L, slot7D H W a = W ⟨(a.val + 1) % L, Nat.mod_lt _ hL_pos⟩ := fun a => by
    dsimp only [slot7D, Matrix.mulVec, dotProduct, OrientedDigraph.adjMat, Matrix.of_apply, H, dirCycleDigraph]
    rw [Finset.sum_eq_single ⟨(a.val + 1) % L, Nat.mod_lt _ hL_pos⟩]
    · simp
    · intro b _ hne
      have : b.val ≠ (a.val + 1) % L := fun h => hne (Fin.ext h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hprev : ∀ a : Fin L, slot7LIn H W a = W ⟨(a.val + L - 1) % L, Nat.mod_lt _ hL_pos⟩ := fun a => by
    dsimp only [slot7LIn, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      OrientedDigraph.adjMat, Matrix.of_apply, H, dirCycleDigraph]
    rw [Finset.sum_eq_single ⟨(a.val + L - 1) % L, Nat.mod_lt _ hL_pos⟩]
    · have ha := a.isLt
      have hmod : (((a.val + L - 1) % L + 1) % L) = a.val := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show a.val + L - 1 + 1 = a.val + L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt ha]
      simp [hmod]
    · intro b _ hne
      have ha := a.isLt; have hb := b.isLt
      have hneq : a.val ≠ (b.val + 1) % L := fun h => hne <| Fin.ext <| by
        show b.val = (a.val + L - 1) % L
        by_cases h1 : b.val + 1 < L
        · rw [Nat.mod_eq_of_lt h1] at h
          rw [h, show b.val + 1 + L - 1 = b.val + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
        · have : b.val + 1 = L := by omega
          rw [this, Nat.mod_self] at h
          rw [h, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
      simp [hneq]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hN2_iff : ∀ a b : Fin L,
      (H.cumBall 2 a b = true ∧ H.adj a b = false) ↔ b.val = (a.val + 2) % L := fun a b => by
    have ha := a.isLt; have hb := b.isLt
    constructor
    · rintro ⟨hcb, hadj⟩
      obtain ⟨t, ht1, ht2, hw⟩ := (H.cumBall_eq_true_iff 2 a b).mp hcb
      interval_cases t
      · rcases hw with ⟨z, h1, h2⟩; change z = b at h2; subst z; rw [h1] at hadj; cases hadj
      · rcases hw with ⟨z, h1, y, h2, h3⟩; change y = b at h3; subst y
        simp only [H, dirCycleDigraph, decide_eq_true_eq] at h1 h2
        rw [h2, h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
    · intro heq
      let z : Fin L := ⟨(a.val + 1) % L, Nat.mod_lt _ hL_pos⟩
      have h1 : H.adj a z = true := by simp [H, dirCycleDigraph, z]
      have h2 : H.adj z b = true := by
        simp only [H, dirCycleDigraph, z, decide_eq_true_eq]
        rw [heq]; symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
      refine ⟨(H.cumBall_eq_true_iff 2 a b).mpr ⟨2, by omega, le_rfl, ⟨z, h1, b, h2, rfl⟩⟩, ?_⟩
      simp only [H, dirCycleDigraph, decide_eq_false_iff_not]
      intro hba; rw [heq] at hba
      by_cases h2lt : a.val + 2 < L
      · rw [Nat.mod_eq_of_lt h2lt, Nat.mod_eq_of_lt (by omega)] at hba; omega
      · by_cases h1lt : a.val + 1 < L
        · have : a.val + 2 = L := by omega
          rw [this, Nat.mod_self, Nat.mod_eq_of_lt h1lt] at hba; omega
        · have : a.val + 1 = L := by omega
          have : a.val + 2 = L + 1 := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : 1 < L),
            show a.val + 1 = L by omega, Nat.mod_self] at hba; omega
  have hNp_eq : ∀ (u : Fin L → ℝ) (a : Fin L),
      slot7NPlus H u a = u ⟨(a.val + 2) % L, Nat.mod_lt _ hL_pos⟩ := fun u a => by
    dsimp only [slot7NPlus, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single ⟨(a.val + 2) % L, Nat.mod_lt _ hL_pos⟩]
    · have hc : H.cumBall 2 a ⟨(a.val + 2) % L, Nat.mod_lt _ hL_pos⟩ = true ∧
          H.adj a ⟨(a.val + 2) % L, Nat.mod_lt _ hL_pos⟩ = false := (hN2_iff a _).mpr rfl
      rw [slot7N2Mat_apply]; simp [hc]
    · intro b _ hne
      have hnc : ¬(H.cumBall 2 a b = true ∧ H.adj a b = false) := fun h => hne (Fin.ext ((hN2_iff a b).mp h))
      rw [slot7N2Mat_apply]; simp [hnc]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hNm_eq : ∀ (u : Fin L → ℝ) (a : Fin L),
      slot7NMinus H u a = u ⟨(a.val + L - 2) % L, Nat.mod_lt _ hL_pos⟩ := fun u a => by
    have ha := a.isLt
    dsimp only [slot7NMinus, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [Finset.sum_eq_single ⟨(a.val + L - 2) % L, Nat.mod_lt _ hL_pos⟩]
    · have hmod : (((a.val + L - 2) % L + 2) % L) = a.val := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show a.val + L - 2 + 2 = a.val + L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt ha]
      have hc : H.cumBall 2 ⟨(a.val + L - 2) % L, Nat.mod_lt _ hL_pos⟩ a = true ∧
          H.adj ⟨(a.val + L - 2) % L, Nat.mod_lt _ hL_pos⟩ a = false := (hN2_iff _ a).mpr hmod.symm
      rw [slot7N2Mat_apply]; simp [hc]
    · intro b _ hne
      have hb := b.isLt
      have hnot : ¬(H.cumBall 2 b a = true ∧ H.adj b a = false) := fun h => hne <| Fin.ext <| by
        show b.val = (a.val + L - 2) % L
        have hba := (hN2_iff b a).mp h
        by_cases h2 : b.val + 2 < L
        · rw [Nat.mod_eq_of_lt h2] at hba
          rw [hba, show b.val + 2 + L - 2 = b.val + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
        · have : b.val + 2 - L < L := by omega
          rw [show b.val + 2 = (b.val + 2 - L) + L by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt this] at hba
          rw [hba, show b.val + 2 - L + L - 2 = b.val by omega, Nat.mod_eq_of_lt hb]
      rw [slot7N2Mat_apply]; simp [hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hD' : ∀ a : Fin L, slot7D H W' a = slot7D H W a - c0 := fun a => by
    rw [hnext]; dsimp only [slot7D, Matrix.mulVec, dotProduct, OrientedDigraph.adjMat,
      Matrix.of_apply, H, dirCycleDigraph, W']
    rw [Finset.sum_eq_single ⟨(a.val + 1) % L, Nat.mod_lt _ hL_pos⟩]
    · simp
    · intro b _ hne; simp [show b.val ≠ (a.val + 1) % L from fun h => hne (Fin.ext h)]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hLin' : ∀ a : Fin L, slot7LIn H W' a = slot7LIn H W a - c0 := fun a => by
    rw [hprev]; dsimp only [slot7LIn, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      OrientedDigraph.adjMat, Matrix.of_apply, H, dirCycleDigraph, W']
    rw [Finset.sum_eq_single ⟨(a.val + L - 1) % L, Nat.mod_lt _ hL_pos⟩]
    · have ha := a.isLt
      have hmod : (((a.val + L - 1) % L + 1) % L) = a.val := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show a.val + L - 1 + 1 = a.val + L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt ha]
      simp [hmod]
    · intro b _ hne
      have ha := a.isLt; have hb := b.isLt
      have hneq : a.val ≠ (b.val + 1) % L := fun h => hne <| Fin.ext <| by
        show b.val = (a.val + L - 1) % L
        by_cases h1 : b.val + 1 < L
        · rw [Nat.mod_eq_of_lt h1] at h
          rw [h, show b.val + 1 + L - 1 = b.val + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
        · have : b.val + 1 = L := by omega
          rw [this, Nat.mod_self] at h
          rw [h, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
      simp [hneq]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hrow : ∀ a : Fin L, s * slot7D H W a - slot7L H W s a =
      s * slot7D H W' a - slot7L H W' s a := fun a => by
    dsimp only [slot7L, slot7N]
    rw [hD' a, hLin' a, hNp_eq W' a, hNm_eq W' a, hNp_eq W a, hNm_eq W a]
    dsimp only [W']; ring
  refine ⟨hrow, ?_⟩
  unfold quadPEObj
  simp_rw [hrow]
  congr 2; congr 1
  have hsum_zero : ∑ a : Fin L, (s * slot7D H W' a - slot7L H W' s a) = 0 := by
    have h1 : ∀ (u : Fin L → ℝ), ∑ a : Fin L, u ⟨(a.val + 1) % L, Nat.mod_lt _ hL_pos⟩ =
        ∑ a : Fin L, u a := fun u =>
      Finset.sum_bij (fun a _ => ⟨(a.val + 1) % L, Nat.mod_lt _ hL_pos⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ heq => Fin.ext <| by
          have hv := congrArg Fin.val heq; dsimp at hv
          have ha := a.isLt; have hb := b.isLt
          by_cases h1 : a.val + 1 < L <;> by_cases h2 : b.val + 1 < L
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
          · have : b.val + 1 = L := by omega
            rw [Nat.mod_eq_of_lt h1, this, Nat.mod_self] at hv; omega
          · have : a.val + 1 = L := by omega
            rw [this, Nat.mod_self, Nat.mod_eq_of_lt h2] at hv; omega
          · omega)
        (fun b _ => ⟨⟨(b.val + L - 1) % L, Nat.mod_lt _ hL_pos⟩, Finset.mem_univ _, Fin.ext <| by
          have hb := b.isLt; dsimp
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show b.val + L - 1 + 1 = b.val + L by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hb]⟩)
        (fun _ _ => rfl)
    have h1_prev : ∀ (u : Fin L → ℝ), ∑ a : Fin L, u ⟨(a.val + L - 1) % L, Nat.mod_lt _ hL_pos⟩ =
        ∑ a : Fin L, u a := fun u => by
      rw [← h1 (fun a => u ⟨(a.val + L - 1) % L, Nat.mod_lt _ hL_pos⟩)]
      refine Finset.sum_congr rfl fun a _ => congrArg u <| Fin.ext <| by
        show ((a.val + 1) % L + L - 1) % L = a.val
        have ha := a.isLt
        by_cases hlt : a.val + 1 < L
        · rw [Nat.mod_eq_of_lt hlt, show a.val + 1 + L - 1 = a.val + L by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt ha]
        · have : a.val + 1 = L := by omega
          rw [this, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    have h2 : ∑ a : Fin L, slot7LIn H W' a = ∑ a : Fin L, W' a := by
      have hprev' : ∀ a : Fin L, slot7LIn H W' a = W' ⟨(a.val + L - 1) % L, Nat.mod_lt _ hL_pos⟩ := fun a => by
        rw [hLin' a, hprev a]
      simp_rw [hprev']; exact h1_prev W'
    have h3 : ∑ a : Fin L, slot7NPlus H W' a = ∑ a : Fin L, W' a := by
      simp_rw [hNp_eq W']
      have htwice : ∀ a : Fin L,
          (⟨(a.val + 2) % L, Nat.mod_lt _ hL_pos⟩ : Fin L) =
          ⟨((⟨(a.val + 1) % L, Nat.mod_lt _ hL_pos⟩ : Fin L).val + 1) % L, Nat.mod_lt _ hL_pos⟩ := fun a =>
        Fin.ext (by dsimp; symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc])
      simp_rw [htwice]; rw [h1 (fun b => W' ⟨(b.val + 1) % L, Nat.mod_lt _ hL_pos⟩), h1 W']
    have h4 : ∑ a : Fin L, slot7NMinus H W' a = ∑ a : Fin L, W' a := by
      simp_rw [hNm_eq W']
      have htwice : ∀ a : Fin L,
          (⟨(a.val + L - 2) % L, Nat.mod_lt _ hL_pos⟩ : Fin L) =
          ⟨((⟨(a.val + L - 1) % L, Nat.mod_lt _ hL_pos⟩ : Fin L).val + L - 1) % L, Nat.mod_lt _ hL_pos⟩ := fun a =>
        Fin.ext <| by
          show (a.val + L - 2) % L = ((a.val + L - 1) % L + L - 1) % L
          have ha := a.isLt
          by_cases h0 : a.val = 0
          · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L),
              show L - 1 + L - 1 = (L - 2) + L by omega, Nat.add_mod_right]
          · rw [show a.val + L - 1 = (a.val - 1) + L by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : a.val - 1 < L),
              show a.val - 1 + L - 1 = a.val + L - 2 by omega]
      simp_rw [htwice]; rw [h1_prev (fun b => W' ⟨(b.val + L - 1) % L, Nat.mod_lt _ hL_pos⟩), h1_prev W']
    have h5 : ∑ a : Fin L, slot7D H W' a = ∑ a : Fin L, W' a := by
      have hnext' : ∀ a : Fin L, slot7D H W' a = W' ⟨(a.val + 1) % L, Nat.mod_lt _ hL_pos⟩ := fun a => by
        rw [hD' a, hnext a]
      simp_rw [hnext']; exact h1 W'
    have hsp : ∑ a : Fin L, (s * slot7D H W' a - slot7L H W' s a) =
        s * (∑ a : Fin L, slot7D H W' a) - (∑ a : Fin L, slot7LIn H W' a) -
        ((s - 1) / 2) * ((∑ a : Fin L, slot7NPlus H W' a) + (∑ a : Fin L, slot7NMinus H W' a)) := by
      simp only [slot7L, slot7N, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [hsp, h2, h4, h3, h5]; ring
  have hdiff : (∑ a : Fin L, W a * (s * slot7D H W' a - slot7L H W' s a)) -
      (∑ a : Fin L, W' a * (s * slot7D H W' a - slot7L H W' s a)) =
      c0 * ∑ a : Fin L, (s * slot7D H W' a - slot7L H W' s a) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by dsimp only [W']; ring
  rw [hsum_zero, mul_zero] at hdiff
  have hEq : (∑ a : Fin L, W a * (s * slot7D H W' a - slot7L H W' s a)) =
      (∑ a : Fin L, W' a * (s * slot7D H W' a - slot7L H W' s a)) := by linarith
  rw [hEq]

/-- Explicit 4-cycle digraph `C_4`. -/
def c4CycleDigraph : OrientedDigraph 4 := dirCycleDigraph 4 (by omega)

/-- Explicit 3-vertex directed path `P_3` (`0 → 1 → 2`). -/
def p3Digraph : OrientedDigraph 3 where
  adj i j := decide (i.val + 1 = j.val)
  irrefl i := by simp
  antisymm i j hij := by simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hij ⊢; omega

/-- SymPy-certified 4-subcase `(QUAD-PE)` kernel for `C_4` (`a_3 = 0`, `a_0, a_1, a_2 ≥ 0`, `s ≥ 1`). -/
private lemma quadPE_c4_shifted_cert {a0 a1 a2 s : ℝ}
    (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (hs : 1 ≤ s) :
    ∃ y0 y1 y2 : ℝ,
      (-(s * a0) ≤ y0 ∧ y0 ≤ a0) ∧ (-(s * a1) ≤ y1 ∧ y1 ≤ a1) ∧ (-(s * a2) ≤ y2 ∧ y2 ≤ a2) ∧
      s * (a0 * a1 + a1 * a2 - 2 * a0 * a2) -
        (y0 * (s * a1 - (s - 1) * a2) + y1 * (s * a2 - a0) + y2 * (-a1 - (s - 1) * a0)) +
        (1 / 2 : ℝ) * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2) ≤ 0 := by
  set t : ℝ := s - 1
  have ht : 0 ≤ t := by linarith
  have hs_pos : 0 < s := by linarith
  have hs_eq : s = 1 + t := by dsimp [t]; ring
  -- Case 1: `-s a1 ≤ s a2 - a0 ≤ a1`
  by_cases h1 : -(s * a1) ≤ s * a2 - a0 ∧ s * a2 - a0 ≤ a1
  · refine ⟨a0, s * a2 - a0, -(s * a2), ⟨by nlinarith, le_rfl⟩, h1, ⟨le_rfl, by nlinarith⟩, ?_⟩
    have hid : s * (a0 * a1 + a1 * a2 - 2 * a0 * a2) -
        (a0 * (s * a1 - t * a2) + (s * a2 - a0) * (s * a2 - a0) + (-(s * a2)) * (-a1 - t * a0)) +
        (1 / 2 : ℝ) * (a0 ^ 2 + (s * a2 - a0) ^ 2 + (-(s * a2)) ^ 2) =
        -(a0 * a2 * (t ^ 2 + t + 1)) := by rw [hs_eq]; ring
    rw [hid]; nlinarith [mul_nonneg ha0 ha2, sq_nonneg t]
  · -- Case 2: `s a2 - a0 > a1`
    by_cases h2 : a1 < s * a2 - a0
    · set r : ℝ := s * a2 - a0 - a1
      have hr : 0 ≤ r := by linarith
      have ha2_eq : a2 = (a0 + a1 + r) / s := by dsimp [r]; field_simp [hs_pos.ne']; ring
      by_cases h2a : a1 + t * a0 ≤ s * a2
      · refine ⟨a0, a1, -(a1 + t * a0), ⟨by nlinarith, le_rfl⟩, ⟨by nlinarith, le_rfl⟩,
          ⟨by linarith, by nlinarith⟩, ?_⟩
        have hid : -(2 * s) * (s * (a0 * a1 + a1 * a2 - 2 * a0 * a2) -
            (a0 * (s * a1 - t * a2) + a1 * (s * a2 - a0) + (-(a1 + t * a0)) * (-a1 - t * a0)) +
            (1 / 2 : ℝ) * (a0 ^ 2 + a1 ^ 2 + (-(a1 + t * a0)) ^ 2)) =
            a0 ^ 2 * t ^ 3 + a0 ^ 2 * t ^ 2 + a0 ^ 2 * t + 3 * a0 ^ 2 +
            2 * a0 * a1 * t ^ 2 + 2 * a0 * a1 * t + 2 * a0 * a1 + 2 * a0 * r * t + 4 * a0 * r := by
          rw [ha2_eq, hs_eq]; field_simp [(show (1 : ℝ) + t ≠ 0 by linarith)]; ring
        have hpos_rhs : 0 ≤ a0 ^ 2 * t ^ 3 + a0 ^ 2 * t ^ 2 + a0 ^ 2 * t + 3 * a0 ^ 2 +
            2 * a0 * a1 * t ^ 2 + 2 * a0 * a1 * t + 2 * a0 * a1 + 2 * a0 * r * t + 4 * a0 * r := by
          positivity
        nlinarith
      · push Not at h2a
        -- Subcase 2b: `t > 1`, write `t = 1 + u`, `u a0 = r + q`.
        set u : ℝ := t - 1
        set q : ℝ := u * a0 - r
        have hu_pos : 0 < u := by
          by_contra hle; push Not at hle
          have : t ≤ 1 := by linarith
          nlinarith [ha0, hr]
        have hq : 0 ≤ q := by dsimp [q, u, r]; linarith
        have ha0_eq : a0 = (r + q) / u := by dsimp [q]; field_simp [hu_pos.ne']; ring
        have ht_eq : t = 1 + u := by dsimp [u]; ring
        refine ⟨a0, a1, -(s * a2), ⟨by nlinarith, le_rfl⟩, ⟨by nlinarith, le_rfl⟩,
          ⟨le_rfl, by nlinarith⟩, ?_⟩
        have hid : -(2 * u ^ 2 * (u + 2) ^ 2) * (s * (a0 * a1 + a1 * a2 - 2 * a0 * a2) -
            (a0 * (s * a1 - t * a2) + a1 * (s * a2 - a0) + (-(s * a2)) * (-a1 - t * a0)) +
            (1 / 2 : ℝ) * (a0 ^ 2 + a1 ^ 2 + (-(s * a2)) ^ 2)) =
            2 * a1 * q * u ^ 4 + 10 * a1 * q * u ^ 3 + 18 * a1 * q * u ^ 2 + 12 * a1 * q * u +
            2 * a1 * r * u ^ 4 + 10 * a1 * r * u ^ 3 + 18 * a1 * r * u ^ 2 + 12 * a1 * r * u +
            2 * q ^ 2 * u ^ 3 + 10 * q ^ 2 * u ^ 2 + 18 * q ^ 2 * u + 12 * q ^ 2 +
            2 * q * r * u ^ 4 + 14 * q * r * u ^ 3 + 38 * q * r * u ^ 2 + 48 * q * r * u + 24 * q * r +
            r ^ 2 * u ^ 4 + 8 * r ^ 2 * u ^ 3 + 24 * r ^ 2 * u ^ 2 + 30 * r ^ 2 * u + 12 * r ^ 2 := by
          rw [ha2_eq, ha0_eq, hs_eq, ht_eq]
          have h1 : (1 : ℝ) + (1 + u) = u + 2 := by ring
          rw [h1]; field_simp [hu_pos.ne', (show u + 2 ≠ 0 by linarith)]; ring
        have hpos_rhs : 0 ≤ 2 * a1 * q * u ^ 4 + 10 * a1 * q * u ^ 3 + 18 * a1 * q * u ^ 2 + 12 * a1 * q * u +
            2 * a1 * r * u ^ 4 + 10 * a1 * r * u ^ 3 + 18 * a1 * r * u ^ 2 + 12 * a1 * r * u +
            2 * q ^ 2 * u ^ 3 + 10 * q ^ 2 * u ^ 2 + 18 * q ^ 2 * u + 12 * q ^ 2 +
            2 * q * r * u ^ 4 + 14 * q * r * u ^ 3 + 38 * q * r * u ^ 2 + 48 * q * r * u + 24 * q * r +
            r ^ 2 * u ^ 4 + 8 * r ^ 2 * u ^ 3 + 24 * r ^ 2 * u ^ 2 + 30 * r ^ 2 * u + 12 * r ^ 2 := by
          positivity
        have hfac_pos : 0 < 2 * u ^ 2 * (u + 2) ^ 2 := by positivity
        nlinarith
    · -- Case 3: `a0 ≥ s a1 + s a2`
      push Not at h2
      have h3 : s * a2 - a0 < -(s * a1) := by
        by_contra hge; push Not at hge; exact h1 ⟨hge, h2⟩
      set r : ℝ := a0 - s * a1 - s * a2
      have hr : 0 ≤ r := by linarith
      have ha0_eq : a0 = s * a1 + s * a2 + r := by dsimp [r]; ring
      refine ⟨s * a1 - t * a2, -(s * a1), -(s * a2),
        ⟨by nlinarith, by nlinarith⟩, ⟨le_rfl, by nlinarith⟩, ⟨le_rfl, by nlinarith⟩, ?_⟩
      have hid : -2 * (s * (a0 * a1 + a1 * a2 - 2 * a0 * a2) -
          ((s * a1 - t * a2) * (s * a1 - t * a2) + (-(s * a1)) * (s * a2 - a0) +
            (-(s * a2)) * (-a1 - t * a0)) +
          (1 / 2 : ℝ) * ((s * a1 - t * a2) ^ 2 + (-(s * a1)) ^ 2 + (-(s * a2)) ^ 2)) =
          2 * a1 * a2 * t ^ 3 + 4 * a1 * a2 * t ^ 2 + 4 * a1 * a2 * t + 2 * a1 * a2 +
          2 * a2 ^ 2 * t ^ 3 + 8 * a2 ^ 2 * t ^ 2 + 8 * a2 ^ 2 * t + 3 * a2 ^ 2 +
          2 * a2 * r * t ^ 2 + 6 * a2 * r * t + 4 * a2 * r := by
        rw [ha0_eq, hs_eq]; ring
      have hpos_rhs : 0 ≤ 2 * a1 * a2 * t ^ 3 + 4 * a1 * a2 * t ^ 2 + 4 * a1 * a2 * t + 2 * a1 * a2 +
          2 * a2 ^ 2 * t ^ 3 + 8 * a2 ^ 2 * t ^ 2 + 8 * a2 ^ 2 * t + 3 * a2 ^ 2 +
          2 * a2 * r * t ^ 2 + 6 * a2 * r * t + 4 * a2 * r := by positivity
      linarith

/-- SymPy-certified 4-subcase `(QUAD-PE)` kernel for `P_3` (`a_0, a_1, a_2 ≥ 0`, `s ≥ 1`). -/
private lemma quadPE_p3_cert {a0 a1 a2 s : ℝ}
    (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (hs : 1 ≤ s) :
    ∃ y0 y1 y2 : ℝ,
      (-(s * a0) ≤ y0 ∧ y0 ≤ a0) ∧ (-(s * a1) ≤ y1 ∧ y1 ≤ a1) ∧ (-(s * a2) ≤ y2 ∧ y2 ≤ a2) ∧
      s * (a0 * a1 + a1 * a2 - a0 * a2) -
        (y0 * (s * a1 - (s - 1) / 2 * a2) + y1 * (s * a2 - a0) + y2 * (-a1 - (s - 1) / 2 * a0)) +
        (1 / 2 : ℝ) * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2) ≤ 0 := by
  set t : ℝ := s - 1
  have ht : 0 ≤ t := by linarith
  have hs_pos : 0 < s := by linarith
  have hs_eq : s = 1 + t := by dsimp [t]; ring
  by_cases h1 : -(s * a1) ≤ s * a2 - a0 ∧ s * a2 - a0 ≤ a1
  · refine ⟨a0, s * a2 - a0, -(s * a2), ⟨by nlinarith, le_rfl⟩, h1, ⟨le_rfl, by nlinarith⟩, ?_⟩
    have hid : s * (a0 * a1 + a1 * a2 - a0 * a2) -
        (a0 * (s * a1 - t / 2 * a2) + (s * a2 - a0) * (s * a2 - a0) + (-(s * a2)) * (-a1 - t / 2 * a0)) +
        (1 / 2 : ℝ) * (a0 ^ 2 + (s * a2 - a0) ^ 2 + (-(s * a2)) ^ 2) =
        -(1 / 2 : ℝ) * a0 * a2 * t ^ 2 := by rw [hs_eq]; ring
    rw [hid]; nlinarith [mul_nonneg ha0 ha2, sq_nonneg t]
  · by_cases h2 : a1 < s * a2 - a0
    · set r : ℝ := s * a2 - a0 - a1
      have hr : 0 ≤ r := by linarith
      have ha2_eq : a2 = (a0 + a1 + r) / s := by dsimp [r]; field_simp [hs_pos.ne']; ring
      by_cases h2a : a1 + t / 2 * a0 ≤ s * a2
      · refine ⟨a0, a1, -(a1 + t / 2 * a0), ⟨by nlinarith, le_rfl⟩, ⟨by nlinarith, le_rfl⟩,
          ⟨by linarith, by nlinarith⟩, ?_⟩
        have hid : -(8 * s) * (s * (a0 * a1 + a1 * a2 - a0 * a2) -
            (a0 * (s * a1 - t / 2 * a2) + a1 * (s * a2 - a0) + (-(a1 + t / 2 * a0)) * (-a1 - t / 2 * a0)) +
            (1 / 2 : ℝ) * (a0 ^ 2 + a1 ^ 2 + (-(a1 + t / 2 * a0)) ^ 2)) =
            a0 ^ 2 * t ^ 3 + a0 ^ 2 * t ^ 2 + 4 * a0 ^ 2 + 4 * a0 * a1 * t ^ 2 +
            4 * a0 * r * t + 8 * a0 * r := by
          rw [ha2_eq, hs_eq]; field_simp [(show (1 : ℝ) + t ≠ 0 by linarith)]; ring
        have hpos_rhs : 0 ≤ a0 ^ 2 * t ^ 3 + a0 ^ 2 * t ^ 2 + 4 * a0 ^ 2 + 4 * a0 * a1 * t ^ 2 +
            4 * a0 * r * t + 8 * a0 * r := by positivity
        nlinarith
      · push Not at h2a
        set u : ℝ := t - 2
        set q : ℝ := u * a0 / 2 - r
        have hu_pos : 0 < u := by
          by_contra hle; push Not at hle
          have : t ≤ 2 := by linarith
          nlinarith [ha0, hr]
        have hq : 0 ≤ q := by dsimp [q, u, r]; linarith
        have ha0_eq : a0 = 2 * (r + q) / u := by dsimp [q]; field_simp [hu_pos.ne']; ring
        have ht_eq : t = 2 + u := by dsimp [u]; ring
        refine ⟨a0, a1, -(s * a2), ⟨by nlinarith, le_rfl⟩, ⟨by nlinarith, le_rfl⟩,
          ⟨le_rfl, by nlinarith⟩, ?_⟩
        have hid : -(2 * u ^ 2 * (u + 3) ^ 2) * (s * (a0 * a1 + a1 * a2 - a0 * a2) -
            (a0 * (s * a1 - t / 2 * a2) + a1 * (s * a2 - a0) + (-(s * a2)) * (-a1 - t / 2 * a0)) +
            (1 / 2 : ℝ) * (a0 ^ 2 + a1 ^ 2 + (-(s * a2)) ^ 2)) =
            2 * a1 * q * u ^ 4 + 14 * a1 * q * u ^ 3 + 32 * a1 * q * u ^ 2 + 24 * a1 * q * u +
            2 * a1 * r * u ^ 4 + 14 * a1 * r * u ^ 3 + 32 * a1 * r * u ^ 2 + 24 * a1 * r * u +
            4 * q ^ 2 * u ^ 3 + 28 * q ^ 2 * u ^ 2 + 64 * q ^ 2 * u + 48 * q ^ 2 +
            2 * q * r * u ^ 4 + 22 * q * r * u ^ 3 + 88 * q * r * u ^ 2 + 152 * q * r * u + 96 * q * r +
            r ^ 2 * u ^ 4 + 12 * r ^ 2 * u ^ 3 + 51 * r ^ 2 * u ^ 2 + 88 * r ^ 2 * u + 48 * r ^ 2 := by
          rw [ha2_eq, ha0_eq, hs_eq, ht_eq]
          have h1 : (1 : ℝ) + (2 + u) = u + 3 := by ring
          rw [h1]; field_simp [hu_pos.ne', (show u + 3 ≠ 0 by linarith)]; ring
        have hpos_rhs : 0 ≤ 2 * a1 * q * u ^ 4 + 14 * a1 * q * u ^ 3 + 32 * a1 * q * u ^ 2 + 24 * a1 * q * u +
            2 * a1 * r * u ^ 4 + 14 * a1 * r * u ^ 3 + 32 * a1 * r * u ^ 2 + 24 * a1 * r * u +
            4 * q ^ 2 * u ^ 3 + 28 * q ^ 2 * u ^ 2 + 64 * q ^ 2 * u + 48 * q ^ 2 +
            2 * q * r * u ^ 4 + 22 * q * r * u ^ 3 + 88 * q * r * u ^ 2 + 152 * q * r * u + 96 * q * r +
            r ^ 2 * u ^ 4 + 12 * r ^ 2 * u ^ 3 + 51 * r ^ 2 * u ^ 2 + 88 * r ^ 2 * u + 48 * r ^ 2 := by
          positivity
        have hfac_pos : 0 < 2 * u ^ 2 * (u + 3) ^ 2 := by positivity
        nlinarith
    · push Not at h2
      have h3 : s * a2 - a0 < -(s * a1) := by
        by_contra hge; push Not at hge; exact h1 ⟨hge, h2⟩
      set r : ℝ := a0 - s * a1 - s * a2
      have hr : 0 ≤ r := by linarith
      have ha0_eq : a0 = s * a1 + s * a2 + r := by dsimp [r]; ring
      refine ⟨s * a1 - t / 2 * a2, -(s * a1), -(s * a2),
        ⟨by nlinarith, by nlinarith⟩, ⟨le_rfl, by nlinarith⟩, ⟨le_rfl, by nlinarith⟩, ?_⟩
      have hid : -8 * (s * (a0 * a1 + a1 * a2 - a0 * a2) -
          ((s * a1 - t / 2 * a2) * (s * a1 - t / 2 * a2) + (-(s * a1)) * (s * a2 - a0) +
            (-(s * a2)) * (-a1 - t / 2 * a0)) +
          (1 / 2 : ℝ) * ((s * a1 - t / 2 * a2) ^ 2 + (-(s * a1)) ^ 2 + (-(s * a2)) ^ 2)) =
          4 * a1 * a2 * t ^ 3 + 4 * a1 * a2 * t ^ 2 + 4 * a2 ^ 2 * t ^ 3 + 13 * a2 ^ 2 * t ^ 2 +
          12 * a2 ^ 2 * t + 4 * a2 ^ 2 + 4 * a2 * r * t ^ 2 + 12 * a2 * r * t + 8 * a2 * r := by
        rw [ha0_eq, hs_eq]; ring
      have hpos_rhs : 0 ≤ 4 * a1 * a2 * t ^ 3 + 4 * a1 * a2 * t ^ 2 + 4 * a2 ^ 2 * t ^ 3 + 13 * a2 ^ 2 * t ^ 2 +
          12 * a2 ^ 2 * t + 4 * a2 ^ 2 + 4 * a2 * r * t ^ 2 + 12 * a2 * r * t + 8 * a2 * r := by positivity
      linarith

/-- Helper: `(QUAD-PE)` holds on `C_4` for ALL nonnegative outer weights `W : Fin 4 → ℝ` and `s > 1`. -/
private lemma quadPE_c4_all_weights (W : Fin 4 → ℝ) (hW : ∀ a, 0 ≤ W a) {s : ℝ} (hs : 1 < s) :
    ∃ y : Fin 4 → ℝ, (∀ a, -(s * W a) ≤ y a ∧ y a ≤ W a) ∧ quadPEObj c4CycleDigraph W s y ≤ 0 := by
  -- Rotate so `W' 3 = min_i W i`!
  obtain ⟨m, _, hm_min⟩ := (Finset.univ : Finset (Fin 4)).exists_min_image W ⟨0, Finset.mem_univ _⟩
  let rot : Fin 4 → Fin 4 := fun i => ⟨(m.val + 1 + i.val) % 4, Nat.mod_lt _ (by omega)⟩
  let Wrot : Fin 4 → ℝ := fun i => W (rot i)
  have hrot_3 : rot 3 = m := Fin.ext (by dsimp [rot]; have := m.isLt; omega)
  have hWrot_min : ∀ i : Fin 4, Wrot 3 ≤ Wrot i := fun i => by
    dsimp [Wrot]; rw [hrot_3]; exact hm_min (rot i) (Finset.mem_univ _)
  let a : Fin 4 → ℝ := fun i => Wrot i - Wrot 3
  have ha_nn : ∀ i : Fin 4, 0 ≤ a i := fun i => by dsimp [a]; linarith [hWrot_min i]
  have ha3 : a 3 = 0 := by dsimp [a]; ring
  obtain ⟨y0, y1, y2, hy0, hy1, hy2, hobj⟩ :=
    quadPE_c4_shifted_cert (ha_nn 0) (ha_nn 1) (ha_nn 2) hs.le
  let yrot : Fin 4 → ℝ := ![y0, y1, y2, 0]
  have hyrot_box : ∀ i : Fin 4, -(s * Wrot i) ≤ yrot i ∧ yrot i ≤ Wrot i := fun i => by
    have hW3_nn : 0 ≤ Wrot 3 := hW (rot 3)
    have hW0 : Wrot 0 = a 0 + Wrot 3 := by dsimp [a]; ring
    have hW1 : Wrot 1 = a 1 + Wrot 3 := by dsimp [a]; ring
    have hW2 : Wrot 2 = a 2 + Wrot 3 := by dsimp [a]; ring
    fin_cases i
    · dsimp [yrot]; rw [hW0]; exact ⟨by nlinarith [hy0.1], by linarith [hy0.2]⟩
    · dsimp [yrot]; rw [hW1]; exact ⟨by nlinarith [hy1.1], by linarith [hy1.2]⟩
    · dsimp [yrot]; rw [hW2]; exact ⟨by nlinarith [hy2.1], by linarith [hy2.2]⟩
    · dsimp [yrot]; exact ⟨by nlinarith, hW3_nn⟩
  have hqrot_le : quadPEObj c4CycleDigraph Wrot s yrot ≤ 0 := by
    change quadPEObj (dirCycleDigraph 4 (by omega)) Wrot s yrot ≤ 0
    rw [(quadPE_cycle_minWeight_shift 4 (by omega) Wrot (Wrot 3) hs yrot).2]
    change quadPEObj c4CycleDigraph a s yrot ≤ 0
    have hsm1 : (s - 1) ≠ 0 := by linarith
    have heval : quadPEObj c4CycleDigraph a s yrot =
        s * (a 0 * a 1 + a 1 * a 2 - 2 * a 0 * a 2) -
        (y0 * (s * a 1 - (s - 1) * a 2) + y1 * (s * a 2 - a 0) + y2 * (-a 1 - (s - 1) * a 0)) +
        (1 / 2 : ℝ) * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2) := by
      unfold quadPEObj slot7D slot7L slot7LIn slot7N slot7NPlus slot7NMinus
      simp only [Fin.sum_univ_four, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        OrientedDigraph.adjMat, Matrix.of_apply, slot7N2Mat_apply, c4CycleDigraph,
        OrientedDigraph.cumBall_eq_true_iff, yrot, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, ha3]
      have hcb : ∀ i j : Fin 4,
          (∃ t, 1 ≤ t ∧ t ≤ 2 ∧ (dirCycleDigraph 4 (by omega)).hasWalk t i j) ↔
          (j.val = (i.val + 1) % 4 ∨ j.val = (i.val + 2) % 4) := fun i j => by
        constructor
        · rintro ⟨t, h1, h2, hw⟩
          interval_cases t
          · rcases hw with ⟨z, hz, rfl⟩; left; simpa [dirCycleDigraph] using hz
          · rcases hw with ⟨z, h1, w, h2, rfl⟩
            simp only [dirCycleDigraph, decide_eq_true_eq] at h1 h2
            right; omega
        · rintro (h | h)
          · exact ⟨1, le_rfl, by omega, ⟨j, by simpa [dirCycleDigraph] using h, rfl⟩⟩
          · let z : Fin 4 := ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩
            exact ⟨2, by omega, le_rfl, ⟨z, by simp [dirCycleDigraph, z],
              j, by simp [dirCycleDigraph, z]; omega, rfl⟩⟩
      simp_rw [hcb]
      simp only [dirCycleDigraph]
      norm_num
      field_simp [hsm1]; ring
    rw [heval]; exact hobj
  -- Unrotate `yrot` back to `y`!
  let rotInv : Fin 4 → Fin 4 := fun j => ⟨(j.val + 4 - (m.val + 1) % 4) % 4, Nat.mod_lt _ (by omega)⟩
  have hrot_inv1 : ∀ i : Fin 4, rotInv (rot i) = i := fun i => by
    fin_cases m <;> fin_cases i <;> decide
  have hrot_inv2 : ∀ j : Fin 4, rot (rotInv j) = j := fun j => by
    fin_cases m <;> fin_cases j <;> decide
  let y : Fin 4 → ℝ := fun j => yrot (rotInv j)
  refine ⟨y, fun j => by simpa [y, Wrot, hrot_inv2 j] using hyrot_box (rotInv j), ?_⟩
  have hrot_adj : ∀ i j : Fin 4, c4CycleDigraph.adj (rot i) (rot j) = c4CycleDigraph.adj i j := fun i j => by
    fin_cases m <;> fin_cases i <;> fin_cases j <;> decide
  have hrot_N2 : ∀ i j : Fin 4, slot7N2Mat c4CycleDigraph (rot i) (rot j) = slot7N2Mat c4CycleDigraph i j := fun i j => by
    have hcb : ∀ a b : Fin 4, c4CycleDigraph.cumBall 2 (rot a) (rot b) = c4CycleDigraph.cumBall 2 a b := fun a b => by
      have hw : ∀ t (x z : Fin 4), c4CycleDigraph.hasWalk t (rot x) (rot z) ↔ c4CycleDigraph.hasWalk t x z := by
        intro t; induction t with
        | zero => intro x z; exact ⟨fun h => by change rot x = rot z at h; rw [← hrot_inv1 x, ← hrot_inv1 z, h]; rfl,
            fun h => by change x = z at h; rw [h]; rfl⟩
        | succ t ih =>
            intro x z; constructor
            · rintro ⟨w, h1, h2⟩
              refine ⟨rotInv w, ?_, (ih (rotInv w) z).mp (by rwa [hrot_inv2 w])⟩
              rw [← hrot_adj, hrot_inv2 w]; exact h1
            · rintro ⟨w, h1, h2⟩
              exact ⟨rot w, by rw [hrot_adj]; exact h1, (ih w z).mpr h2⟩
      apply Bool.eq_iff_iff.mpr
      rw [c4CycleDigraph.cumBall_eq_true_iff, c4CycleDigraph.cumBall_eq_true_iff]
      exact ⟨fun ⟨t, h1, h2, h⟩ => ⟨t, h1, h2, (hw t a b).mp h⟩,
             fun ⟨t, h1, h2, h⟩ => ⟨t, h1, h2, (hw t a b).mpr h⟩⟩
    rw [slot7N2Mat_apply, slot7N2Mat_apply, hcb, hrot_adj]
  have hsum_rot : ∀ f : Fin 4 → ℝ, ∑ j : Fin 4, f j = ∑ i : Fin 4, f (rot i) := fun f =>
    (Finset.sum_bij (fun i _ => rot i) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => by rw [← hrot_inv1 a, ← hrot_inv1 b, h])
      (fun j _ => ⟨rotInv j, Finset.mem_univ _, hrot_inv2 j⟩) (fun _ _ => rfl)).symm
  have hrow_rot : ∀ i : Fin 4,
      s * slot7D c4CycleDigraph W (rot i) - slot7L c4CycleDigraph W s (rot i) =
      s * slot7D c4CycleDigraph Wrot i - slot7L c4CycleDigraph Wrot s i := fun i => by
    have hD : slot7D c4CycleDigraph W (rot i) = slot7D c4CycleDigraph Wrot i := by
      dsimp only [slot7D, Matrix.mulVec, dotProduct]; rw [hsum_rot]
      refine Finset.sum_congr rfl fun j _ => by simp [OrientedDigraph.adjMat, hrot_adj, Wrot]
    have hL : slot7LIn c4CycleDigraph W (rot i) = slot7LIn c4CycleDigraph Wrot i := by
      dsimp only [slot7LIn, Matrix.mulVec, dotProduct, Matrix.transpose_apply]; rw [hsum_rot]
      refine Finset.sum_congr rfl fun j _ => by simp [OrientedDigraph.adjMat, hrot_adj, Wrot]
    have hNp : slot7NPlus c4CycleDigraph W (rot i) = slot7NPlus c4CycleDigraph Wrot i := by
      dsimp only [slot7NPlus, Matrix.mulVec, dotProduct]; rw [hsum_rot]
      refine Finset.sum_congr rfl fun j _ => by simp [hrot_N2, Wrot]
    have hNm : slot7NMinus c4CycleDigraph W (rot i) = slot7NMinus c4CycleDigraph Wrot i := by
      dsimp only [slot7NMinus, Matrix.mulVec, dotProduct, Matrix.transpose_apply]; rw [hsum_rot]
      refine Finset.sum_congr rfl fun j _ => by simp [hrot_N2, Wrot]
    dsimp only [slot7L, slot7N]; rw [hD, hL, hNp, hNm]
  have hq_eq : quadPEObj c4CycleDigraph W s y = quadPEObj c4CycleDigraph Wrot s yrot := by
    unfold quadPEObj
    rw [hsum_rot (fun j => W j * _), hsum_rot (fun j => y j * _), hsum_rot (fun j => (y j) ^ 2)]
    simp_rw [hrow_rot, show ∀ i, y (rot i) = yrot i from fun i => by dsimp [y]; rw [hrot_inv1 i]]
    rfl
  rwa [hq_eq]

/-- **Theorem 5.3C(1) (`V82` — Unconditional Arbitrary-Weight Full `PE` on ALL `C_4[B_0, B_1, B_2, B_3]`):**
    For EVERY cyclic `QFree(3)` tower `D = C_4[B_0, B_1, B_2, B_3]` whose blocks `B_a` are transitive
    posets satisfying `StrongQuadSionPE` (ALL `TT_k`, interval orders, Ferrers staircases, crowns,
    series-parallel!), Full `PE` (`ParabolicEnvelopeHolds D w`) holds for **completely arbitrary**
    internal and external weights `w ≥ 0`! -/
theorem parabolicEnvelope_all_weighted_C4_strongQuadSionPE_towers {n : ℕ}
    (D : OrientedDigraph n) (proj : Fin n → Fin 4)
    (hsub : IsHeteroSubstitution D c4CycleDigraph proj)
    (htrans : ∀ a : Fin 4, (fiberDigraph D proj a).IsTransitive)
    (hSQ : ∀ a : Fin 4, StrongQuadSionPE (fiberDigraph D proj a) ∧
      StrongQuadSionPE (fiberDigraph D proj a).rev)
    (w : Fin n → ℝ) (hw_nn : ∀ u, 0 ≤ w u) :
    ParabolicEnvelopeHolds D w := by
  refine parabolicEnvelope_of_pos_weights D (fun w' hw' => ?_) w hw_nn
  rw [parabolicEnvelope_iff_twoLevel_clipping D w' (fun u => (hw' u).le)]
  intro c hc
  have hs : 1 < (2 * c + 1) / (2 * c - 1) := by rw [lt_div_iff₀ (by linarith)]; linarith
  refine ⟨quadPE_implies_lex_clipping D c4CycleDigraph proj hsub htrans (fun a => (hSQ a).1) w' hw' hc
      (quadPE_c4_all_weights _ (fun a => Finset.sum_nonneg fun u _ => (hw' u).le) hs), ?_⟩
  -- For `D.rev`, reverse `proj` via `revIdx : Fin 4 ≃ Fin 4` (`i ↦ (4 - i) % 4`) so `c4CycleDigraph.rev ≅ c4CycleDigraph`!
  let revIdx : Fin 4 → Fin 4 := fun i => ⟨(4 - i.val) % 4, Nat.mod_lt _ (by omega)⟩
  have hrev_inv : ∀ i : Fin 4, revIdx (revIdx i) = i := fun i => by fin_cases i <;> decide
  have hrev_adj : ∀ i j : Fin 4, c4CycleDigraph.rev.adj i j = c4CycleDigraph.adj (revIdx i) (revIdx j) := fun i j => by
    fin_cases i <;> fin_cases j <;> decide
  let proj' : Fin n → Fin 4 := fun u => revIdx (proj u)
  have hsub' : IsHeteroSubstitution D.rev c4CycleDigraph proj' := by
    refine ⟨fun a => ?_, fun u v hne => ?_⟩
    · obtain ⟨u, hu⟩ := hsub.1 (revIdx a)
      exact ⟨u, by dsimp [proj']; rw [hu, hrev_inv a]⟩
    · have hp : proj v ≠ proj u := fun h => hne (by dsimp [proj']; rw [h])
      change D.adj v u = c4CycleDigraph.adj (revIdx (proj u)) (revIdx (proj v))
      rw [hsub.2 v u hp, ← hrev_adj]; rfl
  have hfib_eq : ∀ a : Fin 4,
      (Finset.univ.filter fun u : Fin n => proj' u = a) =
      (Finset.univ.filter fun u : Fin n => proj u = revIdx a) := fun a => by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, proj']
    exact ⟨fun h => by rw [← h, hrev_inv], fun h => by rw [h, hrev_inv]⟩
  have htr' : ∀ a : Fin 4, (fiberDigraph D.rev proj' a).IsTransitive := fun a x y z h1 h2 => by
    have htr_r := htrans (revIdx a)
    dsimp [fiberDigraph] at h1 h2 ⊢
    let f1 := Finset.univ.filter fun u : Fin n => proj' u = a
    let f2 := Finset.univ.filter fun u : Fin n => proj u = revIdx a
    have hfe : f1 = f2 := hfib_eq a
    let castIdx : Fin f1.card → Fin f2.card := fun i =>
      f2.equivFin ⟨(f1.equivFin.symm i).1, hfe ▸ (f1.equivFin.symm i).2⟩
    have hcast_val : ∀ i, (f2.equivFin.symm (castIdx i)).1 = (f1.equivFin.symm i).1 := fun i =>
      congrArg Subtype.val (f2.equivFin.symm_apply_apply _)
    have h1' : (fiberDigraph D proj (revIdx a)).adj (castIdx y) (castIdx x) = true := by
      dsimp [fiberDigraph]; rw [hcast_val y, hcast_val x]; exact h1
    have h2' : (fiberDigraph D proj (revIdx a)).adj (castIdx z) (castIdx y) = true := by
      dsimp [fiberDigraph]; rw [hcast_val z, hcast_val y]; exact h2
    have h3' := htr_r _ _ _ h2' h1'
    dsimp [fiberDigraph] at h3'; rwa [hcast_val z, hcast_val x] at h3'
  have hSQ' : ∀ a : Fin 4, StrongQuadSionPE (fiberDigraph D.rev proj' a) := fun a => by
    let f1 := Finset.univ.filter fun u : Fin n => proj' u = a
    let f2 := Finset.univ.filter fun u : Fin n => proj u = revIdx a
    have hfe : f1 = f2 := hfib_eq a
    let e : Fin f1.card ≃ Fin f2.card :=
      f1.equivFin.symm.trans ((Equiv.subtypeEquivRight fun x => by rw [hfe]).trans f2.equivFin)
    have he_val : ∀ i, (f2.equivFin.symm (e i)).1 = (f1.equivFin.symm i).1 := fun i => by
      dsimp [e]; simp
    have he_adj : ∀ i j, (fiberDigraph D.rev proj' a).adj i j =
        (fiberDigraph D proj (revIdx a)).rev.adj (e i) (e j) := fun i j => by
      dsimp [fiberDigraph, OrientedDigraph.rev]; rw [he_val i, he_val j]
    intro wf hwf sv hsv M hM0 hMle
    let wf2 : Fin f2.card → ℝ := fun j => wf (e.symm j)
    have hW_eq : ∑ j : Fin f2.card, wf2 j = ∑ i : Fin f1.card, wf i := by
      simpa [wf2] using Equiv.sum_comp e.symm wf
    obtain ⟨m2, hm2_box, hm2_sum, hm2_up, hm2_cone, hm2_Q⟩ :=
      (hSQ (revIdx a)).2 wf2 (fun j => hwf _) sv hsv M hM0 (by rwa [hW_eq])
    refine ⟨fun i => m2 (e i), fun i => by simpa [wf2] using hm2_box (e i),
      by simpa using (Equiv.sum_comp e m2).trans hm2_sum, ?_, ?_, ?_⟩
    · intro U hU
      let U2 := U.image e
      have hU2 : IsUpSet (fiberDigraph D proj (revIdx a)).rev U2 := fun x hx y hy => by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
        refine Finset.mem_image.mpr ⟨e.symm y, hU u hu (e.symm y) ?_, e.apply_symm_apply y⟩
        rw [he_adj, e.apply_symm_apply]; exact hy
      have h1 := hm2_up U2 hU2
      rw [Finset.sum_image (fun x _ y _ h => e.injective h),
          Finset.sum_image (fun x _ y _ h => e.injective h), hW_eq] at h1
      simpa [wf2, e.symm_apply_apply] using h1
    · intro C hC
      let C2 : Matrix (Fin f2.card) (Fin f2.card) ℝ := Matrix.of fun i j => C (e.symm i) (e.symm j)
      have hC2 : IsotoneSkewConeR (fiberDigraph D proj (revIdx a)).rev C2 :=
        ⟨fun i j => hC.1 _ _,
         fun u v huv => hC.2.1 _ _ (by rw [he_adj, e.apply_symm_apply, e.apply_symm_apply]; exact huv),
         fun u v z huv hzu hzv h1 h2 h3 h4 => hC.2.2 _ _ _
           (by rw [he_adj, e.apply_symm_apply, e.apply_symm_apply]; exact huv)
           (fun h => hzu (e.symm.injective h)) (fun h => hzv (e.symm.injective h))
           (by rw [he_adj, e.apply_symm_apply, e.apply_symm_apply]; exact h1)
           (by rw [he_adj, e.apply_symm_apply, e.apply_symm_apply]; exact h2)
           (by rw [he_adj, e.apply_symm_apply, e.apply_symm_apply]; exact h3)
           (by rw [he_adj, e.apply_symm_apply, e.apply_symm_apply]; exact h4)⟩
      have h1 := hm2_cone C2 hC2
      have hsum : ∑ i : Fin f2.card, ∑ j : Fin f2.card, m2 i * C2 i j * wf2 j =
          ∑ i : Fin f1.card, ∑ j : Fin f1.card, m2 (e i) * C i j * wf j := by
        rw [← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun j _ => by simp [C2, wf2]
      linarith
    · have hQ_eq : posetQuadQ (fiberDigraph D proj (revIdx a)).rev wf2 sv m2 =
          posetQuadQ (fiberDigraph D.rev proj' a) wf sv (fun i => m2 (e i)) := by
        unfold posetQuadQ
        rw [← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun j _ => by simp [he_adj, wf2]
      have hsq_eq : ∑ j : Fin f2.card, (m2 j - wf2 j) ^ 2 = ∑ i : Fin f1.card, (m2 (e i) - wf i) ^ 2 := by
        rw [← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun i _ => by simp [wf2]
      rw [hQ_eq, hsq_eq, hW_eq] at hm2_Q; exact hm2_Q
  exact quadPE_implies_lex_clipping D.rev c4CycleDigraph proj' hsub' htr' hSQ' w' hw' hc
    (quadPE_c4_all_weights _ (fun a => Finset.sum_nonneg fun u _ => (hw' u).le) hs)

/-- Helper: `(QUAD-PE)` holds on `P_3` for ALL nonnegative weights `W : Fin 3 → ℝ` and `s > 1`. -/
private lemma quadPE_p3_all_weights (W : Fin 3 → ℝ) (hW : ∀ a, 0 ≤ W a) {s : ℝ} (hs : 1 < s) :
    ∃ y : Fin 3 → ℝ, (∀ a, -(s * W a) ≤ y a ∧ y a ≤ W a) ∧ quadPEObj p3Digraph W s y ≤ 0 := by
  obtain ⟨y0, y1, y2, hy0, hy1, hy2, hobj⟩ := quadPE_p3_cert (hW 0) (hW 1) (hW 2) hs.le
  refine ⟨![y0, y1, y2], fun a => by fin_cases a <;> assumption, ?_⟩
  have hsm1 : (s - 1) ≠ 0 := by linarith
  have heval : quadPEObj p3Digraph W s ![y0, y1, y2] =
      s * (W 0 * W 1 + W 1 * W 2 - W 0 * W 2) -
      (y0 * (s * W 1 - (s - 1) / 2 * W 2) + y1 * (s * W 2 - W 0) + y2 * (-W 1 - (s - 1) / 2 * W 0)) +
      (1 / 2 : ℝ) * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2) := by
    unfold quadPEObj slot7D slot7L slot7LIn slot7N slot7NPlus slot7NMinus
    simp only [Fin.sum_univ_three, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      OrientedDigraph.adjMat, Matrix.of_apply, slot7N2Mat_apply,
      OrientedDigraph.cumBall_eq_true_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    have hcb : ∀ i j : Fin 3,
        (∃ t, 1 ≤ t ∧ t ≤ 2 ∧ p3Digraph.hasWalk t i j) ↔ (i.val + 1 = j.val ∨ i.val + 2 = j.val) := by
      intro i j; constructor
      · rintro ⟨t, h1, h2, hw⟩
        interval_cases t
        · rcases hw with ⟨z, hz, rfl⟩; left; simpa [p3Digraph] using hz
        · rcases hw with ⟨z, h1, w, h2, rfl⟩; simp only [p3Digraph, decide_eq_true_eq] at h1 h2; right; omega
      · rintro (h | h)
        · exact ⟨1, le_rfl, by omega, ⟨j, by simpa [p3Digraph] using h, rfl⟩⟩
        · refine ⟨2, by omega, le_rfl, ⟨⟨i.val + 1, by omega⟩, by simp [p3Digraph],
            j, by simp [p3Digraph]; omega, rfl⟩⟩
    simp_rw [hcb]
    simp only [p3Digraph]
    norm_num
    field_simp [hsm1]; ring
  rw [heval]; exact hobj

/-- **Theorem 5.3C(2) (`V82` — Unconditional Arbitrary-Weight Full `PE` on ALL `P_3[B_0, B_1, B_2]`):**
    For EVERY height-3 tower `D = P_3[B_0, B_1, B_2]` whose blocks `B_a` are transitive posets
    satisfying `StrongQuadSionPE`, Full `PE` holds for **completely arbitrary** weights `w ≥ 0`! -/
theorem parabolicEnvelope_all_weighted_P3_strongQuadSionPE_towers {n : ℕ}
    (D : OrientedDigraph n) (proj : Fin n → Fin 3)
    (hsub : IsHeteroSubstitution D p3Digraph proj)
    (htrans : ∀ a : Fin 3, (fiberDigraph D proj a).IsTransitive)
    (hSQ : ∀ a : Fin 3, StrongQuadSionPE (fiberDigraph D proj a) ∧
      StrongQuadSionPE (fiberDigraph D proj a).rev)
    (w : Fin n → ℝ) (hw_nn : ∀ u, 0 ≤ w u) :
    ParabolicEnvelopeHolds D w := by
  refine parabolicEnvelope_of_pos_weights D (fun w' hw' => ?_) w hw_nn
  rw [parabolicEnvelope_iff_twoLevel_clipping D w' (fun u => (hw' u).le)]
  intro c hc
  have hs : 1 < (2 * c + 1) / (2 * c - 1) := by rw [lt_div_iff₀ (by linarith)]; linarith
  refine ⟨quadPE_implies_lex_clipping D p3Digraph proj hsub htrans (fun a => (hSQ a).1) w' hw' hc
      (quadPE_p3_all_weights _ (fun a => Finset.sum_nonneg fun u _ => (hw' u).le) hs), ?_⟩
  let revIdx : Fin 3 → Fin 3 := fun i => ⟨2 - i.val, by omega⟩
  have hrev_inv : ∀ i : Fin 3, revIdx (revIdx i) = i := fun i => by fin_cases i <;> decide
  have hrev_adj : ∀ i j : Fin 3, p3Digraph.rev.adj i j = p3Digraph.adj (revIdx i) (revIdx j) := fun i j => by
    fin_cases i <;> fin_cases j <;> decide
  let proj' : Fin n → Fin 3 := fun u => revIdx (proj u)
  have hsub' : IsHeteroSubstitution D.rev p3Digraph proj' := by
    refine ⟨fun a => ?_, fun u v hne => ?_⟩
    · obtain ⟨u, hu⟩ := hsub.1 (revIdx a)
      exact ⟨u, by dsimp [proj']; rw [hu, hrev_inv a]⟩
    · have hp : proj v ≠ proj u := fun h => hne (by dsimp [proj']; rw [h])
      change D.adj v u = p3Digraph.adj (revIdx (proj u)) (revIdx (proj v))
      rw [hsub.2 v u hp, ← hrev_adj]; rfl
  have hfib_eq : ∀ a : Fin 3,
      (Finset.univ.filter fun u : Fin n => proj' u = a) =
      (Finset.univ.filter fun u : Fin n => proj u = revIdx a) := fun a => by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, proj']
    exact ⟨fun h => by rw [← h, hrev_inv], fun h => by rw [h, hrev_inv]⟩
  have htr' : ∀ a : Fin 3, (fiberDigraph D.rev proj' a).IsTransitive := fun a x y z h1 h2 => by
    have htr_r := htrans (revIdx a)
    dsimp [fiberDigraph] at h1 h2 ⊢
    let f1 := Finset.univ.filter fun u : Fin n => proj' u = a
    let f2 := Finset.univ.filter fun u : Fin n => proj u = revIdx a
    have hfe : f1 = f2 := hfib_eq a
    let castIdx : Fin f1.card → Fin f2.card := fun i =>
      f2.equivFin ⟨(f1.equivFin.symm i).1, hfe ▸ (f1.equivFin.symm i).2⟩
    have hcast_val : ∀ i, (f2.equivFin.symm (castIdx i)).1 = (f1.equivFin.symm i).1 := fun i =>
      congrArg Subtype.val (f2.equivFin.symm_apply_apply _)
    have h1' : (fiberDigraph D proj (revIdx a)).adj (castIdx y) (castIdx x) = true := by
      dsimp [fiberDigraph]; rw [hcast_val y, hcast_val x]; exact h1
    have h2' : (fiberDigraph D proj (revIdx a)).adj (castIdx z) (castIdx y) = true := by
      dsimp [fiberDigraph]; rw [hcast_val z, hcast_val y]; exact h2
    have h3' := htr_r _ _ _ h2' h1'
    dsimp [fiberDigraph] at h3'; rwa [hcast_val z, hcast_val x] at h3'
  have hSQ' : ∀ a : Fin 3, StrongQuadSionPE (fiberDigraph D.rev proj' a) := fun a => by
    let f1 := Finset.univ.filter fun u : Fin n => proj' u = a
    let f2 := Finset.univ.filter fun u : Fin n => proj u = revIdx a
    have hfe : f1 = f2 := hfib_eq a
    let e : Fin f1.card ≃ Fin f2.card :=
      f1.equivFin.symm.trans ((Equiv.subtypeEquivRight fun x => by rw [hfe]).trans f2.equivFin)
    have he_val : ∀ i, (f2.equivFin.symm (e i)).1 = (f1.equivFin.symm i).1 := fun i => by
      dsimp [e]; simp
    have he_adj : ∀ i j, (fiberDigraph D.rev proj' a).adj i j =
        (fiberDigraph D proj (revIdx a)).rev.adj (e i) (e j) := fun i j => by
      dsimp [fiberDigraph, OrientedDigraph.rev]; rw [he_val i, he_val j]
    intro wf hwf sv hsv M hM0 hMle
    let wf2 : Fin f2.card → ℝ := fun j => wf (e.symm j)
    have hW_eq : ∑ j : Fin f2.card, wf2 j = ∑ i : Fin f1.card, wf i := by
      simpa [wf2] using Equiv.sum_comp e.symm wf
    obtain ⟨m2, hm2_box, hm2_sum, hm2_up, hm2_cone, hm2_Q⟩ :=
      (hSQ (revIdx a)).2 wf2 (fun j => hwf _) sv hsv M hM0 (by rwa [hW_eq])
    refine ⟨fun i => m2 (e i), fun i => by simpa [wf2] using hm2_box (e i),
      by simpa using (Equiv.sum_comp e m2).trans hm2_sum, ?_, ?_, ?_⟩
    · intro U hU
      let U2 := U.image e
      have hU2 : IsUpSet (fiberDigraph D proj (revIdx a)).rev U2 := fun x hx y hy => by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
        refine Finset.mem_image.mpr ⟨e.symm y, hU u hu (e.symm y) ?_, e.apply_symm_apply y⟩
        rw [he_adj, e.apply_symm_apply]; exact hy
      have h1 := hm2_up U2 hU2
      rw [Finset.sum_image (fun x _ y _ h => e.injective h),
          Finset.sum_image (fun x _ y _ h => e.injective h), hW_eq] at h1
      simpa [wf2, e.symm_apply_apply] using h1
    · intro C hC
      let C2 : Matrix (Fin f2.card) (Fin f2.card) ℝ := Matrix.of fun i j => C (e.symm i) (e.symm j)
      have hC2 : IsotoneSkewConeR (fiberDigraph D proj (revIdx a)).rev C2 :=
        ⟨fun i j => hC.1 _ _,
         fun u v huv => hC.2.1 _ _ (by rw [he_adj, e.apply_symm_apply, e.apply_symm_apply]; exact huv),
         fun u v z huv hzu hzv h1 h2 h3 h4 => hC.2.2 _ _ _
           (by rw [he_adj, e.apply_symm_apply, e.apply_symm_apply]; exact huv)
           (fun h => hzu (e.symm.injective h)) (fun h => hzv (e.symm.injective h))
           (by rw [he_adj, e.apply_symm_apply, e.apply_symm_apply]; exact h1)
           (by rw [he_adj, e.apply_symm_apply, e.apply_symm_apply]; exact h2)
           (by rw [he_adj, e.apply_symm_apply, e.apply_symm_apply]; exact h3)
           (by rw [he_adj, e.apply_symm_apply, e.apply_symm_apply]; exact h4)⟩
      have h1 := hm2_cone C2 hC2
      have hsum : ∑ i : Fin f2.card, ∑ j : Fin f2.card, m2 i * C2 i j * wf2 j =
          ∑ i : Fin f1.card, ∑ j : Fin f1.card, m2 (e i) * C i j * wf j := by
        rw [← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun j _ => by simp [C2, wf2]
      linarith
    · have hQ_eq : posetQuadQ (fiberDigraph D proj (revIdx a)).rev wf2 sv m2 =
          posetQuadQ (fiberDigraph D.rev proj' a) wf sv (fun i => m2 (e i)) := by
        unfold posetQuadQ
        rw [← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun j _ => by simp [he_adj, wf2]
      have hsq_eq : ∑ j : Fin f2.card, (m2 j - wf2 j) ^ 2 = ∑ i : Fin f1.card, (m2 (e i) - wf i) ^ 2 := by
        rw [← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun i _ => by simp [wf2]
      rw [hQ_eq, hsq_eq, hW_eq] at hm2_Q; exact hm2_Q
  exact quadPE_implies_lex_clipping D.rev p3Digraph proj' hsub' htr' hSQ' w' hw' hc
    (quadPE_p3_all_weights _ (fun a => Finset.sum_nonneg fun u _ => (hw' u).le) hs)

/-- **Theorem 5.3D(2) (`V82` — FAS-Coupled Disjoint-Restoration `PE` Transfer Criterion):**
    If `D` is obtained from a spanning subdigraph `D₀` by adding a backward arc set `F` with zero
    `N₂(D₀)` loss (`slot7N2Mat D₀ u v = 1 → slot7N2Mat D u v = 1`), and each added arc `e ∈ F` is
    paired with a disjoint subset `R_e` of newly created `N₂(D) \ N₂(D₀)` pairs paying for its
    arc increment `w_u w_v (s γ_u - γ_v)`, then `Φ_s(γ; D₀, w) ≤ 0 ⇒ Φ_s(γ; D, w) ≤ 0`! -/
theorem fas_coupled_disjoint_restoration_pe_transfer {n : ℕ}
    (D D₀ : OrientedDigraph n)
    (hsub : ∀ u v : Fin n, D₀.adj u v = true → D.adj u v = true)
    (hno_loss : ∀ u v : Fin n, slot7N2Mat D₀ u v = 1 → slot7N2Mat D u v = 1)
    (w : Fin n → ℝ) (hw_nn : ∀ i, 0 ≤ w i) {s : ℝ} (hs : 1 ≤ s)
    (γ : Fin n → ℝ) (hγ_nn : ∀ i, 0 ≤ γ i)
    (hD₀_le : phiS D₀ w s γ ≤ 0)
    (F : Finset (Fin n × Fin n))
    (hF_def : ∀ p : Fin n × Fin n, p ∈ F ↔ (D.adj p.1 p.2 = true ∧ D₀.adj p.1 p.2 = false))
    (R : Fin n × Fin n → Finset (Fin n × Fin n))
    (hR_new : ∀ e ∈ F, ∀ p ∈ R e, slot7N2Mat D p.1 p.2 = 1 ∧ slot7N2Mat D₀ p.1 p.2 ≠ 1)
    (hR_disj : Set.PairwiseDisjoint (F : Set (Fin n × Fin n)) R)
    (hpay : ∀ e ∈ F,
      w e.1 * w e.2 * (s * γ e.1 - γ e.2) ≤
        ((s - 1) / 2) * ∑ p ∈ R e, w p.1 * w p.2 * (γ p.1 + γ p.2)) :
    phiS D w s γ ≤ 0 := by
  have hdiff_eq : phiS D w s γ - phiS D₀ w s γ =
      (∑ e ∈ F, w e.1 * w e.2 * (s * γ e.1 - γ e.2)) -
      ((s - 1) / 2) * ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter
        (fun p => slot7N2Mat D p.1 p.2 = 1 ∧ slot7N2Mat D₀ p.1 p.2 ≠ 1),
        w p.1 * w p.2 * (γ p.1 + γ p.2) := by
    rw [phiS_eq_bilinear D w s γ, phiS_eq_bilinear D₀ w s γ]
    have hA_diff :
        (∑ u : Fin n, ∑ v : Fin n, if D.adj u v = true then w u * w v * (s * γ u - γ v) else 0) -
        (∑ u : Fin n, ∑ v : Fin n, if D₀.adj u v = true then w u * w v * (s * γ u - γ v) else 0) =
        ∑ e ∈ F, w e.1 * w e.2 * (s * γ e.1 - γ e.2) := by
      rw [← Finset.sum_sub_distrib]
      trans ∑ p : Fin n × Fin n,
          (if D.adj p.1 p.2 = true ∧ D₀.adj p.1 p.2 = false then w p.1 * w p.2 * (s * γ p.1 - γ p.2) else 0)
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases h0 : D₀.adj u v = true
        · simp [h0, hsub u v h0]
        · by_cases h1 : D.adj u v = true <;> simp [h0, h1]
      · rw [← Finset.sum_filter]
        congr 1; ext p; simp [hF_def]
    have hN_diff :
        (∑ u : Fin n, ∑ v : Fin n, if slot7N2Mat D u v = 1 then w u * w v * (γ u + γ v) else 0) -
        (∑ u : Fin n, ∑ v : Fin n, if slot7N2Mat D₀ u v = 1 then w u * w v * (γ u + γ v) else 0) =
        ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter
          (fun p => slot7N2Mat D p.1 p.2 = 1 ∧ slot7N2Mat D₀ p.1 p.2 ≠ 1),
          w p.1 * w p.2 * (γ p.1 + γ p.2) := by
      rw [← Finset.sum_sub_distrib]
      trans ∑ p : Fin n × Fin n,
          (if slot7N2Mat D p.1 p.2 = 1 ∧ slot7N2Mat D₀ p.1 p.2 ≠ 1 then
            w p.1 * w p.2 * (γ p.1 + γ p.2) else 0)
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases h0 : slot7N2Mat D₀ u v = 1
        · simp [h0, hno_loss u v h0]
        · by_cases h1 : slot7N2Mat D u v = 1 <;> simp [h0, h1]
      · rw [← Finset.sum_filter]
    have hr :
        ((∑ u : Fin n, ∑ v : Fin n, if D.adj u v = true then w u * w v * (s * γ u - γ v) else 0) -
         ((s - 1) / 2) * ∑ u : Fin n, ∑ v : Fin n, if slot7N2Mat D u v = 1 then w u * w v * (γ u + γ v) else 0) -
        ((∑ u : Fin n, ∑ v : Fin n, if D₀.adj u v = true then w u * w v * (s * γ u - γ v) else 0) -
         ((s - 1) / 2) * ∑ u : Fin n, ∑ v : Fin n, if slot7N2Mat D₀ u v = 1 then w u * w v * (γ u + γ v) else 0) =
        ((∑ u : Fin n, ∑ v : Fin n, if D.adj u v = true then w u * w v * (s * γ u - γ v) else 0) -
         (∑ u : Fin n, ∑ v : Fin n, if D₀.adj u v = true then w u * w v * (s * γ u - γ v) else 0)) -
        ((s - 1) / 2) *
          ((∑ u : Fin n, ∑ v : Fin n, if slot7N2Mat D u v = 1 then w u * w v * (γ u + γ v) else 0) -
           (∑ u : Fin n, ∑ v : Fin n, if slot7N2Mat D₀ u v = 1 then w u * w v * (γ u + γ v) else 0)) := by ring
    rw [hr, hA_diff, hN_diff]
  have hbiU_sub : F.biUnion R ⊆ (Finset.univ : Finset (Fin n × Fin n)).filter
      (fun p => slot7N2Mat D p.1 p.2 = 1 ∧ slot7N2Mat D₀ p.1 p.2 ≠ 1) := fun p hp => by
    obtain ⟨e, heF, hpR⟩ := Finset.mem_biUnion.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR_new e heF p hpR⟩
  have hsum_R : ∑ e ∈ F, ∑ p ∈ R e, w p.1 * w p.2 * (γ p.1 + γ p.2) ≤
      ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter
        (fun p => slot7N2Mat D p.1 p.2 = 1 ∧ slot7N2Mat D₀ p.1 p.2 ≠ 1),
        w p.1 * w p.2 * (γ p.1 + γ p.2) := by
    rw [← Finset.sum_biUnion hR_disj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hbiU_sub fun p _ _ =>
      mul_nonneg (mul_nonneg (hw_nn p.1) (hw_nn p.2)) (add_nonneg (hγ_nn p.1) (hγ_nn p.2))
  have hsum_F := Finset.sum_le_sum hpay
  rw [← Finset.mul_sum] at hsum_F
  have hmul := mul_le_mul_of_nonneg_left hsum_R (show 0 ≤ (s - 1) / 2 by linarith)
  linarith

/-! ==========================================================================
    §5.31C. Part 3 (`V82` Thms 5.2A–C) — Exact `-3` KL Arbitrary-Kernel `SVB-3`,
            Second-Order Inclusion–Exclusion Union-Overlap Circulation, and
            Three Unconditional All-`n` `QFree(2)` `SVB-RELAX` Exclusions
    ========================================================================== -/

/-- Strict 2-out-shell size `n₂^+(u) = |B₂^+(u) \ O(u)|` and strict 2-in-shell size `n₂^-(u)`. -/
def strictTwoOutShell {n : ℕ} (D : OrientedDigraph n) (u : Fin n) : Finset (Fin n) :=
  D.kOutBall 2 u \ D.outNbrs u

def strictTwoInShell {n : ℕ} (D : OrientedDigraph n) (u : Fin n) : Finset (Fin n) :=
  D.kInBall 2 u \ D.inNbrs u

/-- Exact `SVB-3` row value `R_G(u) := 4 d^+(u) - 2 d^-(u) - n₂^+(u) - n₂^-(u) = 2 (M(3/2) 1)_u`. -/
def svb3Row {n : ℕ} (D : OrientedDigraph n) (u : Fin n) : ℤ :=
  4 * (D.outDeg u : ℤ) - 2 * ((D.inNbrs u).card : ℤ) -
    ((strictTwoOutShell D u).card : ℤ) - ((strictTwoInShell D u).card : ℤ)

/-- Forward and backward triangle-overlap counts `τ^+(u, v) = |O(u) ∩ O(v)|`, `τ^-(u, v) = |I(u) ∩ I(v)|`. -/
def tauPlus {n : ℕ} (D : OrientedDigraph n) (u v : Fin n) : ℕ :=
  (D.outNbrs u ∩ D.outNbrs v).card

def tauMinus {n : ℕ} (D : OrientedDigraph n) (u v : Fin n) : ℕ :=
  (D.inNbrs u ∩ D.inNbrs v).card

/-- First-order and second-order inclusion–exclusion union lower bounds on `n₂^+(u)` & `n₂^-(u)`. -/
def svbLb1Plus {n : ℕ} (D : OrientedDigraph n) (u : Fin n) : ℕ :=
  (D.outNbrs u).sup fun v => (D.outNbrs v \ D.outNbrs u).card

def svbLb2Plus {n : ℕ} (D : OrientedDigraph n) (u : Fin n) : ℕ :=
  max (svbLb1Plus D u)
    ((D.outNbrs u).sup fun v1 => (D.outNbrs u).sup fun v2 =>
      (D.outNbrs v1 \ D.outNbrs u).card + (D.outNbrs v2 \ D.outNbrs u).card -
        ((D.outNbrs v1 ∩ D.outNbrs v2) \ D.outNbrs u).card)

def svbDelta2Plus {n : ℕ} (D : OrientedDigraph n) (u : Fin n) : ℕ :=
  svbLb2Plus D u - svbLb1Plus D u

def svbLb1Minus {n : ℕ} (D : OrientedDigraph n) (u : Fin n) : ℕ :=
  (D.inNbrs u).sup fun v => (D.inNbrs v \ D.inNbrs u).card

def svbLb2Minus {n : ℕ} (D : OrientedDigraph n) (u : Fin n) : ℕ :=
  max (svbLb1Minus D u)
    ((D.inNbrs u).sup fun v1 => (D.inNbrs u).sup fun v2 =>
      (D.inNbrs v1 \ D.inNbrs u).card + (D.inNbrs v2 \ D.inNbrs u).card -
        ((D.inNbrs v1 ∩ D.inNbrs v2) \ D.inNbrs u).card)

def svbDelta2Minus {n : ℕ} (D : OrientedDigraph n) (u : Fin n) : ℕ :=
  svbLb2Minus D u - svbLb1Minus D u

private lemma svb_out_sdiff_sub_shell {n : ℕ} (D : OrientedDigraph n) {u v : Fin n}
    (huv : D.adj u v = true) :
    D.outNbrs v \ D.outNbrs u ⊆ strictTwoOutShell D u := fun w hw => by
  obtain ⟨hwv, hwnu⟩ := Finset.mem_sdiff.mp hw
  have hvw : D.adj v w = true := (Finset.mem_filter.mp hwv).2
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (D.cumBall_eq_true_iff 2 u w).mpr ⟨2, by omega, le_rfl, ⟨v, huv, w, hvw, rfl⟩⟩⟩, hwnu⟩

private lemma svb_in_sdiff_sub_shell {n : ℕ} (D : OrientedDigraph n) {u v : Fin n}
    (huv : D.adj u v = true) :
    D.inNbrs u \ D.inNbrs v ⊆ strictTwoInShell D v := fun w hw => by
  obtain ⟨hwu, hwnv⟩ := Finset.mem_sdiff.mp hw
  have hwu' : D.adj w u = true := (Finset.mem_filter.mp hwu).2
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (D.cumBall_eq_true_iff 2 w v).mpr ⟨2, by omega, le_rfl, ⟨u, hwu', v, huv, rfl⟩⟩⟩, hwnv⟩

private lemma svb_lb2_le_shell {n : ℕ} (D : OrientedDigraph n) (u : Fin n) :
    svbLb2Plus D u ≤ (strictTwoOutShell D u).card ∧
    svbLb2Minus D u ≤ (strictTwoInShell D u).card := by
  constructor
  · apply max_le
    · refine Finset.sup_le fun v hv => Finset.card_le_card (svb_out_sdiff_sub_shell D (Finset.mem_filter.mp hv).2)
    · refine Finset.sup_le fun v1 hv1 => Finset.sup_le fun v2 hv2 => ?_
      have h1 := svb_out_sdiff_sub_shell D (Finset.mem_filter.mp hv1).2
      have h2 := svb_out_sdiff_sub_shell D (Finset.mem_filter.mp hv2).2
      have hU : (D.outNbrs v1 \ D.outNbrs u) ∪ (D.outNbrs v2 \ D.outNbrs u) ⊆ strictTwoOutShell D u :=
        Finset.union_subset h1 h2
      have hI : (D.outNbrs v1 \ D.outNbrs u) ∩ (D.outNbrs v2 \ D.outNbrs u) =
          (D.outNbrs v1 ∩ D.outNbrs v2) \ D.outNbrs u := by
        ext w; simp only [Finset.mem_inter, Finset.mem_sdiff]; tauto
      have hc := Finset.card_union_add_card_inter (D.outNbrs v1 \ D.outNbrs u) (D.outNbrs v2 \ D.outNbrs u)
      have hle := Finset.card_le_card hU
      rw [hI] at hc; omega
  · apply max_le
    · refine Finset.sup_le fun v hv => Finset.card_le_card (svb_in_sdiff_sub_shell D (Finset.mem_filter.mp hv).2)
    · refine Finset.sup_le fun v1 hv1 => Finset.sup_le fun v2 hv2 => ?_
      have h1 := svb_in_sdiff_sub_shell D (Finset.mem_filter.mp hv1).2
      have h2 := svb_in_sdiff_sub_shell D (Finset.mem_filter.mp hv2).2
      have hU : (D.inNbrs v1 \ D.inNbrs u) ∪ (D.inNbrs v2 \ D.inNbrs u) ⊆ strictTwoInShell D u :=
        Finset.union_subset h1 h2
      have hI : (D.inNbrs v1 \ D.inNbrs u) ∩ (D.inNbrs v2 \ D.inNbrs u) =
          (D.inNbrs v1 ∩ D.inNbrs v2) \ D.inNbrs u := by
        ext w; simp only [Finset.mem_inter, Finset.mem_sdiff]; tauto
      have hc := Finset.card_union_add_card_inter (D.inNbrs v1 \ D.inNbrs u) (D.inNbrs v2 \ D.inNbrs u)
      have hle := Finset.card_le_card hU
      rw [hI] at hc; omega

/-- **Theorem 5.2A (`V82` — Arbitrary-Kernel Markov Identity & Exact `-3` KL Correction):**
    For any `QFree(2)` digraph `D` with `d^+(u) ≥ 1, d^-(u) ≥ 1` and any unit circulation `F ≥ 0`
    on `A(D)` with vertex marginals `π_u = ∑_v F_{uv} = ∑_x F_{xu}`:
    1. `∑_u (π_u / d^+(u)) (-R_G(u)) + ∑_{u→v} F_{uv} (τ^+(u,v)/d^+(u) + τ^-(u,v)/d^+(v)) ≥ A(F)`,
    2. `A(F) ≥ 3 ∑_u π_u log(d^-(u) / d^+(u))`,
    3. Exact `-3` KL identity (correcting `-4` to `-3`):
       `3 ∑_v π_v D_KL(Q*(v, ·) || Unif_{I(v)}) - 3 ∑_u π_u D_KL(Q(u, ·) || Unif_{O(u)}) = 3 ∑_u π_u log(d^-(u) / d^+(u))`! -/
theorem svb3_arbitrary_kernel_exact_neg3_kl_identity {n : ℕ} (D : OrientedDigraph n)
    (hdeg_out : ∀ u : Fin n, 1 ≤ D.outDeg u) (hdeg_in : ∀ u : Fin n, 1 ≤ (D.inNbrs u).card)
    (F : Fin n → Fin n → ℝ) (hF_nn : ∀ u v, 0 ≤ F u v)
    (hF_supp : ∀ u v, D.adj u v = false → F u v = 0)
    (π : Fin n → ℝ)
    (hπ_out : ∀ u, ∑ v : Fin n, F u v = π u)
    (hπ_in : ∀ v, ∑ u : Fin n, F u v = π v) :
    let dP (u : Fin n) : ℝ := (D.outDeg u : ℝ)
    let dM (u : Fin n) : ℝ := ((D.inNbrs u).card : ℝ)
    let AF : ℝ := ∑ u : Fin n, ∑ v : Fin n, F u v *
      (dP v / dP u + dM u / dP v + 2 * dM v / dP v - 4)
    (AF ≤ ∑ u : Fin n, (π u / dP u) * (-(svb3Row D u : ℝ)) +
      ∑ u : Fin n, ∑ v : Fin n, F u v * ((tauPlus D u v : ℝ) / dP u + (tauMinus D u v : ℝ) / dP v)) ∧
    (3 * ∑ u : Fin n, π u * Real.log (dM u / dP u) ≤ AF) ∧
    (3 * (∑ v : Fin n, ∑ u : Fin n, if 0 < F u v then F u v * Real.log (F u v * dM v / π v) else 0) -
     3 * (∑ u : Fin n, ∑ v : Fin n, if 0 < F u v then F u v * Real.log (F u v * dP u / π u) else 0) =
      3 * ∑ u : Fin n, π u * Real.log (dM u / dP u)) := by
  intro dP dM AF
  have hdP_pos : ∀ u : Fin n, 0 < dP u := fun u => by
    dsimp only [dP]; exact_mod_cast (by have := hdeg_out u; omega : 0 < D.outDeg u)
  have hdM_pos : ∀ u : Fin n, 0 < dM u := fun u => by
    dsimp only [dM]; exact_mod_cast (by have := hdeg_in u; omega : 0 < (D.inNbrs u).card)
  have hπ_nn : ∀ u : Fin n, 0 ≤ π u := fun u => by rw [← hπ_out u]; exact Finset.sum_nonneg fun v _ => hF_nn u v
  -- Part 1: pointwise arc inequalities `n₂^+(u) + τ^+(u, v) ≥ d^+(v)` and `n₂^-(v) + τ^-(u, v) ≥ d^-(u)`.
  have h1 : AF ≤ ∑ u : Fin n, (π u / dP u) * (-(svb3Row D u : ℝ)) +
      ∑ u : Fin n, ∑ v : Fin n, F u v * ((tauPlus D u v : ℝ) / dP u + (tauMinus D u v : ℝ) / dP v) := by
    have hR_sum : ∑ u : Fin n, (π u / dP u) * (-(svb3Row D u : ℝ)) =
        ∑ u : Fin n, ∑ v : Fin n, F u v *
          ((((strictTwoOutShell D u).card : ℝ) / dP u) +
           (((strictTwoInShell D v).card : ℝ) / dP v) + 2 * dM v / dP v - 4) := by
      have hout_f : ∀ g : Fin n → ℝ, ∑ u : Fin n, π u * g u = ∑ u : Fin n, ∑ v : Fin n, F u v * g u := fun g =>
        Finset.sum_congr rfl fun u _ => by rw [← hπ_out u, Finset.sum_mul]
      have hin_f : ∀ g : Fin n → ℝ, ∑ v : Fin n, π v * g v = ∑ u : Fin n, ∑ v : Fin n, F u v * g v := fun g => by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun v _ => by rw [← hπ_in v, Finset.sum_mul]
      have hpt : ∀ u : Fin n, (π u / dP u) * (-(svb3Row D u : ℝ)) =
          π u * (((strictTwoOutShell D u).card : ℝ) / dP u) +
          π u * (((strictTwoInShell D u).card : ℝ) / dP u + 2 * dM u / dP u - 4) := fun u => by
        have hne : (D.outDeg u : ℝ) ≠ 0 := (hdP_pos u).ne'
        dsimp only [svb3Row, dP, dM]; push_cast; field_simp [hne]; ring
      rw [Finset.sum_congr rfl (fun u _ => hpt u), Finset.sum_add_distrib, hout_f, hin_f, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => by ring
    rw [hR_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases huv : D.adj u v = true
    · have hplus : (D.outDeg v : ℕ) ≤ (strictTwoOutShell D u).card + tauPlus D u v := by
        have hs := Finset.card_sdiff_add_card_inter (D.outNbrs v) (D.outNbrs u)
        have hle := Finset.card_le_card (svb_out_sdiff_sub_shell D huv)
        have hcomm : D.outNbrs v ∩ D.outNbrs u = D.outNbrs u ∩ D.outNbrs v := Finset.inter_comm _ _
        dsimp only [OrientedDigraph.outDeg, tauPlus]; rw [hcomm] at hs; omega
      have hminus : (D.inNbrs u).card ≤ (strictTwoInShell D v).card + tauMinus D u v := by
        have hs := Finset.card_sdiff_add_card_inter (D.inNbrs u) (D.inNbrs v)
        have hle := Finset.card_le_card (svb_in_sdiff_sub_shell D huv)
        dsimp only [tauMinus]; omega
      have hpR : dP v ≤ ((strictTwoOutShell D u).card : ℝ) + (tauPlus D u v : ℝ) := by
        dsimp only [dP]; exact_mod_cast hplus
      have hmR : dM u ≤ ((strictTwoInShell D v).card : ℝ) + (tauMinus D u v : ℝ) := by
        dsimp only [dM]; exact_mod_cast hminus
      have hdiv1 : dP v / dP u ≤ ((strictTwoOutShell D u).card : ℝ) / dP u + (tauPlus D u v : ℝ) / dP u := by
        rw [← add_div]; exact div_le_div_of_nonneg_right hpR (hdP_pos u).le
      have hdiv2 : dM u / dP v ≤ ((strictTwoInShell D v).card : ℝ) / dP v + (tauMinus D u v : ℝ) / dP v := by
        rw [← add_div]; exact div_le_div_of_nonneg_right hmR (hdP_pos v).le
      have hmul := mul_le_mul_of_nonneg_left (show dP v / dP u + dM u / dP v + 2 * dM v / dP v - 4 ≤
        ((((strictTwoOutShell D u).card : ℝ) / dP u) + (((strictTwoInShell D v).card : ℝ) / dP v) +
          2 * dM v / dP v - 4) + ((tauPlus D u v : ℝ) / dP u + (tauMinus D u v : ℝ) / dP v) by linarith)
        (hF_nn u v)
      linarith
    · have hf0 : F u v = 0 := hF_supp u v (Bool.eq_false_iff.mpr huv)
      simp [hf0]
  -- Part 2: `z - 1 ≥ log z` telescoping.
  have h2 : 3 * ∑ u : Fin n, π u * Real.log (dM u / dP u) ≤ AF := by
    have hpt : ∀ u v : Fin n,
        F u v * (Real.log (dP v / dP u) + Real.log (dM u / dP v) + 2 * Real.log (dM v / dP v)) ≤
        F u v * (dP v / dP u + dM u / dP v + 2 * dM v / dP v - 4) := fun u v => by
      refine mul_le_mul_of_nonneg_left ?_ (hF_nn u v)
      have l1 := Real.log_le_sub_one_of_pos (div_pos (hdP_pos v) (hdP_pos u))
      have l2 := Real.log_le_sub_one_of_pos (div_pos (hdM_pos u) (hdP_pos v))
      have l3 := Real.log_le_sub_one_of_pos (div_pos (hdM_pos v) (hdP_pos v))
      have hmul2 : 2 * (dM v / dP v) = 2 * dM v / dP v := by ring
      linarith
    have hsum := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) =>
      Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hpt u v
    have htel : ∑ u : Fin n, ∑ v : Fin n,
          F u v * (Real.log (dP v / dP u) + Real.log (dM u / dP v) + 2 * Real.log (dM v / dP v)) =
        3 * ∑ u : Fin n, π u * Real.log (dM u / dP u) := by
      have hlog : ∀ u v : Fin n,
          F u v * (Real.log (dP v / dP u) + Real.log (dM u / dP v) + 2 * Real.log (dM v / dP v)) =
          F u v * (Real.log (dM u) - Real.log (dP u)) + F u v * (2 * Real.log (dM v) - 2 * Real.log (dP v)) := fun u v => by
        rw [Real.log_div (hdP_pos v).ne' (hdP_pos u).ne',
            Real.log_div (hdM_pos u).ne' (hdP_pos v).ne',
            Real.log_div (hdM_pos v).ne' (hdP_pos v).ne']; ring
      simp_rw [hlog, Finset.sum_add_distrib]
      have hA : ∑ u : Fin n, ∑ v : Fin n, F u v * (Real.log (dM u) - Real.log (dP u)) =
          ∑ u : Fin n, π u * Real.log (dM u / dP u) :=
        Finset.sum_congr rfl fun u _ => by
          rw [← Finset.sum_mul, hπ_out u, Real.log_div (hdM_pos u).ne' (hdP_pos u).ne']
      have hB : ∑ u : Fin n, ∑ v : Fin n, F u v * (2 * Real.log (dM v) - 2 * Real.log (dP v)) =
          2 * ∑ v : Fin n, π v * Real.log (dM v / dP v) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => by
          rw [← Finset.sum_mul, hπ_in v, Real.log_div (hdM_pos v).ne' (hdP_pos v).ne']; ring
      rw [hA, hB]; ring
    linarith
  -- Part 3: Exact `-3` KL divergence identity.
  have h3 : 3 * (∑ v : Fin n, ∑ u : Fin n, if 0 < F u v then F u v * Real.log (F u v * dM v / π v) else 0) -
      3 * (∑ u : Fin n, ∑ v : Fin n, if 0 < F u v then F u v * Real.log (F u v * dP u / π u) else 0) =
      3 * ∑ u : Fin n, π u * Real.log (dM u / dP u) := by
    have hcomm : ∑ v : Fin n, ∑ u : Fin n, (if 0 < F u v then F u v * Real.log (F u v * dM v / π v) else 0) =
        ∑ u : Fin n, ∑ v : Fin n, (if 0 < F u v then F u v * Real.log (F u v * dM v / π v) else 0) :=
      Finset.sum_comm
    rw [hcomm, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    have hπ_pos_of_F : ∀ u v : Fin n, 0 < F u v → 0 < π u ∧ 0 < π v := fun u v hpos =>
      ⟨lt_of_lt_of_le hpos (by rw [← hπ_out u]; exact Finset.single_le_sum (fun j _ => hF_nn u j) (Finset.mem_univ v)),
       lt_of_lt_of_le hpos (by rw [← hπ_in v]; exact Finset.single_le_sum (fun i _ => hF_nn i v) (Finset.mem_univ u))⟩
    have hsplit : ∑ u : Fin n, ((∑ v : Fin n, if 0 < F u v then F u v * Real.log (F u v * dM v / π v) else 0) -
          (∑ v : Fin n, if 0 < F u v then F u v * Real.log (F u v * dP u / π u) else 0)) =
        (∑ u : Fin n, ∑ v : Fin n, F u v * (Real.log (dM v) - Real.log (π v))) -
        (∑ u : Fin n, ∑ v : Fin n, F u v * (Real.log (dP u) - Real.log (π u))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hpos : 0 < F u v
      · obtain ⟨hπu, hπv⟩ := hπ_pos_of_F u v hpos
        simp only [hpos, ↓reduceIte]
        rw [Real.log_div (mul_pos hpos (hdM_pos v)).ne' hπv.ne', Real.log_mul hpos.ne' (hdM_pos v).ne',
            Real.log_div (mul_pos hpos (hdP_pos u)).ne' hπu.ne', Real.log_mul hpos.ne' (hdP_pos u).ne']
        ring
      · have hf0 : F u v = 0 := le_antisymm (not_lt.mp hpos) (hF_nn u v)
        simp [hf0]
    rw [hsplit]
    have hA : ∑ u : Fin n, ∑ v : Fin n, F u v * (Real.log (dM v) - Real.log (π v)) =
        ∑ v : Fin n, π v * (Real.log (dM v) - Real.log (π v)) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun v _ => by rw [← Finset.sum_mul, hπ_in v]
    have hB : ∑ u : Fin n, ∑ v : Fin n, F u v * (Real.log (dP u) - Real.log (π u)) =
        ∑ u : Fin n, π u * (Real.log (dP u) - Real.log (π u)) :=
      Finset.sum_congr rfl fun u _ => by rw [← Finset.sum_mul, hπ_out u]
    rw [hA, hB, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Real.log_div (hdM_pos u).ne' (hdP_pos u).ne']; ring
  exact ⟨h1, h2, h3⟩

/-- **Theorem 5.2B (`V82` — Second-Order Inclusion–Exclusion Union-Overlap Circulation Theorem):**
    Upgrades `Thm 5.2A` with the nonnegative 2nd-order union surpluses `Δ₂^+(u), Δ₂^-(v) ≥ 0`! -/
theorem svb3_secondOrder_unionOverlap_circulation {n : ℕ} (D : OrientedDigraph n)
    (hdeg_out : ∀ u : Fin n, 1 ≤ D.outDeg u)
    (F : Fin n → Fin n → ℝ) (hF_nn : ∀ u v, 0 ≤ F u v)
    (hF_supp : ∀ u v, D.adj u v = false → F u v = 0)
    (π : Fin n → ℝ)
    (hπ_out : ∀ u, ∑ v : Fin n, F u v = π u)
    (hπ_in : ∀ v, ∑ u : Fin n, F u v = π v) :
    let dP (u : Fin n) : ℝ := (D.outDeg u : ℝ)
    let dM (u : Fin n) : ℝ := ((D.inNbrs u).card : ℝ)
    ∑ u : Fin n, ∑ v : Fin n, F u v *
      (((dP v - (tauPlus D u v : ℝ) + (svbDelta2Plus D u : ℝ)) / dP u) +
       ((dM u - (tauMinus D u v : ℝ) + (svbDelta2Minus D v : ℝ) + 2 * dM v) / dP v) - 4) ≤
      ∑ u : Fin n, (π u / dP u) * (-(svb3Row D u : ℝ)) := by
  intro dP dM
  have hdP_pos : ∀ u : Fin n, 0 < dP u := fun u => by
    dsimp only [dP]; exact_mod_cast (by have := hdeg_out u; omega : 0 < D.outDeg u)
  have hR_sum : ∑ u : Fin n, (π u / dP u) * (-(svb3Row D u : ℝ)) =
      ∑ u : Fin n, ∑ v : Fin n, F u v *
        ((((strictTwoOutShell D u).card : ℝ) / dP u) +
         (((strictTwoInShell D v).card : ℝ) / dP v) + 2 * dM v / dP v - 4) := by
    have hout_f : ∀ g : Fin n → ℝ, ∑ u : Fin n, π u * g u = ∑ u : Fin n, ∑ v : Fin n, F u v * g u := fun g =>
      Finset.sum_congr rfl fun u _ => by rw [← hπ_out u, Finset.sum_mul]
    have hin_f : ∀ g : Fin n → ℝ, ∑ v : Fin n, π v * g v = ∑ u : Fin n, ∑ v : Fin n, F u v * g v := fun g => by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun v _ => by rw [← hπ_in v, Finset.sum_mul]
    have hpt : ∀ u : Fin n, (π u / dP u) * (-(svb3Row D u : ℝ)) =
        π u * (((strictTwoOutShell D u).card : ℝ) / dP u) +
        π u * (((strictTwoInShell D u).card : ℝ) / dP u + 2 * dM u / dP u - 4) := fun u => by
      have hne : (D.outDeg u : ℝ) ≠ 0 := (hdP_pos u).ne'
      dsimp only [svb3Row, dP, dM]; push_cast; field_simp [hne]; ring
    rw [Finset.sum_congr rfl (fun u _ => hpt u), Finset.sum_add_distrib, hout_f, hin_f, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => by ring
  rw [hR_sum]
  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
  by_cases huv : D.adj u v = true
  · refine mul_le_mul_of_nonneg_left ?_ (hF_nn u v)
    have hv_mem : v ∈ D.outNbrs u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩
    have hu_mem : u ∈ D.inNbrs v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩
    have hlb1_p : (D.outNbrs v \ D.outNbrs u).card ≤ svbLb1Plus D u :=
      Finset.le_sup (f := fun w => (D.outNbrs w \ D.outNbrs u).card) hv_mem
    have hlb1_m : (D.inNbrs u \ D.inNbrs v).card ≤ svbLb1Minus D v :=
      Finset.le_sup (f := fun w => (D.inNbrs w \ D.inNbrs v).card) hu_mem
    have hlb2_ge1_p : svbLb1Plus D u ≤ svbLb2Plus D u := le_max_left _ _
    have hlb2_ge1_m : svbLb1Minus D v ≤ svbLb2Minus D v := le_max_left _ _
    have hshell_p := (svb_lb2_le_shell D u).1
    have hshell_m := (svb_lb2_le_shell D v).2
    have hsd_p : (D.outNbrs v \ D.outNbrs u).card + tauPlus D u v = D.outDeg v := by
      have hs := Finset.card_sdiff_add_card_inter (D.outNbrs v) (D.outNbrs u)
      have hc : D.outNbrs v ∩ D.outNbrs u = D.outNbrs u ∩ D.outNbrs v := Finset.inter_comm _ _
      dsimp only [OrientedDigraph.outDeg, tauPlus]; rw [hc] at hs; exact hs
    have hsd_m : (D.inNbrs u \ D.inNbrs v).card + tauMinus D u v = (D.inNbrs u).card :=
      Finset.card_sdiff_add_card_inter (D.inNbrs u) (D.inNbrs v)
    have hp_nat : D.outDeg v + svbDelta2Plus D u ≤ (strictTwoOutShell D u).card + tauPlus D u v := by
      dsimp only [svbDelta2Plus]; omega
    have hm_nat : (D.inNbrs u).card + svbDelta2Minus D v ≤ (strictTwoInShell D v).card + tauMinus D u v := by
      dsimp only [svbDelta2Minus]; omega
    have hpR : dP v - (tauPlus D u v : ℝ) + (svbDelta2Plus D u : ℝ) ≤ ((strictTwoOutShell D u).card : ℝ) := by
      have : (D.outDeg v : ℝ) + (svbDelta2Plus D u : ℝ) ≤
          ((strictTwoOutShell D u).card : ℝ) + (tauPlus D u v : ℝ) := by exact_mod_cast hp_nat
      dsimp only [dP]; linarith
    have hmR : dM u - (tauMinus D u v : ℝ) + (svbDelta2Minus D v : ℝ) ≤ ((strictTwoInShell D v).card : ℝ) := by
      have : ((D.inNbrs u).card : ℝ) + (svbDelta2Minus D v : ℝ) ≤
          ((strictTwoInShell D v).card : ℝ) + (tauMinus D u v : ℝ) := by exact_mod_cast hm_nat
      dsimp only [dM]; linarith
    have h1 := div_le_div_of_nonneg_right hpR (hdP_pos u).le
    have h2 : (dM u - (tauMinus D u v : ℝ) + (svbDelta2Minus D v : ℝ) + 2 * dM v) / dP v ≤
        ((strictTwoInShell D v).card : ℝ) / dP v + 2 * dM v / dP v := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) (hdP_pos v).le
    linarith
  · have hf0 : F u v = 0 := hF_supp u v (Bool.eq_false_iff.mpr huv)
    simp [hf0]

/-- **Theorem 5.2C(1) (`V82` — Universal `n₂^± ≥ 1` & `V₂` In-Degree Lock `d^+(u) = 2 → d^-(u) ≤ 2`):**
    On ANY strongly connected `QFree(2)` digraph (`n ≥ 3`) satisfying `(SVB-RELAX)`
    (`svb3Row D i ≥ 0 ∀ i` and `∃ r, 0 < svb3Row D r`), every vertex obeys `n₂^+(u) ≥ 1`, `n₂^-(u) ≥ 1`,
    `d^+(u) ≥ 2`, AND every `d^+(u) = 2` vertex satisfies `d^-(u) ≤ 2`! -/
theorem svbRelax_n2_ge_one_and_v2_inDeg_le_two {n : ℕ} (hn : 3 ≤ n) (D : OrientedDigraph n)
    (hsc : IsStronglyConnected D)
    (hNonneg : ∀ i : Fin n, 0 ≤ svb3Row D i) (hPos : ∃ r : Fin n, 0 < svb3Row D r) :
    (∀ u : Fin n, 1 ≤ (strictTwoOutShell D u).card ∧ 1 ≤ (strictTwoInShell D u).card) ∧
    (∀ u : Fin n, 2 ≤ D.outDeg u) ∧
    (∀ u : Fin n, D.outDeg u = 2 → (D.inNbrs u).card ≤ 2) := by
  have hd_pos : ∀ u : Fin n, 1 ≤ D.outDeg u ∧ 1 ≤ (D.inNbrs u).card := fun u => by
    obtain ⟨v, hvu⟩ : ∃ v : Fin n, v ≠ u := by
      by_cases h0 : u.val = 0
      · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
    obtain ⟨k1, hw1⟩ := hsc u v
    have ho : 1 ≤ D.outDeg u := by
      cases k1 with
      | zero => exact absurd hw1 hvu.symm
      | succ k1 => rcases hw1 with ⟨w, huw, _⟩; exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩⟩
    obtain ⟨k2, hw2⟩ := hsc v u
    have hi : 1 ≤ (D.inNbrs u).card := by
      have hlast : ∀ (k : ℕ) (a b : Fin n), a ≠ b → D.hasWalk k a b → ∃ z : Fin n, D.adj z b = true := by
        intro k; induction k with
        | zero => intro a b hne h; exact absurd h hne
        | succ k ih =>
            intro a b _ ⟨z, haz, hzb⟩
            by_cases hzb_eq : z = b
            · subst hzb_eq; exact ⟨a, haz⟩
            · exact ih z b hzb_eq hzb
      obtain ⟨z, hzu⟩ := hlast k2 v u hvu hw2
      exact Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzu⟩⟩
    exact ⟨ho, hi⟩
  -- Step 1: `n₂^-(u) ≥ 1` and `n₂^+(u) ≥ 1` for every vertex `u`!
  have hn2_ge1 : ∀ u : Fin n, 1 ≤ (strictTwoOutShell D u).card ∧ 1 ≤ (strictTwoInShell D u).card := fun u => by
    constructor
    · by_contra h0
      have hcard0 : (strictTwoOutShell D u).card = 0 := by omega
      have hout_cl : ∀ v ∈ D.outNbrs u, ∀ w : Fin n, D.adj v w = true → w ∈ D.outNbrs u := fun v hv w hvw => by
        by_contra hwn
        have hmem : w ∈ strictTwoOutShell D u := svb_out_sdiff_sub_shell D (Finset.mem_filter.mp hv).2
          (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩, hwn⟩)
        have := Finset.card_pos.mpr ⟨w, hmem⟩; omega
      have hwalk_cl : ∀ (t : ℕ) (x y : Fin n), x ∈ D.outNbrs u → D.hasWalk t x y → y ∈ D.outNbrs u := by
        intro t; induction t with
        | zero => intro x y hx h; change x = y at h; exact h ▸ hx
        | succ t ih => intro x y hx ⟨z, hxz, hzy⟩; exact ih z y (hout_cl x hx z hxz) hzy
      obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (hd_pos u).1
      obtain ⟨t, hwt⟩ := hsc v0 u
      have hu_in : u ∈ D.outNbrs u := hwalk_cl t v0 u hv0 hwt
      have := (Finset.mem_filter.mp hu_in).2; rw [D.irrefl] at this; cases this
    · by_contra h0
      have hcard0 : (strictTwoInShell D u).card = 0 := by omega
      have hin_cl : ∀ v ∈ D.inNbrs u, ∀ w : Fin n, D.adj w v = true → w ∈ D.inNbrs u := fun v hv w hwv => by
        by_contra hwn
        have hmem : w ∈ strictTwoInShell D u := svb_in_sdiff_sub_shell D (Finset.mem_filter.mp hv).2
          (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwv⟩, hwn⟩)
        have := Finset.card_pos.mpr ⟨w, hmem⟩; omega
      have hwalk_cl : ∀ (t : ℕ) (x y : Fin n), y ∈ D.inNbrs u → D.hasWalk t x y → x ∈ D.inNbrs u := by
        intro t; induction t with
        | zero => intro x y hy h; change x = y at h; exact h.symm ▸ hy
        | succ t ih => intro x y hy ⟨z, hxz, hzy⟩; exact hin_cl z (ih z y hy hzy) x hxz
      obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (hd_pos u).2
      obtain ⟨t, hwt⟩ := hsc u v0
      have hu_in : u ∈ D.inNbrs u := hwalk_cl t u v0 hv0 hwt
      have := (Finset.mem_filter.mp hu_in).2; rw [D.irrefl] at this; cases this
  -- Step 2: `δ^+(D) ≥ 2` (if `d^+(z) = 1`, `R_G(z) ≥ 0` forces `d^+(w) = 1` for its out-neighbor `w`,
  -- propagating across the whole SC digraph so `d^+ = d^- = n₂^+ = n₂^- = 1` and `R_G ≡ 0`, contradicting `hPos`!).
  have hdeg_ge2 : ∀ u : Fin n, 2 ≤ D.outDeg u := fun u0 => by
    by_contra hlt
    have hu0_1 : D.outDeg u0 = 1 := by have := (hd_pos u0).1; omega
    have hprop : ∀ z : Fin n, D.outDeg z = 1 → ∀ w : Fin n, D.adj z w = true → D.outDeg w = 1 := fun z hz w hzw => by
      have hOw : D.outNbrs z = {w} := by
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hz
        have hw_mem : w ∈ D.outNbrs z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzw⟩
        rw [hx, Finset.mem_singleton] at hw_mem; subst hw_mem; exact hx
      have hsub : D.outNbrs w ⊆ strictTwoOutShell D z := fun y hy => by
        have hwy : D.adj w y = true := (Finset.mem_filter.mp hy).2
        have hyn : y ∉ D.outNbrs z := by
          rw [hOw, Finset.mem_singleton]; intro hyeq; subst hyeq; rw [D.irrefl] at hwy; cases hwy
        exact svb_out_sdiff_sub_shell D hzw (Finset.mem_sdiff.mpr ⟨hy, hyn⟩)
      have hn2p_ge : D.outDeg w ≤ (strictTwoOutShell D z).card := Finset.card_le_card hsub
      have hr := hNonneg z
      dsimp only [svb3Row] at hr
      have hi1 := (hd_pos z).2
      have hn2m1 := (hn2_ge1 z).2
      have hw1 := (hd_pos w).1
      omega
    have hall1 : ∀ z : Fin n, D.outDeg z = 1 := fun z => by
      obtain ⟨k, hwk⟩ := hsc u0 z
      have hwalk1 : ∀ (t : ℕ) (a b : Fin n), D.outDeg a = 1 → D.hasWalk t a b → D.outDeg b = 1 := by
        intro t; induction t with
        | zero => intro a b ha h; change a = b at h; exact h ▸ ha
        | succ t ih => intro a b ha ⟨c, hac, hcb⟩; exact ih c b (hprop a ha c hac) hcb
      exact hwalk1 k u0 z hu0_1 hwk
    obtain ⟨r, hr_pos⟩ := hPos
    have hr1 := hall1 r; have hi1 := (hd_pos r).2
    have hp1 := (hn2_ge1 r).1; have hm1 := (hn2_ge1 r).2
    dsimp only [svb3Row] at hr_pos; omega
  -- Step 3: `d^+(u) = 2 → d^-(u) ≤ 2`!
  refine ⟨hn2_ge1, hdeg_ge2, fun u hu2 => ?_⟩
  obtain ⟨x, y, hxy, hOu⟩ := Finset.card_eq_two.mp hu2
  have hx_mem : x ∈ D.outNbrs u := by rw [hOu]; simp
  have hy_mem : y ∈ D.outNbrs u := by rw [hOu]; simp
  have hx_adj : D.adj u x = true := (Finset.mem_filter.mp hx_mem).2
  have hy_adj : D.adj u y = true := (Finset.mem_filter.mp hy_mem).2
  -- By `QFree(2)`, either `x ↛ y` or `y ↛ x`; pick `w ∈ {x, y}` with `O(w) ∩ O(u) = ∅`!
  have hw_ex : ∃ w ∈ D.outNbrs u, D.outNbrs w ⊆ strictTwoOutShell D u := by
    by_cases hxy_adj : D.adj x y = true
    · refine ⟨y, hy_mem, fun z hz => ?_⟩
      have hyz : D.adj y z = true := (Finset.mem_filter.mp hz).2
      have hzn : z ∉ D.outNbrs u := by
        rw [hOu, Finset.mem_insert, Finset.mem_singleton]; rintro (hzx | hzy)
        · rw [hzx, D.antisymm x y hxy_adj] at hyz; cases hyz
        · rw [hzy, D.irrefl] at hyz; cases hyz
      exact svb_out_sdiff_sub_shell D hy_adj (Finset.mem_sdiff.mpr ⟨hz, hzn⟩)
    · refine ⟨x, hx_mem, fun z hz => ?_⟩
      have hxz : D.adj x z = true := (Finset.mem_filter.mp hz).2
      have hzn : z ∉ D.outNbrs u := by
        rw [hOu, Finset.mem_insert, Finset.mem_singleton]; rintro (hzx | hzy)
        · rw [hzx, D.irrefl] at hxz; cases hxz
        · rw [hzy] at hxz; exact hxy_adj hxz
      exact svb_out_sdiff_sub_shell D hx_adj (Finset.mem_sdiff.mpr ⟨hz, hzn⟩)
  obtain ⟨w, _, hw_sub⟩ := hw_ex
  have hn2p_ge2 : 2 ≤ (strictTwoOutShell D u).card := (hdeg_ge2 w).trans (Finset.card_le_card hw_sub)
  have hn2m_ge1 : 1 ≤ (strictTwoInShell D u).card := (hn2_ge1 u).2
  have hru := hNonneg u
  dsimp only [svb3Row] at hru
  omega

/-- **Theorem 5.2C(2) (`V82` — Eulerian `(τ^+ = τ^- = 0)`-Cycle Rigidity):**
    On ANY Eulerian `QFree(2)` digraph with `svb3Row D u ≥ 0` everywhere, along ANY directed
    cycle `C` (`f : Fin L → Fin n`, `L ≥ 1`) whose arcs satisfy `τ^+(f i, f (i+1)) = τ^-(f i, f (i+1)) = 0`,
    every vertex on `C` obeys `svb3Row D (f i) = 0` and constant out-degree `D.outDeg (f i) = D.outDeg (f (i+1))`! -/
theorem svbRelax_eulerian_zeroTauCycle_rigidity {n L : ℕ} (hL : 1 ≤ L) (D : OrientedDigraph n)
    (hEul : D.IsEulerian) (hNonneg : ∀ u : Fin n, 0 ≤ svb3Row D u)
    (f : Fin L → Fin n)
    (hcyc : ∀ i : Fin L, D.adj (f i) (f ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩) = true)
    (hzero : ∀ i : Fin L,
      tauPlus D (f i) (f ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩) = 0 ∧
      tauMinus D (f i) (f ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩) = 0) :
    (∀ i : Fin L, svb3Row D (f i) = 0) ∧
    (∀ i : Fin L, D.outDeg (f i) = D.outDeg (f ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩)) := by
  let next (i : Fin L) : Fin L := ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩
  have hdeg_pos : ∀ i : Fin L, 0 < (D.outDeg (f i) : ℝ) := fun i => by
    exact_mod_cast (Finset.card_pos.mpr ⟨f (next i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcyc i⟩⟩)
  -- Per-arc inequality: `-(R_G(u) / d^+(u))` summed over `i : Fin L` dominates `∑ (d^+(u) - d^+(v))² / (d^+(u) d^+(v))`!
  have hsum_ineq :
      ∑ i : Fin L, ((D.outDeg (f i) : ℝ) - (D.outDeg (f (next i)) : ℝ)) ^ 2 /
          ((D.outDeg (f i) : ℝ) * (D.outDeg (f (next i)) : ℝ)) ≤
      ∑ i : Fin L, (-(svb3Row D (f i) : ℝ)) / (D.outDeg (f i) : ℝ) := by
    have hshift : ∀ g : Fin L → ℝ, ∑ i : Fin L, g (next i) = ∑ i : Fin L, g i := fun g =>
      Finset.sum_bij (fun i _ => next i) (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ heq => Fin.ext <| by
          have hv := congrArg Fin.val heq; dsimp [next] at hv
          have ha := a.isLt; have hb := b.isLt
          by_cases h1 : a.val + 1 < L <;> by_cases h2 : b.val + 1 < L
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
          · have hbL : b.val + 1 = L := by omega
            rw [Nat.mod_eq_of_lt h1, hbL, Nat.mod_self] at hv; omega
          · have haL : a.val + 1 = L := by omega
            rw [haL, Nat.mod_self, Nat.mod_eq_of_lt h2] at hv; omega
          · omega)
        (fun b _ => ⟨⟨(b.val + L - 1) % L, Nat.mod_lt _ (by omega)⟩, Finset.mem_univ _, Fin.ext <| by
          have hb := b.isLt; dsimp [next]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show b.val + L - 1 + 1 = b.val + L by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hb]⟩)
        (fun _ _ => rfl)
    have hrhs_rew : ∑ i : Fin L, (-(svb3Row D (f i) : ℝ)) / (D.outDeg (f i) : ℝ) =
        ∑ i : Fin L, (((strictTwoOutShell D (f i)).card : ℝ) / (D.outDeg (f i) : ℝ) +
          ((strictTwoInShell D (f (next i))).card : ℝ) / (D.outDeg (f (next i)) : ℝ) - 2) := by
      have h1 : ∀ i : Fin L, (-(svb3Row D (f i) : ℝ)) / (D.outDeg (f i) : ℝ) =
          ((strictTwoOutShell D (f i)).card : ℝ) / (D.outDeg (f i) : ℝ) +
          (((strictTwoInShell D (f i)).card : ℝ) / (D.outDeg (f i) : ℝ) - 2) := fun i => by
        dsimp only [svb3Row]; have he := hEul (f i)
        have hd_eq : ((D.inNbrs (f i)).card : ℝ) = (D.outDeg (f i) : ℝ) := by exact_mod_cast he.symm
        push_cast; rw [hd_eq]; field_simp [(hdeg_pos i).ne']; ring
      simp_rw [h1, Finset.sum_add_distrib]
      rw [← hshift (fun i => ((strictTwoInShell D (f i)).card : ℝ) / (D.outDeg (f i) : ℝ) - 2),
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hrhs_rew]
    refine Finset.sum_le_sum fun i _ => ?_
    have hplus : D.outDeg (f (next i)) ≤ (strictTwoOutShell D (f i)).card := by
      have hs := Finset.card_sdiff_add_card_inter (D.outNbrs (f (next i))) (D.outNbrs (f i))
      have hc : D.outNbrs (f (next i)) ∩ D.outNbrs (f i) = D.outNbrs (f i) ∩ D.outNbrs (f (next i)) :=
        Finset.inter_comm _ _
      have hz : (D.outNbrs (f i) ∩ D.outNbrs (f (next i))).card = 0 := (hzero i).1
      have hle : (D.outNbrs (f (next i)) \ D.outNbrs (f i)).card ≤ (strictTwoOutShell D (f i)).card :=
        Finset.card_le_card (svb_out_sdiff_sub_shell D (hcyc i))
      dsimp only [OrientedDigraph.outDeg]; rw [hc, hz] at hs; omega
    have hminus : D.outDeg (f i) ≤ (strictTwoInShell D (f (next i))).card := by
      have hs := Finset.card_sdiff_add_card_inter (D.inNbrs (f i)) (D.inNbrs (f (next i)))
      have hz : (D.inNbrs (f i) ∩ D.inNbrs (f (next i))).card = 0 := (hzero i).2
      have hle : (D.inNbrs (f i) \ D.inNbrs (f (next i))).card ≤ (strictTwoInShell D (f (next i))).card :=
        Finset.card_le_card (svb_in_sdiff_sub_shell D (hcyc i))
      have he := hEul (f i)
      dsimp only [OrientedDigraph.outDeg] at he ⊢; rw [hz] at hs; omega
    have hpR : (D.outDeg (f (next i)) : ℝ) ≤ ((strictTwoOutShell D (f i)).card : ℝ) := by exact_mod_cast hplus
    have hmR : (D.outDeg (f i) : ℝ) ≤ ((strictTwoInShell D (f (next i))).card : ℝ) := by exact_mod_cast hminus
    have hsq_eq : ((D.outDeg (f i) : ℝ) - (D.outDeg (f (next i)) : ℝ)) ^ 2 /
        ((D.outDeg (f i) : ℝ) * (D.outDeg (f (next i)) : ℝ)) =
        (D.outDeg (f (next i)) : ℝ) / (D.outDeg (f i) : ℝ) +
        (D.outDeg (f i) : ℝ) / (D.outDeg (f (next i)) : ℝ) - 2 := by
      field_simp [(hdeg_pos i).ne', (hdeg_pos (next i)).ne']; ring
    rw [hsq_eq]
    have h1 := div_le_div_of_nonneg_right hpR (hdeg_pos i).le
    have h2 := div_le_div_of_nonneg_right hmR (hdeg_pos (next i)).le
    linarith
  have hlhs_nn : 0 ≤ ∑ i : Fin L, ((D.outDeg (f i) : ℝ) - (D.outDeg (f (next i)) : ℝ)) ^ 2 /
      ((D.outDeg (f i) : ℝ) * (D.outDeg (f (next i)) : ℝ)) :=
    Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (mul_pos (hdeg_pos i) (hdeg_pos (next i))).le
  have hrhs_np : ∑ i : Fin L, (-(svb3Row D (f i) : ℝ)) / (D.outDeg (f i) : ℝ) ≤ 0 :=
    Finset.sum_nonpos fun i _ => div_nonpos_of_nonpos_of_nonneg
      (by have hnn : (0 : ℝ) ≤ (svb3Row D (f i) : ℝ) := by exact_mod_cast hNonneg (f i)
          linarith)
      (hdeg_pos i).le
  have hlhs_0 : ∑ i : Fin L, ((D.outDeg (f i) : ℝ) - (D.outDeg (f (next i)) : ℝ)) ^ 2 /
      ((D.outDeg (f i) : ℝ) * (D.outDeg (f (next i)) : ℝ)) = 0 := le_antisymm (hsum_ineq.trans hrhs_np) hlhs_nn
  have hrhs_0 : ∑ i : Fin L, (svb3Row D (f i) : ℝ) / (D.outDeg (f i) : ℝ) = 0 := by
    have hneg : ∑ i : Fin L, (-(svb3Row D (f i) : ℝ)) / (D.outDeg (f i) : ℝ) = 0 :=
      le_antisymm hrhs_np (hlhs_nn.trans hsum_ineq)
    have heq : ∑ i : Fin L, (-(svb3Row D (f i) : ℝ)) / (D.outDeg (f i) : ℝ) =
        -(∑ i : Fin L, (svb3Row D (f i) : ℝ) / (D.outDeg (f i) : ℝ)) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    linarith
  constructor
  · intro i
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      div_nonneg (by exact_mod_cast hNonneg (f j)) (hdeg_pos j).le).mp hrhs_0 i (Finset.mem_univ i)
    have hnum0 : (svb3Row D (f i) : ℝ) = 0 := (div_eq_zero_iff.mp hterm0).resolve_right (hdeg_pos i).ne'
    exact_mod_cast hnum0
  · intro i
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      div_nonneg (sq_nonneg _) (mul_pos (hdeg_pos j) (hdeg_pos (next j))).le).mp hlhs_0 i (Finset.mem_univ i)
    have hsq0 : ((D.outDeg (f i) : ℝ) - (D.outDeg (f (next i)) : ℝ)) ^ 2 = 0 :=
      (div_eq_zero_iff.mp hterm0).resolve_right (mul_pos (hdeg_pos i) (hdeg_pos (next i))).ne'
    have heqR : (D.outDeg (f i) : ℝ) = (D.outDeg (f (next i)) : ℝ) := by nlinarith
    exact_mod_cast heqR

/-- **Theorem 5.2C(3) (`V82` — Second-Order Locally-Cyclic Regular Closure):**
    No `d`-out-regular `QFree(2)` digraph in which every vertex obeys `svbLb2Plus D u ≥ d` can
    satisfy `(SVB-RELAX)` (`svb3Row ≥ 0` and `∃ r, 0 < svb3Row r`)! -/
theorem svbRelax_secondOrder_locallyCyclic_regular_closure {n d : ℕ} (D : OrientedDigraph n)
    (hreg : ∀ u : Fin n, D.outDeg u = d)
    (hlb2 : ∀ u : Fin n, d ≤ svbLb2Plus D u)
    (hNonneg : ∀ u : Fin n, 0 ≤ svb3Row D u) :
    ∀ u : Fin n, svb3Row D u = 0 := by
  have hsum_deg : ∑ u : Fin n, (D.inNbrs u).card = ∑ u : Fin n, D.outDeg u := by
    simp only [OrientedDigraph.outDeg, OrientedDigraph.outNbrs, OrientedDigraph.inNbrs, Finset.card_filter]
    exact Finset.sum_comm
  have hsum_shell : ∑ u : Fin n, (strictTwoInShell D u).card = ∑ u : Fin n, (strictTwoOutShell D u).card := by
    have h1 : ∀ u : Fin n, (strictTwoInShell D u).card =
        (Finset.univ.filter fun w : Fin n => D.cumBall 2 w u = true ∧ D.adj w u = false).card := fun u => by
      congr 1; ext w
      simp only [strictTwoInShell, Finset.mem_sdiff, OrientedDigraph.kInBall, OrientedDigraph.inNbrs,
        Finset.mem_filter, Finset.mem_univ, true_and, Bool.eq_false_iff]
    have h2 : ∀ u : Fin n, (strictTwoOutShell D u).card =
        (Finset.univ.filter fun w : Fin n => D.cumBall 2 u w = true ∧ D.adj u w = false).card := fun u => by
      congr 1; ext w
      simp only [strictTwoOutShell, Finset.mem_sdiff, OrientedDigraph.kOutBall, OrientedDigraph.outNbrs,
        Finset.mem_filter, Finset.mem_univ, true_and, Bool.eq_false_iff]
    simp_rw [h1, h2, Finset.card_filter]; exact Finset.sum_comm
  have hsum_svb : ∑ u : Fin n, svb3Row D u ≤ 0 := by
    have hexp : ∑ u : Fin n, svb3Row D u =
        2 * (∑ u : Fin n, (D.outDeg u : ℤ)) - 2 * (∑ u : Fin n, ((strictTwoOutShell D u).card : ℤ)) := by
      unfold svb3Row
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hsd : ∑ u : Fin n, ((D.inNbrs u).card : ℤ) = ∑ u : Fin n, (D.outDeg u : ℤ) := by exact_mod_cast hsum_deg
      have hss : ∑ u : Fin n, ((strictTwoInShell D u).card : ℤ) =
          ∑ u : Fin n, ((strictTwoOutShell D u).card : ℤ) := by exact_mod_cast hsum_shell
      omega
    rw [hexp]
    have hle : ∑ u : Fin n, (D.outDeg u : ℤ) ≤ ∑ u : Fin n, ((strictTwoOutShell D u).card : ℤ) :=
      Finset.sum_le_sum fun u _ => by
        have := (hlb2 u).trans (svb_lb2_le_shell D u).1
        rw [hreg u]; exact_mod_cast this
    omega
  have hsum_eq0 : ∑ u : Fin n, svb3Row D u = 0 :=
    le_antisymm hsum_svb (Finset.sum_nonneg fun u _ => hNonneg u)
  intro u
  exact (Finset.sum_eq_zero_iff_of_nonneg fun v _ => hNonneg v).mp hsum_eq0 u (Finset.mem_univ u)

/-! ==========================================================================
    §5.31D. Part 4 (`V81` Thms 4.1A–D, 4.2B, 4.3A–B) — 2-Level Submodular
            In-Atom Peeling (`κ ≥ d - 2`), Zero-Calculus Full `3.0000`
            `LiteralCH3` Lift, & Donsker–Varadhan `H(π)` on ALL `H[TT_{s_a}]`
    ========================================================================== -/

/-- In-boundary `∂^-(U) := (⋃_{u ∈ U} I_D(u)) \ U` of a vertex subset `U`. -/
def inBdry {n : ℕ} (D : OrientedDigraph n) (U : Finset (Fin n)) : Finset (Fin n) :=
  U.biUnion D.inNbrs \ U

/-- Weighted in-boundary `w(∂^-(U))`. -/
def wInBdry {n : ℕ} (D : OrientedDigraph n) (w : Fin n → ℝ) (U : Finset (Fin n)) : ℝ :=
  ∑ x ∈ inBdry D U, w x

/-- Strict in-fragment predicate: `U ≠ ∅` and `U ∪ ∂^-(U) ⊂neq V`. -/
def IsStrictInFragment {n : ℕ} (D : OrientedDigraph n) (U : Finset (Fin n)) : Prop :=
  U.Nonempty ∧ U ∪ inBdry D U ≠ Finset.univ

private lemma inBdry_weighted_submod {n : ℕ} (D : OrientedDigraph n) (w : Fin n → ℝ)
    (hw_nn : ∀ u, 0 ≤ w u) (A B : Finset (Fin n)) :
    wInBdry D w (A ∪ B) + wInBdry D w (A ∩ B) ≤ wInBdry D w A + wInBdry D w B := by
  let clos (S : Finset (Fin n)) : Finset (Fin n) := S ∪ S.biUnion D.inNbrs
  have hcl_eq : ∀ S : Finset (Fin n), S ∪ inBdry D S = clos S := fun S => by
    ext x; simp only [inBdry, clos, Finset.mem_union, Finset.mem_sdiff]; tauto
  have hsum_cl : ∀ S : Finset (Fin n), wInBdry D w S + ∑ x ∈ S, w x = ∑ x ∈ clos S, w x := fun S => by
    dsimp only [wInBdry]
    have hdisj : Disjoint S (inBdry D S) := Finset.disjoint_sdiff
    rw [add_comm, ← hcl_eq S, Finset.sum_union hdisj]
  have hU : clos (A ∪ B) = clos A ∪ clos B := by
    ext x; simp only [clos, Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro ((ha | hb) | ⟨u, ha | hb, hxu⟩)
      · exact Or.inl (Or.inl ha)
      · exact Or.inr (Or.inl hb)
      · exact Or.inl (Or.inr ⟨u, ha, hxu⟩)
      · exact Or.inr (Or.inr ⟨u, hb, hxu⟩)
    · rintro ((ha | ⟨u, ha, hxu⟩) | (hb | ⟨u, hb, hxu⟩))
      · exact Or.inl (Or.inl ha)
      · exact Or.inr ⟨u, Or.inl ha, hxu⟩
      · exact Or.inl (Or.inr hb)
      · exact Or.inr ⟨u, Or.inr hb, hxu⟩
  have hI : clos (A ∩ B) ⊆ clos A ∩ clos B := fun x hx => by
    simp only [clos, Finset.mem_union, Finset.mem_biUnion, Finset.mem_inter] at hx ⊢
    rcases hx with ⟨ha, hb⟩ | ⟨u, ⟨ha, hb⟩, hxu⟩
    · exact ⟨Or.inl ha, Or.inl hb⟩
    · exact ⟨Or.inr ⟨u, ha, hxu⟩, Or.inr ⟨u, hb, hxu⟩⟩
  have h1 := Finset.sum_union_inter (s₁ := clos A) (s₂ := clos B) (f := w)
  have h2 := Finset.sum_le_sum_of_subset_of_nonneg hI fun x _ _ => hw_nn x
  have h3 := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := w)
  have hcU := hsum_cl (A ∪ B); have hcI := hsum_cl (A ∩ B)
  have hcA := hsum_cl A; have hcB := hsum_cl B
  rw [hU] at hcU; linarith

private lemma boundary_hall_identity {n : ℕ} (D : OrientedDigraph n) (w : Fin n → ℝ)
    (v : Fin n) (X : Finset (Fin n)) (hX : X ⊆ D.inNbrs v) :
    let Y := insert v X
    let S2m := strictTwoInShell D v
    let N_S2m := X.biUnion D.inNbrs ∩ S2m
    (∑ z ∈ N_S2m, w z) - (∑ x ∈ X, w x) = wInBdry D w Y - ∑ u ∈ D.inNbrs v, w u := by
  intro Y S2m N_S2m
  have hv_notI : v ∉ D.inNbrs v := fun h => by have := (Finset.mem_filter.mp h).2; rw [D.irrefl] at this; cases this
  have hv_notX : v ∉ X := fun h => hv_notI (hX h)
  have hbdry_eq : inBdry D Y = (D.inNbrs v \ X) ∪ N_S2m := by
    ext z
    simp only [inBdry, Y, N_S2m, S2m, strictTwoInShell, Finset.mem_sdiff, Finset.mem_union,
      Finset.mem_inter, Finset.mem_biUnion, Finset.mem_insert]
    constructor
    · rintro ⟨⟨u, rfl | huX, hzu⟩, hznY⟩
      · left; exact ⟨hzu, fun hzX => hznY (Or.inr hzX)⟩
      · by_cases hzI : z ∈ D.inNbrs v
        · left; exact ⟨hzI, fun hzX => hznY (Or.inr hzX)⟩
        · right
          have hzv : D.adj u v = true := (Finset.mem_filter.mp (hX huX)).2
          have hz2 : z ∈ D.kInBall 2 v := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (D.cumBall_eq_true_iff 2 z v).mpr ⟨2, by omega, le_rfl, ⟨u, (Finset.mem_filter.mp hzu).2, v, hzv, rfl⟩⟩⟩
          exact ⟨⟨u, huX, hzu⟩, hz2, hzI⟩
    · rintro (⟨hzI, hznX⟩ | ⟨⟨u, huX, hzu⟩, _, hznI⟩)
      · refine ⟨⟨v, Or.inl rfl, hzI⟩, ?_⟩
        rintro (rfl | hzX); exact hv_notI hzI; exact hznX hzX
      · refine ⟨⟨u, Or.inr huX, hzu⟩, ?_⟩
        rintro (hzv | hzX)
        · have huv : D.adj u v = true := (Finset.mem_filter.mp (hX huX)).2
          have hvu : D.adj v u = true := by rw [← hzv]; exact (Finset.mem_filter.mp hzu).2
          rw [D.antisymm u v huv] at hvu; cases hvu
        · exact hznI (hX hzX)
  have hdisj : Disjoint (D.inNbrs v \ X) N_S2m := Finset.disjoint_left.mpr fun z h1 h2 =>
    (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_sdiff.mp h1).1
  have hsum_I : (∑ z ∈ D.inNbrs v \ X, w z) + (∑ x ∈ X, w x) = ∑ u ∈ D.inNbrs v, w u :=
    Finset.sum_sdiff hX
  dsimp only [wInBdry]; rw [hbdry_eq, Finset.sum_union hdisj]; linarith

/-- **Lemma 4.1 (`V81` — No-`n`-Floor `QFree(3)` Disjointness of `O(v)` from `∂^-(Y)`):**
    For any weighted `d`-regular `QFree(3)` digraph `(D, w)` (`w > 0`), any strict in-fragment `A`
    with `w(∂^-(A)) = c < d` and `w(A) ≤ w(B)` (`B = V \ (A ∪ ∂^-(A))`), any `v ∈ A`,
    `X ⊆ I_D(v)`, `Y = {v} ∪ X`, and any `W ⊆ A ∪ Y` with `w(∂^-(W)) ≤ c`:
    `W ∪ ∂^-(W) ≠ V` strictly (ZERO lower bound on `n` or `w(V)`!). -/
theorem qfree3_out_disjoint_bdry_Y {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 3)
    (w : Fin n → ℝ) (hw : ∀ u, 0 < w u) (d : ℝ)
    (hreg_out : ∀ u : Fin n, ∑ z ∈ D.outNbrs u, w z = d)
    (hreg_in : ∀ u : Fin n, ∑ z ∈ D.inNbrs u, w z = d)
    (A : Finset (Fin n)) (hA_lt : wInBdry D w A < d)
    (hAB : ∑ u ∈ A, w u ≤ ∑ u ∈ Finset.univ \ (A ∪ inBdry D A), w u)
    {v : Fin n} (hvA : v ∈ A) (X : Finset (Fin n)) (hX : X ⊆ D.inNbrs v)
    (W : Finset (Fin n)) (hW_sub : W ⊆ A ∪ insert v X) (hW_bdry : wInBdry D w W ≤ wInBdry D w A) :
    W ∪ inBdry D W ≠ Finset.univ := by
  intro hfull
  let B : Finset (Fin n) := Finset.univ \ (A ∪ inBdry D A)
  let Y : Finset (Fin n) := insert v X
  -- Since `Y ⊆ A ∪ ∂^-(A)`, `W ⊆ A ∪ ∂^-(A)`, so `B` is disjoint from `W`, hence `B ⊆ ∂^-(W)`.
  have hY_sub : Y ⊆ A ∪ inBdry D A := fun u hu => by
    rcases Finset.mem_insert.mp hu with rfl | huX
    · exact Finset.mem_union_left _ hvA
    · by_cases huA : u ∈ A
      · exact Finset.mem_union_left _ huA
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
          ⟨Finset.mem_biUnion.mpr ⟨v, hvA, hX huX⟩, huA⟩)
  have hW_in_cl : W ⊆ A ∪ inBdry D A := hW_sub.trans (Finset.union_subset Finset.subset_union_left hY_sub)
  have hB_sub_bdryW : B ⊆ inBdry D W := fun b hb => by
    have hbn : b ∉ A ∪ inBdry D A := (Finset.mem_sdiff.mp hb).2
    have hbnW : b ∉ W := fun h => hbn (hW_in_cl h)
    have hmem : b ∈ W ∪ inBdry D W := hfull.symm ▸ Finset.mem_univ b
    rcases Finset.mem_union.mp hmem with h | h
    · exact absurd h hbnW
    · exact h
  -- Every `b ∈ B` has an arc into `W \ A ⊆ Y`, so `B ⊆ ∂^-(Y)`, whereas `O(v) ∩ (Y ∪ ∂^-(Y)) = ∅` by `QFree(3)`!
  have hOv_sub : D.outNbrs v ⊆ A ∪ inBdry D A := fun z hz => by
    by_contra hzn
    have hzB : z ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzn⟩
    have hz_bdryW : z ∈ inBdry D W := hB_sub_bdryW hzB
    obtain ⟨u, huW, hzu⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hz_bdryW).1
    have hzu_adj : D.adj z u = true := (Finset.mem_filter.mp hzu).2
    have hvz_adj : D.adj v z = true := (Finset.mem_filter.mp hz).2
    have hunA : u ∉ A := fun huA => hzn (Finset.mem_union_right _ (Finset.mem_sdiff.mpr
      ⟨Finset.mem_biUnion.mpr ⟨u, huA, hzu⟩, fun h => hzn (Finset.mem_union_left _ h)⟩))
    have huY : u ∈ Y := by
      rcases Finset.mem_union.mp (hW_sub huW) with h | h
      · exact absurd h hunA
      · exact h
    rcases Finset.mem_insert.mp huY with huv | huX
    · rw [huv] at hzu_adj; rw [D.antisymm v z hvz_adj] at hzu_adj; cases hzu_adj
    · have huv_adj : D.adj u v = true := (Finset.mem_filter.mp (hX huX)).2
      exact hfree ⟨3, by omega, le_rfl, v, ⟨z, hvz_adj, u, hzu_adj, v, huv_adj, rfl⟩⟩
  have hIv_sub : D.inNbrs v ⊆ A ∪ inBdry D A := fun z hz => by
    by_cases hzA : z ∈ A
    · exact Finset.mem_union_left _ hzA
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨v, hvA, hz⟩, hzA⟩)
  -- `{v}`, `I(v)`, `O(v)` are pairwise disjoint subsets of `A ∪ ∂^-(A)`!
  have hdisj_IO : Disjoint (D.inNbrs v) (D.outNbrs v) := Finset.disjoint_left.mpr fun z h1 h2 => by
    have a1 := (Finset.mem_filter.mp h1).2; have a2 := (Finset.mem_filter.mp h2).2
    rw [D.antisymm z v a1] at a2; cases a2
  have hv_notIO : v ∉ D.inNbrs v ∪ D.outNbrs v := by
    simp only [Finset.mem_union, OrientedDigraph.inNbrs, OrientedDigraph.outNbrs,
      Finset.mem_filter, Finset.mem_univ, true_and, D.irrefl]; decide
  have hsub_all : insert v (D.inNbrs v ∪ D.outNbrs v) ⊆ A ∪ inBdry D A :=
    Finset.insert_subset (Finset.mem_union_left _ hvA) (Finset.union_subset hIv_sub hOv_sub)
  have hsum_all := Finset.sum_le_sum_of_subset_of_nonneg hsub_all fun u _ _ => (hw u).le
  have hdisjA : Disjoint A (inBdry D A) := Finset.disjoint_sdiff
  rw [Finset.sum_insert hv_notIO, Finset.sum_union hdisj_IO, hreg_in v, hreg_out v,
      Finset.sum_union hdisjA] at hsum_all
  have hB_le : ∑ u ∈ B, w u ≤ wInBdry D w W :=
    Finset.sum_le_sum_of_subset_of_nonneg hB_sub_bdryW fun u _ _ => (hw u).le
  have hwv : 0 < w v := hw v
  dsimp only [wInBdry] at hA_lt hW_bdry hB_le
  linarith

/-- **Theorems 4.1A–C (`V81` — Weighted-Regular Submodular Atom Hall-Deficiency Ceiling):**
    For any weighted `d`-regular `QFree(3)` digraph `(D, w)` (`w > 0`) with weighted connectivity
    `κ` (`∀ U, IsStrictInFragment D U → κ ≤ wInBdry D w U`), if `U*` is a minimum-`w`-weight strict
    in-fragment with `w(∂^-(U*)) = c* < d` and `w(U*) ≤ w(V \ (U* ∪ ∂^-(U*)))`, then there exists
    `v* ∈ U*` whose weighted Hall deficiency at every `X ⊆ I_D(v*)` is at most `c* - κ`!
    *(In particular, whenever `c* = κ`, exact zero-deficiency weighted `HallPred` holds at `v*`!)* -/
theorem weighted_regular_min_fragment_hall_deficiency {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 3)
    (w : Fin n → ℝ) (hw : ∀ u, 0 < w u) (d κ : ℝ)
    (hreg_out : ∀ u : Fin n, ∑ z ∈ D.outNbrs u, w z = d)
    (hreg_in : ∀ u : Fin n, ∑ z ∈ D.inNbrs u, w z = d)
    (hkap : ∀ U : Finset (Fin n), IsStrictInFragment D U → κ ≤ wInBdry D w U)
    (Ustar : Finset (Fin n)) (hU_frag : IsStrictInFragment D Ustar)
    (hU_lt : wInBdry D w Ustar < d)
    (hU_bal : ∑ u ∈ Ustar, w u ≤ ∑ u ∈ Finset.univ \ (Ustar ∪ inBdry D Ustar), w u)
    (hU_min : ∀ Z : Finset (Fin n), IsStrictInFragment D Z → wInBdry D w Z < d →
      ∑ u ∈ Ustar, w u ≤ ∑ u ∈ Z, w u) :
    ∃ vstar ∈ Ustar, ∀ X ⊆ D.inNbrs vstar,
      (∑ x ∈ X, w x) - (∑ z ∈ X.biUnion D.inNbrs ∩ strictTwoInShell D vstar, w z) ≤
        wInBdry D w Ustar - κ := by
  -- Pick `vstar ∈ Ustar` with `w(I(vstar) ∩ Ustar) < w(Ustar) - w(vstar)` via oriented averaging!
  have hU_card2 : 2 ≤ Ustar.card := by
    obtain ⟨u0, hu0⟩ := hU_frag.1
    by_contra hlt
    have hsing : Ustar = {u0} := by
      have hc : Ustar.card = 1 := by have := Finset.card_pos.mpr ⟨u0, hu0⟩; omega
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc
      rw [hx, Finset.mem_singleton] at hu0; subst hu0; exact hx
    have hbd : inBdry D Ustar = D.inNbrs u0 := by
      rw [hsing]; ext z; simp only [inBdry, Finset.singleton_biUnion, Finset.mem_sdiff, Finset.mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, fun hz => by subst hz; have := (Finset.mem_filter.mp h).2; rw [D.irrefl] at this; cases this⟩⟩
    have heq : wInBdry D w Ustar = d := by dsimp only [wInBdry]; rw [hbd, hreg_in u0]
    linarith
  have hv_ex : ∃ vstar ∈ Ustar, ∃ u_miss ∈ Ustar, u_miss ≠ vstar ∧ D.adj u_miss vstar = false := by
    -- By `QFree(2)`, `∑_{v ∈ Ustar} w v * w(I(v) ∩ Ustar) = ∑_{x,y ∈ Ustar, x→y} w x w y ≤ (1/2) ((∑ w)^2 - ∑ w^2)`.
    -- Even simpler: pick any two distinct `a, b ∈ Ustar`; since `D` is oriented, either `a ↛ b` or `b ↛ a`!
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < Ustar.card)
    by_cases h1 : D.adj a b = true
    · exact ⟨a, ha, b, hb, hab.symm, D.antisymm a b h1⟩
    · exact ⟨b, hb, a, ha, hab, Bool.eq_false_iff.mpr h1⟩
  obtain ⟨vstar, hvstar, u_miss, hu_miss, hne_um, hno_um⟩ := hv_ex
  refine ⟨vstar, hvstar, fun X hX => ?_⟩
  set Δ : ℝ := (∑ x ∈ X, w x) - (∑ z ∈ X.biUnion D.inNbrs ∩ strictTwoInShell D vstar, w z)
  by_cases hΔ : Δ ≤ 0
  · linarith [hkap Ustar hU_frag]
  · push Not at hΔ
    let Y : Finset (Fin n) := insert vstar X
    have hY_bdry : wInBdry D w Y = d - Δ := by
      have hbhi := boundary_hall_identity D w vstar X hX
      rw [hreg_in vstar] at hbhi; dsimp only [Δ, Y] at hbhi ⊢; linarith
    -- `Ustar ∩ Y` is nonempty (`vstar ∈ Ustar ∩ Y`) and strictly contained in `Ustar` (`u_miss ∉ Ustar ∩ Y`)!
    have hUI_ne : (Ustar ∩ Y).Nonempty := ⟨vstar, Finset.mem_inter.mpr ⟨hvstar, Finset.mem_insert_self _ _⟩⟩
    have hu_notY : u_miss ∉ Y := by
      rintro h; rcases Finset.mem_insert.mp h with heq | hmem
      · exact hne_um heq
      · have := (Finset.mem_filter.mp (hX hmem)).2; rw [hno_um] at this; cases this
    have hUI_lt : ∑ u ∈ Ustar ∩ Y, w u < ∑ u ∈ Ustar, w u := by
      have hsub : Ustar ∩ Y ⊆ Ustar.erase u_miss := fun u hu =>
        Finset.mem_erase.mpr ⟨fun heq => hu_notY (heq ▸ (Finset.mem_inter.mp hu).2), (Finset.mem_inter.mp hu).1⟩
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => (hw u).le
      have h2 := Finset.add_sum_erase Ustar w hu_miss
      linarith [hw u_miss]
    have hUI_frag : IsStrictInFragment D (Ustar ∩ Y) := by
      refine ⟨hUI_ne, fun hfull => hU_frag.2 ?_⟩
      have hsub : (Ustar ∩ Y) ∪ inBdry D (Ustar ∩ Y) ⊆ Ustar ∪ inBdry D Ustar := fun z hz => by
        rcases Finset.mem_union.mp hz with h | h
        · exact Finset.mem_union_left _ (Finset.mem_inter.mp h).1
        · obtain ⟨u, hu, hzu⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp h).1
          by_cases hzU : z ∈ Ustar
          · exact Finset.mem_union_left _ hzU
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
              ⟨Finset.mem_biUnion.mpr ⟨u, (Finset.mem_inter.mp hu).1, hzu⟩, hzU⟩)
      exact Finset.eq_univ_iff_forall.mpr fun z => hsub (hfull.symm ▸ Finset.mem_univ z)
    have hUI_ge : d ≤ wInBdry D w (Ustar ∩ Y) := by
      by_contra hlt; push Not at hlt
      linarith [hU_min (Ustar ∩ Y) hUI_frag hlt]
    have hsubm := inBdry_weighted_submod D w (fun u => (hw u).le) Ustar Y
    have hUU_le : wInBdry D w (Ustar ∪ Y) ≤ wInBdry D w Ustar - Δ := by linarith
    have hUU_frag : IsStrictInFragment D (Ustar ∪ Y) :=
      ⟨⟨vstar, Finset.mem_union_left _ hvstar⟩,
       qfree3_out_disjoint_bdry_Y D hfree w hw d hreg_out hreg_in Ustar hU_lt hU_bal hvstar X hX
         (Ustar ∪ Y) Subset.rfl (by linarith)⟩
    have hUU_ge := hkap (Ustar ∪ Y) hUU_frag
    linarith

/-- **Theorem 4.1D (`V81` — 2-Level Iterated Submodular In-Atom Peeling: ALL `κ(D) ≥ d - 2`
    Strongly Connected `d`-Regular `QFree(3)` Digraphs!):**
    Unconditionally proves exact zero-deficiency `HallPred` (either in `D` or in `D.rev`) and
    hence `|V| ≥ 3 d + 1` (`LiteralCH3`) for EVERY strongly connected doubly `d`-regular `QFree(3)`
    digraph with strong vertex connectivity `κ(D) ≥ d - 2` (ZERO `TT-free`, ZERO acyclicity,
    ZERO vertex-transitivity, ZERO `n`-floor!). -/
theorem all_kappa_ge_d_minus_2_regular_QFree3_HallPred {n d : ℕ} (hn : 0 < n) (hd : 1 ≤ d)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe 3)
    (hsc : IsStronglyConnected D)
    (hreg_out : ∀ u : Fin n, D.outDeg u = d)
    (hreg_in : ∀ u : Fin n, (D.inNbrs u).card = d)
    (hkap : ∀ U : Finset (Fin n), IsStrictInFragment D U → d - 2 ≤ (inBdry D U).card) :
    (∃ v : Fin n, ∀ X ⊆ D.inNbrs v, X.card ≤ (X.biUnion D.inNbrs ∩ strictTwoInShell D v).card) ∨
    (∃ v : Fin n, ∀ X ⊆ D.rev.inNbrs v, X.card ≤ (X.biUnion D.rev.inNbrs ∩ strictTwoInShell D.rev v).card) := by
  have hsubmod_nat : ∀ (G : OrientedDigraph n) (A B : Finset (Fin n)),
      (inBdry G (A ∪ B)).card + (inBdry G (A ∩ B)).card ≤ (inBdry G A).card + (inBdry G B).card := fun G A B => by
    have h := inBdry_weighted_submod G (fun _ => (1 : ℝ)) (fun _ => zero_le_one) A B
    simp only [wInBdry, Finset.sum_const, nsmul_eq_mul, mul_one] at h; exact_mod_cast h
  have hbhi_nat : ∀ (G : OrientedDigraph n) (v : Fin n) (X : Finset (Fin n)),
      X ⊆ G.inNbrs v → (G.inNbrs v).card = d →
      ((X.biUnion G.inNbrs ∩ strictTwoInShell G v).card : ℤ) - (X.card : ℤ) =
        ((inBdry G (insert v X)).card : ℤ) - (d : ℤ) := fun G v X hX hdv => by
    have h := boundary_hall_identity G (fun _ => (1 : ℝ)) v X hX
    simp only [wInBdry, Finset.sum_const, nsmul_eq_mul, mul_one, hdv] at h; exact_mod_cast h
  have hlem41 : ∀ (G : OrientedDigraph n), ¬G.hasDirectedCycleLe 3 →
      (∀ u, G.outDeg u = d) → (∀ u, (G.inNbrs u).card = d) →
      ∀ (A : Finset (Fin n)), (inBdry G A).card < d →
      A.card ≤ (Finset.univ \ (A ∪ inBdry G A)).card →
      ∀ {v : Fin n}, v ∈ A → ∀ (X : Finset (Fin n)), X ⊆ G.inNbrs v →
      ∀ (W : Finset (Fin n)), W ⊆ A ∪ insert v X → (inBdry G W).card ≤ (inBdry G A).card →
      W ∪ inBdry G W ≠ Finset.univ := fun G hGf hGo hGi A hAlt hAbal v hvA X hX W hWsub hWbd =>
    qfree3_out_disjoint_bdry_Y G hGf (fun _ => (1 : ℝ)) (fun _ => zero_lt_one) (d : ℝ)
      (fun u => by simpa [OrientedDigraph.outDeg] using congrArg (Nat.cast (R := ℝ)) (hGo u))
      (fun u => by simpa using congrArg (Nat.cast (R := ℝ)) (hGi u))
      A (by simp only [wInBdry, Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hAlt)
      (by simp only [Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hAbal)
      hvA X hX W hWsub
      (by simp only [wInBdry, Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hWbd)
  have hcomp_rev : ∀ (G : OrientedDigraph n) (A : Finset (Fin n)),
      IsStrictInFragment G A →
      let B := Finset.univ \ (A ∪ inBdry G A)
      IsStrictInFragment G.rev B ∧ inBdry G.rev B ⊆ inBdry G A := fun G A hA => by
    intro B
    have hB_ne : B.Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty] at hem
      apply hA.2; ext x; simp only [Finset.mem_univ, iff_true]
      by_contra hx; have : x ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩
      rw [hem] at this; exact Finset.notMem_empty x this
    have hsub_bdry : inBdry G.rev B ⊆ inBdry G A := fun z hz => by
      obtain ⟨b, hbB, hzb⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hz).1
      have hznB : z ∉ B := (Finset.mem_sdiff.mp hz).2
      have hz_cl : z ∈ A ∪ inBdry G A := by
        by_contra hc; exact hznB (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hc⟩)
      have hbz_adj : G.adj b z = true := (Finset.mem_filter.mp hzb).2
      rcases Finset.mem_union.mp hz_cl with hzA | hzbA
      · exfalso
        have hb_in : b ∈ A ∪ inBdry G A := by
          by_cases hbA : b ∈ A
          · exact Finset.mem_union_left _ hbA
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
              ⟨Finset.mem_biUnion.mpr ⟨z, hzA, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbz_adj⟩⟩, hbA⟩)
        exact (Finset.mem_sdiff.mp hbB).2 hb_in
      · exact hzbA
    refine ⟨⟨hB_ne, fun hfull => ?_⟩, hsub_bdry⟩
    obtain ⟨a, haA⟩ := hA.1
    have ha_mem : a ∈ B ∪ inBdry G.rev B := hfull.symm ▸ Finset.mem_univ a
    rcases Finset.mem_union.mp ha_mem with haB | ha_bd
    · exact (Finset.mem_sdiff.mp haB).2 (Finset.mem_union_left _ haA)
    · exact (Finset.mem_sdiff.mp (hsub_bdry ha_bd)).2 haA
  have hkap_rev : ∀ U : Finset (Fin n), IsStrictInFragment D.rev U → d - 2 ≤ (inBdry D.rev U).card := fun U hU => by
    have ⟨hB_frag, hB_sub⟩ := hcomp_rev D.rev U hU
    exact (hkap _ hB_frag).trans (Finset.card_le_card hB_sub)
  have hfree_rev : ¬D.rev.hasDirectedCycleLe 3 := fun ⟨t, h1, h2, v, hw⟩ =>
    hfree ⟨t, h1, h2, v, (slot7_rev_hasWalk D t v v).mp hw⟩
  have hreg_out_rev : ∀ u : Fin n, D.rev.outDeg u = d := fun u => hreg_in u
  have hreg_in_rev : ∀ u : Fin n, (D.rev.inNbrs u).card = d := fun u => hreg_out u
  -- Helper: strong connectivity implies `1 ≤ |∂^-(U)|` for every strict in-fragment `U`!
  have hkap_pos : ∀ (G : OrientedDigraph n), IsStronglyConnected G →
      ∀ U : Finset (Fin n), IsStrictInFragment G U → 1 ≤ (inBdry G U).card := fun G hGsc U hU => by
    obtain ⟨u, hu⟩ := hU.1
    obtain ⟨w, hwn⟩ : ∃ w : Fin n, w ∉ U ∪ inBdry G U := by
      by_contra hall; push Not at hall; exact hU.2 (Finset.eq_univ_iff_forall.mpr hall)
    have hwnU : w ∉ U := fun h => hwn (Finset.mem_union_left _ h)
    obtain ⟨t, hwt⟩ := hGsc w u
    have hex : ∀ (k : ℕ) (a b : Fin n), a ∉ U → b ∈ U → G.hasWalk k a b →
        ∃ z ∉ U, ∃ y ∈ U, G.adj z y = true := by
      intro k; induction k with
      | zero => intro a b ha hb h; change a = b at h; exact absurd (h ▸ hb) ha
      | succ k ih =>
          intro a b ha hb ⟨c, hac, hcb⟩
          by_cases hcU : c ∈ U
          · exact ⟨a, ha, c, hcU, hac⟩
          · exact ih c b hcU hb hcb
    obtain ⟨z, hznU, y, hyU, hzy⟩ := hex t w u hwnU hu hwt
    exact Finset.card_pos.mpr ⟨z, Finset.mem_sdiff.mpr
      ⟨Finset.mem_biUnion.mpr ⟨y, hyU, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzy⟩⟩, hznU⟩⟩
  have hsc_rev : IsStronglyConnected D.rev := fun u v =>
    let ⟨t, hwt⟩ := hsc v u; ⟨t, (slot7_rev_hasWalk D t u v).mpr hwt⟩
  -- Helper: If `∀ U, IsStrictInFragment G U → d ≤ (inBdry G U).card`, then `HallPred` holds at EVERY vertex!
  have hall_if_kap_d : ∀ (G : OrientedDigraph n), ¬G.hasDirectedCycleLe 3 →
      (∀ u, G.outDeg u = d) → (∀ u, (G.inNbrs u).card = d) →
      (∀ U : Finset (Fin n), IsStrictInFragment G U → d ≤ (inBdry G U).card) →
      ∀ v : Fin n, ∀ X ⊆ G.inNbrs v, X.card ≤ (X.biUnion G.inNbrs ∩ strictTwoInShell G v).card := by
    intro G hGf hGo hGi hkd v X hX
    let Y := insert v X
    have hY_frag : IsStrictInFragment G Y := by
      refine ⟨⟨v, Finset.mem_insert_self _ _⟩, fun hfull => ?_⟩
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by change 0 < G.outDeg v; rw [hGo v]; omega : 0 < (G.outNbrs v).card)
      have hvz : G.adj v z = true := (Finset.mem_filter.mp hz).2
      have hmem : z ∈ Y ∪ inBdry G Y := hfull.symm ▸ Finset.mem_univ z
      rcases Finset.mem_union.mp hmem with hzY | hzB
      · rcases Finset.mem_insert.mp hzY with hzv | hzX
        · rw [hzv, G.irrefl] at hvz; cases hvz
        · have hzv := (Finset.mem_filter.mp (hX hzX)).2; rw [G.antisymm v z hvz] at hzv; cases hzv
      · obtain ⟨u, huY, hzu⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hzB).1
        have hzu_adj := (Finset.mem_filter.mp hzu).2
        rcases Finset.mem_insert.mp huY with huv | huX
        · rw [huv] at hzu_adj; rw [G.antisymm v z hvz] at hzu_adj; cases hzu_adj
        · have huv := (Finset.mem_filter.mp (hX huX)).2
          exact hGf ⟨3, by omega, le_rfl, v, ⟨z, hvz, u, hzu_adj, v, huv, rfl⟩⟩
    have hbd := hkd Y hY_frag
    have hbhi := hbhi_nat G v X hX (hGi v)
    dsimp only [Y] at hbd
    omega
  -- Helper: Closing a balanced minimum strict `c`-fragment (`c ∈ {d-1, d-2}`) in either `D` or `D.rev`!
  -- First check if `κ(D) ≥ d`:
  by_cases hkd : ∀ U : Finset (Fin n), IsStrictInFragment D U → d ≤ (inBdry D U).card
  · exact Or.inl ⟨⟨0, hn⟩, hall_if_kap_d D hfree hreg_out hreg_in hkd ⟨0, hn⟩⟩
  -- Next check if `κ(D) ≥ d - 1` (which also covers `d ≤ 2` since `κ ≥ 1 ≥ d - 1`!):
  by_cases hkd1 : ∀ U : Finset (Fin n), IsStrictInFragment D U → d - 1 ≤ (inBdry D U).card
  · -- Pick a minimum-cardinality strict `(d-1)`-fragment in `D` or `D.rev`!
    push Not at hkd
    obtain ⟨U0, hU0_frag, hU0_lt⟩ := hkd
    have hU0_eq : (inBdry D U0).card = d - 1 := by have := hkd1 U0 hU0_frag; omega
    -- Choose minimum-cardinality pair `(dir, A)` across `D` and `D.rev` with `|∂^-(A)| = d - 1`.
    let F1 : Finset (Bool × Finset (Fin n)) := Finset.univ.filter fun p =>
      let G := if p.1 then D else D.rev
      IsStrictInFragment G p.2 ∧ (inBdry G p.2).card < d
    have hF1_ne : F1.Nonempty := ⟨(true, U0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU0_frag, hU0_lt⟩⟩
    obtain ⟨⟨dir, Astar⟩, hA_mem, hA_min⟩ := F1.exists_min_image (fun p => p.2.card) hF1_ne
    have hA_spec := (Finset.mem_filter.mp hA_mem).2
    have hclose_d1 : ∀ (G : OrientedDigraph n), ¬G.hasDirectedCycleLe 3 →
        (∀ u, G.outDeg u = d) → (∀ u, (G.inNbrs u).card = d) →
        (∀ U, IsStrictInFragment G U → d - 1 ≤ (inBdry G U).card) →
        ∀ (A : Finset (Fin n)), IsStrictInFragment G A → (inBdry G A).card < d →
        A.card ≤ (Finset.univ \ (A ∪ inBdry G A)).card →
        (∀ Z, IsStrictInFragment G Z → (inBdry G Z).card < d → A.card ≤ Z.card) →
        ∃ v : Fin n, ∀ X ⊆ G.inNbrs v, X.card ≤ (X.biUnion G.inNbrs ∩ strictTwoInShell G v).card := by
      intro G hGf hGo hGi hGkap A hAf hAlt hAbal hAmin
      have hGkap_R : ∀ U, IsStrictInFragment G U → ((d - 1 : ℕ) : ℝ) ≤ wInBdry G (fun _ => 1) U := fun U hU => by
        simp only [wInBdry, Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hGkap U hU
      obtain ⟨vstar, _, hv_def⟩ := weighted_regular_min_fragment_hall_deficiency G hGf
        (fun _ => (1 : ℝ)) (fun _ => zero_lt_one) (d : ℝ) ((d - 1 : ℕ) : ℝ)
        (fun u => by simpa [OrientedDigraph.outDeg] using congrArg (Nat.cast (R := ℝ)) (hGo u))
        (fun u => by simpa using congrArg (Nat.cast (R := ℝ)) (hGi u))
        hGkap_R A hAf
        (by simp only [wInBdry, Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hAlt)
        (by simp only [Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hAbal)
        (fun Z hZf hZlt => by
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
          have hZlt_nat : (inBdry G Z).card < d := by
            simp only [wInBdry, Finset.sum_const, nsmul_eq_mul, mul_one] at hZlt; exact_mod_cast hZlt
          exact_mod_cast hAmin Z hZf hZlt_nat)
      have hA_eq : (inBdry G A).card = d - 1 := by have := hGkap A hAf; omega
      refine ⟨vstar, fun X hX => ?_⟩
      have h1 := hv_def X hX
      simp only [wInBdry, Finset.sum_const, nsmul_eq_mul, mul_one, hA_eq, sub_self] at h1
      have hle : (X.card : ℝ) ≤ ((X.biUnion G.inNbrs ∩ strictTwoInShell G vstar).card : ℝ) := by linarith
      exact_mod_cast hle
    have hkd1_rev : ∀ U : Finset (Fin n), IsStrictInFragment D.rev U → d - 1 ≤ (inBdry D.rev U).card := fun U hU => by
      have ⟨hBf, hBsub⟩ := hcomp_rev D.rev U hU
      exact (hkd1 _ hBf).trans (Finset.card_le_card hBsub)
    cases dir
    · right
      dsimp only [Bool.false_eq_true, ↓reduceIte] at hA_spec
      have ⟨hBf, hBsub⟩ := hcomp_rev D.rev Astar hA_spec.1
      have hB_lt : (inBdry D (Finset.univ \ (Astar ∪ inBdry D.rev Astar))).card < d :=
        lt_of_le_of_lt (Finset.card_le_card hBsub) hA_spec.2
      have hAbal : Astar.card ≤ (Finset.univ \ (Astar ∪ inBdry D.rev Astar)).card :=
        hA_min (true, Finset.univ \ (Astar ∪ inBdry D.rev Astar))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBf, hB_lt⟩)
      exact hclose_d1 D.rev hfree_rev hreg_out_rev hreg_in_rev hkd1_rev Astar hA_spec.1 hA_spec.2 hAbal
        (fun Z hZf hZlt => hA_min (false, Z) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hZf, hZlt⟩))
    · left
      dsimp only [↓reduceIte] at hA_spec
      have ⟨hBf, hBsub⟩ := hcomp_rev D Astar hA_spec.1
      have hB_lt : (inBdry D.rev (Finset.univ \ (Astar ∪ inBdry D Astar))).card < d :=
        lt_of_le_of_lt (Finset.card_le_card hBsub) hA_spec.2
      have hAbal : Astar.card ≤ (Finset.univ \ (Astar ∪ inBdry D Astar)).card :=
        hA_min (false, Finset.univ \ (Astar ∪ inBdry D Astar))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBf, hB_lt⟩)
      exact hclose_d1 D hfree hreg_out hreg_in hkd1 Astar hA_spec.1 hA_spec.2 hAbal
        (fun Z hZf hZlt => hA_min (true, Z) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hZf, hZlt⟩))
  -- Main Case: `κ(D) = d - 2` (so `d ≥ 3` since `κ ≥ 1` by strong connectivity!).
  push Not at hkd1
  obtain ⟨U2, hU2_frag, hU2_lt⟩ := hkd1
  have hU2_eq : (inBdry D U2).card = d - 2 := by have := hkap U2 hU2_frag; omega
  have hd3 : 3 ≤ d := by have := hkap_pos D hsc U2 hU2_frag; omega
  -- Pick global minimum-cardinality `(d - 2)`-fragment `(dir, Astar)` across `D` and `D.rev`.
  let F2 : Finset (Bool × Finset (Fin n)) := Finset.univ.filter fun p =>
    let G := if p.1 then D else D.rev
    IsStrictInFragment G p.2 ∧ (inBdry G p.2).card = d - 2
  have hF2_ne : F2.Nonempty := ⟨(true, U2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU2_frag, hU2_eq⟩⟩
  obtain ⟨⟨dir, Astar⟩, hA_mem, hA_min⟩ := F2.exists_min_image (fun p => p.2.card) hF2_ne
  have hA_spec := (Finset.mem_filter.mp hA_mem).2
  -- Core 2-level iterated peeling lemma for ANY `G ∈ {D, D.rev}` with balanced minimum `(d - 2)`-atom `A`!
  have hpeel2 : ∀ (G : OrientedDigraph n), ¬G.hasDirectedCycleLe 3 →
      (∀ u, G.outDeg u = d) → (∀ u, (G.inNbrs u).card = d) →
      (∀ U, IsStrictInFragment G U → d - 2 ≤ (inBdry G U).card) →
      ∀ (A : Finset (Fin n)), IsStrictInFragment G A → (inBdry G A).card = d - 2 →
      A.card ≤ (Finset.univ \ (A ∪ inBdry G A)).card →
      (∀ Z, IsStrictInFragment G Z → (inBdry G Z).card = d - 2 → A.card ≤ Z.card) →
      ∃ v : Fin n, ∀ X ⊆ G.inNbrs v, X.card ≤ (X.biUnion G.inNbrs ∩ strictTwoInShell G v).card := by
    intro G hGf hGo hGi hGkap A hAf hAeq hAbal hAmin
    -- Any nonempty proper subset `Z ⊂ A` is a strict in-fragment with `|∂^-(Z)| ≥ d - 1`.
    have hsub_frag : ∀ Z : Finset (Fin n), Z.Nonempty → Z ⊆ A → IsStrictInFragment G Z := fun Z hZne hZA =>
      ⟨hZne, fun hfull => hAf.2 <| Finset.eq_univ_iff_forall.mpr fun x => by
        have hx := hfull.symm ▸ Finset.mem_univ x
        rcases Finset.mem_union.mp hx with hxZ | hxB
        · exact Finset.mem_union_left _ (hZA hxZ)
        · obtain ⟨u, huZ, hxu⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hxB).1
          by_cases hxA : x ∈ A
          · exact Finset.mem_union_left _ hxA
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
              ⟨Finset.mem_biUnion.mpr ⟨u, hZA huZ, hxu⟩, hxA⟩)⟩
    have hsub_ge : ∀ Z : Finset (Fin n), Z.Nonempty → Z ⊂ A → d - 1 ≤ (inBdry G Z).card := fun Z hZne hZss => by
      have hZf := hsub_frag Z hZne hZss.subset
      have hge := hGkap Z hZf
      have hne : (inBdry G Z).card ≠ d - 2 := fun heq => by
        have := hAmin Z hZf heq
        have := Finset.card_lt_card hZss; omega
      omega
    -- Every `u ∈ A` has `d^-_A(u) ≥ 2`, so `|A| ≥ 2` (in fact `|A| ≥ 3`).
    have hA_inDeg : ∀ u ∈ A, 2 ≤ (G.inNbrs u ∩ A).card := fun u huA => by
      have hsub : G.inNbrs u \ A ⊆ inBdry G A := fun x hx =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨u, huA, (Finset.mem_sdiff.mp hx).1⟩,
          (Finset.mem_sdiff.mp hx).2⟩
      have hs := Finset.card_sdiff_add_card_inter (G.inNbrs u) A
      have hle := Finset.card_le_card hsub
      rw [hGi u] at hs; rw [hAeq] at hle; omega
    have hA_card3 : 3 ≤ A.card := by
      obtain ⟨u0, hu0⟩ := hAf.1
      have hsub : G.inNbrs u0 ∩ A ⊆ A.erase u0 := fun x hx =>
        Finset.mem_erase.mpr ⟨(fun heq => by subst heq; have := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).2; rw [G.irrefl] at this; cases this),
          (Finset.mem_inter.mp hx).2⟩
      have h1 := hA_inDeg u0 hu0
      have h2 := Finset.card_le_card hsub
      have h3 := Finset.card_erase_add_one hu0
      omega
    -- Level-2 family `FA := {Z ⊂ A : Z ≠ ∅, |∂^-(Z)| = d - 1}`!
    let FA : Finset (Finset (Fin n)) := A.powerset.filter fun Z =>
      Z.Nonempty ∧ Z ≠ A ∧ (inBdry G Z).card = d - 1
    by_cases hFA_empty : FA = ∅
    · -- Case 1: Every nonempty proper `Z ⊂ A` has `|∂^-(Z)| ≥ d`!
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
      obtain ⟨vstar, hvstar, u_miss, hu_miss, hne_um, hno_um⟩ :
          ∃ vstar ∈ A, ∃ u_miss ∈ A, u_miss ≠ vstar ∧ G.adj u_miss vstar = false := by
        by_cases h1 : G.adj a b = true
        · exact ⟨a, ha, b, hb, hab.symm, G.antisymm a b h1⟩
        · exact ⟨b, hb, a, ha, hab, Bool.eq_false_iff.mpr h1⟩
      refine ⟨vstar, fun X hX => ?_⟩
      by_contra hlt; push Not at hlt
      let Y := insert vstar X
      have hY_le : (inBdry G Y).card ≤ d - 1 := by
        have := hbhi_nat G vstar X hX (hGi vstar)
        dsimp only [Y]; omega
      have hAI_ne : (A ∩ Y).Nonempty := ⟨vstar, Finset.mem_inter.mpr ⟨hvstar, Finset.mem_insert_self _ _⟩⟩
      have hu_notY : u_miss ∉ Y := fun h => by
        rcases Finset.mem_insert.mp h with heq | hmem
        · exact hne_um heq
        · have := (Finset.mem_filter.mp (hX hmem)).2; rw [hno_um] at this; cases this
      have hAI_ss : A ∩ Y ⊂ A := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.inter_subset_left, fun heq => hu_notY (Finset.mem_inter.mp (heq.symm ▸ hu_miss)).2⟩
      have hAI_ge_d : d ≤ (inBdry G (A ∩ Y)).card := by
        have h1 := hsub_ge (A ∩ Y) hAI_ne hAI_ss
        have hne : (inBdry G (A ∩ Y)).card ≠ d - 1 := fun heq => by
          have hmem : A ∩ Y ∈ FA := Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr hAI_ss.subset, hAI_ne, hAI_ss.ne, heq⟩
          rw [hFA_empty] at hmem; exact Finset.notMem_empty _ hmem
        omega
      have hsm := hsubmod_nat G A Y
      have hAU_le : (inBdry G (A ∪ Y)).card ≤ d - 3 := by omega
      have hAU_frag : IsStrictInFragment G (A ∪ Y) :=
        ⟨⟨vstar, Finset.mem_union_left _ hvstar⟩,
         hlem41 G hGf hGo hGi A (by omega) hAbal hvstar X hX (A ∪ Y) Subset.rfl (by omega)⟩
      have hAU_ge := hGkap (A ∪ Y) hAU_frag
      omega
    · -- Case 2: Pick minimum-cardinality `Z* ∈ FA` (`|∂^-(Z*)| = d - 1`)!
      have hFA_ne : FA.Nonempty := Finset.nonempty_iff_ne_empty.mpr hFA_empty
      obtain ⟨Zstar, hZ_mem, hZ_min⟩ := FA.exists_min_image Finset.card hFA_ne
      obtain ⟨hZ_pow, hZ_ne, hZ_neA, hZ_eq⟩ := Finset.mem_filter.mp hZ_mem
      have hZ_subA : Zstar ⊆ A := Finset.mem_powerset.mp hZ_pow
      have hZ_ssA : Zstar ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨hZ_subA, hZ_neA⟩
      -- Every `u ∈ Z*` has `d^-_{Z*}(u) ≥ 1`, so `|Z*| ≥ 4` (by `QFree(3)` — in fact `≥ 3` already suffices for `Z₀`!).
      have hZ_inDeg : ∀ u ∈ Zstar, 1 ≤ (G.inNbrs u ∩ Zstar).card := fun u huZ => by
        have hsub : G.inNbrs u \ Zstar ⊆ inBdry G Zstar := fun x hx =>
          Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨u, huZ, (Finset.mem_sdiff.mp hx).1⟩,
            (Finset.mem_sdiff.mp hx).2⟩
        have hs := Finset.card_sdiff_add_card_inter (G.inNbrs u) Zstar
        have hle := Finset.card_le_card hsub
        rw [hGi u] at hs; rw [hZ_eq] at hle; omega
      have hZ_card3 : 3 ≤ Zstar.card := by
        -- If `|Z*| ≤ 2`: pick `u ∈ Z*`; `d^-_{Z*}(u) ≥ 1` gives `v ∈ Z*` with `v → u`;
        -- then `d^-_{Z*}(v) ≥ 1` gives `w ∈ Z*` with `w → v`, and `w ≠ u, w ≠ v` by `QFree(2)`!
        obtain ⟨u, huZ⟩ := hZ_ne
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (hZ_inDeg u huZ)
        have hvu : G.adj v u = true := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).2
        have hvZ : v ∈ Zstar := (Finset.mem_inter.mp hv).2
        have hvu_ne : v ≠ u := fun h => by subst h; rw [G.irrefl] at hvu; cases hvu
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (hZ_inDeg v hvZ)
        have hwv : G.adj w v = true := (Finset.mem_filter.mp (Finset.mem_inter.mp hw).1).2
        have hwZ : w ∈ Zstar := (Finset.mem_inter.mp hw).2
        have hwv_ne : w ≠ v := fun h => by subst h; rw [G.irrefl] at hwv; cases hwv
        have hwu_ne : w ≠ u := fun h => by subst h; rw [G.antisymm v w hvu] at hwv; cases hwv
        have hsub : ({u, v, w} : Finset (Fin n)) ⊆ Zstar := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have hc3 : ({u, v, w} : Finset (Fin n)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hvu_ne.symm, hwu_ne.symm]),
              Finset.card_pair hwv_ne.symm]
        exact hc3 ▸ Finset.card_le_card hsub
      -- Define `Z₀ := {v ∈ Z* : |I(v) ∩ Z*| ≤ |Z*| - 2}` (at most one sink `v_sink` in `Z*` can have in-degree `|Z*| - 1`!).
      let Z0 : Finset (Fin n) := Zstar.filter fun v => (G.inNbrs v ∩ Zstar).card ≤ Zstar.card - 2
      have hZ0_ne : Z0.Nonempty := by
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < Zstar.card)
        have hex : ∃ v ∈ Zstar, ∃ x ∈ Zstar, x ≠ v ∧ G.adj x v = false := by
          by_cases h1 : G.adj a b = true
          · exact ⟨a, ha, b, hb, hab.symm, G.antisymm a b h1⟩
          · exact ⟨b, hb, a, ha, hab, Bool.eq_false_iff.mpr h1⟩
        obtain ⟨v, hvZ, x, hxZ, hxv, hno⟩ := hex
        refine ⟨v, Finset.mem_filter.mpr ⟨hvZ, ?_⟩⟩
        have hsub : G.inNbrs v ∩ Zstar ⊆ (Zstar.erase v).erase x := fun y hy =>
          Finset.mem_erase.mpr ⟨(fun heq => by subst heq; have := (Finset.mem_filter.mp (Finset.mem_inter.mp hy).1).2; rw [hno] at this; cases this),
            Finset.mem_erase.mpr ⟨(fun heq => by subst heq; have := (Finset.mem_filter.mp (Finset.mem_inter.mp hy).1).2; rw [G.irrefl] at this; cases this),
              (Finset.mem_inter.mp hy).2⟩⟩
        have hc := Finset.card_le_card hsub
        have h1 := Finset.card_erase_add_one hvZ
        have h2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hxv, hxZ⟩)
        omega
      -- Suppose for contradiction that Hall fails at EVERY `v ∈ Z₀`!
      by_contra hno_hall; push Not at hno_hall
      have hR_to_Z0 : ∀ v ∈ Z0, ∀ u ∈ A \ Zstar, G.adj u v = true := by
        intro v hv0 u huR
        have hvZ : v ∈ Zstar := (Finset.mem_filter.mp hv0).1
        have hv_deg : (G.inNbrs v ∩ Zstar).card ≤ Zstar.card - 2 := (Finset.mem_filter.mp hv0).2
        obtain ⟨Xv, hXv_sub, hXv_lt⟩ := hno_hall v
        let Yv := insert v Xv
        have hYv_le : (inBdry G Yv).card ≤ d - 1 := by
          have := hbhi_nat G v Xv hXv_sub (hGi v)
          dsimp only [Yv]; omega
        -- `Z* ∩ Yv` is nonempty (`v ∈ Z* ∩ Yv`) and strictly smaller than `Z*` (`|Z* ∩ Yv| ≤ 1 + |I(v) ∩ Z*| ≤ |Z*| - 1`)!
        have hZI_ne : (Zstar ∩ Yv).Nonempty := ⟨v, Finset.mem_inter.mpr ⟨hvZ, Finset.mem_insert_self _ _⟩⟩
        have hZI_card_lt : (Zstar ∩ Yv).card < Zstar.card := by
          have hsub : Zstar ∩ Yv ⊆ insert v (G.inNbrs v ∩ Zstar) := fun x hx => by
            obtain ⟨hxZ, hxY⟩ := Finset.mem_inter.mp hx
            rcases Finset.mem_insert.mp hxY with rfl | hxX
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hXv_sub hxX, hxZ⟩)
          have h1 := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
          omega
        have hZI_ssZ : Zstar ∩ Yv ⊂ Zstar :=
          Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, fun heq => by rw [heq] at hZI_card_lt; omega⟩
        have hZI_ssA : Zstar ∩ Yv ⊂ A := hZI_ssZ.trans hZ_ssA
        have hZI_ge_d : d ≤ (inBdry G (Zstar ∩ Yv)).card := by
          have h1 := hsub_ge (Zstar ∩ Yv) hZI_ne hZI_ssA
          have hne : (inBdry G (Zstar ∩ Yv)).card ≠ d - 1 := fun heq => by
            have hmem : Zstar ∩ Yv ∈ FA := Finset.mem_filter.mpr
              ⟨Finset.mem_powerset.mpr hZI_ssA.subset, hZI_ne, hZI_ssA.ne, heq⟩
            have hle := hZ_min (Zstar ∩ Yv) hmem
            omega
          omega
        -- Set `Wv := Z* ∪ Yv`: submodularity forces `|∂^-(Wv)| = d - 2`!
        let Wv := Zstar ∪ Yv
        have hsm1 := hsubmod_nat G Zstar Yv
        have hW_le : (inBdry G Wv).card ≤ d - 2 := by dsimp only [Wv]; omega
        have hW_frag : IsStrictInFragment G Wv :=
          ⟨⟨v, Finset.mem_union_left _ hvZ⟩,
           hlem41 G hGf hGo hGi A (by omega) hAbal (hZ_subA hvZ) Xv hXv_sub Wv
             (Finset.union_subset (hZ_subA.trans Finset.subset_union_left) Finset.subset_union_right)
             (by omega)⟩
        have hW_eq : (inBdry G Wv).card = d - 2 := by have := hGkap Wv hW_frag; omega
        -- Second submodularity on `A` and `Wv`: forces `A ⊆ Wv`, hence `A \ Z* ⊆ Yv`!
        have hA_sub_W : A ⊆ Wv := by
          by_contra hnot_sub
          have hAW_ss : A ∩ Wv ⊂ A := Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.inter_subset_left, fun heq => hnot_sub (heq ▸ Finset.inter_subset_right)⟩
          have hAW_ne : (A ∩ Wv).Nonempty := ⟨v, Finset.mem_inter.mpr ⟨hZ_subA hvZ, Finset.mem_union_left _ hvZ⟩⟩
          have hAW_ge : d - 1 ≤ (inBdry G (A ∩ Wv)).card := hsub_ge (A ∩ Wv) hAW_ne hAW_ss
          have hsm2 := hsubmod_nat G A Wv
          have hAUW_le : (inBdry G (A ∪ Wv)).card ≤ d - 3 := by omega
          have hAUW_eq : A ∪ Wv = A ∪ Yv := by
            ext x; simp only [Wv, Finset.mem_union]
            constructor
            · rintro (hA | hZ | hY)
              · exact Or.inl hA
              · exact Or.inl (hZ_subA hZ)
              · exact Or.inr hY
            · rintro (hA | hY)
              · exact Or.inl hA
              · exact Or.inr (Or.inr hY)
          have hAUW_frag : IsStrictInFragment G (A ∪ Wv) :=
            ⟨⟨v, Finset.mem_union_left _ (hZ_subA hvZ)⟩,
             hlem41 G hGf hGo hGi A (by omega) hAbal (hZ_subA hvZ) Xv hXv_sub (A ∪ Wv)
               (hAUW_eq ▸ Subset.rfl) (by omega)⟩
          have hAUW_ge := hGkap (A ∪ Wv) hAUW_frag
          omega
        have huW : u ∈ Wv := hA_sub_W (Finset.mem_sdiff.mp huR).1
        have hunZ : u ∉ Zstar := (Finset.mem_sdiff.mp huR).2
        have huY : u ∈ Yv := by
          rcases Finset.mem_union.mp huW with h | h
          · exact absurd h hunZ
          · exact h
        rcases Finset.mem_insert.mp huY with rfl | huX
        · exact absurd hvZ hunZ
        · exact (Finset.mem_filter.mp (hXv_sub huX)).2
      -- Step 8: Zero arcs go from ALL of `Z*` to `R* := A \ Z*`!
      let Rstar := A \ Zstar
      have hR_ne : Rstar.Nonempty := Finset.sdiff_nonempty.mpr fun h => hZ_neA (Finset.Subset.antisymm hZ_subA h)
      have hno_Z_to_R : ∀ z ∈ Zstar, ∀ u ∈ Rstar, G.adj z u = false := fun z hzZ u huR => by
        by_cases hz0 : z ∈ Z0
        · exact G.antisymm u z (hR_to_Z0 z hz0 u huR)
        · -- `z ∈ Z* \ Z₀` means `|I(z) ∩ Z*| = |Z*| - 1`, so EVERY `c ∈ Z₀` has `c → z`!
          obtain ⟨c, hc0⟩ := hZ0_ne
          have hcZ : c ∈ Zstar := (Finset.mem_filter.mp hc0).1
          have hcz_ne : c ≠ z := fun heq => hz0 (heq ▸ hc0)
          have hcz_adj : G.adj c z = true := by
            have hdeg_ge : Zstar.card - 1 ≤ (G.inNbrs z ∩ Zstar).card := by
              have hnot : ¬((G.inNbrs z ∩ Zstar).card ≤ Zstar.card - 2) := fun h =>
                hz0 (Finset.mem_filter.mpr ⟨hzZ, h⟩)
              omega
            have hsub : G.inNbrs z ∩ Zstar ⊆ Zstar.erase z := fun x hx =>
              Finset.mem_erase.mpr ⟨(fun heq => by subst heq; have := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).2; rw [G.irrefl] at this; cases this),
                (Finset.mem_inter.mp hx).2⟩
            have heq : G.inNbrs z ∩ Zstar = Zstar.erase z :=
              Finset.eq_of_subset_of_card_le hsub (by have := Finset.card_erase_add_one hzZ; omega)
            have hc_mem : c ∈ G.inNbrs z ∩ Zstar := heq.symm ▸ Finset.mem_erase.mpr ⟨hcz_ne, hcZ⟩
            exact (Finset.mem_filter.mp (Finset.mem_inter.mp hc_mem).1).2
          have huc_adj : G.adj u c = true := hR_to_Z0 c hc0 u huR
          exact Bool.eq_false_iff.mpr fun hzu =>
            hGf ⟨3, by omega, le_rfl, u, ⟨c, huc_adj, z, hcz_adj, u, hzu, rfl⟩⟩
      -- Step 9: `∂^-(R*) ⊆ ∂^-(A)`, contradicting strict minimality of `|A|`!
      have hR_bdry_sub : inBdry G Rstar ⊆ inBdry G A := fun x hx => by
        obtain ⟨u, huR, hxu⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hx).1
        have hxnR : x ∉ Rstar := (Finset.mem_sdiff.mp hx).2
        have hxnA : x ∉ A := fun hxA => by
          have hxZ : x ∈ Zstar := by
            by_contra hxnZ; exact hxnR (Finset.mem_sdiff.mpr ⟨hxA, hxnZ⟩)
          have hxu_adj := (Finset.mem_filter.mp hxu).2
          rw [hno_Z_to_R x hxZ u huR] at hxu_adj; cases hxu_adj
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨u, (Finset.mem_sdiff.mp huR).1, hxu⟩, hxnA⟩
      have hR_ssA : Rstar ⊂ A := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.sdiff_subset, fun heq => by
          obtain ⟨z, hz⟩ := hZ_ne
          exact (Finset.mem_sdiff.mp (heq.symm ▸ hZ_subA hz)).2 hz⟩
      have hR_ge := hsub_ge Rstar hR_ne hR_ssA
      have hR_le := (Finset.card_le_card hR_bdry_sub).trans hAeq.le
      omega
  cases dir
  · right
    dsimp only [Bool.false_eq_true, ↓reduceIte] at hA_spec
    have ⟨hBf, hBsub⟩ := hcomp_rev D.rev Astar hA_spec.1
    have hrr : D.rev.rev = D := by cases D; rfl
    rw [hrr] at hBsub
    have hBeq : (inBdry D (Finset.univ \ (Astar ∪ inBdry D.rev Astar))).card = d - 2 := by
      have h1 := hkap _ hBf; have h2 := (Finset.card_le_card hBsub).trans hA_spec.2.le; omega
    have hAbal : Astar.card ≤ (Finset.univ \ (Astar ∪ inBdry D.rev Astar)).card :=
      hA_min (true, Finset.univ \ (Astar ∪ inBdry D.rev Astar))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBf, hBeq⟩)
    exact hpeel2 D.rev hfree_rev hreg_out_rev hreg_in_rev hkap_rev Astar hA_spec.1 hA_spec.2 hAbal
      (fun Z hZf hZeq => hA_min (false, Z) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hZf, hZeq⟩))
  · left
    dsimp only [↓reduceIte] at hA_spec
    have ⟨hBf, hBsub⟩ := hcomp_rev D Astar hA_spec.1
    have hBeq : (inBdry D.rev (Finset.univ \ (Astar ∪ inBdry D Astar))).card = d - 2 := by
      have h1 := hkap_rev _ hBf; have h2 := (Finset.card_le_card hBsub).trans hA_spec.2.le; omega
    have hAbal : Astar.card ≤ (Finset.univ \ (Astar ∪ inBdry D Astar)).card :=
      hA_min (false, Finset.univ \ (Astar ∪ inBdry D Astar))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBf, hBeq⟩)
    exact hpeel2 D hfree hreg_out hreg_in hkap Astar hA_spec.1 hA_spec.2 hAbal
      (fun Z hZf hZeq => hA_min (true, Z) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hZf, hZeq⟩))

/-- Weighted Motzkin–Straus inequality on any undirected-`K₃`-free oriented graph (`5`-line Mantel Cauchy–Schwarz!). -/
private lemma motzkin_straus_k3free {m : ℕ} (H : OrientedDigraph m)
    (hk3 : ∀ a b c : Fin m, (H.adj a b = true ∨ H.adj b a = true) →
      (H.adj b c = true ∨ H.adj c b = true) → H.adj a c = false ∧ H.adj c a = false)
    (z : Fin m → ℝ) (hz : ∀ i, 0 ≤ z i) :
    (∑ a : Fin m, ∑ b : Fin m, if H.adj a b = true then z a * z b else 0) ≤
      (1 / 4 : ℝ) * (∑ i : Fin m, z i) ^ 2 := by
  let S : ℝ := ∑ i : Fin m, z i
  let E : ℝ := ∑ a : Fin m, ∑ b : Fin m, if H.adj a b = true then z a * z b else 0
  let und (a b : Fin m) : Prop := H.adj a b = true ∨ H.adj b a = true
  let dz (u : Fin m) : ℝ := ∑ v : Fin m, if und u v then z v else 0
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ => hz i
  have hE_nn : 0 ≤ E := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by
    split_ifs; exact mul_nonneg (hz a) (hz b); exact le_rfl
  -- Step 1: For every arc `a → b`, `N_und(a) ∩ N_und(b) = ∅`, so `dz a + dz b ≤ S`!
  have hdeg_sum : ∀ a b : Fin m, H.adj a b = true → dz a + dz b ≤ S := fun a b hab => by
    dsimp only [dz, S]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c _ => ?_
    by_cases h1 : und a c
    · have h2 : ¬und b c := fun hbc => by
        have hba : und b a := Or.inr hab
        have hno := hk3 b a c hba h1
        rcases hbc with h | h
        · rw [hno.1] at h; cases h
        · rw [hno.2] at h; cases h
      simp [h1, h2]
    · by_cases h2 : und b c <;> simp [h1, h2, hz c]
  -- Step 2: `∑_u z u * dz u = 2 E` and `∑_u z u * (dz u)² = ∑_{a→b} z a * z b * (dz a + dz b) ≤ E * S`!
  have hsum_dz : ∑ u : Fin m, z u * dz u = 2 * E := by
    have hsplit : ∀ a b : Fin m,
        (if und a b then z a * z b else 0) =
        (if H.adj a b = true then z a * z b else 0) + (if H.adj b a = true then z a * z b else 0) := fun a b => by
      by_cases h1 : H.adj a b = true
      · have h2 : H.adj b a = false := H.antisymm a b h1
        simp [und, h1, h2]
      · by_cases h2 : H.adj b a = true <;> simp [und, h1, h2]
    have h1 : ∑ u : Fin m, z u * dz u =
        (∑ u : Fin m, ∑ v : Fin m, if H.adj u v = true then z u * z v else 0) +
        (∑ u : Fin m, ∑ v : Fin m, if H.adj v u = true then z u * z v else 0) := by
      dsimp only [dz]
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ =>
        Finset.sum_congr rfl fun v _ => by rw [← hsplit u v]; split_ifs <;> ring
    have h2 : ∑ u : Fin m, ∑ v : Fin m, (if H.adj v u = true then z u * z v else 0) = E := by
      rw [Finset.sum_comm]; dsimp only [E]
      exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
    rw [h1, h2]; dsimp only [E]; ring
  have hsum_dz2 : ∑ u : Fin m, z u * (dz u) ^ 2 =
      ∑ a : Fin m, ∑ b : Fin m, if H.adj a b = true then z a * z b * (dz a + dz b) else 0 := by
    have hsplit : ∀ a b : Fin m,
        (if und a b then z a * dz a * z b else 0) =
        (if H.adj a b = true then z a * dz a * z b else 0) +
        (if H.adj b a = true then z a * dz a * z b else 0) := fun a b => by
      by_cases h1 : H.adj a b = true
      · have h2 : H.adj b a = false := H.antisymm a b h1
        simp [und, h1, h2]
      · by_cases h2 : H.adj b a = true <;> simp [und, h1, h2]
    have h1 : ∑ u : Fin m, z u * (dz u) ^ 2 =
        (∑ u : Fin m, ∑ v : Fin m, if H.adj u v = true then z u * dz u * z v else 0) +
        (∑ u : Fin m, ∑ v : Fin m, if H.adj v u = true then z u * dz u * z v else 0) := by
      have hrew : ∀ u : Fin m, z u * (dz u) ^ 2 = ∑ v : Fin m, if und u v then z u * dz u * z v else 0 := fun u => by
        rw [sq, ← mul_assoc]; dsimp only [dz]; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
      simp_rw [hrew, hsplit, Finset.sum_add_distrib]
    have h2 : ∑ u : Fin m, ∑ v : Fin m, (if H.adj v u = true then z u * dz u * z v else 0) =
        ∑ a : Fin m, ∑ b : Fin m, if H.adj a b = true then z a * z b * dz b else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
  have hupper : ∑ u : Fin m, z u * (dz u) ^ 2 ≤ E * S := by
    rw [hsum_dz2]; dsimp only [E]; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun b _ => ?_
    split_ifs with hab
    · exact mul_le_mul_of_nonneg_left (hdeg_sum a b hab) (mul_nonneg (hz a) (hz b))
    · simp
  -- Step 3: Elementary Cauchy–Schwarz `4 E² ≤ S * ∑ z u (dz u)²` via `0 ≤ ∑_u ∑_v z u z v (dz u - dz v)²`!
  have hcs : (2 * E) ^ 2 ≤ S * (∑ u : Fin m, z u * (dz u) ^ 2) := by
    have hnn : 0 ≤ ∑ u : Fin m, ∑ v : Fin m, z u * z v * (dz u - dz v) ^ 2 :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
        mul_nonneg (mul_nonneg (hz u) (hz v)) (sq_nonneg _)
    have hexp : ∑ u : Fin m, ∑ v : Fin m, z u * z v * (dz u - dz v) ^ 2 =
        2 * S * (∑ u : Fin m, z u * (dz u) ^ 2) - 2 * (∑ u : Fin m, z u * dz u) ^ 2 := by
      have hpt : ∀ u v : Fin m, z u * z v * (dz u - dz v) ^ 2 =
          (z u * (dz u) ^ 2) * z v + z u * (z v * (dz v) ^ 2) - 2 * ((z u * dz u) * (z v * dz v)) := fun u v => by ring
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      dsimp only [S]; ring
    rw [hexp, hsum_dz] at hnn; linarith
  have h4E : 4 * E ^ 2 ≤ E * S ^ 2 := by nlinarith
  change E ≤ (1 / 4 : ℝ) * S ^ 2
  by_cases hE0 : E = 0
  · rw [hE0]; positivity
  · have hEpos : 0 < E := lt_of_le_of_ne hE_nn (Ne.symm hE0)
    nlinarith

/-- **Lemma 4.2 (`V81` — 2-Line Shifted Bilinear Motzkin–Straus on `K₃`-Free Oriented Graphs):**
    For any undirected-`K₃`-free oriented graph `H`, nonnegative vectors `u, δ ≥ 0` with
    `∑ u = x`, `∑ δ = e`, and constants `c₁ > 0, c₂ ≥ 0`:
    `c₁ ∑_{y'→y} u_{y'} u_y + c₂ ∑_{y'→y} u_{y'} δ_y ≤ (c₁ x + c₂ e)² / (4 c₁)`. -/
theorem shifted_bilinear_motzkin_straus_k3free {m : ℕ} (H : OrientedDigraph m)
    (hk3 : ∀ a b c : Fin m, (H.adj a b = true ∨ H.adj b a = true) →
      (H.adj b c = true ∨ H.adj c b = true) → H.adj a c = false ∧ H.adj c a = false)
    (u δ : Fin m → ℝ) (hu : ∀ i, 0 ≤ u i) (hδ : ∀ i, 0 ≤ δ i)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) :
    c₁ * (∑ a : Fin m, ∑ b : Fin m, if H.adj a b = true then u a * u b else 0) +
      c₂ * (∑ a : Fin m, ∑ b : Fin m, if H.adj a b = true then u a * δ b else 0) ≤
      (c₁ * (∑ i : Fin m, u i) + c₂ * (∑ i : Fin m, δ i)) ^ 2 / (4 * c₁) := by
  let z : Fin m → ℝ := fun i => c₁ * u i + c₂ * δ i
  have hz_nn : ∀ i, 0 ≤ z i := fun i => add_nonneg (mul_nonneg hc₁.le (hu i)) (mul_nonneg hc₂ (hδ i))
  have hz_sum : ∑ i : Fin m, z i = c₁ * (∑ i : Fin m, u i) + c₂ * (∑ i : Fin m, δ i) := by
    dsimp only [z]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hms := motzkin_straus_k3free H hk3 z hz_nn
  rw [hz_sum] at hms
  have hpt : c₁ * (c₁ * (∑ a : Fin m, ∑ b : Fin m, if H.adj a b = true then u a * u b else 0) +
        c₂ * (∑ a : Fin m, ∑ b : Fin m, if H.adj a b = true then u a * δ b else 0)) ≤
      ∑ a : Fin m, ∑ b : Fin m, if H.adj a b = true then z a * z b else 0 := by
    simp_rw [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    split_ifs
    · dsimp only [z]
      have hnn : 0 ≤ c₂ * c₁ * δ a * u b + c₂ ^ 2 * δ a * δ b := by
        have h1 : 0 ≤ c₂ * c₁ * δ a * u b := mul_nonneg (mul_nonneg (mul_nonneg hc₂ hc₁.le) (hδ a)) (hu b)
        have h2 : 0 ≤ c₂ ^ 2 * δ a * δ b := mul_nonneg (mul_nonneg (sq_nonneg c₂) (hδ a)) (hδ b)
        linarith
      nlinarith
    · simp
  have hdiv := div_le_div_of_nonneg_right (hpt.trans hms) hc₁.le
  rw [mul_div_cancel_left₀ _ hc₁.ne'] at hdiv
  have hrhs : (1 / 4 : ℝ) * (c₁ * (∑ i, u i) + c₂ * (∑ i, δ i)) ^ 2 / c₁ =
      (c₁ * (∑ i, u i) + c₂ * (∑ i, δ i)) ^ 2 / (4 * c₁) := by ring
  linarith

private lemma poly54_identity (e g t u : ℝ) :
    let x : ℝ := (2 * u + e + g + t) + u
    4 * (2 * u + e + g + t) * (x + 2 * g) * (x + g) * x ^ 2 -
    ((x + 2 * g) * x + g * e) ^ 2 * (x + e) -
    4 * (x + 2 * g) * (x + e) * x * (g * (g + t - (2 * u + e + g + t)) + 2 * x * g - x * ((2 * u + e + g + t) - t - x / 4)) =
    8 * e ^ 5 + 42 * e ^ 4 * g + 30 * e ^ 4 * t + 102 * e ^ 4 * u + 62 * e ^ 3 * g ^ 2 +
    116 * e ^ 3 * g * t + 424 * e ^ 3 * g * u + 44 * e ^ 3 * t ^ 2 + 304 * e ^ 3 * t * u +
    516 * e ^ 3 * u ^ 2 + 29 * e ^ 2 * g ^ 3 + 115 * e ^ 2 * g ^ 2 * t + 501 * e ^ 2 * g ^ 2 * u +
    118 * e ^ 2 * g * t ^ 2 + 888 * e ^ 2 * g * t * u + 1602 * e ^ 2 * g * u ^ 2 +
    32 * e ^ 2 * t ^ 3 + 336 * e ^ 2 * t ^ 2 * u + 1152 * e ^ 2 * t * u ^ 2 +
    1296 * e ^ 2 * u ^ 3 + 32 * e * g ^ 3 * t + 212 * e * g ^ 3 * u + 76 * e * g ^ 2 * t ^ 2 +
    680 * e * g ^ 2 * t * u + 1356 * e * g ^ 2 * u ^ 2 + 56 * e * g * t ^ 3 +
    636 * e * g * t ^ 2 * u + 2304 * e * g * t * u ^ 2 + 2700 * e * g * u ^ 3 +
    12 * e * t ^ 4 + 168 * e * t ^ 3 * u + 864 * e * t ^ 2 * u ^ 2 + 1944 * e * t * u ^ 3 +
    1620 * e * u ^ 4 + 6 * g ^ 4 * t + 42 * g ^ 4 * u + 20 * g ^ 3 * t ^ 2 +
    188 * g ^ 3 * t * u + 384 * g ^ 3 * u ^ 2 + 24 * g ^ 2 * t ^ 3 + 284 * g ^ 2 * t ^ 2 * u +
    1056 * g ^ 2 * t * u ^ 2 + 1260 * g ^ 2 * u ^ 3 + 12 * g * t ^ 4 + 172 * g * t ^ 3 * u +
    900 * g * t ^ 2 * u ^ 2 + 2052 * g * t * u ^ 3 + 1728 * g * u ^ 4 + 2 * t ^ 5 +
    34 * t ^ 4 * u + 228 * t ^ 3 * u ^ 2 + 756 * t ^ 2 * u ^ 3 + 1242 * t * u ^ 4 +
    810 * u ^ 5 := by
  intro x; dsimp only [x]; ring

private lemma poly54_nonneg (e g t u : ℝ) (he : 0 ≤ e) (hg : 0 ≤ g) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    let x : ℝ := (2 * u + e + g + t) + u
    0 ≤ 4 * (2 * u + e + g + t) * (x + 2 * g) * (x + g) * x ^ 2 -
        ((x + 2 * g) * x + g * e) ^ 2 * (x + e) -
        4 * (x + 2 * g) * (x + e) * x * (g * (g + t - (2 * u + e + g + t)) + 2 * x * g - x * ((2 * u + e + g + t) - t - x / 4)) := by
  intro x
  rw [poly54_identity e g t u]
  have h1 : 0 ≤ 8 * e ^ 5 + 42 * e ^ 4 * g + 30 * e ^ 4 * t + 102 * e ^ 4 * u + 62 * e ^ 3 * g ^ 2 +
      116 * e ^ 3 * g * t + 424 * e ^ 3 * g * u + 44 * e ^ 3 * t ^ 2 + 304 * e ^ 3 * t * u +
      516 * e ^ 3 * u ^ 2 := by positivity
  have h2 : 0 ≤ 29 * e ^ 2 * g ^ 3 + 115 * e ^ 2 * g ^ 2 * t + 501 * e ^ 2 * g ^ 2 * u +
      118 * e ^ 2 * g * t ^ 2 + 888 * e ^ 2 * g * t * u + 1602 * e ^ 2 * g * u ^ 2 +
      32 * e ^ 2 * t ^ 3 + 336 * e ^ 2 * t ^ 2 * u + 1152 * e ^ 2 * t * u ^ 2 +
      1296 * e ^ 2 * u ^ 3 := by positivity
  have h3 : 0 ≤ 32 * e * g ^ 3 * t + 212 * e * g ^ 3 * u + 76 * e * g ^ 2 * t ^ 2 +
      680 * e * g ^ 2 * t * u + 1356 * e * g ^ 2 * u ^ 2 + 56 * e * g * t ^ 3 +
      636 * e * g * t ^ 2 * u + 2304 * e * g * t * u ^ 2 + 2700 * e * g * u ^ 3 := by positivity
  have h4 : 0 ≤ 12 * e * t ^ 4 + 168 * e * t ^ 3 * u + 864 * e * t ^ 2 * u ^ 2 + 1944 * e * t * u ^ 3 +
      1620 * e * u ^ 4 + 6 * g ^ 4 * t + 42 * g ^ 4 * u + 20 * g ^ 3 * t ^ 2 +
      188 * g ^ 3 * t * u + 384 * g ^ 3 * u ^ 2 := by positivity
  have h5 : 0 ≤ 24 * g ^ 2 * t ^ 3 + 284 * g ^ 2 * t ^ 2 * u +
      1056 * g ^ 2 * t * u ^ 2 + 1260 * g ^ 2 * u ^ 3 + 12 * g * t ^ 4 + 172 * g * t ^ 3 * u +
      900 * g * t ^ 2 * u ^ 2 + 2052 * g * t * u ^ 3 + 1728 * g * u ^ 4 + 2 * t ^ 5 +
      34 * t ^ 4 * u + 228 * t ^ 3 * u ^ 2 + 756 * t ^ 2 * u ^ 3 + 1242 * t * u ^ 4 +
      810 * u ^ 5 := by positivity
  linarith

private lemma poly54_final_step (w0 x g e u t C0 Cval Stot : ℝ)
    (hw0_pos : 0 < w0) (hx_pos : 0 < x) (he_nn : 0 ≤ e) (hg_nn : 0 ≤ g) (ht_nn : 0 ≤ t) (hu_nn : 0 ≤ u)
    (hg_le_x : g ≤ x) (hu_eq : x = 1 + u) (hS1_eq : 2 * u + e + g + t = 1)
    (hC0 : C0 = g * (g + t - 1) + 2 * x * g - x * (1 - t - x / 4))
    (hC_split : Cval = C0 + (x + g) * (Stot - 3) - x * w0)
    (hDelta_nn : 0 ≤ ((x + 2 * g) * x + g * e) ^ 2 / (4 * (x + 2 * g)) + x * Cval -
      (x + g) * x ^ 2 / (x + e)) :
    3 + (1 / 2 : ℝ) * w0 ≤ Stot := by
  let Delta0 : ℝ := ((x + 2 * g) * x + g * e) ^ 2 / (4 * (x + 2 * g)) + x * C0 -
      (x + g) * x ^ 2 / (x + e)
  have hDelta_split : ((x + 2 * g) * x + g * e) ^ 2 / (4 * (x + 2 * g)) + x * Cval -
      (x + g) * x ^ 2 / (x + e) = Delta0 + x * (x + g) * (Stot - 3) - x ^ 2 * w0 := by
    rw [hC_split]; dsimp only [Delta0]; ring
  have hDelta0_np : Delta0 ≤ 0 := by
    have hx2g_pos : 0 < x + 2 * g := by linarith
    have hxe_pos : 0 < x + e := by linarith
    have h1 : -(4 * (x + 2 * g) * (x + e)) * Delta0 =
        4 * 1 * (x + 2 * g) * (x + g) * x ^ 2 -
        ((x + 2 * g) * x + g * e) ^ 2 * (x + e) -
        4 * (x + 2 * g) * (x + e) * x * (g * (g + t - 1) + 2 * x * g - x * (1 - t - x / 4)) := by
      dsimp only [Delta0]; rw [hC0]; field_simp [hx2g_pos.ne', hxe_pos.ne']; ring
    have hx_sub : x = (2 * u + e + g + t) + u := by linarith
    have hP54_nn : 0 ≤ -(4 * (x + 2 * g) * (x + e)) * Delta0 := by
      rw [h1, ← hS1_eq, hx_sub]
      exact poly54_nonneg e g t u he_nn hg_nn ht_nn hu_nn
    have hfac_pos : 0 < 4 * (x + 2 * g) * (x + e) := mul_pos (mul_pos (by norm_num) hx2g_pos) hxe_pos
    nlinarith
  have hS_bound : x ^ 2 * w0 ≤ x * (x + g) * (Stot - 3) := by linarith
  have h2_le : x + g ≤ 2 * x := by linarith
  have hStot_ge : 0 ≤ Stot - 3 := by
    have hnn : 0 ≤ x ^ 2 * w0 := mul_nonneg (sq_nonneg x) hw0_pos.le
    have : 0 ≤ x * (x + g) * (Stot - 3) := le_trans hnn hS_bound
    exact nonneg_of_mul_nonneg_right this (mul_pos hx_pos (by linarith))
  have hmul : x * (x + g) * (Stot - 3) ≤ 2 * x ^ 2 * (Stot - 3) := by
    have hle : x * (x + g) ≤ 2 * x ^ 2 := by nlinarith [h2_le, hx_pos]
    nlinarith [mul_le_mul_of_nonneg_right hle hStot_ge]
  have hsq_pos : 0 < x ^ 2 := sq_pos_of_pos hx_pos
  nlinarith

/-- **Theorem 4.2B (`V81` — Zero-Calculus Full `3.0000` `LiteralCH3` Closure for Locally-`TT`-Free
    `D[I_D(v*)]` & `D[O_D(v*)]` via 3-Partite Triangle-Freeness & 54-Monomial Positive Certificate):**
    Let `(D, w)` be ANY weighted `QFree(3)` digraph (`w > 0`, `δ_w^+ ≥ d > 0`) with a positive
    stationary distribution `π` for the weighted random walk `P_w(u, v) = A_{uv} w_v / d_w^+(u)`.
    If `v* ∈ argmax_u (π_u / (w_u d_w^+(u)))` has locally `TT`-free `D[I_D(v*)]` and `D[O_D(v*)]`
    (allowing arbitrary directed cycles `C_4, C_5, ...` in BOTH `I_D(v*)` and `O_D(v*)` and dense
    `Θ(n³)` transitive triangles everywhere else!), then
    `|V|_w ≥ 3 d + (1/2) w_{v*} > 3 d` (and unweighted `|V| ≥ 3 δ^+ + 1` exact!). -/
theorem weighted_qfree3_local_ttfree_IO_full_3_0 {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 3)
    (w : Fin n → ℝ) (hw : ∀ u, 0 < w u) {d : ℝ} (hd : 0 < d)
    (hdeg : ∀ u : Fin n, d ≤ wOutDeg D w u)
    (π : Fin n → ℝ) (hπ_pos : ∀ u, 0 < π u)
    (hstat : ∀ v : Fin n, ∑ u : Fin n, (if D.adj u v = true then π u * w v / wOutDeg D w u else 0) = π v)
    (vstar : Fin n)
    (hvstar_max : ∀ u : Fin n, π u / (w u * wOutDeg D w u) ≤ π vstar / (w vstar * wOutDeg D w vstar))
    (htt_I : ∀ a ∈ D.inNbrs vstar, ∀ b ∈ D.inNbrs vstar, ∀ c ∈ D.inNbrs vstar,
      D.adj a b = true → D.adj b c = true → D.adj a c = false)
    (htt_O : ∀ a ∈ D.outNbrs vstar, ∀ b ∈ D.outNbrs vstar, ∀ c ∈ D.outNbrs vstar,
      D.adj a b = true → D.adj b c = true → D.adj a c = false) :
    3 * d + (1 / 2 : ℝ) * w vstar ≤ ∑ u : Fin n, w u := by
  let I : Finset (Fin n) := D.inNbrs vstar
  let O : Finset (Fin n) := D.outNbrs vstar
  let S : Finset (Fin n) := strictTwoInShell D vstar
  let R : Finset (Fin n) := Finset.univ \ (insert vstar (I ∪ O ∪ S))
  have hd_pos : ∀ u : Fin n, 0 < wOutDeg D w u := fun u => lt_of_lt_of_le hd (hdeg u)
  -- Helper: On a `QFree(3)` digraph, local `TT`-freeness on a subset `U` implies undirected `K₃`-freeness on `D[U]`!
  have hk3_of_tt : ∀ (U : Finset (Fin n)),
      (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, D.adj a b = true → D.adj b c = true → D.adj a c = false) →
      ∀ (a b c : Fin U.card),
        let G : OrientedDigraph U.card :=
          { adj := fun i j => D.adj (U.equivFin.symm i).1 (U.equivFin.symm j).1
            irrefl := fun _ => D.irrefl _
            antisymm := fun _ _ h => D.antisymm _ _ h }
        (G.adj a b = true ∨ G.adj b a = true) →
        (G.adj b c = true ∨ G.adj c b = true) →
        G.adj a c = false ∧ G.adj c a = false := by
    intro U htt a b c G hab hbc
    set ua := (U.equivFin.symm a).1; set ub := (U.equivFin.symm b).1; set uc := (U.equivFin.symm c).1
    have hua : ua ∈ U := (U.equivFin.symm a).2
    have hub : ub ∈ U := (U.equivFin.symm b).2
    have huc : uc ∈ U := (U.equivFin.symm c).2
    rcases hab with h1 | h1 <;> rcases hbc with h2 | h2
    · exact ⟨htt ua hua ub hub uc huc h1 h2, Bool.eq_false_iff.mpr fun h3 =>
        hfree ⟨3, by omega, le_rfl, ua, ⟨ub, h1, uc, h2, ua, h3, rfl⟩⟩⟩
    · exact ⟨(Bool.eq_false_iff.mpr fun h3 => by rw [htt ua hua uc huc ub hub h3 h2] at h1; cases h1),
             (Bool.eq_false_iff.mpr fun h3 => by rw [htt uc huc ua hua ub hub h3 h1] at h2; cases h2)⟩
    · exact ⟨(Bool.eq_false_iff.mpr fun h3 => by rw [htt ub hub ua hua uc huc h1 h3] at h2; cases h2),
             (Bool.eq_false_iff.mpr fun h3 => by rw [htt ub hub uc huc ua hua h2 h3] at h1; cases h1)⟩
    · exact ⟨Bool.eq_false_iff.mpr fun h3 =>
        hfree ⟨3, by omega, le_rfl, ua, ⟨uc, h3, ub, h2, ua, h1, rfl⟩⟩,
             htt uc huc ub hub ua hua h2 h1⟩
  -- Pairwise disjointness of `{v*}, I, O, S, R` (via `QFree(3)`!):
  have hdisj_IO : Disjoint I O := Finset.disjoint_left.mpr fun z h1 h2 => by
    have a1 := (Finset.mem_filter.mp h1).2; have a2 := (Finset.mem_filter.mp h2).2
    rw [D.antisymm z vstar a1] at a2; cases a2
  have hdisj_IS : Disjoint I S := Finset.disjoint_left.mpr fun z h1 h2 => (Finset.mem_sdiff.mp h2).2 h1
  have hdisj_OS : Disjoint O S := Finset.disjoint_left.mpr fun z h1 h2 => by
    have hvz := (Finset.mem_filter.mp h1).2
    have hz2 := (D.cumBall_eq_true_iff 2 z vstar).mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).2
    obtain ⟨t, ht1, ht2, hwlk⟩ := hz2
    exact hfree ⟨t + 1, by omega, by omega, vstar, ⟨z, hvz, hwlk⟩⟩
  have hv_not : vstar ∉ I ∪ O ∪ S := by
    simp only [Finset.mem_union, I, O, S, strictTwoInShell, OrientedDigraph.inNbrs, OrientedDigraph.outNbrs,
      OrientedDigraph.kInBall, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, D.irrefl]
    rintro ((h | h) | ⟨hcb, _⟩)
    · cases h
    · cases h
    · obtain ⟨t, ht1, ht2, hwlk⟩ := (D.cumBall_eq_true_iff 2 vstar vstar).mp hcb
      exact hfree ⟨t, ht1, by omega, vstar, hwlk⟩
  have hpart_sum : ∑ u : Fin n, w u =
      w vstar + (∑ u ∈ I, w u) + (∑ u ∈ O, w u) + (∑ u ∈ S, w u) + (∑ u ∈ R, w u) := by
    have hdisj1 : Disjoint (I ∪ O) S := Finset.disjoint_union_left.mpr ⟨hdisj_IS, hdisj_OS⟩
    have huniv : Finset.univ = insert vstar (I ∪ O ∪ S) ∪ R := by
      ext u; simp only [R, Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]; tauto
    have hdisjR : Disjoint (insert vstar (I ∪ O ∪ S)) R := Finset.disjoint_sdiff.mono_left Subset.rfl
    conv_lhs => rw [huniv]
    rw [Finset.sum_union hdisjR, Finset.sum_insert hv_not, Finset.sum_union hdisj1,
        Finset.sum_union hdisj_IO]
    ring
  -- Normalized quantities:
  let ψ : Fin n → ℝ := fun u => π u / (w u * wOutDeg D w u)
  have hψ_pos : ∀ u : Fin n, 0 < ψ u := fun u => div_pos (hπ_pos u) (mul_pos (hw u) (hd_pos u))
  let q : Fin n → ℝ := fun u => ψ u / ψ vstar
  have hq_pos : ∀ u : Fin n, 0 < q u := fun u => div_pos (hψ_pos u) (hψ_pos vstar)
  have hq_le1 : ∀ u : Fin n, q u ≤ 1 := fun u => (div_le_one (hψ_pos vstar)).mpr (hvstar_max u)
  let wt : Fin n → ℝ := fun u => w u / d
  have hwt_pos : ∀ u, 0 < wt u := fun u => div_pos (hw u) hd
  let u_vec : Fin n → ℝ := fun y => wt y * q y
  let δ_vec : Fin n → ℝ := fun y => wt y - u_vec y
  have hu_pos : ∀ y, 0 < u_vec y := fun y => mul_pos (hwt_pos y) (hq_pos y)
  have hδ_nn : ∀ y, 0 ≤ δ_vec y := fun y => by dsimp only [δ_vec, u_vec]; nlinarith [hwt_pos y, hq_le1 y]
  -- Exact stationarity identity in `q` and `wt`: `∑_{y ∈ I_D(v)} wt y * q y = (wOutDeg D w v / d) * q v`!
  have hstat_q : ∀ v : Fin n, ∑ y ∈ D.inNbrs v, u_vec y = (wOutDeg D w v / d) * q v := fun v => by
    have hs := hstat v
    have hrew : ∑ u : Fin n, (if D.adj u v = true then π u * w v / wOutDeg D w u else 0) =
        w v * ∑ y ∈ D.inNbrs v, w y * ψ y := by
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      dsimp only [ψ]; field_simp [(hw y).ne', (hd_pos y).ne']
    rw [hrew] at hs
    have hψv : π v = w v * wOutDeg D w v * ψ v := by
      dsimp only [ψ]; field_simp [(hw v).ne', (hd_pos v).ne']
    rw [hψv] at hs
    have hcancel : ∑ y ∈ D.inNbrs v, w y * ψ y = wOutDeg D w v * ψ v := by
      have : w v * (∑ y ∈ D.inNbrs v, w y * ψ y) = w v * (wOutDeg D w v * ψ v) := by linarith
      exact mul_left_cancel₀ (hw v).ne' this
    have hdiv := congrArg (fun z => z / (d * ψ vstar)) hcancel
    dsimp only [u_vec, wt, q]
    rw [Finset.sum_div] at hdiv
    calc ∑ y ∈ D.inNbrs v, w y / d * (ψ y / ψ vstar)
        = ∑ y ∈ D.inNbrs v, w y * ψ y / (d * ψ vstar) := Finset.sum_congr rfl fun y _ => by ring
      _ = wOutDeg D w v * ψ v / (d * ψ vstar) := hdiv
      _ = wOutDeg D w v / d * (ψ v / ψ vstar) := by ring
  set w0 : ℝ := wt vstar
  set x : ℝ := ∑ z ∈ O, wt z
  set a : ℝ := ∑ y ∈ I, wt y
  set g : ℝ := ∑ z ∈ S, wt z
  set r : ℝ := ∑ z ∈ R, wt z
  set Stot : ℝ := (∑ u : Fin n, w u) / d
  have hStot_eq : Stot = w0 + a + x + g + r := by
    dsimp only [Stot, w0, a, x, g, r, wt]
    rw [hpart_sum, ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_div]; ring
  have hw0_pos : 0 < w0 := hwt_pos vstar
  have hx_ge1 : 1 ≤ x := by
    have : x = wOutDeg D w vstar / d := by dsimp only [x, wt, O, wOutDeg]; rw [← Finset.sum_div]
    rw [this]; exact (one_le_div hd).mpr (hdeg vstar)
  have hx_pos : 0 < x := by linarith
  have hsum_uI : ∑ y ∈ I, u_vec y = x := by
    have h := hstat_q vstar
    have hq1 : q vstar = 1 := div_self (hψ_pos vstar).ne'
    have hx_eq : wOutDeg D w vstar / d = x := by dsimp only [x, wt, O, wOutDeg]; rw [← Finset.sum_div]
    rw [hq1, mul_one, hx_eq] at h; exact h
  have ha_ge_x : x ≤ a := by
    rw [← hsum_uI]; exact Finset.sum_le_sum fun y _ => by dsimp only [u_vec]; nlinarith [hwt_pos y, hq_le1 y]
  set e : ℝ := a - x
  have he_nn : 0 ≤ e := by linarith
  have hg_nn : 0 ≤ g := Finset.sum_nonneg fun z _ => (hwt_pos z).le
  have hr_nn : 0 ≤ r := Finset.sum_nonneg fun z _ => (hwt_pos z).le
  have hgoal : 3 + (1 / 2 : ℝ) * w0 ≤ Stot → 3 * d + (1 / 2 : ℝ) * w vstar ≤ ∑ u : Fin n, w u := fun h => by
    have hm := mul_le_mul_of_nonneg_right h hd.le
    dsimp only [Stot, w0, wt] at hm; field_simp [hd.ne'] at hm; linarith
  apply hgoal
  -- Immediate case: `a + x + g > 3`!
  by_cases hbig : 3 < a + x + g
  · linarith
  push Not at hbig
  -- Degenerate case `g = 0`: `S = ∅` forces `a ≥ 4` (contradicting `a + x + g ≤ 3`!).
  by_cases hg0 : g = 0
  · have hS_emp : S = ∅ := by
      by_contra hne; obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have := Finset.single_le_sum (fun u _ => (hwt_pos u).le) hz
      linarith [hwt_pos z]
    -- Every `y ∈ I` has `I_D(y) ⊆ I` (since any `x' ∈ I_D(y) \ I` would lie in `S = ∅`!).
    have hI_cl : ∀ y ∈ I, D.inNbrs y ⊆ I := fun y hy x' hx' => by
      by_contra hxnI
      have hxy := (Finset.mem_filter.mp hx').2
      have hyv := (Finset.mem_filter.mp hy).2
      have hxS : x' ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (D.cumBall_eq_true_iff 2 x' vstar).mpr ⟨2, by omega, le_rfl, ⟨y, hxy, vstar, hyv, rfl⟩⟩⟩, hxnI⟩
      rw [hS_emp] at hxS; exact Finset.notMem_empty x' hxS
    have hq_le_sum : ∀ y ∈ I, q y ≤ ∑ y' ∈ I, if D.adj y' y = true then u_vec y' else 0 := fun y hy => by
      have h1 : q y ≤ (wOutDeg D w y / d) * q y := by
        have hge : 1 ≤ wOutDeg D w y / d := (one_le_div hd).mpr (hdeg y)
        nlinarith [hq_pos y]
      rw [← hstat_q y] at h1
      have h2 : ∑ y' ∈ D.inNbrs y, u_vec y' = ∑ y' ∈ I, if D.adj y' y = true then u_vec y' else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext y'; simp only [Finset.mem_filter, OrientedDigraph.inNbrs, Finset.mem_univ, true_and]
        exact ⟨fun h => ⟨hI_cl y hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩), h⟩, fun h => h.2⟩
      linarith
    -- Cauchy–Schwarz: `x² / a ≤ ∑_{y ∈ I} u_y q_y ≤ ∑_{y'→y in I} u_{y'} u_y ≤ x² / 4` ⇒ `a ≥ 4`!
    have hcs_I : x ^ 2 ≤ a * ∑ y ∈ I, u_vec y * q y := by
      have hnn : 0 ≤ ∑ y ∈ I, ∑ y' ∈ I, wt y * wt y' * (q y - q y') ^ 2 :=
        Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun y' _ =>
          mul_nonneg (mul_nonneg (hwt_pos y).le (hwt_pos y').le) (sq_nonneg _)
      have hexp : ∑ y ∈ I, ∑ y' ∈ I, wt y * wt y' * (q y - q y') ^ 2 =
          2 * a * (∑ y ∈ I, u_vec y * q y) - 2 * x ^ 2 := by
        have hpt : ∀ y y' : Fin n, wt y * wt y' * (q y - q y') ^ 2 =
            (u_vec y * q y) * wt y' + wt y * (u_vec y' * q y') - 2 * (u_vec y * u_vec y') := fun y y' => by
          dsimp only [u_vec]; ring
        simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        rw [hsum_uI]; dsimp only [a]; ring
      linarith
    have hms_I : ∑ y ∈ I, ∑ y' ∈ I, (if D.adj y' y = true then u_vec y' * u_vec y else 0) ≤ x ^ 2 / 4 := by
      let GI : OrientedDigraph I.card :=
        { adj := fun i j => D.adj (I.equivFin.symm i).1 (I.equivFin.symm j).1
          irrefl := fun _ => D.irrefl _
          antisymm := fun _ _ h => D.antisymm _ _ h }
      have hms := motzkin_straus_k3free GI (hk3_of_tt I htt_I)
        (fun i => u_vec (I.equivFin.symm i).1) (fun i => (hu_pos _).le)
      have hsum_eq : ∑ i : Fin I.card, u_vec (I.equivFin.symm i).1 = x := by
        rw [Equiv.sum_comp I.equivFin.symm (fun y : I => u_vec y.1), Finset.sum_coe_sort I u_vec, hsum_uI]
      have hedg_eq : (∑ i : Fin I.card, ∑ j : Fin I.card,
            if GI.adj i j = true then u_vec (I.equivFin.symm i).1 * u_vec (I.equivFin.symm j).1 else 0) =
          ∑ y ∈ I, ∑ y' ∈ I, (if D.adj y' y = true then u_vec y' * u_vec y else 0) := by
        rw [Finset.sum_comm]
        rw [← Finset.sum_coe_sort I, ← Equiv.sum_comp I.equivFin.symm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_coe_sort I, ← Equiv.sum_comp I.equivFin.symm]
      rw [hsum_eq, hedg_eq] at hms; linarith
    have hsum_uq : ∑ y ∈ I, u_vec y * q y ≤ ∑ y ∈ I, ∑ y' ∈ I, (if D.adj y' y = true then u_vec y' * u_vec y else 0) := by
      refine Finset.sum_le_sum fun y hy => ?_
      have h := mul_le_mul_of_nonneg_left (hq_le_sum y hy) (hu_pos y).le
      rw [Finset.mul_sum] at h
      exact h.trans_eq (Finset.sum_congr rfl fun y' _ => by split_ifs <;> ring)
    have ha4 : 4 ≤ a := by nlinarith
    linarith
  -- Main Case: `g > 0` and `a + x + g ≤ 3`!
  have hg_pos : 0 < g := lt_of_le_of_ne hg_nn (Ne.symm hg0)
  have ha_pos : 0 < a := lt_of_lt_of_le hx_pos ha_ge_x
  -- Step 2: Density `p_OS := E_{OS} / (x * g) ≥ (1 - r - x/4) / g` via Motzkin–Straus on `D[O]`.
  let E_OS : ℝ := ∑ z ∈ O, ∑ x' ∈ S, if D.adj z x' = true then wt z * wt x' else 0
  let p_OS : ℝ := E_OS / (x * g)
  have hp_OS_ge : (1 - r - x / 4) / g ≤ p_OS := by
    have hEOO_le : (∑ z ∈ O, ∑ z' ∈ O, if D.adj z z' = true then wt z * wt z' else 0) ≤ x ^ 2 / 4 := by
      let GO : OrientedDigraph O.card :=
        { adj := fun i j => D.adj (O.equivFin.symm i).1 (O.equivFin.symm j).1
          irrefl := fun _ => D.irrefl _
          antisymm := fun _ _ h => D.antisymm _ _ h }
      have hms := motzkin_straus_k3free GO (hk3_of_tt O htt_O)
        (fun i => wt (O.equivFin.symm i).1) (fun i => (hwt_pos _).le)
      have hs : ∑ i : Fin O.card, wt (O.equivFin.symm i).1 = x := by
        rw [Equiv.sum_comp O.equivFin.symm (fun z : O => wt z.1), Finset.sum_coe_sort O wt]
      have he : (∑ i : Fin O.card, ∑ j : Fin O.card,
            if GO.adj i j = true then wt (O.equivFin.symm i).1 * wt (O.equivFin.symm j).1 else 0) =
          ∑ z ∈ O, ∑ z' ∈ O, if D.adj z z' = true then wt z * wt z' else 0 := by
        rw [← Finset.sum_coe_sort O, ← Equiv.sum_comp O.equivFin.symm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_coe_sort O, ← Equiv.sum_comp O.equivFin.symm]
      rw [hs, he] at hms; linarith
    -- For every `z ∈ O`, `O_D(z) ⊆ O ∪ S ∪ R` (`QFree(3)` forbids `z → v*` and `z → y ∈ I`!).
    have hz_out : ∀ z ∈ O, 1 ≤ (∑ z' ∈ O, if D.adj z z' = true then wt z' else 0) +
        (∑ x' ∈ S, if D.adj z x' = true then wt x' else 0) + r := fun z hzO => by
      have hvz : D.adj vstar z = true := (Finset.mem_filter.mp hzO).2
      have hsub : D.outNbrs z ⊆ O ∪ S ∪ R := fun w hw => by
        have hzw : D.adj z w = true := (Finset.mem_filter.mp hw).2
        by_cases hwO : w ∈ O; · exact Finset.mem_union_left _ (Finset.mem_union_left _ hwO)
        by_cases hwS : w ∈ S; · exact Finset.mem_union_left _ (Finset.mem_union_right _ hwS)
        refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩)
        simp only [Finset.mem_insert, Finset.mem_union, hwO, hwS, or_false]
        rintro (hwv | hwI)
        · rw [hwv] at hzw; rw [D.antisymm vstar z hvz] at hzw; cases hzw
        · exact hfree ⟨3, by omega, le_rfl, vstar, ⟨z, hvz, w, hzw, vstar, (Finset.mem_filter.mp hwI).2, rfl⟩⟩
      have h1 : 1 ≤ ∑ w ∈ D.outNbrs z, wt w := by
        have : ∑ w ∈ D.outNbrs z, wt w = wOutDeg D w z / d := by dsimp only [wt, wOutDeg]; rw [← Finset.sum_div]
        rw [this]; exact (one_le_div hd).mpr (hdeg z)
      have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ => (hwt_pos w).le
      have hdisj_OS' : Disjoint O S := hdisj_OS
      have hdisj_R' : Disjoint (O ∪ S) R := Finset.disjoint_left.mpr fun w h1 h2 =>
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_insert_of_mem (by
          rcases Finset.mem_union.mp h1 with h | h
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
          · exact Finset.mem_union_right _ h))
      -- Bound each piece cleanly:
      have h3 : ∑ w ∈ D.outNbrs z, wt w ≤
          (∑ z' ∈ O, if D.adj z z' = true then wt z' else 0) +
          (∑ x' ∈ S, if D.adj z x' = true then wt x' else 0) + r := by
        have hpart : D.outNbrs z = (D.outNbrs z ∩ O) ∪ (D.outNbrs z ∩ S) ∪ (D.outNbrs z ∩ R) := by
          ext w; simp only [Finset.mem_union, Finset.mem_inter]
          exact ⟨fun hw => by rcases Finset.mem_union.mp (hsub hw) with h | h
                              · rcases Finset.mem_union.mp h with h1 | h2
                                · exact Or.inl (Or.inl ⟨hw, h1⟩)
                                · exact Or.inl (Or.inr ⟨hw, h2⟩)
                              · exact Or.inr ⟨hw, h⟩,
                 by rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h⟩
        have hd1 : Disjoint (D.outNbrs z ∩ O) (D.outNbrs z ∩ S) :=
          hdisj_OS'.mono Finset.inter_subset_right Finset.inter_subset_right
        have hd2 : Disjoint ((D.outNbrs z ∩ O) ∪ (D.outNbrs z ∩ S)) (D.outNbrs z ∩ R) :=
          hdisj_R'.mono (Finset.union_subset (Finset.inter_subset_right.trans Finset.subset_union_left)
            (Finset.inter_subset_right.trans Finset.subset_union_right)) Finset.inter_subset_right
        rw [hpart, Finset.sum_union hd2, Finset.sum_union hd1]
        have hO_eq : ∑ w ∈ D.outNbrs z ∩ O, wt w = ∑ z' ∈ O, if D.adj z z' = true then wt z' else 0 := by
          rw [← Finset.sum_filter]; congr 1; ext w
          simp only [Finset.mem_inter, OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        have hS_eq : ∑ w ∈ D.outNbrs z ∩ S, wt w = ∑ x' ∈ S, if D.adj z x' = true then wt x' else 0 := by
          rw [← Finset.sum_filter]; congr 1; ext w
          simp only [Finset.mem_inter, OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        have hR_le : ∑ w ∈ D.outNbrs z ∩ R, wt w ≤ r :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun w _ _ => (hwt_pos w).le
        linarith
      linarith
    have hsum_O : x ≤ (∑ z ∈ O, ∑ z' ∈ O, if D.adj z z' = true then wt z * wt z' else 0) + E_OS + x * r := by
      calc x = ∑ z ∈ O, wt z * 1 := by simp [x]
        _ ≤ ∑ z ∈ O, wt z * ((∑ z' ∈ O, if D.adj z z' = true then wt z' else 0) +
              (∑ x' ∈ S, if D.adj z x' = true then wt x' else 0) + r) :=
            Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (hz_out z hz) (hwt_pos z).le
        _ = (∑ z ∈ O, ∑ z' ∈ O, if D.adj z z' = true then wt z * wt z' else 0) + E_OS + x * r := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_mul]
            congr 1; congr 1
            · exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => by split_ifs <;> ring
            · dsimp only [E_OS]
              exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x' _ => by split_ifs <;> ring
    dsimp only [p_OS]
    rw [div_le_div_iff₀ hg_pos (mul_pos hx_pos hg_pos)]
    nlinarith
  -- Step 3 & 4: Pointwise 3-partite triangle-free inequality at every `y ∈ I`!
  let dI_out (y : Fin n) : ℝ := ∑ y'' ∈ I, if D.adj y y'' = true then wt y'' else 0
  let dIu_in (y : Fin n) : ℝ := ∑ y' ∈ I, if D.adj y' y = true then u_vec y' else 0
  set Cval : ℝ := g * (g + r + w0 - 1) + 2 * x * g - x * (1 - r - x / 4)
  have hpt_I : ∀ y ∈ I, (x + g) * q y ≤ (x + g) * dIu_in y + g * dI_out y + Cval := fun y hyI => by
    let oy : ℝ := ∑ z ∈ O, if D.adj y z = true then wt z else 0
    let sy : ℝ := ∑ x' ∈ S, if D.adj x' y = true then wt x' else 0
    -- 3-partite triangle-free: for every `(z, x') ∈ O × S`, `A_{yz} + A_{zx'} + A_{x'y} ≤ 2`!
    have hpt3 : oy / x + p_OS + sy / g ≤ 2 := by
      have hsum3 : ∑ z ∈ O, ∑ x' ∈ S, wt z * wt x' *
            ((if D.adj y z = true then (1 : ℝ) else 0) +
             (if D.adj z x' = true then 1 else 0) +
             (if D.adj x' y = true then 1 else 0)) ≤ 2 * (x * g) := by
        have hrhs_eq : 2 * (x * g) = ∑ z ∈ O, ∑ x' ∈ S, wt z * wt x' * 2 := by
          dsimp only [x, g]
          simp_rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ =>
            Finset.sum_congr rfl fun x' _ => by ring
        rw [hrhs_eq]
        refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun x' _ =>
          mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hwt_pos z).le (hwt_pos x').le)
        by_cases h1 : D.adj y z = true <;> by_cases h2 : D.adj z x' = true <;> by_cases h3 : D.adj x' y = true
        · exact False.elim (hfree ⟨3, by omega, le_rfl, y, ⟨z, h1, x', h2, y, h3, rfl⟩⟩)
        all_goals simp [h1, h2, h3]; try norm_num
      have hlhs_eq : ∑ z ∈ O, ∑ x' ∈ S, wt z * wt x' *
            ((if D.adj y z = true then (1 : ℝ) else 0) +
             (if D.adj z x' = true then 1 else 0) +
             (if D.adj x' y = true then 1 else 0)) = oy * g + E_OS + x * sy := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        have hA : ∑ z ∈ O, ∑ x' ∈ S, wt z * wt x' * (if D.adj y z = true then (1 : ℝ) else 0) = oy * g := by
          dsimp only [oy, g]; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x' _ => by split_ifs <;> ring
        have hB : ∑ z ∈ O, ∑ x' ∈ S, wt z * wt x' * (if D.adj z x' = true then (1 : ℝ) else 0) = E_OS := by
          dsimp only [E_OS]; exact Finset.sum_congr rfl fun z _ =>
            Finset.sum_congr rfl fun x' _ => by split_ifs <;> ring
        have hC : ∑ z ∈ O, ∑ x' ∈ S, wt z * wt x' * (if D.adj x' y = true then (1 : ℝ) else 0) = x * sy := by
          dsimp only [x, sy]; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x' _ => by split_ifs <;> ring
        rw [hA, hB, hC]
      rw [hlhs_eq] at hsum3
      have hdiv := div_le_div_of_nonneg_right hsum3 (mul_pos hx_pos hg_pos).le
      dsimp only [p_OS]
      have hrew : (oy * g + E_OS + x * sy) / (x * g) = oy / x + E_OS / (x * g) + sy / g := by
        field_simp [hx_pos.ne', hg_pos.ne']
      rw [hrew, mul_div_cancel_right₀ _ (mul_pos hx_pos hg_pos).ne'] at hdiv
      exact hdiv
    -- Out-degree at `y ∈ I`: `oy ≥ 1 - w0 - dI_out y - (g - sy) - r`!
    have hoy_ge : 1 - w0 - dI_out y - (g - sy) - r ≤ oy := by
      have h1 : 1 ≤ ∑ w ∈ D.outNbrs y, wt w := by
        have : ∑ w ∈ D.outNbrs y, wt w = wOutDeg D w y / d := by dsimp only [wt, wOutDeg]; rw [← Finset.sum_div]
        rw [this]; exact (one_le_div hd).mpr (hdeg y)
      have hsplit : ∑ w ∈ D.outNbrs y, wt w ≤ w0 + dI_out y + oy + (g - sy) + r := by
        have hpart : ∑ w ∈ D.outNbrs y, wt w =
            (∑ w : Fin n, if D.adj y w = true then wt w else 0) := by
          rw [← Finset.sum_filter]; rfl
        have hpart2 : ∑ w : Fin n, (if D.adj y w = true then wt w else 0) =
            (if D.adj y vstar = true then wt vstar else 0) +
            (∑ w ∈ I, if D.adj y w = true then wt w else 0) +
            (∑ w ∈ O, if D.adj y w = true then wt w else 0) +
            (∑ w ∈ S, if D.adj y w = true then wt w else 0) +
            (∑ w ∈ R, if D.adj y w = true then wt w else 0) := by
          have huniv : (Finset.univ : Finset (Fin n)) = insert vstar (I ∪ O ∪ S) ∪ R := by
            ext u; simp only [R, Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]; tauto
          have hdisj1 : Disjoint (I ∪ O) S := Finset.disjoint_union_left.mpr ⟨hdisj_IS, hdisj_OS⟩
          have hdisjR : Disjoint (insert vstar (I ∪ O ∪ S)) R := Finset.disjoint_sdiff.mono_left Subset.rfl
          conv_lhs => rw [huniv]
          rw [Finset.sum_union hdisjR, Finset.sum_insert hv_not, Finset.sum_union hdisj1,
              Finset.sum_union hdisj_IO]
          ring
        have hS_le : (∑ x' ∈ S, if D.adj y x' = true then wt x' else 0) ≤ g - sy := by
          dsimp only [g, sy]; rw [← Finset.sum_sub_distrib]
          refine Finset.sum_le_sum fun x' _ => ?_
          by_cases h1 : D.adj y x' = true
          · have h2 : D.adj x' y = false := D.antisymm y x' h1
            simp [h1, h2]
          · by_cases h2 : D.adj x' y = true <;> simp [h1, h2, (hwt_pos x').le]
        have hR_le : (∑ z ∈ R, if D.adj y z = true then wt z else 0) ≤ r :=
          Finset.sum_le_sum fun z _ => by split_ifs <;> [exact le_rfl; exact (hwt_pos z).le]
        have hv_le : (if D.adj y vstar = true then wt vstar else 0) ≤ w0 := by
          split_ifs <;> [exact le_rfl; exact hw0_pos.le]
        rw [hpart, hpart2]; dsimp only [dI_out, oy]; linarith
      linarith
    -- Stationarity at `y ∈ I`: `q y ≤ dIu_in y + sy` (every in-neighbor of `y` lies in `I ∪ S`!)!
    have hsy_ge : q y - dIu_in y ≤ sy := by
      have h1 : q y ≤ ∑ x' ∈ D.inNbrs y, u_vec x' := by
        rw [hstat_q y]
        have hge : 1 ≤ wOutDeg D w y / d := (one_le_div hd).mpr (hdeg y)
        nlinarith [hq_pos y]
      have hsub : D.inNbrs y ⊆ I ∪ S := fun x' hx' => by
        by_cases hxI : x' ∈ I
        · exact Finset.mem_union_left _ hxI
        · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (D.cumBall_eq_true_iff 2 x' vstar).mpr ⟨2, by omega, le_rfl,
              ⟨y, (Finset.mem_filter.mp hx').2, vstar, (Finset.mem_filter.mp hyI).2, rfl⟩⟩⟩, hxI⟩)
      have h2 : ∑ x' ∈ D.inNbrs y, u_vec x' ≤ dIu_in y + sy := by
        have hpart : D.inNbrs y = (D.inNbrs y ∩ I) ∪ (D.inNbrs y ∩ S) := by
          ext x'; simp only [Finset.mem_union, Finset.mem_inter]
          exact ⟨fun hx => by rcases Finset.mem_union.mp (hsub hx) with h | h; exact Or.inl ⟨hx, h⟩; exact Or.inr ⟨hx, h⟩,
                 by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h⟩
        rw [hpart, Finset.sum_union (hdisj_IS.mono Finset.inter_subset_right Finset.inter_subset_right)]
        have hI_eq : ∑ x' ∈ D.inNbrs y ∩ I, u_vec x' = dIu_in y := by
          dsimp only [dIu_in]; rw [← Finset.sum_filter]; congr 1; ext x'
          simp only [Finset.mem_inter, OrientedDigraph.inNbrs, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        have hS_le : ∑ x' ∈ D.inNbrs y ∩ S, u_vec x' ≤ sy := by
          dsimp only [sy]; rw [← Finset.sum_filter]
          have heq : S.filter (fun x' => D.adj x' y = true) = D.inNbrs y ∩ S := by
            ext x'; simp only [Finset.mem_inter, OrientedDigraph.inNbrs, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
          rw [heq]
          exact Finset.sum_le_sum fun x' _ => by dsimp only [u_vec]; nlinarith [hwt_pos x', hq_le1 x']
        linarith
      linarith
    -- Multiply `pt3` by `x * g > 0` and substitute `hp_OS_ge`, `hoy_ge`, `hsy_ge`!
    have hmul := mul_le_mul_of_nonneg_left (show oy / x + (1 - r - x / 4) / g + sy / g ≤ 2 by linarith)
      (mul_pos hx_pos hg_pos).le
    have hrew : x * g * (oy / x + (1 - r - x / 4) / g + sy / g) = g * oy + x * (1 - r - x / 4) + x * sy := by
      field_simp [hx_pos.ne', hg_pos.ne']
    rw [hrew] at hmul
    dsimp only [Cval]; nlinarith
  -- Step 5: Multiply by `u_y`, sum over `I`, apply Cauchy–Schwarz & Lemma 4.2!
  have hcs_I : x ^ 2 / (x + e) ≤ ∑ y ∈ I, u_vec y * q y := by
    have hnn : 0 ≤ ∑ y ∈ I, ∑ y' ∈ I, wt y * wt y' * (q y - q y') ^ 2 :=
      Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun y' _ =>
        mul_nonneg (mul_nonneg (hwt_pos y).le (hwt_pos y').le) (sq_nonneg _)
    have hexp : ∑ y ∈ I, ∑ y' ∈ I, wt y * wt y' * (q y - q y') ^ 2 =
        2 * a * (∑ y ∈ I, u_vec y * q y) - 2 * x ^ 2 := by
      have hpt : ∀ y y' : Fin n, wt y * wt y' * (q y - q y') ^ 2 =
          (u_vec y * q y) * wt y' + wt y * (u_vec y' * q y') - 2 * (u_vec y * u_vec y') := fun y y' => by
        dsimp only [u_vec]; ring
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [hsum_uI]; dsimp only [a]; ring
    have hxe : x + e = a := by dsimp [e]; ring
    rw [hxe, div_le_iff₀ ha_pos]; linarith
  have hlem42_I : (x + g) * (∑ y ∈ I, u_vec y * dIu_in y) + g * (∑ y ∈ I, u_vec y * dI_out y) ≤
      ((x + 2 * g) * x + g * e) ^ 2 / (4 * (x + 2 * g)) := by
    let GI : OrientedDigraph I.card :=
      { adj := fun i j => D.adj (I.equivFin.symm i).1 (I.equivFin.symm j).1
        irrefl := fun _ => D.irrefl _
        antisymm := fun _ _ h => D.antisymm _ _ h }
    have hsb := shifted_bilinear_motzkin_straus_k3free GI (hk3_of_tt I htt_I)
      (fun i => u_vec (I.equivFin.symm i).1) (fun i => δ_vec (I.equivFin.symm i).1)
      (fun i => (hu_pos _).le) (fun i => hδ_nn _) (by linarith : 0 < x + 2 * g) hg_pos.le
    have hsu : ∑ i : Fin I.card, u_vec (I.equivFin.symm i).1 = x := by
      rw [Equiv.sum_comp I.equivFin.symm (fun y : I => u_vec y.1), Finset.sum_coe_sort I u_vec, hsum_uI]
    have hsδ : ∑ i : Fin I.card, δ_vec (I.equivFin.symm i).1 = e := by
      rw [Equiv.sum_comp I.equivFin.symm (fun y : I => δ_vec y.1), Finset.sum_coe_sort I δ_vec]
      dsimp only [δ_vec]; rw [Finset.sum_sub_distrib, hsum_uI]
    have he1 : ∑ y ∈ I, u_vec y * dIu_in y =
        ∑ i : Fin I.card, ∑ j : Fin I.card,
          if GI.adj i j = true then u_vec (I.equivFin.symm i).1 * u_vec (I.equivFin.symm j).1 else 0 := by
      rw [Finset.sum_comm]
      rw [← Finset.sum_coe_sort I, ← Equiv.sum_comp I.equivFin.symm]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [dIu_in]; rw [Finset.mul_sum, ← Finset.sum_coe_sort I, ← Equiv.sum_comp I.equivFin.symm]
      exact Finset.sum_congr rfl fun i _ => by dsimp only [GI]; split_ifs <;> ring
    have he2 : ∑ y ∈ I, u_vec y * dI_out y =
        (∑ i : Fin I.card, ∑ j : Fin I.card,
          if GI.adj i j = true then u_vec (I.equivFin.symm i).1 * u_vec (I.equivFin.symm j).1 else 0) +
        (∑ i : Fin I.card, ∑ j : Fin I.card,
          if GI.adj i j = true then u_vec (I.equivFin.symm i).1 * δ_vec (I.equivFin.symm j).1 else 0) := by
      rw [← Finset.sum_coe_sort I, ← Equiv.sum_comp I.equivFin.symm]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [dI_out]; rw [Finset.mul_sum, ← Finset.sum_coe_sort I, ← Equiv.sum_comp I.equivFin.symm,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by dsimp only [GI, δ_vec]; split_ifs <;> ring
    rw [hsu, hsδ] at hsb
    rw [he1, he2]; linarith
  have hsum_main : (x + g) * (∑ y ∈ I, u_vec y * q y) ≤
      (x + g) * (∑ y ∈ I, u_vec y * dIu_in y) + g * (∑ y ∈ I, u_vec y * dI_out y) + x * Cval := by
    have h1 := Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hpt_I y hy) (hu_pos y).le
    simp_rw [mul_add, Finset.sum_add_distrib] at h1
    have hL : ∑ y ∈ I, u_vec y * ((x + g) * q y) = (x + g) * ∑ y ∈ I, u_vec y * q y := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
    have hR1 : ∑ y ∈ I, u_vec y * ((x + g) * dIu_in y) = (x + g) * ∑ y ∈ I, u_vec y * dIu_in y := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
    have hR2 : ∑ y ∈ I, u_vec y * (g * dI_out y) = g * ∑ y ∈ I, u_vec y * dI_out y := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
    have hR3 : ∑ y ∈ I, u_vec y * Cval = x * Cval := by rw [← Finset.sum_mul, hsum_uI]
    linarith
  have hDelta_nn : 0 ≤ ((x + 2 * g) * x + g * e) ^ 2 / (4 * (x + 2 * g)) + x * Cval -
      (x + g) * x ^ 2 / (x + e) := by
    have h1 : (x + g) * (x ^ 2 / (x + e)) ≤ (x + g) * ∑ y ∈ I, u_vec y * q y :=
      mul_le_mul_of_nonneg_left hcs_I (by linarith)
    have h2 : (x + g) * (x ^ 2 / (x + e)) = (x + g) * x ^ 2 / (x + e) := by ring
    linarith
  -- Step 6: Exact 54-monomial strictly positive polynomial certificate!
  set u : ℝ := x - 1
  set t : ℝ := 3 - a - x - g
  have hu_nn : 0 ≤ u := by linarith
  have ht_nn : 0 ≤ t := by linarith
  have hS1_eq : 2 * u + e + g + t = 1 := by dsimp only [u, e, t]; ring
  have hrw0_eq : r + w0 = (Stot - 3) + t := by linarith [hStot_eq]
  set C0 : ℝ := g * (g + t - 1) + 2 * x * g - x * (1 - t - x / 4)
  have hC_split : Cval = C0 + (x + g) * (Stot - 3) - x * w0 := by
    have hr_eq : r = (Stot - 3) + t - w0 := by linarith [hrw0_eq]
    dsimp only [Cval, C0]; rw [hr_eq]; ring
  have hg_le_x : g ≤ x := by linarith
  exact poly54_final_step w0 x g e u t C0 Cval Stot hw0_pos hx_pos he_nn hg_nn ht_nn hu_nn
    hg_le_x (by dsimp only [u]; ring) hS1_eq rfl hC_split hDelta_nn

/-- **Theorem 4.3A (`V81` — 1-Line `π`-Invariant Kernel Entropy Decomposition `INV-ENT` &
    4-Line `TT-Free` `QFree(3)` `H(π) ≥ log(3 δ⁺ + 1)` Closure):**
    1. For ANY positive probability distribution `π` and ANY row-stochastic kernel `Q` leaving `π`
       invariant (`πᵀ Q = πᵀ`): `H(π) = ∑_v π_v H(Q(v, ·)) + ∑_v π_v D_KL(Q(v, ·) || π) ≥ ∑_v π_v H(Q(v, ·))`.
    2. For ANY finite `TT`-free `QFree(3)` digraph `D` with `δ⁺ ≥ d ≥ 1` and positive stationary
       distribution `π` for the simple random walk `rwMat D`: `H(π) ≥ log(3 d + 1)`! -/
theorem pi_invariant_kernel_entropy_lb {n : ℕ}
    (π : Fin n → ℝ) (hπ_pos : ∀ i, 0 < π i) (hπ_sum : ∑ i, π i = 1)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : IsRowStochastic Q) (hstat : IsStationaryFor π Q) :
    shannonEntropy π =
      (∑ v : Fin n, π v * shannonEntropy (Q v)) + (∑ v : Fin n, π v * klDiv (Q v) π) ∧
    (∑ v : Fin n, π v * shannonEntropy (Q v)) ≤ shannonEntropy π := by
  have hid : shannonEntropy π =
      (∑ v : Fin n, π v * shannonEntropy (Q v)) + (∑ v : Fin n, π v * klDiv (Q v) π) := by
    unfold shannonEntropy klDiv
    simp_rw [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
    have hpt : ∀ v : Fin n, -(∑ j : Fin n, π v * (Q v j * Real.log (Q v j))) +
        (∑ j : Fin n, π v * (Q v j * Real.log (Q v j / π j))) =
        -(∑ j : Fin n, π v * Q v j * Real.log (π j)) := fun v => by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h0 : Q v j = 0
      · simp [h0]
      · have hpos : 0 < Q v j := lt_of_le_of_ne (hQ.1 v j) (Ne.symm h0)
        rw [Real.log_div hpos.ne' (hπ_pos j).ne']; ring
    have hneg1 : -∑ x : Fin n, ∑ i : Fin n, π x * (Q x i * Real.log (Q x i)) =
        ∑ x : Fin n, -(∑ i : Fin n, π x * (Q x i * Real.log (Q x i))) := by
      rw [Finset.sum_neg_distrib]
    rw [hneg1, ← Finset.sum_add_distrib]
    simp_rw [hpt, Finset.sum_neg_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, hstat j]
  have hkl_nn : 0 ≤ ∑ v : Fin n, π v * klDiv (Q v) π :=
    Finset.sum_nonneg fun v _ => mul_nonneg (hπ_pos v).le (klDiv_nonneg ⟨hQ.1 v, hQ.2 v⟩ hπ_pos hπ_sum)
  exact ⟨hid, by linarith⟩

/-- Helper: `log y ≤ (1/2) * (y - 1 / y)` for all `y ≥ 1` (2-line MVT proof!). -/
private lemma log_le_half_sub_inv {y : ℝ} (hy : 1 ≤ y) : Real.log y ≤ (1 / 2 : ℝ) * (y - y⁻¹) := by
  let f : ℝ → ℝ := fun t => (1 / 2 : ℝ) * (t - t⁻¹) - Real.log t
  have hmono : MonotoneOn f (Set.Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
    · refine ContinuousOn.sub ?_ (Real.continuousOn_log.mono fun t ht => ne_of_gt (lt_of_lt_of_le zero_lt_one ht))
      refine ContinuousOn.mul continuousOn_const (ContinuousOn.sub continuousOn_id ?_)
      exact continuousOn_inv₀.mono fun t ht => ne_of_gt (lt_of_lt_of_le zero_lt_one ht)
    · intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (interior_subset ht)
      exact (((differentiableAt_id.sub (differentiableAt_inv ht_pos.ne')).const_mul _).sub
        (Real.differentiableAt_log ht_pos.ne')).differentiableWithinAt
    · intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (interior_subset ht)
      have hd : HasDerivAt f ((1 / 2 : ℝ) * (1 + t⁻¹ ^ 2) - t⁻¹) t := by
        have h1 : HasDerivAt (fun x => x - x⁻¹) (1 - -(t ^ 2)⁻¹) t :=
          (hasDerivAt_id t).sub (hasDerivAt_inv ht_pos.ne')
        have h2 := (h1.const_mul (1 / 2 : ℝ)).sub (Real.hasDerivAt_log ht_pos.ne')
        convert h2 using 1; field_simp [ht_pos.ne']; ring
      rw [hd.deriv]
      have hsq : (1 / 2 : ℝ) * (1 + t⁻¹ ^ 2) - t⁻¹ = (1 / 2 : ℝ) * (1 - t⁻¹) ^ 2 := by ring
      rw [hsq]; positivity
  have h0 : f 1 = 0 := by simp [f]
  have hle := hmono (Set.mem_Ici.mpr le_rfl) hy hy
  rw [h0] at hle; dsimp only [f] at hle; linarith

/-- Helper: `2 * (y - 1) / (y + 1) ≤ log y` for all `y ≥ 1` (3-line MVT proof!). -/
private lemma two_sub_div_add_le_log {y : ℝ} (hy : 1 ≤ y) :
    2 * (y - 1) / (y + 1) ≤ Real.log y := by
  let f : ℝ → ℝ := fun t => Real.log t - 2 * (t - 1) / (t + 1)
  have hmono : MonotoneOn f (Set.Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
    · refine (Real.continuousOn_log.mono fun t ht => ne_of_gt (lt_of_lt_of_le zero_lt_one ht)).sub ?_
      exact ((continuousOn_id.sub continuousOn_const).const_mul 2).div
        (continuousOn_id.add continuousOn_const) fun t ht => by
          have : (1 : ℝ) ≤ t := ht; linarith
    · intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (interior_subset ht)
      exact ((Real.differentiableAt_log ht_pos.ne').sub
        (((differentiableAt_id.sub (differentiableAt_const (1 : ℝ))).const_mul (2 : ℝ)).div
          (differentiableAt_id.add (differentiableAt_const (1 : ℝ))) (by dsimp; linarith))).differentiableWithinAt
    · intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (interior_subset ht)
      have ht1_ne : t + 1 ≠ 0 := by linarith
      have hd : HasDerivAt f (t⁻¹ - 4 / (t + 1) ^ 2) t := by
        have hnum : HasDerivAt (fun x => 2 * (x - 1)) 2 t := by
          simpa using ((hasDerivAt_id t).sub_const 1).const_mul 2
        have hden : HasDerivAt (fun x => x + 1) 1 t := by simpa using (hasDerivAt_id t).add_const 1
        have hdiv := hnum.div hden ht1_ne
        have hsub := (Real.hasDerivAt_log ht_pos.ne').sub hdiv
        convert hsub using 1; field_simp [ht_pos.ne', ht1_ne]; ring
      rw [hd.deriv]
      have hsq : t⁻¹ - 4 / (t + 1) ^ 2 = (t - 1) ^ 2 / (t * (t + 1) ^ 2) := by
        field_simp [ht_pos.ne', ht1_ne]; ring
      rw [hsq]; positivity
  have h0 : f 1 = 0 := by simp [f]
  have hle := hmono (Set.mem_Ici.mpr le_rfl) hy hy
  rw [h0] at hle; dsimp only [f] at hle; linarith

/-- Helper: `t ↦ t * log ((2t + 1) / (2t - 1))` is antitone on `[1, ∞)` (Midpoint Chebyshev monotonicity!). -/
private lemma antitone_mul_log_midpoint :
    AntitoneOn (fun t : ℝ => t * Real.log ((2 * t + 1) / (2 * t - 1))) (Set.Ici 1) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 1) ?_ ?_ ?_
  · refine continuousOn_id.mul (Real.continuousOn_log.comp ?_ ?_)
    · exact ((continuousOn_const.mul continuousOn_id).add continuousOn_const).div
        ((continuousOn_const.mul continuousOn_id).sub continuousOn_const) fun t ht => by
          have : (1 : ℝ) ≤ t := ht; linarith
    · intro t ht; have : (1 : ℝ) ≤ t := ht
      exact ne_of_gt (div_pos (by linarith) (by linarith))
  · intro t ht
    have ht1 : (1 : ℝ) ≤ t := interior_subset ht
    have hq_pos : 0 < (2 * t + 1) / (2 * t - 1) := div_pos (by linarith) (by linarith)
    exact (differentiableAt_id.mul
      ((Real.differentiableAt_log hq_pos.ne').comp t
        ((((differentiableAt_id.const_mul (2 : ℝ)).add (differentiableAt_const (1 : ℝ))).div
          ((differentiableAt_id.const_mul (2 : ℝ)).sub (differentiableAt_const (1 : ℝ))) (by dsimp; linarith))))).differentiableWithinAt
  · intro t ht
    have ht1 : (1 : ℝ) ≤ t := interior_subset ht
    have h2m : 2 * t - 1 ≠ 0 := by linarith
    have h2p : 2 * t + 1 ≠ 0 := by linarith
    have hy_ge1 : 1 ≤ (2 * t + 1) / (2 * t - 1) := by rw [one_le_div (by linarith)]; linarith
    have hd : HasDerivAt (fun x => x * Real.log ((2 * x + 1) / (2 * x - 1)))
        (Real.log ((2 * t + 1) / (2 * t - 1)) - 4 * t / ((2 * t + 1) * (2 * t - 1))) t := by
      have h1 : HasDerivAt (fun x => (2 * x + 1) / (2 * x - 1)) (-4 / (2 * t - 1) ^ 2) t := by
        have ha : HasDerivAt (fun x => 2 * x + 1) 2 t := by simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).add_const 1
        have hb : HasDerivAt (fun x => 2 * x - 1) 2 t := by simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const 1
        have hdiv := ha.div hb h2m
        convert hdiv using 1; ring
      have hlog := h1.log (div_pos (by linarith) (by linarith)).ne'
      have hmul : HasDerivAt (fun x => x * Real.log ((2 * x + 1) / (2 * x - 1)))
          (1 * Real.log ((2 * t + 1) / (2 * t - 1)) + t * (-4 / (2 * t - 1) ^ 2 / ((2 * t + 1) / (2 * t - 1)))) t :=
        (hasDerivAt_id t).mul hlog
      convert hmul using 1; field_simp [h2m, h2p]; ring
    rw [hd.deriv]
    have hhalf := log_le_half_sub_inv hy_ge1
    have heq : (1 / 2 : ℝ) * ((2 * t + 1) / (2 * t - 1) - ((2 * t + 1) / (2 * t - 1))⁻¹) =
        4 * t / ((2 * t + 1) * (2 * t - 1)) := by field_simp [h2m, h2p]; ring
    linarith

/-- Helper: `λ ↦ (1 + c / λ) * log λ` is monotone on `[1, ∞)` for ALL `c ∈ [0, 1]`! -/
private lemma monotone_one_add_div_mul_log {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    MonotoneOn (fun lam : ℝ => (1 + c / lam) * Real.log lam) (Set.Ici 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
  · refine (continuousOn_const.add (continuousOn_const.div continuousOn_id fun t ht =>
      ne_of_gt (lt_of_lt_of_le zero_lt_one ht))).mul
      (Real.continuousOn_log.mono fun t ht => ne_of_gt (lt_of_lt_of_le zero_lt_one ht))
  · intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (interior_subset ht)
    exact (((differentiableAt_const 1).add ((differentiableAt_const c).div differentiableAt_id ht_pos.ne')).mul
      (Real.differentiableAt_log ht_pos.ne')).differentiableWithinAt
  · intro t ht
    have ht1 : 1 ≤ t := interior_subset ht
    have ht_pos : 0 < t := by linarith
    have hd : HasDerivAt (fun x => (1 + c / x) * Real.log x)
        ((t + c * (1 - Real.log t)) / t ^ 2) t := by
      have h1 : HasDerivAt (fun x => 1 + c / x) (-c / t ^ 2) t := by
        have hinv := (hasDerivAt_inv ht_pos.ne').const_mul c
        have hadd : HasDerivAt (fun y : ℝ => 1 + c * y⁻¹) (c * -(t ^ 2)⁻¹) t := hinv.const_add (1 : ℝ)
        have hfun : (fun x : ℝ => 1 + c * x⁻¹) = (fun x : ℝ => 1 + c / x) := funext fun x => by ring
        rw [hfun] at hadd
        convert hadd using 1; field_simp [ht_pos.ne']
      have h2 := h1.mul (Real.hasDerivAt_log ht_pos.ne')
      convert h2 using 1; field_simp [ht_pos.ne']; ring
    rw [hd.deriv]
    have hlog := Real.log_le_sub_one_of_pos ht_pos
    have hnum : 0 ≤ t + c * (1 - Real.log t) := by nlinarith
    exact div_nonneg hnum (sq_nonneg t)

private lemma midpoint_ratio_eq (x : ℝ) (hx : 1 ≤ x) :
    (x + 1 / 2) / (x - 1 / 2) = (2 * x + 1) / (2 * x - 1) := by
  field_simp [(show x - 1 / 2 ≠ 0 by linarith), (show 2 * x - 1 ≠ 0 by linarith)]

private lemma ttBlowup_regime1_poly_nonneg (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let s : ℝ := a + 2
    let D : ℝ := a + b + 4
    let cD : ℝ := 3 * D / (3 * D + 1)
    let lam_ub : ℝ := (2 * D + s + 1) / (2 * D + 2)
    let v_ub : ℝ := (3 * D * s - D + s + 1) / (s * (2 * D + s + 1))
    let lam_cs : ℝ := 2 * (D + s) / (2 * D + s + 1)
    let T : ℝ := (D + s) ^ 2 / ((D + 1 / 2) * (D + s + 1 / 2))
    0 ≤ -(1 - cD / lam_ub) * (v_ub - 1) +
        (1 + cD / lam_cs) * (2 * (lam_cs - 1) / (lam_cs + 1)) - (1 / 2 : ℝ) * (T - 1) := by
  intro s D cD lam_ub v_ub lam_cs T
  have hs_pos : 0 < s := by dsimp [s]; linarith
  have hD_pos : 0 < D := by dsimp [D]; linarith
  have hden_pos : 0 < 2 * s * (3 * D + 1) * (2 * D + s + 1) ^ 2 *
      (D + s) * (4 * D + 3 * s + 1) * (2 * D + 1) * (2 * D + 2 * s + 1) := by positivity
  have hid : (2 * s * (3 * D + 1) * (2 * D + s + 1) ^ 2 *
        (D + s) * (4 * D + 3 * s + 1) * (2 * D + 1) * (2 * D + 2 * s + 1)) *
      (-(1 - cD / lam_ub) * (v_ub - 1) +
        (1 + cD / lam_cs) * (2 * (lam_cs - 1) / (lam_cs + 1)) - (1 / 2 : ℝ) * (T - 1)) =
      840 * a ^ 7 * b + 3432 * a ^ 7 + 2748 * a ^ 6 * b ^ 2 + 29454 * a ^ 6 * b +
      72264 * a ^ 6 + 3564 * a ^ 5 * b ^ 3 + 63998 * a ^ 5 * b ^ 2 + 361189 * a ^ 5 * b +
      638534 * a ^ 5 + 2304 * a ^ 4 * b ^ 4 + 60444 * a ^ 4 * b ^ 3 + 560757 * a ^ 4 * b ^ 2 +
      2193642 * a ^ 4 * b + 3056136 * a ^ 4 + 744 * a ^ 3 * b ^ 5 + 27584 * a ^ 3 * b ^ 4 +
      376206 * a ^ 3 * b ^ 3 + 2410893 * a ^ 3 * b ^ 2 + 7332992 * a ^ 3 * b +
      8504868 * a ^ 3 + 96 * a ^ 2 * b ^ 6 + 5592 * a ^ 2 * b ^ 5 + 111756 * a ^ 2 * b ^ 4 +
      1071210 * a ^ 2 * b ^ 3 + 5373301 * a ^ 2 * b ^ 2 + 13587500 * a ^ 2 * b +
      13638280 * a ^ 2 + 320 * a * b ^ 6 + 11880 * a * b ^ 5 + 177460 * a * b ^ 4 +
      1373110 * a * b ^ 3 + 5821609 * a * b ^ 2 + 12838371 * a * b + 11504958 * a +
      224 * b ^ 6 + 6984 * b ^ 5 + 90056 * b ^ 4 + 614058 * b ^ 3 + 2332046 * b ^ 2 +
      4669548 * b + 3844152 := by
    dsimp only [cD, lam_ub, v_ub, lam_cs, T]
    have hd1 : (3 * D + 1) ≠ 0 := by linarith
    have hd2 : (2 * D + s + 1) ≠ 0 := by linarith
    have hd3 : (2 * D + 2) ≠ 0 := by linarith
    have hd4 : (D + s) ≠ 0 := by linarith
    have hd5 : (2 * (D + s) / (2 * D + s + 1) + 1) ≠ 0 := by positivity
    have hd6 : (D + 1 / 2) ≠ 0 := by linarith
    have hd7 : (D + s + 1 / 2) ≠ 0 := by linarith
    field_simp [hs_pos.ne', hd1, hd2, hd3, hd4, hd5, hd6, hd7]
    dsimp only [s, D]; ring
  have hpos_rhs : 0 ≤ (2 * s * (3 * D + 1) * (2 * D + s + 1) ^ 2 *
        (D + s) * (4 * D + 3 * s + 1) * (2 * D + 1) * (2 * D + 2 * s + 1)) *
      (-(1 - cD / lam_ub) * (v_ub - 1) +
        (1 + cD / lam_cs) * (2 * (lam_cs - 1) / (lam_cs + 1)) - (1 / 2 : ℝ) * (T - 1)) := by
    rw [hid]; positivity
  exact nonneg_of_mul_nonneg_right hpos_rhs hden_pos

private lemma ttBlowup_regime3A1_poly_nonneg (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hyz : 0 < y + z) :
    let D : ℝ := 1 + x
    let s : ℝ := (y * (3 * (1 + x) + 1) + z * (5 * (1 + x))) / (y + z)
    (3 * D + 1) * (2 * D + s + 1) ^ 5 ≤ 16 * (D + s) ^ 4 * (2 * D + 1) ^ 2 := by
  intro D s
  have hid : (y + z) ^ 5 * (16 * (D + s) ^ 4 * (2 * D + 1) ^ 2 - (3 * D + 1) * (2 * D + s + 1) ^ 5) =
      7009 * x ^ 6 * y ^ 5 + 49063 * x ^ 6 * y ^ 4 * z + 135738 * x ^ 6 * y ^ 3 * z ^ 2 +
      185118 * x ^ 6 * y ^ 2 * z ^ 3 + 124053 * x ^ 6 * y * z ^ 4 + 32523 * x ^ 6 * z ^ 5 +
      52947 * x ^ 5 * y ^ 5 + 362928 * x ^ 5 * y ^ 4 * z + 983986 * x ^ 5 * y ^ 3 * z ^ 2 +
      1317164 * x ^ 5 * y ^ 2 * z ^ 3 + 868787 * x ^ 5 * y * z ^ 4 + 225260 * x ^ 5 * z ^ 5 +
      164974 * x ^ 4 * y ^ 5 + 1105930 * x ^ 4 * y ^ 4 * z + 2934358 * x ^ 4 * y ^ 3 * z ^ 2 +
      3848894 * x ^ 4 * y ^ 2 * z ^ 3 + 2492948 * x ^ 4 * y * z ^ 4 + 636896 * x ^ 4 * z ^ 5 +
      270870 * x ^ 3 * y ^ 5 + 1773564 * x ^ 3 * y ^ 4 * z + 4599094 * x ^ 3 * y ^ 3 * z ^ 2 +
      5902232 * x ^ 3 * y ^ 2 * z ^ 3 + 3746816 * x ^ 3 * y * z ^ 4 + 940544 * x ^ 3 * z ^ 5 +
      246525 * x ^ 2 * y ^ 5 + 1574535 * x ^ 2 * y ^ 4 * z + 3985544 * x ^ 2 * y ^ 3 * z ^ 2 +
      4998208 * x ^ 2 * y ^ 2 * z ^ 3 + 3105280 * x ^ 2 * y * z ^ 4 + 764416 * x ^ 2 * z ^ 5 +
      117479 * x * y ^ 5 + 730940 * x * y ^ 4 * z + 1804160 * x * y ^ 3 * z ^ 2 +
      2209024 * x * y ^ 2 * z ^ 3 + 1341952 * x * y * z ^ 4 + 323584 * x * z ^ 5 +
      22772 * y ^ 5 + 137840 * y ^ 4 * z + 331520 * y ^ 3 * z ^ 2 + 396160 * y ^ 2 * z ^ 3 +
      235264 * y * z ^ 4 + 55552 * z ^ 5 := by
    dsimp only [D, s]; field_simp [hyz.ne']; ring
  have hpos : 0 ≤ (y + z) ^ 5 * (16 * (D + s) ^ 4 * (2 * D + 1) ^ 2 - (3 * D + 1) * (2 * D + s + 1) ^ 5) := by
    rw [hid]; positivity
  have hnn := nonneg_of_mul_nonneg_right hpos (pow_pos hyz 5)
  linarith

private lemma ttBlowup_regime3A2_poly_nonneg (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hyz : 0 < y + z) :
    let D : ℝ := 1 + x
    let s : ℝ := (y * (5 * (1 + x) + 1) + z * (14 * (1 + x))) / (y + z)
    (3 * D + 1) ^ 2 * (2 * D + s + 1) ^ 6 ≤ 32 * (D + s) ^ 5 * (2 * D + 1) ^ 3 := by
  intro D s
  have hid : (y + z) ^ 6 * (32 * (D + s) ^ 5 * (2 * D + 1) ^ 3 - (3 * D + 1) ^ 2 * (2 * D + s + 1) ^ 6) =
      x ^ 8 * (931815 * y ^ 6 + 12352608 * y ^ 5 * z + 66320640 * y ^ 4 * z ^ 2 +
        182568960 * y ^ 3 * z ^ 3 + 266319360 * y ^ 2 * z ^ 4 + 186838272 * y * z ^ 5 + 43405056 * z ^ 6) +
      x ^ 7 * (9578334 * y ^ 6 + 126046278 * y ^ 5 * z + 672786720 * y ^ 4 * z ^ 2 +
        1846855680 * y ^ 3 * z ^ 3 + 2703674880 * y ^ 2 * z ^ 4 + 1932955776 * y * z ^ 5 + 481554048 * z ^ 6) +
      x ^ 6 * (42867497 * y ^ 6 + 559479090 * y ^ 5 * z + 2965036665 * y ^ 4 * z ^ 2 +
        8100736960 * y ^ 3 * z ^ 3 + 11861967360 * y ^ 2 * z ^ 4 + 8580833472 * y * z ^ 5 + 2237963456 * z ^ 6) +
      x ^ 5 * (109096236 * y ^ 6 + 1410996300 * y ^ 5 * z + 7416128820 * y ^ 4 * z ^ 2 +
        20132426580 * y ^ 3 * z ^ 3 + 29409017280 * y ^ 2 * z ^ 4 + 21411721056 * y * z ^ 5 + 5757201888 * z ^ 6) +
      x ^ 4 * (172672185 * y ^ 6 + 2211486180 * y ^ 5 * z + 11516151750 * y ^ 4 * z ^ 2 +
        31020036900 * y ^ 3 * z ^ 3 + 45106310025 * y ^ 2 * z ^ 4 + 32919422880 * y * z ^ 5 + 9031086240 * z ^ 6) +
      x ^ 3 * (174028750 * y ^ 6 + 2205752446 * y ^ 5 * z + 11370408780 * y ^ 4 * z ^ 2 +
        30353766620 * y ^ 3 * z ^ 3 + 43858325670 * y ^ 2 * z ^ 4 + 31985828934 * y * z ^ 5 + 8887780832 * z ^ 6) +
      x ^ 2 * (109054503 * y ^ 6 + 1367187786 * y ^ 5 * z + 6971486265 * y ^ 4 * z ^ 2 +
        18426133260 * y ^ 3 * z ^ 3 + 26417863785 * y ^ 2 * z ^ 4 + 19206217482 * y * z ^ 5 + 5376681111 * z ^ 6) +
      x * (38840904 * y ^ 6 + 481448880 * y ^ 5 * z + 2426977080 * y ^ 4 * z ^ 2 +
        6345954720 * y ^ 3 * z ^ 3 + 9017534520 * y ^ 2 * z ^ 4 + 6523049904 * y * z ^ 5 + 1832497992 * z ^ 6) +
      (6018192 * y ^ 6 + 73738080 * y ^ 5 * z + 367305840 * y ^ 4 * z ^ 2 +
        949527360 * y ^ 3 * z ^ 3 + 1336091760 * y ^ 2 * z ^ 4 + 960243552 * y * z ^ 5 + 269898896 * z ^ 6) := by
    dsimp only [D, s]; field_simp [hyz.ne']; ring
  have hpos : 0 ≤ (y + z) ^ 6 * (32 * (D + s) ^ 5 * (2 * D + 1) ^ 3 - (3 * D + 1) ^ 2 * (2 * D + s + 1) ^ 6) := by
    rw [hid]
    have h8 : 0 ≤ x ^ 8 * (931815 * y ^ 6 + 12352608 * y ^ 5 * z + 66320640 * y ^ 4 * z ^ 2 +
        182568960 * y ^ 3 * z ^ 3 + 266319360 * y ^ 2 * z ^ 4 + 186838272 * y * z ^ 5 + 43405056 * z ^ 6) := by positivity
    have h7 : 0 ≤ x ^ 7 * (9578334 * y ^ 6 + 126046278 * y ^ 5 * z + 672786720 * y ^ 4 * z ^ 2 +
        1846855680 * y ^ 3 * z ^ 3 + 2703674880 * y ^ 2 * z ^ 4 + 1932955776 * y * z ^ 5 + 481554048 * z ^ 6) := by positivity
    have h6 : 0 ≤ x ^ 6 * (42867497 * y ^ 6 + 559479090 * y ^ 5 * z + 2965036665 * y ^ 4 * z ^ 2 +
        8100736960 * y ^ 3 * z ^ 3 + 11861967360 * y ^ 2 * z ^ 4 + 8580833472 * y * z ^ 5 + 2237963456 * z ^ 6) := by positivity
    have h5 : 0 ≤ x ^ 5 * (109096236 * y ^ 6 + 1410996300 * y ^ 5 * z + 7416128820 * y ^ 4 * z ^ 2 +
        20132426580 * y ^ 3 * z ^ 3 + 29409017280 * y ^ 2 * z ^ 4 + 21411721056 * y * z ^ 5 + 5757201888 * z ^ 6) := by positivity
    have h4 : 0 ≤ x ^ 4 * (172672185 * y ^ 6 + 2211486180 * y ^ 5 * z + 11516151750 * y ^ 4 * z ^ 2 +
        31020036900 * y ^ 3 * z ^ 3 + 45106310025 * y ^ 2 * z ^ 4 + 32919422880 * y * z ^ 5 + 9031086240 * z ^ 6) := by positivity
    have h3 : 0 ≤ x ^ 3 * (174028750 * y ^ 6 + 2205752446 * y ^ 5 * z + 11370408780 * y ^ 4 * z ^ 2 +
        30353766620 * y ^ 3 * z ^ 3 + 43858325670 * y ^ 2 * z ^ 4 + 31985828934 * y * z ^ 5 + 8887780832 * z ^ 6) := by positivity
    have h2 : 0 ≤ x ^ 2 * (109054503 * y ^ 6 + 1367187786 * y ^ 5 * z + 6971486265 * y ^ 4 * z ^ 2 +
        18426133260 * y ^ 3 * z ^ 3 + 26417863785 * y ^ 2 * z ^ 4 + 19206217482 * y * z ^ 5 + 5376681111 * z ^ 6) := by positivity
    have h1 : 0 ≤ x * (38840904 * y ^ 6 + 481448880 * y ^ 5 * z + 2426977080 * y ^ 4 * z ^ 2 +
        6345954720 * y ^ 3 * z ^ 3 + 9017534520 * y ^ 2 * z ^ 4 + 6523049904 * y * z ^ 5 + 1832497992 * z ^ 6) := by positivity
    have h0 : 0 ≤ (6018192 * y ^ 6 + 73738080 * y ^ 5 * z + 367305840 * y ^ 4 * z ^ 2 +
        949527360 * y ^ 3 * z ^ 3 + 1336091760 * y ^ 2 * z ^ 4 + 960243552 * y * z ^ 5 + 269898896 * z ^ 6) := by positivity
    linarith
  have hnn := nonneg_of_mul_nonneg_right hpos (pow_pos hyz 6)
  linarith

/-- Helper: Midpoint Chebyshev entropy lower bound (`Step 4`) in clean 2-variable context! -/
private lemma ttBlowup_midpoint_chebyshev_entropy_lb (D s : ℕ) (hD1 : 1 ≤ D) (hs2 : 2 ≤ s) :
    let Hdiff : ℝ := ∑ j ∈ Finset.range s, (1 : ℝ) / ((D + 1 + j : ℕ) : ℝ)
    let lam : ℝ := ((D + s : ℕ) : ℝ) / (s : ℝ) * Hdiff
    let pa : Fin s → ℝ := fun i => 1 / (((D + s - i.val : ℕ) : ℝ) * Hdiff)
    let T : ℝ := ((D : ℝ) + (s : ℝ)) ^ 2 / (((D : ℝ) + 1 / 2) * ((D : ℝ) + (s : ℝ) + 1 / 2))
    Real.log (lam * (s : ℝ)) - (1 / 2 : ℝ) * Real.log T ≤ shannonEntropy pa := by
  intro Hdiff lam pa T
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hHdiff_pos : 0 < Hdiff := Finset.sum_pos
    (fun j _ => div_pos zero_lt_one (by exact_mod_cast (by omega : 0 < D + 1 + j)))
    ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hpa_ent : shannonEntropy pa =
      Real.log Hdiff + (1 / Hdiff) * ∑ j ∈ Finset.range s, (1 / ((D + 1 + j : ℕ) : ℝ)) * Real.log ((D + 1 + j : ℕ) : ℝ) := by
    unfold shannonEntropy
    have hsum_bij : ∑ i : Fin s, pa i * Real.log (pa i) =
        ∑ j ∈ Finset.range s, (1 / (((D + 1 + j : ℕ) : ℝ) * Hdiff)) * Real.log (1 / (((D + 1 + j : ℕ) : ℝ) * Hdiff)) := by
      refine Finset.sum_bij (fun i _ => s - 1 - i.val)
        (fun i _ => Finset.mem_range.mpr (by have := i.isLt; omega))
        (fun a _ b _ h => Fin.ext (by have := a.isLt; have := b.isLt; omega))
        (fun j hj => ⟨⟨s - 1 - j, by have := Finset.mem_range.mp hj; omega⟩, Finset.mem_univ _,
          by have := Finset.mem_range.mp hj; dsimp; omega⟩)
        (fun i _ => by
          dsimp only [pa]
          have : D + s - i.val = D + 1 + (s - 1 - i.val) := by have := i.isLt; omega
          rw [this])
    rw [hsum_bij]
    have hpt : ∀ j ∈ Finset.range s,
        (1 / (((D + 1 + j : ℕ) : ℝ) * Hdiff)) * Real.log (1 / (((D + 1 + j : ℕ) : ℝ) * Hdiff)) =
        -((1 / ((D + 1 + j : ℕ) : ℝ)) * (Real.log Hdiff / Hdiff) +
          (1 / Hdiff) * ((1 / ((D + 1 + j : ℕ) : ℝ)) * Real.log ((D + 1 + j : ℕ) : ℝ))) := fun j _ => by
      have hk : (0 : ℝ) < ((D + 1 + j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < D + 1 + j)
      rw [Real.log_div one_ne_zero (mul_pos hk hHdiff_pos).ne', Real.log_one, zero_sub,
          Real.log_mul hk.ne' hHdiff_pos.ne']
      field_simp [hk.ne', hHdiff_pos.ne']; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_neg_distrib, neg_neg, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.mul_sum]
    change Hdiff * (Real.log Hdiff / Hdiff) + _ = _
    rw [mul_div_cancel₀ _ hHdiff_pos.ne']
  let kR (j : ℕ) : ℝ := ((D + 1 + j : ℕ) : ℝ)
  let wj (j : ℕ) : ℝ := 1 / kR j
  let uj (j : ℕ) : ℝ := Real.log (kR j + 1 / 2) - Real.log (kR j - 1 / 2)
  let aj (j : ℕ) : ℝ := (1 / 2 : ℝ) * (Real.log (kR j + 1 / 2) + Real.log (kR j - 1 / 2))
  have hk_ge2 : ∀ j : ℕ, (2 : ℝ) ≤ kR j := fun j => by
    dsimp only [kR]; exact_mod_cast (by omega : 2 ≤ D + 1 + j)
  have huj_pos : ∀ j ∈ Finset.range s, 0 < uj j := fun j _ => by
    have hk := hk_ge2 j; dsimp only [uj]
    exact sub_pos.mpr (Real.log_lt_log (by linarith) (by linarith))
  have hlog_ge_a : ∀ j ∈ Finset.range s, aj j ≤ Real.log (kR j) := fun j _ => by
    have hk := hk_ge2 j; dsimp only [aj]
    have h1 : (kR j + 1 / 2) * (kR j - 1 / 2) ≤ (kR j) ^ 2 := by nlinarith
    have h2 := Real.log_le_log (mul_pos (by linarith) (by linarith)) h1
    rw [Real.log_mul (by linarith) (by linarith), Real.log_pow] at h2
    rw [Nat.cast_ofNat] at h2; linarith
  have hcheb : (∑ j ∈ Finset.range s, uj j * aj j) * Hdiff ≤
      (∑ j ∈ Finset.range s, uj j) * (∑ j ∈ Finset.range s, wj j * aj j) := by
    have hmon_a : ∀ p q : ℕ, p ≤ q → aj p ≤ aj q := fun p q hpq => by
      have hp := hk_ge2 p
      have hle : kR p ≤ kR q := by dsimp only [kR]; exact_mod_cast (by omega : D + 1 + p ≤ D + 1 + q)
      dsimp only [aj]
      linarith [Real.log_le_log (by linarith) (by linarith : kR p + 1 / 2 ≤ kR q + 1 / 2),
                Real.log_le_log (by linarith) (by linarith : kR p - 1 / 2 ≤ kR q - 1 / 2)]
    have hmon_wu : ∀ p q : ℕ, p ≤ q → wj p * uj q ≤ wj q * uj p := fun p q hpq => by
      have hp : (1 : ℝ) ≤ kR p := by linarith [hk_ge2 p]
      have hq : (1 : ℝ) ≤ kR q := by linarith [hk_ge2 q]
      have hpqR : kR p ≤ kR q := by dsimp only [kR]; exact_mod_cast (by omega : D + 1 + p ≤ D + 1 + q)
      have hanti := antitone_mul_log_midpoint hp hq hpqR
      have hu_eq : ∀ m : ℕ, 1 ≤ kR m → uj m = Real.log ((2 * kR m + 1) / (2 * kR m - 1)) := fun m hm => by
        dsimp only [uj]
        rw [← Real.log_div (by linarith) (by linarith), midpoint_ratio_eq (kR m) hm]
      rw [hu_eq p hp, hu_eq q hq]
      dsimp only [wj]
      have h1 : 1 / kR p * Real.log ((2 * kR q + 1) / (2 * kR q - 1)) =
          (kR q * Real.log ((2 * kR q + 1) / (2 * kR q - 1))) / (kR p * kR q) := by
        field_simp [(show kR p ≠ 0 by linarith), (show kR q ≠ 0 by linarith)]
      have h2 : 1 / kR q * Real.log ((2 * kR p + 1) / (2 * kR p - 1)) =
          (kR p * Real.log ((2 * kR p + 1) / (2 * kR p - 1))) / (kR p * kR q) := by
        field_simp [(show kR p ≠ 0 by linarith), (show kR q ≠ 0 by linarith)]
      rw [h1, h2]
      exact div_le_div_of_nonneg_right hanti (mul_nonneg (by linarith) (by linarith))
    have hnn : 0 ≤ ∑ i ∈ Finset.range s, ∑ j ∈ Finset.range s,
        (wj i * uj j - wj j * uj i) * (aj i - aj j) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
        rcases le_total i j with hij | hji
        · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hmon_wu i j hij]) (by linarith [hmon_a i j hij])
        · exact mul_nonneg (by linarith [hmon_wu j i hji]) (by linarith [hmon_a j i hji])
    have hexp : ∑ i ∈ Finset.range s, ∑ j ∈ Finset.range s, (wj i * uj j - wj j * uj i) * (aj i - aj j) =
        2 * ((∑ j ∈ Finset.range s, uj j) * (∑ j ∈ Finset.range s, wj j * aj j)) -
        2 * ((∑ j ∈ Finset.range s, uj j * aj j) * Hdiff) := by
      have hpt : ∀ i j : ℕ, (wj i * uj j - wj j * uj i) * (aj i - aj j) =
          (wj i * aj i) * uj j + uj i * (wj j * aj j) -
          (wj i) * (uj j * aj j) - (uj i * aj i) * wj j := fun i j => by ring
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      change (∑ i ∈ Finset.range s, wj i * aj i) * (∑ j ∈ Finset.range s, uj j) +
             (∑ i ∈ Finset.range s, uj i) * (∑ j ∈ Finset.range s, wj j * aj j) -
             Hdiff * (∑ j ∈ Finset.range s, uj j * aj j) -
             (∑ i ∈ Finset.range s, uj i * aj i) * Hdiff = _
      ring
    linarith
  have hsum_u : ∑ j ∈ Finset.range s, uj j = Real.log ((D : ℝ) + (s : ℝ) + 1 / 2) - Real.log ((D : ℝ) + 1 / 2) := by
    have htel := Finset.sum_range_sub (fun j => Real.log (((D + 1 + j : ℕ) : ℝ) - 1 / 2)) s
    have hcongr : ∑ j ∈ Finset.range s, uj j =
        ∑ j ∈ Finset.range s, (Real.log (((D + 1 + (j + 1) : ℕ) : ℝ) - 1 / 2) -
          Real.log (((D + 1 + j : ℕ) : ℝ) - 1 / 2)) :=
      Finset.sum_congr rfl fun j _ => by
        dsimp only [uj, kR]
        have hstep : ((D + 1 + (j + 1) : ℕ) : ℝ) - 1 / 2 = ((D + 1 + j : ℕ) : ℝ) + 1 / 2 := by push_cast; ring
        rw [hstep]
    rw [hcongr, htel]
    have h1 : ((D + 1 + s : ℕ) : ℝ) - 1 / 2 = (D : ℝ) + (s : ℝ) + 1 / 2 := by push_cast; ring
    have h2 : ((D + 1 + 0 : ℕ) : ℝ) - 1 / 2 = (D : ℝ) + 1 / 2 := by push_cast; ring
    rw [h1, h2]
  have hsum_ua : ∑ j ∈ Finset.range s, uj j * aj j =
      (1 / 2 : ℝ) * (Real.log ((D : ℝ) + (s : ℝ) + 1 / 2) + Real.log ((D : ℝ) + 1 / 2)) *
        (∑ j ∈ Finset.range s, uj j) := by
    have htel := Finset.sum_range_sub (fun j => (1 / 2 : ℝ) * (Real.log (((D + 1 + j : ℕ) : ℝ) - 1 / 2)) ^ 2) s
    have hcongr : ∑ j ∈ Finset.range s, uj j * aj j =
        ∑ j ∈ Finset.range s, ((1 / 2 : ℝ) * (Real.log (((D + 1 + (j + 1) : ℕ) : ℝ) - 1 / 2)) ^ 2 -
          (1 / 2 : ℝ) * (Real.log (((D + 1 + j : ℕ) : ℝ) - 1 / 2)) ^ 2) :=
      Finset.sum_congr rfl fun j _ => by
        dsimp only [uj, aj, kR]
        have h1 : ((D + 1 + (j + 1) : ℕ) : ℝ) - 1 / 2 = ((D + 1 + j : ℕ) : ℝ) + 1 / 2 := by push_cast; ring
        rw [h1]; ring
    rw [hcongr, htel, hsum_u]
    have h1 : ((D + 1 + s : ℕ) : ℝ) - 1 / 2 = (D : ℝ) + (s : ℝ) + 1 / 2 := by push_cast; ring
    have h2 : ((D + 1 + 0 : ℕ) : ℝ) - 1 / 2 = (D : ℝ) + 1 / 2 := by push_cast; ring
    rw [h1, h2]; ring
  have hsum_u_pos : 0 < ∑ j ∈ Finset.range s, uj j :=
    Finset.sum_pos huj_pos ⟨0, Finset.mem_range.mpr (by omega)⟩
  have havg_ge : (1 / 2 : ℝ) * (Real.log ((D : ℝ) + (s : ℝ) + 1 / 2) + Real.log ((D : ℝ) + 1 / 2)) ≤
      (1 / Hdiff) * ∑ j ∈ Finset.range s, wj j * Real.log (kR j) := by
    have h1 : (∑ j ∈ Finset.range s, wj j * aj j) ≤ ∑ j ∈ Finset.range s, wj j * Real.log (kR j) :=
      Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hlog_ge_a j hj)
        (div_nonneg zero_le_one (by linarith [hk_ge2 j]))
    rw [hsum_ua] at hcheb
    have h2 : (1 / 2 : ℝ) * (Real.log ((D : ℝ) + (s : ℝ) + 1 / 2) + Real.log ((D : ℝ) + 1 / 2)) * Hdiff ≤
        ∑ j ∈ Finset.range s, wj j * aj j := by nlinarith
    have h3 := div_le_div_of_nonneg_right (h2.trans h1) hHdiff_pos.le
    rw [mul_div_cancel_right₀ _ hHdiff_pos.ne'] at h3
    simpa [one_div, div_eq_mul_inv, mul_comm] using h3
  rw [hpa_ent]
  have hlam_s : lam * (s : ℝ) = ((D : ℝ) + (s : ℝ)) * Hdiff := by
    dsimp only [lam]; rw [Nat.cast_add]; field_simp [hs_pos.ne']
  rw [hlam_s, Real.log_mul (by linarith) hHdiff_pos.ne']
  have hlogT : Real.log T = 2 * Real.log ((D : ℝ) + (s : ℝ)) -
      (Real.log ((D : ℝ) + 1 / 2) + Real.log ((D : ℝ) + (s : ℝ) + 1 / 2)) := by
    dsimp only [T]
    rw [Real.log_div (pow_pos (by linarith) 2).ne' (mul_pos (by linarith) (by linarith)).ne',
        Real.log_pow, Real.log_mul (by linarith) (by linarith)]
    rw [Nat.cast_ofNat]
  rw [hlogT]; dsimp only [wj, kR] at havg_ge; linarith

/-- Helper: Clean telescoping identity for harmonic pairs `(1 / ((D+s-k)(D+s-1-k)))`. -/
private lemma harmonic_pair_telescope (D s : ℕ) (hD : 1 ≤ D) :
    ∑ k : Fin s,
      (1 : ℝ) / (((D + s - k.val : ℕ) : ℝ) * ((D + s - 1 - k.val : ℕ) : ℝ)) =
    (s : ℝ) / ((D : ℝ) * ((D + s : ℕ) : ℝ)) := by
  have hbij : ∑ k : Fin s,
        (1 : ℝ) / (((D + s - k.val : ℕ) : ℝ) * ((D + s - 1 - k.val : ℕ) : ℝ)) =
      ∑ j ∈ Finset.range s,
        ((1 : ℝ) / ((D + j : ℕ) : ℝ) - (1 : ℝ) / ((D + (j + 1) : ℕ) : ℝ)) := by
    refine Finset.sum_bij (fun k _ => s - 1 - k.val)
      (fun k _ => Finset.mem_range.mpr (by have := k.isLt; omega))
      (fun k1 _ k2 _ h => Fin.ext (by have := k1.isLt; have := k2.isLt; omega))
      (fun j hj => ⟨⟨s - 1 - j, by have := Finset.mem_range.mp hj; omega⟩, Finset.mem_univ _,
        by have := Finset.mem_range.mp hj; dsimp; omega⟩)
      (fun k _ => by
        have hk : k.val < s := k.isLt
        have h1 : D + s - 1 - k.val = D + (s - 1 - k.val) := by omega
        have h2 : D + s - k.val = D + (s - 1 - k.val + 1) := by omega
        rw [h1, h2]
        have ha : (0 : ℝ) < ((D + (s - 1 - k.val) : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 0 < D + (s - 1 - k.val))
        have hb : ((D + (s - 1 - k.val + 1) : ℕ) : ℝ) = ((D + (s - 1 - k.val) : ℕ) : ℝ) + 1 := by
          have : D + (s - 1 - k.val + 1) = D + (s - 1 - k.val) + 1 := by omega
          exact_mod_cast this
        rw [hb]; field_simp [ha.ne', (show ((D + (s - 1 - k.val) : ℕ) : ℝ) + 1 ≠ 0 by linarith)]; ring)
  rw [hbij, Finset.sum_range_sub' (fun j => (1 : ℝ) / ((D + j : ℕ) : ℝ)) s]
  simp only [add_zero]
  have hDc : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hDs : (0 : ℝ) < ((D + s : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < D + s)
  field_simp [hDc.ne', hDs.ne']; rw [Nat.cast_add]; ring

/-- Extracted Regime 3B (`s > 14 D`) scalar inequality for `hpi_ttBlowup_regime3`. -/
private lemma hpi_ttBlowup_regime3B (D s : ℕ) (hD1_nat : 1 ≤ D) (hs14 : 14 * D < s) (lam : ℝ)
    (hlam_ge_int : ((D : ℝ) + (s : ℝ)) / (s : ℝ) * Real.log (((D : ℝ) + (s : ℝ) + 1) / ((D : ℝ) + 1)) ≤ lam)
    (hT_le_simp : ((D : ℝ) + (s : ℝ)) ^ 2 / (((D : ℝ) + 1 / 2) * ((D : ℝ) + (s : ℝ) + 1 / 2)) ≤
      2 * ((D : ℝ) + (s : ℝ)) / (2 * (D : ℝ) + 1))
    (hneg_logv : Real.log ((2 * (D : ℝ) + (s : ℝ) + 1) / (3 * (D : ℝ) + 1)) ≤
      -Real.log ((1 + 3 * (D : ℝ) * (1 - 1 / lam)) / (s : ℝ)))
    (hneg_logv_pos : 0 < Real.log ((2 * (D : ℝ) + (s : ℝ) + 1) / (3 * (D : ℝ) + 1)))
    (h1p_pos : 0 < 1 - (3 * (D : ℝ) / (3 * (D : ℝ) + 1)) / lam)
    (hlam_pos : 0 < lam) :
    let cD : ℝ := 3 * (D : ℝ) / (3 * (D : ℝ) + 1)
    let T : ℝ := ((D : ℝ) + (s : ℝ)) ^ 2 / (((D : ℝ) + 1 / 2) * ((D : ℝ) + (s : ℝ) + 1 / 2))
    let v : ℝ := (1 + 3 * (D : ℝ) * (1 - 1 / lam)) / (s : ℝ)
    0 ≤ -(1 - cD / lam) * Real.log v + (1 + cD / lam) * Real.log lam - (1 / 2 : ℝ) * Real.log T := by
  intro cD T v
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1_nat
  have h14 : 14 * (D : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast (by omega : 14 * D + 1 ≤ s)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by linarith
  have hcD0 : 0 ≤ cD := by dsimp only [cD]; positivity
  have hcD1 : cD ≤ 1 := by dsimp only [cD]; rw [div_le_one (by linarith)]; linarith
  have hT_pos : 0 < T := by
    dsimp only [T]; exact div_pos (sq_pos_of_pos (by linarith)) (mul_pos (by linarith) (by linarith))
  have hR_ge8 : (8 : ℝ) ≤ ((D : ℝ) + (s : ℝ) + 1) / ((D : ℝ) + 1) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  have hexp2_lt8 : Real.exp 2 < 8 := by
    have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [hsq]; nlinarith [Real.exp_pos 1]
  have hlog8_gt2 : 2 < Real.log (((D : ℝ) + (s : ℝ) + 1) / ((D : ℝ) + 1)) := by
    have h1 : Real.exp 2 < ((D : ℝ) + (s : ℝ) + 1) / ((D : ℝ) + 1) := lt_of_lt_of_le hexp2_lt8 hR_ge8
    have := Real.log_lt_log (Real.exp_pos 2) h1
    rwa [Real.log_exp] at this
  have hlam_gt2 : 2 < lam := by
    have h1 : 1 ≤ ((D : ℝ) + (s : ℝ)) / (s : ℝ) := by rw [one_le_div hs_pos]; linarith
    nlinarith [hlam_ge_int]
  have h1p_ge_half : (1 / 2 : ℝ) ≤ 1 - cD / lam := by
    have h1 : cD / lam ≤ 1 / 2 :=
      (div_le_div_of_nonneg_right hcD1 hlam_pos.le).trans
        (div_le_div_of_nonneg_left zero_le_one (by norm_num) hlam_gt2.le)
    linarith
  have hterm2_ge : Real.log 2 ≤ (1 + cD / lam) * Real.log lam := by
    have h1 : Real.log 2 ≤ Real.log lam := Real.log_le_log (by norm_num) hlam_gt2.le
    have h2 : 1 ≤ 1 + cD / lam := by linarith [div_nonneg hcD0 hlam_pos.le]
    nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  have harg_ge1 : (1 : ℝ) ≤ 4 * ((2 * (D : ℝ) + (s : ℝ) + 1) / ((D : ℝ) + (s : ℝ))) *
      ((2 * (D : ℝ) + 1) / (6 * (D : ℝ) + 2)) := by
    have h1 : 1 ≤ (2 * (D : ℝ) + (s : ℝ) + 1) / ((D : ℝ) + (s : ℝ)) := by
      rw [one_le_div (by linarith)]; linarith
    have h2 : (1 / 3 : ℝ) ≤ (2 * (D : ℝ) + 1) / (6 * (D : ℝ) + 2) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    nlinarith
  have hcomb : 0 ≤ (1 / 2 : ℝ) * Real.log ((2 * (D : ℝ) + (s : ℝ) + 1) / (3 * (D : ℝ) + 1)) +
      Real.log 2 - (1 / 2 : ℝ) * Real.log (2 * ((D : ℝ) + (s : ℝ)) / (2 * (D : ℝ) + 1)) := by
    have hlog_ge0 : 0 ≤ Real.log (4 * ((2 * (D : ℝ) + (s : ℝ) + 1) / ((D : ℝ) + (s : ℝ))) *
        ((2 * (D : ℝ) + 1) / (6 * (D : ℝ) + 2))) := Real.log_nonneg harg_ge1
    have h2Ds1 : (0 : ℝ) < 2 * (D : ℝ) + (s : ℝ) + 1 := by linarith
    have hDs : (0 : ℝ) < (D : ℝ) + (s : ℝ) := by linarith
    have h2D1 : (0 : ℝ) < 2 * (D : ℝ) + 1 := by linarith
    have h3D1 : (0 : ℝ) < 3 * (D : ℝ) + 1 := by linarith
    have h6D2 : (0 : ℝ) < 6 * (D : ℝ) + 2 := by linarith
    have hrew : Real.log (4 * ((2 * (D : ℝ) + (s : ℝ) + 1) / ((D : ℝ) + (s : ℝ))) *
          ((2 * (D : ℝ) + 1) / (6 * (D : ℝ) + 2))) =
        Real.log ((2 * (D : ℝ) + (s : ℝ) + 1) / (3 * (D : ℝ) + 1)) +
        2 * Real.log 2 - Real.log (2 * ((D : ℝ) + (s : ℝ)) / (2 * (D : ℝ) + 1)) := by
      have h6 : (6 * (D : ℝ) + 2) = 2 * (3 * (D : ℝ) + 1) := by ring
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      have hp1 : (0 : ℝ) < (2 * (D : ℝ) + (s : ℝ) + 1) / ((D : ℝ) + (s : ℝ)) := div_pos h2Ds1 hDs
      have hp2 : (0 : ℝ) < (2 * (D : ℝ) + 1) / (6 * (D : ℝ) + 2) := div_pos h2D1 h6D2
      rw [Real.log_mul (mul_pos (by norm_num) hp1).ne' hp2.ne', Real.log_mul (by norm_num) hp1.ne',
          h4, Real.log_pow, Real.log_div h2Ds1.ne' hDs.ne',
          Real.log_div h2D1.ne' h6D2.ne', h6,
          Real.log_mul (by norm_num) h3D1.ne',
          Real.log_div h2Ds1.ne' h3D1.ne',
          Real.log_div (mul_pos (by norm_num) hDs).ne' h2D1.ne',
          Real.log_mul (by norm_num) hDs.ne']
      push_cast; ring
    linarith
  have hT_log := Real.log_le_log hT_pos hT_le_simp
  have h1 : (1 / 2 : ℝ) * Real.log ((2 * (D : ℝ) + (s : ℝ) + 1) / (3 * (D : ℝ) + 1)) ≤ -(1 - cD / lam) * Real.log v := by
    have := mul_le_mul h1p_ge_half hneg_logv hneg_logv_pos.le h1p_pos.le; linarith
  linarith

/-- Extracted Regime 3 (`s > 3 D`) scalar core for `hpi_ttBlowup_regimes`. -/
private lemma hpi_ttBlowup_regime3 (D s : ℕ) (hD1_nat : 1 ≤ D) (hR2 : 3 * D < s) (lam : ℝ)
    (hlam_ge_cs : 2 * ((D : ℝ) + (s : ℝ)) / (2 * (D : ℝ) + (s : ℝ) + 1) ≤ lam)
    (hlam_ge_int : ((D : ℝ) + (s : ℝ)) / (s : ℝ) * Real.log (((D : ℝ) + (s : ℝ) + 1) / ((D : ℝ) + 1)) ≤ lam)
    (hlam_le_ub : lam ≤ (2 * (D : ℝ) + (s : ℝ) + 1) / (2 * (D : ℝ) + 2)) :
    let cD : ℝ := 3 * (D : ℝ) / (3 * (D : ℝ) + 1)
    let T : ℝ := ((D : ℝ) + (s : ℝ)) ^ 2 / (((D : ℝ) + 1 / 2) * ((D : ℝ) + (s : ℝ) + 1 / 2))
    let v : ℝ := (1 + 3 * (D : ℝ) * (1 - 1 / lam)) / (s : ℝ)
    0 ≤ -(1 - cD / lam) * Real.log v + (1 + cD / lam) * Real.log lam - (1 / 2 : ℝ) * Real.log T := by
  intro cD T v
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1_nat
  have hs3 : 3 * (D : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast (by omega : 3 * D + 1 ≤ s)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by linarith
  have hs_pos : (0 : ℝ) < (s : ℝ) := by linarith
  set lam_cs : ℝ := 2 * ((D : ℝ) + (s : ℝ)) / (2 * (D : ℝ) + (s : ℝ) + 1)
  set lam_int : ℝ := ((D : ℝ) + (s : ℝ)) / (s : ℝ) * Real.log (((D : ℝ) + (s : ℝ) + 1) / ((D : ℝ) + 1))
  set lam_ub : ℝ := (2 * (D : ℝ) + (s : ℝ) + 1) / (2 * (D : ℝ) + 2)
  have hlam_cs_ge1 : 1 ≤ lam_cs := by dsimp only [lam_cs]; rw [one_le_div (by linarith)]; linarith
  have hlam_ge1 : 1 ≤ lam := hlam_cs_ge1.trans hlam_ge_cs
  have hlam_pos : 0 < lam := by linarith
  have hT_pos : 0 < T := by
    dsimp only [T]; exact div_pos (sq_pos_of_pos (by linarith)) (mul_pos (by linarith) (by linarith))
  have hv_pos : 0 < v := by
    have : 0 ≤ 1 - 1 / lam := by rw [sub_nonneg, div_le_one hlam_pos]; exact hlam_ge1
    dsimp only [v]; exact div_pos (by nlinarith) hs_pos
  have hv_le_simp : v ≤ (3 * (D : ℝ) + 1) / (2 * (D : ℝ) + (s : ℝ) + 1) := by
    have h1 : 1 - 1 / lam ≤ 1 - 1 / lam_ub := by
      have : 1 / lam_ub ≤ 1 / lam := div_le_div_of_nonneg_left zero_le_one hlam_pos hlam_le_ub
      linarith
    have h2 : (1 + 3 * (D : ℝ) * (1 - 1 / lam_ub)) / (s : ℝ) =
        (3 * (D : ℝ) * (s : ℝ) - (D : ℝ) + (s : ℝ) + 1) / ((s : ℝ) * (2 * (D : ℝ) + (s : ℝ) + 1)) := by
      dsimp only [lam_ub]
      field_simp [(show 2 * (D : ℝ) + (s : ℝ) + 1 ≠ 0 by linarith), (show 2 * (D : ℝ) + 2 ≠ 0 by linarith), hs_pos.ne']; ring
    have h3 : v ≤ (3 * (D : ℝ) * (s : ℝ) - (D : ℝ) + (s : ℝ) + 1) / ((s : ℝ) * (2 * (D : ℝ) + (s : ℝ) + 1)) := by
      dsimp only [v]; rw [← h2]; exact div_le_div_of_nonneg_right (by nlinarith) hs_pos.le
    refine h3.trans ?_
    rw [div_le_div_iff₀ (mul_pos hs_pos (by linarith)) (by linarith)]
    nlinarith
  have hcD0 : 0 ≤ cD := div_nonneg (by linarith) (by linarith)
  have hcD1 : cD ≤ 1 := by dsimp only [cD]; rw [div_le_one (by linarith)]; linarith
  have h1p_pos : 0 < 1 - cD / lam := by
    have hlt : cD < 1 := by dsimp only [cD]; rw [div_lt_one (by linarith)]; linarith
    have : cD / lam < 1 := (div_lt_one hlam_pos).mpr (lt_of_lt_of_le hlt hlam_ge1)
    linarith
  have hterm2_cs : (1 + cD / lam_cs) * Real.log lam_cs ≤ (1 + cD / lam) * Real.log lam :=
    monotone_one_add_div_mul_log hcD0 hcD1 hlam_cs_ge1 hlam_ge1 hlam_ge_cs
  have hneg_logv : Real.log ((2 * (D : ℝ) + (s : ℝ) + 1) / (3 * (D : ℝ) + 1)) ≤ -Real.log v := by
    have h1 := Real.log_le_log hv_pos hv_le_simp
    have h2 : Real.log ((3 * (D : ℝ) + 1) / (2 * (D : ℝ) + (s : ℝ) + 1)) =
        Real.log (3 * (D : ℝ) + 1) - Real.log (2 * (D : ℝ) + (s : ℝ) + 1) :=
      Real.log_div (by linarith) (by linarith)
    have h3 : Real.log ((2 * (D : ℝ) + (s : ℝ) + 1) / (3 * (D : ℝ) + 1)) =
        Real.log (2 * (D : ℝ) + (s : ℝ) + 1) - Real.log (3 * (D : ℝ) + 1) :=
      Real.log_div (by linarith) (by linarith)
    linarith
  have hneg_logv_pos : 0 < Real.log ((2 * (D : ℝ) + (s : ℝ) + 1) / (3 * (D : ℝ) + 1)) := by
    apply Real.log_pos; rw [one_lt_div (by linarith)]; linarith
  have hT_le_simp : T ≤ 2 * ((D : ℝ) + (s : ℝ)) / (2 * (D : ℝ) + 1) := by
    dsimp only [T]
    rw [div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
    have hpoly : 2 * ((D : ℝ) + (s : ℝ)) * (((D : ℝ) + 1 / 2) * ((D : ℝ) + (s : ℝ) + 1 / 2)) -
        ((D : ℝ) + (s : ℝ)) ^ 2 * (2 * (D : ℝ) + 1) = (2 * (D : ℝ) + 1) * ((D : ℝ) + (s : ℝ)) / 2 := by ring
    have hpos : 0 < (2 * (D : ℝ) + 1) * ((D : ℝ) + (s : ℝ)) / 2 :=
      div_pos (mul_pos (by linarith) (by linarith)) zero_lt_two
    linarith
  by_cases hR3A1 : s ≤ 5 * D
  · -- **Regime 3A1 (`3 D + 1 ≤ s ≤ 5 D`, compact 42-monomial strictly positive polynomial!)**
    have h1p_ge : (1 / 4 : ℝ) ≤ 1 - cD / lam := by
      have h1 : cD / lam ≤ 1 / lam_cs := by
        calc cD / lam ≤ 1 / lam := div_le_div_of_nonneg_right hcD1 hlam_pos.le
          _ ≤ 1 / lam_cs := div_le_div_of_nonneg_left zero_le_one (by linarith) hlam_ge_cs
      have h2 : 1 / lam_cs ≤ 3 / 4 := by
        dsimp only [lam_cs]; rw [one_div_div, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    have h32 : (3 / 2 : ℝ) ≤ 1 + cD / lam_cs := by
      dsimp only [cD, lam_cs]
      have hle : (s : ℝ) ≤ 5 * (D : ℝ) := by exact_mod_cast hR3A1
      have h1 : 3 * (D : ℝ) / (3 * (D : ℝ) + 1) / (2 * ((D : ℝ) + (s : ℝ)) / (2 * (D : ℝ) + (s : ℝ) + 1)) =
          3 * (D : ℝ) * (2 * (D : ℝ) + (s : ℝ) + 1) / (2 * (3 * (D : ℝ) + 1) * ((D : ℝ) + (s : ℝ))) := by
        field_simp [(show 3 * (D : ℝ) + 1 ≠ 0 by linarith), (show 2 * (D : ℝ) + (s : ℝ) + 1 ≠ 0 by linarith),
          (show (D : ℝ) + (s : ℝ) ≠ 0 by linarith)]
      rw [h1]
      have h2 : (1 / 2 : ℝ) ≤ 3 * (D : ℝ) * (2 * (D : ℝ) + (s : ℝ) + 1) /
          (2 * (3 * (D : ℝ) + 1) * ((D : ℝ) + (s : ℝ))) := by
        rw [le_div_iff₀ (mul_pos (by linarith) (by linarith))]; nlinarith
      linarith
    have hpoly3A1 : (3 * (D : ℝ) + 1) * (2 * (D : ℝ) + (s : ℝ) + 1) ^ 5 ≤
        16 * ((D : ℝ) + (s : ℝ)) ^ 4 * (2 * (D : ℝ) + 1) ^ 2 := by
      set x : ℝ := (D : ℝ) - 1
      set y : ℝ := 5 * (D : ℝ) - (s : ℝ)
      set z : ℝ := (s : ℝ) - (3 * (D : ℝ) + 1)
      have hx : 0 ≤ x := by dsimp [x]; linarith
      have hs_le5 : (s : ℝ) ≤ 5 * (D : ℝ) := by exact_mod_cast hR3A1
      have hy : 0 ≤ y := by dsimp [y]; linarith
      have hz : 0 ≤ z := by dsimp [z]; linarith
      have hyz_pos : 0 < y + z := by dsimp [y, z]; linarith
      have hD_x : (D : ℝ) = 1 + x := by dsimp [x]; ring
      have hs_yz : (s : ℝ) = (y * (3 * (1 + x) + 1) + z * (5 * (1 + x))) / (y + z) :=
        (eq_div_iff hyz_pos.ne').mpr (by dsimp [x, y, z]; ring)
      rw [hD_x, hs_yz]
      exact ttBlowup_regime3A1_poly_nonneg x y z hx hy hz hyz_pos
    have hlog_comb : 0 ≤ (1 / 4 : ℝ) * Real.log ((2 * (D : ℝ) + (s : ℝ) + 1) / (3 * (D : ℝ) + 1)) +
        (3 / 2 : ℝ) * Real.log lam_cs - (1 / 2 : ℝ) * Real.log (2 * ((D : ℝ) + (s : ℝ)) / (2 * (D : ℝ) + 1)) := by
      have h3D1 : (0 : ℝ) < 3 * (D : ℝ) + 1 := by linarith
      have h2Ds1 : (0 : ℝ) < 2 * (D : ℝ) + (s : ℝ) + 1 := by linarith
      have hDs : (0 : ℝ) < (D : ℝ) + (s : ℝ) := by linarith
      have h2D1 : (0 : ℝ) < 2 * (D : ℝ) + 1 := by linarith
      have hlogp := Real.log_le_log (mul_pos h3D1 (pow_pos h2Ds1 5)) hpoly3A1
      rw [Real.log_mul h3D1.ne' (pow_pos h2Ds1 5).ne', Real.log_pow,
          Real.log_mul (mul_pos (by norm_num) (pow_pos hDs 4)).ne' (pow_pos h2D1 2).ne',
          Real.log_mul (by norm_num) (pow_pos hDs 4).ne',
          Real.log_pow, Real.log_pow,
          show Real.log 16 = 4 * Real.log 2 from by
            rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; push_cast; ring] at hlogp
      rw [Real.log_div h2Ds1.ne' h3D1.ne',
          show Real.log lam_cs = Real.log 2 + Real.log ((D : ℝ) + (s : ℝ)) - Real.log (2 * (D : ℝ) + (s : ℝ) + 1) from by
            dsimp only [lam_cs]; rw [Real.log_div (mul_pos (by norm_num) hDs).ne' h2Ds1.ne', Real.log_mul (by norm_num) hDs.ne'],
          Real.log_div (mul_pos (by norm_num) hDs).ne' h2D1.ne', Real.log_mul (by norm_num) hDs.ne']
      push_cast at hlogp; linarith
    have hT_log := Real.log_le_log hT_pos hT_le_simp
    have h1 : (1 / 4 : ℝ) * Real.log ((2 * (D : ℝ) + (s : ℝ) + 1) / (3 * (D : ℝ) + 1)) ≤ -(1 - cD / lam) * Real.log v := by
      have := mul_le_mul h1p_ge hneg_logv hneg_logv_pos.le h1p_pos.le; linarith
    have h2 : (3 / 2 : ℝ) * Real.log lam_cs ≤ (1 + cD / lam_cs) * Real.log lam_cs :=
      mul_le_mul_of_nonneg_right h32 (Real.log_nonneg hlam_cs_ge1)
    linarith
  · push Not at hR3A1
    by_cases hR3A2 : s ≤ 14 * D
    · -- **Regime 3A2 (`5 D + 1 ≤ s ≤ 14 D`, compact 63-monomial strictly positive polynomial!)**
      have h1p_ge : (1 / 3 : ℝ) ≤ 1 - cD / lam := by
        have h1 : cD / lam ≤ 1 / lam_cs :=
          (div_le_div_of_nonneg_right hcD1 hlam_pos.le).trans
            (div_le_div_of_nonneg_left zero_le_one (by linarith) hlam_ge_cs)
        have h2 : 1 / lam_cs ≤ 2 / 3 := by
          dsimp only [lam_cs]; rw [one_div_div, div_le_div_iff₀ (by linarith) (by norm_num)]
          have : 5 * (D : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast (by omega : 5 * D + 1 ≤ s)
          linarith
        linarith
      have h43 : (4 / 3 : ℝ) ≤ 1 + cD / lam_cs := by
        dsimp only [cD, lam_cs]
        have hle : (s : ℝ) ≤ 14 * (D : ℝ) := by exact_mod_cast hR3A2
        have h1 : 3 * (D : ℝ) / (3 * (D : ℝ) + 1) / (2 * ((D : ℝ) + (s : ℝ)) / (2 * (D : ℝ) + (s : ℝ) + 1)) =
            3 * (D : ℝ) * (2 * (D : ℝ) + (s : ℝ) + 1) / (2 * (3 * (D : ℝ) + 1) * ((D : ℝ) + (s : ℝ))) := by
          field_simp [(show 3 * (D : ℝ) + 1 ≠ 0 by linarith), (show 2 * (D : ℝ) + (s : ℝ) + 1 ≠ 0 by linarith),
            (show (D : ℝ) + (s : ℝ) ≠ 0 by linarith)]
        rw [h1]
        have h2 : (1 / 3 : ℝ) ≤ 3 * (D : ℝ) * (2 * (D : ℝ) + (s : ℝ) + 1) /
            (2 * (3 * (D : ℝ) + 1) * ((D : ℝ) + (s : ℝ))) := by
          rw [le_div_iff₀ (mul_pos (by linarith) (by linarith))]; nlinarith
        linarith
      have hpoly3A2 : (3 * (D : ℝ) + 1) ^ 2 * (2 * (D : ℝ) + (s : ℝ) + 1) ^ 6 ≤
          32 * ((D : ℝ) + (s : ℝ)) ^ 5 * (2 * (D : ℝ) + 1) ^ 3 := by
        set x : ℝ := (D : ℝ) - 1
        set y : ℝ := 14 * (D : ℝ) - (s : ℝ)
        set z : ℝ := (s : ℝ) - (5 * (D : ℝ) + 1)
        have hx : 0 ≤ x := by dsimp [x]; linarith
        have hs_le14 : (s : ℝ) ≤ 14 * (D : ℝ) := by exact_mod_cast hR3A2
        have hs_ge51 : 5 * (D : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast (by omega : 5 * D + 1 ≤ s)
        have hy : 0 ≤ y := by dsimp [y]; linarith
        have hz : 0 ≤ z := by dsimp [z]; linarith
        have hyz_pos : 0 < y + z := by dsimp [y, z]; linarith
        have hD_x : (D : ℝ) = 1 + x := by dsimp [x]; ring
        have hs_yz : (s : ℝ) = (y * (5 * (1 + x) + 1) + z * (14 * (1 + x))) / (y + z) :=
          (eq_div_iff hyz_pos.ne').mpr (by dsimp [x, y, z]; ring)
        rw [hD_x, hs_yz]
        exact ttBlowup_regime3A2_poly_nonneg x y z hx hy hz hyz_pos
      have hlog_comb : 0 ≤ (1 / 3 : ℝ) * Real.log ((2 * (D : ℝ) + (s : ℝ) + 1) / (3 * (D : ℝ) + 1)) +
          (4 / 3 : ℝ) * Real.log lam_cs - (1 / 2 : ℝ) * Real.log (2 * ((D : ℝ) + (s : ℝ)) / (2 * (D : ℝ) + 1)) := by
        have h3D1 : (0 : ℝ) < 3 * (D : ℝ) + 1 := by linarith
        have h2Ds1 : (0 : ℝ) < 2 * (D : ℝ) + (s : ℝ) + 1 := by linarith
        have hDs : (0 : ℝ) < (D : ℝ) + (s : ℝ) := by linarith
        have h2D1 : (0 : ℝ) < 2 * (D : ℝ) + 1 := by linarith
        have hlogp := Real.log_le_log (mul_pos (pow_pos h3D1 2) (pow_pos h2Ds1 6)) hpoly3A2
        rw [Real.log_mul (pow_pos h3D1 2).ne' (pow_pos h2Ds1 6).ne', Real.log_pow, Real.log_pow,
            Real.log_mul (mul_pos (by norm_num) (pow_pos hDs 5)).ne' (pow_pos h2D1 3).ne',
            Real.log_mul (by norm_num) (pow_pos hDs 5).ne',
            Real.log_pow, Real.log_pow,
            show Real.log 32 = 5 * Real.log 2 from by
              rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.log_pow]; push_cast; ring] at hlogp
        rw [Real.log_div h2Ds1.ne' h3D1.ne',
            show Real.log lam_cs = Real.log 2 + Real.log ((D : ℝ) + (s : ℝ)) - Real.log (2 * (D : ℝ) + (s : ℝ) + 1) from by
              dsimp only [lam_cs]; rw [Real.log_div (mul_pos (by norm_num) hDs).ne' h2Ds1.ne', Real.log_mul (by norm_num) hDs.ne'],
            Real.log_div (mul_pos (by norm_num) hDs).ne' h2D1.ne', Real.log_mul (by norm_num) hDs.ne']
        push_cast at hlogp; linarith
      have hT_log := Real.log_le_log hT_pos hT_le_simp
      have h1 : (1 / 3 : ℝ) * Real.log ((2 * (D : ℝ) + (s : ℝ) + 1) / (3 * (D : ℝ) + 1)) ≤ -(1 - cD / lam) * Real.log v := by
        have := mul_le_mul h1p_ge hneg_logv hneg_logv_pos.le h1p_pos.le; linarith
      have h2 : (4 / 3 : ℝ) * Real.log lam_cs ≤ (1 + cD / lam_cs) * Real.log lam_cs :=
        mul_le_mul_of_nonneg_right h43 (Real.log_nonneg hlam_cs_ge1)
      linarith
    · -- **Regime 3B (`s > 14 D`):** delegated to extracted lemma `hpi_ttBlowup_regime3B`.
      push Not at hR3A2
      exact hpi_ttBlowup_regime3B D s hD1_nat hR3A2 lam hlam_ge_int hT_le_simp hneg_logv hneg_logv_pos h1p_pos hlam_pos

/-- Extracted 5-regime scalar core for `hpi_ttBlowup_block_ineq` (`1 ≤ D, 2 ≤ s`) to keep elaboration fast. -/
private lemma hpi_ttBlowup_regimes (D s : ℕ) (hD1_nat : 1 ≤ D) (hs2 : 2 ≤ s) (lam : ℝ)
    (hlam_ge_cs : 2 * ((D : ℝ) + (s : ℝ)) / (2 * (D : ℝ) + (s : ℝ) + 1) ≤ lam)
    (hlam_ge_int : ((D : ℝ) + (s : ℝ)) / (s : ℝ) * Real.log (((D : ℝ) + (s : ℝ) + 1) / ((D : ℝ) + 1)) ≤ lam)
    (hlam_le_ub : lam ≤ (2 * (D : ℝ) + (s : ℝ) + 1) / (2 * (D : ℝ) + 2)) :
    let cD : ℝ := 3 * (D : ℝ) / (3 * (D : ℝ) + 1)
    let T : ℝ := ((D : ℝ) + (s : ℝ)) ^ 2 / (((D : ℝ) + 1 / 2) * ((D : ℝ) + (s : ℝ) + 1 / 2))
    let v : ℝ := (1 + 3 * (D : ℝ) * (1 - 1 / lam)) / (s : ℝ)
    0 ≤ -(1 - cD / lam) * Real.log v + (1 + cD / lam) * Real.log lam - (1 / 2 : ℝ) * Real.log T := by
  intro cD T v
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1_nat
  have hs2R : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
  have hD_pos : (0 : ℝ) < (D : ℝ) := by linarith
  have hs_pos : (0 : ℝ) < (s : ℝ) := by linarith
  set lam_cs : ℝ := 2 * ((D : ℝ) + (s : ℝ)) / (2 * (D : ℝ) + (s : ℝ) + 1)
  set lam_int : ℝ := ((D : ℝ) + (s : ℝ)) / (s : ℝ) * Real.log (((D : ℝ) + (s : ℝ) + 1) / ((D : ℝ) + 1))
  set lam_ub : ℝ := (2 * (D : ℝ) + (s : ℝ) + 1) / (2 * (D : ℝ) + 2)
  have hlam_cs_ge1 : 1 ≤ lam_cs := by
    dsimp only [lam_cs]; rw [one_le_div (by linarith)]; linarith
  have hlam_ge1 : 1 ≤ lam := hlam_cs_ge1.trans hlam_ge_cs
  have hlam_pos : 0 < lam := by linarith
  have hT_pos : 0 < T := by
    dsimp only [T]; exact div_pos (sq_pos_of_pos (by linarith)) (mul_pos (by linarith) (by linarith))
  have hv_pos : 0 < v := by
    have : 0 ≤ 1 - 1 / lam := by rw [sub_nonneg, div_le_one hlam_pos]; exact hlam_ge1
    dsimp only [v]; exact div_pos (by nlinarith) hs_pos
  set v_ub : ℝ := (3 * (D : ℝ) * (s : ℝ) - (D : ℝ) + (s : ℝ) + 1) / ((s : ℝ) * (2 * (D : ℝ) + (s : ℝ) + 1))
  have hv_ub_pos : 0 < v_ub := by
    dsimp only [v_ub]; exact div_pos (by nlinarith) (mul_pos hs_pos (by linarith))
  have hv_le_ub : v ≤ v_ub := by
    have h1 : 1 - 1 / lam ≤ 1 - 1 / lam_ub := by
      have : 1 / lam_ub ≤ 1 / lam := div_le_div_of_nonneg_left zero_le_one hlam_pos hlam_le_ub
      linarith
    have h2 : (1 + 3 * (D : ℝ) * (1 - 1 / lam_ub)) / (s : ℝ) = v_ub := by
      dsimp only [lam_ub, v_ub]
      field_simp [(show 2 * (D : ℝ) + (s : ℝ) + 1 ≠ 0 by linarith), (show 2 * (D : ℝ) + 2 ≠ 0 by linarith), hs_pos.ne']; ring
    dsimp only [v]; rw [← h2]
    exact div_le_div_of_nonneg_right (by nlinarith) hs_pos.le
  have hv_ub_le_simp : v_ub ≤ (3 * (D : ℝ) + 1) / (2 * (D : ℝ) + (s : ℝ) + 1) := by
    dsimp only [v_ub]
    rw [div_le_div_iff₀ (mul_pos hs_pos (by linarith)) (by linarith)]
    nlinarith
  have hcD0 : 0 ≤ cD := div_nonneg (by linarith) (by linarith)
  have hcD1 : cD ≤ 1 := by dsimp only [cD]; rw [div_le_one (by linarith)]; linarith
  have h1p_pos : 0 < 1 - cD / lam := by
    have hlt : cD < 1 := by dsimp only [cD]; rw [div_lt_one (by linarith)]; linarith
    have : cD / lam < 1 := (div_lt_one hlam_pos).mpr (lt_of_lt_of_le hlt hlam_ge1)
    linarith
  have hterm2_cs : (1 + cD / lam_cs) * Real.log lam_cs ≤ (1 + cD / lam) * Real.log lam :=
    monotone_one_add_div_mul_log hcD0 hcD1 hlam_cs_ge1 hlam_ge1 hlam_ge_cs
  by_cases hR1 : s + 2 ≤ D
  · -- **Regime 1 (`2 ≤ s ≤ D - 2`, 41-monomial strictly positive polynomial!)**
    have hle : (s : ℝ) + 2 ≤ (D : ℝ) := by exact_mod_cast hR1
    have hv_ge1 : 0 ≤ v_ub - 1 := by
      dsimp only [v_ub]
      have : 1 ≤ (3 * (D : ℝ) * (s : ℝ) - (D : ℝ) + (s : ℝ) + 1) / ((s : ℝ) * (2 * (D : ℝ) + (s : ℝ) + 1)) := by
        rw [one_le_div (mul_pos hs_pos (by linarith))]
        nlinarith
      linarith
    have h1p_le_ub : 1 - cD / lam ≤ 1 - cD / lam_ub := by
      have : cD / lam_ub ≤ cD / lam := div_le_div_of_nonneg_left hcD0 hlam_pos hlam_le_ub
      linarith
    have hlogv_le : (1 - cD / lam) * Real.log v ≤ (1 - cD / lam_ub) * (v_ub - 1) := by
      have h1 : Real.log v ≤ v_ub - 1 := (Real.log_le_log hv_pos hv_le_ub).trans (Real.log_le_sub_one_of_pos hv_ub_pos)
      calc (1 - cD / lam) * Real.log v ≤ (1 - cD / lam) * (v_ub - 1) := mul_le_mul_of_nonneg_left h1 h1p_pos.le
        _ ≤ (1 - cD / lam_ub) * (v_ub - 1) := mul_le_mul_of_nonneg_right h1p_le_ub hv_ge1
    have hloglam_ge : (1 + cD / lam_cs) * (2 * (lam_cs - 1) / (lam_cs + 1)) ≤ (1 + cD / lam_cs) * Real.log lam_cs :=
      mul_le_mul_of_nonneg_left (two_sub_div_add_le_log hlam_cs_ge1)
        (by linarith [div_nonneg hcD0 (by linarith : (0 : ℝ) ≤ lam_cs)])
    have hlogT_le : (1 / 2 : ℝ) * Real.log T ≤ (1 / 2 : ℝ) * (T - 1) :=
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hT_pos) (by norm_num)
    set a : ℝ := (s : ℝ) - 2
    set b : ℝ := (D : ℝ) - (s : ℝ) - 2
    have ha_nn : 0 ≤ a := by dsimp [a]; linarith
    have hb_nn : 0 ≤ b := by dsimp [b]; linarith
    have halg : 0 ≤ -(1 - cD / lam_ub) * (v_ub - 1) +
        (1 + cD / lam_cs) * (2 * (lam_cs - 1) / (lam_cs + 1)) - (1 / 2 : ℝ) * (T - 1) := by
      have hs_eq : (s : ℝ) = a + 2 := by dsimp [a]; ring
      have hD_eq : (D : ℝ) = a + b + 4 := by dsimp [a, b]; ring
      simpa only [cD, lam_ub, v_ub, lam_cs, T, hs_eq, hD_eq] using ttBlowup_regime1_poly_nonneg a b ha_nn hb_nn
    linarith
  · push Not at hR1
    by_cases hR2 : s ≤ 3 * D
    · -- **Regime 2 (`D - 1 ≤ s ≤ 3 D`, `s ≥ 2`):** `v_ub ≤ 1`, `1 + cD/lam_cs ≥ 3/2`, pure cubic `lam_cs^3 > T`!
      have hv_le1 : v ≤ 1 := hv_le_ub.trans <| by
        dsimp only [v_ub]; rw [div_le_one (mul_pos hs_pos (by linarith))]
        have hge : (D : ℝ) ≤ (s : ℝ) + 1 := by exact_mod_cast (by omega : D ≤ s + 1)
        nlinarith
      have hlogv_np : Real.log v ≤ 0 := Real.log_nonpos hv_pos.le hv_le1
      have h32 : (3 / 2 : ℝ) ≤ 1 + cD / lam_cs := by
        dsimp only [cD, lam_cs]
        have hle : (s : ℝ) ≤ 3 * (D : ℝ) := by exact_mod_cast hR2
        have h1 : 3 * (D : ℝ) / (3 * (D : ℝ) + 1) / (2 * ((D : ℝ) + (s : ℝ)) / (2 * (D : ℝ) + (s : ℝ) + 1)) =
            3 * (D : ℝ) * (2 * (D : ℝ) + (s : ℝ) + 1) / (2 * (3 * (D : ℝ) + 1) * ((D : ℝ) + (s : ℝ))) := by
          field_simp [(show 3 * (D : ℝ) + 1 ≠ 0 by linarith), (show 2 * (D : ℝ) + (s : ℝ) + 1 ≠ 0 by linarith),
            (show (D : ℝ) + (s : ℝ) ≠ 0 by linarith)]
        rw [h1]
        have h2 : (1 / 2 : ℝ) ≤ 3 * (D : ℝ) * (2 * (D : ℝ) + (s : ℝ) + 1) /
            (2 * (3 * (D : ℝ) + 1) * ((D : ℝ) + (s : ℝ))) := by
          rw [le_div_iff₀ (mul_pos (by linarith) (by linarith))]; nlinarith
        linarith
      have hcubic : T ≤ lam_cs ^ 3 := by
        dsimp only [T, lam_cs]
        rw [div_pow, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (pow_pos (by linarith) 3)]
        have hle : (s : ℝ) ≤ 3 * (D : ℝ) := by exact_mod_cast hR2
        have hpos_c : 0 ≤ 2 * ((D : ℝ) + (s : ℝ)) * (2 * (D : ℝ) + 1) * (2 * (D : ℝ) + 2 * (s : ℝ) + 1) -
            (2 * (D : ℝ) + (s : ℝ) + 1) ^ 3 := by
          set z : ℝ := 3 * (D : ℝ) - (s : ℝ)
          have hz : 0 ≤ z := by linarith
          by_cases hs2eq : s = 2
          · subst hs2eq; push_cast; nlinarith
          · have hs3R : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 3 ≤ s)
            set b : ℝ := (s : ℝ) - 3
            have hb : 0 ≤ b := by linarith
            have hid27 : 27 * (2 * ((D : ℝ) + (s : ℝ)) * (2 * (D : ℝ) + 1) * (2 * (D : ℝ) + 2 * (s : ℝ) + 1) -
                (2 * (D : ℝ) + (s : ℝ) + 1) ^ 3) =
                3 * b ^ 3 + 42 * b ^ 2 * z + 42 * b ^ 2 + 12 * b * z ^ 2 + 228 * b * z +
                108 * b + 24 * z ^ 2 + 270 * z := by
              have hD_sub : (D : ℝ) = (z + b + 3) / 3 := by dsimp [z, b]; ring
              have hs_sub : (s : ℝ) = b + 3 := by dsimp [b]; ring
              rw [hD_sub, hs_sub]; ring
            have hpos27 : 0 ≤ 3 * b ^ 3 + 42 * b ^ 2 * z + 42 * b ^ 2 + 12 * b * z ^ 2 + 228 * b * z +
                108 * b + 24 * z ^ 2 + 270 * z := by positivity
            linarith
        nlinarith [sq_pos_of_pos (show (0 : ℝ) < (D : ℝ) + (s : ℝ) by linarith)]
      have hlog_cubic : (1 / 2 : ℝ) * Real.log T ≤ (3 / 2 : ℝ) * Real.log lam_cs := by
        have h := Real.log_le_log hT_pos hcubic
        rw [Real.log_pow] at h; push_cast at h; linarith
      have h1 : (3 / 2 : ℝ) * Real.log lam_cs ≤ (1 + cD / lam_cs) * Real.log lam_cs :=
        mul_le_mul_of_nonneg_right h32 (Real.log_nonneg hlam_cs_ge1)
      have h2 : 0 ≤ -(1 - cD / lam) * Real.log v := by nlinarith
      linarith
    · push Not at hR2
      exact hpi_ttBlowup_regime3 D s hD1_nat hR2 lam hlam_ge_cs hlam_ge_int hlam_le_ub

/-- Core single-block scalar inequality `Φ(δ, D, s) ≥ 0` for `Thm 4.3B` (`V81` Steps 3–5, ALL `1 ≤ δ ≤ D, 1 ≤ s`)! -/
private lemma hpi_ttBlowup_block_ineq (δ D s : ℕ) (hδ1 : 1 ≤ δ) (hδD : δ ≤ D) (hs1 : 1 ≤ s) :
    let Hdiff : ℝ := ∑ j ∈ Finset.range s, (1 : ℝ) / ((D + 1 + j : ℕ) : ℝ)
    let lam : ℝ := ((D + s : ℕ) : ℝ) / (s : ℝ) * Hdiff
    let θ : ℝ := (δ : ℝ) / (3 * (δ : ℝ) + 1)
    let p : ℝ := 3 * θ / lam
    let pa : Fin s → ℝ := fun i => 1 / (((D + s - i.val : ℕ) : ℝ) * Hdiff)
    Real.log (3 * (δ : ℝ) + 1) ≤
      -(1 - p) * Real.log (1 - p) - p * Real.log (θ / lam) + p * Real.log ((D : ℝ) / (s : ℝ)) +
        shannonEntropy pa := by
  intro Hdiff lam θ p pa
  have hδ_pos : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast (by omega : 0 < δ)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hDs_pos : (0 : ℝ) < ((D + s : ℕ) : ℝ) := by positivity
  -- Bounds on `Hdiff` and `lam`: `lam ≥ max(lam_cs, lam_int) ≥ 1` and `lam ≤ lam_ub`.
  have hHdiff_pos : 0 < Hdiff := by
    dsimp only [Hdiff]
    exact Finset.sum_pos (fun j _ => by positivity) ⟨0, Finset.mem_range.mpr (by omega)⟩
  -- Cauchy–Schwarz: `s² ≤ (∑ (D+1+j)) * (∑ 1/(D+1+j)) = (s(2D+s+1)/2) * Hdiff` ⇒ `lam ≥ lam_cs = 2(D+s)/(2D+s+1)`!
  set lam_cs : ℝ := 2 * ((D : ℝ) + (s : ℝ)) / (2 * (D : ℝ) + (s : ℝ) + 1)
  have hlam_cs_ge1 : 1 ≤ lam_cs := by
    dsimp only [lam_cs]; rw [one_le_div (by linarith)]; linarith [show (1 : ℝ) ≤ (s : ℝ) by exact_mod_cast hs1]
  have hlam_ge_cs : lam_cs ≤ lam := by
    have hsum_lin : ∑ j ∈ Finset.range s, ((D + 1 + j : ℕ) : ℝ) = (s : ℝ) * (2 * (D : ℝ) + (s : ℝ) + 1) / 2 := by
      have hnat : ∀ k : ℕ, 2 * ∑ j ∈ Finset.range k, (D + 1 + j) = k * (2 * D + k + 1) := by
        intro k; induction k with
        | zero => simp
        | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
      have hR : 2 * ∑ j ∈ Finset.range s, ((D + 1 + j : ℕ) : ℝ) = (s : ℝ) * (2 * (D : ℝ) + (s : ℝ) + 1) := by
        exact_mod_cast hnat s
      linarith
    have hcs_H : (s : ℝ) ^ 2 ≤ (∑ j ∈ Finset.range s, ((D + 1 + j : ℕ) : ℝ)) * Hdiff := by
      have hnn : 0 ≤ ∑ j ∈ Finset.range s, ∑ k ∈ Finset.range s,
          (((D + 1 + j : ℕ) : ℝ) / ((D + 1 + k : ℕ) : ℝ) +
           ((D + 1 + k : ℕ) : ℝ) / ((D + 1 + j : ℕ) : ℝ) - 2) :=
        Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => by
          have hj : (0 : ℝ) < ((D + 1 + j : ℕ) : ℝ) := by positivity
          have hk : (0 : ℝ) < ((D + 1 + k : ℕ) : ℝ) := by positivity
          have hid : ((D + 1 + j : ℕ) : ℝ) / ((D + 1 + k : ℕ) : ℝ) +
              ((D + 1 + k : ℕ) : ℝ) / ((D + 1 + j : ℕ) : ℝ) - 2 =
              (((D + 1 + j : ℕ) : ℝ) - ((D + 1 + k : ℕ) : ℝ)) ^ 2 /
                (((D + 1 + j : ℕ) : ℝ) * ((D + 1 + k : ℕ) : ℝ)) := by
            field_simp [hj.ne', hk.ne']; ring
          rw [hid]; positivity
      have hexp : ∑ j ∈ Finset.range s, ∑ k ∈ Finset.range s,
            (((D + 1 + j : ℕ) : ℝ) / ((D + 1 + k : ℕ) : ℝ) +
             ((D + 1 + k : ℕ) : ℝ) / ((D + 1 + j : ℕ) : ℝ) - 2) =
          2 * ((∑ j ∈ Finset.range s, ((D + 1 + j : ℕ) : ℝ)) * Hdiff) - 2 * (s : ℝ) ^ 2 := by
        simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have hA : ∑ j ∈ Finset.range s, ∑ k ∈ Finset.range s,
              ((D + 1 + j : ℕ) : ℝ) / ((D + 1 + k : ℕ) : ℝ) =
            (∑ j ∈ Finset.range s, ((D + 1 + j : ℕ) : ℝ)) * Hdiff := by
          dsimp only [Hdiff]; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
        have hB : ∑ j ∈ Finset.range s, ∑ k ∈ Finset.range s,
              ((D + 1 + k : ℕ) : ℝ) / ((D + 1 + j : ℕ) : ℝ) =
            (∑ j ∈ Finset.range s, ((D + 1 + j : ℕ) : ℝ)) * Hdiff := by
          rw [Finset.sum_comm]; exact hA
        have hC : ∑ _j ∈ Finset.range s, ∑ _k ∈ Finset.range s, (2 : ℝ) = 2 * (s : ℝ) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
        rw [hA, hB, hC]; ring
      linarith
    rw [hsum_lin] at hcs_H
    dsimp only [lam, lam_cs]
    have hDs_cast : ((D + s : ℕ) : ℝ) = (D : ℝ) + (s : ℝ) := by push_cast; ring
    rw [hDs_cast, div_le_iff₀ (by linarith : (0 : ℝ) < 2 * (D : ℝ) + (s : ℝ) + 1)]
    have h1 : (s : ℝ) * (2 * (D : ℝ) + (s : ℝ) + 1) * Hdiff ≥ 2 * (s : ℝ) ^ 2 := by linarith
    have h2 : (2 * (D : ℝ) + (s : ℝ) + 1) * Hdiff ≥ 2 * (s : ℝ) := by nlinarith
    have h3 : ((D : ℝ) + (s : ℝ)) / (s : ℝ) * Hdiff * (2 * (D : ℝ) + (s : ℝ) + 1) =
        ((D : ℝ) + (s : ℝ)) * ((2 * (D : ℝ) + (s : ℝ) + 1) * Hdiff / (s : ℝ)) := by ring
    rw [h3]
    have h4 : 2 ≤ (2 * (D : ℝ) + (s : ℝ) + 1) * Hdiff / (s : ℝ) := (le_div_iff₀ hs_pos).mpr (by linarith)
    nlinarith
  have hlam_ge1 : 1 ≤ lam := hlam_cs_ge1.trans hlam_ge_cs
  have hlam_pos : 0 < lam := by linarith
  -- Right-Riemann bound `lam_int := ((D + s)/s) * log((D + s + 1)/(D + 1)) ≤ lam`!
  set lam_int : ℝ := ((D : ℝ) + (s : ℝ)) / (s : ℝ) * Real.log (((D : ℝ) + (s : ℝ) + 1) / ((D : ℝ) + 1))
  have hlam_ge_int : lam_int ≤ lam := by
    have hH_ge : Real.log (((D : ℝ) + (s : ℝ) + 1) / ((D : ℝ) + 1)) ≤ Hdiff := by
      have htel : ∑ j ∈ Finset.range s,
            (Real.log (((D + 1 + (j + 1) : ℕ) : ℝ)) - Real.log (((D + 1 + j : ℕ) : ℝ))) =
          Real.log (((D : ℝ) + (s : ℝ) + 1) / ((D : ℝ) + 1)) := by
        rw [Finset.sum_range_sub (fun j => Real.log (((D + 1 + j : ℕ) : ℝ))) s,
            Real.log_div (by positivity) (by positivity)]
        congr 1 <;> [congr 1; congr 1] <;> push_cast <;> ring
      rw [← htel]
      refine Finset.sum_le_sum fun j _ => ?_
      have hk : (0 : ℝ) < ((D + 1 + j : ℕ) : ℝ) := by positivity
      have hk1 : ((D + 1 + (j + 1) : ℕ) : ℝ) = ((D + 1 + j : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hk1, ← Real.log_div (by linarith) hk.ne']
      have hle := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < ((D + 1 + j : ℕ) : ℝ) + 1) hk)
      have hrw : (((D + 1 + j : ℕ) : ℝ) + 1) / ((D + 1 + j : ℕ) : ℝ) - 1 =
          1 / ((D + 1 + j : ℕ) : ℝ) := by field_simp [hk.ne']; ring
      linarith
    dsimp only [lam, lam_int]
    have hDs_cast : ((D + s : ℕ) : ℝ) = (D : ℝ) + (s : ℝ) := by push_cast; ring
    rw [hDs_cast]
    exact mul_le_mul_of_nonneg_left hH_ge (by positivity)
  -- Hermite–Hadamard upper bound `lam ≤ lam_ub := 1 + (s - 1)/(2D + 2)`!
  set lam_ub : ℝ := (2 * (D : ℝ) + (s : ℝ) + 1) / (2 * (D : ℝ) + 2)
  have hlam_le_ub : lam ≤ lam_ub := by
    have hH_le : Hdiff ≤ (s : ℝ) / 2 * (1 / ((D : ℝ) + 1) + 1 / ((D : ℝ) + (s : ℝ))) := by
      have hrev : ∑ j ∈ Finset.range s, (1 : ℝ) / ((D + 1 + (s - 1 - j) : ℕ) : ℝ) = Hdiff := by
        dsimp only [Hdiff]
        exact Finset.sum_bij (fun j _ => s - 1 - j)
          (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
          (fun a ha b hb h => by have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega)
          (fun k hk => ⟨s - 1 - k, Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega),
            by have := Finset.mem_range.mp hk; omega⟩)
          (fun _ _ => rfl)
      have hpair : 2 * Hdiff ≤ ∑ j ∈ Finset.range s, (1 / ((D : ℝ) + 1) + 1 / ((D : ℝ) + (s : ℝ))) := by
        rw [show 2 * Hdiff = Hdiff + Hdiff by ring]
        conv_lhs => rhs; rw [← hrev]
        dsimp only [Hdiff]; rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j hj => ?_
        have hj_lt : j < s := Finset.mem_range.mp hj
        have hcast1 : ((D + 1 + j : ℕ) : ℝ) = (D : ℝ) + 1 + (j : ℝ) := by push_cast; ring
        have hcast2 : ((D + 1 + (s - 1 - j) : ℕ) : ℝ) = (D : ℝ) + (s : ℝ) - (j : ℝ) := by
          have : D + 1 + (s - 1 - j) + j = D + s := by omega
          have hR : ((D + 1 + (s - 1 - j) : ℕ) : ℝ) + (j : ℝ) = (D : ℝ) + (s : ℝ) := by exact_mod_cast this
          linarith
        rw [hcast1, hcast2]
        have ha : (0 : ℝ) < (D : ℝ) + 1 + (j : ℝ) := by positivity
        have hb : (0 : ℝ) < (D : ℝ) + (s : ℝ) - (j : ℝ) := by
          have : (j : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast hj_lt
          linarith
        have hc : (0 : ℝ) < (D : ℝ) + 1 := by positivity
        have hd' : (0 : ℝ) < (D : ℝ) + (s : ℝ) := by positivity
        have hprod : ((D : ℝ) + 1) * ((D : ℝ) + (s : ℝ)) ≤ ((D : ℝ) + 1 + (j : ℝ)) * ((D : ℝ) + (s : ℝ) - (j : ℝ)) := by
          have hj_le : (j : ℝ) ≤ (s : ℝ) - 1 := by
            have hj1 : j + 1 ≤ s := hj_lt
            have hR : (j : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast hj1
            linarith
          nlinarith [Nat.cast_nonneg (α := ℝ) j]
        have hrew1 : 1 / ((D : ℝ) + 1 + (j : ℝ)) + 1 / ((D : ℝ) + (s : ℝ) - (j : ℝ)) =
            (2 * (D : ℝ) + (s : ℝ) + 1) / (((D : ℝ) + 1 + (j : ℝ)) * ((D : ℝ) + (s : ℝ) - (j : ℝ))) := by
          field_simp [ha.ne', hb.ne']; ring
        have hrew2 : 1 / ((D : ℝ) + 1) + 1 / ((D : ℝ) + (s : ℝ)) =
            (2 * (D : ℝ) + (s : ℝ) + 1) / (((D : ℝ) + 1) * ((D : ℝ) + (s : ℝ))) := by
          field_simp [hc.ne', hd'.ne']; ring
        rw [hrew1, hrew2]
        exact div_le_div_of_nonneg_left (by positivity) (mul_pos hc hd') hprod
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hpair
      linarith
    dsimp only [lam, lam_ub]
    have hDs_cast : ((D + s : ℕ) : ℝ) = (D : ℝ) + (s : ℝ) := by push_cast; ring
    rw [hDs_cast]
    have hmul := mul_le_mul_of_nonneg_left hH_le (div_nonneg (by positivity : (0 : ℝ) ≤ (D : ℝ) + (s : ℝ)) hs_pos.le)
    have hrw : ((D : ℝ) + (s : ℝ)) / (s : ℝ) * ((s : ℝ) / 2 * (1 / ((D : ℝ) + 1) + 1 / ((D : ℝ) + (s : ℝ)))) =
        (2 * (D : ℝ) + (s : ℝ) + 1) / (2 * (D : ℝ) + 2) := by
      field_simp [hs_pos.ne', (show (D : ℝ) + 1 ≠ 0 by linarith), (show (D : ℝ) + (s : ℝ) ≠ 0 by linarith)]; ring
    linarith
  -- Step 3: 2-line reduction from `δ ≤ D` to `δ = D` via `c`-monotonicity!
  let Φ : ℝ → ℝ := fun c =>
    -(1 - c / lam) * Real.log ((1 - c / lam) / (1 - c)) + (c / lam) * Real.log (lam / (s : ℝ)) + shannonEntropy pa
  have hθ_c : 1 - 3 * θ = 1 / (3 * (δ : ℝ) + 1) := by dsimp only [θ]; field_simp [(show 3 * (δ : ℝ) + 1 ≠ 0 by linarith)]; ring
  have hstep3_rew :
      (-(1 - p) * Real.log (1 - p) - p * Real.log (θ / lam) + p * Real.log ((D : ℝ) / (s : ℝ)) + shannonEntropy pa) -
        Real.log (3 * (δ : ℝ) + 1) =
      Φ (3 * θ) + p * Real.log ((D : ℝ) / (δ : ℝ)) := by
    dsimp only [Φ, p]
    have h1p_pos : 0 < 1 - 3 * θ / lam := by
      have h3θ_lt1 : 3 * θ < 1 := by
        dsimp only [θ]; rw [← mul_div_assoc, div_lt_one (by linarith)]; linarith
      have : 3 * θ / lam < 1 := (div_lt_one hlam_pos).mpr (lt_of_lt_of_le h3θ_lt1 hlam_ge1)
      linarith
    have h1c_pos : 0 < 1 - 3 * θ := by rw [hθ_c]; positivity
    have h3δ_pos : 0 < 3 * (δ : ℝ) + 1 := by linarith
    have hθ_pos : 0 < θ := div_pos hδ_pos h3δ_pos
    rw [Real.log_div h1p_pos.ne' h1c_pos.ne', hθ_c, Real.log_div one_ne_zero h3δ_pos.ne', Real.log_one,
        Real.log_div hθ_pos.ne' hlam_pos.ne', Real.log_div hD_pos.ne' hs_pos.ne',
        Real.log_div hlam_pos.ne' hs_pos.ne', Real.log_div hD_pos.ne' hδ_pos.ne',
        show Real.log θ = Real.log (δ : ℝ) - Real.log (3 * (δ : ℝ) + 1) from by
          dsimp only [θ]; exact Real.log_div hδ_pos.ne' h3δ_pos.ne']
    ring
  have hlog_Dδ : 0 ≤ p * Real.log ((D : ℝ) / (δ : ℝ)) := by
    have hp_nn : 0 ≤ p := by dsimp only [p, θ]; positivity
    have hge1 : 1 ≤ (D : ℝ) / (δ : ℝ) := (one_le_div hδ_pos).mpr (by exact_mod_cast hδD)
    exact mul_nonneg hp_nn (Real.log_nonneg hge1)
  have hΦ_anti : AntitoneOn Φ (Set.Ico 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ico 0 1) ?_ ?_ ?_
    · refine ((ContinuousOn.mul (continuousOn_const.sub (continuousOn_id.div_const lam)).neg ?_).add
        ((continuousOn_id.div_const lam).mul continuousOn_const)).add continuousOn_const
      refine Real.continuousOn_log.comp ?_ ?_
      · exact (continuousOn_const.sub (continuousOn_id.div_const lam)).div
          (continuousOn_const.sub continuousOn_id) fun c hc => by have := hc.2; linarith
      · intro c hc
        have h1 : 0 < 1 - c / lam := by
          have : c / lam < 1 := (div_lt_one hlam_pos).mpr (lt_of_lt_of_le hc.2 hlam_ge1)
          linarith
        exact ne_of_gt (div_pos h1 (by linarith [hc.2]))
    · intro c hc
      have hc0 : 0 ≤ c := (interior_subset hc).1
      have hc1 : c < 1 := (interior_subset hc).2
      have h1p : 0 < 1 - c / lam := by
        have : c / lam < 1 := (div_lt_one hlam_pos).mpr (lt_of_lt_of_le hc1 hlam_ge1); linarith
      have h1c : 0 < 1 - c := by linarith
      have hd1 : DifferentiableAt ℝ (fun x => (1 - x / lam) / (1 - x)) c :=
        ((differentiableAt_const (1 : ℝ)).sub (differentiableAt_id.div_const lam)).div
          ((differentiableAt_const (1 : ℝ)).sub differentiableAt_id) h1c.ne'
      exact (((((differentiableAt_const (1 : ℝ)).sub (differentiableAt_id.div_const lam)).neg.mul
        ((Real.differentiableAt_log (div_pos h1p h1c).ne').comp c hd1)).add
        ((differentiableAt_id.div_const lam).mul (differentiableAt_const _))).add
        (differentiableAt_const _)).differentiableWithinAt
    · intro c hc
      have hc0 : 0 ≤ c := (interior_subset hc).1
      have hc1 : c < 1 := (interior_subset hc).2
      have h1c : 0 < 1 - c := by linarith
      have h1p : 0 < 1 - c / lam := by
        have : c / lam < 1 := (div_lt_one hlam_pos).mpr (lt_of_lt_of_le hc1 hlam_ge1); linarith
      set u : ℝ := (lam - c) / (1 - c)
      have hu_pos : 0 < u := div_pos (by linarith) h1c
      have hratio : (1 - c / lam) / (1 - c) = u / lam := by dsimp only [u]; field_simp [hlam_pos.ne', h1c.ne']
      have hd : HasDerivAt Φ ((Real.log u - (u - 1) - Real.log (s : ℝ)) / lam) c := by
        have ha : HasDerivAt (fun x : ℝ => 1 - x / lam) (-1 / lam) c := by
          have h1 : HasDerivAt (fun x : ℝ => x / lam) (1 / lam) c := (hasDerivAt_id c).div_const lam
          convert h1.const_sub (1 : ℝ) using 1; ring
        have hb : HasDerivAt (fun x : ℝ => 1 - x) (-1) c := by
          simpa using (hasDerivAt_id c).const_sub (1 : ℝ)
        have hq : HasDerivAt (fun x : ℝ => (1 - x / lam) / (1 - x))
            ((-1 / lam * (1 - c) - (1 - c / lam) * -1) / (1 - c) ^ 2) c := ha.div hb h1c.ne'
        have hlog : HasDerivAt (fun x : ℝ => Real.log ((1 - x / lam) / (1 - x)))
            ((-1 / lam * (1 - c) - (1 - c / lam) * -1) / (1 - c) ^ 2 / ((1 - c / lam) / (1 - c))) c :=
          hq.log (div_pos h1p h1c).ne'
        have hprod : HasDerivAt (fun x : ℝ => -(1 - x / lam) * Real.log ((1 - x / lam) / (1 - x)))
            (-(-1 / lam) * Real.log ((1 - c / lam) / (1 - c)) +
              -(1 - c / lam) * ((-1 / lam * (1 - c) - (1 - c / lam) * -1) / (1 - c) ^ 2 / ((1 - c / lam) / (1 - c)))) c :=
          ha.neg.mul hlog
        have hlin : HasDerivAt (fun x : ℝ => (x / lam) * Real.log (lam / (s : ℝ)))
            (Real.log (lam / (s : ℝ)) / lam) c := by
          simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
            ((hasDerivAt_id c).div_const lam).mul_const (Real.log (lam / (s : ℝ)))
        have htot : HasDerivAt Φ
            ((-(-1 / lam) * Real.log ((1 - c / lam) / (1 - c)) +
              -(1 - c / lam) * ((-1 / lam * (1 - c) - (1 - c / lam) * -1) / (1 - c) ^ 2 / ((1 - c / lam) / (1 - c)))) +
              Real.log (lam / (s : ℝ)) / lam) c := (hprod.add hlin).add_const (shannonEntropy pa)
        convert htot using 1
        rw [hratio, Real.log_div hu_pos.ne' hlam_pos.ne', Real.log_div hlam_pos.ne' hs_pos.ne']
        dsimp only [u]; field_simp [hlam_pos.ne', h1c.ne', (show lam - c ≠ 0 by linarith)]; ring
      rw [hd.deriv]
      have hl1 := Real.log_le_sub_one_of_pos hu_pos
      have hl2 : 0 ≤ Real.log (s : ℝ) := Real.log_nonneg (by exact_mod_cast hs1)
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hlam_pos.le
  set cD : ℝ := 3 * (D : ℝ) / (3 * (D : ℝ) + 1)
  have h3θ_le_cD : 3 * θ ≤ cD := by
    dsimp only [θ, cD]
    rw [show 3 * ((δ : ℝ) / (3 * (δ : ℝ) + 1)) = 3 * (δ : ℝ) / (3 * (δ : ℝ) + 1) by ring,
        div_le_div_iff₀ (by linarith) (by linarith)]
    have hle : (δ : ℝ) ≤ (D : ℝ) := by exact_mod_cast hδD
    nlinarith
  have hΦ_ge_cD : Φ cD ≤ Φ (3 * θ) :=
    hΦ_anti ⟨by dsimp only [θ]; positivity, by dsimp only [θ]; rw [show 3 * ((δ : ℝ) / (3 * (δ : ℝ) + 1)) = 3 * (δ : ℝ) / (3 * (δ : ℝ) + 1) by ring, div_lt_one (by linarith)]; linarith⟩
      ⟨by dsimp only [cD]; positivity, by dsimp only [cD]; rw [div_lt_one (by linarith)]; linarith⟩
      h3θ_le_cD
  suffices hgoal_D : 0 ≤ Φ cD by linarith
  -- Base case `s = 1`: `Hdiff = 1/(D+1)`, `lam = 1`, `pa 0 = 1`, `Φ cD = 0`!
  by_cases hs_eq1 : s = 1
  · subst hs_eq1
    have hHd1 : Hdiff = 1 / ((D : ℝ) + 1) := by simp [Hdiff]
    have hlam1 : lam = 1 := by
      dsimp only [lam]; rw [hHd1]; push_cast; field_simp [(show (D : ℝ) + 1 ≠ 0 by linarith)]
    have hpa1 : shannonEntropy pa = 0 := by
      unfold shannonEntropy; simp only [Fin.sum_univ_one]
      have h0 : pa 0 = 1 := by
        dsimp only [pa]; rw [hHd1]
        simp only [Fin.val_zero, Nat.sub_zero, Nat.cast_add, Nat.cast_one]
        field_simp [(show (D : ℝ) + 1 ≠ 0 by linarith)]
      rw [h0, Real.log_one]; ring
    dsimp only [Φ]; rw [hlam1, hpa1]
    have h1c_eq : 1 - cD = 1 / (3 * (D : ℝ) + 1) := by
      dsimp only [cD]; field_simp [(show 3 * (D : ℝ) + 1 ≠ 0 by linarith)]; ring
    have h1c : 1 - cD ≠ 0 := by rw [h1c_eq]; positivity
    simp [div_self h1c]
  -- Now `s ≥ 2`!
  have hs2 : 2 ≤ s := by omega
  -- Step 4: Midpoint Chebyshev entropy lower bound `shannonEntropy pa > log(lam * s) - (1/2) * log T`!
  set T : ℝ := ((D : ℝ) + (s : ℝ)) ^ 2 / (((D : ℝ) + 1 / 2) * ((D : ℝ) + (s : ℝ) + 1 / 2))
  have hT_pos : 0 < T := by positivity
  have hHpa_lb : Real.log (lam * (s : ℝ)) - (1 / 2 : ℝ) * Real.log T ≤ shannonEntropy pa :=
    ttBlowup_midpoint_chebyshev_entropy_lb D s (by omega) hs2
  -- Simplify `Φ cD` using `1 - cD / lam = s * v / (3D + 1)` where `v = (1 + 3D(1 - 1/lam)) / s`!
  set v : ℝ := (1 + 3 * (D : ℝ) * (1 - 1 / lam)) / (s : ℝ)
  have hv_pos : 0 < v := by
    have h1 : 1 / lam ≤ 1 := (div_le_one hlam_pos).mpr hlam_ge1
    dsimp only [v]; apply div_pos (by nlinarith) hs_pos
  have hΦ_lb : -(1 - cD / lam) * Real.log v + (1 + cD / lam) * Real.log lam - (1 / 2 : ℝ) * Real.log T ≤ Φ cD := by
    have hratio : (1 - cD / lam) / (1 - cD) = (s : ℝ) * v := by
      dsimp only [cD, v]; field_simp [(show 3 * (D : ℝ) + 1 ≠ 0 by linarith), hlam_pos.ne', hs_pos.ne']; ring
    have heq : -(1 - cD / lam) * Real.log ((1 - cD / lam) / (1 - cD)) + (cD / lam) * Real.log (lam / (s : ℝ)) +
          (Real.log (lam * (s : ℝ)) - (1 / 2 : ℝ) * Real.log T) =
        -(1 - cD / lam) * Real.log v + (1 + cD / lam) * Real.log lam - (1 / 2 : ℝ) * Real.log T := by
      rw [hratio, Real.log_mul hs_pos.ne' hv_pos.ne', Real.log_div hlam_pos.ne' hs_pos.ne',
          Real.log_mul hlam_pos.ne' hs_pos.ne']
      ring
    dsimp only [Φ]; linarith [hHpa_lb]
  have hreg_goal := hpi_ttBlowup_regimes D s (le_trans hδ1 hδD) hs2 lam hlam_ge_cs hlam_ge_int hlam_le_ub
  dsimp only [cD, T, v] at hΦ_lb
  linarith [hΦ_lb, hreg_goal]

/-- Transitive tournament digraph `TT_s` on `Fin s` (`i → j ↔ i < j`). -/
def ttDigraph (s : ℕ) : OrientedDigraph s where
  adj i j := decide (i.val < j.val)
  irrefl i := by simp
  antisymm i j hij := by simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hij ⊢; omega

/-- **Theorem 4.3B (`V81` — Unconditional `H(π) ≥ log(3 δ⁺ + 1)` on ALL Arbitrary-Size
    Transitive-Tournament Blowups `D = H[TT_{s_0}, ..., TT_{s_{m-1}}]`):**
    Let `H` be ANY finite strongly connected `TT`-free `QFree(3)` digraph on `m` vertices,
    and let `D = H[TT_{s_0}, ..., TT_{s_{m-1}}]` be its heterogeneous substitution with ARBITRARY
    positive transitive tournament blocks `TT_{s_a}` (`s_a ≥ 1`, allowing arbitrary `10⁶:1`
    irregularity and `Θ(n³)` transitive triangles!), with positive base-walk stationary law `f`
    for `P_H(a, b) = A_H(a, b) s_b / D_a`. Then the exact telescoping harmonic stationary distribution
    `π` of `rwMat D` satisfies `shannonEntropy π ≥ log(3 δ⁺(D) + 1)` unconditionally! -/
theorem q3_beta0_hpi_TT_blowups_of_TTfree {n m : ℕ} (hm : 0 < m)
    (D : OrientedDigraph n) (H : OrientedDigraph m) (proj : Fin n → Fin m)
    (hsub : IsHeteroSubstitution D H proj)
    (hH_free : ¬H.hasDirectedCycleLe 3)
    (hH_tt : ∀ a b c : Fin m, H.adj a b = true → H.adj b c = true → H.adj a c = false)
    (hH_deg : ∀ a : Fin m, 1 ≤ H.outDeg a)
    -- Each fiber `proj⁻¹(a)` is isomorphic to the transitive tournament `TT_{s_a}`!
    (hfib_tt : ∀ a : Fin m, ∃ e : Fin (Finset.univ.filter fun u : Fin n => proj u = a).card ≃
        Fin (Finset.univ.filter fun u : Fin n => proj u = a).card,
      ∀ i j, (fiberDigraph D proj a).adj i j = decide ((e i).val < (e j).val))
    -- Stationary distribution `f > 0` for the block-weighted outer walk `P_H(a, b) = A_H(a, b) s_b / D_a`.
    (f : Fin m → ℝ) (hf_pos : ∀ a, 0 < f a) (hf_sum : ∑ a, f a = 1)
    (hf_stat : ∀ b : Fin m,
      have _ := hH_deg
  have _ := hf_sum
  let fiber (a : Fin m) : Finset (Fin n) := Finset.univ.filter fun u => proj u = a
      let s_sz (a : Fin m) : ℕ := (fiber a).card
      let D_ext (a : Fin m) : ℕ := ∑ c ∈ H.outNbrs a, s_sz c
      ∑ a : Fin m, (if H.adj a b = true then f a * (s_sz b : ℝ) / (D_ext a : ℝ) else 0) = f b)
    -- Minimum out-degree `δ` of `D` (`1 ≤ δ ≤ D_ext a` for all `a`).
    (δ : ℕ) (hδ1 : 1 ≤ δ)
    (hδ_le : ∀ a : Fin m, δ ≤ ∑ c ∈ H.outNbrs a, (Finset.univ.filter fun u : Fin n => proj u = c).card) :
    ∃ π : Fin n → ℝ,
      (∀ u, 0 < π u) ∧ (∑ u, π u = 1) ∧
      IsStationaryFor π (rwMat D) ∧
      Real.log (3 * (δ : ℝ) + 1) ≤ shannonEntropy π := by
  have _ := hH_deg
  have _ := hf_sum
  let fiber (a : Fin m) : Finset (Fin n) := Finset.univ.filter fun u => proj u = a
  let s_sz (a : Fin m) : ℕ := (fiber a).card
  let D_ext (a : Fin m) : ℕ := ∑ c ∈ H.outNbrs a, s_sz c
  have hs_pos : ∀ a : Fin m, 1 ≤ s_sz a := fun a => by
    obtain ⟨u, hu⟩ := hsub.1 a
    exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
  have hDext_pos : ∀ a : Fin m, 1 ≤ D_ext a := fun a => hδ1.trans (hδ_le a)
  choose e_tt he_tt using hfib_tt
  -- Define exact topological index `idx u : Fin (s_sz (proj u))` inside block `proj u`!
  let idx (u : Fin n) : Fin (s_sz (proj u)) :=
    e_tt (proj u) ((fiber (proj u)).equivFin ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)
  -- Helper: within a fiber `a`, `idx` gives a bijection `fiber a ≃ Fin (s_sz a)` with `D.adj u v ↔ idx u < idx v`!
  have hidx_adj : ∀ (a : Fin m) (u v : Fin n) (hu : proj u = a) (hv : proj v = a),
      D.adj u v = decide ((idx u).val < (idx v).val) := by
    intro a u v hu hv
    subst hu
    have hEq : ∀ (b : Fin m) (hb : proj u = b) (hbv : proj v = b),
        D.adj u v = decide ((e_tt b ((fiber b).equivFin ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩)).val <
                            (e_tt b ((fiber b).equivFin ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbv⟩⟩)).val) := by
      intro b hb hbv
      let iu := (fiber b).equivFin ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
      let iv := (fiber b).equivFin ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbv⟩⟩
      have h1 := he_tt b iu iv
      dsimp only [fiberDigraph] at h1
      have hu' : ((fiber b).equivFin.symm iu).1 = u := congrArg Subtype.val ((fiber b).equivFin.symm_apply_apply _)
      have hv' : ((fiber b).equivFin.symm iv).1 = v := congrArg Subtype.val ((fiber b).equivFin.symm_apply_apply _)
      rwa [hu', hv'] at h1
    have h := hEq (proj u) rfl hv
    dsimp only [idx]
    -- Cast `idx v` along `hv : proj v = proj u`:
    have hcast : ∀ (b1 b2 : Fin m) (heq : b1 = b2) (x : Fin n) (hx : proj x = b1),
        (e_tt b1 ((fiber b1).equivFin ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩)).val =
        (e_tt b2 ((fiber b2).equivFin ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.trans heq⟩⟩)).val := by
      rintro b1 b2 rfl x hx; rfl
    rw [hcast (proj v) (proj u) hv v rfl] at *
    exact h
  -- Out-degree of vertex `u` is EXACTLY `D_ext (proj u) + s_sz (proj u) - 1 - (idx u).val`!
  have hfib_bij : ∀ a : Fin m, ∃ inv : Fin (s_sz a) → Fin n,
      (∀ k : Fin (s_sz a), inv k ∈ fiber a) ∧
      (∀ k : Fin (s_sz a), (idx (inv k)).val = k.val) ∧
      (∀ (u : Fin n) (hu : u ∈ fiber a), inv ⟨(idx u).val, by rw [← (Finset.mem_filter.mp hu).2]; exact (idx u).isLt⟩ = u) := by
    intro a
    let inv : Fin (s_sz a) → Fin n := fun k => ((fiber a).equivFin.symm ((e_tt a).symm k)).1
    refine ⟨inv, fun k => ((fiber a).equivFin.symm ((e_tt a).symm k)).2, fun k => ?_, fun u hu => ?_⟩
    · have hp : proj (inv k) = a := (Finset.mem_filter.mp ((fiber a).equivFin.symm ((e_tt a).symm k)).2).2
      have hcast : ∀ (b1 b2 : Fin m) (heq : b1 = b2) (x : Fin n) (hx : proj x = b1),
          (e_tt b1 ((fiber b1).equivFin ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩)).val =
          (e_tt b2 ((fiber b2).equivFin ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.trans heq⟩⟩)).val := by
        rintro b1 b2 rfl x hx; rfl
      dsimp only [idx]; rw [hcast (proj (inv k)) a hp (inv k) rfl]
      have hsub_eq : (⟨inv k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩ : fiber a) =
          (fiber a).equivFin.symm ((e_tt a).symm k) := Subtype.ext rfl
      rw [hsub_eq, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    · have hp : proj u = a := (Finset.mem_filter.mp hu).2
      have hcast : ∀ (b1 b2 : Fin m) (heq : b1 = b2) (x : Fin n) (hx : proj x = b1),
          (e_tt b1 ((fiber b1).equivFin ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩)).val =
          (e_tt b2 ((fiber b2).equivFin ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.trans heq⟩⟩)).val := by
        rintro b1 b2 rfl x hx; rfl
      dsimp only [inv, idx]
      have hk_eq : (⟨(e_tt (proj u) ((fiber (proj u)).equivFin ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)).val,
          by rw [← hp]; exact (e_tt (proj u) _).isLt⟩ : Fin (s_sz a)) =
          e_tt a ((fiber a).equivFin ⟨u, hu⟩) := Fin.ext (hcast (proj u) a hp u rfl)
      rw [hk_eq, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  choose inv hinv_mem hinv_idx hinv_left using hfib_bij
  have hout_eq : ∀ u : Fin n, D.outDeg u = D_ext (proj u) + s_sz (proj u) - 1 - (idx u).val := fun u => by
    let a := proj u
    have hsplit : D.outNbrs u = (D.outNbrs u ∩ fiber a) ∪ (D.outNbrs u \ fiber a) := by
      ext v; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hcard_in : (D.outNbrs u ∩ fiber a).card = s_sz a - 1 - (idx u).val := by
      have hbij : (D.outNbrs u ∩ fiber a).card = (Finset.Ioo (idx u).val (s_sz a)).card := by
        refine Finset.card_bij (fun v hv => (idx v).val) (fun v hv => ?_) (fun v1 hv1 v2 hv2 heq => ?_) (fun k hk => ?_)
        · obtain ⟨huv, hva⟩ := Finset.mem_inter.mp hv
          have hpv : proj v = a := (Finset.mem_filter.mp hva).2
          have hadj := (Finset.mem_filter.mp huv).2
          rw [hidx_adj a u v rfl hpv, decide_eq_true_eq] at hadj
          exact Finset.mem_Ioo.mpr ⟨hadj, hpv ▸ (idx v).isLt⟩
        · have hp1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hv1).2).2
          have hp2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hv2).2).2
          have h1 := hinv_left a v1 (Finset.mem_inter.mp hv1).2
          have h2 := hinv_left a v2 (Finset.mem_inter.mp hv2).2
          rw [← h1, ← h2]; congr 1; exact Fin.ext heq
        · obtain ⟨hlo, hhi⟩ := Finset.mem_Ioo.mp hk
          refine ⟨inv a ⟨k, hhi⟩, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hinv_mem a ⟨k, hhi⟩⟩,
            hinv_idx a ⟨k, hhi⟩⟩
          have hp := (Finset.mem_filter.mp (hinv_mem a ⟨k, hhi⟩)).2
          rw [hidx_adj a u (inv a ⟨k, hhi⟩) rfl hp, hinv_idx a ⟨k, hhi⟩, decide_eq_true_eq]; exact hlo
      rw [hbij, Nat.card_Ioo]; omega
    have hcard_out : (D.outNbrs u \ fiber a).card = D_ext a := by
      have heq : D.outNbrs u \ fiber a = (H.outNbrs a).biUnion fiber := by
        ext v
        simp only [Finset.mem_sdiff, OrientedDigraph.outNbrs, fiber, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_biUnion]
        constructor
        · rintro ⟨huv, hne⟩
          refine ⟨proj v, ?_, rfl⟩
          rw [hsub.2 u v (Ne.symm hne)] at huv; exact huv
        · rintro ⟨c, hac, hpc⟩
          have hne : proj v ≠ a := by rw [hpc]; intro h; rw [h, H.irrefl] at hac; cases hac
          exact ⟨by rw [hsub.2 u v (Ne.symm hne), hpc]; exact hac, hne⟩
      rw [heq, Finset.card_biUnion fun c1 _ c2 _ hne =>
        Finset.disjoint_left.mpr fun v h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)]
    have htot : D.outDeg u = (D.outNbrs u ∩ fiber a).card + (D.outNbrs u \ fiber a).card := by
      dsimp only [OrientedDigraph.outDeg]; conv_lhs => rw [hsplit]
      exact Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun v h1 h2 =>
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)
    have hi_lt : (idx u).val < s_sz a := (idx u).isLt
    dsimp only [a] at hcard_in hcard_out htot hi_lt; omega
  -- Construct exact telescoping harmonic stationary distribution `π(a, i) = M_a * p_a(i)`!
  let Hdiff (a : Fin m) : ℝ := ∑ j ∈ Finset.range (s_sz a), (1 : ℝ) / ((D_ext a + 1 + j : ℕ) : ℝ)
  let lam (a : Fin m) : ℝ := ((D_ext a + s_sz a : ℕ) : ℝ) / (s_sz a : ℝ) * Hdiff a
  have hHdiff_pos : ∀ a : Fin m, 0 < Hdiff a := fun a =>
    Finset.sum_pos (fun j _ => div_pos zero_lt_one (by exact_mod_cast (by omega : 0 < D_ext a + 1 + j)))
      ⟨0, Finset.mem_range.mpr (by have := hs_pos a; omega)⟩
  have hlam_pos : ∀ a : Fin m, 0 < lam a := fun a =>
    mul_pos (div_pos (by exact_mod_cast (by have := hDext_pos a; omega : 0 < D_ext a + s_sz a))
      (by exact_mod_cast (by have := hs_pos a; omega : 0 < s_sz a))) (hHdiff_pos a)
  let Z : ℝ := ∑ a : Fin m, f a * lam a
  have hZ_pos : 0 < Z := Finset.sum_pos (fun a _ => mul_pos (hf_pos a) (hlam_pos a)) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let Ma (a : Fin m) : ℝ := f a * lam a / Z
  have hMa_pos : ∀ a, 0 < Ma a := fun a => div_pos (mul_pos (hf_pos a) (hlam_pos a)) hZ_pos
  have hMa_sum : ∑ a : Fin m, Ma a = 1 := by
    dsimp only [Ma]; rw [← Finset.sum_div]; exact div_self hZ_pos.ne'
  let paVal (a : Fin m) (k : ℕ) : ℝ := 1 / (((D_ext a + s_sz a - k : ℕ) : ℝ) * Hdiff a)
  let pa (a : Fin m) (k : Fin (s_sz a)) : ℝ := paVal a k.val
  have hpa_pos : ∀ a k, 0 < pa a k := fun a k => by
    have hk : k.val < s_sz a := k.isLt
    have hD : 1 ≤ D_ext a := hDext_pos a
    dsimp only [pa, paVal]; exact div_pos zero_lt_one (mul_pos (by exact_mod_cast (by omega : 0 < D_ext a + s_sz a - k.val)) (hHdiff_pos a))
  have hpa_sum : ∀ a : Fin m, ∑ k : Fin (s_sz a), pa a k = 1 := fun a => by
    have hbij : ∑ k : Fin (s_sz a), pa a k =
        (∑ j ∈ Finset.range (s_sz a), (1 : ℝ) / ((D_ext a + 1 + j : ℕ) : ℝ)) / Hdiff a := by
      rw [Finset.sum_div]
      refine Finset.sum_bij (fun k _ => s_sz a - 1 - k.val)
        (fun k _ => Finset.mem_range.mpr (by have := k.isLt; omega))
        (fun k1 _ k2 _ h => Fin.ext (by have := k1.isLt; have := k2.isLt; omega))
        (fun j hj => ⟨⟨s_sz a - 1 - j, by have := Finset.mem_range.mp hj; omega⟩, Finset.mem_univ _,
          by have := Finset.mem_range.mp hj; dsimp; omega⟩)
        (fun k _ => by
          dsimp only [pa, paVal]
          have : D_ext a + s_sz a - k.val = D_ext a + 1 + (s_sz a - 1 - k.val) := by have := k.isLt; omega
          rw [this, div_div])
    rw [hbij]; exact div_self (hHdiff_pos a).ne'
  let π : Fin n → ℝ := fun u => Ma (proj u) * paVal (proj u) (idx u).val
  have hπ_pos : ∀ u, 0 < π u := fun u => mul_pos (hMa_pos _) (hpa_pos (proj u) (idx u))
  have hfib_sum : ∀ (a : Fin m) (g : ℕ → ℝ),
      ∑ u ∈ fiber a, g (idx u).val = ∑ k : Fin (s_sz a), g k.val := fun a g =>
    Finset.sum_bij (fun u hu => ⟨(idx u).val, by rw [← (Finset.mem_filter.mp hu).2]; exact (idx u).isLt⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun u1 hu1 u2 hu2 heq => by
        rw [← hinv_left a u1 hu1, ← hinv_left a u2 hu2, heq])
      (fun k _ => ⟨inv a k, hinv_mem a k, Fin.ext (hinv_idx a k)⟩)
      (fun _ _ => rfl)
  have hπ_fib : ∀ a : Fin m, ∑ u ∈ fiber a, π u = Ma a := fun a => by
    have hpt : ∀ u ∈ fiber a, π u = Ma a * paVal a (idx u).val := fun u hu => by
      have hp : proj u = a := (Finset.mem_filter.mp hu).2
      dsimp only [π, paVal]
      generalize (idx u).val = k
      rw [hp]
    calc ∑ u ∈ fiber a, π u
        = ∑ u ∈ fiber a, Ma a * paVal a (idx u).val := Finset.sum_congr rfl hpt
      _ = ∑ k : Fin (s_sz a), Ma a * paVal a k.val := hfib_sum a (fun k => Ma a * paVal a k)
      _ = Ma a * ∑ k : Fin (s_sz a), pa a k := (Finset.mul_sum _ _ _).symm
      _ = Ma a := by rw [hpa_sum a, mul_one]
  have hπ_sum : ∑ u : Fin n, π u = 1 := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := proj) (fun _ _ => Finset.mem_univ _)]
    change ∑ a : Fin m, ∑ u ∈ fiber a, π u = 1
    simp_rw [hπ_fib]; exact hMa_sum
  -- Verify `IsStationaryFor π (rwMat D)` via exact harmonic telescoping!
  have hπ_stat : IsStationaryFor π (rwMat D) := fun v => by
    let b := proj v
    -- Split `∑_u π u * rwMat D u v` into external fibers `c ≠ b` and internal fiber `c = b`!
    have hpart : ∑ u : Fin n, π u * rwMat D u v =
        ∑ c : Fin m, ∑ u ∈ fiber c, π u * rwMat D u v :=
      (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := proj)
        (fun _ _ => Finset.mem_univ _) _).symm
    -- Exact telescoping external flux leaving any fiber `c`:
    -- `∑_{u ∈ fiber c} π u / d^+(u) = f c / (Z * D_ext c)`!
    have hflux_out : ∀ c : Fin m, ∑ u ∈ fiber c, π u / (D.outDeg u : ℝ) = f c / (Z * (D_ext c : ℝ)) := fun c => by
      have htel := harmonic_pair_telescope (D_ext c) (s_sz c) (hDext_pos c)
      have hrew : ∑ u ∈ fiber c, π u / (D.outDeg u : ℝ) =
          (Ma c / Hdiff c) * ∑ k : Fin (s_sz c),
            (1 : ℝ) / (((D_ext c + s_sz c - k.val : ℕ) : ℝ) * ((D_ext c + s_sz c - 1 - k.val : ℕ) : ℝ)) := by
        rw [Finset.mul_sum, ← hfib_sum c (fun k => (Ma c / Hdiff c) *
          ((1 : ℝ) / (((D_ext c + s_sz c - k : ℕ) : ℝ) * ((D_ext c + s_sz c - 1 - k : ℕ) : ℝ))))]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hp : proj u = c := (Finset.mem_filter.mp hu).2
        rw [hout_eq u]; dsimp only [π, paVal]
        generalize (idx u).val = k
        rw [hp]; ring
      rw [hrew, htel]; dsimp only [Ma, lam]
      have hsc : (0 : ℝ) < (s_sz c : ℝ) := by exact_mod_cast (by have := hs_pos c; omega : 0 < s_sz c)
      have hDc : (0 : ℝ) < (D_ext c : ℝ) := by exact_mod_cast (by have := hDext_pos c; omega : 0 < D_ext c)
      have hDs : (0 : ℝ) < ((D_ext c + s_sz c : ℕ) : ℝ) := by exact_mod_cast (by have := hDext_pos c; omega : 0 < D_ext c + s_sz c)
      field_simp [hZ_pos.ne', (hHdiff_pos c).ne', hsc.ne', hDc.ne', hDs.ne']
    -- External influx into `v` = `f b / (Z * s_sz b)`!
    have hex_in : ∑ c ∈ Finset.univ.erase b, ∑ u ∈ fiber c, π u * rwMat D u v = f b / (Z * (s_sz b : ℝ)) := by
      have hterm : ∀ c ∈ Finset.univ.erase b, ∑ u ∈ fiber c, π u * rwMat D u v =
          if H.adj c b = true then f c / (Z * (D_ext c : ℝ)) else 0 := fun c hc => by
        have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
        have hpt : ∀ u ∈ fiber c, π u * rwMat D u v =
            if H.adj c b = true then π u / (D.outDeg u : ℝ) else 0 := fun u hu => by
          have hpu := (Finset.mem_filter.mp hu).2
          have hne : proj u ≠ proj v := by rw [hpu]; exact hcb
          simp only [rwMat, OrientedDigraph.adjMat, Matrix.of_apply, hsub.2 u v hne, hpu]
          change _ = if H.adj c b = true then _ else _
          split_ifs <;> ring
        rw [Finset.sum_congr rfl hpt]
        split_ifs
        · exact hflux_out c
        · simp
      rw [Finset.sum_congr rfl hterm]
      have hsum_eq : ∑ c ∈ Finset.univ.erase b, (if H.adj c b = true then f c / (Z * (D_ext c : ℝ)) else 0) =
          ∑ c : Fin m, (if H.adj c b = true then f c / (Z * (D_ext c : ℝ)) else 0) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
        simp [H.irrefl]
      rw [hsum_eq]
      have hst := hf_stat b
      have hsb : (0 : ℝ) < (s_sz b : ℝ) := by exact_mod_cast (by have := hs_pos b; omega : 0 < s_sz b)
      have hdiv := congrArg (fun x => x / (Z * (s_sz b : ℝ))) hst
      rw [Finset.sum_div] at hdiv
      rw [← hdiv]
      refine Finset.sum_congr rfl fun c _ => ?_
      split_ifs
      · change f c / (Z * (D_ext c : ℝ)) = (f c * (s_sz b : ℝ) / (D_ext c : ℝ)) / (Z * (s_sz b : ℝ))
        have hDc : (0 : ℝ) < (D_ext c : ℝ) := by exact_mod_cast (by have := hDext_pos c; omega : 0 < D_ext c)
        field_simp [hZ_pos.ne', hsb.ne', hDc.ne']
      · simp
    -- Internal influx into `v` (from `u ∈ fiber b` with `idx u < idx v`): exact telescoping!
    have hin_in : ∑ u ∈ fiber b, π u * rwMat D u v =
        Ma b / Hdiff b * (1 / ((D_ext b + s_sz b - (idx v).val : ℕ) : ℝ) - 1 / ((D_ext b + s_sz b : ℕ) : ℝ)) := by
      have hpt : ∀ u ∈ fiber b, π u * rwMat D u v =
          if (idx u).val < (idx v).val then
            (Ma b / Hdiff b) * (1 / (((D_ext b + s_sz b - (idx u).val : ℕ) : ℝ) *
              ((D_ext b + s_sz b - 1 - (idx u).val : ℕ) : ℝ))) else 0 := fun u hu => by
        have hp : proj u = b := (Finset.mem_filter.mp hu).2
        simp only [rwMat, OrientedDigraph.adjMat, Matrix.of_apply, hidx_adj b u v hp rfl, decide_eq_true_eq]
        split_ifs
        · rw [hout_eq u]; dsimp only [π, paVal]; generalize (idx u).val = k; rw [hp]; ring
        · ring
      rw [Finset.sum_congr rfl hpt, hfib_sum b (fun k => if k < (idx v).val then
          (Ma b / Hdiff b) * (1 / (((D_ext b + s_sz b - k : ℕ) : ℝ) *
            ((D_ext b + s_sz b - 1 - k : ℕ) : ℝ))) else 0)]
      have hfilt : ∑ k : Fin (s_sz b), (if k.val < (idx v).val then
            (Ma b / Hdiff b) * (1 / (((D_ext b + s_sz b - k.val : ℕ) : ℝ) *
              ((D_ext b + s_sz b - 1 - k.val : ℕ) : ℝ))) else 0) =
          (Ma b / Hdiff b) * ∑ j ∈ Finset.range (idx v).val,
            (1 / ((D_ext b + s_sz b - (j + 1) : ℕ) : ℝ) - 1 / ((D_ext b + s_sz b - j : ℕ) : ℝ)) := by
        rw [← Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_bij (fun k _ => k.val)
          (fun k hk => Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
          (fun k1 _ k2 _ h => Fin.ext h)
          (fun j hj => ⟨⟨j, lt_trans (Finset.mem_range.mp hj) (idx v).isLt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩)
          (fun k hk => by
            have hkv : k.val < (idx v).val := (Finset.mem_filter.mp hk).2
            have hk_lt : k.val < s_sz b := k.isLt
            have hDb : 1 ≤ D_ext b := hDext_pos b
            have ha : (0 : ℝ) < ((D_ext b + s_sz b - (k.val + 1) : ℕ) : ℝ) := by
              exact_mod_cast (by omega : 0 < D_ext b + s_sz b - (k.val + 1))
            have hb : ((D_ext b + s_sz b - k.val : ℕ) : ℝ) = ((D_ext b + s_sz b - (k.val + 1) : ℕ) : ℝ) + 1 := by
              have : D_ext b + s_sz b - k.val = D_ext b + s_sz b - (k.val + 1) + 1 := by omega
              exact_mod_cast this
            have hc : D_ext b + s_sz b - 1 - k.val = D_ext b + s_sz b - (k.val + 1) := by omega
            rw [hc, hb]; field_simp [ha.ne', (show ((D_ext b + s_sz b - (k.val + 1) : ℕ) : ℝ) + 1 ≠ 0 by linarith)]; ring)
      rw [hfilt, Finset.sum_range_sub (fun j => (1 : ℝ) / ((D_ext b + s_sz b - j : ℕ) : ℝ)) (idx v).val]
      simp only [Nat.sub_zero]
    rw [hpart, ← Finset.add_sum_erase _ _ (Finset.mem_univ b), hin_in, hex_in]
    dsimp only [π, Ma, lam, paVal, b]
    have hsb : (0 : ℝ) < (s_sz (proj v) : ℝ) := by exact_mod_cast (by have := hs_pos (proj v); omega : 0 < s_sz (proj v))
    have hDs : (0 : ℝ) < ((D_ext (proj v) + s_sz (proj v) : ℕ) : ℝ) := by
      exact_mod_cast (by have := hDext_pos (proj v); omega : 0 < D_ext (proj v) + s_sz (proj v))
    have hkv : (0 : ℝ) < ((D_ext (proj v) + s_sz (proj v) - (idx v).val : ℕ) : ℝ) := by
      have := (idx v).isLt; have := hDext_pos (proj v)
      exact_mod_cast (by omega : 0 < D_ext (proj v) + s_sz (proj v) - (idx v).val)
    field_simp [hZ_pos.ne', (hHdiff_pos (proj v)).ne', hsb.ne', hDs.ne', hkv.ne']; ring
  -- Now construct the lazy block-lifted `π`-invariant kernel `Q_D((a, i), (b, j)) = Q_H(a, b) * pa b j`!
  let PH : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun a b =>
    if H.adj a b = true then (s_sz b : ℝ) / (D_ext a : ℝ) else 0
  have hPH_stoch : IsRowStochastic PH := ⟨fun a b => by
    dsimp only [PH, Matrix.of_apply]
    split_ifs
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact le_rfl,
    fun a => by
      dsimp only [PH, Matrix.of_apply]; rw [← Finset.sum_filter, ← Finset.sum_div]
      have hsum : ∑ b ∈ Finset.univ.filter (fun b => H.adj a b = true), (s_sz b : ℝ) = (D_ext a : ℝ) := by
        dsimp only [D_ext, OrientedDigraph.outNbrs]; exact_mod_cast rfl
      have hDa_pos : (0 : ℝ) < (D_ext a : ℝ) := by exact_mod_cast (by have := hDext_pos a; omega : 0 < D_ext a)
      rw [hsum]; exact div_self hDa_pos.ne'⟩
  have hPH_stat : IsStationaryFor f PH := fun b => by
    have h := hf_stat b
    dsimp only at h
    convert h using 1
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [PH, Matrix.of_apply]
    split_ifs
    · change f a * ((s_sz b : ℝ) / (D_ext a : ℝ)) = f a * (s_sz b : ℝ) / (D_ext a : ℝ); ring
    · ring
  let PHstar : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun a b => f b * PH b a / f a
  have hPHstar_stoch : IsRowStochastic PHstar := ⟨fun a b =>
    div_nonneg (mul_nonneg (hf_pos b).le (hPH_stoch.1 b a)) (hf_pos a).le,
    fun a => by
      dsimp only [PHstar, Matrix.of_apply]; rw [← Finset.sum_div, hPH_stat a, div_self (hf_pos a).ne']⟩
  have hPHstar_stat : IsStationaryFor f PHstar := fun b => by
    dsimp only [PHstar, Matrix.of_apply]
    have hpt : ∀ a : Fin m, f a * (f b * PH b a / f a) = f b * PH b a := fun a => mul_div_cancel₀ _ (hf_pos a).ne'
    simp_rw [hpt, ← Finset.mul_sum, hPH_stoch.2 b, mul_one]
  let PH2 : Matrix (Fin m) (Fin m) ℝ := PH * PH
  have hPH2_stoch : IsRowStochastic PH2 := ⟨fun a b => by
    dsimp only [PH2]; rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun c _ => mul_nonneg (hPH_stoch.1 a c) (hPH_stoch.1 c b),
    fun a => by
      dsimp only [PH2]; simp_rw [Matrix.mul_apply]; rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hPH_stoch.2, mul_one]; exact hPH_stoch.2 a⟩
  have hPH2_stat : IsStationaryFor f PH2 := fun b => by
    dsimp only [PH2]; simp_rw [Matrix.mul_apply, Finset.mul_sum]; rw [Finset.sum_comm]
    have h1 : ∀ c : Fin m, ∑ a : Fin m, f a * (PH a c * PH c b) = f c * PH c b := fun c => by
      rw [← hPH_stat c, Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
    rw [Finset.sum_congr rfl fun c _ => h1 c]; exact hPH_stat b
  let θ : ℝ := (δ : ℝ) / (3 * (δ : ℝ) + 1)
  have hθ_pos : 0 < θ := by
    have : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast (by omega : 0 < δ)
    dsimp only [θ]; positivity
  have hlam_ge1 : ∀ a : Fin m, 1 ≤ lam a := fun a => by
    -- Reuse Cauchy–Schwarz on `Hdiff a`!
    have hsum_lin : ∑ j ∈ Finset.range (s_sz a), ((D_ext a + 1 + j : ℕ) : ℝ) =
        (s_sz a : ℝ) * (2 * (D_ext a : ℝ) + (s_sz a : ℝ) + 1) / 2 := by
      have hnat : ∀ k : ℕ, 2 * ∑ j ∈ Finset.range k, (D_ext a + 1 + j) = k * (2 * D_ext a + k + 1) := by
        intro k; induction k with
        | zero => simp
        | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
      have hR : 2 * ∑ j ∈ Finset.range (s_sz a), ((D_ext a + 1 + j : ℕ) : ℝ) =
          (s_sz a : ℝ) * (2 * (D_ext a : ℝ) + (s_sz a : ℝ) + 1) := by exact_mod_cast hnat (s_sz a)
      linarith
    have hnn : 0 ≤ ∑ j ∈ Finset.range (s_sz a), ∑ k ∈ Finset.range (s_sz a),
        (((D_ext a + 1 + j : ℕ) : ℝ) / ((D_ext a + 1 + k : ℕ) : ℝ) +
         ((D_ext a + 1 + k : ℕ) : ℝ) / ((D_ext a + 1 + j : ℕ) : ℝ) - 2) :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => by
        have hj : (0 : ℝ) < ((D_ext a + 1 + j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < D_ext a + 1 + j)
        have hk : (0 : ℝ) < ((D_ext a + 1 + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < D_ext a + 1 + k)
        have hid : ((D_ext a + 1 + j : ℕ) : ℝ) / ((D_ext a + 1 + k : ℕ) : ℝ) +
            ((D_ext a + 1 + k : ℕ) : ℝ) / ((D_ext a + 1 + j : ℕ) : ℝ) - 2 =
            (((D_ext a + 1 + j : ℕ) : ℝ) - ((D_ext a + 1 + k : ℕ) : ℝ)) ^ 2 /
              (((D_ext a + 1 + j : ℕ) : ℝ) * ((D_ext a + 1 + k : ℕ) : ℝ)) := by
          field_simp [hj.ne', hk.ne']; ring
        rw [hid]; exact div_nonneg (sq_nonneg _) (mul_nonneg hj.le hk.le)
    have hexp : ∑ j ∈ Finset.range (s_sz a), ∑ k ∈ Finset.range (s_sz a),
          (((D_ext a + 1 + j : ℕ) : ℝ) / ((D_ext a + 1 + k : ℕ) : ℝ) +
           ((D_ext a + 1 + k : ℕ) : ℝ) / ((D_ext a + 1 + j : ℕ) : ℝ) - 2) =
        2 * ((∑ j ∈ Finset.range (s_sz a), ((D_ext a + 1 + j : ℕ) : ℝ)) * Hdiff a) - 2 * (s_sz a : ℝ) ^ 2 := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hA : ∑ j ∈ Finset.range (s_sz a), ∑ k ∈ Finset.range (s_sz a),
            ((D_ext a + 1 + j : ℕ) : ℝ) / ((D_ext a + 1 + k : ℕ) : ℝ) =
          (∑ j ∈ Finset.range (s_sz a), ((D_ext a + 1 + j : ℕ) : ℝ)) * Hdiff a := by
        dsimp only [Hdiff]; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      have hB : ∑ j ∈ Finset.range (s_sz a), ∑ k ∈ Finset.range (s_sz a),
            ((D_ext a + 1 + k : ℕ) : ℝ) / ((D_ext a + 1 + j : ℕ) : ℝ) =
          (∑ j ∈ Finset.range (s_sz a), ((D_ext a + 1 + j : ℕ) : ℝ)) * Hdiff a := by rw [Finset.sum_comm]; exact hA
      have hC : ∑ _j ∈ Finset.range (s_sz a), ∑ _k ∈ Finset.range (s_sz a), (2 : ℝ) = 2 * (s_sz a : ℝ) ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
      rw [hA, hB, hC]; ring
    have hsa : (0 : ℝ) < (s_sz a : ℝ) := by exact_mod_cast (by have := hs_pos a; omega : 0 < s_sz a)
    rw [hsum_lin] at hexp
    have hcs : 2 * (s_sz a : ℝ) ≤ (2 * (D_ext a : ℝ) + (s_sz a : ℝ) + 1) * Hdiff a := by nlinarith
    have h1 : 2 * (D_ext a : ℝ) + (s_sz a : ℝ) + 1 ≤ 2 * ((D_ext a : ℝ) + (s_sz a : ℝ)) := by
      have : (1 : ℝ) ≤ (s_sz a : ℝ) := by exact_mod_cast hs_pos a
      linarith
    have h2 : (s_sz a : ℝ) ≤ ((D_ext a : ℝ) + (s_sz a : ℝ)) * Hdiff a := by nlinarith [hHdiff_pos a]
    dsimp only [lam]; rw [Nat.cast_add]
    rw [div_mul_eq_mul_div, one_le_div hsa]; exact h2
  have h1m3θ_pos : ∀ a : Fin m, 0 < 1 - 3 * θ / lam a := fun a => by
    have h3θ_lt1 : 3 * θ < 1 := by
      dsimp only [θ]; rw [show 3 * ((δ : ℝ) / (3 * (δ : ℝ) + 1)) = 3 * (δ : ℝ) / (3 * (δ : ℝ) + 1) by ring,
        div_lt_one (by positivity)]; linarith
    have : 3 * θ / lam a < 1 := (div_lt_one (hlam_pos a)).mpr (lt_of_lt_of_le h3θ_lt1 (hlam_ge1 a))
    linarith
  let QH : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun a b =>
    (1 - 3 * θ / lam a) * (if a = b then 1 else 0) +
      (θ / lam a) * (PHstar a b + PH a b + PH2 a b)
  have hQH_stoch : IsRowStochastic QH := ⟨fun a b => by
    dsimp only [QH, Matrix.of_apply]
    have h1 : 0 ≤ (1 - 3 * θ / lam a) * (if a = b then (1 : ℝ) else 0) :=
      mul_nonneg (h1m3θ_pos a).le (by split_ifs <;> norm_num)
    have h2 : 0 ≤ (θ / lam a) * (PHstar a b + PH a b + PH2 a b) :=
      mul_nonneg (div_nonneg hθ_pos.le (hlam_pos a).le) (by linarith [hPHstar_stoch.1 a b, hPH_stoch.1 a b, hPH2_stoch.1 a b])
    linarith,
    fun a => by
      dsimp only [QH, Matrix.of_apply]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hI : ∑ b : Fin m, (if a = b then (1 : ℝ) else 0) = 1 := by simp
      have hS : ∑ b : Fin m, (PHstar a b + PH a b + PH2 a b) = 3 := by
        simp_rw [Finset.sum_add_distrib, hPHstar_stoch.2 a, hPH_stoch.2 a, hPH2_stoch.2 a]; norm_num
      rw [hI, hS]; ring⟩
  have hQH_stat : IsStationaryFor Ma QH := fun b => by
    dsimp only [QH, Matrix.of_apply]
    have hpt : ∀ a : Fin m, Ma a * ((1 - 3 * θ / lam a) * (if a = b then 1 else 0) +
          (θ / lam a) * (PHstar a b + PH a b + PH2 a b)) =
        (if a = b then Ma b - 3 * θ * f b / Z else 0) +
          (θ / Z) * (f a * PHstar a b + f a * PH a b + f a * PH2 a b) := fun a => by
      dsimp only [Ma]
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte]; field_simp [hZ_pos.ne', (hlam_pos a).ne']
      · simp only [hab, ↓reduceIte]; field_simp [hZ_pos.ne', (hlam_pos a).ne']; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : ∑ a : Fin m, (if a = b then Ma b - 3 * θ * f b / Z else 0) = Ma b - 3 * θ * f b / Z := by simp
    have h2 : ∑ a : Fin m, (f a * PHstar a b + f a * PH a b + f a * PH2 a b) = 3 * f b := by
      simp_rw [Finset.sum_add_distrib, hPHstar_stat b, hPH_stat b, hPH2_stat b]; ring
    rw [h1, h2]; ring
  let QD : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun u v => QH (proj u) (proj v) * paVal (proj v) (idx v).val
  have hQD_stoch : IsRowStochastic QD := ⟨fun u v => mul_nonneg (hQH_stoch.1 _ _) (hpa_pos (proj v) (idx v)).le,
    fun u => by
      dsimp only [QD, Matrix.of_apply]
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := proj) (fun _ _ => Finset.mem_univ _)]
      have hfib : ∀ b : Fin m, ∑ v ∈ fiber b, QH (proj u) (proj v) * paVal (proj v) (idx v).val = QH (proj u) b := fun b => by
        have hpt : ∀ v ∈ fiber b, QH (proj u) (proj v) * paVal (proj v) (idx v).val =
            QH (proj u) b * paVal b (idx v).val := fun v hv => by
          have hp := (Finset.mem_filter.mp hv).2
          dsimp only [paVal]; generalize (idx v).val = k; rw [hp]
        rw [Finset.sum_congr rfl hpt, hfib_sum b (fun k => QH (proj u) b * paVal b k), ← Finset.mul_sum]
        change QH (proj u) b * (∑ k : Fin (s_sz b), pa b k) = QH (proj u) b
        rw [hpa_sum b, mul_one]
      rw [Finset.sum_congr rfl fun b _ => hfib b]; exact hQH_stoch.2 (proj u)⟩
  have hQD_stat : IsStationaryFor π QD := fun v => by
    dsimp only [QD, Matrix.of_apply]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := proj) (fun _ _ => Finset.mem_univ _)]
    have hfib : ∀ a : Fin m, ∑ u ∈ fiber a, π u * (QH (proj u) (proj v) * paVal (proj v) (idx v).val) =
        Ma a * QH a (proj v) * paVal (proj v) (idx v).val := fun a => by
      have hpt : ∀ u ∈ fiber a, π u * (QH (proj u) (proj v) * paVal (proj v) (idx v).val) =
          π u * (QH a (proj v) * paVal (proj v) (idx v).val) := fun u hu => by rw [(Finset.mem_filter.mp hu).2]
      rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul, hπ_fib a, mul_assoc]
    rw [Finset.sum_congr rfl fun a _ => hfib a, ← Finset.sum_mul, hQH_stat (proj v)]
  -- Apply `INV-ENT` (`pi_invariant_kernel_entropy_lb`)!
  have hINV := (pi_invariant_kernel_entropy_lb π hπ_pos hπ_sum QD hQD_stoch hQD_stat).2
  -- Expand `∑_u π u * H(QD u) = ∑_a Ma a * H(QH a) + ∑_b Ma b * H(pa b)`!
  have hQD_ent : ∑ u : Fin n, π u * shannonEntropy (QD u) =
      (∑ a : Fin m, Ma a * shannonEntropy (QH a)) + (∑ b : Fin m, Ma b * shannonEntropy (pa b)) := by
    have hrow : ∀ u : Fin n, shannonEntropy (QD u) =
        shannonEntropy (QH (proj u)) + ∑ b : Fin m, QH (proj u) b * shannonEntropy (pa b) := fun u => by
      unfold shannonEntropy
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := proj) (fun _ _ => Finset.mem_univ _)]
      have hfib : ∀ b : Fin m, ∑ v ∈ fiber b, QD u v * Real.log (QD u v) =
          QH (proj u) b * Real.log (QH (proj u) b) + QH (proj u) b * ∑ k : Fin (s_sz b), pa b k * Real.log (pa b k) := fun b => by
        have hpt : ∀ v ∈ fiber b, QD u v * Real.log (QD u v) =
            (QH (proj u) b * paVal b (idx v).val) *
              Real.log (QH (proj u) b * paVal b (idx v).val) := fun v hv => by
          have hp := (Finset.mem_filter.mp hv).2; dsimp only [QD, Matrix.of_apply, paVal]
          generalize (idx v).val = k; rw [hp]
        rw [Finset.sum_congr rfl hpt, hfib_sum b (fun k => (QH (proj u) b * paVal b k) * Real.log (QH (proj u) b * paVal b k))]
        by_cases h0 : QH (proj u) b = 0
        · simp [h0]
        · have hpos : 0 < QH (proj u) b := lt_of_le_of_ne (hQH_stoch.1 (proj u) b) (Ne.symm h0)
          have hlog : ∀ k : Fin (s_sz b), QH (proj u) b * pa b k * Real.log (QH (proj u) b * pa b k) =
              pa b k * (QH (proj u) b * Real.log (QH (proj u) b)) + QH (proj u) b * (pa b k * Real.log (pa b k)) := fun k => by
            rw [Real.log_mul hpos.ne' (hpa_pos b k).ne']; ring
          change ∑ k : Fin (s_sz b), QH (proj u) b * pa b k * Real.log (QH (proj u) b * pa b k) = _
          simp_rw [hlog, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hpa_sum b, one_mul]
      rw [Finset.sum_congr rfl fun b _ => hfib b, Finset.sum_add_distrib, neg_add]
      congr 1; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun b _ => by ring
    simp_rw [hrow, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := proj) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hpt : ∀ u ∈ fiber a, π u * shannonEntropy (QH (proj u)) = π u * shannonEntropy (QH a) := fun u hu => by
        rw [(Finset.mem_filter.mp hu).2]
      rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul, hπ_fib a]
    · rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := proj) (fun _ _ => Finset.mem_univ _)]
      have h1 : ∀ a : Fin m, ∑ u ∈ fiber a, π u * ∑ b : Fin m, QH (proj u) b * shannonEntropy (pa b) =
          Ma a * ∑ b : Fin m, QH a b * shannonEntropy (pa b) := fun a => by
        have hpt : ∀ u ∈ fiber a, π u * ∑ b : Fin m, QH (proj u) b * shannonEntropy (pa b) =
            π u * ∑ b : Fin m, QH a b * shannonEntropy (pa b) := fun u hu => by rw [(Finset.mem_filter.mp hu).2]
        rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul, hπ_fib a]
      rw [Finset.sum_congr rfl fun a _ => h1 a]
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      have h2 : ∑ a : Fin m, Ma a * (QH a b * shannonEntropy (pa b)) =
          (∑ a : Fin m, Ma a * QH a b) * shannonEntropy (pa b) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
      rw [h2, hQH_stat b]
  -- Disjointness of `{a}, I_H(a), O_H(a), S_H^+(a)` on `TT-free` `QFree(3)` `H` gives exact `H(QH a)` decomposition!
  have hQH_row_ent : ∀ a : Fin m, shannonEntropy (QH a) =
      -(1 - 3 * θ / lam a) * Real.log (1 - 3 * θ / lam a) -
      (3 * θ / lam a) * Real.log (θ / lam a) +
      (θ / lam a) * (shannonEntropy (PHstar a) + shannonEntropy (PH a) + shannonEntropy (PH2 a)) := fun a => by
    -- Show at most ONE of `(a = b)`, `PHstar a b > 0`, `PH a b > 0`, `PH2 a b > 0` holds for each `b`!
    have hdisj_pt : ∀ b : Fin m,
        ((if a = b then (1 : ℝ) else 0) = 0 ∨ (PHstar a b = 0 ∧ PH a b = 0 ∧ PH2 a b = 0)) ∧
        (PHstar a b = 0 ∨ (PH a b = 0 ∧ PH2 a b = 0)) ∧
        (PH a b = 0 ∨ PH2 a b = 0) := fun b => by
      have hPs_imp : PHstar a b ≠ 0 → H.adj b a = true := fun h => by
        dsimp only [PHstar, PH, Matrix.of_apply] at h; by_contra hf; simp [hf] at h
      have hP_imp : PH a b ≠ 0 → H.adj a b = true := fun h => by
        dsimp only [PH, Matrix.of_apply] at h; by_contra hf; simp [hf] at h
      have hP2_imp : PH2 a b ≠ 0 → ∃ c : Fin m, H.adj a c = true ∧ H.adj c b = true := fun h => by
        by_contra hno; push Not at hno; apply h
        dsimp only [PH2]; rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun c _ => ?_
        dsimp only [PH, Matrix.of_apply]
        by_cases h1 : H.adj a c = true
        · simp [h1, hno c h1]
        · simp [h1]
      refine ⟨?_, ?_, ?_⟩
      · by_cases hab : a = b
        · subst hab; right
          refine ⟨(by by_contra h; have := hPs_imp h; rw [H.irrefl] at this; cases this),
                  (by by_contra h; have := hP_imp h; rw [H.irrefl] at this; cases this),
                  (by by_contra h; obtain ⟨c, h1, h2⟩ := hP2_imp h; rw [H.antisymm a c h1] at h2; cases h2)⟩
        · left; simp [hab]
      · by_cases hs0 : PHstar a b = 0
        · left; exact hs0
        · right; have hba := hPs_imp hs0
          refine ⟨(by by_contra h; have := hP_imp h; rw [H.antisymm b a hba] at this; cases this),
                  (by by_contra h; obtain ⟨c, h1, h2⟩ := hP2_imp h
                      exact hH_free ⟨3, by omega, le_rfl, a, ⟨c, h1, b, h2, a, hba, rfl⟩⟩)⟩
      · by_cases hp0 : PH a b = 0
        · left; exact hp0
        · right; have hab := hP_imp hp0
          by_contra h; obtain ⟨c, h1, h2⟩ := hP2_imp h
          rw [hH_tt a c b h1 h2] at hab; cases hab
    unfold shannonEntropy
    have hpt : ∀ b : Fin m, QH a b * Real.log (QH a b) =
        (if a = b then (1 - 3 * θ / lam a) * Real.log (1 - 3 * θ / lam a) else 0) +
        ((θ / lam a) * Real.log (θ / lam a)) * (PHstar a b + PH a b + PH2 a b) +
        (θ / lam a) * (PHstar a b * Real.log (PHstar a b) + PH a b * Real.log (PH a b) +
          PH2 a b * Real.log (PH2 a b)) := fun b => by
      obtain ⟨d1, d2, d3⟩ := hdisj_pt b
      have hα_pos : 0 < θ / lam a := div_pos hθ_pos (hlam_pos a)
      dsimp only [QH, Matrix.of_apply]
      by_cases hab : a = b
      · subst hab
        have h0 : PHstar a a = 0 ∧ PH a a = 0 ∧ PH2 a a = 0 := d1.resolve_left (by simp)
        simp [h0.1, h0.2.1, h0.2.2]
      · simp only [hab, ↓reduceIte, mul_zero, zero_add]
        rcases d2 with hs0 | ⟨hp0, hp20⟩
        · rw [hs0, zero_add]
          rcases d3 with hp0 | hp20
          · rw [hp0, zero_add]
            by_cases h2 : PH2 a b = 0
            · simp [h2]
            · have hpos : 0 < PH2 a b := lt_of_le_of_ne (hPH2_stoch.1 a b) (Ne.symm h2)
              rw [Real.log_mul hα_pos.ne' hpos.ne']; ring
          · rw [hp20, add_zero]
            by_cases h1 : PH a b = 0
            · simp [h1]
            · have hpos : 0 < PH a b := lt_of_le_of_ne (hPH_stoch.1 a b) (Ne.symm h1)
              rw [Real.log_mul hα_pos.ne' hpos.ne']; ring
        · rw [hp0, hp20, add_zero, add_zero]
          by_cases h0 : PHstar a b = 0
          · simp [h0]
          · have hpos : 0 < PHstar a b := lt_of_le_of_ne (hPHstar_stoch.1 a b) (Ne.symm h0)
            rw [Real.log_mul hα_pos.ne' hpos.ne']; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hI : ∑ b : Fin m, (if a = b then (1 - 3 * θ / lam a) * Real.log (1 - 3 * θ / lam a) else 0) =
        (1 - 3 * θ / lam a) * Real.log (1 - 3 * θ / lam a) := by simp
    have h3 : ∑ b : Fin m, (PHstar a b + PH a b + PH2 a b) = 3 := by
      simp_rw [Finset.sum_add_distrib, hPHstar_stoch.2 a, hPH_stoch.2 a, hPH2_stoch.2 a]; norm_num
    rw [hI, h3]; simp_rw [Finset.sum_add_distrib]; ring
  -- Stationary entropy identities for `PH`: `E_f[H(PH*)] = E_f[H(PH)] ≤ E_f[H(PH²)]`, and `E_f[H(PH)] = E_f[log(D_a / s_a)]`!
  have hH_PH_rev : ∑ a : Fin m, f a * shannonEntropy (PHstar a) = ∑ a : Fin m, f a * shannonEntropy (PH a) := by
    unfold shannonEntropy
    simp_rw [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
    congr 1
    have hpt : ∀ a b : Fin m, f a * (PHstar a b * Real.log (PHstar a b)) =
        f b * PH b a * Real.log (PH b a) + f b * PH b a * Real.log (f b) - f b * PH b a * Real.log (f a) := fun a b => by
      dsimp only [PHstar, Matrix.of_apply]
      by_cases h0 : PH b a = 0
      · simp [h0]
      · have hpos : 0 < PH b a := lt_of_le_of_ne (hPH_stoch.1 b a) (Ne.symm h0)
        rw [Real.log_div (mul_pos (hf_pos b) hpos).ne' (hf_pos a).ne', Real.log_mul (hf_pos b).ne' hpos.ne']
        field_simp [(hf_pos a).ne']; ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ a : Fin m, ∑ b : Fin m, f b * PH b a * Real.log (PH b a) =
        ∑ a : Fin m, ∑ b : Fin m, f a * (PH a b * Real.log (PH a b)) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have h2 : ∑ a : Fin m, ∑ b : Fin m, f b * PH b a * Real.log (f b) = ∑ b : Fin m, f b * Real.log (f b) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => by
        calc ∑ a : Fin m, f b * PH b a * Real.log (f b) = (f b * Real.log (f b)) * ∑ a : Fin m, PH b a := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
          _ = f b * Real.log (f b) := by rw [hPH_stoch.2 b, mul_one]
    have h3 : ∑ a : Fin m, ∑ b : Fin m, f b * PH b a * Real.log (f a) = ∑ a : Fin m, f a * Real.log (f a) :=
      Finset.sum_congr rfl fun a _ => by rw [← Finset.sum_mul, hPH_stat a]
    rw [h1, h2, h3]; ring
  have hH_PH2_ge : ∑ a : Fin m, f a * shannonEntropy (PH a) ≤ ∑ a : Fin m, f a * shannonEntropy (PH2 a) := by
    have hstep : ∀ a b : Fin m,
        PH2 a b * Real.log (PH2 a b) ≤ ∑ c : Fin m, PH a c * PH c b * Real.log (PH c b) := fun a b => by
      by_cases h0 : PH2 a b = 0
      · rw [h0, zero_mul]
        have hterm0 : ∀ c : Fin m, PH a c * PH c b = 0 := fun c => by
          have hs0 : ∑ u : Fin m, PH a u * PH u b = 0 := by simpa [PH2, Matrix.mul_apply] using h0
          exact (Finset.sum_eq_zero_iff_of_nonneg fun u _ => mul_nonneg (hPH_stoch.1 a u) (hPH_stoch.1 u b)).mp hs0 c (Finset.mem_univ c)
        simp_rw [hterm0, zero_mul, Finset.sum_const_zero]; exact le_rfl
      · have hpos : 0 < PH2 a b := lt_of_le_of_ne (hPH2_stoch.1 a b) (Ne.symm h0)
        have hpt : ∀ c : Fin m, PH a c * PH c b * Real.log (PH2 a b) - PH a c * PH c b * Real.log (PH c b) ≤
            PH a c * (PH2 a b - PH c b) := fun c => by
          by_cases hc0 : PH c b = 0
          · simp only [hc0, mul_zero, zero_mul, sub_zero]; exact mul_nonneg (hPH_stoch.1 a c) hpos.le
          · have hcpos : 0 < PH c b := lt_of_le_of_ne (hPH_stoch.1 c b) (Ne.symm hc0)
            have hlog := Real.log_le_sub_one_of_pos (div_pos hpos hcpos)
            have hmul := mul_le_mul_of_nonneg_left hlog (mul_nonneg (hPH_stoch.1 a c) hcpos.le)
            rw [Real.log_div hpos.ne' hcpos.ne'] at hmul
            have hrw : PH a c * PH c b * (PH2 a b / PH c b - 1) = PH a c * (PH2 a b - PH c b) := by
              field_simp [hcpos.ne']
            linarith
        have hsum := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => hpt c
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at hsum
        have hsum_PH2 : ∑ c : Fin m, PH a c * PH c b = PH2 a b := rfl
        have hrhs0 : ∑ c : Fin m, PH a c * (PH2 a b - PH c b) = 0 := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hPH_stoch.2 a, one_mul, hsum_PH2, sub_self]
        rw [hsum_PH2, hrhs0] at hsum; linarith
    unfold shannonEntropy
    simp_rw [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
    have hle : ∑ a : Fin m, ∑ b : Fin m, f a * (PH2 a b * Real.log (PH2 a b)) ≤
        ∑ a : Fin m, ∑ b : Fin m, f a * (PH a b * Real.log (PH a b)) := by
      calc ∑ a : Fin m, ∑ b : Fin m, f a * (PH2 a b * Real.log (PH2 a b))
          ≤ ∑ a : Fin m, ∑ b : Fin m, f a * ∑ c : Fin m, PH a c * PH c b * Real.log (PH c b) :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hstep a b) (hf_pos a).le
        _ = ∑ c : Fin m, ∑ b : Fin m, (∑ a : Fin m, f a * PH a c) * (PH c b * Real.log (PH c b)) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            have hsw : ∀ b : Fin m, ∑ a : Fin m, ∑ c : Fin m, f a * (PH a c * PH c b * Real.log (PH c b)) =
                ∑ c : Fin m, (∑ a : Fin m, f a * PH a c) * (PH c b * Real.log (PH c b)) := fun b => by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c _ => by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
            simp_rw [hsw]; exact Finset.sum_comm
        _ = ∑ c : Fin m, ∑ b : Fin m, f c * (PH c b * Real.log (PH c b)) :=
            Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by rw [hPH_stat c]
    linarith
  have hH_PH_val : ∑ a : Fin m, f a * shannonEntropy (PH a) =
      ∑ a : Fin m, f a * Real.log ((D_ext a : ℝ) / (s_sz a : ℝ)) := by
    unfold shannonEntropy
    simp_rw [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
    have hpt : ∀ a b : Fin m, -(f a * (PH a b * Real.log (PH a b))) =
        f a * PH a b * Real.log (D_ext a : ℝ) - f a * PH a b * Real.log (s_sz b : ℝ) := fun a b => by
      dsimp only [PH, Matrix.of_apply]
      split_ifs
      · have hsb : (0 : ℝ) < (s_sz b : ℝ) := by exact_mod_cast (by have := hs_pos b; omega : 0 < s_sz b)
        have hDa : (0 : ℝ) < (D_ext a : ℝ) := by exact_mod_cast (by have := hDext_pos a; omega : 0 < D_ext a)
        rw [Real.log_div hsb.ne' hDa.ne']; ring
      · simp
    rw [← Finset.sum_neg_distrib]
    have h1 : ∑ a : Fin m, -(∑ b : Fin m, f a * (PH a b * Real.log (PH a b))) =
        (∑ a : Fin m, ∑ b : Fin m, f a * PH a b * Real.log (D_ext a : ℝ)) -
        (∑ a : Fin m, ∑ b : Fin m, f a * PH a b * Real.log (s_sz b : ℝ)) := by
      simp_rw [← Finset.sum_neg_distrib, hpt, Finset.sum_sub_distrib]
    rw [h1]
    have hA : ∑ a : Fin m, ∑ b : Fin m, f a * PH a b * Real.log (D_ext a : ℝ) =
        ∑ a : Fin m, f a * Real.log (D_ext a : ℝ) :=
      Finset.sum_congr rfl fun a _ => by
        calc ∑ b : Fin m, f a * PH a b * Real.log (D_ext a : ℝ)
            = (f a * Real.log (D_ext a : ℝ)) * ∑ b : Fin m, PH a b := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
          _ = f a * Real.log (D_ext a : ℝ) := by rw [hPH_stoch.2 a, mul_one]
    have hB : ∑ a : Fin m, ∑ b : Fin m, f a * PH a b * Real.log (s_sz b : ℝ) =
        ∑ b : Fin m, f b * Real.log (s_sz b : ℝ) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ => by rw [← Finset.sum_mul, hPH_stat b]
    rw [hA, hB, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hsa : (0 : ℝ) < (s_sz a : ℝ) := by exact_mod_cast (by have := hs_pos a; omega : 0 < s_sz a)
    have hDa : (0 : ℝ) < (D_ext a : ℝ) := by exact_mod_cast (by have := hDext_pos a; omega : 0 < D_ext a)
    rw [Real.log_div hDa.ne' hsa.ne']; ring
  -- Combine `hINV`, `hQD_ent`, `hQH_row_ent`, and `hpi_ttBlowup_block_ineq`!
  refine ⟨π, hπ_pos, hπ_sum, hπ_stat, ?_⟩
  have hsum_ge : ∑ a : Fin m, Ma a * Real.log (3 * (δ : ℝ) + 1) ≤ ∑ u : Fin n, π u * shannonEntropy (QD u) := by
    rw [hQD_ent]
    have hMa_cancel : ∀ a : Fin m, Ma a * (θ / lam a) = (θ / Z) * f a := fun a => by
      dsimp only [Ma]; field_simp [hZ_pos.ne', (hlam_pos a).ne']
    have h1 : (∑ a : Fin m, Ma a * shannonEntropy (QH a)) + (∑ a : Fin m, Ma a * shannonEntropy (pa a)) =
        (∑ a : Fin m, Ma a * (-(1 - 3 * θ / lam a) * Real.log (1 - 3 * θ / lam a) -
            (3 * θ / lam a) * Real.log (θ / lam a) + shannonEntropy (pa a))) +
        (θ / Z) * ((∑ a : Fin m, f a * shannonEntropy (PHstar a)) +
          (∑ a : Fin m, f a * shannonEntropy (PH a)) + (∑ a : Fin m, f a * shannonEntropy (PH2 a))) := by
      simp_rw [hQH_row_ent]
      have hsp : ∀ a : Fin m, Ma a * (-(1 - 3 * θ / lam a) * Real.log (1 - 3 * θ / lam a) -
            (3 * θ / lam a) * Real.log (θ / lam a) +
            (θ / lam a) * (shannonEntropy (PHstar a) + shannonEntropy (PH a) + shannonEntropy (PH2 a))) +
            Ma a * shannonEntropy (pa a) =
          Ma a * (-(1 - 3 * θ / lam a) * Real.log (1 - 3 * θ / lam a) -
            (3 * θ / lam a) * Real.log (θ / lam a) + shannonEntropy (pa a)) +
          (θ / Z) * (f a * shannonEntropy (PHstar a) + f a * shannonEntropy (PH a) + f a * shannonEntropy (PH2 a)) := fun a => by
        have hc := hMa_cancel a
        calc _ = Ma a * (-(1 - 3 * θ / lam a) * Real.log (1 - 3 * θ / lam a) -
              (3 * θ / lam a) * Real.log (θ / lam a) + shannonEntropy (pa a)) +
              (Ma a * (θ / lam a)) * (shannonEntropy (PHstar a) + shannonEntropy (PH a) + shannonEntropy (PH2 a)) := by ring
          _ = _ := by rw [hc]; ring
      rw [← Finset.sum_add_distrib]
      simp_rw [hsp, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp_rw [Finset.sum_add_distrib]
    have h2 : 3 * ∑ a : Fin m, f a * Real.log ((D_ext a : ℝ) / (s_sz a : ℝ)) ≤
        (∑ a : Fin m, f a * shannonEntropy (PHstar a)) +
        (∑ a : Fin m, f a * shannonEntropy (PH a)) + (∑ a : Fin m, f a * shannonEntropy (PH2 a)) := by
      linarith [hH_PH_rev, hH_PH2_ge, hH_PH_val]
    have h3 : (θ / Z) * (3 * ∑ a : Fin m, f a * Real.log ((D_ext a : ℝ) / (s_sz a : ℝ))) =
        ∑ a : Fin m, Ma a * ((3 * θ / lam a) * Real.log ((D_ext a : ℝ) / (s_sz a : ℝ))) := by
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by
        have hc := hMa_cancel a
        calc (θ / Z * 3) * (f a * Real.log ((D_ext a : ℝ) / (s_sz a : ℝ)))
            = 3 * ((θ / Z) * f a) * Real.log ((D_ext a : ℝ) / (s_sz a : ℝ)) := by ring
          _ = 3 * (Ma a * (θ / lam a)) * Real.log ((D_ext a : ℝ) / (s_sz a : ℝ)) := by rw [hc]
          _ = _ := by ring
    have h4 : ∑ a : Fin m, Ma a * (-(1 - 3 * θ / lam a) * Real.log (1 - 3 * θ / lam a) -
          (3 * θ / lam a) * Real.log (θ / lam a) + (3 * θ / lam a) * Real.log ((D_ext a : ℝ) / (s_sz a : ℝ)) +
          shannonEntropy (pa a)) ≤
        (∑ a : Fin m, Ma a * shannonEntropy (QH a)) + (∑ a : Fin m, Ma a * shannonEntropy (pa a)) := by
      have hmul := mul_le_mul_of_nonneg_left h2 (div_nonneg hθ_pos.le hZ_pos.le)
      rw [h1, h3] at *
      have hcomb : ∑ a : Fin m, Ma a * (-(1 - 3 * θ / lam a) * Real.log (1 - 3 * θ / lam a) -
            (3 * θ / lam a) * Real.log (θ / lam a) + (3 * θ / lam a) * Real.log ((D_ext a : ℝ) / (s_sz a : ℝ)) +
            shannonEntropy (pa a)) =
          (∑ a : Fin m, Ma a * (-(1 - 3 * θ / lam a) * Real.log (1 - 3 * θ / lam a) -
            (3 * θ / lam a) * Real.log (θ / lam a) + shannonEntropy (pa a))) +
          ∑ a : Fin m, Ma a * ((3 * θ / lam a) * Real.log ((D_ext a : ℝ) / (s_sz a : ℝ))) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a _ => by ring
      linarith
    calc ∑ a : Fin m, Ma a * Real.log (3 * (δ : ℝ) + 1)
        ≤ ∑ a : Fin m, Ma a * (-(1 - 3 * θ / lam a) * Real.log (1 - 3 * θ / lam a) -
            (3 * θ / lam a) * Real.log (θ / lam a) + (3 * θ / lam a) * Real.log ((D_ext a : ℝ) / (s_sz a : ℝ)) +
            shannonEntropy (pa a)) :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
            (hpi_ttBlowup_block_ineq δ (D_ext a) (s_sz a) hδ1 (hδ_le a) (hs_pos a)) (hMa_pos a).le
      _ ≤ _ := h4
  rw [← Finset.sum_mul, hMa_sum, one_mul] at hsum_ge
  exact hsum_ge.trans hINV

end DATG.Capstone
