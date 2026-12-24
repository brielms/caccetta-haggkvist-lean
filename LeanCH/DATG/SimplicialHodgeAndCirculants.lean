/-
  LeanCH/DATG/SimplicialHodgeAndCirculants.lean
  Stage `§5.24` Modular Leaf Module #3 (Module 30) — General-Graph Weighted
  Simplicial Hodge 1-Laplacian, Binary 2-Coboundary Quantization,
  Hodge–Kendall–Babington Smith Law, Spectral `QFree(3)` Obstruction,
  Two-Sided Harmonic-Fraction Sandwich (Binary `QFree(3)` & Coupled `DualRowTri`),
  and Exact 2-Mode Hodge Decomposition + All-`k` SOS Maximality of All Tight
  All-`q` Interval Circulants `C_n^{1..k}`. (`DATG Ext #3` §5, Thms 5.1, 5.3, 5.4.)

  Part of the modularized `DATG.Capstone` theorem catalog.
-/
import LeanCH.DATG.HodgeAndFredholm
import LeanCH.DATG.AllQComplementaryGames

open scoped BigOperators Classical
open Finset

namespace DATG.Capstone

/-! ==========================================================================
    §5.24C. Weighted Simplicial Hodge 1-Laplacian, Hodge–KBS Law,
            Harmonic-Fraction Sandwich, & Tight Interval Circulants `C_n^{1..k}`
    ========================================================================== -/

/-! ### Part 1 — Weighted Simplicial Hodge 1-Laplacian & Hodge–KBS Identity
    (`Ext #3` Thm 5.1) -/

/-- Weighted 1-cochain squared norm `‖f‖²_{1,W} = (1/2) ∑_{i,j} x_i x_j W_{ij} f_{ij}²`. -/
noncomputable def cochainNormSq {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (f : Fin n → Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, x i * x j * W i j * (f i j) ^ 2

/-- Weighted divergence `(δ_0^* f)_i = ∑_j x_j W_{ij} f_{ij}`. -/
def weightedDiv {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (f : Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin n, x j * W i j * f i j

/-- Weighted divergence squared norm `‖δ_0^* f‖²_x = ∑_i x_i (δ_0^* f)_i²`. -/
def weightedDivNormSq {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (f : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i * (weightedDiv W x f i) ^ 2

/-- Weighted triangle curl energy `(1/6) ‖δ_1 f‖²_W`. -/
noncomputable def weightedCurlEnergy {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (f : Fin n → Fin n → ℝ) : ℝ :=
  (1 / 6 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
    x i * x j * x k * W i j * W j k * W k i * (f i j + f j k + f k i) ^ 2

/-- Weighted Hodge 1-Laplacian energy `⟨f, ℒ_1^{Hodge} f⟩_{1,W} = ‖δ_0^* f‖²_x + (1/6) ‖δ_1 f‖²_W`. -/
noncomputable def hodge1Energy {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (f : Fin n → Fin n → ℝ) : ℝ :=
  weightedDivNormSq W x f + weightedCurlEnergy W x f

/-- Weighted ordered triangle count `t_3(W, x) = ∑_{i,j,k} x_i x_j x_k W_{ij} W_{jk} W_{ki}`. -/
def weightedTriSum {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, x i * x j * x k * W i j * W j k * W k i

/-- Weighted directed 3-cycle trace `T_3(D, x) = ∑_{i,j,k} x_i A_{ij} x_j A_{jk} x_k A_{ki}`. -/
noncomputable def dirTriTrace {n : ℕ} (D : OrientedDigraph n) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
    x i * D.adjMat i j * x j * D.adjMat j k * x k * D.adjMat k i

/-- **Theorem 5.1(1) (`Ext #3`) — Exact Binary 2-Coboundary Quantization:**
    For every `OrientedDigraph n` `D` with `W = A + Aᵀ` and `u = A - Aᵀ`,
    `(1/6) ‖δ_1 u‖²_W = (1/6) t_3(W, x) + (8/3) T_3(D, x)`. -/
theorem binary_twoCoboundary_quantization {n : ℕ} (D : OrientedDigraph n) (x : Fin n → ℝ) :
    let W := D.adjMat + D.adjMat.transpose
    let u : Fin n → Fin n → ℝ := fun i j => D.adjMat i j - D.adjMat j i
    weightedCurlEnergy W x u = (1 / 6 : ℝ) * weightedTriSum W x + (8 / 3 : ℝ) * dirTriTrace D x := by
  intro W u
  have hpt : ∀ i j k : Fin n,
      W i j * W j k * W k i * (u i j + u j k + u k i) ^ 2 =
        W i j * W j k * W k i +
        8 * (D.adjMat i j * D.adjMat j k * D.adjMat k i +
             D.adjMat j i * D.adjMat k j * D.adjMat i k) := by
    intro i j k
    have hpair : ∀ a b : Fin n,
        (D.adjMat a b = 0 ∧ D.adjMat b a = 0) ∨
        (D.adjMat a b = 1 ∧ D.adjMat b a = 0) ∨
        (D.adjMat a b = 0 ∧ D.adjMat b a = 1) := fun a b => by
      simp only [OrientedDigraph.adjMat, Matrix.of_apply]
      by_cases h1 : D.adj a b = true
      · have h2 : D.adj b a = false := D.antisymm a b h1
        exact Or.inr (Or.inl ⟨by simp [h1], by simp [h2]⟩)
      · by_cases h2 : D.adj b a = true
        · exact Or.inr (Or.inr ⟨by simp [h1], by simp [h2]⟩)
        · exact Or.inl ⟨by simp [h1], by simp [h2]⟩
    rcases hpair i j with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
      rcases hpair j k with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;>
      rcases hpair k i with ⟨h3a, h3b⟩ | ⟨h3a, h3b⟩ | ⟨h3a, h3b⟩ <;>
      simp only [W, u, Matrix.add_apply, Matrix.transpose_apply, h1a, h1b, h2a, h2b, h3a, h3b] <;>
      norm_num
  have hrev_eq : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        x i * x j * x k * (D.adjMat j i * D.adjMat k j * D.adjMat i k) = dirTriTrace D x := by
    unfold dirTriTrace
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have hfwd_eq : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        x i * x j * x k * (D.adjMat i j * D.adjMat j k * D.adjMat k i) = dirTriTrace D x := by
    unfold dirTriTrace
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by ring
  unfold weightedCurlEnergy weightedTriSum
  have hexp : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        x i * x j * x k * W i j * W j k * W k i * (u i j + u j k + u k i) ^ 2 =
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, x i * x j * x k * W i j * W j k * W k i) +
      16 * dirTriTrace D x := by
    have hrew : ∀ i j k : Fin n,
        x i * x j * x k * W i j * W j k * W k i * (u i j + u j k + u k i) ^ 2 =
          x i * x j * x k * W i j * W j k * W k i +
          8 * (x i * x j * x k * (D.adjMat i j * D.adjMat j k * D.adjMat k i)) +
          8 * (x i * x j * x k * (D.adjMat j i * D.adjMat k j * D.adjMat i k)) := fun i j k => by
      linear_combination (x i * x j * x k) * hpt i j k
    simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, hfwd_eq, hrev_eq]
    ring
  rw [hexp]; ring

/-- **Theorem 5.1(2) (`Ext #3`) — General-Graph Hodge–Kendall–Babington Smith Identity:**
    `(8/3) T_3(D, x) = hodge1Energy W x u - weightedDivNormSq W x u - (1/6) t_3(W, x)`. -/
theorem general_graph_hodge_kbs_identity {n : ℕ} (D : OrientedDigraph n) (x : Fin n → ℝ) :
    let W := D.adjMat + D.adjMat.transpose
    let u : Fin n → Fin n → ℝ := fun i j => D.adjMat i j - D.adjMat j i
    (8 / 3 : ℝ) * dirTriTrace D x =
      hodge1Energy W x u - weightedDivNormSq W x u - (1 / 6 : ℝ) * weightedTriSum W x := by
  intro W u
  unfold hodge1Energy
  linarith [binary_twoCoboundary_quantization D x]

/-- On any `QFree(3)` oriented digraph, `dirTriTrace D x = 0` identically. -/
theorem qfree3_dirTriTrace_eq_zero {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 3) (x : Fin n → ℝ) :
    dirTriTrace D x = 0 := by
  unfold dirTriTrace
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
  simp only [OrientedDigraph.adjMat, Matrix.of_apply]
  by_cases h1 : D.adj i j = true
  · by_cases h2 : D.adj j k = true
    · by_cases h3 : D.adj k i = true
      · exact absurd ⟨3, by omega, by omega, i, j, h1, k, h2, i, h3, rfl⟩ hfree
      · simp [h3]
    · simp [h2]
  · simp [h1]

/-- Norm of the binary orientation cochain `u = A - Aᵀ` equals `ā = ∑_{i,j} x_i x_j A_{ij}`. -/
lemma cochainNormSq_orientation_eq_density {n : ℕ} (D : OrientedDigraph n) (x : Fin n → ℝ) :
    let W := D.adjMat + D.adjMat.transpose
    let u : Fin n → Fin n → ℝ := fun i j => D.adjMat i j - D.adjMat j i
    cochainNormSq W x u = ∑ i : Fin n, ∑ j : Fin n, x i * x j * D.adjMat i j := by
  intro W u
  unfold cochainNormSq
  have hpt : ∀ i j : Fin n, W i j * (u i j) ^ 2 = D.adjMat i j + D.adjMat j i := fun i j => by
    simp only [W, u, Matrix.add_apply, Matrix.transpose_apply, OrientedDigraph.adjMat, Matrix.of_apply]
    by_cases h1 : D.adj i j = true
    · have h2 : D.adj j i = false := D.antisymm i j h1
      simp [h1, h2]
    · by_cases h2 : D.adj j i = true <;> simp [h1, h2]
  have hrew : ∀ i j : Fin n, x i * x j * W i j * (u i j) ^ 2 =
      x i * x j * D.adjMat i j + x i * x j * D.adjMat j i := fun i j => by
    linear_combination (x i * x j) * hpt i j
  simp_rw [hrew, Finset.sum_add_distrib]
  have hsw : ∑ i : Fin n, ∑ j : Fin n, x i * x j * D.adjMat j i =
      ∑ i : Fin n, ∑ j : Fin n, x i * x j * D.adjMat i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hsw]; ring

/-- **Theorem 5.1(3) (`Ext #3`) — Spectral `QFree(3)` Obstruction & Eulerian Corollary:** -/
theorem hodge_spectral_qfree3_obstruction {n : ℕ} (D : OrientedDigraph n) (x : Fin n → ℝ)
    (uH uPerp : Fin n → Fin n → ℝ) (Lam1 : ℝ)
    (hnorm : cochainNormSq (D.adjMat + D.adjMat.transpose) x
        (fun i j => D.adjMat i j - D.adjMat j i) =
      cochainNormSq (D.adjMat + D.adjMat.transpose) x uH +
      cochainNormSq (D.adjMat + D.adjMat.transpose) x uPerp)
    (hspec : Lam1 * cochainNormSq (D.adjMat + D.adjMat.transpose) x uPerp ≤
      hodge1Energy (D.adjMat + D.adjMat.transpose) x (fun i j => D.adjMat i j - D.adjMat j i)) :
    let W := D.adjMat + D.adjMat.transpose
    let u : Fin n → Fin n → ℝ := fun i j => D.adjMat i j - D.adjMat j i
    (Lam1 * (cochainNormSq W x u - cochainNormSq W x uH) -
      weightedDivNormSq W x u - (1 / 6 : ℝ) * weightedTriSum W x ≤
      (8 / 3 : ℝ) * dirTriTrace D x) ∧
    (cochainNormSq W x uH = 0 → weightedDivNormSq W x u = 0 →
      weightedTriSum W x / 6 < Lam1 * (∑ i : Fin n, ∑ j : Fin n, x i * x j * D.adjMat i j) →
      0 < dirTriTrace D x ∧ D.hasDirectedCycleLe 3) := by
  intro W u
  have hkbs := general_graph_hodge_kbs_identity D x
  have hmain : Lam1 * (cochainNormSq W x u - cochainNormSq W x uH) -
      weightedDivNormSq W x u - (1 / 6 : ℝ) * weightedTriSum W x ≤
      (8 / 3 : ℝ) * dirTriTrace D x := by
    have hdiff : cochainNormSq W x u - cochainNormSq W x uH = cochainNormSq W x uPerp := by
      linarith
    rw [hdiff]; linarith
  refine ⟨hmain, fun hH0 hdiv0 hgt => ?_⟩
  rw [hH0, hdiv0, sub_zero, sub_zero, cochainNormSq_orientation_eq_density] at hmain
  have hpos : 0 < dirTriTrace D x := by linarith
  refine ⟨hpos, ?_⟩
  by_contra hfree
  linarith [qfree3_dirTriTrace_eq_zero D hfree x]

/-! ### Part 2 — Two-Sided Harmonic-Fraction Sandwich (`Ext #3` Thm 5.3) -/

/-- **Theorem 5.3(1) (`Ext #3`) — Upper Harmonic-Fraction Ceiling:**
    Applies simultaneously to binary `QFree(3)` orientations AND coupled `DualRowTri` cochains
    satisfying `(δ_1 u)_{ijk}² ≥ 1` on every triangle (so `t_3 / 6 ≤ (1/6) ‖δ_1 u‖²_W`). -/
theorem harmonic_fraction_sandwich_upper {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (u : Fin n → Fin n → ℝ) (nH nEx nCoex abar lamMaxDown lamMaxUp : ℝ)
    (habar : 0 < abar) (hDown : 0 < lamMaxDown) (hUp : 0 < lamMaxUp)
    (hsplit : nH + nEx + nCoex ≤ abar)
    (hEx : weightedDivNormSq W x u ≤ lamMaxDown * nEx)
    (hCoex : weightedCurlEnergy W x u ≤ lamMaxUp * nCoex)
    (hcurl : weightedTriSum W x / 6 ≤ weightedCurlEnergy W x u) :
    nH / abar ≤
      1 - weightedTriSum W x / (6 * abar * lamMaxUp) -
        weightedDivNormSq W x u / (abar * lamMaxDown) := by
  have hEx_lb : weightedDivNormSq W x u / lamMaxDown ≤ nEx :=
    (div_le_iff₀ hDown).mpr (by linarith)
  have hCoex_lb : weightedTriSum W x / (6 * lamMaxUp) ≤ nCoex := by
    rw [div_le_iff₀ (by positivity : 0 < 6 * lamMaxUp)]
    linarith
  have hnH : nH ≤ abar - weightedTriSum W x / (6 * lamMaxUp) -
      weightedDivNormSq W x u / lamMaxDown := by linarith
  have hdiv := div_le_div_of_nonneg_right hnH habar.le
  have hR : (abar - weightedTriSum W x / (6 * lamMaxUp) -
        weightedDivNormSq W x u / lamMaxDown) / abar =
      1 - weightedTriSum W x / (6 * abar * lamMaxUp) -
        weightedDivNormSq W x u / (abar * lamMaxDown) := by
    field_simp [habar.ne', hDown.ne', hUp.ne']
  rwa [hR] at hdiv

/-- **Theorem 5.3(2) (`Ext #3`) — Lower Harmonic-Fraction Floor for Binary `QFree(3)`:** -/
theorem harmonic_fraction_sandwich_lower {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 3) (x : Fin n → ℝ)
    (nH abar Lam1 : ℝ) (habar : 0 < abar) (hLam1 : 0 < Lam1)
    (hspec : Lam1 * (abar - nH) ≤
      hodge1Energy (D.adjMat + D.adjMat.transpose) x (fun i j => D.adjMat i j - D.adjMat j i)) :
    let W := D.adjMat + D.adjMat.transpose
    let u : Fin n → Fin n → ℝ := fun i j => D.adjMat i j - D.adjMat j i
    1 - (weightedTriSum W x / 6 + weightedDivNormSq W x u) / (Lam1 * abar) ≤ nH / abar := by
  intro W u
  have hT0 := qfree3_dirTriTrace_eq_zero D hfree x
  have hE : hodge1Energy W x u = weightedTriSum W x / 6 + weightedDivNormSq W x u := by
    unfold hodge1Energy
    have hq := binary_twoCoboundary_quantization D x
    dsimp at hq
    linarith
  rw [hE] at hspec
  have hsub : abar - (weightedTriSum W x / 6 + weightedDivNormSq W x u) / Lam1 ≤ nH := by
    have : abar - nH ≤ (weightedTriSum W x / 6 + weightedDivNormSq W x u) / Lam1 :=
      (le_div_iff₀ hLam1).mpr (by linarith)
    linarith
  have hdiv := div_le_div_of_nonneg_right hsub habar.le
  have hL : (abar - (weightedTriSum W x / 6 + weightedDivNormSq W x u) / Lam1) / abar =
      1 - (weightedTriSum W x / 6 + weightedDivNormSq W x u) / (Lam1 * abar) := by
    field_simp [habar.ne', hLam1.ne']
  rwa [hL] at hdiv

/-! ### Part 3 — Exact 2-Mode Hodge Decomposition & All-`k` SOS Maximality
    of All Tight All-`q` Interval Circulants `C_n^{1..k}` (`Ext #3` Thm 5.4) -/

/-- Translation-invariant up-Laplacian quadratic form `cᵀ H(0) c` on `C_n^{1..k}` (`n ≥ 3k + 1`).
    Normalization matches `Ext #3` Thm 5.4(2, 4) verbatim:
    `circUpCurlQuad k v = (2k + 1) ∑ v_s²` and `(2k + 1) ∑ c_s² - circUpCurlQuad k c = (1/3) W_0(c)`
    (multiplying both sides by `1/2` gives the unordered-pair normalization with `1/6`). -/
def circUpCurlQuad (k : ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ a ∈ Finset.Icc 1 k, ∑ b ∈ Finset.Icc 1 k,
    if a + b ≤ k then (c a + c b - c (a + b)) ^ 2 else 0

private lemma sum_Icc_nat (k : ℕ) :
    ∑ s ∈ Finset.Icc 1 k, (s : ℝ) = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hI : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hI, Finset.sum_insert (by simp), ih]; push_cast; ring

private lemma sum_Icc_sq (k : ℕ) :
    ∑ s ∈ Finset.Icc 1 k, (s : ℝ) ^ 2 = (k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) / 6 := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hI : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hI, Finset.sum_insert (by simp), ih]; push_cast; ring

/-- **Theorem 5.4(1) (`Ext #3`) — Exact Harmonic Mode `h(s) = s`:**
    `h(a) + h(b) - h(a + b) = 0` for all `a, b`, hence `circUpCurlQuad k h = 0`. -/
theorem intervalCirculant_harmonic_mode_zero (k : ℕ) :
    let h : ℕ → ℝ := fun s => (s : ℝ)
    (∀ a b : ℕ, h a + h b - h (a + b) = 0) ∧ circUpCurlQuad k h = 0 := by
  intro h
  have hzero : ∀ a b : ℕ, h a + h b - h (a + b) = 0 := fun a b => by
    dsimp [h]; push_cast; ring
  refine ⟨hzero, ?_⟩
  unfold circUpCurlQuad
  exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
    split_ifs <;> simp [hzero]

/-- **Theorem 5.4(2a) (`Ext #3`) — Orthogonality `h ⊥ v`:**
    For `h(s) = s` and `v(s) = (2k + 1) - 3s`, `∑_{s=1}^k h(s) v(s) = 0`. -/
theorem intervalCirculant_v_ortho_h (k : ℕ) :
    ∑ s ∈ Finset.Icc 1 k, (s : ℝ) * ((2 * (k : ℝ) + 1) - 3 * (s : ℝ)) = 0 := by
  have hpt : ∀ s : ℕ, (s : ℝ) * ((2 * (k : ℝ) + 1) - 3 * (s : ℝ)) =
      (2 * (k : ℝ) + 1) * (s : ℝ) - 3 * (s : ℝ) ^ 2 := fun s => by ring
  simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_Icc_nat, sum_Icc_sq]
  ring

/-- **Theorem 5.4(3) (`Ext #3`) — Exact 2-Mode Split & Harmonic Fraction `(3k + 3)/(4k + 2)`:** -/
theorem intervalCirculant_twoMode_split_and_fraction (k : ℕ) (hk : 1 ≤ k) :
    let h : ℕ → ℝ := fun s => (s : ℝ)
    let v : ℕ → ℝ := fun s => (2 * (k : ℝ) + 1) - 3 * (s : ℝ)
    (∀ s : ℕ, (1 : ℝ) = (3 / (2 * (k : ℝ) + 1)) * h s + (1 / (2 * (k : ℝ) + 1)) * v s) ∧
    (∑ s ∈ Finset.Icc 1 k, ((3 / (2 * (k : ℝ) + 1)) * h s) ^ 2) / (k : ℝ) =
      (3 * (k : ℝ) + 3) / (4 * (k : ℝ) + 2) := by
  intro h v
  have h2k1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  constructor
  · intro s; dsimp [h, v]; field_simp [h2k1]; ring
  · have hsum : ∑ s ∈ Finset.Icc 1 k, ((3 / (2 * (k : ℝ) + 1)) * h s) ^ 2 =
        (9 / (2 * (k : ℝ) + 1) ^ 2) * ∑ s ∈ Finset.Icc 1 k, (s : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by dsimp only [h]; field_simp [h2k1]; ring
    rw [hsum, sum_Icc_sq]
    field_simp [h2k1, hk_ne]; ring

/-- **Theorem 5.4(2b) (`Ext #3`) — Exact Curl Eigenvector `H(0) v = (2k + 1) v`:**
    Both the pointwise action formula `(2(k - r) - (r - 1))(2k + 1) = (2k + 1) v(r)`
    and the Rayleigh identity `circUpCurlQuad k v = (2k + 1) ∑_{s=1}^k v(s)²`. -/
theorem intervalCirculant_v_upLaplacian_eigen (k : ℕ) :
    let v : ℕ → ℝ := fun s => (2 * (k : ℝ) + 1) - 3 * (s : ℝ)
    (∀ r ∈ Finset.Icc 1 k,
      (2 * ((k : ℝ) - (r : ℝ)) - ((r : ℝ) - 1)) * (2 * (k : ℝ) + 1) =
        (2 * (k : ℝ) + 1) * v r) ∧
    circUpCurlQuad k v = (2 * (k : ℝ) + 1) * ∑ s ∈ Finset.Icc 1 k, (v s) ^ 2 := by
  intro v
  constructor
  · intro r _; dsimp [v]; ring
  · have hcurl_const : ∀ a b : ℕ, v a + v b - v (a + b) = 2 * (k : ℝ) + 1 := fun a b => by
      dsimp [v]; push_cast; ring
    have hLHS : circUpCurlQuad k v =
        (2 * (k : ℝ) + 1) ^ 2 * ((k : ℝ) * ((k : ℝ) - 1) / 2) := by
      unfold circUpCurlQuad
      have hpt : ∀ a ∈ Finset.Icc 1 k,
          ∑ b ∈ Finset.Icc 1 k, (if a + b ≤ k then (v a + v b - v (a + b)) ^ 2 else 0) =
            (2 * (k : ℝ) + 1) ^ 2 * ((k - a : ℕ) : ℝ) := fun a ha => by
        have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
        have hak : a ≤ k := (Finset.mem_Icc.mp ha).2
        have hrew : ∀ b ∈ Finset.Icc 1 k,
            (if a + b ≤ k then (v a + v b - v (a + b)) ^ 2 else 0) =
              if b ≤ k - a then (2 * (k : ℝ) + 1) ^ 2 else 0 := fun b _ => by
          rw [hcurl_const a b]
          by_cases h : a + b ≤ k
          · simp [h, show b ≤ k - a by omega]
          · simp [h, show ¬b ≤ k - a by omega]
        rw [Finset.sum_congr rfl hrew, ← Finset.sum_filter]
        have hf : (Finset.Icc 1 k).filter (fun b => b ≤ k - a) = Finset.Icc 1 (k - a) := by
          ext b; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        rw [hf, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_comm]
        have : k - a + 1 - 1 = k - a := by omega
        rw [this]
      rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
      congr 1
      have hsum_sub : ∑ a ∈ Finset.Icc 1 k, ((k - a : ℕ) : ℝ) =
          (k : ℝ) * ((k : ℝ) - 1) / 2 := by
        have h1 : ∀ a ∈ Finset.Icc 1 k, ((k - a : ℕ) : ℝ) = (k : ℝ) - (a : ℝ) := fun a ha =>
          Nat.cast_sub (Finset.mem_Icc.mp ha).2
        rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
          nsmul_eq_mul, sum_Icc_nat]
        cases k with
        | zero => simp
        | succ k' =>
            have : k' + 1 + 1 - 1 = k' + 1 := by omega
            rw [this]; push_cast; ring
      exact hsum_sub
    have hRHS : ∑ s ∈ Finset.Icc 1 k, (v s) ^ 2 =
        (2 * (k : ℝ) + 1) * ((k : ℝ) * ((k : ℝ) - 1) / 2) := by
      have hpt : ∀ s : ℕ, (v s) ^ 2 =
          (2 * (k : ℝ) + 1) ^ 2 - 6 * (2 * (k : ℝ) + 1) * (s : ℝ) + 9 * (s : ℝ) ^ 2 := fun s => by
        dsimp [v]; ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, sum_Icc_nat, sum_Icc_sq]
      cases k with
      | zero => simp
      | succ k' =>
          have : k' + 1 + 1 - 1 = k' + 1 := by omega
          rw [this]; push_cast; ring
    rw [hLHS, hRHS]; ring

/-- **Theorem 5.4(4) (`Ext #3`) — All-`k` Exact SOS Maximality Identity on `C_n^{1..k}`:**
    Proved for ALL `k : ℕ` via the exact skew-1-cochain Hodge identity on `ZMod (2k + 1)`:
    `(2k + 1) ∑_{s=1}^k c_s² - circUpCurlQuad k c = (1/3) ∑_{a,b,d ∈ [1..k], a+b+d=2k+1} (c_a+c_b+c_d)² ≥ 0`. -/
theorem intervalCirculant_upLaplacian_sos_maximality (k : ℕ) (c : ℕ → ℝ) :
    ((2 * (k : ℝ) + 1) * (∑ s ∈ Finset.Icc 1 k, (c s) ^ 2) - circUpCurlQuad k c =
      (1 / 3 : ℝ) * ∑ a ∈ Finset.Icc 1 k, ∑ b ∈ Finset.Icc 1 k, ∑ d ∈ Finset.Icc 1 k,
        if a + b + d = 2 * k + 1 then (c a + c b + c d) ^ 2 else 0) ∧
    circUpCurlQuad k c ≤ (2 * (k : ℝ) + 1) * ∑ s ∈ Finset.Icc 1 k, (c s) ^ 2 := by
  let N := 2 * k + 1
  have : NeZero N := ⟨by dsimp [N]; omega⟩
  let g : ZMod N → ℝ := fun x =>
    if x.val = 0 then 0 else if x.val ≤ k then c x.val else -c (N - x.val)
  let Pos : Finset (ZMod N) := Finset.univ.filter fun x => 1 ≤ x.val ∧ x.val ≤ k
  let Neg : Finset (ZMod N) := Finset.univ.filter fun x => k + 1 ≤ x.val
  have hg_zero : ∀ x : ZMod N, x.val = 0 → g x = 0 := fun x hx => by
    dsimp [g]; rw [ite_eq_left hx]
  have hg_pos : ∀ x ∈ Pos, g x = c x.val := fun x hx => by
    have ⟨h1, h2⟩ := (Finset.mem_filter.mp hx).2
    dsimp [g]; rw [ite_eq_right (by omega), ite_eq_left h2]
  have hg_neg : ∀ x : ZMod N, g (-x) = -g x := fun x => by
    dsimp [g]
    by_cases hx0 : x.val = 0
    · have hx : x = 0 := (ZMod.val_eq_zero x).mp hx0
      subst hx; simp
    · have hxlt : x.val < N := x.val_lt
      have hneg_val : (-x).val = N - x.val := by
        rw [ZMod.neg_val]; simp [show x ≠ 0 from fun h => hx0 (by simp [h])]
      rw [hneg_val]
      have hnz : N - x.val ≠ 0 := by omega
      simp only [hx0, hnz, ↓reduceIte]
      by_cases hle : x.val ≤ k
      · have hnot : ¬N - x.val ≤ k := by omega
        simp only [hle, hnot, ↓reduceIte]
        have heq : N - (N - x.val) = x.val := by omega
        rw [heq]
      · have hle' : N - x.val ≤ k := by omega
        simp only [hle, hle', ↓reduceIte]; ring
  have hsum_g : ∑ x : ZMod N, g x = 0 := by
    have hsw : ∑ x : ZMod N, g (-x) = ∑ x : ZMod N, g x :=
      Equiv.sum_comp (Equiv.neg (ZMod N)) g
    simp_rw [hg_neg, Finset.sum_neg_distrib] at hsw
    linarith
  have hpos_set_bij : ∀ f : ℕ → ℝ,
      ∑ x ∈ Finset.univ.filter (fun x : ZMod N => 1 ≤ x.val ∧ x.val ≤ k), f x.val =
        ∑ s ∈ Finset.Icc 1 k, f s := fun f =>
    Finset.sum_bij (fun x _ => x.val)
      (fun x hx => Finset.mem_Icc.mpr (Finset.mem_filter.mp hx).2)
      (fun x1 _ x2 _ heq => ZMod.val_injective N heq)
      (fun s hs => ⟨(s : ZMod N),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hs' := Finset.mem_Icc.mp hs
          rw [ZMod.val_natCast_of_lt (by omega)]; exact hs'⟩,
        ZMod.val_natCast_of_lt (by have := (Finset.mem_Icc.mp hs).2; omega)⟩)
      (fun _ _ => rfl)
  have hsq_g : ∑ x : ZMod N, (g x) ^ 2 = 2 * ∑ s ∈ Finset.Icc 1 k, (c s) ^ 2 := by
    have hpart : ∀ x : ZMod N, (g x) ^ 2 =
        (if x ∈ Pos then (g x) ^ 2 else 0) + (if x ∈ Neg then (g x) ^ 2 else 0) := fun x => by
      by_cases h0 : x.val = 0
      · have hp : x ∉ Pos := by simp [Pos, h0]
        have hn : x ∉ Neg := by simp [Neg, h0]
        rw [hg_zero x h0, ite_eq_right hp, ite_eq_right hn]; ring
      · by_cases hle : x.val ≤ k
        · have hp : x ∈ Pos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hle⟩
          have hn : x ∉ Neg := by simp [Neg]; omega
          simp [hp, hn]
        · have hp : x ∉ Pos := by simp [Pos]; omega
          have hn : x ∈ Neg := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
          simp [hp, hn]
    rw [Finset.sum_congr rfl fun x _ => hpart x, Finset.sum_add_distrib,
      ← Finset.sum_filter, ← Finset.sum_filter]
    have hP : ∑ x ∈ Pos, (g x) ^ 2 = ∑ s ∈ Finset.Icc 1 k, (c s) ^ 2 := by
      have : ∑ x ∈ Pos, (g x) ^ 2 = ∑ x ∈ Pos, (c x.val) ^ 2 :=
        Finset.sum_congr rfl fun x hx => by rw [hg_pos x hx]
      rw [this, hpos_set_bij (fun s => (c s) ^ 2)]
    have hNeg : ∑ x ∈ Neg, (g x) ^ 2 = ∑ x ∈ Pos, (g x) ^ 2 :=
      Finset.sum_bij (fun x _ => -x)
        (fun x hx => by
          have hx1 : k + 1 ≤ x.val := (Finset.mem_filter.mp hx).2
          have hx2 : x.val < N := x.val_lt
          have hnv : (-x).val = N - x.val := by
            rw [ZMod.neg_val]; simp [show x ≠ 0 from fun h => by simp [h] at hx1]
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩ <;> omega)
        (fun _ _ _ _ h => neg_injective h)
        (fun y hy => by
          have ⟨hy1, hy2⟩ := (Finset.mem_filter.mp hy).2
          have hnv : (-y).val = N - y.val := by
            rw [ZMod.neg_val]; simp [show y ≠ 0 from fun h => by simp [h] at hy1]
          exact ⟨-y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, neg_neg y⟩)
        (fun x _ => by rw [hg_neg]; ring)
    have hf1 : Finset.univ.filter (fun x : ZMod N => x ∈ Pos) = Pos := by ext x; simp
    have hf2 : Finset.univ.filter (fun x : ZMod N => x ∈ Neg) = Neg := by ext x; simp
    rw [hf1, hf2, hNeg, hP]; ring
  -- Evaluate total triple sum `T = ∑_{x,y,z : x+y+z=0} (g x + g y + g z)²` algebraically.
  let T : ℝ := ∑ x : ZMod N, ∑ y : ZMod N, ∑ z : ZMod N,
    if x + y + z = 0 then (g x + g y + g z) ^ 2 else 0
  have hT_val : T = 6 * (2 * (k : ℝ) + 1) * ∑ s ∈ Finset.Icc 1 k, (c s) ^ 2 := by
    have hred : T = ∑ x : ZMod N, ∑ y : ZMod N, (g x + g y - g (x + y)) ^ 2 := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single (-(x + y))]
      · rw [add_neg_cancel, ite_eq_left rfl, hg_neg]; ring
      · intro z _ hne
        have : x + y + z ≠ 0 := fun h => hne (eq_neg_of_add_eq_zero_right h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hred]
    have hexp : ∀ x y : ZMod N, (g x + g y - g (x + y)) ^ 2 =
        (g x) ^ 2 + (g y) ^ 2 + (g (x + y)) ^ 2 +
        2 * (g x * g y) - 2 * (g x * g (x + y)) - 2 * (g y * g (x + y)) := fun x y => by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hs1 : ∑ x : ZMod N, ∑ y : ZMod N, (g x) ^ 2 = (N : ℝ) * ∑ x : ZMod N, (g x) ^ 2 := by
      simp_rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum]
    have hs2 : ∑ x : ZMod N, ∑ y : ZMod N, (g y) ^ 2 = (N : ℝ) * ∑ y : ZMod N, (g y) ^ 2 := by
      simp_rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    have hs3 : ∑ x : ZMod N, ∑ y : ZMod N, (g (x + y)) ^ 2 = (N : ℝ) * ∑ z : ZMod N, (g z) ^ 2 := by
      have hsh : ∀ x : ZMod N, ∑ y : ZMod N, (g (x + y)) ^ 2 = ∑ z : ZMod N, (g z) ^ 2 := fun x =>
        Equiv.sum_comp (Equiv.addLeft x) (fun z => (g z) ^ 2)
      simp_rw [hsh, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    have hcr1 : ∑ x : ZMod N, ∑ y : ZMod N, g x * g y = 0 := by
      simp_rw [← Finset.mul_sum, hsum_g, mul_zero, Finset.sum_const_zero]
    have hcr2 : ∑ x : ZMod N, ∑ y : ZMod N, g x * g (x + y) = 0 := by
      have hsh : ∀ x : ZMod N, ∑ y : ZMod N, g (x + y) = 0 := fun x => by
        have hcomp : ∑ y : ZMod N, g (x + y) = ∑ z : ZMod N, g z :=
          Equiv.sum_comp (Equiv.addLeft x) g
        rw [hcomp, hsum_g]
      simp_rw [← Finset.mul_sum, hsh, mul_zero, Finset.sum_const_zero]
    have hcr3 : ∑ x : ZMod N, ∑ y : ZMod N, g y * g (x + y) = 0 := by
      rw [Finset.sum_comm]
      have hsh : ∀ y : ZMod N, ∑ x : ZMod N, g (x + y) = 0 := fun y => by
        have hcomp : ∑ x : ZMod N, g (x + y) = ∑ z : ZMod N, g z :=
          Equiv.sum_comp (Equiv.addRight y) g
        rw [hcomp, hsum_g]
      simp_rw [← Finset.mul_sum, hsh, mul_zero, Finset.sum_const_zero]
    have hshL : ∀ i : ZMod N, ∑ j : ZMod N, g (i + j) = 0 := fun i =>
      (Equiv.sum_comp (Equiv.addLeft i) g).trans hsum_g
    rw [hs1, hs2, hs3, hcr3, hsum_g]
    simp_rw [hshL, mul_zero, Finset.sum_const_zero]
    rw [hsq_g]
    have hNR : (N : ℝ) = 2 * (k : ℝ) + 1 := by dsimp [N]; push_cast; ring
    rw [hNR]; ring
  -- Partition `T` into the 8 sign blocks `(±, ±, ±)` on `ZMod N`.
  let blk : Finset (ZMod N) → Finset (ZMod N) → Finset (ZMod N) → ℝ := fun A B C =>
    ∑ x ∈ A, ∑ y ∈ B, ∑ z ∈ C, if x + y + z = 0 then (g x + g y + g z) ^ 2 else 0
  have hT_split : T =
      blk Pos Pos Pos + blk Neg Neg Neg +
      blk Pos Pos Neg + blk Pos Neg Pos + blk Neg Pos Pos +
      blk Neg Neg Pos + blk Neg Pos Neg + blk Pos Neg Neg := by
    have hsplit1 : ∀ (F : ZMod N → ℝ),
        (∀ x : ZMod N, x.val = 0 → F x = 0) →
        ∑ x : ZMod N, F x = ∑ x ∈ Pos, F x + ∑ x ∈ Neg, F x := fun F hF0 => by
      have hpt : ∀ x : ZMod N, F x = (if x ∈ Pos then F x else 0) + (if x ∈ Neg then F x else 0) :=
        fun x => by
          by_cases h0 : x.val = 0
          · have hp : x ∉ Pos := by simp [Pos, h0]
            have hn : x ∉ Neg := by simp [Neg, h0]
            rw [hF0 x h0, ite_eq_right hp, ite_eq_right hn]; ring
          · by_cases hle : x.val ≤ k
            · have hp : x ∈ Pos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hle⟩
              have hn : x ∉ Neg := by simp [Neg]; omega
              simp [hp, hn]
            · have hp : x ∉ Pos := by simp [Pos]; omega
              have hn : x ∈ Neg := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
              simp [hp, hn]
      rw [Finset.sum_congr rfl fun x _ => hpt x, Finset.sum_add_distrib,
        ← Finset.sum_filter, ← Finset.sum_filter]
      have hf1 : Finset.univ.filter (fun x : ZMod N => x ∈ Pos) = Pos := by ext x; simp
      have hf2 : Finset.univ.filter (fun x : ZMod N => x ∈ Neg) = Neg := by ext x; simp
      rw [hf1, hf2]
    have hzero_x : ∀ x y z : ZMod N, x + y + z = 0 → x.val = 0 → (g x + g y + g z) ^ 2 = 0 :=
      fun x y z hxyz hx0 => by
        have hx : x = 0 := (ZMod.val_eq_zero x).mp hx0
        subst hx; have hz : z = -y := eq_neg_of_add_eq_zero_right (by simpa using hxyz)
        subst hz; rw [hg_zero 0 (by simp), hg_neg]; ring
    have h0x : ∀ x : ZMod N, x.val = 0 →
        ∑ y : ZMod N, ∑ z : ZMod N, (if x + y + z = 0 then (g x + g y + g z) ^ 2 else 0) = 0 :=
      fun x hx0 => Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z _ => by
        split_ifs with h; exact hzero_x x y z h hx0; rfl
    have h0y : ∀ x y : ZMod N, y.val = 0 →
        ∑ z : ZMod N, (if x + y + z = 0 then (g x + g y + g z) ^ 2 else 0) = 0 :=
      fun x y hy0 => Finset.sum_eq_zero fun z _ => by
        split_ifs with h
        · have := hzero_x y x z (by linear_combination h) hy0; linarith
        · rfl
    have h0z : ∀ x y z : ZMod N, z.val = 0 →
        (if x + y + z = 0 then (g x + g y + g z) ^ 2 else 0) = 0 :=
      fun x y z hz0 => by
        split_ifs with h
        · have := hzero_x z x y (by linear_combination h) hz0; linarith
        · rfl
    dsimp [T]
    rw [hsplit1 _ h0x]
    have hsy : ∀ A : Finset (ZMod N),
        ∑ x ∈ A, ∑ y : ZMod N, ∑ z : ZMod N, (if x + y + z = 0 then (g x + g y + g z) ^ 2 else 0) =
        blk A Pos Pos + blk A Pos Neg + blk A Neg Pos + blk A Neg Neg := fun A => by
      have h1 : ∀ x : ZMod N,
          ∑ y : ZMod N, ∑ z : ZMod N, (if x + y + z = 0 then (g x + g y + g z) ^ 2 else 0) =
          (∑ y ∈ Pos, ∑ z : ZMod N, (if x + y + z = 0 then (g x + g y + g z) ^ 2 else 0)) +
          (∑ y ∈ Neg, ∑ z : ZMod N, (if x + y + z = 0 then (g x + g y + g z) ^ 2 else 0)) :=
        fun x => hsplit1 _ (h0y x)
      rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_add_distrib]
      have h2 : ∀ (x y : ZMod N),
          ∑ z : ZMod N, (if x + y + z = 0 then (g x + g y + g z) ^ 2 else 0) =
          (∑ z ∈ Pos, (if x + y + z = 0 then (g x + g y + g z) ^ 2 else 0)) +
          (∑ z ∈ Neg, (if x + y + z = 0 then (g x + g y + g z) ^ 2 else 0)) :=
        fun x y => hsplit1 _ (h0z x y)
      simp_rw [h2, Finset.sum_add_distrib]; dsimp [blk]; ring
    rw [hsy Pos, hsy Neg]; ring
  have hneg_blk :
      blk Neg Neg Neg = blk Pos Pos Pos ∧
      blk Neg Neg Pos = blk Pos Pos Neg ∧
      blk Neg Pos Neg = blk Pos Neg Pos ∧
      blk Pos Neg Neg = blk Neg Pos Pos := by
    have hneg_map : ∀ (A B C A' B' C' : Finset (ZMod N)),
        (∀ x, x ∈ A ↔ -x ∈ A') → (∀ y, y ∈ B ↔ -y ∈ B') → (∀ z, z ∈ C ↔ -z ∈ C') →
        blk A B C = blk A' B' C' := fun A B C A' B' C' hA hB hC => by
      dsimp [blk]
      refine Finset.sum_bij (fun x _ => -x) (fun x hx => (hA x).mp hx)
        (fun _ _ _ _ h => neg_injective h)
        (fun x' hx' => ⟨-x', (hA (-x')).mpr (by simpa using hx'), neg_neg x'⟩)
        (fun x _ => Finset.sum_bij (fun y _ => -y) (fun y hy => (hB y).mp hy)
          (fun _ _ _ _ h => neg_injective h)
          (fun y' hy' => ⟨-y', (hB (-y')).mpr (by simpa using hy'), neg_neg y'⟩)
          (fun y _ => Finset.sum_bij (fun z _ => -z) (fun z hz => (hC z).mp hz)
            (fun _ _ _ _ h => neg_injective h)
            (fun z' hz' => ⟨-z', (hC (-z')).mpr (by simpa using hz'), neg_neg z'⟩)
            (fun z _ => by
              have hz_iff : x + y + z = 0 ↔ -x + -y + -z = 0 := by
                constructor
                · intro h; linear_combination -h
                · intro h; linear_combination -h
              rw [if_congr hz_iff rfl rfl]
              simp only [hg_neg]; split_ifs <;> ring)))
    have hPN : ∀ x : ZMod N, x ∈ Pos ↔ -x ∈ Neg := fun x => by
      simp only [Pos, Neg, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hx0 : x.val = 0
      · have hx : x = 0 := (ZMod.val_eq_zero x).mp hx0
        subst hx; simp
      · have hnv : (-x).val = N - x.val := by
          rw [ZMod.neg_val]; simp [show x ≠ 0 from fun h => hx0 (by simp [h])]
        have hxlt := x.val_lt; rw [hnv]; omega
    have hNP : ∀ x : ZMod N, x ∈ Neg ↔ -x ∈ Pos := fun x => by
      have := hPN (-x); rw [neg_neg] at this; exact this.symm
    exact ⟨hneg_map _ _ _ _ _ _ hNP hNP hNP,
           hneg_map _ _ _ _ _ _ hNP hNP hPN,
           hneg_map _ _ _ _ _ _ hNP hPN hNP,
           hneg_map _ _ _ _ _ _ hPN hNP hNP⟩
  obtain ⟨hn1, hn2, hn3, hn4⟩ := hneg_blk
  have hperm1 : blk Pos Neg Pos = blk Pos Pos Neg := by
    dsimp [blk]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
    have hiff : x + y + z = 0 ↔ x + z + y = 0 := by rw [add_right_comm]
    rw [if_congr hiff rfl rfl]; split_ifs <;> ring
  have hperm2 : blk Neg Pos Pos = blk Pos Pos Neg := by
    dsimp [blk]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => ?_
    have hiff : x + y + z = 0 ↔ y + z + x = 0 := by
      rw [add_assoc, add_comm x (y + z)]
    rw [if_congr hiff rfl rfl]; split_ifs <;> ring
  have hPPP : blk Pos Pos Pos =
      ∑ a ∈ Finset.Icc 1 k, ∑ b ∈ Finset.Icc 1 k, ∑ d ∈ Finset.Icc 1 k,
        if a + b + d = 2 * k + 1 then (c a + c b + c d) ^ 2 else 0 := by
    dsimp [blk]
    have hpt : ∀ x ∈ Pos, ∀ y ∈ Pos, ∀ z ∈ Pos,
        (if x + y + z = 0 then (g x + g y + g z) ^ 2 else 0) =
          if x.val + y.val + z.val = 2 * k + 1 then (c x.val + c y.val + c z.val) ^ 2 else 0 :=
      fun x hx y hy z hz => by
        have ⟨hx1, hx2⟩ := (Finset.mem_filter.mp hx).2
        have ⟨hy1, hy2⟩ := (Finset.mem_filter.mp hy).2
        have ⟨hz1, hz2⟩ := (Finset.mem_filter.mp hz).2
        have hiff : x + y + z = 0 ↔ x.val + y.val + z.val = 2 * k + 1 := by
          rw [← ZMod.val_eq_zero, show x + y + z = ((x.val + y.val + z.val : ℕ) : ZMod N) by simp]
          rw [ZMod.val_natCast]
          constructor
          · intro hmod
            obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
            have hq1 : q = 1 := by dsimp [N] at hq; nlinarith
            dsimp [N] at hq; nlinarith
          · intro heq; rw [heq]; exact Nat.mod_self (2 * k + 1)
        rw [if_congr hiff rfl rfl, hg_pos x hx, hg_pos y hy, hg_pos z hz]
    calc ∑ x ∈ Pos, ∑ y ∈ Pos, ∑ z ∈ Pos, _
        = ∑ x ∈ Pos, ∑ y ∈ Pos, ∑ z ∈ Pos,
            (if x.val + y.val + z.val = 2 * k + 1 then (c x.val + c y.val + c z.val) ^ 2 else 0) :=
            Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy =>
              Finset.sum_congr rfl fun z hz => hpt x hx y hy z hz
      _ = ∑ a ∈ Finset.Icc 1 k, ∑ b ∈ Finset.Icc 1 k, ∑ d ∈ Finset.Icc 1 k,
            if a + b + d = 2 * k + 1 then (c a + c b + c d) ^ 2 else 0 := by
            rw [hpos_set_bij (fun a => ∑ y ∈ Pos, ∑ z ∈ Pos,
              if a + y.val + z.val = 2 * k + 1 then (c a + c y.val + c z.val) ^ 2 else 0)]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [hpos_set_bij (fun b => ∑ z ∈ Pos,
              if a + b + z.val = 2 * k + 1 then (c a + c b + c z.val) ^ 2 else 0)]
            exact Finset.sum_congr rfl fun b _ =>
              hpos_set_bij (fun d => if a + b + d = 2 * k + 1 then (c a + c b + c d) ^ 2 else 0)
  have hPPN : blk Pos Pos Neg = circUpCurlQuad k c := by
    dsimp [blk]; unfold circUpCurlQuad
    have hinner : ∀ x ∈ Pos, ∀ y ∈ Pos,
        ∑ z ∈ Neg, (if x + y + z = 0 then (g x + g y + g z) ^ 2 else 0) =
          if x.val + y.val ≤ k then (c x.val + c y.val - c (x.val + y.val)) ^ 2 else 0 :=
      fun x hx y hy => by
        have ⟨hx1, hx2⟩ := (Finset.mem_filter.mp hx).2
        have ⟨hy1, hy2⟩ := (Finset.mem_filter.mp hy).2
        by_cases hle : x.val + y.val ≤ k
        · rw [ite_eq_left hle, Finset.sum_eq_single (-(x + y))]
          · have hxy_val : (x + y).val = x.val + y.val := by
              rw [show x + y = ((x.val + y.val : ℕ) : ZMod N) by simp,
                ZMod.val_natCast_of_lt (by omega)]
            have hneg_mem : -(x + y) ∈ Neg := by
              have hnv : (-(x + y)).val = N - (x + y).val := by
                rw [ZMod.neg_val]; simp [show x + y ≠ 0 from fun h => by
                  have := (ZMod.val_eq_zero _).mpr h; rw [hxy_val] at this; omega]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
            have hgx : g x = c x.val := hg_pos x hx
            have hgy : g y = c y.val := hg_pos y hy
            have hgz : g (-(x + y)) = -c (x.val + y.val) := by
              rw [hg_neg]; dsimp [g]
              rw [hxy_val, ite_eq_right (by omega), ite_eq_left hle]
            simp only [add_neg_cancel, ↓reduceIte, hgx, hgy, hgz]; ring
          · intro z _ hne
            have : x + y + z ≠ 0 := fun h => hne (eq_neg_of_add_eq_zero_right h)
            simp [this]
          · intro hnot
            exfalso; apply hnot
            have hxy_val : (x + y).val = x.val + y.val := by
              rw [show x + y = ((x.val + y.val : ℕ) : ZMod N) by simp,
                ZMod.val_natCast_of_lt (by omega)]
            have hnv : (-(x + y)).val = N - (x + y).val := by
              rw [ZMod.neg_val]; simp [show x + y ≠ 0 from fun h => by
                have := (ZMod.val_eq_zero _).mpr h; rw [hxy_val] at this; omega]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        · rw [ite_eq_right hle]
          refine Finset.sum_eq_zero fun z hz => ?_
          have hz1 : k + 1 ≤ z.val := (Finset.mem_filter.mp hz).2
          have hz2 : z.val < N := z.val_lt
          have hne0 : x + y + z ≠ 0 := fun h => by
            have hv := (ZMod.val_eq_zero _).mpr h
            rw [show x + y + z = ((x.val + y.val + z.val : ℕ) : ZMod N) by simp,
              ZMod.val_natCast] at hv
            have hgt : N < x.val + y.val + z.val := by dsimp [N]; omega
            have hlt : x.val + y.val + z.val - N < N := by dsimp [N]; omega
            rw [Nat.mod_eq_sub_mod hgt.le, Nat.mod_eq_of_lt hlt] at hv
            omega
          simp [hne0]
    calc ∑ x ∈ Pos, ∑ y ∈ Pos, ∑ z ∈ Neg, _
        = ∑ x ∈ Pos, ∑ y ∈ Pos,
            (if x.val + y.val ≤ k then (c x.val + c y.val - c (x.val + y.val)) ^ 2 else 0) :=
            Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => hinner x hx y hy
      _ = ∑ a ∈ Finset.Icc 1 k, ∑ b ∈ Finset.Icc 1 k,
            if a + b ≤ k then (c a + c b - c (a + b)) ^ 2 else 0 := by
            rw [hpos_set_bij (fun a => ∑ y ∈ Pos,
              if a + y.val ≤ k then (c a + c y.val - c (a + y.val)) ^ 2 else 0)]
            exact Finset.sum_congr rfl fun a _ =>
              hpos_set_bij (fun b => if a + b ≤ k then (c a + c b - c (a + b)) ^ 2 else 0)
  have heq : 6 * (2 * (k : ℝ) + 1) * (∑ s ∈ Finset.Icc 1 k, (c s) ^ 2) =
      6 * circUpCurlQuad k c +
      2 * ∑ a ∈ Finset.Icc 1 k, ∑ b ∈ Finset.Icc 1 k, ∑ d ∈ Finset.Icc 1 k,
        if a + b + d = 2 * k + 1 then (c a + c b + c d) ^ 2 else 0 := by
    rw [← hT_val, hT_split, hn1, hn2, hn3, hn4, hperm1, hperm2, hPPP, hPPN]
    ring
  have hsos_nn : 0 ≤ ∑ a ∈ Finset.Icc 1 k, ∑ b ∈ Finset.Icc 1 k, ∑ d ∈ Finset.Icc 1 k,
      if a + b + d = 2 * k + 1 then (c a + c b + c d) ^ 2 else 0 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs; exact sq_nonneg _; exact le_rfl
  exact ⟨by linarith, by linarith⟩

end DATG.Capstone
