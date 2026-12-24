/-
  LeanCH/DATG/HalfRadius.lean
  Carbon `DATG v10-HR` Half-Radius Bidirectional Ball-Duality & `M_avg^(3)` Bridge:
  - Theorem `v10-B1`: `qfree4_half_radius_matrix_bound`,
    `qfree4_half_radius_quadratic_bound`, and
    `qfree4_weighted_eqc2_implies_weightedEulerianCH4` (plus row & regular corollaries).
  - Theorem `v10-B2`: elementary rational-kernel density (`rat_ker_dense_in_real_ker`,
    `rat_eulerian_dense_in_real_eulerian`), independent-set blowup (`indepBlowup`),
    `unweighted_eulerian_eqc2_implies_weighted_eqc2`, and the chained theorem
    `unweighted_eulerian_eqc2_implies_weightedEulerianCH4`.
  - `q = 3` `M_avg^(3)` bridge: `qfree3_b3_sub_one_le_mavg3`,
    `mavg3_eq_sym_add_skew`, `qfree3_mavg3_quad_eq_eqc2`,
    `qfree3_mavg3_le_zero_implies_weightedCH3`, and
    `qfree3_mavg3_le_zero_implies_literalCH3`.
  Part of the modularized `DATG.Capstone` theorem catalog.
-/
import LeanCH.DATG.AllQOAIAndL02

open scoped BigOperators
open Finset

namespace DATG.Capstone

/-! ==========================================================================
    §5.15. Half-Radius Bidirectional Ball-Duality (`v10-B1`, `v10-B2`) &
           Pure-Skew `q = 3` `M_avg^(3)` Bridge (`DATG v10-HR`)
    ========================================================================== -/

/-! ### Part A — Basic 2-Ball Matrix `H_2`, `N_2`, `M_avg^(3)`, and `B_3` -/

/-- Every oriented digraph has no directed closed walk of length `1` or `2`. -/
lemma OrientedDigraph.not_hasDirectedCycleLe_two {n : ℕ} (D : OrientedDigraph n) :
    ¬D.hasDirectedCycleLe 2 := by
  rintro ⟨k, hk1, hk2, v, hv⟩
  interval_cases k
  · rcases hv with ⟨w, hvw, hwv⟩
    change w = v at hwv
    rw [hwv] at hvw
    rw [D.irrefl v] at hvw
    exact Bool.false_ne_true hvw
  · rcases hv with ⟨w, hvw, z, hwz, hzv⟩
    change z = v at hzv
    rw [hzv] at hwz
    rw [D.antisymm v w hvw] at hwz
    exact Bool.false_ne_true hwz

/-- Equivalence between `¬D.hasDirectedTriangle` and `¬D.hasDirectedCycleLe 3`. -/
lemma not_hasDirectedCycleLe3_iff_not_hasDirectedTriangle {n : ℕ} (D : OrientedDigraph n) :
    ¬D.hasDirectedCycleLe 3 ↔ ¬D.hasDirectedTriangle := by
  constructor
  · exact not_hasDirectedTriangle_of_not_hasDirectedCycleLe3
  · intro hnt ⟨k, hk1, hk3, v, hv⟩
    interval_cases k
    · exact D.not_hasDirectedCycleLe_two ⟨1, by omega, by omega, v, hv⟩
    · exact D.not_hasDirectedCycleLe_two ⟨2, by omega, by omega, v, hv⟩
    · rcases hv with ⟨u, hvu, w, huw, z, hwz, hzv⟩
      change z = v at hzv
      rw [hzv] at hwz
      exact hnt ⟨v, u, w, hvu, huw, hwz⟩

/-- Real `0/1` cumulative 2-step forward ball matrix `H_2` (`cumBall 2`). -/
noncomputable def OrientedDigraph.twoBallMat {n : ℕ} (D : OrientedDigraph n) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if D.cumBall 2 i j = true then 1 else 0

/-- Real `0/1` strict second-out-neighbor gap matrix `N_2` (`twoStepGap`). -/
noncomputable def OrientedDigraph.twoStepGapMat {n : ℕ} (D : OrientedDigraph n) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if D.twoStepGap i j = true then 1 else 0

/-- `q = 3` averaged Skew-OAI matrix `M_avg^(3) = 2 A - Aᵀ - (1/2) (N_2 + N_2ᵀ)`. -/
noncomputable def OrientedDigraph.mAvg3Mat {n : ℕ} (D : OrientedDigraph n) :
    Matrix (Fin n) (Fin n) ℝ :=
  (2 : ℝ) • D.adjMat - D.adjMat.transpose -
    (1 / 2 : ℝ) • (D.twoStepGapMat + D.twoStepGapMat.transpose)

/-- Linear 3-step CH matrix `B_3 = I + 3 A`. -/
noncomputable def OrientedDigraph.b3Mat {n : ℕ} (D : OrientedDigraph n) :
    Matrix (Fin n) (Fin n) ℝ :=
  (1 : Matrix (Fin n) (Fin n) ℝ) + (3 : ℝ) • D.adjMat

/-- Total number of ordered pairs in the cumulative 2-ball `H_2(D)`. -/
def OrientedDigraph.twoBallCount {n : ℕ} (D : OrientedDigraph n) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin n, if D.cumBall 2 i j = true then 1 else 0

/-- Unweighted Eulerian predicate: `d⁺(v) = d⁻(v)` for every vertex `v`. -/
def OrientedDigraph.IsEulerian {n : ℕ} (D : OrientedDigraph n) : Prop :=
  ∀ v : Fin n, (D.outNbrs v).card = (D.inNbrs v).card

/-- Weighted-Eulerian `EQC(2)` on all `QFree(m)` oriented digraphs:
    `2 xᵀ A x ≤ xᵀ H_2 x` for every `x ∈ Δ_n` with `A x = Aᵀ x`. -/
def WeightedEQC2 (m : ℕ) : Prop :=
  ∀ (n : ℕ) (D : OrientedDigraph n), ¬D.hasDirectedCycleLe m →
    ∀ (x : Fin n → ℝ), (∀ i : Fin n, 0 ≤ x i) → (∑ i : Fin n, x i = 1) →
      (∀ i : Fin n, ∑ j : Fin n, D.adjMat i j * x j = ∑ j : Fin n, D.adjMat j i * x j) →
      2 * (∑ i : Fin n, ∑ j : Fin n, x i * D.adjMat i j * x j) ≤
        ∑ i : Fin n, ∑ j : Fin n, x i * D.twoBallMat i j * x j

/-- Unweighted Eulerian `EQC(2)` on all `QFree(m)` oriented digraphs:
    `2 |A(D)| ≤ |H_2(D)|` (equivalently `|A(D)| ≤ |H_2(D) \ A(D)|`). -/
def UnweightedEulerianEQC2 (m : ℕ) : Prop :=
  ∀ (n : ℕ) (D : OrientedDigraph n), ¬D.hasDirectedCycleLe m →
    (∀ v : Fin n, (D.outNbrs v).card = (D.inNbrs v).card) →
    2 * arcCount D ≤ D.twoBallCount

lemma OrientedDigraph.cumBall_two_eq_true_iff {n : ℕ} (D : OrientedDigraph n) (i j : Fin n) :
    D.cumBall 2 i j = true ↔ D.adj i j = true ∨ D.hasWalk 2 i j := by
  rw [D.cumBall_eq_true_iff 2 i j]
  constructor
  · rintro ⟨m, hm1, hm2, hw⟩
    interval_cases m
    · rcases hw with ⟨w, hiw, hwj⟩
      change w = j at hwj
      exact Or.inl (hwj ▸ hiw)
    · exact Or.inr hw
  · rintro (hadj | hw2)
    · exact ⟨1, by omega, by omega, ⟨j, hadj, rfl⟩⟩
    · exact ⟨2, by omega, by omega, hw2⟩

lemma OrientedDigraph.twoBallMat_apply {n : ℕ} (D : OrientedDigraph n) (i j : Fin n) :
    D.twoBallMat i j = if D.cumBall 2 i j = true then 1 else 0 := rfl

lemma OrientedDigraph.twoStepGapMat_apply {n : ℕ} (D : OrientedDigraph n) (i j : Fin n) :
    D.twoStepGapMat i j = if D.twoStepGap i j = true then 1 else 0 := rfl

lemma OrientedDigraph.mAvg3Mat_apply {n : ℕ} (D : OrientedDigraph n) (i j : Fin n) :
    D.mAvg3Mat i j =
      2 * D.adjMat i j - D.adjMat j i -
        (1 / 2 : ℝ) * (D.twoStepGapMat i j + D.twoStepGapMat j i) := by
  simp [mAvg3Mat]; ring

lemma OrientedDigraph.twoBallMat_nonneg {n : ℕ} (D : OrientedDigraph n) (i j : Fin n) :
    0 ≤ D.twoBallMat i j := by
  simp only [twoBallMat, Matrix.of_apply]; split_ifs <;> norm_num

lemma OrientedDigraph.twoBallMat_le_one {n : ℕ} (D : OrientedDigraph n) (i j : Fin n) :
    D.twoBallMat i j ≤ 1 := by
  simp only [twoBallMat, Matrix.of_apply]; split_ifs <;> norm_num

lemma OrientedDigraph.adjMat_le_one {n : ℕ} (D : OrientedDigraph n) (i j : Fin n) :
    D.adjMat i j ≤ 1 := by
  simp only [adjMat, Matrix.of_apply]; split_ifs <;> norm_num

lemma OrientedDigraph.twoBallMat_diag {n : ℕ} (D : OrientedDigraph n) (i : Fin n) :
    D.twoBallMat i i = 0 := by
  simp only [twoBallMat, Matrix.of_apply]
  rw [ite_eq_right]
  intro h
  obtain ⟨m, hm1, hm2, hw⟩ := (D.cumBall_eq_true_iff 2 i i).mp h
  exact D.not_hasDirectedCycleLe_two ⟨m, hm1, hm2, i, hw⟩

lemma OrientedDigraph.adjMat_le_twoBallMat {n : ℕ} (D : OrientedDigraph n) (i j : Fin n) :
    D.adjMat i j ≤ D.twoBallMat i j := by
  simp only [adjMat, twoBallMat, Matrix.of_apply]
  by_cases hij : D.adj i j = true
  · rw [ite_eq_left hij, ite_eq_left ((D.cumBall_two_eq_true_iff i j).mpr (Or.inl hij))]
  · rw [ite_eq_right hij]; split_ifs <;> norm_num

lemma OrientedDigraph.twoStepGapMat_le_gapMat {n : ℕ} (D : OrientedDigraph n) (i j : Fin n) :
    D.twoStepGapMat i j ≤ D.gapMat i j := by
  simp only [twoStepGapMat, gapMat, Matrix.of_apply]
  by_cases h : D.twoStepGap i j = true
  · have hg : D.isGap i j = true := (Bool.and_eq_true _ _ |>.mp h).1
    rw [ite_eq_left h, ite_eq_left hg]
  · rw [ite_eq_right h]; split_ifs <;> norm_num

lemma OrientedDigraph.twoBallCount_eq_sum_card {n : ℕ} (D : OrientedDigraph n) :
    D.twoBallCount = ∑ i : Fin n, (D.kOutBall 2 i).card := by
  unfold twoBallCount kOutBall
  exact Finset.sum_congr rfl fun i _ => by rw [Finset.card_filter]

lemma two_mul_arcCount_le_twoBallCount_iff {n : ℕ} (D : OrientedDigraph n) :
    2 * arcCount D ≤ D.twoBallCount ↔
      arcCount D ≤ ∑ i : Fin n, ∑ j : Fin n,
        if D.cumBall 2 i j = true ∧ D.adj i j = false then 1 else 0 := by
  have hsplit : D.twoBallCount = arcCount D + ∑ i : Fin n, ∑ j : Fin n,
      if D.cumBall 2 i j = true ∧ D.adj i j = false then 1 else 0 := by
    rw [arcCount_eq_sum_ite, OrientedDigraph.twoBallCount, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases ha : D.adj i j = true
    · have hb : D.cumBall 2 i j = true := (D.cumBall_two_eq_true_iff i j).mpr (Or.inl ha)
      simp [ha, hb]
    · have haf : D.adj i j = false := Bool.eq_false_iff.mpr ha
      by_cases hb : D.cumBall 2 i j = true <;> simp [ha, hb]
  omega

lemma OrientedDigraph.adjMat_mulVec_eq_sum_outNbrs {n : ℕ} (D : OrientedDigraph n)
    (x : Fin n → ℝ) (i : Fin n) :
    ∑ j : Fin n, D.adjMat i j * x j = ∑ j ∈ D.outNbrs i, x j := by
  simp only [adjMat, Matrix.of_apply, outNbrs, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]

lemma OrientedDigraph.adjMat_transpose_mulVec_eq_sum_inNbrs {n : ℕ} (D : OrientedDigraph n)
    (x : Fin n → ℝ) (i : Fin n) :
    ∑ j : Fin n, D.adjMat j i * x j = ∑ j ∈ D.inNbrs i, x j := by
  simp only [adjMat, Matrix.of_apply, inNbrs, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]

lemma OrientedDigraph.twoBallMat_eq_adjMat_add_twoStepGapMat {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 3) (i j : Fin n) :
    D.twoBallMat i j = D.adjMat i j + D.twoStepGapMat i j := by
  simp only [twoBallMat, adjMat, twoStepGapMat, Matrix.of_apply]
  by_cases ha : D.adj i j = true
  · have hb : D.cumBall 2 i j = true := (D.cumBall_two_eq_true_iff i j).mpr (Or.inl ha)
    have hg : D.twoStepGap i j = false := by
      simp [twoStepGap, isGap, ha]
    simp [ha, hb, hg]
  · have haf : D.adj i j = false := Bool.eq_false_iff.mpr ha
    by_cases hw2 : D.hasWalk 2 i j
    · have hb : D.cumBall 2 i j = true := (D.cumBall_two_eq_true_iff i j).mpr (Or.inr hw2)
      have hne : i ≠ j := by
        intro heq; subst heq
        exact D.not_hasDirectedCycleLe_two ⟨2, by omega, by omega, i, hw2⟩
      have hji : D.adj j i = false := by
        by_contra h
        have hjt : D.adj j i = true := Bool.eq_true_of_not_eq_false h
        exact hfree ⟨3, by omega, by omega, i, D.hasWalk_trans hw2 (show D.hasWalk 1 j i from ⟨i, hjt, rfl⟩)⟩
      have hg : D.twoStepGap i j = true := by
        simp only [twoStepGap, Bool.and_eq_true, isGap_eq_true_iff, D.hasWalkBool_eq_true_iff]
        exact ⟨⟨hne, haf, hji⟩, hw2⟩
      simp [ha, hb, hg]
    · have hbf : ¬(D.cumBall 2 i j = true) := by
        rw [D.cumBall_two_eq_true_iff]; tauto
      have hgf : ¬(D.twoStepGap i j = true) := by
        simp only [twoStepGap, Bool.and_eq_true, D.hasWalkBool_eq_true_iff]; tauto
      simp [ha, hbf, hgf]

/-! ### Part B — Theorem `v10-B1`: Half-Radius Bounds & `EQC(2) ⇒ WeightedEulerianCH4` -/

/-- **Theorem `v10-B1` (Matrix Form):** On any `QFree(4)` oriented digraph,
    `H_2(i, j) + H_2(j, i) ≤ 1` for all `i ≠ j` (and in fact for all `i, j`). -/
theorem qfree4_half_radius_matrix_bound {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 4) (i j : Fin n) (_hij : i ≠ j) :
    D.twoBallMat i j + D.twoBallMat j i ≤ 1 := by
  simp only [OrientedDigraph.twoBallMat, Matrix.of_apply]
  by_cases h1 : D.cumBall 2 i j = true
  · have h2 : ¬(D.cumBall 2 j i = true) := fun hji => by
      obtain ⟨m₁, hm₁1, hm₁2, hw₁⟩ := (D.cumBall_eq_true_iff 2 i j).mp h1
      obtain ⟨m₂, hm₂1, hm₂2, hw₂⟩ := (D.cumBall_eq_true_iff 2 j i).mp hji
      exact hfree ⟨m₁ + m₂, by omega, by omega, i, D.hasWalk_trans hw₁ hw₂⟩
    simp [h1, h2]
  · rw [ite_eq_right h1]; split_ifs <;> norm_num

/-- **Theorem `v10-B1` (Quadratic Form):** On any `QFree(4)` oriented digraph and any
    probability distribution `x ∈ Δ_n`, `∑ i, (x i)^2 + 2 xᵀ H_2 x ≤ 1`. -/
theorem qfree4_half_radius_quadratic_bound {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 4) (x : Fin n → ℝ)
    (hx_nn : ∀ i : Fin n, 0 ≤ x i) (hx_sum : ∑ i : Fin n, x i = 1) :
    (∑ i : Fin n, (x i) ^ 2) +
      2 * (∑ i : Fin n, ∑ j : Fin n, x i * D.twoBallMat i j * x j) ≤ 1 := by
  have hsym : 2 * (∑ i : Fin n, ∑ j : Fin n, x i * D.twoBallMat i j * x j) =
      ∑ i : Fin n, ∑ j : Fin n, x i * (D.twoBallMat i j + D.twoBallMat j i) * x j := by
    have hsw : ∑ i : Fin n, ∑ j : Fin n, x i * D.twoBallMat j i * x j =
        ∑ i : Fin n, ∑ j : Fin n, x i * D.twoBallMat i j * x j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    calc 2 * (∑ i : Fin n, ∑ j : Fin n, x i * D.twoBallMat i j * x j)
        = (∑ i : Fin n, ∑ j : Fin n, x i * D.twoBallMat i j * x j) +
            (∑ i : Fin n, ∑ j : Fin n, x i * D.twoBallMat j i * x j) := by linarith [hsw]
      _ = ∑ i : Fin n, ∑ j : Fin n, x i * (D.twoBallMat i j + D.twoBallMat j i) * x j := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun j _ => by ring
  have hdiag : ∑ i : Fin n, (x i) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, x i * (if i = j then (1 : ℝ) else 0) * x j :=
    Finset.sum_congr rfl fun i _ => by simp [sq]
  have hone : (1 : ℝ) = ∑ i : Fin n, ∑ j : Fin n, x i * x j := by
    calc (1 : ℝ) = (∑ i : Fin n, x i) * (∑ j : Fin n, x j) := by rw [hx_sum]; norm_num
      _ = ∑ i : Fin n, ∑ j : Fin n, x i * x j := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  conv_rhs => rw [hone]
  rw [hdiag, hsym, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have hcoef : (if i = j then (1 : ℝ) else 0) + (D.twoBallMat i j + D.twoBallMat j i) ≤ 1 := by
    by_cases hij : i = j
    · subst hij; simp [D.twoBallMat_diag]
    · simp only [ite_eq_right hij, zero_add]
      exact qfree4_half_radius_matrix_bound D hfree i j hij
  have hxij : 0 ≤ x i * x j := mul_nonneg (hx_nn i) (hx_nn j)
  nlinarith

/-- **Theorem `v10-B1` (Weighted-Eulerian Bridge):** On any `QFree(4)` digraph and any
    Eulerian `x ∈ Δ_n`, `EQC(2)` (`2 xᵀ A x ≤ xᵀ H_2 x`) implies
    `∑ i, (x i)^2 + 4 xᵀ A x ≤ 1`. -/
theorem qfree4_weighted_eqc2_implies_weightedEulerianCH4 {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 4) (x : Fin n → ℝ)
    (hx_nn : ∀ i : Fin n, 0 ≤ x i) (hx_sum : ∑ i : Fin n, x i = 1)
    (_heul : ∀ i : Fin n, ∑ j : Fin n, D.adjMat i j * x j = ∑ j : Fin n, D.adjMat j i * x j)
    (heqc : 2 * (∑ i : Fin n, ∑ j : Fin n, x i * D.adjMat i j * x j) ≤
      ∑ i : Fin n, ∑ j : Fin n, x i * D.twoBallMat i j * x j) :
    (∑ i : Fin n, (x i) ^ 2) +
      4 * (∑ i : Fin n, ∑ j : Fin n, x i * D.adjMat i j * x j) ≤ 1 := by
  linarith [qfree4_half_radius_quadratic_bound D hfree x hx_nn hx_sum, heqc]

/-- Corollary of `v10-B1`: the quadratic bound forces a vertex `i` with
    `x i + 4 ∑_{j ∈ O_i} x j ≤ 1` (and in fact with `0 < x i`). -/
theorem qfree4_weighted_eqc2_implies_row_le_one {n : ℕ} (_hn : 0 < n) (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 4) (x : Fin n → ℝ)
    (hx_nn : ∀ i : Fin n, 0 ≤ x i) (hx_sum : ∑ i : Fin n, x i = 1)
    (heul : ∀ i : Fin n, ∑ j : Fin n, D.adjMat i j * x j = ∑ j : Fin n, D.adjMat j i * x j)
    (heqc : 2 * (∑ i : Fin n, ∑ j : Fin n, x i * D.adjMat i j * x j) ≤
      ∑ i : Fin n, ∑ j : Fin n, x i * D.twoBallMat i j * x j) :
    ∃ i : Fin n, 0 < x i ∧ x i + 4 * (∑ j ∈ D.outNbrs i, x j) ≤ 1 := by
  have hquad := qfree4_weighted_eqc2_implies_weightedEulerianCH4 D hfree x hx_nn hx_sum heul heqc
  have hsum_row : ∑ i : Fin n, x i * (x i + 4 * (∑ j ∈ D.outNbrs i, x j)) ≤ 1 := by
    have heq : ∑ i : Fin n, x i * (x i + 4 * (∑ j ∈ D.outNbrs i, x j)) =
        (∑ i : Fin n, (x i) ^ 2) +
          4 * (∑ i : Fin n, ∑ j : Fin n, x i * D.adjMat i j * x j) := by
      simp_rw [← D.adjMat_mulVec_eq_sum_outNbrs x, mul_add, Finset.sum_add_distrib, ← sq]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      calc ∑ j : Fin n, x i * (4 * (D.adjMat i j * x j))
          = ∑ j : Fin n, 4 * (x i * D.adjMat i j * x j) :=
            Finset.sum_congr rfl fun j _ => by ring
        _ = 4 * ∑ j : Fin n, x i * D.adjMat i j * x j := (Finset.mul_sum _ _ _).symm
    linarith
  by_contra hno
  push Not at hno
  have hge : ∀ i : Fin n, x i ≤ x i * (x i + 4 * (∑ j ∈ D.outNbrs i, x j)) := fun i => by
    by_cases hxi : x i = 0
    · simp [hxi]
    · have hpos : 0 < x i := lt_of_le_of_ne (hx_nn i) (Ne.symm hxi)
      nlinarith [hno i hpos]
  have hex : ∃ i : Fin n, 0 < x i := by
    by_contra hall; push Not at hall
    have : ∑ i : Fin n, x i ≤ 0 := Finset.sum_nonpos fun i _ => hall i
    linarith
  obtain ⟨i0, hi0⟩ := hex
  have hlt : x i0 < x i0 * (x i0 + 4 * (∑ j ∈ D.outNbrs i0, x j)) := by
    nlinarith [hno i0 hi0]
  have hsum_gt : ∑ i : Fin n, x i < ∑ i : Fin n, x i * (x i + 4 * (∑ j ∈ D.outNbrs i, x j)) :=
    Finset.sum_lt_sum (fun i _ => hge i) ⟨i0, Finset.mem_univ i0, hlt⟩
  linarith

/-- Regular corollary of `v10-B1`: if a `d`-doubly-regular `QFree(4)` digraph satisfies
    `EQC(2)` at `x = 1/n`, then `4 * d + 1 ≤ n` (i.e., `d ≤ (n - 1) / 4`). -/
theorem qfree4_eqc2_implies_regular_bound {n d : ℕ} (hn : 0 < n) (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 4) (hreg : D.DoublyRegular d)
    (heqc : 2 * arcCount D ≤ D.twoBallCount) :
    4 * d + 1 ≤ n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let x : Fin n → ℝ := fun _ => (1 : ℝ) / n
  have hx_nn : ∀ i : Fin n, 0 ≤ x i := fun _ => div_nonneg zero_le_one (le_of_lt hnR)
  have hx_sum : ∑ i : Fin n, x i = 1 := by
    simp [x, Finset.sum_const, nsmul_eq_mul, ne_of_gt hnR]
  have heul : ∀ i : Fin n, ∑ j : Fin n, D.adjMat i j * x j = ∑ j : Fin n, D.adjMat j i * x j := by
    intro i
    rw [D.adjMat_mulVec_eq_sum_outNbrs, D.adjMat_transpose_mulVec_eq_sum_inNbrs]
    simp only [x, Finset.sum_const, nsmul_eq_mul]
    rw [show (D.outNbrs i).card = d from hreg.1 i, show (D.inNbrs i).card = d from hreg.2 i]
  have heqc_x : 2 * (∑ i : Fin n, ∑ j : Fin n, x i * D.adjMat i j * x j) ≤
      ∑ i : Fin n, ∑ j : Fin n, x i * D.twoBallMat i j * x j := by
    have hA : ∑ i : Fin n, ∑ j : Fin n, x i * D.adjMat i j * x j =
        (arcCount D : ℝ) / (n : ℝ) ^ 2 := by
      rw [arcCount_eq_sum_ite]
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by
        simp only [x, OrientedDigraph.adjMat, Matrix.of_apply]; split_ifs <;> ring
    have hH : ∑ i : Fin n, ∑ j : Fin n, x i * D.twoBallMat i j * x j =
        (D.twoBallCount : ℝ) / (n : ℝ) ^ 2 := by
      rw [OrientedDigraph.twoBallCount]
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by
        simp only [x, OrientedDigraph.twoBallMat, Matrix.of_apply]; split_ifs <;> ring
    rw [hA, hH]
    have hcast : (2 : ℝ) * (arcCount D : ℝ) ≤ (D.twoBallCount : ℝ) := by exact_mod_cast heqc
    have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hnR
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hcast (le_of_lt hn2)
  obtain ⟨i, _, hi⟩ := qfree4_weighted_eqc2_implies_row_le_one hn D hfree x hx_nn hx_sum heul heqc_x
  simp only [x, Finset.sum_const, nsmul_eq_mul] at hi
  rw [show (D.outNbrs i).card = d from hreg.1 i] at hi
  have hmul : (1 : ℝ) + 4 * (d : ℝ) ≤ (n : ℝ) := by
    have := mul_le_mul_of_nonneg_right hi (le_of_lt hnR)
    have hne : (n : ℝ) ≠ 0 := ne_of_gt hnR
    field_simp [hne] at this
    linarith
  exact_mod_cast (show ((4 * d + 1 : ℕ) : ℝ) ≤ (n : ℝ) by push_cast; linarith)

/-! ### Part C — Theorem `v10-B2`: Rational-Kernel Density & Independent-Set Blowup -/

/-- Elementary rational-kernel density: for any rational linear system `A x = 0`,
    rational solutions are dense in real solutions in the `ℓ_∞` norm. -/
theorem rat_ker_dense_in_real_ker :
    ∀ (s m : ℕ) (A : Fin m → Fin s → ℚ) (x : Fin s → ℝ)
      (_hsol : ∀ r : Fin m, ∑ c : Fin s, (A r c : ℝ) * x c = 0)
      {ε : ℝ} (_hε : 0 < ε),
      ∃ q : Fin s → ℚ,
        (∀ r : Fin m, ∑ c : Fin s, A r c * q c = 0) ∧
        (∀ c : Fin s, |(q c : ℝ) - x c| < ε)
  | 0, _, _, x, _, _, _ =>
      ⟨Fin.elim0, fun _ => by simp, fun c => Fin.elim0 c⟩
  | s + 1, m, A, x, hsol, ε, hε => by
      by_cases hall : ∀ r : Fin m, ∀ c : Fin (s + 1), A r c = 0
      · have hq : ∀ c : Fin (s + 1), ∃ q : ℚ, x c - ε < (q : ℝ) ∧ (q : ℝ) < x c + ε :=
          fun c => exists_rat_btwn (by linarith)
        choose q hq_lo hq_hi using hq
        refine ⟨q, fun r => Finset.sum_eq_zero fun c _ => by simp [hall r c], fun c => ?_⟩
        rw [abs_lt]; constructor <;> linarith [hq_lo c, hq_hi c]
      · push Not at hall
        obtain ⟨r0, c0, hrc0⟩ := hall
        let coeff : Fin s → ℚ := fun k => A r0 (c0.succAbove k) / A r0 c0
        let A' : Fin m → Fin s → ℚ := fun r k => A r (c0.succAbove k) - A r c0 * coeff k
        let x' : Fin s → ℝ := fun k => x (c0.succAbove k)
        have hx0 : x c0 = -∑ k : Fin s, (coeff k : ℝ) * x' k := by
          have hr0 := hsol r0
          rw [Fin.sum_univ_succAbove _ c0] at hr0
          have hne : (A r0 c0 : ℝ) ≠ 0 := by exact_mod_cast hrc0
          have : (A r0 c0 : ℝ) * x c0 = -∑ k : Fin s, (A r0 (c0.succAbove k) : ℝ) * x' k := by
            linarith
          calc x c0 = ((A r0 c0 : ℝ) * x c0) / (A r0 c0 : ℝ) := by field_simp [hne]
            _ = (-∑ k : Fin s, (A r0 (c0.succAbove k) : ℝ) * x' k) / (A r0 c0 : ℝ) := by rw [this]
            _ = -∑ k : Fin s, ((A r0 (c0.succAbove k) : ℝ) / (A r0 c0 : ℝ)) * x' k := by
                  rw [neg_div, Finset.sum_div]; congr 1
                  exact Finset.sum_congr rfl fun k _ => by ring
            _ = -∑ k : Fin s, (coeff k : ℝ) * x' k := by
                  congr 1; exact Finset.sum_congr rfl fun k _ => by simp [coeff]
        have hsol' : ∀ r : Fin m, ∑ k : Fin s, (A' r k : ℝ) * x' k = 0 := by
          intro r
          have hr := hsol r
          rw [Fin.sum_univ_succAbove _ c0, hx0] at hr
          calc ∑ k : Fin s, (A' r k : ℝ) * x' k
              = ∑ k : Fin s, ((A r (c0.succAbove k) : ℝ) * x' k -
                  (A r c0 : ℝ) * ((coeff k : ℝ) * x' k)) :=
                  Finset.sum_congr rfl fun k _ => by simp [A']; ring
            _ = (∑ k : Fin s, (A r (c0.succAbove k) : ℝ) * x' k) -
                  (A r c0 : ℝ) * ∑ k : Fin s, (coeff k : ℝ) * x' k := by
                  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
            _ = 0 := by linarith [hr]
        let B : ℝ := 1 + ∑ k : Fin s, |(coeff k : ℝ)|
        have hB_ge : 1 ≤ B := by
          have hnn : 0 ≤ ∑ k : Fin s, |(coeff k : ℝ)| := Finset.sum_nonneg fun k _ => abs_nonneg _
          linarith
        have hB_pos : 0 < B := by linarith
        obtain ⟨q', hq'_sol, hq'_close⟩ :=
          rat_ker_dense_in_real_ker s m A' x' hsol' (div_pos hε hB_pos)
        let q0 : ℚ := -∑ k : Fin s, coeff k * q' k
        let q : Fin (s + 1) → ℚ := c0.insertNth q0 q'
        refine ⟨q, ?_, ?_⟩
        · intro r
          rw [Fin.sum_univ_succAbove _ c0]
          simp only [q, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
          have hr' := hq'_sol r
          calc A r c0 * q0 + ∑ k : Fin s, A r (c0.succAbove k) * q' k
              = ∑ k : Fin s, (A r (c0.succAbove k) * q' k - A r c0 * (coeff k * q' k)) := by
                  simp only [q0, mul_neg, Finset.mul_sum, Finset.sum_sub_distrib]
                  ring
            _ = ∑ k : Fin s, A' r k * q' k :=
                  Finset.sum_congr rfl fun k _ => by simp [A']; ring
            _ = 0 := hr'
        · intro c
          refine c0.succAboveCases ?_ ?_ c
          · simp only [q, Fin.insertNth_apply_same, q0, hx0]
            push_cast
            have hsub : (-∑ k : Fin s, (coeff k : ℝ) * (q' k : ℝ)) -
                (-∑ k : Fin s, (coeff k : ℝ) * x' k) =
                ∑ k : Fin s, (coeff k : ℝ) * (x' k - (q' k : ℝ)) := by
              rw [show (-∑ k : Fin s, (coeff k : ℝ) * (q' k : ℝ)) -
                  (-∑ k : Fin s, (coeff k : ℝ) * x' k) =
                  (∑ k : Fin s, (coeff k : ℝ) * x' k) -
                  (∑ k : Fin s, (coeff k : ℝ) * (q' k : ℝ)) by ring,
                ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun k _ => by ring
            rw [hsub]
            calc |∑ k : Fin s, (coeff k : ℝ) * (x' k - (q' k : ℝ))|
                ≤ ∑ k : Fin s, |(coeff k : ℝ) * (x' k - (q' k : ℝ))| :=
                    Finset.abs_sum_le_sum_abs _ _
              _ = ∑ k : Fin s, |(coeff k : ℝ)| * |(q' k : ℝ) - x' k| :=
                    Finset.sum_congr rfl fun k _ => by rw [abs_mul, abs_sub_comm]
              _ ≤ ∑ k : Fin s, |(coeff k : ℝ)| * (ε / B) :=
                    Finset.sum_le_sum fun k _ =>
                      mul_le_mul_of_nonneg_left (le_of_lt (hq'_close k)) (abs_nonneg _)
              _ = (∑ k : Fin s, |(coeff k : ℝ)|) * (ε / B) := (Finset.sum_mul _ _ _).symm
              _ < B * (ε / B) := by
                    have hlt : ∑ k : Fin s, |(coeff k : ℝ)| < B := by dsimp [B]; linarith
                    exact mul_lt_mul_of_pos_right hlt (div_pos hε hB_pos)
              _ = ε := mul_div_cancel₀ ε (ne_of_gt hB_pos)
          · intro k
            simp only [q, Fin.insertNth_apply_succAbove]
            calc |(q' k : ℝ) - x (c0.succAbove k)|
                < ε / B := hq'_close k
              _ ≤ ε := div_le_self (le_of_lt hε) hB_ge

/-- Rational nonnegative probability solutions of `(A - Aᵀ) x = 0` are dense in the
    real Eulerian polytope `{x ∈ Δ_n | A x = Aᵀ x}`. -/
theorem rat_eulerian_dense_in_real_eulerian {n : ℕ} (D : OrientedDigraph n)
    (x : Fin n → ℝ) (hx_nn : ∀ i : Fin n, 0 ≤ x i) (hx_sum : ∑ i : Fin n, x i = 1)
    (heul : ∀ i : Fin n, ∑ j : Fin n, D.adjMat i j * x j = ∑ j : Fin n, D.adjMat j i * x j)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q : Fin n → ℚ,
      (∀ i : Fin n, 0 ≤ q i) ∧ (∑ i : Fin n, q i = 1) ∧
      (∀ i : Fin n,
        ∑ j : Fin n, (if D.adj i j = true then (1 : ℚ) else 0) * q j =
          ∑ j : Fin n, (if D.adj j i = true then (1 : ℚ) else 0) * q j) ∧
      (∀ i : Fin n, |(q i : ℝ) - x i| < ε) := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun i => 0 < x i
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall0 : ∀ i : Fin n, x i = 0 := fun i => by
      have hi : i ∉ S := by simp [hemp]
      have hle : x i ≤ 0 := by simpa [S] using hi
      exact le_antisymm hle (hx_nn i)
    have : ∑ i : Fin n, x i = 0 := Finset.sum_eq_zero fun i _ => hall0 i
    linarith
  let s : ℕ := S.card
  have hs_pos : 0 < s := Finset.card_pos.mpr hS_ne
  let e : Fin s ≃ S := (Fintype.equivFinOfCardEq (by simp [s])).symm
  let emb : Fin s → Fin n := fun k => (e k).val
  have hemb_inj : Function.Injective emb := fun a b h => e.injective (Subtype.ext h)
  have hx_pos_emb : ∀ k : Fin s, 0 < x (emb k) := fun k => (Finset.mem_filter.mp (e k).property).2
  have hx_zero_out : ∀ i : Fin n, i ∉ S → x i = 0 := fun i hi =>
    le_antisymm (by simpa [S] using hi) (hx_nn i)
  have hsum_emb : ∀ f : Fin n → ℝ, (∀ i : Fin n, i ∉ S → f i = 0) →
      ∑ k : Fin s, f (emb k) = ∑ i : Fin n, f i := by
    intro f hf
    calc ∑ k : Fin s, f (emb k)
        = ∑ u : S, f u.val := Equiv.sum_comp e (fun u : S => f u.val)
      _ = ∑ i ∈ S, f i := Finset.sum_coe_sort S f
      _ = ∑ i : Fin n, f i := Finset.sum_subset (Finset.subset_univ S) fun i _ hi => hf i hi
  let A : Fin n → Fin s → ℚ := fun i k =>
    (if D.adj i (emb k) = true then (1 : ℚ) else 0) -
      (if D.adj (emb k) i = true then (1 : ℚ) else 0)
  have hsol : ∀ i : Fin n, ∑ k : Fin s, (A i k : ℝ) * x (emb k) = 0 := by
    intro i
    have h1 := hsum_emb (fun j => D.adjMat i j * x j - D.adjMat j i * x j)
      (fun j hj => by simp [hx_zero_out j hj])
    have h2 : ∑ j : Fin n, (D.adjMat i j * x j - D.adjMat j i * x j) = 0 := by
      rw [Finset.sum_sub_distrib, heul i, sub_self]
    rw [← h2, ← h1]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [A, OrientedDigraph.adjMat, Matrix.of_apply]
    push_cast; split_ifs <;> ring
  let δ0 : ℝ := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hs_pos⟩⟩) (fun k : Fin s => x (emb k))
  have hδ0_pos : 0 < δ0 := by
    obtain ⟨k0, _, hk0⟩ := Finset.exists_mem_eq_inf'
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hs_pos⟩⟩) (fun k : Fin s => x (emb k))
    change 0 < Finset.univ.inf' _ _
    rw [hk0]; exact hx_pos_emb k0
  have hδ0_le : ∀ k : Fin s, δ0 ≤ x (emb k) := fun k => Finset.inf'_le _ (Finset.mem_univ k)
  have hsR_pos : (0 : ℝ) < s := by exact_mod_cast hs_pos
  let η' : ℝ := min (δ0 / 2) (min (1 / (2 * (s : ℝ))) (ε / (4 * (s : ℝ))))
  have hη'_pos : 0 < η' := lt_min (by linarith) (lt_min (by positivity) (by positivity))
  obtain ⟨q'', hq''_sol, hq''_close⟩ := rat_ker_dense_in_real_ker s n A (fun k => x (emb k)) hsol hη'_pos
  have hq''_pos : ∀ k : Fin s, 0 < q'' k := fun k => by
    have hc := (abs_lt.mp (hq''_close k)).1
    have h1 : η' ≤ δ0 / 2 := min_le_left _ _
    have hR : (0 : ℝ) < (q'' k : ℝ) := by linarith [hδ0_le k, hc, h1, hδ0_pos]
    exact_mod_cast hR
  let M : ℚ := ∑ k : Fin s, q'' k
  have hM_pos : 0 < M := Finset.sum_pos (fun k _ => hq''_pos k) ⟨⟨0, hs_pos⟩, Finset.mem_univ _⟩
  have hM_real_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hM_abs : |(M : ℝ) - 1| < (s : ℝ) * η' := by
    have hx_emb_sum : ∑ k : Fin s, x (emb k) = 1 := by
      rw [hsum_emb x hx_zero_out, hx_sum]
    have hsub : (M : ℝ) - 1 = ∑ k : Fin s, ((q'' k : ℝ) - x (emb k)) := by
      simp only [M, Rat.cast_sum, Finset.sum_sub_distrib, hx_emb_sum]
    rw [hsub]
    calc |∑ k : Fin s, ((q'' k : ℝ) - x (emb k))|
        ≤ ∑ k : Fin s, |(q'' k : ℝ) - x (emb k)| := Finset.abs_sum_le_sum_abs _ _
      _ < ∑ _k : Fin s, η' :=
          Finset.sum_lt_sum_of_nonempty ⟨⟨0, hs_pos⟩, Finset.mem_univ _⟩ fun k _ => hq''_close k
      _ = (s : ℝ) * η' := by simp [Finset.sum_const, nsmul_eq_mul]
  have hsη'_half : (s : ℝ) * η' ≤ 1 / 2 := by
    have h : η' ≤ 1 / (2 * (s : ℝ)) := le_trans (min_le_right _ _) (min_le_left _ _)
    calc (s : ℝ) * η' ≤ (s : ℝ) * (1 / (2 * (s : ℝ))) := mul_le_mul_of_nonneg_left h (le_of_lt hsR_pos)
      _ = 1 / 2 := by field_simp [ne_of_gt hsR_pos]
  have hsη'_eps : (s : ℝ) * η' ≤ ε / 4 := by
    have h : η' ≤ ε / (4 * (s : ℝ)) := le_trans (min_le_right _ _) (min_le_right _ _)
    calc (s : ℝ) * η' ≤ (s : ℝ) * (ε / (4 * (s : ℝ))) := mul_le_mul_of_nonneg_left h (le_of_lt hsR_pos)
      _ = ε / 4 := by field_simp [ne_of_gt hsR_pos]
  have hM_ge_half : (1 / 2 : ℝ) ≤ (M : ℝ) := by linarith [(abs_lt.mp hM_abs).1]
  let q : Fin n → ℚ := fun i =>
    if hi : i ∈ S then q'' (e.symm ⟨i, hi⟩) / M else 0
  have hq_emb : ∀ k : Fin s, q (emb k) = q'' k / M := fun k => by
    have hk : emb k ∈ S := (e k).property
    simp only [q, dite_eq_left hk]
    congr 2
    exact e.symm_apply_apply k
  have hq_out : ∀ i : Fin n, i ∉ S → q i = 0 := fun i hi => by simp [q, hi]
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ S
    · simp only [q, dite_eq_left hi]; exact div_nonneg (le_of_lt (hq''_pos _)) (le_of_lt hM_pos)
    · simp [q, hi]
  · calc ∑ i : Fin n, q i
        = ∑ i ∈ S, q i := (Finset.sum_subset (Finset.subset_univ S) fun i _ hi => hq_out i hi).symm
      _ = ∑ u : S, q u.val := (Finset.sum_coe_sort S q).symm
      _ = ∑ k : Fin s, q (emb k) := (Equiv.sum_comp e (fun u : S => q u.val)).symm
      _ = ∑ k : Fin s, q'' k / M := Finset.sum_congr rfl fun k _ => hq_emb k
      _ = M / M := by rw [← Finset.sum_div]
      _ = 1 := div_self (ne_of_gt hM_pos)
  · intro i
    have hdiff : ∑ j : Fin n, ((if D.adj i j = true then (1 : ℚ) else 0) * q j -
        (if D.adj j i = true then (1 : ℚ) else 0) * q j) = 0 := by
      have hsub : ∑ j : Fin n, ((if D.adj i j = true then (1 : ℚ) else 0) * q j -
          (if D.adj j i = true then (1 : ℚ) else 0) * q j) =
          ∑ k : Fin s, A i k * (q'' k / M) := by
        calc _ = ∑ j ∈ S, ((if D.adj i j = true then (1 : ℚ) else 0) * q j -
                  (if D.adj j i = true then (1 : ℚ) else 0) * q j) :=
                (Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by simp [hq_out j hj]).symm
          _ = ∑ u : S, ((if D.adj i u.val = true then (1 : ℚ) else 0) * q u.val -
                (if D.adj u.val i = true then (1 : ℚ) else 0) * q u.val) :=
                (Finset.sum_coe_sort S _).symm
          _ = ∑ k : Fin s, ((if D.adj i (emb k) = true then (1 : ℚ) else 0) * q (emb k) -
                (if D.adj (emb k) i = true then (1 : ℚ) else 0) * q (emb k)) :=
                (Equiv.sum_comp e _).symm
          _ = ∑ k : Fin s, A i k * (q'' k / M) :=
                Finset.sum_congr rfl fun k _ => by rw [hq_emb k]; simp only [A]; ring
      rw [hsub]
      have : ∑ k : Fin s, A i k * (q'' k / M) = (∑ k : Fin s, A i k * q'' k) / M := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by ring
      rw [this, hq''_sol i, zero_div]
    rw [Finset.sum_sub_distrib] at hdiff
    linarith
  · intro i
    by_cases hi : i ∈ S
    · let k : Fin s := e.symm ⟨i, hi⟩
      have hik : emb k = i := congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
      rw [← hik, hq_emb k, Rat.cast_div]
      have hx_le1 : x (emb k) ≤ 1 := by
        rw [← hx_sum]; exact Finset.single_le_sum (fun j _ => hx_nn j) (Finset.mem_univ _)
      have hx_nn_k : 0 ≤ x (emb k) := hx_nn _
      have hη'_eps : η' ≤ ε / 4 := by
        have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos
        calc η' ≤ ε / (4 * (s : ℝ)) := le_trans (min_le_right _ _) (min_le_right _ _)
          _ ≤ ε / 4 := div_le_div_of_nonneg_left (le_of_lt hε) (by norm_num) (by linarith)
      have hnum : |(q'' k : ℝ) - (M : ℝ) * x (emb k)| < ε / 2 := by
        calc |(q'' k : ℝ) - (M : ℝ) * x (emb k)|
            = |((q'' k : ℝ) - x (emb k)) + (1 - (M : ℝ)) * x (emb k)| := by ring_nf
          _ ≤ |(q'' k : ℝ) - x (emb k)| + |(1 - (M : ℝ)) * x (emb k)| := abs_add_le _ _
          _ = |(q'' k : ℝ) - x (emb k)| + |(M : ℝ) - 1| * x (emb k) := by
                rw [abs_mul, abs_sub_comm 1 (M : ℝ), abs_of_nonneg hx_nn_k]
          _ < η' + (s : ℝ) * η' * 1 := by
                have h1 := hq''_close k
                have h2 : |(M : ℝ) - 1| * x (emb k) ≤ ((s : ℝ) * η') * 1 :=
                  mul_le_mul (le_of_lt hM_abs) hx_le1 hx_nn_k (by positivity)
                linarith
          _ ≤ ε / 4 + ε / 4 := by linarith [hη'_eps, hsη'_eps]
          _ = ε / 2 := by ring
      have heq_div : (q'' k : ℝ) / (M : ℝ) - x (emb k) =
          ((q'' k : ℝ) - (M : ℝ) * x (emb k)) / (M : ℝ) := by
        field_simp [ne_of_gt hM_real_pos]
      rw [heq_div, abs_div, abs_of_pos hM_real_pos]
      calc |(q'' k : ℝ) - (M : ℝ) * x (emb k)| / (M : ℝ)
          < (ε / 2) / (M : ℝ) := div_lt_div_of_pos_right hnum hM_real_pos
        _ ≤ (ε / 2) / (1 / 2) :=
            div_le_div_of_nonneg_left (by linarith) (by norm_num) hM_ge_half
        _ = ε := by ring
    · simp only [hq_out i hi, Rat.cast_zero, hx_zero_out i hi, sub_self, abs_zero]
      exact hε

/-- Independent-set blowup `D[K̄_{m_1}, ..., K̄_{m_s}]` transported to `Fin (∑ i, m i)`. -/
noncomputable def indepBlowup {s : ℕ} (D : OrientedDigraph s) (m : Fin s → ℕ) :
    OrientedDigraph (∑ i : Fin s, m i) :=
  let e : Fin (∑ i : Fin s, m i) ≃ Σ i : Fin s, Fin (m i) :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, Fintype.card_fin])).symm
  { adj := fun u v => D.adj (e u).1 (e v).1
    irrefl := fun u => D.irrefl (e u).1
    antisymm := fun u v h => D.antisymm (e u).1 (e v).1 h }

/-- Walks in `indepBlowup D m` project to walks in `D`. -/
private lemma indepBlowup_hasWalk_proj {s : ℕ} (D : OrientedDigraph s) (m : Fin s → ℕ)
    (e : Fin (∑ i : Fin s, m i) ≃ Σ i : Fin s, Fin (m i))
    (he : e = (Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, Fintype.card_fin])).symm) :
    ∀ (k : ℕ) (u v : Fin (∑ i : Fin s, m i)),
      (indepBlowup D m).hasWalk k u v → D.hasWalk k (e u).1 (e v).1
  | 0, u, v, h => by subst h; rfl
  | k + 1, u, v, ⟨w, huw, hwv⟩ => by
      have huw' : D.adj (e u).1 (e w).1 = true := by simpa [indepBlowup, he] using huw
      exact ⟨(e w).1, huw', indepBlowup_hasWalk_proj D m e he k w v hwv⟩

/-- Walks of length `1` or `2` lift from `D` to `indepBlowup D m` when all `m i > 0`. -/
private lemma indepBlowup_cumBall_two_eq {s : ℕ} (D : OrientedDigraph s) (m : Fin s → ℕ)
    (hm : ∀ i : Fin s, 0 < m i) (u v : Fin (∑ i : Fin s, m i)) :
    let e : Fin (∑ i : Fin s, m i) ≃ Σ i : Fin s, Fin (m i) :=
      (Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, Fintype.card_fin])).symm
    (indepBlowup D m).cumBall 2 u v = D.cumBall 2 (e u).1 (e v).1 := by
  intro e
  apply Bool.eq_iff_iff.mpr
  rw [(indepBlowup D m).cumBall_two_eq_true_iff, D.cumBall_two_eq_true_iff]
  constructor
  · rintro (ha | hw2)
    · exact Or.inl ha
    · exact Or.inr (indepBlowup_hasWalk_proj D m e rfl 2 u v hw2)
  · rintro (ha | ⟨w, huw, z, hwz, hzv⟩)
    · exact Or.inl ha
    · change z = (e v).1 at hzv; subst hzv
      let wm : Fin (∑ i : Fin s, m i) := e.symm ⟨w, ⟨0, hm w⟩⟩
      have hwm : (e wm).1 = w := congrArg Sigma.fst (e.apply_symm_apply ⟨w, ⟨0, hm w⟩⟩)
      refine Or.inr ⟨wm, ?_, v, ?_, rfl⟩
      · change D.adj (e u).1 (e wm).1 = true; rwa [hwm]
      · change D.adj (e wm).1 (e v).1 = true; rwa [hwm]

/-- `indepBlowup D m` preserves `QFree(q_len)` for every `q_len`. -/
theorem indepBlowup_not_hasDirectedCycleLe {s q_len : ℕ} (D : OrientedDigraph s) (m : Fin s → ℕ)
    (hfree : ¬D.hasDirectedCycleLe q_len) : ¬(indepBlowup D m).hasDirectedCycleLe q_len := by
  let e : Fin (∑ i : Fin s, m i) ≃ Σ i : Fin s, Fin (m i) :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, Fintype.card_fin])).symm
  rintro ⟨k, hk1, hkq, u, hu⟩
  exact hfree ⟨k, hk1, hkq, (e u).1, indepBlowup_hasWalk_proj D m e rfl k u u hu⟩

/-- **Theorem `v10-B2` (Rational Part):** Unweighted Eulerian `EQC(2)` on `QFree(m)` implies
    `EQC(2)` for every rational Eulerian distribution `q ∈ Δ_n ∩ ℚ^n` on every `QFree(m)` digraph. -/
theorem unweighted_eulerian_eqc2_implies_rat_eqc2 {m : ℕ} (hU : UnweightedEulerianEQC2 m)
    {n : ℕ} (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe m)
    (q : Fin n → ℚ) (hq_nn : ∀ i : Fin n, 0 ≤ q i) (hq_sum : ∑ i : Fin n, q i = 1)
    (heul : ∀ i : Fin n,
      ∑ j : Fin n, (if D.adj i j = true then (1 : ℚ) else 0) * q j =
        ∑ j : Fin n, (if D.adj j i = true then (1 : ℚ) else 0) * q j) :
    2 * (∑ i : Fin n, ∑ j : Fin n, (q i : ℝ) * D.adjMat i j * (q j : ℝ)) ≤
      ∑ i : Fin n, ∑ j : Fin n, (q i : ℝ) * D.twoBallMat i j * (q j : ℝ) := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun i => 0 < q i
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall0 : ∀ i : Fin n, q i = 0 := fun i => by
      have hi : i ∉ S := by simp [hemp]
      exact le_antisymm (by simpa [S] using hi) (hq_nn i)
    have : ∑ i : Fin n, q i = 0 := Finset.sum_eq_zero fun i _ => hall0 i
    linarith
  let s : ℕ := S.card
  let eS : Fin s ≃ S := (Fintype.equivFinOfCardEq (by simp [s])).symm
  let emb : Fin s → Fin n := fun k => (eS k).val
  have hq_out : ∀ i : Fin n, i ∉ S → q i = 0 := fun i hi =>
    le_antisymm (by simpa [S] using hi) (hq_nn i)
  have hq_pos : ∀ k : Fin s, 0 < q (emb k) := fun k => (Finset.mem_filter.mp (eS k).property).2
  let D_S : OrientedDigraph s :=
    { adj := fun a b => D.adj (emb a) (emb b)
      irrefl := fun a => D.irrefl (emb a)
      antisymm := fun a b h => D.antisymm (emb a) (emb b) h }
  have hDS_walk : ∀ (k : ℕ) (a b : Fin s), D_S.hasWalk k a b → D.hasWalk k (emb a) (emb b) := by
    intro k
    induction k with
    | zero => intro a b h; subst h; rfl
    | succ k ih => intro a b ⟨w, haw, hwb⟩; exact ⟨emb w, haw, ih w b hwb⟩
  have hDS_free : ¬D_S.hasDirectedCycleLe m := fun ⟨k, hk1, hkm, a, ha⟩ =>
    hfree ⟨k, hk1, hkm, emb a, hDS_walk k a a ha⟩
  have hDS_twoBall_le : ∀ a b : Fin s,
      D_S.twoBallMat a b ≤ D.twoBallMat (emb a) (emb b) := by
    intro a b
    simp only [OrientedDigraph.twoBallMat, Matrix.of_apply]
    by_cases h : D_S.cumBall 2 a b = true
    · obtain ⟨t, ht1, ht2, hw⟩ := (D_S.cumBall_eq_true_iff 2 a b).mp h
      have hD : D.cumBall 2 (emb a) (emb b) = true :=
        (D.cumBall_eq_true_iff 2 (emb a) (emb b)).mpr ⟨t, ht1, ht2, hDS_walk t a b hw⟩
      rw [ite_eq_left h, ite_eq_left hD]
    · rw [ite_eq_right h]; split_ifs <;> norm_num
  -- Clear denominators: `K = ∏ k, (q (emb k)).den > 0`.
  let K : ℕ := ∏ k : Fin s, (q (emb k)).den
  have hK_pos : 0 < K := Finset.prod_pos fun k _ => (q (emb k)).den_pos
  have hden_dvd : ∀ k : Fin s, ((q (emb k)).den : ℤ) ∣ (K : ℤ) := fun k => by
    exact_mod_cast Finset.dvd_prod_of_mem (fun j : Fin s => (q (emb j)).den) (Finset.mem_univ k)
  let mult : Fin s → ℕ := fun k => (q (emb k) * (K : ℚ)).num.toNat
  have hmult_eq : ∀ k : Fin s, (mult k : ℚ) = q (emb k) * (K : ℚ) := by
    intro k
    have hdvd := hden_dvd k
    have hmul_int : q (emb k) * (K : ℚ) = ((q (emb k)).num * ((K : ℤ) / ((q (emb k)).den : ℤ)) : ℤ) := by
      have h1 : (q (emb k)).den ≠ 0 := (q (emb k)).den_ne_zero
      have hK_split : (K : ℤ) = ((q (emb k)).den : ℤ) * ((K : ℤ) / ((q (emb k)).den : ℤ)) :=
        (Int.mul_ediv_cancel' hdvd).symm
      have hK_q : (K : ℚ) = ((q (emb k)).den : ℚ) * (((K : ℤ) / ((q (emb k)).den : ℤ) : ℤ) : ℚ) := by
        exact_mod_cast hK_split
      conv_lhs => rw [← Rat.num_div_den (q (emb k))]
      rw [hK_q]
      have hdn : ((q (emb k)).den : ℚ) ≠ 0 := by exact_mod_cast h1
      field_simp [hdn]
      push_cast
      rfl
    have hnn_rat : 0 ≤ q (emb k) * (K : ℚ) :=
      mul_nonneg (le_of_lt (hq_pos k)) (by exact_mod_cast Nat.zero_le K)
    rw [hmul_int] at hnn_rat ⊢
    have hnn_int : 0 ≤ (q (emb k)).num * ((K : ℤ) / ((q (emb k)).den : ℤ)) := by
      exact_mod_cast hnn_rat
    simp only [mult, hmul_int, Rat.num_intCast]
    exact_mod_cast Int.toNat_of_nonneg hnn_int
  have hmult_pos : ∀ k : Fin s, 0 < mult k := fun k => by
    have hpos_q : (0 : ℚ) < (mult k : ℚ) := by
      rw [hmult_eq k]; exact mul_pos (hq_pos k) (by exact_mod_cast hK_pos)
    exact_mod_cast hpos_q
  let N : ℕ := ∑ k : Fin s, mult k
  have hsum_emb_q : ∑ k : Fin s, q (emb k) = 1 := by
    calc ∑ k : Fin s, q (emb k)
        = ∑ u : S, q u.val := Equiv.sum_comp eS (fun u : S => q u.val)
      _ = ∑ i ∈ S, q i := Finset.sum_coe_sort S q
      _ = ∑ i : Fin n, q i := Finset.sum_subset (Finset.subset_univ S) fun i _ hi => hq_out i hi
      _ = 1 := hq_sum
  have hN_eq_K : N = K := by
    have hQ : (N : ℚ) = (K : ℚ) := by
      calc (N : ℚ) = ∑ k : Fin s, (mult k : ℚ) := by simp [N]
        _ = ∑ k : Fin s, q (emb k) * (K : ℚ) := Finset.sum_congr rfl fun k _ => hmult_eq k
        _ = (∑ k : Fin s, q (emb k)) * (K : ℚ) := (Finset.sum_mul _ _ _).symm
        _ = (K : ℚ) := by rw [hsum_emb_q, one_mul]
    exact_mod_cast hQ
  let B : OrientedDigraph N := indepBlowup D_S mult
  let eB : Fin N ≃ Σ k : Fin s, Fin (mult k) :=
    (Fintype.equivFinOfCardEq (by simp [N, Fintype.card_sigma, Fintype.card_fin])).symm
  have hB_free : ¬B.hasDirectedCycleLe m := indepBlowup_not_hasDirectedCycleLe D_S mult hDS_free
  -- Helper to rewrite sums over `Fin N` as weighted sums over `Fin s`.
  have hsum_B : ∀ f : Fin s → ℕ, ∑ v : Fin N, f (eB v).1 = ∑ k : Fin s, f k * mult k := by
    intro f
    calc ∑ v : Fin N, f (eB v).1
        = ∑ p : Σ k : Fin s, Fin (mult k), f p.1 := Equiv.sum_comp eB (fun p => f p.1)
      _ = ∑ k : Fin s, ∑ _a : Fin (mult k), f k := Fintype.sum_sigma _
      _ = ∑ k : Fin s, f k * mult k := Finset.sum_congr rfl fun k _ => by
            simp [Finset.sum_const, mul_comm]
  have hB_eul : ∀ v : Fin N, (B.outNbrs v).card = (B.inNbrs v).card := by
    intro v
    set k0 := (eB v).1
    have hout : (B.outNbrs v).card = ∑ k : Fin s, (if D_S.adj k0 k = true then 1 else 0) * mult k := by
      rw [OrientedDigraph.outNbrs, Finset.card_filter]
      exact hsum_B (fun k => if D_S.adj k0 k = true then 1 else 0)
    have hin : (B.inNbrs v).card = ∑ k : Fin s, (if D_S.adj k k0 = true then 1 else 0) * mult k := by
      rw [OrientedDigraph.inNbrs, Finset.card_filter]
      exact hsum_B (fun k => if D_S.adj k k0 = true then 1 else 0)
    rw [hout, hin]
    have hQ_eq : (∑ k : Fin s, (if D_S.adj k0 k = true then (1 : ℚ) else 0) * (mult k : ℚ)) =
        ∑ k : Fin s, (if D_S.adj k k0 = true then (1 : ℚ) else 0) * (mult k : ℚ) := by
      have hi := heul (emb k0)
      have hL : ∑ k : Fin s, (if D_S.adj k0 k = true then (1 : ℚ) else 0) * (mult k : ℚ) =
          (∑ j : Fin n, (if D.adj (emb k0) j = true then (1 : ℚ) else 0) * q j) * (K : ℚ) := by
        calc _ = ∑ k : Fin s, (if D.adj (emb k0) (emb k) = true then (1 : ℚ) else 0) * (q (emb k) * (K : ℚ)) :=
                Finset.sum_congr rfl fun k _ => by rw [hmult_eq k]
          _ = (∑ k : Fin s, (if D.adj (emb k0) (emb k) = true then (1 : ℚ) else 0) * q (emb k)) * (K : ℚ) := by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
          _ = (∑ j : Fin n, (if D.adj (emb k0) j = true then (1 : ℚ) else 0) * q j) * (K : ℚ) := by
                congr 1
                calc _ = ∑ u : S, (if D.adj (emb k0) u.val = true then (1 : ℚ) else 0) * q u.val :=
                        Equiv.sum_comp eS _
                  _ = ∑ j ∈ S, (if D.adj (emb k0) j = true then (1 : ℚ) else 0) * q j :=
                        Finset.sum_coe_sort S (fun j => (if D.adj (emb k0) j = true then (1 : ℚ) else 0) * q j)
                  _ = ∑ j : Fin n, (if D.adj (emb k0) j = true then (1 : ℚ) else 0) * q j :=
                        Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by simp [hq_out j hj]
      have hR : ∑ k : Fin s, (if D_S.adj k k0 = true then (1 : ℚ) else 0) * (mult k : ℚ) =
          (∑ j : Fin n, (if D.adj j (emb k0) = true then (1 : ℚ) else 0) * q j) * (K : ℚ) := by
        calc _ = ∑ k : Fin s, (if D.adj (emb k) (emb k0) = true then (1 : ℚ) else 0) * (q (emb k) * (K : ℚ)) :=
                Finset.sum_congr rfl fun k _ => by rw [hmult_eq k]
          _ = (∑ k : Fin s, (if D.adj (emb k) (emb k0) = true then (1 : ℚ) else 0) * q (emb k)) * (K : ℚ) := by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
          _ = (∑ j : Fin n, (if D.adj j (emb k0) = true then (1 : ℚ) else 0) * q j) * (K : ℚ) := by
                congr 1
                calc _ = ∑ u : S, (if D.adj u.val (emb k0) = true then (1 : ℚ) else 0) * q u.val :=
                        Equiv.sum_comp eS _
                  _ = ∑ j ∈ S, (if D.adj j (emb k0) = true then (1 : ℚ) else 0) * q j :=
                        Finset.sum_coe_sort S (fun j => (if D.adj j (emb k0) = true then (1 : ℚ) else 0) * q j)
                  _ = ∑ j : Fin n, (if D.adj j (emb k0) = true then (1 : ℚ) else 0) * q j :=
                        Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by simp [hq_out j hj]
      rw [hL, hR, hi]
    exact_mod_cast (by simpa using hQ_eq :
      ((∑ k : Fin s, (if D_S.adj k0 k = true then 1 else 0) * mult k : ℕ) : ℚ) =
      ((∑ k : Fin s, (if D_S.adj k k0 = true then 1 else 0) * mult k : ℕ) : ℚ))
  have hB_eqc := hU N B hB_free hB_eul
  have hsum_B2 : ∀ f : Fin s → Fin s → ℕ,
      ∑ u : Fin N, ∑ v : Fin N, f (eB u).1 (eB v).1 =
        ∑ a : Fin s, ∑ b : Fin s, f a b * mult a * mult b := by
    intro f
    calc ∑ u : Fin N, ∑ v : Fin N, f (eB u).1 (eB v).1
        = ∑ u : Fin N, ∑ b : Fin s, f (eB u).1 b * mult b :=
            Finset.sum_congr rfl fun u _ => hsum_B (fun b => f (eB u).1 b)
      _ = ∑ b : Fin s, ∑ u : Fin N, f (eB u).1 b * mult b := Finset.sum_comm
      _ = ∑ b : Fin s, ∑ a : Fin s, f a b * mult b * mult a :=
            Finset.sum_congr rfl fun b _ => hsum_B (fun a => f a b * mult b)
      _ = ∑ a : Fin s, ∑ b : Fin s, f a b * mult a * mult b := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hB_arc : arcCount B =
      ∑ a : Fin s, ∑ b : Fin s, (if D_S.adj a b = true then 1 else 0) * mult a * mult b := by
    rw [arcCount_eq_sum_ite]
    exact hsum_B2 (fun a b => if D_S.adj a b = true then 1 else 0)
  have hB_two : B.twoBallCount =
      ∑ a : Fin s, ∑ b : Fin s, (if D_S.cumBall 2 a b = true then 1 else 0) * mult a * mult b := by
    rw [OrientedDigraph.twoBallCount]
    have hcb : ∀ u v : Fin N, B.cumBall 2 u v = D_S.cumBall 2 (eB u).1 (eB v).1 :=
      indepBlowup_cumBall_two_eq D_S mult hmult_pos
    simp_rw [hcb]
    exact hsum_B2 (fun a b => if D_S.cumBall 2 a b = true then 1 else 0)
  rw [hB_arc, hB_two] at hB_eqc
  have hR_ineq : 2 * (∑ a : Fin s, ∑ b : Fin s, (mult a : ℝ) * D_S.adjMat a b * (mult b : ℝ)) ≤
      ∑ a : Fin s, ∑ b : Fin s, (mult a : ℝ) * D_S.twoBallMat a b * (mult b : ℝ) := by
    have hcast : (2 : ℝ) * ((∑ a : Fin s, ∑ b : Fin s, (if D_S.adj a b = true then 1 else 0) * mult a * mult b : ℕ) : ℝ) ≤
        ((∑ a : Fin s, ∑ b : Fin s, (if D_S.cumBall 2 a b = true then 1 else 0) * mult a * mult b : ℕ) : ℝ) := by
      exact_mod_cast hB_eqc
    convert hcast using 2
    · push_cast; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp only [OrientedDigraph.adjMat, Matrix.of_apply]; split_ifs <;> ring
    · push_cast; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp only [OrientedDigraph.twoBallMat, Matrix.of_apply]; split_ifs <;> ring
  have hK_real_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
  have hK2_pos : (0 : ℝ) < (K : ℝ) ^ 2 := sq_pos_of_pos hK_real_pos
  have hmult_real : ∀ k : Fin s, (mult k : ℝ) = (q (emb k) : ℝ) * (K : ℝ) := fun k => by
    exact_mod_cast hmult_eq k
  have hDS_ineq : 2 * (∑ a : Fin s, ∑ b : Fin s, (q (emb a) : ℝ) * D_S.adjMat a b * (q (emb b) : ℝ)) ≤
      ∑ a : Fin s, ∑ b : Fin s, (q (emb a) : ℝ) * D_S.twoBallMat a b * (q (emb b) : ℝ) := by
    simp_rw [hmult_real] at hR_ineq
    have hL : ∑ a : Fin s, ∑ b : Fin s, ((q (emb a) : ℝ) * (K : ℝ)) * D_S.adjMat a b * ((q (emb b) : ℝ) * (K : ℝ)) =
        (K : ℝ) ^ 2 * ∑ a : Fin s, ∑ b : Fin s, (q (emb a) : ℝ) * D_S.adjMat a b * (q (emb b) : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
    have hR : ∑ a : Fin s, ∑ b : Fin s, ((q (emb a) : ℝ) * (K : ℝ)) * D_S.twoBallMat a b * ((q (emb b) : ℝ) * (K : ℝ)) =
        (K : ℝ) ^ 2 * ∑ a : Fin s, ∑ b : Fin s, (q (emb a) : ℝ) * D_S.twoBallMat a b * (q (emb b) : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
    rw [hL, hR] at hR_ineq
    nlinarith
  have hsum_emb2 : ∀ f : Fin n → Fin n → ℝ,
      (∀ i j : Fin n, i ∉ S ∨ j ∉ S → f i j = 0) →
      ∑ a : Fin s, ∑ b : Fin s, f (emb a) (emb b) = ∑ i : Fin n, ∑ j : Fin n, f i j := by
    intro f hf
    calc ∑ a : Fin s, ∑ b : Fin s, f (emb a) (emb b)
        = ∑ a : Fin s, ∑ j : Fin n, f (emb a) j :=
            Finset.sum_congr rfl fun a _ => by
              calc ∑ b : Fin s, f (emb a) (emb b)
                  = ∑ u : S, f (emb a) u.val := Equiv.sum_comp eS (fun u : S => f (emb a) u.val)
                _ = ∑ j ∈ S, f (emb a) j := Finset.sum_coe_sort S (fun j => f (emb a) j)
                _ = ∑ j : Fin n, f (emb a) j :=
                      Finset.sum_subset (Finset.subset_univ S) fun j _ hj => hf _ _ (Or.inr hj)
      _ = ∑ j : Fin n, ∑ a : Fin s, f (emb a) j := Finset.sum_comm
      _ = ∑ j : Fin n, ∑ i : Fin n, f i j :=
            Finset.sum_congr rfl fun j _ => by
              calc ∑ a : Fin s, f (emb a) j
                  = ∑ u : S, f u.val j := Equiv.sum_comp eS (fun u : S => f u.val j)
                _ = ∑ i ∈ S, f i j := Finset.sum_coe_sort S (fun i => f i j)
                _ = ∑ i : Fin n, f i j :=
                      Finset.sum_subset (Finset.subset_univ S) fun i _ hi => hf _ _ (Or.inl hi)
      _ = ∑ i : Fin n, ∑ j : Fin n, f i j := Finset.sum_comm
  have hA_eq : ∑ a : Fin s, ∑ b : Fin s, (q (emb a) : ℝ) * D_S.adjMat a b * (q (emb b) : ℝ) =
      ∑ i : Fin n, ∑ j : Fin n, (q i : ℝ) * D.adjMat i j * (q j : ℝ) :=
    hsum_emb2 (fun i j => (q i : ℝ) * D.adjMat i j * (q j : ℝ)) fun i j h => by
      rcases h with hi | hj <;> simp [hq_out _ (by assumption)]
  have hH_le : ∑ a : Fin s, ∑ b : Fin s, (q (emb a) : ℝ) * D_S.twoBallMat a b * (q (emb b) : ℝ) ≤
      ∑ i : Fin n, ∑ j : Fin n, (q i : ℝ) * D.twoBallMat i j * (q j : ℝ) := by
    calc ∑ a : Fin s, ∑ b : Fin s, (q (emb a) : ℝ) * D_S.twoBallMat a b * (q (emb b) : ℝ)
        ≤ ∑ a : Fin s, ∑ b : Fin s, (q (emb a) : ℝ) * D.twoBallMat (emb a) (emb b) * (q (emb b) : ℝ) :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
              have hqa : (0 : ℝ) ≤ (q (emb a) : ℝ) := by exact_mod_cast hq_nn _
              have hqb : (0 : ℝ) ≤ (q (emb b) : ℝ) := by exact_mod_cast hq_nn _
              nlinarith [hDS_twoBall_le a b, mul_nonneg hqa hqb]
      _ = ∑ i : Fin n, ∑ j : Fin n, (q i : ℝ) * D.twoBallMat i j * (q j : ℝ) :=
            hsum_emb2 (fun i j => (q i : ℝ) * D.twoBallMat i j * (q j : ℝ)) fun i j h => by
              rcases h with hi | hj <;> simp [hq_out _ (by assumption)]
  linarith [hDS_ineq, hA_eq, hH_le]

/-- **Theorem `v10-B2` (Full Real Closure):** For every `m ≥ 2`, unweighted Eulerian
    `EQC(2)` (`2 |A(D)| ≤ |H_2(D)|`) on `QFree(m)` implies full real Weighted-Eulerian
    `EQC(2)` on all `QFree(m)` oriented digraphs via rational-kernel density. -/
theorem unweighted_eulerian_eqc2_implies_weighted_eqc2 {m : ℕ} (_hm : 2 ≤ m)
    (hU : UnweightedEulerianEQC2 m) : WeightedEQC2 m := by
  intro n D hfree x hx_nn hx_sum heul
  by_contra hlt
  push Not at hlt
  let δ : ℝ := 2 * (∑ i : Fin n, ∑ j : Fin n, x i * D.adjMat i j * x j) -
    ∑ i : Fin n, ∑ j : Fin n, x i * D.twoBallMat i j * x j
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  let ε : ℝ := δ / (6 * (n : ℝ) ^ 2 + 1)
  have hε_pos : 0 < ε := div_pos hδ_pos (by positivity)
  obtain ⟨q, hq_nn, hq_sum, hq_eul, hq_close⟩ :=
    rat_eulerian_dense_in_real_eulerian D x hx_nn hx_sum heul hε_pos
  have hq_eqc := unweighted_eulerian_eqc2_implies_rat_eqc2 hU D hfree q hq_nn hq_sum hq_eul
  have hdiff_quad : ∀ (M : Matrix (Fin n) (Fin n) ℝ),
      (∀ i j : Fin n, 0 ≤ M i j ∧ M i j ≤ 1) →
      |(∑ i : Fin n, ∑ j : Fin n, x i * M i j * x j) -
        (∑ i : Fin n, ∑ j : Fin n, (q i : ℝ) * M i j * (q j : ℝ))| ≤
        2 * (n : ℝ) ^ 2 * ε := by
    intro M hM
    have hpt : ∀ i j : Fin n,
        |x i * M i j * x j - (q i : ℝ) * M i j * (q j : ℝ)| ≤ 2 * ε := by
      intro i j
      have hxi1 : x i ≤ 1 := by
        rw [← hx_sum]; exact Finset.single_le_sum (fun k _ => hx_nn k) (Finset.mem_univ i)
      have hqj1 : (q j : ℝ) ≤ 1 := by
        have hqR : ∑ k : Fin n, (q k : ℝ) = 1 := by exact_mod_cast hq_sum
        rw [← hqR]
        exact Finset.single_le_sum (fun k _ => Rat.cast_nonneg.mpr (hq_nn k)) (Finset.mem_univ j)
      have hqj0 : 0 ≤ (q j : ℝ) := by exact_mod_cast hq_nn j
      have hM0 : 0 ≤ M i j := (hM i j).1
      have hM1 : M i j ≤ 1 := (hM i j).2
      have hci : |x i - (q i : ℝ)| ≤ ε := by rw [abs_sub_comm]; exact le_of_lt (hq_close i)
      have hcj : |x j - (q j : ℝ)| ≤ ε := by rw [abs_sub_comm]; exact le_of_lt (hq_close j)
      calc |x i * M i j * x j - (q i : ℝ) * M i j * (q j : ℝ)|
          = |M i j * ((x i - (q i : ℝ)) * (q j : ℝ) + x i * (x j - (q j : ℝ)))| := by ring_nf
        _ = |M i j| * |(x i - (q i : ℝ)) * (q j : ℝ) + x i * (x j - (q j : ℝ))| := abs_mul _ _
        _ ≤ 1 * (|(x i - (q i : ℝ)) * (q j : ℝ)| + |x i * (x j - (q j : ℝ))|) := by
              refine mul_le_mul (by rwa [abs_of_nonneg hM0]) (abs_add_le _ _) (abs_nonneg _) zero_le_one
        _ = |x i - (q i : ℝ)| * (q j : ℝ) + x i * |x j - (q j : ℝ)| := by
              rw [one_mul, abs_mul, abs_mul, abs_of_nonneg hqj0, abs_of_nonneg (hx_nn i)]
        _ ≤ ε * 1 + 1 * ε := add_le_add
              (mul_le_mul hci hqj1 hqj0 (le_of_lt hε_pos))
              (mul_le_mul hxi1 hcj (abs_nonneg _) zero_le_one)
        _ = 2 * ε := by ring
    calc |(∑ i : Fin n, ∑ j : Fin n, x i * M i j * x j) -
            (∑ i : Fin n, ∑ j : Fin n, (q i : ℝ) * M i j * (q j : ℝ))|
        = |∑ i : Fin n, ∑ j : Fin n, (x i * M i j * x j - (q i : ℝ) * M i j * (q j : ℝ))| := by
            simp_rw [← Finset.sum_sub_distrib]
      _ ≤ ∑ i : Fin n, |∑ j : Fin n, (x i * M i j * x j - (q i : ℝ) * M i j * (q j : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (2 * ε) :=
            Finset.sum_le_sum fun i _ => le_trans (Finset.abs_sum_le_sum_abs _ _)
              (Finset.sum_le_sum fun j _ => hpt i j)
      _ = 2 * (n : ℝ) ^ 2 * ε := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hA_diff := hdiff_quad D.adjMat (fun i j => ⟨D.adjMat_nonneg i j, D.adjMat_le_one i j⟩)
  have hH_diff := hdiff_quad D.twoBallMat (fun i j => ⟨D.twoBallMat_nonneg i j, D.twoBallMat_le_one i j⟩)
  have hA_bd := (abs_le.mp hA_diff).2
  have hH_bd := (abs_le.mp hH_diff).1
  have h6 : 6 * (n : ℝ) ^ 2 * ε < δ := by
    have hden_pos : (0 : ℝ) < 6 * (n : ℝ) ^ 2 + 1 := by positivity
    calc 6 * (n : ℝ) ^ 2 * ε = (6 * (n : ℝ) ^ 2) * (δ / (6 * (n : ℝ) ^ 2 + 1)) := rfl
      _ < (6 * (n : ℝ) ^ 2 + 1) * (δ / (6 * (n : ℝ) ^ 2 + 1)) :=
          mul_lt_mul_of_pos_right (by linarith) hε_pos
      _ = δ := mul_div_cancel₀ δ (ne_of_gt hden_pos)
  linarith [hδ_pos, hq_eqc, hA_bd, hH_bd, h6]

/-- **Chained `v10-B1 + v10-B2` Theorem:** Unweighted Eulerian `EQC(2)` (`2 |A(D)| ≤ |H_2(D)|`)
    on `QFree(4)` implies unconditional all-`n` Weighted-Eulerian `CH(4)`! -/
theorem unweighted_eulerian_eqc2_implies_weightedEulerianCH4
    (hU : UnweightedEulerianEQC2 4) {n : ℕ} (hn : 0 < n)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe 4)
    (x : Fin n → ℝ) (hx_nn : ∀ i : Fin n, 0 ≤ x i) (hx_sum : ∑ i : Fin n, x i = 1)
    (heul : ∀ i : Fin n, ∑ j ∈ D.outNbrs i, x j = ∑ j ∈ D.inNbrs i, x j) :
    ((∑ i : Fin n, (x i) ^ 2) +
      4 * (∑ i : Fin n, ∑ j : Fin n, x i * D.adjMat i j * x j) ≤ 1) ∧
    (∃ i : Fin n, 0 < x i ∧ x i + 4 * (∑ j ∈ D.outNbrs i, x j) ≤ 1) := by
  have heul' : ∀ i : Fin n, ∑ j : Fin n, D.adjMat i j * x j = ∑ j : Fin n, D.adjMat j i * x j :=
    fun i => by rw [D.adjMat_mulVec_eq_sum_outNbrs, D.adjMat_transpose_mulVec_eq_sum_inNbrs, heul i]
  have heqc := unweighted_eulerian_eqc2_implies_weighted_eqc2 (by omega) hU n D hfree x hx_nn hx_sum heul'
  exact ⟨qfree4_weighted_eqc2_implies_weightedEulerianCH4 D hfree x hx_nn hx_sum heul' heqc,
    qfree4_weighted_eqc2_implies_row_le_one hn D hfree x hx_nn hx_sum heul' heqc⟩

/-! ### Part D — `q = 3` `M_avg^(3)` Bridge to `WeightedCH3CE` & `LiteralCH3` -/

/-- Exact decomposition `M_avg^(3) = E + (3/2) (A - Aᵀ)` with symmetric part
    `E = (1/2) (A + Aᵀ - N_2 - N_2ᵀ)`. -/
theorem mavg3_eq_sym_add_skew {n : ℕ} (D : OrientedDigraph n) (i j : Fin n) :
    D.mAvg3Mat i j =
      (1 / 2 : ℝ) * (D.adjMat i j + D.adjMat j i - D.twoStepGapMat i j - D.twoStepGapMat j i) +
      (3 / 2 : ℝ) * (D.adjMat i j - D.adjMat j i) := by
  rw [D.mAvg3Mat_apply]; ring

/-- On any `QFree(3)` oriented digraph, the quadratic form of `M_avg^(3)` equals `xᵀ (2 A - H_2) x`. -/
theorem qfree3_mavg3_quad_eq_eqc2 {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 3) (x : Fin n → ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, x i * D.mAvg3Mat i j * x j =
      2 * (∑ i : Fin n, ∑ j : Fin n, x i * D.adjMat i j * x j) -
        ∑ i : Fin n, ∑ j : Fin n, x i * D.twoBallMat i j * x j := by
  have hswA : ∑ i : Fin n, ∑ j : Fin n, x i * D.adjMat j i * x j =
      ∑ i : Fin n, ∑ j : Fin n, x i * D.adjMat i j * x j := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have hswN : ∑ i : Fin n, ∑ j : Fin n, x i * D.twoStepGapMat j i * x j =
      ∑ i : Fin n, ∑ j : Fin n, x i * D.twoStepGapMat i j * x j := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have hL : ∑ i : Fin n, ∑ j : Fin n, x i * D.mAvg3Mat i j * x j =
      (∑ i : Fin n, ∑ j : Fin n, x i * D.adjMat i j * x j) -
        ∑ i : Fin n, ∑ j : Fin n, x i * D.twoStepGapMat i j * x j := by
    have hpt : ∀ i j : Fin n, x i * D.mAvg3Mat i j * x j =
        2 * (x i * D.adjMat i j * x j) - (x i * D.adjMat j i * x j) -
        (1 / 2 : ℝ) * (x i * D.twoStepGapMat i j * x j) -
        (1 / 2 : ℝ) * (x i * D.twoStepGapMat j i * x j) := fun i j => by
      rw [D.mAvg3Mat_apply]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith [hswA, hswN]
  have hH : ∑ i : Fin n, ∑ j : Fin n, x i * D.twoBallMat i j * x j =
      (∑ i : Fin n, ∑ j : Fin n, x i * D.adjMat i j * x j) +
        ∑ i : Fin n, ∑ j : Fin n, x i * D.twoStepGapMat i j * x j := by
    simp_rw [D.twoBallMat_eq_adjMat_add_twoStepGapMat hfree, mul_add, add_mul, Finset.sum_add_distrib]
  linarith [hL, hH]

/-- Entrywise comparison `B_3 - J ≤ M_avg^(3)` on every oriented digraph (in particular `QFree(3)`). -/
theorem qfree3_b3_sub_one_le_mavg3 {n : ℕ} (D : OrientedDigraph n)
    (_hfree : ¬D.hasDirectedCycleLe 3) (i j : Fin n) :
    D.b3Mat i j - 1 ≤ D.mAvg3Mat i j := by
  rw [D.mAvg3Mat_apply]
  by_cases hij : i = j
  · subst hij
    have hgap0 : D.twoStepGapMat i i = 0 := by
      simp [OrientedDigraph.twoStepGapMat, OrientedDigraph.twoStepGap, OrientedDigraph.isGap]
    simp [OrientedDigraph.b3Mat, D.adjMat_diag, hgap0]
  · have hG_eq : D.gapMat i j = 1 - D.adjMat i j - D.adjMat j i := by
      rw [D.gapMat_eq i j, ite_eq_right hij]
    have hN1 : D.twoStepGapMat i j ≤ D.gapMat i j := D.twoStepGapMat_le_gapMat i j
    have hN2 : D.twoStepGapMat j i ≤ D.gapMat i j := by
      have := D.twoStepGapMat_le_gapMat j i
      have hsym : D.gapMat j i = D.gapMat i j := by
        simp only [OrientedDigraph.gapMat, Matrix.of_apply, D.isGap_symm]
      linarith
    have hb3 : D.b3Mat i j = 3 * D.adjMat i j := by
      simp [OrientedDigraph.b3Mat, hij]
    linarith [hb3, hG_eq, hN1, hN2]

/-- Dual `M_avg^(3)` hypothesis implies `∃ i, 0 < y i ∧ x_i + 3 x(O_i) ≤ 1` for every `x ∈ Δ_n`. -/
theorem qfree3_mavg3_dual_implies_y_row_le_one {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 3)
    (y : Fin n → ℝ) (hy_nn : ∀ i : Fin n, 0 ≤ y i) (hy_sum : ∑ i : Fin n, y i = 1)
    (hy_le : ∀ j : Fin n, (D.mAvg3Mat.vecMul y) j ≤ 0)
    (x : Fin n → ℝ) (hx_nn : ∀ i : Fin n, 0 ≤ x i) (hx_sum : ∑ i : Fin n, x i = 1) :
    ∃ i : Fin n, 0 < y i ∧ x i + 3 * (∑ j ∈ D.outNbrs i, x j) ≤ 1 := by
  have hsum_le : ∑ i : Fin n, y i * (x i + 3 * (∑ j ∈ D.outNbrs i, x j) - 1) ≤ 0 := by
    calc ∑ i : Fin n, y i * (x i + 3 * (∑ j ∈ D.outNbrs i, x j) - 1)
        = ∑ i : Fin n, ∑ j : Fin n, y i * (D.b3Mat i j - 1) * x j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← D.adjMat_mulVec_eq_sum_outNbrs x i]
            have h1 : x i + 3 * (∑ j : Fin n, D.adjMat i j * x j) - 1 =
                ∑ j : Fin n, (D.b3Mat i j - 1) * x j := by
              simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib, hx_sum]
              have : ∑ j : Fin n, D.b3Mat i j * x j = x i + 3 * ∑ j : Fin n, D.adjMat i j * x j := by
                simp only [OrientedDigraph.b3Mat, Matrix.add_apply, Matrix.one_apply,
                  Matrix.smul_apply, smul_eq_mul, add_mul, ite_mul, one_mul, zero_mul,
                  Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
                  mul_assoc, ← Finset.mul_sum]
              linarith
            rw [h1, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, y i * D.mAvg3Mat i j * x j :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
              have hle := qfree3_b3_sub_one_le_mavg3 D hfree i j
              have hnn : 0 ≤ y i * x j := mul_nonneg (hy_nn i) (hx_nn j)
              nlinarith
      _ = ∑ j : Fin n, (D.mAvg3Mat.vecMul y) j * x j := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [Matrix.vecMul, dotProduct, Finset.sum_mul]
      _ ≤ 0 := Finset.sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (hy_le j) (hx_nn j)
  by_contra hno; push Not at hno
  have hex : ∃ i : Fin n, 0 < y i := by
    by_contra hall; push Not at hall
    have : ∑ i : Fin n, y i ≤ 0 := Finset.sum_nonpos fun i _ => hall i
    linarith
  obtain ⟨i0, hi0⟩ := hex
  have hpos : 0 < ∑ i : Fin n, y i * (x i + 3 * (∑ j ∈ D.outNbrs i, x j) - 1) :=
    Finset.sum_pos'
      (fun i _ => by
        by_cases hyi : y i = 0
        · simp [hyi]
        · have hlt := hno i (lt_of_le_of_ne (hy_nn i) (Ne.symm hyi))
          exact mul_nonneg (hy_nn i) (by linarith))
      ⟨i0, Finset.mem_univ i0, mul_pos hi0 (by linarith [hno i0 hi0])⟩
  linarith

/-- Dual `M_avg^(3)` hypothesis implies `∃ i, x_i + 3 x(O_i) ≤ 1` for every `x ∈ Δ_n`. -/
theorem qfree3_mavg3_dual_implies_row_le_one {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 3)
    (hdual : ∃ y : Fin n → ℝ, (∀ i : Fin n, 0 ≤ y i) ∧ (∑ i : Fin n, y i = 1) ∧
      ∀ j : Fin n, (D.mAvg3Mat.vecMul y) j ≤ 0)
    (x : Fin n → ℝ) (hx_nn : ∀ i : Fin n, 0 ≤ x i) (hx_sum : ∑ i : Fin n, x i = 1) :
    ∃ i : Fin n, x i + 3 * (∑ j ∈ D.outNbrs i, x j) ≤ 1 := by
  obtain ⟨y, hy_nn, hy_sum, hy_le⟩ := hdual
  obtain ⟨i, _, hi⟩ := qfree3_mavg3_dual_implies_y_row_le_one D hfree y hy_nn hy_sum hy_le x hx_nn hx_sum
  exact ⟨i, hi⟩

/-- Primal `M_avg^(3)` hypothesis implies `∃ i, x_i + 3 x(O_i) ≤ 1` directly. -/
theorem qfree3_mavg3_primal_implies_row_le_one {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 3)
    (x : Fin n → ℝ) (hx_nn : ∀ i : Fin n, 0 ≤ x i) (hx_sum : ∑ i : Fin n, x i = 1)
    (hprimal : ∃ i : Fin n, (D.mAvg3Mat.mulVec x) i ≤ 0) :
    ∃ i : Fin n, x i + 3 * (∑ j ∈ D.outNbrs i, x j) ≤ 1 := by
  obtain ⟨i, hi⟩ := hprimal
  refine ⟨i, ?_⟩
  have h1 : x i + 3 * (∑ j ∈ D.outNbrs i, x j) - 1 = ∑ j : Fin n, (D.b3Mat i j - 1) * x j := by
    rw [← D.adjMat_mulVec_eq_sum_outNbrs x i]
    simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib, hx_sum]
    have : ∑ j : Fin n, D.b3Mat i j * x j = x i + 3 * ∑ j : Fin n, D.adjMat i j * x j := by
      simp only [OrientedDigraph.b3Mat, Matrix.add_apply, Matrix.one_apply,
        Matrix.smul_apply, smul_eq_mul, add_mul, ite_mul, one_mul, zero_mul,
        Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        mul_assoc, ← Finset.mul_sum]
    linarith
  have hle : ∑ j : Fin n, (D.b3Mat i j - 1) * x j ≤ (D.mAvg3Mat.mulVec x) i := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (qfree3_b3_sub_one_le_mavg3 D hfree i j) (hx_nn j)
  linarith

/-- **3-Line `q = 3` `M_avg^(3)` Bridge to Weighted `CH(3)` (oriented digraphs):**
    If every `QFree(3)` digraph satisfies the primal (or dual) `M_avg^(3) ≤ 0` inequality,
    then NO weighted `CH(3)` counterexample (`WeightedCH3CE` or `WeightedAllQCHCE 3`) exists. -/
theorem qfree3_mavg3_le_zero_implies_weightedCH3
    (hmavg : ∀ (n : ℕ), 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 3 →
      ∀ (x : Fin n → ℝ), (∀ i : Fin n, 0 ≤ x i) → (∑ i : Fin n, x i = 1) →
        ∃ i : Fin n, (D.mAvg3Mat.mulVec x) i ≤ 0)
    {n : ℕ} (D : OrientedDigraph n) (p : Fin n → ℝ) :
    ¬WeightedCH3CE n D p ∧ ¬WeightedAllQCHCE 3 n D p := by
  have hno_ce : ¬WeightedAllQCHCE 3 n D p := by
    rintro ⟨hn, hfree, hp_pos, hrow, hP_lt⟩
    set P : ℝ := ∑ k : Fin n, p k
    have hP_pos : 0 < P := Finset.sum_pos (fun k _ => hp_pos k) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    let x : Fin n → ℝ := fun i => p i / P
    have hx_nn : ∀ i : Fin n, 0 ≤ x i := fun i => div_nonneg (le_of_lt (hp_pos i)) (le_of_lt hP_pos)
    have hx_sum : ∑ i : Fin n, x i = 1 := by
      simp only [x, ← Finset.sum_div]; exact div_self (ne_of_gt hP_pos)
    obtain ⟨i, hi⟩ := qfree3_mavg3_primal_implies_row_le_one D hfree x hx_nn hx_sum
      (hmavg n hn D hfree x hx_nn hx_sum)
    simp only [x, ← Finset.sum_div] at hi
    have hmul := mul_le_mul_of_nonneg_right hi (le_of_lt hP_pos)
    have hne : P ≠ 0 := ne_of_gt hP_pos
    field_simp [hne] at hmul
    have hr := hrow i
    push_cast at hr
    linarith
  refine ⟨?_, hno_ce⟩
  rintro ⟨hn, hnt, hp_pos, hrow, hP_lt⟩
  exact hno_ce ⟨hn, (not_hasDirectedCycleLe3_iff_not_hasDirectedTriangle D).mpr hnt,
    hp_pos, by simpa using hrow, hP_lt⟩

/-- **3-Line `q = 3` `M_avg^(3)` Bridge to `LiteralCH3` (primal form).** -/
theorem qfree3_mavg3_le_zero_implies_literalCH3
    (hmavg : ∀ (n : ℕ), 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 3 →
      ∀ (x : Fin n → ℝ), (∀ i : Fin n, 0 ≤ x i) → (∑ i : Fin n, x i = 1) →
        ∃ i : Fin n, (D.mAvg3Mat.mulVec x) i ≤ 0) :
    LiteralCH3 := by
  intro n hn D hdeg
  by_contra hnt
  have hfree : ¬D.hasDirectedCycleLe 3 :=
    (not_hasDirectedCycleLe3_iff_not_hasDirectedTriangle D).mpr hnt
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let x : Fin n → ℝ := fun _ => (1 : ℝ) / n
  have hx_nn : ∀ i : Fin n, 0 ≤ x i := fun _ => div_nonneg zero_le_one (le_of_lt hnR)
  have hx_sum : ∑ i : Fin n, x i = 1 := by
    simp [x, Finset.sum_const, nsmul_eq_mul, ne_of_gt hnR]
  obtain ⟨i, hi⟩ := qfree3_mavg3_primal_implies_row_le_one D hfree x hx_nn hx_sum
    (hmavg n hn D hfree x hx_nn hx_sum)
  simp only [x, Finset.sum_const, nsmul_eq_mul] at hi
  have hmul := mul_le_mul_of_nonneg_right hi (le_of_lt hnR)
  have hne : (n : ℝ) ≠ 0 := ne_of_gt hnR
  field_simp [hne] at hmul
  have hd : (n : ℝ) ≤ 3 * ((D.outNbrs i).card : ℝ) := by exact_mod_cast hdeg i
  linarith

/-- **3-Line `q = 3` `M_avg^(3)` Bridge to `LiteralCH3` (dual form).** -/
theorem qfree3_mavg3_dual_le_zero_implies_literalCH3
    (hmavg : ∀ (n : ℕ), 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 3 →
      ∃ y : Fin n → ℝ, (∀ i : Fin n, 0 ≤ y i) ∧ (∑ i : Fin n, y i = 1) ∧
        ∀ j : Fin n, (D.mAvg3Mat.vecMul y) j ≤ 0) :
    LiteralCH3 := by
  intro n hn D hdeg
  by_contra hnt
  have hfree : ¬D.hasDirectedCycleLe 3 :=
    (not_hasDirectedCycleLe3_iff_not_hasDirectedTriangle D).mpr hnt
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let x : Fin n → ℝ := fun _ => (1 : ℝ) / n
  have hx_nn : ∀ i : Fin n, 0 ≤ x i := fun _ => div_nonneg zero_le_one (le_of_lt hnR)
  have hx_sum : ∑ i : Fin n, x i = 1 := by
    simp [x, Finset.sum_const, nsmul_eq_mul, ne_of_gt hnR]
  obtain ⟨i, hi⟩ := qfree3_mavg3_dual_implies_row_le_one D hfree (hmavg n hn D hfree) x hx_nn hx_sum
  simp only [x, Finset.sum_const, nsmul_eq_mul] at hi
  have hmul := mul_le_mul_of_nonneg_right hi (le_of_lt hnR)
  have hne : (n : ℝ) ≠ 0 := ne_of_gt hnR
  field_simp [hne] at hmul
  have hd : (n : ℝ) ≤ 3 * ((D.outNbrs i).card : ℝ) := by exact_mod_cast hdeg i
  linarith

end DATG.Capstone
