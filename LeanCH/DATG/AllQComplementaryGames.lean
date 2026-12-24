/-
  LeanCH/DATG/AllQComplementaryGames.lean
  Stage `§5.17` Pure-`CH`-Closure Modular Leaf Module #2 (`Shot #3`, `neon_ch_closure_allq_gbar`):
  - **Part 1 — Canonical Complementary-Ball Games & Master Unrestricted All-`q` `CH(q)` Bridge:**
    `splitGameMat` (`G_{a,b} = q A - H_a - H_bᵀ`), `compBallMat` (`M_comp^{(q,r)}`),
    `gBarMat` (`Gbar_q = M_comp^{(q, ⌊q/2⌋)}`), exact identities
    (`gBarMat_3_eq_mAvg3`, `gBarMat_4_eq_two_e1`, `gBarMat_even_eq`,
     `gBarMat_2m_eq_oai_add_pb`, `compBallMat_eq_half_gBar_add`),
    `qfree_splitGame_ge_bq_sub_one`, `qfree_compBall_ge_bq_sub_one`,
    `compBall_le_zero_implies_weightedAllQCH`, `compBall_le_zero_implies_literalAllQCH`,
    `gBar_le_zero_implies_literalAllQCH`, and the **Half-Girth Bridge (`AG-C1`)**:
    `half_girth_gBar_2m_ge`, `half_girth_gBar_2m_implies_weightedCH_m`,
    `half_girth_gBar_2m_implies_literalCH_m_and_2m`.
  - **Part 2 — `(q - 1)^2` Clipping Sufficiency (`AG-2a`) & 6-Line All-`q` Weighted Poset Clipping (`AG-2b`):**
    `clipping_sq_implies_compBall_le_zero`, `clipping_sq_implies_compBall_nonpos_of_ge2`,
    and `allQ_weighted_poset_clipping` (for ALL real `s ≥ 1` and ALL weighted posets via
    `weighted_linial_shoshani_poset_cut`).
  - **Part 3 — Arbitrary-Subset Deletion & Half-Radius `(q - r)`-Shortcut-Free Closure (`AG-4A`):**
    `compBall_arbitrary_subset_deletion` (`L_F ≤ q 1_F`),
    `IsShortcutFreeUpTo`, `shortcutFree_compBall_nonpos`, and
    `half_radius_shortcutFree_gBar_nonpos`.
  - **Part 4 — Self-Contained Kneser's Theorem & 6-Line All-`q` Abelian Cayley Closure (`AG-4B`):**
    `addStab`, `kneser_add` (full 2-fold Kneser theorem via our elementary `d12` complement lemma),
    `kneser_iterSumset_insert_zero` (5-line `t`-fold Kneser lift),
    `abelian_cayley_ball_ge_td` (`|B_t^+(0)| ≥ t |S|` for ALL `1 ≤ t ≤ q`, incl. half-girth `t = q`!),
    `abelian_cayley_compBall_nonpos`, `abelian_cayley_gBar_nonpos`,
    `abelian_cayley_splitGame_nonpos`, `abelian_cayley_half_girth_gBar_2m_nonpos`,
    `abelian_cayley_oai_pb_nonpos`, and `hamidoune_abelian_cayley_CH`.
  - **Part 5 — Dyadic-Sum VT Closure (`AG-4C`), Unweighted `Δ⁺ ≤ 2` All-`q` Closure (`AG-4D`),
    & `lexSub` Product-Dual Closure (`AG-4E`):**
    `dyadic_sum_vt_compBall_nonpos`, `dyadic_pow_vt_gBar_nonpos`, `vt_qfree6_compBall_6_2_nonpos`,
    `sc_minOutDeg1_gBar_nonpos`, `maxDegOut2_unweighted_gBar_nonpos`,
    `lexSub_cumBall_eq`, and `lexSub_compBall_dual_closure`.

  Part of the modularized `DATG.Capstone` theorem catalog.
-/
import LeanCH.DATG.MEQC2AndLinialShoshani
import LeanCH.DATG.AutoReversalL02

open scoped BigOperators Classical
open Finset

namespace DATG.Capstone

/-! ==========================================================================
    §5.17B. All-`q` Complementary-Ball Games `Gbar_q` & `M_comp^{(q,r)}`
    ========================================================================== -/

/-! ### Part 1 — Canonical Definitions & Master Unrestricted All-`q` `CH(q)` Bridge -/

/-- Asymmetric complementary-ball split game matrix `G_{a,b}(D) = q A - H_a - H_bᵀ`. -/
noncomputable def splitGameMat {n : ℕ} (D : OrientedDigraph n) (q a b : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (q : ℝ) • D.adjMat - kBallMat a D - (kBallMat b D).transpose

/-- Symmetric complementary-ball game matrix
    `M_comp^{(q,r)}(D) = (1/2) (G_{r, q-r}(D) + G_{q-r, r}(D))`. -/
noncomputable def compBallMat {n : ℕ} (D : OrientedDigraph n) (q r : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (splitGameMat D q r (q - r) + splitGameMat D q (q - r) r)

/-- Convergent pure-skew unrestricted `CH(q)` matrix game
    `Gbar_q(D) := M_comp^{(q, ⌊q/2⌋)}(D)`. -/
noncomputable def gBarMat {n : ℕ} (D : OrientedDigraph n) (q : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  compBallMat D q (q / 2)

lemma splitGameMat_apply {n : ℕ} (D : OrientedDigraph n) (q a b : ℕ) (i j : Fin n) :
    splitGameMat D q a b i j =
      (q : ℝ) * D.adjMat i j - kBallMat a D i j - kBallMat b D j i := by
  simp [splitGameMat, Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply]

lemma compBallMat_apply {n : ℕ} (D : OrientedDigraph n) (q r : ℕ) (i j : Fin n) :
    compBallMat D q r i j =
      (q : ℝ) * D.adjMat i j -
        (1 / 2 : ℝ) * (kBallMat r D i j + kBallMat r D j i +
          kBallMat (q - r) D i j + kBallMat (q - r) D j i) := by
  simp only [compBallMat, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, splitGameMat_apply]
  ring

lemma gBarMat_even_eq {n : ℕ} (D : OrientedDigraph n) (m : ℕ) :
    gBarMat D (2 * m) = (2 * m : ℝ) • D.adjMat - kBallMat m D - (kBallMat m D).transpose := by
  ext i j
  rw [gBarMat, compBallMat_apply]
  have h1 : 2 * m / 2 = m := by omega
  have h2 : 2 * m - m = m := by omega
  rw [h1, h2]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]
  push_cast; ring

lemma gBarMat_3_eq_mAvg3 {n : ℕ} (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe 3) :
    gBarMat D 3 = D.mAvg3Mat := by
  ext i j
  rw [gBarMat, compBallMat_apply]
  have h1 : (3 : ℕ) / 2 = 1 := by omega
  have h2 : (3 : ℕ) - 1 = 2 := by omega
  rw [h1, h2]
  have hk1 : ∀ u v : Fin n, kBallMat 1 D u v = D.adjMat u v := fun u v => by
    simp only [kBallMat, OrientedDigraph.adjMat, Matrix.of_apply]
    have hiff : D.cumBall 1 u v = true ↔ D.adj u v = true := by
      rw [D.cumBall_eq_true_iff]
      constructor
      · rintro ⟨t, ht1, ht2, hw⟩
        have ht : t = 1 := by omega
        subst ht; rcases hw with ⟨z, huz, hzv⟩
        change z = v at hzv; subst hzv; exact huz
      · intro h; exact ⟨1, le_rfl, le_rfl, v, h, rfl⟩
    by_cases ha : D.adj u v = true
    · simp [ha, hiff.mpr ha]
    · simp [ha, show D.cumBall 1 u v ≠ true from fun h => ha (hiff.mp h)]
  have hk2 : ∀ u v : Fin n, kBallMat 2 D u v = D.twoBallMat u v := fun u v => by
    simp [kBallMat, OrientedDigraph.twoBallMat]
  rw [hk1 i j, hk1 j i, hk2 i j, hk2 j i, D.mAvg3Mat_apply,
    D.twoBallMat_eq_adjMat_add_twoStepGapMat hfree i j,
    D.twoBallMat_eq_adjMat_add_twoStepGapMat hfree j i]
  push_cast; ring

lemma gBarMat_4_eq_two_e1 {n : ℕ} (D : OrientedDigraph n) :
    gBarMat D 4 = (2 : ℝ) • D.eLambdaMat 1 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, gBarMat_even_eq]
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, OrientedDigraph.eLambdaMat]
  have hk2 : ∀ u v : Fin n, kBallMat 2 D u v = D.twoBallMat u v := fun u v => by
    simp [kBallMat, OrientedDigraph.twoBallMat]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
    smul_eq_mul, hk2, OrientedDigraph.symCoreMat]
  push_cast; ring

lemma gBarMat_2m_eq_oai_add_pb {n : ℕ} (D : OrientedDigraph n) (m : ℕ) :
    gBarMat D (2 * m) = ((m : ℝ) • D.adjMat - kBallMat m D) + pbkMat m D := by
  rw [gBarMat_even_eq, pbkMat]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma compBallMat_eq_half_gBar_add {n : ℕ} (D : OrientedDigraph n) (q r : ℕ) (hr : r ≤ q) :
    compBallMat D q r =
      (1 / 2 : ℝ) • (gBarMat D (2 * r) + gBarMat D (2 * (q - r))) := by
  rw [gBarMat_even_eq, gBarMat_even_eq]
  ext i j
  rw [compBallMat_apply]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.transpose_apply,
    smul_eq_mul]
  have hq : (r : ℝ) + ((q - r : ℕ) : ℝ) = (q : ℝ) := by exact_mod_cast Nat.add_sub_cancel' hr
  rw [← hq]; ring

/-- Helper: on `QFree(q)` with `a + b ≤ q`, `H_a(i,j) + H_b(j,i) ≤ 1 - I_{ij}`. -/
private lemma qfree_kBall_disjoint {n q a b : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe q) (hab : a + b ≤ q) (i j : Fin n) :
    kBallMat a D i j + kBallMat b D j i ≤ if i = j then 0 else 1 := by
  simp only [kBallMat, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    have hna : D.cumBall a i i ≠ true := fun h => by
      obtain ⟨t, h1, h2, hw⟩ := (D.cumBall_eq_true_iff a i i).mp h
      exact hfree ⟨t, h1, by omega, i, hw⟩
    have hnb : D.cumBall b i i ≠ true := fun h => by
      obtain ⟨t, h1, h2, hw⟩ := (D.cumBall_eq_true_iff b i i).mp h
      exact hfree ⟨t, h1, by omega, i, hw⟩
    simp [hna, hnb]
  · simp only [hij, ↓reduceIte]
    by_cases ha : D.cumBall a i j = true
    · have hnb : D.cumBall b j i ≠ true := fun hb => by
        obtain ⟨t1, h1, h2, hw1⟩ := (D.cumBall_eq_true_iff a i j).mp ha
        obtain ⟨t2, h3, h4, hw2⟩ := (D.cumBall_eq_true_iff b j i).mp hb
        exact hfree ⟨t1 + t2, by omega, by omega, i, D.hasWalk_trans hw1 hw2⟩
      simp [ha, hnb]
    · by_cases hb : D.cumBall b j i = true <;> simp [ha, hb]

/-- On `QFree(q)` with `a ≥ 1, b ≥ 1, a + b ≤ q`, `G_{a,b} ≥ I + q A - J` entrywise. -/
theorem qfree_splitGame_ge_bq_sub_one {n q a b : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe q) (hab : a + b ≤ q) (i j : Fin n) :
    (if i = j then (1 : ℝ) else 0) + (q : ℝ) * D.adjMat i j - 1 ≤
      splitGameMat D q a b i j := by
  rw [splitGameMat_apply]
  have h := qfree_kBall_disjoint D hfree hab i j
  split_ifs at h ⊢ <;> linarith

/-- On `QFree(q)` with `r ≤ q`, `M_comp^{(q,r)} ≥ I + q A - J` entrywise. -/
theorem qfree_compBall_ge_bq_sub_one {n q r : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe q) (hr : r ≤ q) (i j : Fin n) :
    (if i = j then (1 : ℝ) else 0) + (q : ℝ) * D.adjMat i j - 1 ≤
      compBallMat D q r i j := by
  rw [compBallMat, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  have h1 := qfree_splitGame_ge_bq_sub_one D hfree (show r + (q - r) ≤ q by omega) i j
  have h2 := qfree_splitGame_ge_bq_sub_one D hfree (show (q - r) + r ≤ q by omega) i j
  linarith

/-- Helper: evaluate `(splitGameMat D q a b).mulVec x i`. -/
lemma splitGameMat_mulVec_apply {n : ℕ} (D : OrientedDigraph n) (q a b : ℕ)
    (x : Fin n → ℝ) (i : Fin n) :
    (splitGameMat D q a b).mulVec x i =
      (q : ℝ) * (∑ j ∈ D.outNbrs i, x j) -
        (∑ j ∈ D.kOutBall a i, x j) - (∑ j ∈ D.kInBall b i, x j) := by
  simp only [Matrix.mulVec, dotProduct, splitGameMat_apply, sub_mul, Finset.sum_sub_distrib,
    mul_assoc, ← Finset.mul_sum]
  rw [D.adjMat_mulVec_eq_sum_outNbrs x i]
  have hO : ∑ j, kBallMat a D i j * x j = ∑ j ∈ D.kOutBall a i, x j := by
    simp only [kBallMat, Matrix.of_apply, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    rfl
  have hI : ∑ j, kBallMat b D j i * x j = ∑ j ∈ D.kInBall b i, x j := by
    simp only [kBallMat, Matrix.of_apply, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    rfl
  rw [hO, hI]

/-- Helper: evaluate `(compBallMat D q r).mulVec x i`. -/
lemma compBallMat_mulVec_apply {n : ℕ} (D : OrientedDigraph n) (q r : ℕ)
    (x : Fin n → ℝ) (i : Fin n) :
    (compBallMat D q r).mulVec x i =
      (q : ℝ) * (∑ j ∈ D.outNbrs i, x j) -
        (1 / 2 : ℝ) * ((∑ j ∈ D.kOutBall r i, x j) + (∑ j ∈ D.kInBall r i, x j) +
          (∑ j ∈ D.kOutBall (q - r) i, x j) + (∑ j ∈ D.kInBall (q - r) i, x j)) := by
  have h1 := splitGameMat_mulVec_apply D q r (q - r) x i
  have h2 := splitGameMat_mulVec_apply D q (q - r) r x i
  have heq : (compBallMat D q r).mulVec x i =
      (1 / 2 : ℝ) * ((splitGameMat D q r (q - r)).mulVec x i +
        (splitGameMat D q (q - r) r).mulVec x i) := by
    simp only [compBallMat, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.add_apply,
      smul_eq_mul, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  rw [heq, h1, h2]; ring

/-- Dual nonpositivity of `M_comp^{(q,r)}` on `QFree(q)` implies weighted `CH(q)` for all `x ∈ Δ_n`. -/
theorem compBall_le_zero_implies_weightedAllQCH {n q r : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe q) (hr : r ≤ q)
    (hdual : ∃ y : Fin n → ℝ, (∀ i, 0 ≤ y i) ∧ (∑ i, y i = 1) ∧
      ∀ j, ((compBallMat D q r).transpose.mulVec y) j ≤ 0)
    (x : Fin n → ℝ) (hx_nn : ∀ i, 0 ≤ x i) (hx_sum : ∑ i, x i = 1) :
    ∃ i : Fin n, x i + (q : ℝ) * (∑ j ∈ D.outNbrs i, x j) ≤ 1 := by
  obtain ⟨y, hy_nn, hy_sum, hy_le⟩ := hdual
  have hsum_le : ∑ i : Fin n, y i * (x i + (q : ℝ) * (∑ j ∈ D.outNbrs i, x j) - 1) ≤ 0 := by
    calc ∑ i, y i * (x i + (q : ℝ) * (∑ j ∈ D.outNbrs i, x j) - 1)
        = ∑ i, ∑ j, y i * ((if i = j then (1 : ℝ) else 0) + (q : ℝ) * D.adjMat i j - 1) * x j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← D.adjMat_mulVec_eq_sum_outNbrs x i]
            have h1 : x i + (q : ℝ) * ∑ j, D.adjMat i j * x j - 1 =
                ∑ j, ((if i = j then (1 : ℝ) else 0) + (q : ℝ) * D.adjMat i j - 1) * x j := by
              simp_rw [sub_mul, add_mul, one_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
                Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
              simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hx_sum, one_mul]
            rw [h1, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ i, ∑ j, y i * compBallMat D q r i j * x j :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
              have hnn : 0 ≤ y i * x j := mul_nonneg (hy_nn i) (hx_nn j)
              nlinarith [qfree_compBall_ge_bq_sub_one D hfree hr i j]
      _ = ∑ j, ((compBallMat D q r).transpose.mulVec y) j * x j := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ 0 := Finset.sum_nonpos fun j _ =>
            mul_nonpos_of_nonpos_of_nonneg (hy_le j) (hx_nn j)
  by_contra hall; push Not at hall
  have hpos : 0 < ∑ i : Fin n, y i * (x i + (q : ℝ) * (∑ j ∈ D.outNbrs i, x j) - 1) := by
    have ⟨i0, hi0⟩ : ∃ i0 : Fin n, 0 < y i0 := by
      by_contra h0; push Not at h0
      have : ∑ i, y i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (h0 i) (hy_nn i)
      linarith
    exact lt_of_lt_of_le (mul_pos hi0 (by linarith [hall i0]))
      (Finset.single_le_sum (f := fun i => y i * (x i + (q : ℝ) * (∑ j ∈ D.outNbrs i, x j) - 1))
        (fun i _ => mul_nonneg (hy_nn i) (by linarith [hall i])) (Finset.mem_univ i0))
  linarith

/-- Master unrestricted all-`q` `CH(q)` bridge from `M_comp^{(q,r)}`: if every `QFree(q)` digraph
    has a nonnegative dual `y ∈ Δ_n` with `yᵀ M_comp^{(q,r)} ≤ 0`, then `LiteralAllQCH q` holds. -/
theorem compBall_le_zero_implies_literalAllQCH {q r : ℕ} (hr : r ≤ q)
    (hgame : ∀ (n : ℕ), 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe q →
      ∃ y : Fin n → ℝ, (∀ i, 0 ≤ y i) ∧ (∑ i, y i = 1) ∧
        ∀ j, ((compBallMat D q r).transpose.mulVec y) j ≤ 0) :
    LiteralAllQCH q := by
  intro n hn D hdeg
  by_contra hfree
  have h := compBall_le_zero_implies_weightedAllQCH D hfree hr (hgame n hn D hfree)
    (fun _ => (1 : ℝ) / (n : ℝ)) (fun _ => by positivity)
    (by simp [Finset.sum_const, hn.ne'])
  obtain ⟨i, hi⟩ := h
  have hR : ((q : ℝ) * ((D.outNbrs i).card : ℝ)) ≤ (n : ℝ) - 1 := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hmul : (n : ℝ) * (1 / (n : ℝ) + (q : ℝ) * (∑ _j ∈ D.outNbrs i, (1 : ℝ) / (n : ℝ))) ≤ n := by
      have := mul_le_mul_of_nonneg_left hi (le_of_lt hn_pos); rwa [mul_one] at this
    simp only [Finset.sum_const, nsmul_eq_mul] at hmul
    field_simp [hn_pos.ne'] at hmul
    linarith
  have hN : q * (D.outNbrs i).card + 1 ≤ n := by
    have : ((q * (D.outNbrs i).card + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hd : q * (D.outNbrs i).card ≥ n := hdeg i
  omega

/-- Master unrestricted all-`q` `CH(q)` bridge from `Gbar_q = M_comp^{(q, ⌊q/2⌋)}`. -/
theorem gBar_le_zero_implies_literalAllQCH {q : ℕ}
    (hgame : ∀ (n : ℕ), 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe q →
      ∃ y : Fin n → ℝ, (∀ i, 0 ≤ y i) ∧ (∑ i, y i = 1) ∧
        ∀ j, ((gBarMat D q).transpose.mulVec y) j ≤ 0) :
    LiteralAllQCH q :=
  compBall_le_zero_implies_literalAllQCH (Nat.div_le_self q 2) hgame

/-- **Half-Girth Bridge (`AG-C1`):** On `QFree(m)`, `Gbar_{2m} = 2m A - H_m - H_mᵀ ≥ 2(I + m A - J)`
    entrywise! -/
theorem half_girth_gBar_2m_ge {n m : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe m) (i j : Fin n) :
    2 * ((if i = j then (1 : ℝ) else 0) + (m : ℝ) * D.adjMat i j - 1) ≤
      gBarMat D (2 * m) i j := by
  rw [gBarMat_even_eq, Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.transpose_apply, smul_eq_mul]
  have h1 : kBallMat m D i j ≤ if i = j then 0 else 1 := by
    have h := qfree_kBall_disjoint D hfree (a := m) (b := 0) (by omega) i j
    have hk0 : 0 ≤ kBallMat 0 D j i := by simp only [kBallMat, Matrix.of_apply]; split_ifs <;> norm_num
    linarith
  have h2 : kBallMat m D j i ≤ if i = j then 0 else 1 := by
    have h := qfree_kBall_disjoint D hfree (a := 0) (b := m) (by omega) i j
    have hk0 : 0 ≤ kBallMat 0 D i j := by simp only [kBallMat, Matrix.of_apply]; split_ifs <;> norm_num
    linarith
  split_ifs at h1 h2 ⊢ <;> linarith

/-- Dual nonpositivity of `Gbar_{2m}` on `QFree(m)` implies weighted `CH(m)` for all `x ∈ Δ_n`. -/
theorem half_girth_gBar_2m_implies_weightedCH_m {n m : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe m)
    (hdual : ∃ y : Fin n → ℝ, (∀ i, 0 ≤ y i) ∧ (∑ i, y i = 1) ∧
      ∀ j, ((gBarMat D (2 * m)).transpose.mulVec y) j ≤ 0)
    (x : Fin n → ℝ) (hx_nn : ∀ i, 0 ≤ x i) (hx_sum : ∑ i, x i = 1) :
    ∃ i : Fin n, x i + (m : ℝ) * (∑ j ∈ D.outNbrs i, x j) ≤ 1 := by
  obtain ⟨y, hy_nn, hy_sum, hy_le⟩ := hdual
  have hsum_le : ∑ i : Fin n, y i * (x i + (m : ℝ) * (∑ j ∈ D.outNbrs i, x j) - 1) ≤ 0 := by
    have h2 : 2 * ∑ i : Fin n, y i * (x i + (m : ℝ) * (∑ j ∈ D.outNbrs i, x j) - 1) ≤ 0 := by
      calc 2 * ∑ i, y i * (x i + (m : ℝ) * (∑ j ∈ D.outNbrs i, x j) - 1)
          = ∑ i, ∑ j, y i * (2 * ((if i = j then (1 : ℝ) else 0) + (m : ℝ) * D.adjMat i j - 1)) * x j := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
              rw [← D.adjMat_mulVec_eq_sum_outNbrs x i]
              have h1 : x i + (m : ℝ) * ∑ j, D.adjMat i j * x j - 1 =
                  ∑ j, ((if i = j then (1 : ℝ) else 0) + (m : ℝ) * D.adjMat i j - 1) * x j := by
                simp_rw [sub_mul, add_mul, one_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
                  Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
                simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hx_sum, one_mul]
              rw [h1, Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        _ ≤ ∑ i, ∑ j, y i * gBarMat D (2 * m) i j * x j :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
                have hnn : 0 ≤ y i * x j := mul_nonneg (hy_nn i) (hx_nn j)
                nlinarith [half_girth_gBar_2m_ge D hfree i j]
        _ = ∑ j, ((gBarMat D (2 * m)).transpose.mulVec y) j * x j := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ => by ring
        _ ≤ 0 := Finset.sum_nonpos fun j _ =>
              mul_nonpos_of_nonpos_of_nonneg (hy_le j) (hx_nn j)
    linarith
  by_contra hall; push Not at hall
  have ⟨i0, hi0⟩ : ∃ i0 : Fin n, 0 < y i0 := by
    by_contra h0; push Not at h0
    have : ∑ i, y i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (h0 i) (hy_nn i)
    linarith
  have hpos : 0 < ∑ i : Fin n, y i * (x i + (m : ℝ) * (∑ j ∈ D.outNbrs i, x j) - 1) :=
    lt_of_lt_of_le (mul_pos hi0 (by linarith [hall i0]))
      (Finset.single_le_sum (f := fun i => y i * (x i + (m : ℝ) * (∑ j ∈ D.outNbrs i, x j) - 1))
        (fun i _ => mul_nonneg (hy_nn i) (by linarith [hall i])) (Finset.mem_univ i0))
  linarith

/-- Proving `v(Gbar_{2m}) ≤ 0` on half-girth `QFree(m)` simultaneously closes BOTH
    unrestricted `LiteralAllQCH m` AND unrestricted `LiteralAllQCH (2 * m)`! -/
theorem half_girth_gBar_2m_implies_literalCH_m_and_2m {m : ℕ}
    (hgame : ∀ (n : ℕ), 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe m →
      ∃ y : Fin n → ℝ, (∀ i, 0 ≤ y i) ∧ (∑ i, y i = 1) ∧
        ∀ j, ((gBarMat D (2 * m)).transpose.mulVec y) j ≤ 0) :
    LiteralAllQCH m ∧ LiteralAllQCH (2 * m) := by
  constructor
  · intro n hn D hdeg
    by_contra hfree
    obtain ⟨i, hi⟩ := half_girth_gBar_2m_implies_weightedCH_m D hfree (hgame n hn D hfree)
      (fun _ => (1 : ℝ) / (n : ℝ)) (fun _ => by positivity)
      (by simp [Finset.sum_const, hn.ne'])
    have hR : (m : ℝ) * ((D.outNbrs i).card : ℝ) ≤ (n : ℝ) - 1 := by
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have hmul : (n : ℝ) * (1 / (n : ℝ) + (m : ℝ) * (∑ _j ∈ D.outNbrs i, (1 : ℝ) / (n : ℝ))) ≤ n := by
        have := mul_le_mul_of_nonneg_left hi (le_of_lt hn_pos); rwa [mul_one] at this
      simp only [Finset.sum_const, nsmul_eq_mul] at hmul
      field_simp [hn_pos.ne'] at hmul; linarith
    have hN : m * (D.outNbrs i).card + 1 ≤ n := by
      have : ((m * (D.outNbrs i).card + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hd : m * (D.outNbrs i).card ≥ n := hdeg i
    omega
  · refine gBar_le_zero_implies_literalAllQCH fun n hn D hfree =>
      hgame n hn D (D.not_hasDirectedCycleLe_of_le (by omega) hfree)

/-! ### Part 2 — `(q - 1)^2` Clipping Sufficiency (`AG-2a`) & All-`q` Weighted Poset Clipping (`AG-2b`) -/

/-- **Theorem `AG-2a` (Sufficient `(q - 1)^2` Clipping Criterion):**
    For any matrix game `M` and `w ≥ 0` with `r = M *ᵥ w`,
    `∑ w_i r_i^+ ≤ (q - 1)^2 ∑ w_i r_i^-` yields the explicit nonnegative dual response
    `y_i = w_i * (1_{r_i > 0} + (q - 1)^2 * 1_{r_i ≤ 0})` certifying `yᵀ M w ≤ 0`. -/
theorem clipping_sq_implies_compBall_le_zero {n q r : ℕ} (D : OrientedDigraph n)
    (w : Fin n → ℝ) (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1)
    (hclip : ∑ i : Fin n, w i * max ((compBallMat D q r).mulVec w i) 0 ≤
      ((q : ℝ) - 1) ^ 2 * ∑ i : Fin n, w i * max (-(compBallMat D q r).mulVec w i) 0) :
    ∃ y : Fin n → ℝ, (∀ i, 0 ≤ y i) ∧ (∃ i, 0 < y i) ∧
      dotProduct y ((compBallMat D q r).mulVec w) ≤ 0 := by
  let rv : Fin n → ℝ := (compBallMat D q r).mulVec w
  by_cases hq1 : q = 1
  · subst hq1
    have hclip' : ∑ i : Fin n, w i * max (rv i) 0 ≤ 0 := by simpa [rv] using hclip
    refine ⟨w, hw_nn, ?_, ?_⟩
    · by_contra hall; push Not at hall
      have : ∑ i : Fin n, w i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (hall i) (hw_nn i)
      linarith
    · refine le_trans ?_ hclip'
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (hw_nn i)
  let y : Fin n → ℝ := fun i => w i * if 0 < rv i then 1 else ((q : ℝ) - 1) ^ 2
  refine ⟨y, fun i => mul_nonneg (hw_nn i) (by split_ifs <;> positivity), ?_, ?_⟩
  · by_contra hall; push Not at hall
    have hw0 : ∀ i, w i = 0 := fun i => by
      have hi := hall i
      by_cases hpos : 0 < rv i
      · have : w i ≤ 0 := by simpa [y, hpos] using hi
        linarith [hw_nn i]
      · have hsq_ne : ((q : ℝ) - 1) ^ 2 ≠ 0 := by
          intro h0; have : (q : ℝ) = 1 := by nlinarith
          exact hq1 (by exact_mod_cast this)
        have hsq_pos : 0 < ((q : ℝ) - 1) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hsq_ne)
        have : w i * ((q : ℝ) - 1) ^ 2 ≤ 0 := by simpa [y, hpos] using hi
        nlinarith [hw_nn i]
    have : ∑ i, w i = 0 := Finset.sum_eq_zero fun i _ => hw0 i
    linarith
  · have hpt : ∀ i, y i * rv i =
        w i * max (rv i) 0 - ((q : ℝ) - 1) ^ 2 * (w i * max (-rv i) 0) := fun i => by
      dsimp only [y]
      by_cases hpos : 0 < rv i
      · rw [ite_eq_left hpos, max_eq_left (le_of_lt hpos), max_eq_right (by linarith)]; ring
      · push Not at hpos
        rw [ite_eq_right (not_lt.mpr hpos), max_eq_right hpos, max_eq_left (by linarith)]; ring
    change ∑ i, y i * rv i ≤ 0
    simp_rw [hpt]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith

/-- Clean `(q - 1)^2` clipping sufficiency for `q ≥ 2` (handles `q = 1` edge case cleanly). -/
theorem clipping_sq_implies_compBall_nonpos_of_ge2 {n q r : ℕ} (hq : 2 ≤ q)
    (D : OrientedDigraph n) (w : Fin n → ℝ) (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1)
    (hclip : ∑ i : Fin n, w i * max ((compBallMat D q r).mulVec w i) 0 ≤
      ((q : ℝ) - 1) ^ 2 * ∑ i : Fin n, w i * max (-(compBallMat D q r).mulVec w i) 0) :
    ∃ y : Fin n → ℝ, (∀ i, 0 ≤ y i) ∧ (∑ i, y i = 1) ∧
      dotProduct y ((compBallMat D q r).mulVec w) ≤ 0 := by
  let rv : Fin n → ℝ := (compBallMat D q r).mulVec w
  let y0 : Fin n → ℝ := fun i => w i * if 0 < rv i then 1 else ((q : ℝ) - 1) ^ 2
  have hq1_pos : (0 : ℝ) < ((q : ℝ) - 1) ^ 2 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith
  have hsum_pos : 0 < ∑ i, y0 i := by
    have ⟨i0, hi0⟩ : ∃ i0, 0 < w i0 := by
      by_contra h0; push Not at h0
      have : ∑ i, w i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (h0 i) (hw_nn i)
      linarith
    have hy0_i0 : 0 < y0 i0 := mul_pos hi0 (by split_ifs <;> positivity)
    exact lt_of_lt_of_le hy0_i0 (Finset.single_le_sum (f := y0)
      (fun i _ => mul_nonneg (hw_nn i) (by split_ifs <;> positivity)) (Finset.mem_univ i0))
  let y : Fin n → ℝ := fun i => y0 i / ∑ j, y0 j
  refine ⟨y, fun i => div_nonneg (mul_nonneg (hw_nn i) (by split_ifs <;> positivity)) hsum_pos.le,
    by simp only [y, ← Finset.sum_div]; exact div_self hsum_pos.ne', ?_⟩
  have hdot : dotProduct y0 rv ≤ 0 := by
    have hpt : ∀ i, y0 i * rv i =
        w i * max (rv i) 0 - ((q : ℝ) - 1) ^ 2 * (w i * max (-rv i) 0) := fun i => by
      dsimp only [y0]
      by_cases hpos : 0 < rv i
      · rw [ite_eq_left hpos, max_eq_left (le_of_lt hpos), max_eq_right (by linarith)]; ring
      · push Not at hpos
        rw [ite_eq_right (not_lt.mpr hpos), max_eq_right hpos, max_eq_left (by linarith)]; ring
    change ∑ i, y0 i * rv i ≤ 0
    simp_rw [hpt]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith
  have : dotProduct y rv = dotProduct y0 rv / ∑ j, y0 j := by
    simp only [y, dotProduct, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [this]; exact div_nonpos_of_nonpos_of_nonneg hdot hsum_pos.le

/-- **Theorem `AG-2b` (6-Line All-`q` Weighted Poset Clipping Theorem):**
    For every finite poset (transitively closed oriented digraph) `P`, every real `s ≥ 1`,
    and every nonnegative weight vector `w : Fin n → ℝ`, letting `d_i = w(O_i)`, `l_i = w(I_i)`,
    and `r_i = s * d_i - l_i`,
    `∑ w_i r_i^+ ≤ s^2 ∑ w_i r_i^-` holds unconditionally! -/
theorem allQ_weighted_poset_clipping {n : ℕ} (P : OrientedDigraph n) (htr : P.IsTransitive)
    (s : ℝ) (hs : 1 ≤ s) (w : Fin n → ℝ) (hw_nn : ∀ i, 0 ≤ w i) :
    let d : Fin n → ℝ := fun i => ∑ j ∈ P.outNbrs i, w j
    let l : Fin n → ℝ := fun i => ∑ j ∈ P.inNbrs i, w j
    let r : Fin n → ℝ := fun i => s * d i - l i
    ∑ i : Fin n, w i * max (r i) 0 ≤ s ^ 2 * ∑ i : Fin n, w i * max (-r i) 0 := by
  intro d l r
  have hsum_d_eq_l : ∑ i : Fin n, w i * d i = ∑ i : Fin n, w i * l i := by
    calc ∑ i, w i * d i
        = ∑ i, ∑ j, if P.adj i j = true then w i * w j else 0 :=
            Finset.sum_congr rfl fun i _ => by
              simp only [d, OrientedDigraph.outNbrs, Finset.mul_sum, Finset.sum_filter]
              exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      _ = ∑ j, ∑ i, if P.adj i j = true then w i * w j else 0 := Finset.sum_comm
      _ = ∑ j, w j * l j :=
            Finset.sum_congr rfl fun j _ => by
              simp only [l, OrientedDigraph.inNbrs, Finset.mul_sum, Finset.sum_filter]
              exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
  by_cases hs1 : s = 1
  · subst hs1
    have hdiff : ∑ i : Fin n, w i * max (r i) 0 - ∑ i : Fin n, w i * max (-r i) 0 =
        ∑ i : Fin n, w i * r i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hr : 0 ≤ r i
      · rw [max_eq_left hr, max_eq_right (by linarith)]; ring
      · push Not at hr; rw [max_eq_right hr.le, max_eq_left (by linarith)]; ring
    have h0 : ∑ i : Fin n, w i * r i = 0 := by
      simp only [r, one_mul, mul_sub, Finset.sum_sub_distrib, hsum_d_eq_l, sub_self]
    simp only [one_pow, one_mul]; linarith
  have hs_gt : 1 < s := lt_of_le_of_ne hs (Ne.symm hs1)
  let Pp : Finset (Fin n) := Finset.univ.filter fun i => 0 < r i
  let Pm : Finset (Fin n) := Finset.univ.filter fun i => r i ≤ 0
  have hdisj : Disjoint Pp Pm := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith
  have hunion : Pp ∪ Pm = Finset.univ := by
    ext i; simp only [Pp, Pm, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact lt_or_ge 0 (r i)
  have hmono : ∀ u v : Fin n, P.adj u v = true → r v ≤ r u := fun u v huv => by
    have hO : P.outNbrs v ⊆ P.outNbrs u := fun z hz =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr u v z huv (Finset.mem_filter.mp hz).2⟩
    have hI : P.inNbrs u ⊆ P.inNbrs v := fun z hz =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr z u v (Finset.mem_filter.mp hz).2 huv⟩
    have hd : d v ≤ d u := Finset.sum_le_sum_of_subset_of_nonneg hO fun _ _ _ => hw_nn _
    have hl : l u ≤ l v := Finset.sum_le_sum_of_subset_of_nonneg hI fun _ _ _ => hw_nn _
    dsimp only [r]; nlinarith
  have he_mp : ∀ u ∈ Pm, ∀ v ∈ Pp, P.adj u v ≠ true := fun u hu v hv huv => by
    have h1 := (Finset.mem_filter.mp hu).2
    have h2 := (Finset.mem_filter.mp hv).2
    linarith [hmono u v huv]
  let e : Finset (Fin n) → Finset (Fin n) → ℝ := fun A B =>
    ∑ u ∈ A, ∑ v ∈ B, if P.adj u v = true then w u * w v else 0
  have he_sym : ∀ A B : Finset (Fin n),
      ∑ v ∈ B, w v * (∑ u ∈ A, if P.adj u v = true then w u else 0) = e A B := fun A B => by
    dsimp only [e]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
  have he_out : ∀ A B : Finset (Fin n),
      ∑ u ∈ A, w u * (∑ v ∈ B, if P.adj u v = true then w v else 0) = e A B := fun A B =>
    Finset.sum_congr rfl fun u _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
  have he_mp0 : e Pm Pp = 0 := Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => by
    simp [he_mp u hu v hv]
  have hsum_pp : ∑ i : Fin n, w i * max (r i) 0 = (s - 1) * e Pp Pp + s * e Pp Pm := by
    rw [← hunion, Finset.sum_union hdisj]
    have hPm0 : ∑ i ∈ Pm, w i * max (r i) 0 = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [max_eq_right (Finset.mem_filter.mp hi).2, mul_zero]
    rw [hPm0, add_zero]
    have hPp : ∑ i ∈ Pp, w i * max (r i) 0 = ∑ i ∈ Pp, w i * (s * d i - l i) :=
      Finset.sum_congr rfl fun i hi => by rw [max_eq_left (le_of_lt (Finset.mem_filter.mp hi).2)]
    rw [hPp]
    have hd_split : ∑ i ∈ Pp, w i * d i = e Pp Pp + e Pp Pm := by
      have : ∀ i, d i = (∑ j ∈ Pp, if P.adj i j = true then w j else 0) +
          (∑ j ∈ Pm, if P.adj i j = true then w j else 0) := fun i => by
        rw [← Finset.sum_union hdisj, hunion]; simp [d, OrientedDigraph.outNbrs, Finset.sum_filter]
      simp_rw [this, mul_add, Finset.sum_add_distrib, he_out]
    have hl_split : ∑ i ∈ Pp, w i * l i = e Pp Pp := by
      have : ∀ i, l i = (∑ j ∈ Pp, if P.adj j i = true then w j else 0) +
          (∑ j ∈ Pm, if P.adj j i = true then w j else 0) := fun i => by
        rw [← Finset.sum_union hdisj, hunion]; simp [l, OrientedDigraph.inNbrs, Finset.sum_filter]
      simp_rw [this, mul_add, Finset.sum_add_distrib, he_sym, he_mp0, add_zero]
    simp_rw [mul_sub, Finset.sum_sub_distrib, show ∀ i, w i * (s * d i) = s * (w i * d i) from fun i => by ring,
      ← Finset.mul_sum, hd_split, hl_split]
    ring
  have hsum_pm : ∑ i : Fin n, w i * max (-r i) 0 = e Pp Pm - (s - 1) * e Pm Pm := by
    rw [← hunion, Finset.sum_union hdisj]
    have hPp0 : ∑ i ∈ Pp, w i * max (-r i) 0 = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [max_eq_right (by linarith [(Finset.mem_filter.mp hi).2]), mul_zero]
    rw [hPp0, zero_add]
    have hPm : ∑ i ∈ Pm, w i * max (-r i) 0 = ∑ i ∈ Pm, w i * (l i - s * d i) :=
      Finset.sum_congr rfl fun i hi => by
        rw [max_eq_left (by linarith [(Finset.mem_filter.mp hi).2])]; ring
    rw [hPm]
    have hd_split : ∑ i ∈ Pm, w i * d i = e Pm Pm := by
      have : ∀ i, d i = (∑ j ∈ Pp, if P.adj i j = true then w j else 0) +
          (∑ j ∈ Pm, if P.adj i j = true then w j else 0) := fun i => by
        rw [← Finset.sum_union hdisj, hunion]; simp [d, OrientedDigraph.outNbrs, Finset.sum_filter]
      simp_rw [this, mul_add, Finset.sum_add_distrib, he_out, he_mp0, zero_add]
    have hl_split : ∑ i ∈ Pm, w i * l i = e Pp Pm + e Pm Pm := by
      have : ∀ i, l i = (∑ j ∈ Pp, if P.adj j i = true then w j else 0) +
          (∑ j ∈ Pm, if P.adj j i = true then w j else 0) := fun i => by
        rw [← Finset.sum_union hdisj, hunion]; simp [l, OrientedDigraph.inNbrs, Finset.sum_filter]
      simp_rw [this, mul_add, Finset.sum_add_distrib, he_sym]
    simp_rw [mul_sub, Finset.sum_sub_distrib, show ∀ i, w i * (s * d i) = s * (w i * d i) from fun i => by ring,
      ← Finset.mul_sum, hd_split, hl_split]
    ring
  -- Rescale weights: `w̃|_{P_+} = w`, `w̃|_{P_-} = s * w`!
  let wt : Fin n → ℝ := fun i => if 0 < r i then w i else s * w i
  have hwt_nn : ∀ i, 0 ≤ wt i := fun i => by
    dsimp only [wt]; split_ifs; exact hw_nn i; exact mul_nonneg (by linarith) (hw_nn i)
  let dt : Fin n → ℝ := fun i => ∑ j ∈ P.outNbrs i, wt j
  let lt_ : Fin n → ℝ := fun i => ∑ j ∈ P.inNbrs i, wt j
  have hwt_pos : ∀ x ∈ Pp, 0 < dt x - lt_ x := by
    intro x hx
    -- Pick a maximal element `u ∈ Pp` reachable from `x` (or `u = x`).
    let up : Finset (Fin n) := Pp.filter fun u => u = x ∨ P.adj x u = true
    have hup_ne : up.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hx, Or.inl rfl⟩⟩
    obtain ⟨u, hu_up, hu_max⟩ := up.exists_max_image (fun v => (P.outNbrs v).card) hup_ne
    -- Wait: take min `outNbrs` card!
    clear hu_max
    obtain ⟨u, hu_up, hu_min⟩ := up.exists_min_image (fun v => (P.outNbrs v).card) hup_ne
    have hu_Pp : u ∈ Pp := (Finset.mem_filter.mp hu_up).1
    have hno_out_Pp : ∀ v ∈ Pp, P.adj u v ≠ true := fun v hv huv => by
      have hv_up : v ∈ up := Finset.mem_filter.mpr ⟨hv, Or.inr <|
        match (Finset.mem_filter.mp hu_up).2 with
        | Or.inl h => h ▸ huv
        | Or.inr hxu => htr x u v hxu huv⟩
      have hsub : P.outNbrs v ⊂ P.outNbrs u := Finset.ssubset_iff_subset_ne.mpr
        ⟨fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr u v z huv (Finset.mem_filter.mp hz).2⟩,
         fun heq => by
           have : v ∈ P.outNbrs u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩
           rw [← heq] at this; exact absurd (Finset.mem_filter.mp this).2 (by simp [P.irrefl])⟩
      exact absurd (Finset.card_lt_card hsub) (not_lt.mpr (hu_min v hv_up))
    have hdu_eq : dt u = s * d u := by
      calc dt u = ∑ j ∈ P.outNbrs u, s * w j := Finset.sum_congr rfl fun j hj => by
                have hnot : ¬0 < r j := fun hpos =>
                  hno_out_Pp j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩) (Finset.mem_filter.mp hj).2
                simp [wt, hnot]
        _ = s * d u := (Finset.mul_sum _ _ _).symm
    have hlu_eq : lt_ u = l u := Finset.sum_congr rfl fun j hj => by
      have hpos : 0 < r j := by
        have := hmono j u (Finset.mem_filter.mp hj).2
        linarith [(Finset.mem_filter.mp hu_Pp).2]
      simp [wt, hpos]
    have hu_gt : 0 < dt u - lt_ u := by
      rw [hdu_eq, hlu_eq]; exact (Finset.mem_filter.mp hu_Pp).2
    rcases (Finset.mem_filter.mp hu_up).2 with rfl | hxu
    · exact hu_gt
    · have hO : P.outNbrs u ⊆ P.outNbrs x := fun z hz =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr x u z hxu (Finset.mem_filter.mp hz).2⟩
      have hI : P.inNbrs x ⊆ P.inNbrs u := fun z hz =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr z x u (Finset.mem_filter.mp hz).2 hxu⟩
      have h1 : dt u ≤ dt x := Finset.sum_le_sum_of_subset_of_nonneg hO fun _ _ _ => hwt_nn _
      have h2 : lt_ x ≤ lt_ u := Finset.sum_le_sum_of_subset_of_nonneg hI fun _ _ _ => hwt_nn _
      linarith
  have hwt_neg : ∀ y ∈ Pm, dt y - lt_ y ≤ 0 := by
    intro y hy
    let dn : Finset (Fin n) := Pm.filter fun v => v = y ∨ P.adj v y = true
    have hdn_ne : dn.Nonempty := ⟨y, Finset.mem_filter.mpr ⟨hy, Or.inl rfl⟩⟩
    obtain ⟨v, hv_dn, hv_min⟩ := dn.exists_min_image (fun u => (P.inNbrs u).card) hdn_ne
    have hv_Pm : v ∈ Pm := (Finset.mem_filter.mp hv_dn).1
    have hno_in_Pm : ∀ u ∈ Pm, P.adj u v ≠ true := fun u hu huv => by
      have hu_dn : u ∈ dn := Finset.mem_filter.mpr ⟨hu, Or.inr <|
        match (Finset.mem_filter.mp hv_dn).2 with
        | Or.inl h => h ▸ huv
        | Or.inr hvy => htr u v y huv hvy⟩
      have hsub : P.inNbrs u ⊂ P.inNbrs v := Finset.ssubset_iff_subset_ne.mpr
        ⟨fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr z u v (Finset.mem_filter.mp hz).2 huv⟩,
         fun heq => by
           have : u ∈ P.inNbrs v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩
           rw [← heq] at this; exact absurd (Finset.mem_filter.mp this).2 (by simp [P.irrefl])⟩
      exact absurd (Finset.card_lt_card hsub) (not_lt.mpr (hv_min u hu_dn))
    have hdv_eq : dt v = s * d v := by
      calc dt v = ∑ j ∈ P.outNbrs v, s * w j := Finset.sum_congr rfl fun j hj => by
                have hnot : ¬0 < r j := by
                  have := hmono v j (Finset.mem_filter.mp hj).2
                  linarith [(Finset.mem_filter.mp hv_Pm).2]
                simp [wt, hnot]
        _ = s * d v := (Finset.mul_sum _ _ _).symm
    have hlv_eq : lt_ v = l v := Finset.sum_congr rfl fun j hj => by
      have hpos : 0 < r j := by
        by_contra hnot; push Not at hnot
        exact hno_in_Pm j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩) (Finset.mem_filter.mp hj).2
      simp [wt, hpos]
    have hv_le : dt v - lt_ v ≤ 0 := by
      rw [hdv_eq, hlv_eq]; exact (Finset.mem_filter.mp hv_Pm).2
    rcases (Finset.mem_filter.mp hv_dn).2 with rfl | hvy
    · exact hv_le
    · have hO : P.outNbrs y ⊆ P.outNbrs v := fun z hz =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr v y z hvy (Finset.mem_filter.mp hz).2⟩
      have hI : P.inNbrs v ⊆ P.inNbrs y := fun z hz =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr z v y (Finset.mem_filter.mp hz).2 hvy⟩
      have h1 : dt y ≤ dt v := Finset.sum_le_sum_of_subset_of_nonneg hO fun _ _ _ => hwt_nn _
      have h2 : lt_ v ≤ lt_ y := Finset.sum_le_sum_of_subset_of_nonneg hI fun _ _ _ => hwt_nn _
      linarith
  -- Invoke Weighted Linial–Shoshani on `(P, wt)`!
  have hls := weighted_linial_shoshani_poset_cut P htr wt hwt_nn
  have hmin_eq : ∑ i : Fin n, wt i * min (dt i) (lt_ i) =
      (∑ i ∈ Pp, wt i * lt_ i) + (∑ i ∈ Pm, wt i * dt i) := by
    rw [← hunion, Finset.sum_union hdisj]
    congr 1
    · exact Finset.sum_congr rfl fun i hi => by rw [min_eq_right (by linarith [hwt_pos i hi])]
    · exact Finset.sum_congr rfl fun i hi => by rw [min_eq_left (by linarith [hwt_neg i hi])]
  have hpp_lt : ∑ i ∈ Pp, wt i * lt_ i = e Pp Pp := by
    calc ∑ i ∈ Pp, wt i * lt_ i
        = ∑ i ∈ Pp, w i * (∑ j ∈ Pp, if P.adj j i = true then w j else 0) :=
            Finset.sum_congr rfl fun i hi => by
              have hpos := (Finset.mem_filter.mp hi).2
              simp only [wt, hpos, ↓reduceIte, lt_, OrientedDigraph.inNbrs, Finset.sum_filter]
              congr 1
              rw [← hunion, Finset.sum_union hdisj]
              have h0 : ∑ j ∈ Pm, (if P.adj j i = true then wt j else 0) = 0 :=
                Finset.sum_eq_zero fun j hj => by simp [he_mp j hj i hi]
              rw [h0, add_zero]
              exact Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_filter.mp hj).2]
      _ = e Pp Pp := he_sym Pp Pp
  have hpm_dt : ∑ i ∈ Pm, wt i * dt i = s ^ 2 * e Pm Pm := by
    calc ∑ i ∈ Pm, wt i * dt i
        = s ^ 2 * ∑ i ∈ Pm, w i * (∑ j ∈ Pm, if P.adj i j = true then w j else 0) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi => ?_
            have hneg := not_lt.mpr (Finset.mem_filter.mp hi).2
            simp only [wt, hneg, ↓reduceIte, dt, OrientedDigraph.outNbrs, Finset.sum_filter]
            rw [← hunion, Finset.sum_union hdisj]
            have h0 : ∑ j ∈ Pp, (if P.adj i j = true then wt j else 0) = 0 :=
              Finset.sum_eq_zero fun j hj => by simp [he_mp i hi j hj]
            rw [h0, zero_add]
            have : ∑ j ∈ Pm, (if P.adj i j = true then wt j else 0) =
                s * ∑ j ∈ Pm, if P.adj i j = true then w j else 0 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
              simp [wt, not_lt.mpr (Finset.mem_filter.mp hj).2]
            rw [this]; ring
      _ = s ^ 2 * e Pm Pm := by rw [he_out Pm Pm]
  have hetot : ∑ i : Fin n, ∑ j : Fin n, wt i * P.adjMat i j * wt j =
      e Pp Pp + s * e Pp Pm + s ^ 2 * e Pm Pm := by
    have hsplit_e : ∑ i : Fin n, ∑ j : Fin n, wt i * P.adjMat i j * wt j =
        (∑ i ∈ Pp, ∑ j ∈ Pp, wt i * P.adjMat i j * wt j) +
        (∑ i ∈ Pp, ∑ j ∈ Pm, wt i * P.adjMat i j * wt j) +
        (∑ i ∈ Pm, ∑ j ∈ Pp, wt i * P.adjMat i j * wt j) +
        (∑ i ∈ Pm, ∑ j ∈ Pm, wt i * P.adjMat i j * wt j) := by
      rw [← hunion, Finset.sum_union hdisj]
      simp_rw [Finset.sum_union hdisj, Finset.sum_add_distrib]
      ring
    rw [hsplit_e]
    have hPP : ∑ i ∈ Pp, ∑ j ∈ Pp, wt i * P.adjMat i j * wt j = e Pp Pp :=
      Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by
        simp [wt, (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2, OrientedDigraph.adjMat]
    have hPM : ∑ i ∈ Pp, ∑ j ∈ Pm, wt i * P.adjMat i j * wt j = s * e Pp Pm := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
      simp [wt, (Finset.mem_filter.mp hi).2, not_lt.mpr (Finset.mem_filter.mp hj).2,
        OrientedDigraph.adjMat]; split_ifs <;> ring
    have hMP : ∑ i ∈ Pm, ∑ j ∈ Pp, wt i * P.adjMat i j * wt j = 0 :=
      Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => by
        simp [OrientedDigraph.adjMat, he_mp i hi j hj]
    have hMM : ∑ i ∈ Pm, ∑ j ∈ Pm, wt i * P.adjMat i j * wt j = s ^ 2 * e Pm Pm := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
      simp [wt, not_lt.mpr (Finset.mem_filter.mp hi).2, not_lt.mpr (Finset.mem_filter.mp hj).2,
        OrientedDigraph.adjMat]; split_ifs <;> ring
    rw [hPP, hPM, hMP, hMM]; ring
  rw [hmin_eq, hpp_lt, hpm_dt, hetot] at hls
  rw [hsum_pp, hsum_pm]
  nlinarith

/-! ### Part 3 — Arbitrary-Subset Deletion & Half-Radius Shortcut-Free Closure (`AG-4A`) -/

/-- **Arbitrary-Subset Deletion Law (`AG-4A(2)`):**
    Deleting ANY subset of arcs `F` from `D` produces a spanning subdigraph `D'` with
    `M_comp^{(q,r)}(D) - M_comp^{(q,r)}(D') ≤ q · 1_F` entrywise! -/
theorem compBall_arbitrary_subset_deletion {n q r : ℕ} (D D' : OrientedDigraph n)
    (hsub : ∀ i j : Fin n, D'.adj i j = true → D.adj i j = true) (i j : Fin n) :
    compBallMat D q r i j - compBallMat D' q r i j ≤
      (q : ℝ) * (D.adjMat i j - D'.adjMat i j) := by
  have hwalk_mono : ∀ (t : ℕ) (u v : Fin n), D'.hasWalk t u v → D.hasWalk t u v := by
    intro t; induction t with
    | zero => intro u v h; exact h
    | succ t ih => intro u v ⟨w, huw, hwv⟩; exact ⟨w, hsub u w huw, ih w v hwv⟩
  have hball_mono : ∀ (k : ℕ) (u v : Fin n), kBallMat k D' u v ≤ kBallMat k D u v := fun k u v => by
    simp only [kBallMat, Matrix.of_apply]
    by_cases h : D'.cumBall k u v = true
    · obtain ⟨t, h1, h2, hw⟩ := (D'.cumBall_eq_true_iff k u v).mp h
      have hD : D.cumBall k u v = true := (D.cumBall_eq_true_iff k u v).mpr ⟨t, h1, h2, hwalk_mono t u v hw⟩
      simp [h, hD]
    · simp only [h, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> norm_num
  rw [compBallMat_apply, compBallMat_apply]
  linarith [hball_mono r i j, hball_mono r j i, hball_mono (q - r) i j, hball_mono (q - r) j i]

/-- `D` is `s`-shortcut-free if there are no two walks `u ↝ v` of distinct lengths `1 ≤ a < b ≤ s`. -/
def IsShortcutFreeUpTo {n : ℕ} (D : OrientedDigraph n) (s : ℕ) : Prop :=
  ∀ (u v : Fin n) (a b : ℕ), 1 ≤ a → a < b → b ≤ s →
    D.hasWalk a u v → ¬D.hasWalk b u v

/-- Elementary KL inequality: `∑ i, p_i * log(p_i / q_i) ≥ 0` for `p, q ≥ 0`, `∑ p = ∑ q`,
    and `p_i > 0 → q_i > 0`. -/
private lemma discrete_kl_nonneg {α : Type*} (S : Finset α) (p q : α → ℝ)
    (hp_nn : ∀ i ∈ S, 0 ≤ p i) (hq_nn : ∀ i ∈ S, 0 ≤ q i)
    (hsupp : ∀ i ∈ S, 0 < p i → 0 < q i) (hsum_le : ∑ i ∈ S, q i ≤ ∑ i ∈ S, p i) :
    0 ≤ ∑ i ∈ S, p i * Real.log (p i / q i) := by
  have hpt : ∀ i ∈ S, p i - q i ≤ p i * Real.log (p i / q i) := fun i hi => by
    by_cases hpi : p i = 0
    · simp [hpi]; exact hq_nn i hi
    · have hp_pos : 0 < p i := lt_of_le_of_ne (hp_nn i hi) (Ne.symm hpi)
      have hq_pos : 0 < q i := hsupp i hi hp_pos
      have hlog := Real.log_le_sub_one_of_pos (div_pos hq_pos hp_pos)
      have heq : Real.log (q i / p i) = -Real.log (p i / q i) := by
        rw [Real.log_div hq_pos.ne' hp_pos.ne', Real.log_div hp_pos.ne' hq_pos.ne']; ring
      rw [heq] at hlog
      have hmul : p i * (q i / p i - 1) = q i - p i := by field_simp [hp_pos.ne']
      nlinarith
  have hsum : ∑ i ∈ S, (p i - q i) ≤ ∑ i ∈ S, p i * Real.log (p i / q i) :=
    Finset.sum_le_sum hpt
  rw [Finset.sum_sub_distrib] at hsum; linarith

/-- Elementary existence of a terminal strongly connected component (sink SCC) in any nonempty
    finite digraph. -/
private lemma exists_terminal_scc_local {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n) :
    ∃ S : Finset (Fin n), S.Nonempty ∧
      (∀ u ∈ S, ∀ v : Fin n, D.adj u v = true → v ∈ S) ∧
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ∃ t : ℕ, 1 ≤ t ∧ D.hasWalk t u v) := by
  let reach : Fin n → Finset (Fin n) := fun u =>
    Finset.univ.filter fun v => v = u ∨ ∃ t : ℕ, 1 ≤ t ∧ D.hasWalk t u v
  have hne : ∀ u : Fin n, (reach u).Nonempty := fun u =>
    ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩
  obtain ⟨u0, _, hmin⟩ := (Finset.univ : Finset (Fin n)).exists_min_image (fun u => (reach u).card)
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let S := reach u0
  have hclosed : ∀ u ∈ S, ∀ v : Fin n, D.adj u v = true → v ∈ S := fun u hu v huv => by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ?_⟩
    rcases (Finset.mem_filter.mp hu).2 with rfl | ⟨t, ht1, hw⟩
    · exact ⟨1, le_rfl, v, huv, rfl⟩
    · exact ⟨t + 1, by omega, D.hasWalk_trans hw ⟨v, huv, rfl⟩⟩
  have hsub_reach : ∀ u ∈ S, reach u ⊆ S := fun u hu v hv => by
    rcases (Finset.mem_filter.mp hv).2 with rfl | ⟨t, ht1, hw⟩
    · exact hu
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ?_⟩
      rcases (Finset.mem_filter.mp hu).2 with rfl | ⟨t0, ht0, hw0⟩
      · exact ⟨t, ht1, hw⟩
      · exact ⟨t0 + t, by omega, D.hasWalk_trans hw0 hw⟩
  refine ⟨S, hne u0, hclosed, fun u hu v hv huv => ?_⟩
  have heq : reach u = S := Finset.eq_of_subset_of_card_le (hsub_reach u hu) (hmin u (Finset.mem_univ _))
  have hv_u : v ∈ reach u := heq ▸ hv
  rcases (Finset.mem_filter.mp hv_u).2 with rfl | hwalk
  · exact absurd rfl huv
  · exact hwalk

/-- **Theorem `AG-4A(1)` (Half-Radius `(q - r)`-Shortcut-Free Closure):**
    For every `q ≥ 4`, `2 ≤ r ≤ q / 2`, `s = q - r`, every `QFree(q)` `s`-shortcut-free digraph `D`,
    and every `x ∈ Δ_n`, there exists `i : Fin n` with `(compBallMat D q r *ᵥ x)_i ≤ 0`! -/
theorem shortcutFree_compBall_nonpos {n q r : ℕ} (hq : 4 ≤ q) (hr2 : 2 ≤ r) (hr : r ≤ q / 2)
    (hn : 0 < n) (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe q)
    (hsf : IsShortcutFreeUpTo D (q - r))
    (x : Fin n → ℝ) (hx_nn : ∀ i, 0 ≤ x i) (hx_sum : ∑ i, x i = 1) :
    ∃ i : Fin n, (compBallMat D q r).mulVec x i ≤ 0 := by
  have _ := hn
  let s : ℕ := q - r
  have hs_ge_r : r ≤ s := by omega
  have hs_lt_q : s < q := by omega
  -- Consider induced subdigraph on `supp(x)` (nonempty since `∑ x = 1`).
  let supp : Finset (Fin n) := Finset.univ.filter fun i => 0 < x i
  have hsupp_ne : supp.Nonempty := by
    by_contra h0; rw [Finset.not_nonempty_iff_eq_empty] at h0
    have : ∑ i, x i = 0 := Finset.sum_eq_zero fun i _ => by
      have hn' : ¬0 < x i := fun hp => by
        have : i ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
        rw [h0] at this; exact notMem_empty i this
      linarith [hx_nn i]
    linarith
  let m := supp.card
  have hm_pos : 0 < m := Finset.card_pos.mpr hsupp_ne
  let eSub : Fin m ≃ ↥supp := (Fintype.equivFinOfCardEq (Fintype.card_coe supp)).symm
  let Dsub : OrientedDigraph m :=
    { adj := fun a b => D.adj (eSub a).val (eSub b).val
      irrefl := fun a => D.irrefl _
      antisymm := fun a b h => D.antisymm _ _ h }
  obtain ⟨S, hSne, hS_closed, hS_sc⟩ := exists_terminal_scc_local hm_pos Dsub
  by_cases hS1 : S.card = 1
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hS1
    let i := (eSub a).val
    have hd0 : ∑ j ∈ D.outNbrs i, x j = 0 := Finset.sum_eq_zero fun j hj => by
      by_contra hne
      have hj_pos : 0 < x j := lt_of_le_of_ne (hx_nn j) (Ne.symm hne)
      let b : Fin m := eSub.symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_pos⟩⟩
      have hadj : Dsub.adj a b = true := by
        dsimp only [Dsub]
        have hbval : (eSub b).val = j := congrArg Subtype.val (eSub.apply_symm_apply _)
        rw [hbval]; exact (Finset.mem_filter.mp hj).2
      have hbS : b ∈ S := hS_closed a (by simp [ha]) b hadj
      have hba : b = a := by simpa [ha] using hbS
      rw [hba] at hadj; rw [Dsub.irrefl] at hadj; cases hadj
    refine ⟨i, ?_⟩
    rw [compBallMat_mulVec_apply, hd0, mul_zero, zero_sub]
    have hnn : 0 ≤ (∑ j ∈ D.kOutBall r i, x j) + (∑ j ∈ D.kInBall r i, x j) +
        (∑ j ∈ D.kOutBall (q - r) i, x j) + (∑ j ∈ D.kInBall (q - r) i, x j) :=
      add_nonneg (add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => hx_nn _)
        (Finset.sum_nonneg fun _ _ => hx_nn _)) (Finset.sum_nonneg fun _ _ => hx_nn _))
        (Finset.sum_nonneg fun _ _ => hx_nn _)
    linarith
  have hS_ge2 : 2 ≤ S.card := by have := Finset.card_pos.mpr hSne; omega
  let Slen := S.card
  let eS : Fin Slen ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let emb : Fin Slen → Fin n := fun u => (eSub (eS u).val).val
  have hemb_inj : Function.Injective emb := fun u v h =>
    eS.injective (Subtype.ext (eSub.injective (Subtype.ext h)))
  have hxs_pos : ∀ u : Fin Slen, 0 < x (emb u) := fun u =>
    (Finset.mem_filter.mp (eSub (eS u).val).property).2
  let DS : OrientedDigraph Slen :=
    { adj := fun u v => D.adj (emb u) (emb v)
      irrefl := fun u => D.irrefl _
      antisymm := fun u v h => D.antisymm _ _ h }
  have hDS_sc : ∀ u v : Fin Slen, u ≠ v → ∃ t : ℕ, 1 ≤ t ∧ DS.hasWalk t u v := by
    have hlift : ∀ t (a b : Fin m) (ha : a ∈ S) (hb : b ∈ S), Dsub.hasWalk t a b →
        DS.hasWalk t (eS.symm ⟨a, ha⟩) (eS.symm ⟨b, hb⟩) := by
      intro t; induction t with
      | zero => intro a b ha hb h; change a = b at h; subst h; rfl
      | succ t ih =>
          intro a b ha hb ⟨c, hac, hcb⟩
          have hcS : c ∈ S := hS_closed a ha c hac
          refine ⟨eS.symm ⟨c, hcS⟩, ?_, ih c b hcS hb hcb⟩
          dsimp only [DS, emb]
          have h1 : (eS (eS.symm ⟨a, ha⟩)).val = a := congrArg Subtype.val (eS.apply_symm_apply ⟨a, ha⟩)
          have h2 : (eS (eS.symm ⟨c, hcS⟩)).val = c := congrArg Subtype.val (eS.apply_symm_apply ⟨c, hcS⟩)
          rw [h1, h2]; exact hac
    intro u v huv
    have hne : (eS u).val ≠ (eS v).val := fun h => huv (eS.injective (Subtype.ext h))
    obtain ⟨t, ht1, hw⟩ := hS_sc (eS u).val (eS u).property (eS v).val (eS v).property hne
    have h := hlift t (eS u).val (eS v).val (eS u).property (eS v).property hw
    simp only [Subtype.coe_eta, eS.symm_apply_apply] at h
    exact ⟨t, ht1, h⟩
  have hDS_out_pos : ∀ u : Fin Slen, ∃ v : Fin Slen, DS.adj u v = true := fun u => by
    let v0 : Fin Slen := ⟨(u.val + 1) % Slen, Nat.mod_lt _ (by omega)⟩
    have hne : u ≠ v0 := fun h => by
      have hv := congrArg Fin.val h; dsimp [v0] at hv; have := u.isLt
      by_cases h1 : u.val + 1 < Slen
      · rw [Nat.mod_eq_of_lt h1] at hv; omega
      · rw [show u.val + 1 = Slen by omega, Nat.mod_self] at hv; omega
    obtain ⟨t, ht1, hw⟩ := hDS_sc u v0 hne
    cases t with
    | zero => omega
    | succ t' => obtain ⟨v, huv, _⟩ := hw; exact ⟨v, huv⟩
  have hDS_in_pos : ∀ v : Fin Slen, ∃ u : Fin Slen, DS.adj u v = true := fun v => by
    let u0 : Fin Slen := ⟨(v.val + 1) % Slen, Nat.mod_lt _ (by omega)⟩
    have hne : u0 ≠ v := fun h => by
      have hv := congrArg Fin.val h; dsimp [u0] at hv; have := v.isLt
      by_cases h1 : v.val + 1 < Slen
      · rw [Nat.mod_eq_of_lt h1] at hv; omega
      · rw [show v.val + 1 = Slen by omega, Nat.mod_self] at hv; omega
    obtain ⟨t, ht1, hw⟩ := hDS_sc u0 v hne
    have hlast : ∀ t' (a b : Fin Slen), DS.hasWalk (t' + 1) a b → ∃ u, DS.adj u b = true := by
      intro t'; induction t' with
      | zero => intro a b ⟨c, hac, hcb⟩; change c = b at hcb; subst c; exact ⟨a, hac⟩
      | succ t' ih => intro a b ⟨c, _, hcb⟩; exact ih c b hcb
    cases t with
    | zero => omega
    | succ t' => exact hlast t' u0 v hw
  let dS : Fin Slen → ℝ := fun u => ∑ v ∈ DS.outNbrs u, x (emb v)
  let lS : Fin Slen → ℝ := fun u => ∑ v ∈ DS.inNbrs u, x (emb v)
  have hdS_pos : ∀ u, 0 < dS u := fun u => by
    obtain ⟨v, huv⟩ := hDS_out_pos u
    exact lt_of_lt_of_le (hxs_pos v) (Finset.single_le_sum (f := fun j => x (emb j))
      (fun _ _ => (hxs_pos _).le) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩))
  have hlS_pos : ∀ v, 0 < lS v := fun v => by
    obtain ⟨u, huv⟩ := hDS_in_pos v
    exact lt_of_lt_of_le (hxs_pos u) (Finset.single_le_sum (f := fun j => x (emb j))
      (fun _ _ => (hxs_pos _).le) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩))
  -- Exact weighted shells `s_k(u) = ∑_{v : hasWalk k u v} x(emb v)` and `s_k^{rev}(v)`!
  let shO : ℕ → Fin Slen → ℝ := fun k u =>
    ∑ v ∈ Finset.univ.filter (fun v => DS.hasWalk k u v), x (emb v)
  let shI : ℕ → Fin Slen → ℝ := fun k v =>
    ∑ u ∈ Finset.univ.filter (fun u => DS.hasWalk k u v), x (emb u)
  -- Helper: `hasWalk k u v` lifts to `D.hasWalk k (emb u) (emb v)`.
  have hwalk_lift : ∀ k u v, DS.hasWalk k u v → D.hasWalk k (emb u) (emb v) := by
    intro k; induction k with
    | zero => intro u v h; change u = v at h; subst h; rfl
    | succ k ih => intro u v ⟨w, huw, hwv⟩; exact ⟨emb w, huw, ih w v hwv⟩
  have hDS_free : ¬DS.hasDirectedCycleLe q := fun ⟨t, h1, h2, u, hw⟩ =>
    hfree ⟨t, h1, h2, emb u, hwalk_lift t u u hw⟩
  have hDS_sf : IsShortcutFreeUpTo DS s := fun u v a b h1 h2 h3 ha hb =>
    hsf (emb u) (emb v) a b h1 h2 h3 (hwalk_lift a u v ha) (hwalk_lift b u v hb)
  -- Pairwise disjointness of shells `1..s` inside `kOutBall t` / `kInBall t`!
  have hshell_disj_O : ∀ (u : Fin Slen) (a b : ℕ), 1 ≤ a → a < b → b ≤ s →
      Disjoint (Finset.univ.filter fun v => DS.hasWalk a u v)
               (Finset.univ.filter fun v => DS.hasWalk b u v) := fun u a b h1 h2 h3 =>
    Finset.disjoint_filter.mpr fun v _ ha hb => hDS_sf u v a b h1 h2 h3 ha hb
  have hshell_disj_I : ∀ (v : Fin Slen) (a b : ℕ), 1 ≤ a → a < b → b ≤ s →
      Disjoint (Finset.univ.filter fun u => DS.hasWalk a u v)
               (Finset.univ.filter fun u => DS.hasWalk b u v) := fun v a b h1 h2 h3 =>
    Finset.disjoint_filter.mpr fun u _ ha hb => hDS_sf u v a b h1 h2 h3 ha hb
  have hballO_ge : ∀ (t : ℕ) (ht : t ≤ s) (u : Fin Slen),
      ∑ k ∈ Finset.Icc 1 t, shO k u ≤ ∑ j ∈ D.kOutBall t (emb u), x j := fun t ht u => by
    have hdisj : (Finset.Icc 1 t : Set ℕ).PairwiseDisjoint
        (fun k => Finset.univ.filter fun v : Fin Slen => DS.hasWalk k u v) := by
      intro a ha b hb hab
      have ha' := Finset.mem_Icc.mp ha; have hb' := Finset.mem_Icc.mp hb
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact hshell_disj_O u a b ha'.1 hlt (hb'.2.trans ht)
      · exact (hshell_disj_O u b a hb'.1 hgt (ha'.2.trans ht)).symm
    calc ∑ k ∈ Finset.Icc 1 t, shO k u
        = ∑ v ∈ (Finset.Icc 1 t).biUnion (fun k => Finset.univ.filter fun v => DS.hasWalk k u v),
            x (emb v) := (Finset.sum_biUnion hdisj).symm
      _ = ∑ j ∈ ((Finset.Icc 1 t).biUnion (fun k => Finset.univ.filter fun v => DS.hasWalk k u v)).image emb,
            x j := (Finset.sum_image fun _ _ _ _ h => hemb_inj h).symm
      _ ≤ ∑ j ∈ D.kOutBall t (emb u), x j := Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => by
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj
            obtain ⟨k, hk, hvk⟩ := Finset.mem_biUnion.mp hv
            have hk' := Finset.mem_Icc.mp hk
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (D.cumBall_eq_true_iff t (emb u) (emb v)).mpr
                ⟨k, hk'.1, hk'.2, hwalk_lift k u v (Finset.mem_filter.mp hvk).2⟩⟩)
            fun _ _ _ => hx_nn _
  have hballI_ge : ∀ (t : ℕ) (ht : t ≤ s) (v : Fin Slen),
      ∑ k ∈ Finset.Icc 1 t, shI k v ≤ ∑ j ∈ D.kInBall t (emb v), x j := fun t ht v => by
    have hdisj : (Finset.Icc 1 t : Set ℕ).PairwiseDisjoint
        (fun k => Finset.univ.filter fun u : Fin Slen => DS.hasWalk k u v) := by
      intro a ha b hb hab
      have ha' := Finset.mem_Icc.mp ha; have hb' := Finset.mem_Icc.mp hb
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact hshell_disj_I v a b ha'.1 hlt (hb'.2.trans ht)
      · exact (hshell_disj_I v b a hb'.1 hgt (ha'.2.trans ht)).symm
    calc ∑ k ∈ Finset.Icc 1 t, shI k v
        = ∑ u ∈ (Finset.Icc 1 t).biUnion (fun k => Finset.univ.filter fun u => DS.hasWalk k u v),
            x (emb u) := (Finset.sum_biUnion hdisj).symm
      _ = ∑ j ∈ ((Finset.Icc 1 t).biUnion (fun k => Finset.univ.filter fun u => DS.hasWalk k u v)).image emb,
            x j := (Finset.sum_image fun _ _ _ _ h => hemb_inj h).symm
      _ ≤ ∑ j ∈ D.kInBall t (emb v), x j := Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => by
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hj
            obtain ⟨k, hk, huk⟩ := Finset.mem_biUnion.mp hu
            have hk' := Finset.mem_Icc.mp hk
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (D.cumBall_eq_true_iff t (emb u) (emb v)).mpr
                ⟨k, hk'.1, hk'.2, hwalk_lift k u v (Finset.mem_filter.mp huk).2⟩⟩)
            fun _ _ _ => hx_nn _
  -- Stationary distribution `π` of `P_{ij} = A_{ij} x_j / dS_i` on `S`!
  let P : Matrix (Fin Slen) (Fin Slen) ℝ := Matrix.of fun u v => DS.adjMat u v * x (emb v) / dS u
  have hP_nn : ∀ u v, 0 ≤ P u v := fun u v =>
    div_nonneg (mul_nonneg (by unfold OrientedDigraph.adjMat; simp only [Matrix.of_apply]; split_ifs <;> norm_num) (hxs_pos v).le)
      (hdS_pos u).le
  have hP_row : ∀ u, ∑ v, P u v = 1 := fun u => by
    simp only [P, Matrix.of_apply, ← Finset.sum_div]
    have hnum : ∑ v, DS.adjMat u v * x (emb v) = dS u := by
      simp [dS, OrientedDigraph.outNbrs, OrientedDigraph.adjMat, Finset.sum_filter]
    rw [hnum, div_self (hdS_pos u).ne']
  obtain ⟨π, hπ_nn, hπ_sum, hπ_stat⟩ := exists_stationary_dist (by omega) P hP_nn hP_row
  have hπ_pos : ∀ u, 0 < π u := by
    obtain ⟨u0, hu0⟩ : ∃ u0, 0 < π u0 := by
      by_contra h0; push Not at h0
      have : ∑ u, π u = 0 := Finset.sum_eq_zero fun u _ => le_antisymm (h0 u) (hπ_nn u)
      linarith
    have hP_pow_pos : ∀ t u v, DS.hasWalk t u v → 0 < (P ^ t) u v := by
      intro t; induction t with
      | zero => intro u v h; change u = v at h; subst h; simp
      | succ t ih =>
          intro u v ⟨w, huw, hwv⟩
          rw [pow_succ', Matrix.mul_apply]
          have h1 : 0 < P u w := by simp [P, OrientedDigraph.adjMat, huw]; exact div_pos (hxs_pos w) (hdS_pos u)
          exact lt_of_lt_of_le (mul_pos h1 (ih w v hwv))
            (Finset.single_le_sum (fun z _ => mul_nonneg (hP_nn u z) (by
              have : ∀ k a b, 0 ≤ (P ^ k) a b := by
                intro k; induction k with
                | zero => intro a b; simp [Matrix.one_apply]; split_ifs <;> norm_num
                | succ k ihk => intro a b; rw [pow_succ', Matrix.mul_apply]; exact Finset.sum_nonneg fun c _ => mul_nonneg (hP_nn a c) (ihk c b)
              exact this t z v)) (Finset.mem_univ w))
    have hstat_pow : ∀ t v, ∑ u, π u * (P ^ t) u v = π v := by
      intro t; induction t with
      | zero => intro v; simp [Matrix.one_apply]
      | succ t ih =>
          intro v; rw [pow_succ]
          simp_rw [Matrix.mul_apply, Finset.mul_sum, ← mul_assoc]
          rw [Finset.sum_comm]
          calc ∑ w, ∑ u, π u * (P ^ t) u w * P w v
              = ∑ w, (∑ u, π u * (P ^ t) u w) * P w v := Finset.sum_congr rfl fun w _ => (Finset.sum_mul _ _ _).symm
            _ = ∑ w, π w * P w v := Finset.sum_congr rfl fun w _ => by rw [ih w]
            _ = π v := hπ_stat v
    intro v
    by_cases hv : v = u0
    · exact hv ▸ hu0
    · obtain ⟨t, _, hw⟩ := hDS_sc u0 v (Ne.symm hv)
      rw [← hstat_pow t v]
      exact lt_of_lt_of_le (mul_pos hu0 (hP_pow_pos t u0 v hw))
        (Finset.single_le_sum (fun u _ => mul_nonneg (hπ_nn u) (by
          have : ∀ k a b, 0 ≤ (P ^ k) a b := by
            intro k; induction k with
            | zero => intro a b; simp [Matrix.one_apply]; split_ifs <;> norm_num
            | succ k ihk => intro a b; rw [pow_succ', Matrix.mul_apply]; exact Finset.sum_nonneg fun c _ => mul_nonneg (hP_nn a c) (ihk c b)
          exact this t u v)) (Finset.mem_univ u0))
  -- (I) `∑ u, π u * log (lS u / dS u) ≥ 0` via KL divergence!
  have hI : 0 ≤ ∑ u : Fin Slen, π u * Real.log (lS u / dS u) := by
    have hkl : ∀ v : Fin Slen, 0 ≤ ∑ u : Fin Slen,
        (π u * P u v) * Real.log ((π u * P u v) / (π v * (DS.adjMat u v * x (emb u) / lS v))) := fun v =>
      discrete_kl_nonneg Finset.univ
        (fun u => π u * P u v)
        (fun u => π v * (DS.adjMat u v * x (emb u) / lS v))
        (fun u _ => mul_nonneg (hπ_nn u) (hP_nn u v))
        (fun u _ => mul_nonneg (hπ_nn v) (div_nonneg
          (mul_nonneg (by unfold OrientedDigraph.adjMat; simp only [Matrix.of_apply]; split_ifs <;> norm_num) (hxs_pos u).le)
          (hlS_pos v).le))
        (fun u _ hpos => by
          have hPpos : 0 < P u v := (mul_pos_iff_of_pos_left (hπ_pos u)).mp hpos
          have hadj : DS.adj u v = true := by
            by_contra h; simp [P, OrientedDigraph.adjMat, h] at hPpos
          simp [OrientedDigraph.adjMat, hadj]
          exact mul_pos (hπ_pos v) (div_pos (hxs_pos u) (hlS_pos v)))
        (by
          rw [hπ_stat v, ← Finset.mul_sum]
          have hnum : ∑ u, DS.adjMat u v * x (emb u) / lS v = 1 := by
            rw [← Finset.sum_div]
            have : ∑ u, DS.adjMat u v * x (emb u) = lS v := by
              simp [lS, OrientedDigraph.inNbrs, OrientedDigraph.adjMat, Finset.sum_filter]
            rw [this, div_self (hlS_pos v).ne']
          rw [hnum, mul_one])
    have hsum : 0 ≤ ∑ v, ∑ u,
        (π u * P u v) * Real.log ((π u * P u v) / (π v * (DS.adjMat u v * x (emb u) / lS v))) :=
      Finset.sum_nonneg fun v _ => hkl v
    -- Use `log(x_v / x_u)` telescope: `∑_{u,v} π_u P_{uv} log(x_v / x_u) = 0`!
    have heq_tot : ∑ v, ∑ u,
        (π u * P u v) * Real.log ((π u * P u v) / (π v * (DS.adjMat u v * x (emb u) / lS v))) =
        ∑ u, π u * Real.log (lS u / dS u) := by
      have hterm : ∀ u v,
          (π u * P u v) * Real.log ((π u * P u v) / (π v * (DS.adjMat u v * x (emb u) / lS v))) =
          (π u * P u v) * (Real.log (π u) - Real.log (π v) + Real.log (x (emb v)) -
            Real.log (x (emb u)) + Real.log (lS v) - Real.log (dS u)) := fun u v => by
        by_cases hadj : DS.adj u v = true
        · congr 1
          have hratio : (π u * P u v) / (π v * (DS.adjMat u v * x (emb u) / lS v)) =
              (π u * x (emb v) * lS v) / (dS u * π v * x (emb u)) := by
            simp only [P, Matrix.of_apply, OrientedDigraph.adjMat, hadj, ↓reduceIte, one_mul]
            have := (hdS_pos u).ne'; have := (hlS_pos v).ne'; have := (hπ_pos v).ne'
            have := (hxs_pos u).ne'
            field_simp
          rw [hratio, Real.log_div (mul_pos (mul_pos (hπ_pos u) (hxs_pos v)) (hlS_pos v)).ne'
            (mul_pos (mul_pos (hdS_pos u) (hπ_pos v)) (hxs_pos u)).ne',
            Real.log_mul (mul_pos (hπ_pos u) (hxs_pos v)).ne' (hlS_pos v).ne',
            Real.log_mul (hπ_pos u).ne' (hxs_pos v).ne',
            Real.log_mul (mul_pos (hdS_pos u) (hπ_pos v)).ne' (hxs_pos u).ne',
            Real.log_mul (hdS_pos u).ne' (hπ_pos v).ne']
          ring
        · simp [P, OrientedDigraph.adjMat, hadj]
      have htelescope : ∀ f : Fin Slen → ℝ,
          ∑ v, ∑ u, (π u * P u v) * f u = ∑ v, ∑ u, (π u * P u v) * f v := fun f => by
        calc ∑ v, ∑ u, (π u * P u v) * f u
            = ∑ u, π u * f u * ∑ v, P u v := by
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
          _ = ∑ v, π v * f v := by simp_rw [hP_row, mul_one]
          _ = ∑ v, (∑ u, π u * P u v) * f v := Finset.sum_congr rfl fun v _ => by rw [hπ_stat v]
          _ = ∑ v, ∑ u, (π u * P u v) * f v := Finset.sum_congr rfl fun v _ => Finset.sum_mul _ _ _
      simp_rw [hterm]
      have h1 := htelescope (fun u => Real.log (π u))
      have h2 := htelescope (fun u => Real.log (x (emb u)))
      have h3 := htelescope (fun u => Real.log (lS u))
      have h4 : ∑ v, ∑ u, (π u * P u v) * (Real.log (lS u) - Real.log (dS u)) =
          ∑ u, π u * Real.log (lS u / dS u) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Real.log_div (hlS_pos u).ne' (hdS_pos u).ne']
        calc ∑ v, (π u * P u v) * (Real.log (lS u) - Real.log (dS u))
            = π u * (Real.log (lS u) - Real.log (dS u)) * ∑ v, P u v := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
          _ = π u * (Real.log (lS u) - Real.log (dS u)) := by rw [hP_row u, mul_one]
      have hrew : ∀ u v, (π u * P u v) *
          (Real.log (π u) - Real.log (π v) + Real.log (x (emb v)) - Real.log (x (emb u)) +
            Real.log (lS v) - Real.log (dS u)) =
          ((π u * P u v) * Real.log (π u) - (π u * P u v) * Real.log (π v)) +
          ((π u * P u v) * Real.log (x (emb v)) - (π u * P u v) * Real.log (x (emb u))) +
          ((π u * P u v) * Real.log (lS v) - (π u * P u v) * Real.log (lS u)) +
          (π u * P u v) * (Real.log (lS u) - Real.log (dS u)) := fun u v => by ring
      simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      linarith
    linarith
  -- Wait: remove unused `hlog_eq` before finalizing (let's fix in clean pass below).
  -- (II)_m & (III)_m for `1 ≤ m ≤ s - 1` via `πᵀ P^m = πᵀ` and shortcut-freeness!
  have hP_pow_nn : ∀ t u v, 0 ≤ (P ^ t) u v := by
    intro t; induction t with
    | zero => intro u v; simp [Matrix.one_apply]; split_ifs <;> norm_num
    | succ t ih => intro u v; rw [pow_succ', Matrix.mul_apply]; exact Finset.sum_nonneg fun w _ => mul_nonneg (hP_nn u w) (ih w v)
  have hP_pow_row : ∀ t u, ∑ v, (P ^ t) u v = 1 := by
    intro t; induction t with
    | zero => intro u; simp [Matrix.one_apply]
    | succ t ih =>
        intro u; rw [pow_succ']
        calc ∑ v, ∑ w, P u w * (P ^ t) w v
            = ∑ w, P u w * ∑ v, (P ^ t) w v := by
                rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun w _ => (Finset.mul_sum _ _ _).symm
          _ = 1 := by simp_rw [ih, mul_one]; exact hP_row u
  have hP_pow_stat : ∀ t v, ∑ u, π u * (P ^ t) u v = π v := by
    intro t; induction t with
    | zero => intro v; simp [Matrix.one_apply]
    | succ t ih =>
        intro v; rw [pow_succ]
        simp_rw [Matrix.mul_apply, Finset.mul_sum, ← mul_assoc]
        rw [Finset.sum_comm]
        calc ∑ w, ∑ u, π u * (P ^ t) u w * P w v
            = ∑ w, (∑ u, π u * (P ^ t) u w) * P w v := Finset.sum_congr rfl fun w _ => (Finset.sum_mul _ _ _).symm
          _ = ∑ w, π w * P w v := Finset.sum_congr rfl fun w _ => by rw [ih w]
          _ = π v := hπ_stat v
  have hP_pow_walk : ∀ t u v, 0 < (P ^ t) u v → DS.hasWalk t u v := by
    intro t; induction t with
    | zero =>
        intro u v h; by_contra hne
        have hne' : u ≠ v := hne
        simp only [pow_zero, Matrix.one_apply, ite_eq_right hne'] at h
        linarith
    | succ t ih =>
        intro u v h
        rw [pow_succ', Matrix.mul_apply] at h
        obtain ⟨w, _, hw⟩ : ∃ w ∈ Finset.univ, 0 < P u w * (P ^ t) w v := by
          by_contra hall; push Not at hall
          linarith [Finset.sum_nonpos hall]
        have h1 : 0 < P u w := by
          by_contra h0; push Not at h0
          linarith [mul_nonpos_of_nonpos_of_nonneg h0 (hP_pow_nn t w v)]
        have h2 : 0 < (P ^ t) w v := by
          by_contra h0; push Not at h0
          linarith [mul_nonpos_of_nonneg_of_nonpos (hP_nn u w) h0]
        have hadj : DS.adj u w = true := by
          by_contra hn'; simp [P, OrientedDigraph.adjMat, hn'] at h1
        exact ⟨w, hadj, ih w v h2⟩
  have hshO_pos : ∀ k, 1 ≤ k → k ≤ s → ∀ u, 0 < shO k u := by
    intro k h1 _ u
    have hwalk_ex : ∀ t (a : Fin Slen), ∃ b : Fin Slen, DS.hasWalk t a b := by
      intro t; induction t with
      | zero => intro a; exact ⟨a, rfl⟩
      | succ t ih =>
          intro a; obtain ⟨c, hac⟩ := hDS_out_pos a; obtain ⟨b, hcb⟩ := ih c
          exact ⟨b, c, hac, hcb⟩
    obtain ⟨v, huv⟩ := hwalk_ex k u
    exact lt_of_lt_of_le (hxs_pos v) (Finset.single_le_sum (f := fun z => x (emb z))
      (fun _ _ => (hxs_pos _).le) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩))
  have hshI_pos : ∀ k, 1 ≤ k → k ≤ s → ∀ v, 0 < shI k v := by
    intro k h1 _ v
    have hwalk_ex : ∀ t (b : Fin Slen), ∃ a : Fin Slen, DS.hasWalk t a b := by
      intro t; induction t with
      | zero => intro b; exact ⟨b, rfl⟩
      | succ t ih =>
          intro b; obtain ⟨c, hcb⟩ := hDS_in_pos b; obtain ⟨a, hac⟩ := ih c
          exact ⟨a, DS.hasWalk_trans hac ⟨b, hcb, rfl⟩⟩
    obtain ⟨u, huv⟩ := hwalk_ex k v
    exact lt_of_lt_of_le (hxs_pos u) (Finset.single_le_sum (f := fun z => x (emb z))
      (fun _ _ => (hxs_pos _).le) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩))
  have hII : ∀ m, 1 ≤ m → m ≤ s - 1 →
      0 ≤ ∑ u : Fin Slen, π u * Real.log (shO (m + 1) u / dS u) := fun m hm1 hms => by
    have hstep : ∀ u v, DS.hasWalk m u v → dS v ≤ shO (m + 1) u := fun u v hw => by
      calc dS v = ∑ z ∈ DS.outNbrs v, x (emb z) := rfl
        _ ≤ shO (m + 1) u := Finset.sum_le_sum_of_subset_of_nonneg (fun z hz =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                DS.hasWalk_trans hw ⟨z, (Finset.mem_filter.mp hz).2, rfl⟩⟩)
              fun _ _ _ => (hxs_pos _).le
    have hlog_ge : ∑ u, π u * Real.log (shO (m + 1) u) ≥ ∑ v, π v * Real.log (dS v) := by
      calc ∑ v, π v * Real.log (dS v)
          = ∑ v, (∑ u, π u * (P ^ m) u v) * Real.log (dS v) :=
              Finset.sum_congr rfl fun v _ => by rw [hP_pow_stat m v]
        _ = ∑ v, ∑ u, π u * (P ^ m) u v * Real.log (dS v) :=
              Finset.sum_congr rfl fun v _ => Finset.sum_mul _ _ _
        _ = ∑ u, ∑ v, π u * (P ^ m) u v * Real.log (dS v) := Finset.sum_comm
        _ ≤ ∑ u, ∑ v, π u * (P ^ m) u v * Real.log (shO (m + 1) u) :=
              Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => by
                by_cases hp : 0 < (P ^ m) u v
                · exact mul_le_mul_of_nonneg_left
                    (Real.log_le_log (hdS_pos v) (hstep u v (hP_pow_walk m u v hp)))
                    (mul_nonneg (hπ_nn u) hp.le)
                · have h0 : (P ^ m) u v = 0 := le_antisymm (not_lt.mp hp) (hP_pow_nn m u v)
                  simp [h0]
        _ = ∑ u, π u * Real.log (shO (m + 1) u) := Finset.sum_congr rfl fun u _ => by
              calc ∑ v, π u * (P ^ m) u v * Real.log (shO (m + 1) u)
                  = π u * Real.log (shO (m + 1) u) * ∑ v, (P ^ m) u v := by
                      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
                _ = π u * Real.log (shO (m + 1) u) := by rw [hP_pow_row m u, mul_one]
    have heq : ∑ u, π u * Real.log (shO (m + 1) u / dS u) =
        (∑ u, π u * Real.log (shO (m + 1) u)) - ∑ u, π u * Real.log (dS u) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ => by
        rw [Real.log_div (hshO_pos (m + 1) (by omega) (by omega) u).ne' (hdS_pos u).ne']; ring
    linarith
  have hIII : ∀ m, 1 ≤ m → m ≤ s - 1 →
      0 ≤ ∑ v : Fin Slen, π v * Real.log (shI (m + 1) v / lS v) := fun m hm1 hms => by
    have hstep : ∀ u v, DS.hasWalk m u v → lS u ≤ shI (m + 1) v := fun u v hw => by
      calc lS u = ∑ z ∈ DS.inNbrs u, x (emb z) := rfl
        _ ≤ shI (m + 1) v := Finset.sum_le_sum_of_subset_of_nonneg (fun z hz =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                ⟨u, (Finset.mem_filter.mp hz).2, hw⟩⟩)
              fun _ _ _ => (hxs_pos _).le
    have hlog_ge : ∑ v, π v * Real.log (shI (m + 1) v) ≥ ∑ u, π u * Real.log (lS u) := by
      calc ∑ u, π u * Real.log (lS u)
          = ∑ u, ∑ v, π u * (P ^ m) u v * Real.log (lS u) := Finset.sum_congr rfl fun u _ => by
              calc π u * Real.log (lS u)
                  = π u * Real.log (lS u) * ∑ v, (P ^ m) u v := by rw [hP_pow_row m u, mul_one]
                _ = ∑ v, π u * (P ^ m) u v * Real.log (lS u) := by
                      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
        _ ≤ ∑ u, ∑ v, π u * (P ^ m) u v * Real.log (shI (m + 1) v) :=
              Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => by
                by_cases hp : 0 < (P ^ m) u v
                · exact mul_le_mul_of_nonneg_left
                    (Real.log_le_log (hlS_pos u) (hstep u v (hP_pow_walk m u v hp)))
                    (mul_nonneg (hπ_nn u) hp.le)
                · have h0 : (P ^ m) u v = 0 := le_antisymm (not_lt.mp hp) (hP_pow_nn m u v)
                  simp [h0]
        _ = ∑ v, π v * Real.log (shI (m + 1) v) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun v _ => ?_
              calc ∑ u, π u * (P ^ m) u v * Real.log (shI (m + 1) v)
                  = (∑ u, π u * (P ^ m) u v) * Real.log (shI (m + 1) v) := (Finset.sum_mul _ _ _).symm
                _ = π v * Real.log (shI (m + 1) v) := by rw [hP_pow_stat m v]
    have heq : ∑ v, π v * Real.log (shI (m + 1) v / lS v) =
        (∑ v, π v * Real.log (shI (m + 1) v)) - ∑ v, π v * Real.log (lS v) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ => by
        rw [Real.log_div (hshI_pos (m + 1) (by omega) (by omega) v).ne' (hlS_pos v).ne']; ring
    linarith
  -- Combine `(q/2)*I + ∑_{k=2}^r (II_{k-1}+III_{k-1}) + (1/2)∑_{k=r+1}^s (II_{k-1}+III_{k-1}) ≥ 0`!
  let Fval : Fin Slen → ℝ := fun u =>
    Real.log (lS u / dS u) +
      (∑ k ∈ Finset.Icc 2 r, (Real.log (shO k u / dS u) + Real.log (shI k u / dS u))) +
      (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc (r + 1) s,
        (Real.log (shO k u / dS u) + Real.log (shI k u / dS u))
  have havg_nn : 0 ≤ ∑ u : Fin Slen, π u * Fval u := by
    have hwt_eq : ((q : ℝ) / 2) - 1 = ((r : ℝ) - 1) + ((s : ℝ) - (r : ℝ)) / 2 := by
      have : (s : ℝ) = (q : ℝ) - (r : ℝ) := by dsimp only [s]; rw [Nat.cast_sub (by omega)]
      linarith
    -- Expand using the exact `shI k u / lS u` denominator from `hIII`:
    have heq_main : ∑ u : Fin Slen, π u * Fval u =
        ((q : ℝ) / 2) * (∑ u, π u * Real.log (lS u / dS u)) +
        (∑ k ∈ Finset.Icc 2 r,
          ((∑ u, π u * Real.log (shO k u / dS u)) + (∑ u, π u * Real.log (shI k u / lS u)))) +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc (r + 1) s,
          ((∑ u, π u * Real.log (shO k u / dS u)) + (∑ u, π u * Real.log (shI k u / lS u))) := by
      have hpt : ∀ u : Fin Slen,
          ((q : ℝ) / 2) * Real.log (lS u / dS u) +
            (∑ k ∈ Finset.Icc 2 r, (Real.log (shO k u / dS u) + Real.log (shI k u / lS u))) +
            (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc (r + 1) s,
              (Real.log (shO k u / dS u) + Real.log (shI k u / lS u)) = Fval u := fun u => by
        have hswap : ∀ k, 2 ≤ k → k ≤ s →
            Real.log (shI k u / lS u) = Real.log (shI k u / dS u) - Real.log (lS u / dS u) := fun k h1 h2 => by
          rw [Real.log_div (hshI_pos k (by omega) h2 u).ne' (hlS_pos u).ne',
            Real.log_div (hshI_pos k (by omega) h2 u).ne' (hdS_pos u).ne',
            Real.log_div (hlS_pos u).ne' (hdS_pos u).ne']; ring
        have h1 : ∑ k ∈ Finset.Icc 2 r, (Real.log (shO k u / dS u) + Real.log (shI k u / lS u)) =
            (∑ k ∈ Finset.Icc 2 r, (Real.log (shO k u / dS u) + Real.log (shI k u / dS u))) -
              ((r : ℝ) - 1) * Real.log (lS u / dS u) := by
          calc _ = ∑ k ∈ Finset.Icc 2 r, ((Real.log (shO k u / dS u) + Real.log (shI k u / dS u)) -
                      Real.log (lS u / dS u)) := Finset.sum_congr rfl fun k hk => by
                        have hk' := Finset.mem_Icc.mp hk
                        rw [hswap k hk'.1 (hk'.2.trans hs_ge_r)]; ring
            _ = _ := by
                rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc,
                  show r + 1 - 2 = r - 1 by omega, Nat.cast_sub (by omega), Nat.cast_one]
        have h2 : ∑ k ∈ Finset.Icc (r + 1) s, (Real.log (shO k u / dS u) + Real.log (shI k u / lS u)) =
            (∑ k ∈ Finset.Icc (r + 1) s, (Real.log (shO k u / dS u) + Real.log (shI k u / dS u))) -
              ((s : ℝ) - (r : ℝ)) * Real.log (lS u / dS u) := by
          calc _ = ∑ k ∈ Finset.Icc (r + 1) s, ((Real.log (shO k u / dS u) + Real.log (shI k u / dS u)) -
                      Real.log (lS u / dS u)) := Finset.sum_congr rfl fun k hk => by
                        have hk' := Finset.mem_Icc.mp hk
                        rw [hswap k (by omega) hk'.2]; ring
            _ = _ := by
                rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc,
                  show s + 1 - (r + 1) = s - r by omega, Nat.cast_sub hs_ge_r]
        rw [h1, h2]; dsimp only [Fval]; linear_combination Real.log (lS u / dS u) * hwt_eq
      calc ∑ u, π u * Fval u
          = ∑ u, π u * (((q : ℝ) / 2) * Real.log (lS u / dS u) +
              (∑ k ∈ Finset.Icc 2 r, (Real.log (shO k u / dS u) + Real.log (shI k u / lS u))) +
              (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc (r + 1) s,
                (Real.log (shO k u / dS u) + Real.log (shI k u / lS u))) :=
              Finset.sum_congr rfl fun u _ => by rw [hpt u]
        _ = _ := by
            simp_rw [mul_add, Finset.sum_add_distrib]
            refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
            · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
            · calc ∑ u, π u * (∑ k ∈ Finset.Icc 2 r, Real.log (shO k u / dS u) + ∑ k ∈ Finset.Icc 2 r, Real.log (shI k u / lS u))
                  = (∑ u, ∑ k ∈ Finset.Icc 2 r, π u * Real.log (shO k u / dS u)) +
                    (∑ u, ∑ k ∈ Finset.Icc 2 r, π u * Real.log (shI k u / lS u)) := by
                      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
                _ = (∑ k ∈ Finset.Icc 2 r, ∑ u, π u * Real.log (shO k u / dS u)) +
                    (∑ k ∈ Finset.Icc 2 r, ∑ u, π u * Real.log (shI k u / lS u)) :=
                      congrArg₂ (· + ·) Finset.sum_comm Finset.sum_comm
            · calc ∑ u, π u * (1 / 2 * (∑ k ∈ Finset.Icc (r + 1) s, Real.log (shO k u / dS u) + ∑ k ∈ Finset.Icc (r + 1) s, Real.log (shI k u / lS u)))
                  = (1 / 2 : ℝ) * ∑ u, (π u * ∑ k ∈ Finset.Icc (r + 1) s, Real.log (shO k u / dS u) + π u * ∑ k ∈ Finset.Icc (r + 1) s, Real.log (shI k u / lS u)) := by
                      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
                _ = (1 / 2 : ℝ) * ((∑ u, ∑ k ∈ Finset.Icc (r + 1) s, π u * Real.log (shO k u / dS u)) +
                    (∑ u, ∑ k ∈ Finset.Icc (r + 1) s, π u * Real.log (shI k u / lS u))) := by
                      congr 1; simp_rw [Finset.sum_add_distrib, Finset.mul_sum]
                _ = (1 / 2 : ℝ) * ((∑ k ∈ Finset.Icc (r + 1) s, ∑ u, π u * Real.log (shO k u / dS u)) +
                    (∑ k ∈ Finset.Icc (r + 1) s, ∑ u, π u * Real.log (shI k u / lS u))) := by
                      rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.Icc (r + 1) s)]
    have hsum1' : 0 ≤ ∑ k ∈ Finset.Icc 2 r,
        ((∑ u, π u * Real.log (shO k u / dS u)) + (∑ u, π u * Real.log (shI k u / lS u))) :=
      Finset.sum_nonneg fun k hk => by
        have hk' := Finset.mem_Icc.mp hk
        exact add_nonneg (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ k)] using hII (k - 1) (by omega) (by omega))
          (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ k)] using hIII (k - 1) (by omega) (by omega))
    have hsum2' : 0 ≤ ∑ k ∈ Finset.Icc (r + 1) s,
        ((∑ u, π u * Real.log (shO k u / dS u)) + (∑ u, π u * Real.log (shI k u / lS u))) :=
      Finset.sum_nonneg fun k hk => by
        have hk' := Finset.mem_Icc.mp hk
        exact add_nonneg (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ k)] using hII (k - 1) (by omega) (by omega))
          (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ k)] using hIII (k - 1) (by omega) (by omega))
    rw [heq_main]
    have : (0 : ℝ) ≤ (q : ℝ) / 2 := by positivity
    linarith [mul_nonneg this hI]
  -- Pick `u ∈ S` with `Fval u ≥ 0` and apply `log t ≤ t - 1` (weighted AM–GM!)!
  obtain ⟨u, hu_nn⟩ : ∃ u : Fin Slen, 0 ≤ Fval u := by
    by_contra hall; push Not at hall
    have hlt : ∑ u : Fin Slen, π u * Fval u < 0 :=
      Finset.sum_neg (fun u _ => mul_neg_of_pos_of_neg (hπ_pos u) (hall u))
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    linarith
  have hlog_le : ∀ t : ℝ, 0 < t → Real.log t ≤ t - 1 := fun t ht => Real.log_le_sub_one_of_pos ht
  have hlin : 0 ≤ (lS u / dS u - 1) +
      (∑ k ∈ Finset.Icc 2 r, ((shO k u / dS u - 1) + (shI k u / dS u - 1))) +
      (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc (r + 1) s, ((shO k u / dS u - 1) + (shI k u / dS u - 1)) := by
    have h1 := hlog_le (lS u / dS u) (div_pos (hlS_pos u) (hdS_pos u))
    have h2 : ∑ k ∈ Finset.Icc 2 r, (Real.log (shO k u / dS u) + Real.log (shI k u / dS u)) ≤
        ∑ k ∈ Finset.Icc 2 r, ((shO k u / dS u - 1) + (shI k u / dS u - 1)) :=
      Finset.sum_le_sum fun k hk => by
        have hk' := Finset.mem_Icc.mp hk
        exact add_le_add (hlog_le _ (div_pos (hshO_pos k (by omega) (hk'.2.trans hs_ge_r) u) (hdS_pos u)))
          (hlog_le _ (div_pos (hshI_pos k (by omega) (hk'.2.trans hs_ge_r) u) (hdS_pos u)))
    have h3 : ∑ k ∈ Finset.Icc (r + 1) s, (Real.log (shO k u / dS u) + Real.log (shI k u / dS u)) ≤
        ∑ k ∈ Finset.Icc (r + 1) s, ((shO k u / dS u - 1) + (shI k u / dS u - 1)) :=
      Finset.sum_le_sum fun k hk => by
        have hk' := Finset.mem_Icc.mp hk
        exact add_le_add (hlog_le _ (div_pos (hshO_pos k (by omega) hk'.2 u) (hdS_pos u)))
          (hlog_le _ (div_pos (hshI_pos k (by omega) hk'.2 u) (hdS_pos u)))
    dsimp only [Fval] at hu_nn; linarith
  -- Multiply by `dS u > 0` and identify the `1`s sum = `q - 1`!
  have hbound : ((q : ℝ) - 1) * dS u ≤
      lS u + (∑ k ∈ Finset.Icc 2 r, (shO k u + shI k u)) +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc (r + 1) s, (shO k u + shI k u) := by
    have hm := mul_le_mul_of_nonneg_left hlin (hdS_pos u).le
    rw [mul_zero] at hm
    have hne := (hdS_pos u).ne'
    have hsimp : dS u * ((lS u / dS u - 1) +
        (∑ k ∈ Finset.Icc 2 r, ((shO k u / dS u - 1) + (shI k u / dS u - 1))) +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc (r + 1) s, ((shO k u / dS u - 1) + (shI k u / dS u - 1))) =
        lS u + (∑ k ∈ Finset.Icc 2 r, (shO k u + shI k u)) +
          (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc (r + 1) s, (shO k u + shI k u) -
          ((q : ℝ) - 1) * dS u := by
      have hc1 : ((Finset.Icc 2 r).card : ℝ) = (r : ℝ) - 1 := by
        rw [Nat.card_Icc, show r + 1 - 2 = r - 1 by omega, Nat.cast_sub (by omega), Nat.cast_one]
      have hc2 : ((Finset.Icc (r + 1) s).card : ℝ) = (s : ℝ) - (r : ℝ) := by
        rw [Nat.card_Icc, show s + 1 - (r + 1) = s - r by omega, Nat.cast_sub hs_ge_r]
      have hsr : (s : ℝ) = (q : ℝ) - (r : ℝ) := by dsimp only [s]; rw [Nat.cast_sub (by omega)]
      have hsum_a : dS u * ∑ k ∈ Finset.Icc 2 r, ((shO k u / dS u - 1) + (shI k u / dS u - 1)) =
          (∑ k ∈ Finset.Icc 2 r, (shO k u + shI k u)) - 2 * ((r : ℝ) - 1) * dS u := by
        rw [Finset.mul_sum]
        calc _ = ∑ k ∈ Finset.Icc 2 r, ((shO k u + shI k u) - 2 * dS u) :=
                  Finset.sum_congr rfl fun k _ => by field_simp [hne]; ring
          _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hc1]; ring
      have hsum_b : dS u * ∑ k ∈ Finset.Icc (r + 1) s, ((shO k u / dS u - 1) + (shI k u / dS u - 1)) =
          (∑ k ∈ Finset.Icc (r + 1) s, (shO k u + shI k u)) - 2 * ((s : ℝ) - (r : ℝ)) * dS u := by
        rw [Finset.mul_sum]
        calc _ = ∑ k ∈ Finset.Icc (r + 1) s, ((shO k u + shI k u) - 2 * dS u) :=
                  Finset.sum_congr rfl fun k _ => by field_simp [hne]; ring
          _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hc2]; ring
      have h0 : dS u * (lS u / dS u - 1) = lS u - dS u := by field_simp [hne]
      have hmid : dS u * ((1 / 2 : ℝ) * ∑ k ∈ Finset.Icc (r + 1) s,
            ((shO k u / dS u - 1) + (shI k u / dS u - 1))) =
          (1 / 2 : ℝ) * (dS u * ∑ k ∈ Finset.Icc (r + 1) s,
            ((shO k u / dS u - 1) + (shI k u / dS u - 1))) := by ring
      rw [mul_add, mul_add, h0, hsum_a, hmid, hsum_b, hsr]
      ring
    linarith
  -- Compare `dS u = ∑_{j ∈ O(emb u)} x_j` (since `S` is closed in `supp(x)`!).
  have hd_eq : ∑ j ∈ D.outNbrs (emb u), x j = dS u := by
    calc ∑ j ∈ D.outNbrs (emb u), x j
        = ∑ j ∈ (DS.outNbrs u).image emb, x j := (Finset.sum_subset (fun j hj => by
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩)
            fun j hj hnot => by
              by_contra hne
              have hj_pos : 0 < x j := lt_of_le_of_ne (hx_nn j) (Ne.symm hne)
              let b : Fin m := eSub.symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_pos⟩⟩
              have hbv : (eSub b).val = j := congrArg Subtype.val (eSub.apply_symm_apply _)
              have hadj : Dsub.adj (eS u).val b = true := by
                dsimp only [Dsub]; rw [hbv]; exact (Finset.mem_filter.mp hj).2
              have hbS : b ∈ S := hS_closed _ (eS u).property b hadj
              let v : Fin Slen := eS.symm ⟨b, hbS⟩
              have hembv : emb v = j := by
                dsimp only [emb, v]
                rw [show (eS (eS.symm ⟨b, hbS⟩)).val = b from congrArg Subtype.val (eS.apply_symm_apply _), hbv]
              exact hnot (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                by dsimp only [DS]; rw [hembv]; exact (Finset.mem_filter.mp hj).2⟩, hembv⟩)).symm
      _ = dS u := Finset.sum_image fun _ _ _ _ h => hemb_inj h
  have hshO1 : shO 1 u = dS u := Finset.sum_congr (by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, OrientedDigraph.outNbrs]
    constructor
    · rintro ⟨w, huw, hwv⟩; change w = v at hwv; subst hwv; exact huw
    · intro h; exact ⟨v, h, rfl⟩) fun _ _ => rfl
  have hshI1 : shI 1 u = lS u := Finset.sum_congr (by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, OrientedDigraph.inNbrs]
    constructor
    · rintro ⟨w, hvw, hwu⟩; change w = u at hwu; subst hwu; exact hvw
    · intro h; exact ⟨u, h, rfl⟩) fun _ _ => rfl
  have hsplit_r_O : (∑ k ∈ Finset.Icc 1 r, shO k u) = dS u + ∑ k ∈ Finset.Icc 2 r, shO k u := by
    rw [← hshO1, ← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)]
    congr 1; congr 1; ext k; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
  have hsplit_r_I : (∑ k ∈ Finset.Icc 1 r, shI k u) = lS u + ∑ k ∈ Finset.Icc 2 r, shI k u := by
    rw [← hshI1, ← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)]
    congr 1; congr 1; ext k; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
  have hsplit_s_O : (∑ k ∈ Finset.Icc 1 s, shO k u) =
      (∑ k ∈ Finset.Icc 1 r, shO k u) + ∑ k ∈ Finset.Icc (r + 1) s, shO k u := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 => by
      have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega)]
    congr 1; ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hsplit_s_I : (∑ k ∈ Finset.Icc 1 s, shI k u) =
      (∑ k ∈ Finset.Icc 1 r, shI k u) + ∑ k ∈ Finset.Icc (r + 1) s, shI k u := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 => by
      have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega)]
    congr 1; ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hO_r := hballO_ge r hs_ge_r u
  have hI_r := hballI_ge r hs_ge_r u
  have hO_s := hballO_ge s le_rfl u
  have hI_s := hballI_ge s le_rfl u
  simp_rw [Finset.sum_add_distrib] at hbound
  refine ⟨emb u, ?_⟩
  rw [compBallMat_mulVec_apply, hd_eq]
  linarith

/-- Corollary (`AG-4A(1)` for `Gbar_q`): every `⌈q/2⌉`-shortcut-free `QFree(q)` digraph satisfies
    `∀ x ∈ Δ_n, ∃ i, (Gbar_q *ᵥ x)_i ≤ 0`! -/
theorem half_radius_shortcutFree_gBar_nonpos {n q : ℕ} (hq : 4 ≤ q) (hn : 0 < n)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe q)
    (hsf : IsShortcutFreeUpTo D (q - q / 2))
    (x : Fin n → ℝ) (hx_nn : ∀ i, 0 ≤ x i) (hx_sum : ∑ i, x i = 1) :
    ∃ i : Fin n, (gBarMat D q).mulVec x i ≤ 0 :=
  shortcutFree_compBall_nonpos hq (by omega) le_rfl hn D hfree hsf x hx_nn hx_sum

/-! ### Part 4 — Self-Contained Kneser's Theorem & 6-Line All-`q` Abelian Cayley Closure (`AG-4B`) -/

section KneserSection

/-- Additive stabilizer (period subgroup) `Stab(S) = {g ∈ G | ∀ x, x ∈ S ↔ x - g ∈ S}`. -/
def addStab {G : Type*} [AddCommGroup G] [DecidableEq G] (S : Finset G) : AddSubgroup G where
  carrier := {g : G | ∀ x : G, x ∈ S ↔ x - g ∈ S}
  zero_mem' := fun x => by simp
  add_mem' := fun {a b} ha hb x => by
    rw [ha x, hb (x - a), show x - a - b = x - (a + b) by abel]
  neg_mem' := fun {a} ha x => by
    rw [show x - -a = x + a by abel, ha (x + a), show x + a - a = x by abel]

private lemma mem_addStab_iff_add {G : Type*} [AddCommGroup G] [DecidableEq G]
    (S : Finset G) (g : G) :
    g ∈ addStab S ↔ ∀ x : G, x ∈ S → x + g ∈ S := by
  constructor
  · intro hg x hx; have := (hg (x + g)).mpr (by simpa using hx); exact this
  · intro h x
    refine ⟨fun hx => ?_, fun hx => by simpa using h (x - g) hx⟩
    -- Finite set: `g` maps `S` into `S` injectively, hence onto `S`.
    have hsub : S.image (· + g) ⊆ S := fun y hy => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy; exact h a ha
    have heq : S.image (· + g) = S := Finset.eq_of_subset_of_card_le hsub
      (by rw [Finset.card_image_of_injective _ (add_left_injective g)])
    have hx' : x ∈ S.image (· + g) := heq.symm ▸ hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx'
    simpa using ha

private noncomputable def addStab_as_finset {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S : Finset G) : Finset G :=
  Finset.univ.filter fun g => g ∈ addStab S

/-- Minkowski sum `A + B` as a `Finset`. -/
def addFinset {G : Type*} [AddCommGroup G] [DecidableEq G] (A B : Finset G) : Finset G :=
  A.biUnion fun a => B.image (a + ·)

@[simp] lemma mem_addFinset {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A B : Finset G} {x : G} :
    x ∈ addFinset A B ↔ ∃ a ∈ A, ∃ b ∈ B, a + b = x := by
  simp only [addFinset, Finset.mem_biUnion, Finset.mem_image]

private lemma addFinset_comm {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) : addFinset A B = addFinset B A := by
  ext x; simp only [mem_addFinset]
  exact ⟨fun ⟨a, ha, b, hb, h⟩ => ⟨b, hb, a, ha, by rw [add_comm]; exact h⟩,
         fun ⟨b, hb, a, ha, h⟩ => ⟨a, ha, b, hb, by rw [add_comm]; exact h⟩⟩

private lemma addFinset_assoc {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B C : Finset G) : addFinset (addFinset A B) C = addFinset A (addFinset B C) := by
  ext x; simp only [mem_addFinset]
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩; exact ⟨a, ha, b + c, ⟨b, hb, c, hc, rfl⟩, by abel⟩
  · rintro ⟨a, ha, _, ⟨b, hb, c, hc, rfl⟩, rfl⟩; exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, c, hc, by abel⟩

private lemma addFinset_subset_addFinset {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A A' B B' : Finset G} (hA : A ⊆ A') (hB : B ⊆ B') :
    addFinset A B ⊆ addFinset A' B' := fun x hx => by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_addFinset.mp hx
  exact mem_addFinset.mpr ⟨a, hA ha, b, hB hb, rfl⟩

/-- `H`-closure `A + H` as a `Finset`. -/
noncomputable def cosetClos {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (H : AddSubgroup G) : Finset G :=
  addFinset A (Finset.univ.filter fun g => g ∈ H)

private lemma mem_cosetClos {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {A : Finset G} {H : AddSubgroup G} {x : G} :
    x ∈ cosetClos A H ↔ ∃ a ∈ A, x - a ∈ H := by
  simp only [cosetClos, mem_addFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨a, ha, h, hh, hx⟩ => ⟨a, ha, by rwa [← hx, add_sub_cancel_left]⟩,
         fun ⟨a, ha, hx⟩ => ⟨a, ha, x - a, hx, by abel⟩⟩

private lemma subset_cosetClos {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (H : AddSubgroup G) : A ⊆ cosetClos A H := fun a ha =>
  mem_cosetClos.mpr ⟨a, ha, by simp [H.zero_mem]⟩

private lemma card_subgrp {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (H : AddSubgroup G) : (Finset.univ.filter fun g => g ∈ H).card = Fintype.card H := by
  rw [← Fintype.card_coe]; refine Fintype.card_congr
    { toFun := fun x => ⟨x.val, (Finset.mem_filter.mp x.property).2⟩
      invFun := fun y => ⟨y.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private lemma card_cosetClos_eq_mul_quot {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (H : AddSubgroup G) :
    (cosetClos A H).card = (Finset.univ.filter fun g => g ∈ H).card *
      (A.image (QuotientAddGroup.mk' H)).card := by
  let Hf : Finset G := Finset.univ.filter fun g => g ∈ H
  have hbij : (cosetClos A H).card =
      ((A.image (QuotientAddGroup.mk' H)).sigma fun _ => Hf).card := by
    let Q := A.image (QuotientAddGroup.mk' H)
    have hrep : ∀ q : G ⧸ H, q ∈ Q → ∃ a ∈ A, QuotientAddGroup.mk' H a = q := fun q hq =>
      Finset.mem_image.mp hq
    let rep : G ⧸ H → G := fun q => if hq : q ∈ Q then (hrep q hq).choose else 0
    have hrep_mem : ∀ q (hq : q ∈ Q), rep q ∈ A ∧ QuotientAddGroup.mk' H (rep q) = q :=
      fun q hq => by simp only [rep, hq, ↓reduceDIte]; exact (hrep q hq).choose_spec
    refine Finset.card_bij
      (fun x _ => (⟨QuotientAddGroup.mk' H x, x - rep (QuotientAddGroup.mk' H x)⟩ : Σ _ : G ⧸ H, G))
      (fun x hx => by
        obtain ⟨a, ha, hxa⟩ := mem_cosetClos.mp hx
        have hq : QuotientAddGroup.mk' H x ∈ Q := by
          have : QuotientAddGroup.mk' H x = QuotientAddGroup.mk' H a :=
            QuotientAddGroup.eq_iff_sub_mem.mpr hxa
          rw [this]; exact Finset.mem_image_of_mem _ ha
        refine Finset.mem_sigma.mpr ⟨hq, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        exact QuotientAddGroup.eq_iff_sub_mem.mp (hrep_mem _ hq).2.symm)
      (fun x1 _ x2 _ heq => by
        have hq := congrArg Sigma.fst heq
        have hd := congrArg Sigma.snd heq
        simp only at hq hd
        rw [hq] at hd; exact sub_left_injective hd)
      (fun ⟨q, h⟩ hs => by
        obtain ⟨hq, hh⟩ := Finset.mem_sigma.mp hs
        have hh' : h ∈ H := (Finset.mem_filter.mp hh).2
        refine ⟨rep q + h, mem_cosetClos.mpr ⟨rep q, (hrep_mem q hq).1, by simpa using hh'⟩, ?_⟩
        have hqeq : QuotientAddGroup.mk' H (rep q + h) = q := by
          rw [map_add, (hrep_mem q hq).2, show QuotientAddGroup.mk' H h = 0 from (QuotientAddGroup.eq_zero_iff h).mpr hh', add_zero]
        refine Sigma.ext hqeq ?_
        have hheq : rep q + h - rep (QuotientAddGroup.mk' H (rep q + h)) = h := by
          rw [hqeq]; abel
        exact heq_of_eq hheq)
  rw [hbij, Finset.card_sigma, Finset.sum_const, smul_eq_mul, mul_comm]

/-- For `H = addStab S`, `cosetClos S H = S`. -/
private lemma cosetClos_eq_self_of_le_stab {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {S : Finset G} {H : AddSubgroup G} (hH : H ≤ addStab S) :
    cosetClos S H = S := by
  ext x; refine ⟨fun hx => ?_, fun hx => subset_cosetClos S H hx⟩
  obtain ⟨a, ha, hxa⟩ := mem_cosetClos.mp hx
  have := (hH hxa x).mpr (by simpa using ha); exact this

/-- Elementary `(c₁, c₂, a, b)` intersection count lemma for the `d₁₂` step in Kneser's theorem! -/
private lemma d12_from_kneser_aux {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A1 B1 A2 B2 : Finset G) (_hA1 : A1.Nonempty) (_hB1 : B1.Nonempty)
    (_hA2 : A2.Nonempty) (_hB2 : B2.Nonempty)
    (hS12_lt : (addFinset A1 B1 ∪ addFinset A2 B2).card < Fintype.card G)
    (hK1_thm : (addFinset A1 B1).card + (Finset.univ.filter fun g => g ∈ addStab (addFinset A1 B1)).card ≥
      (cosetClos A1 (addStab (addFinset A1 B1))).card +
      (cosetClos B1 (addStab (addFinset A1 B1))).card)
    (hK2_thm : (addFinset A2 B2).card + (Finset.univ.filter fun g => g ∈ addStab (addFinset A2 B2)).card ≥
      (cosetClos A2 (addStab (addFinset A2 B2))).card +
      (cosetClos B2 (addStab (addFinset A2 B2))).card)
    (haper : addStab (addFinset A1 B1 ∪ addFinset A2 B2) = ⊥) :
    Fintype.card G + (addFinset A1 B1 ∪ addFinset A2 B2).card + 1 ≥
      A1.card + B1.card + A2.card + B2.card := by
  let S1 := addFinset A1 B1; let S2 := addFinset A2 B2; let S12 := S1 ∪ S2
  let K1 := addStab S1; let K2 := addStab S2; let M := K1 ⊓ K2
  let C1 := Finset.univ \ S1; let C2 := Finset.univ \ S2; let C12 := Finset.univ \ S12
  have hC12_eq : C12 = C1 ∩ C2 := by ext x; simp [C12, C1, C2, S12]
  have hC12_ne : C12.Nonempty := Finset.card_pos.mp (by
    change 0 < (Finset.univ \ S12).card
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    change S12.card < Fintype.card G at hS12_lt; omega)
  have hC1_ne : C1.Nonempty := hC12_ne.mono (hC12_eq ▸ Finset.inter_subset_left)
  have hC2_ne : C2.Nonempty := hC12_ne.mono (hC12_eq ▸ Finset.inter_subset_right)
  have hK1_C1 : K1 ≤ addStab C1 := fun g hg x => by
    simp only [C1, Finset.mem_sdiff, Finset.mem_univ, true_and]; exact not_congr (hg x)
  have hK2_C2 : K2 ≤ addStab C2 := fun g hg x => by
    simp only [C2, Finset.mem_sdiff, Finset.mem_univ, true_and]; exact not_congr (hg x)
  let c1 := (C1.image (QuotientAddGroup.mk' K1)).card
  let c2 := (C2.image (QuotientAddGroup.mk' K2)).card
  let k1f := Finset.univ.filter fun g : G => g ∈ K1
  let k2f := Finset.univ.filter fun g : G => g ∈ K2
  let mf := Finset.univ.filter fun g : G => g ∈ M
  have hc1_pos : 1 ≤ c1 := Finset.card_pos.mpr (hC1_ne.image _)
  have hc2_pos : 1 ≤ c2 := Finset.card_pos.mpr (hC2_ne.image _)
  have hm_pos : 1 ≤ mf.card := Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, M.zero_mem⟩⟩
  have hC1_card : C1.card = k1f.card * c1 := by
    have := card_cosetClos_eq_mul_quot C1 K1; rwa [cosetClos_eq_self_of_le_stab hK1_C1] at this
  have hC2_card : C2.card = k2f.card * c2 := by
    have := card_cosetClos_eq_mul_quot C2 K2; rwa [cosetClos_eq_self_of_le_stab hK2_C2] at this
  have hM_le1 : M ≤ K1 := inf_le_left
  have hM_le2 : M ≤ K2 := inf_le_right
  have hM_C12 : M ≤ addStab C12 := fun g hg x => by
    rw [hC12_eq, Finset.mem_inter, Finset.mem_inter]
    exact and_congr (hK1_C1 (hM_le1 hg) x) (hK2_C2 (hM_le2 hg) x)
  have hC12_card : C12.card = mf.card * (C12.image (QuotientAddGroup.mk' M)).card := by
    have := card_cosetClos_eq_mul_quot C12 M; rwa [cosetClos_eq_self_of_le_stab hM_C12] at this
  -- Index `a = [K1 : M]`, `b = [K2 : M]`:
  let a := (k1f.image (QuotientAddGroup.mk' M)).card
  let b := (k2f.image (QuotientAddGroup.mk' M)).card
  have ha_pos : 1 ≤ a := Finset.card_pos.mpr ⟨QuotientAddGroup.mk' M 0,
    Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K1.zero_mem⟩)⟩
  have hb_pos : 1 ≤ b := Finset.card_pos.mpr ⟨QuotientAddGroup.mk' M 0,
    Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K2.zero_mem⟩)⟩
  have hk1_eq : k1f.card = mf.card * a := by
    have hcl : cosetClos k1f M = k1f := cosetClos_eq_self_of_le_stab fun g hg x => by
      simp only [k1f, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hx => K1.sub_mem hx (hM_le1 hg), fun hx => by
        simpa using K1.add_mem hx (hM_le1 hg)⟩
    have := card_cosetClos_eq_mul_quot k1f M; rwa [hcl] at this
  have hk2_eq : k2f.card = mf.card * b := by
    have hcl : cosetClos k2f M = k2f := cosetClos_eq_self_of_le_stab fun g hg x => by
      simp only [k2f, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hx => K2.sub_mem hx (hM_le2 hg), fun hx => by
        simpa using K2.add_mem hx (hM_le2 hg)⟩
    have := card_cosetClos_eq_mul_quot k2f M; rwa [hcl] at this
  -- Also `M = ⊥` since `M ≤ addStab C12 = addStab S12 = ⊥`!
  have hM_bot : M = ⊥ := le_antisymm (by
    rw [← haper]; intro g hg x
    have := hM_C12 hg x
    simp only [C12, Finset.mem_sdiff, Finset.mem_univ, true_and] at this
    exact not_iff_not.mp this) bot_le
  have hmf_eq1 : mf.card = 1 := by
    rw [show mf = {0} by ext g; simp [mf, hM_bot, AddSubgroup.mem_bot]]; simp
  -- Bound `r = |C12.image mk' M| ≤ min(c1 * c2, c1 * a, c2 * b)`!
  let r := (C12.image (QuotientAddGroup.mk' M)).card
  have hmap_pair : ∀ x ∈ C12, ∃ p ∈ (C1.image (QuotientAddGroup.mk' K1)) ×ˢ
      (C2.image (QuotientAddGroup.mk' K2)),
      p = (QuotientAddGroup.mk' K1 x, QuotientAddGroup.mk' K2 x) := fun x hx => by
    rw [hC12_eq, Finset.mem_inter] at hx
    exact ⟨_, Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx.1, Finset.mem_image_of_mem _ hx.2⟩, rfl⟩
  have hr_le_c1c2 : r ≤ c1 * c2 := by
    have hinj : ∀ q1 ∈ C12.image (QuotientAddGroup.mk' M),
        ∀ q2 ∈ C12.image (QuotientAddGroup.mk' M),
        QuotientAddGroup.map M K1 (AddMonoidHom.id G) (fun _ h => hM_le1 h) q1 =
        QuotientAddGroup.map M K1 (AddMonoidHom.id G) (fun _ h => hM_le1 h) q2 →
        QuotientAddGroup.map M K2 (AddMonoidHom.id G) (fun _ h => hM_le2 h) q1 =
        QuotientAddGroup.map M K2 (AddMonoidHom.id G) (fun _ h => hM_le2 h) q2 → q1 = q2 := by
      intro q1 hq1 q2 hq2 h1 h2
      obtain ⟨x1, _, rfl⟩ := Finset.mem_image.mp hq1
      obtain ⟨x2, _, rfl⟩ := Finset.mem_image.mp hq2
      have h1' : (x1 : G ⧸ K1) = (x2 : G ⧸ K1) := h1
      have h2' : (x1 : G ⧸ K2) = (x2 : G ⧸ K2) := h2
      change (x1 : G ⧸ M) = (x2 : G ⧸ M)
      rw [QuotientAddGroup.eq_iff_sub_mem]
      exact ⟨QuotientAddGroup.eq_iff_sub_mem.mp h1',
             QuotientAddGroup.eq_iff_sub_mem.mp h2'⟩
    have hf : (C12.image (QuotientAddGroup.mk' M)).card ≤
        ((C1.image (QuotientAddGroup.mk' K1)) ×ˢ (C2.image (QuotientAddGroup.mk' K2))).card :=
      Finset.card_le_card_of_injOn
        (fun q => (QuotientAddGroup.map M K1 (AddMonoidHom.id G) (fun _ h => hM_le1 h) q,
                   QuotientAddGroup.map M K2 (AddMonoidHom.id G) (fun _ h => hM_le2 h) q))
        (fun q hq => by
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
          rw [hC12_eq, Finset.mem_inter] at hx
          refine Finset.mem_product.mpr ⟨?_, ?_⟩
          · exact Finset.mem_image_of_mem (QuotientAddGroup.mk' K1) hx.1
          · exact Finset.mem_image_of_mem (QuotientAddGroup.mk' K2) hx.2)
        (fun q1 h1 q2 h2 heq => hinj q1 h1 q2 h2 (congrArg Prod.fst heq) (congrArg Prod.snd heq))
    simpa [r, c1, c2, Finset.card_product] using hf
  have hr_le_c1a : r ≤ c1 * a := by
    have hle : C12.card ≤ C1.card := Finset.card_le_card (hC12_eq ▸ Finset.inter_subset_left)
    rw [hC12_card, hC1_card, hk1_eq, mul_assoc, mul_comm a c1] at hle
    exact Nat.le_of_mul_le_mul_left hle hm_pos
  have hr_le_c2b : r ≤ c2 * b := by
    have hle : C12.card ≤ C2.card := Finset.card_le_card (hC12_eq ▸ Finset.inter_subset_right)
    rw [hC12_card, hC2_card, hk2_eq, mul_assoc, mul_comm b c2] at hle
    exact Nat.le_of_mul_le_mul_left hle hm_pos
  -- Core 3-line arithmetic inequality: `r ≤ (c1 - 1) * a + (c2 - 1) * b + 1`!
  have hmain_nat : r ≤ (c1 - 1) * a + (c2 - 1) * b + 1 := by
    by_cases h1 : c1 ≤ b
    · calc r ≤ c1 * c2 := hr_le_c1c2
        _ = (c1 - 1) * 1 + (c2 - 1) * c1 + 1 := by zify [hc1_pos, hc2_pos]; ring
        _ ≤ (c1 - 1) * a + (c2 - 1) * b + 1 := by
            have := Nat.mul_le_mul_left (c1 - 1) ha_pos
            have := Nat.mul_le_mul_left (c2 - 1) h1
            omega
    · by_cases h2 : c2 ≤ a
      · calc r ≤ c1 * c2 := hr_le_c1c2
          _ = (c1 - 1) * c2 + (c2 - 1) * 1 + 1 := by zify [hc1_pos, hc2_pos]; ring
          _ ≤ (c1 - 1) * a + (c2 - 1) * b + 1 := by
              have := Nat.mul_le_mul_left (c1 - 1) h2
              have := Nat.mul_le_mul_left (c2 - 1) hb_pos
              omega
      · have h2' : a ≤ c2 - 1 := by omega
        have heq_ca : c1 * a = (c1 - 1) * a + a := by
          rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left a hc1_pos)]
        have hab' : a ≤ (c2 - 1) * b := by
          have := Nat.mul_le_mul h2' hb_pos; simpa using this
        omega
  -- Convert to `C12.card - 1 ≤ (C1.card - k1f.card) + (C2.card - k2f.card)`!
  have hC_ineq : C12.card - 1 ≤ (C1.card - k1f.card) + (C2.card - k2f.card) := by
    rw [hC12_card, hmf_eq1, one_mul, hC1_card, hC2_card, hk1_eq, hk2_eq, hmf_eq1, one_mul, one_mul]
    have h1 : a * c1 - a = (c1 - 1) * a := by rw [mul_comm, Nat.sub_mul, one_mul]
    have h2 : b * c2 - b = (c2 - 1) * b := by rw [mul_comm, Nat.sub_mul, one_mul]
    omega
  have hA1B1 : A1.card + B1.card ≤ S1.card + k1f.card := by
    have h1 := Finset.card_le_card (subset_cosetClos A1 K1)
    have h2 := Finset.card_le_card (subset_cosetClos B1 K1)
    have hk1_eq' : (Finset.univ.filter fun g => g ∈ addStab (addFinset A1 B1)).card = k1f.card := by
      convert rfl
    have hK1' : S1.card + k1f.card ≥ (cosetClos A1 K1).card + (cosetClos B1 K1).card := by
      convert hK1_thm
    omega
  have hA2B2 : A2.card + B2.card ≤ S2.card + k2f.card := by
    have h1 := Finset.card_le_card (subset_cosetClos A2 K2)
    have h2 := Finset.card_le_card (subset_cosetClos B2 K2)
    have hK2' : S2.card + k2f.card ≥ (cosetClos A2 K2).card + (cosetClos B2 K2).card := by
      convert hK2_thm
    omega
  have hS1_c : S1.card + C1.card = Fintype.card G := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S1)
    simpa [C1, Finset.card_univ, add_comm] using this
  have hS2_c : S2.card + C2.card = Fintype.card G := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S2)
    simpa [C2, Finset.card_univ, add_comm] using this
  have hS12_c : S12.card + C12.card = Fintype.card G := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S12)
    simpa [C12, Finset.card_univ, add_comm] using this
  have hk1_le : k1f.card ≤ C1.card := by rw [hC1_card]; exact Nat.le_mul_of_pos_right _ hc1_pos
  have hk2_le : k2f.card ≤ C2.card := by rw [hC2_card]; exact Nat.le_mul_of_pos_right _ hc2_pos
  have hC12_pos : 1 ≤ C12.card := Finset.card_pos.mpr hC12_ne
  change Fintype.card G + S12.card + 1 ≥ A1.card + B1.card + A2.card + B2.card
  omega

/-- Extracted Subcase B2 helper for Kneser's theorem (keeps `kneser_add` context small & fast). -/
private lemma kneser_subcase_B2_aux {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (H H' : AddSubgroup G) (hH'_le : H' ≤ H)
    (A1 B1 A2 B2 : Finset G) (a b : G)
    (hA1_ne : A1.Nonempty) (hB1_ne : B1.Nonempty) (hA2_ne : A2.Nonempty) (hB2_ne : B2.Nonempty)
    (hA1_cos : ∀ u ∈ A1, u - a ∈ H) (hB1_cos : ∀ v ∈ B1, v - b ∈ H)
    (hA2_cos : ∀ u ∈ A2, u - b ∈ H) (hB2_cos : ∀ v ∈ B2, v - a ∈ H)
    (hH'_eq : H' = addStab (addFinset A1 B1 ∪ addFinset A2 B2))
    (hT_lt : (addFinset A1 B1 ∪ addFinset A2 B2).card < Fintype.card H)
    (hK_Q : ∀ (U V : Finset (H ⧸ H'.addSubgroupOf H)),
      U.Nonempty → V.Nonempty →
      (addFinset U V).card < Fintype.card H →
      U.card ≤ max A1.card A2.card →
      (addFinset U V).card + (Finset.univ.filter fun g => g ∈ addStab (addFinset U V)).card ≥
        (cosetClos U (addStab (addFinset U V))).card +
        (cosetClos V (addStab (addFinset U V))).card) :
    Fintype.card H + (addFinset A1 B1 ∪ addFinset A2 B2).card +
      (Finset.univ.filter fun g : G => g ∈ H').card ≥
      (cosetClos (A1 ∪ B2) H').card + (cosetClos (A2 ∪ B1) H').card := by
  let T := addFinset A1 B1 ∪ addFinset A2 B2
  have hT_cos : ∀ t ∈ T, t - (a + b) ∈ H := fun t ht => by
    rcases Finset.mem_union.mp ht with h1 | h2
    · obtain ⟨u, hu, v, hv, rfl⟩ := mem_addFinset.mp h1
      have := H.add_mem (hA1_cos u hu) (hB1_cos v hv)
      simpa [add_sub_add_comm] using this
    · obtain ⟨u, hu, v, hv, rfl⟩ := mem_addFinset.mp h2
      have := H.add_mem (hA2_cos u hu) (hB2_cos v hv)
      simpa [show u + v - (a + b) = (u - b) + (v - a) by abel] using this
  let A1h : Finset H := Finset.univ.filter fun g : H => a + g.val ∈ A1
  let B1h : Finset H := Finset.univ.filter fun g : H => b + g.val ∈ B1
  let A2h : Finset H := Finset.univ.filter fun g : H => b + g.val ∈ A2
  let B2h : Finset H := Finset.univ.filter fun g : H => a + g.val ∈ B2
  let H's : AddSubgroup H := H'.addSubgroupOf H
  let Q := H ⧸ H's
  let π := QuotientAddGroup.mk' H's
  let qA1 := A1h.image π; let qB1 := B1h.image π
  let qA2 := A2h.image π; let qB2 := B2h.image π
  have hH'_sub_card : (Finset.univ.filter fun g : H => g ∈ H's).card =
      (Finset.univ.filter fun g : G => g ∈ H').card :=
    Finset.card_bij (fun g _ => g.val)
      (fun g hg => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hg).2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun g hg => ⟨⟨g, hH'_le (Finset.mem_filter.mp hg).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hg).2⟩, rfl⟩)
  let Th : Finset H := Finset.univ.filter fun g : H => a + b + g.val ∈ T
  have hq_T_eq : addFinset qA1 qB1 ∪ addFinset qA2 qB2 = Th.image π := by
    ext q; simp only [Finset.mem_union, mem_addFinset, Finset.mem_image, qA1, qB1, qA2, qB2,
      A1h, B1h, A2h, B2h, Th, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩ | ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩)
      · exact ⟨x + y, mem_addFinset.mpr ⟨a + x.val, hx, b + y.val, hy, by
          show a + x.val + (b + y.val) = a + b + (x.val + y.val); abel⟩ |> Finset.mem_union_left _, map_add π x y⟩
      · exact ⟨x + y, mem_addFinset.mpr ⟨b + x.val, hx, a + y.val, hy, by
          show b + x.val + (a + y.val) = a + b + (x.val + y.val); abel⟩ |> Finset.mem_union_right _, map_add π x y⟩
    · rintro ⟨g, hg, rfl⟩
      rcases Finset.mem_union.mp hg with h1 | h2
      · obtain ⟨u, hu, v, hv, huv⟩ := mem_addFinset.mp h1
        let x : H := ⟨u - a, hA1_cos u hu⟩
        let y : H := ⟨v - b, hB1_cos v hv⟩
        have hxy : x + y = g := Subtype.ext (by
          show u - a + (v - b) = g.val
          have : a + b + g.val = u + v := huv.symm
          rw [show u - a + (v - b) = u + v - (a + b) by abel, ← this]; abel)
        exact Or.inl ⟨π x, ⟨x, by simpa [x] using hu, rfl⟩,
          π y, ⟨y, by simpa [y] using hv, rfl⟩, by rw [← map_add, hxy]⟩
      · obtain ⟨u, hu, v, hv, huv⟩ := mem_addFinset.mp h2
        let x : H := ⟨u - b, hA2_cos u hu⟩
        let y : H := ⟨v - a, hB2_cos v hv⟩
        have hxy : x + y = g := Subtype.ext (by
          show u - b + (v - a) = g.val
          have : a + b + g.val = u + v := huv.symm
          rw [show u - b + (v - a) = u + v - (a + b) by abel, ← this]; abel)
        exact Or.inr ⟨π x, ⟨x, by simpa [x] using hu, rfl⟩,
          π y, ⟨y, by simpa [y] using hv, rfl⟩, by rw [← map_add, hxy]⟩
  have hTh_card : Th.card = T.card :=
    Finset.card_bij (fun g _ => a + b + g.val)
      (fun g hg => (Finset.mem_filter.mp hg).2)
      (fun _ _ _ _ h => Subtype.ext (add_left_cancel h))
      (fun t ht => ⟨⟨t - (a + b), hT_cos t ht⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, show a + b + (t - (a + b)) ∈ T by simpa using ht⟩,
        by show a + b + (t - (a + b)) = t; abel⟩)
  have hTh_stab : H's ≤ addStab Th := fun g hg x => by
    have hg' : g.val ∈ addStab T := hH'_eq ▸ hg
    simp only [Th, Finset.mem_filter, Finset.mem_univ, true_and]
    have := hg' (a + b + x.val)
    simpa [add_sub_assoc] using this
  have hT_mul : T.card = (Finset.univ.filter fun g : G => g ∈ H').card *
      (addFinset qA1 qB1 ∪ addFinset qA2 qB2).card := by
    rw [← hTh_card, hq_T_eq, ← hH'_sub_card]
    have := card_cosetClos_eq_mul_quot Th H's
    rwa [cosetClos_eq_self_of_le_stab hTh_stab] at this
  have hH_mul : Fintype.card H = (Finset.univ.filter fun g : G => g ∈ H').card * Fintype.card Q := by
    have := card_cosetClos_eq_mul_quot (Finset.univ : Finset H) H's
    have hcl : cosetClos (Finset.univ : Finset H) H's = Finset.univ := by
      ext x; exact ⟨fun _ => Finset.mem_univ _, fun hx => subset_cosetClos _ _ hx⟩
    have hsurj : Finset.univ.image π = (Finset.univ : Finset Q) := by
      ext q; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact QuotientAddGroup.induction_on q fun g => ⟨g, rfl⟩
    rw [hcl, Finset.card_univ, hsurj, Finset.card_univ, hH'_sub_card] at this
    exact this
  have hq_T_lt : (addFinset qA1 qB1 ∪ addFinset qA2 qB2).card < Fintype.card Q := by
    have hpos : 0 < (Finset.univ.filter fun g : G => g ∈ H').card :=
      Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, H'.zero_mem⟩⟩
    exact Nat.lt_of_mul_lt_mul_left (by rw [← hT_mul, ← hH_mul]; exact hT_lt)
  have hq_aper : addStab (addFinset qA1 qB1 ∪ addFinset qA2 qB2) = ⊥ := by
    ext q; refine QuotientAddGroup.induction_on q fun g => ?_
    simp only [AddSubgroup.mem_bot, QuotientAddGroup.eq_zero_iff]
    refine ⟨fun hg => ?_, fun hg q2 => by rw [(QuotientAddGroup.eq_zero_iff g).mpr hg, sub_zero]⟩
    have hmem : ∀ y : H, π y ∈ Th.image π ↔ y ∈ Th := fun y => by
      refine ⟨fun hy => ?_, fun hy => Finset.mem_image_of_mem π hy⟩
      obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp hy
      have hdiff : y - z ∈ H's := QuotientAddGroup.eq_iff_sub_mem.mp hzy.symm
      exact (hTh_stab hdiff y).mpr (by simpa using hz)
    change g.val ∈ H'
    rw [hH'_eq]
    intro x
    change x ∈ T ↔ x - g.val ∈ T
    by_cases hxH : x - (a + b) ∈ H
    · let y : H := ⟨x - (a + b), hxH⟩
      have h1 : x ∈ T ↔ y ∈ Th := by
        simp only [Th, Finset.mem_filter, Finset.mem_univ, true_and, y, add_sub_cancel]
      have h2 : x - g.val ∈ T ↔ y - g ∈ Th := by
        simp only [Th, Finset.mem_filter, Finset.mem_univ, true_and, y]
        change x - g.val ∈ T ↔ a + b + (x - (a + b) - g.val) ∈ T
        rw [show a + b + (x - (a + b) - g.val) = x - g.val by abel]
      rw [h1, h2, ← hmem y, ← hmem (y - g), map_sub]
      change π y ∈ Th.image π ↔ π y - π g ∈ Th.image π
      rw [← hq_T_eq]; exact hg (π y)
    · have hx1 : x ∉ T := fun ht => hxH (hT_cos x ht)
      have hx2 : x - g.val ∉ T := fun ht => hxH (by
        have h := H.add_mem (hT_cos (x - g.val) ht) g.property
        rwa [show x - g.val - (a + b) + g.val = x - (a + b) by abel] at h)
      exact iff_of_false hx1 hx2
  have hshift_ne : ∀ (U : Finset G) (c : G), U.Nonempty → (∀ u ∈ U, u - c ∈ H) →
      (Finset.univ.filter fun g : H => c + g.val ∈ U).Nonempty := fun U c ⟨u, hu⟩ hU =>
    ⟨⟨u - c, hU u hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hu⟩⟩
  have hqA1_le : qA1.card ≤ max A1.card A2.card := by
    refine le_trans ?_ (le_max_left _ _)
    calc qA1.card ≤ A1h.card := Finset.card_image_le
      _ = A1.card := Finset.card_bij (fun g _ => a + g.val)
          (fun g hg => (Finset.mem_filter.mp hg).2)
          (fun _ _ _ _ h => Subtype.ext (add_left_cancel h))
          (fun u hu => ⟨⟨u - a, hA1_cos u hu⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hu⟩, by show a + (u - a) = u; abel⟩)
  have hqA2_le : qA2.card ≤ max A1.card A2.card := by
    refine le_trans ?_ (le_max_right _ _)
    calc qA2.card ≤ A2h.card := Finset.card_image_le
      _ = A2.card := Finset.card_bij (fun g _ => b + g.val)
          (fun g hg => (Finset.mem_filter.mp hg).2)
          (fun _ _ _ _ h => Subtype.ext (add_left_cancel h))
          (fun u hu => ⟨⟨u - b, hA2_cos u hu⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hu⟩, by show b + (u - b) = u; abel⟩)
  have hQ_le_H : Fintype.card Q ≤ Fintype.card H := by
    have hpos : 1 ≤ (Finset.univ.filter fun g : G => g ∈ H').card :=
      Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, H'.zero_mem⟩⟩
    rw [hH_mul]; exact Nat.le_mul_of_pos_left _ hpos
  have hq_d12 := d12_from_kneser_aux qA1 qB1 qA2 qB2
    ((hshift_ne A1 a hA1_ne hA1_cos).image π)
    ((hshift_ne B1 b hB1_ne hB1_cos).image π)
    ((hshift_ne A2 b hA2_ne hA2_cos).image π)
    ((hshift_ne B2 a hB2_ne hB2_cos).image π)
    hq_T_lt
    (hK_Q qA1 qB1 ((hshift_ne A1 a hA1_ne hA1_cos).image π)
      ((hshift_ne B1 b hB1_ne hB1_cos).image π)
      (lt_of_le_of_lt (Finset.card_le_card Finset.subset_union_left) (lt_of_lt_of_le hq_T_lt hQ_le_H)) hqA1_le)
    (hK_Q qA2 qB2 ((hshift_ne A2 b hA2_ne hA2_cos).image π)
      ((hshift_ne B2 a hB2_ne hB2_cos).image π)
      (lt_of_le_of_lt (Finset.card_le_card Finset.subset_union_right) (lt_of_lt_of_le hq_T_lt hQ_le_H)) hqA2_le)
    hq_aper
  have hcl_shift : ∀ (U V : Finset G) (c : G), (∀ w ∈ U, w - c ∈ H) → (∀ w ∈ V, w - c ∈ H) →
      (cosetClos (U ∪ V) H').card =
        (Finset.univ.filter fun g : G => g ∈ H').card *
          (((Finset.univ.filter fun g : H => c + g.val ∈ U).image π) ∪
           ((Finset.univ.filter fun g : H => c + g.val ∈ V).image π)).card := by
    intro U V c hU hV
    let Uh : Finset H := Finset.univ.filter fun g : H => c + g.val ∈ U
    let Vh : Finset H := Finset.univ.filter fun g : H => c + g.val ∈ V
    have hcard_sh : (cosetClos (U ∪ V) H').card = (cosetClos (Uh ∪ Vh) H's).card :=
      Finset.card_bij
        (fun x hx => ⟨x - c, by
          obtain ⟨w, hw, hxw⟩ := mem_cosetClos.mp hx
          have hwc : w - c ∈ H := by
            rcases Finset.mem_union.mp hw with h1 | h2; exact hU w h1; exact hV w h2
          have := H.add_mem (hH'_le hxw) hwc; simpa [sub_add_sub_cancel] using this⟩)
        (fun x hx => by
          obtain ⟨w, hw, hxw⟩ := mem_cosetClos.mp hx
          have hwc : w - c ∈ H := by
            rcases Finset.mem_union.mp hw with h1 | h2; exact hU w h1; exact hV w h2
          refine mem_cosetClos.mpr ⟨⟨w - c, hwc⟩, ?_,
            show x - c - (w - c) ∈ H' by rw [sub_sub_sub_cancel_right]; exact hxw⟩
          simp only [Finset.mem_union, Uh, Vh, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases Finset.mem_union.mp hw with h1 | h2
          · exact Or.inl (by simpa using h1)
          · exact Or.inr (by simpa using h2))
        (fun x1 _ x2 _ h => sub_left_injective (congrArg Subtype.val h))
        (fun g hg => by
          obtain ⟨w, hw, hgw⟩ := mem_cosetClos.mp hg
          refine ⟨c + g.val, mem_cosetClos.mpr ⟨c + w.val, ?_, ?_⟩,
            Subtype.ext (by show c + g.val - c = g.val; abel)⟩
          · simp only [Finset.mem_union, Uh, Vh, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
            exact hw
          · rw [add_sub_add_left_eq_sub]; exact hgw)
    rw [hcard_sh, card_cosetClos_eq_mul_quot, hH'_sub_card, Finset.image_union]
  have hcl_eq_a := hcl_shift A1 B2 a hA1_cos hB2_cos
  have hcl_eq_b := hcl_shift A2 B1 b hA2_cos hB1_cos
  have hu1 : (qA1 ∪ qB2).card ≤ qA1.card + qB2.card := Finset.card_union_le _ _
  have hu2 : (qA2 ∪ qB1).card ≤ qA2.card + qB1.card := Finset.card_union_le _ _
  rw [hH_mul, hT_mul, hcl_eq_a, hcl_eq_b]
  have hsum_q : (qA1 ∪ qB2).card + (qA2 ∪ qB1).card ≤
      Fintype.card Q + (addFinset qA1 qB1 ∪ addFinset qA2 qB2).card + 1 := by
    change Fintype.card Q + (addFinset qA1 qB1 ∪ addFinset qA2 qB2).card + 1 ≥
      qA1.card + qB1.card + qA2.card + qB2.card at hq_d12
    omega
  have hmul := Nat.mul_le_mul_left (Finset.univ.filter fun g : G => g ∈ H').card hsum_q
  linarith

/-- **Kneser's Addition Theorem (Self-Contained Proof in Arbitrary Universe):**
    For every finite additive commutative group `G` and nonempty `A, B : Finset G`,
    putting `H := addStab (addFinset A B)`,
    `|A + B| + |H| ≥ |A + H| + |B + H|`. -/
theorem kneser_add.{u} : ∀ (m : ℕ) {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A B : Finset G), A.Nonempty → B.Nonempty → (addFinset A B).card + A.card ≤ m →
    (addFinset A B).card + (Finset.univ.filter fun g : G => g ∈ addStab (addFinset A B)).card ≥
      (cosetClos A (addStab (addFinset A B))).card +
      (cosetClos B (addStab (addFinset A B))).card := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G _ _ _ A B hA hB hm
    let S := addFinset A B
    let K := addStab S
    have hS_ne : S.Nonempty := by
      obtain ⟨a, ha⟩ := hA; obtain ⟨b, hb⟩ := hB
      exact ⟨a + b, mem_addFinset.mpr ⟨a, ha, b, hb, rfl⟩⟩
    have hS_card_pos : 1 ≤ S.card := Finset.card_pos.mpr hS_ne
    have hA_card_pos : 1 ≤ A.card := Finset.card_pos.mpr hA
    have hB_card_pos : 1 ≤ B.card := Finset.card_pos.mpr hB
    -- Case 1: `|A| = 1` or `|B| = 1`.
    by_cases hA1 : A.card = 1
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hA1
      have hB_eq : S = B.image (a + ·) := by
        ext x; simp only [S, mem_addFinset, Finset.mem_singleton, Finset.mem_image, exists_eq_left]
      have hK_eq : K = addStab B := by
        ext g; simp only [K, hB_eq, addStab, AddSubgroup.mem_mk, AddSubsemigroup.mem_mk,
          AddSubmonoid.mem_mk, Set.mem_ofPred_eq, Finset.mem_image]
        constructor
        · intro h x; have := h (a + x)
          simpa [add_sub_assoc] using this
        · intro h x
          constructor
          · rintro ⟨b, hb, rfl⟩; refine ⟨b - g, (h b).mp hb, by abel⟩
          · rintro ⟨b, hb, heq⟩; refine ⟨b + g, (mem_addStab_iff_add B g).mp h b hb, by
              rw [show a + (b + g) = a + b + g by abel, heq]; abel⟩
      have hclA : (cosetClos {a} K).card = (Finset.univ.filter fun g => g ∈ K).card := by
        rw [card_cosetClos_eq_mul_quot]; simp
      have hclB : (cosetClos B K).card = B.card := by
        rw [hK_eq]; exact congrArg Finset.card (cosetClos_eq_self_of_le_stab le_rfl)
      have hSc : S.card = B.card := by rw [hB_eq, Finset.card_image_of_injective _ (add_right_injective a)]
      change S.card + (Finset.univ.filter fun g : G => g ∈ K).card ≥ (cosetClos {a} K).card + (cosetClos B K).card
      omega
    by_cases hB1 : B.card = 1
    · obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hB1
      have hA_eq : S = A.image (· + b) := by
        ext x; simp only [S, mem_addFinset, Finset.mem_singleton, Finset.mem_image]
        exact ⟨fun ⟨a, ha, _, rfl, h⟩ => ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, b, rfl, h⟩⟩
      have hK_eq : K = addStab A := by
        ext g; simp only [K, hA_eq, addStab, AddSubgroup.mem_mk, AddSubsemigroup.mem_mk,
          AddSubmonoid.mem_mk, Set.mem_ofPred_eq, Finset.mem_image]
        constructor
        · intro h x; have := h (x + b)
          simpa [add_sub_right_comm] using this
        · intro h x
          constructor
          · rintro ⟨a, ha, rfl⟩; refine ⟨a - g, (h a).mp ha, by abel⟩
          · rintro ⟨a, ha, heq⟩; refine ⟨a + g, (mem_addStab_iff_add A g).mp h a ha, by
              rw [show a + g + b = a + b + g by abel, heq]; abel⟩
      have hclB : (cosetClos {b} K).card = (Finset.univ.filter fun g => g ∈ K).card := by
        rw [card_cosetClos_eq_mul_quot]; simp
      have hclA : (cosetClos A K).card = A.card := by
        rw [hK_eq]; exact congrArg Finset.card (cosetClos_eq_self_of_le_stab le_rfl)
      have hSc : S.card = A.card := by rw [hA_eq, Finset.card_image_of_injective _ (add_left_injective b)]
      change S.card + (Finset.univ.filter fun g : G => g ∈ K).card ≥ (cosetClos A K).card + (cosetClos {b} K).card
      omega
    have hA_ge2 : 2 ≤ A.card := by omega
    have hB_ge2 : 2 ≤ B.card := by omega
    -- Case 2: `K ≠ ⊥` — quotient by `K`!
    by_cases hK_bot : K ≠ ⊥
    · let π := QuotientAddGroup.mk' K
      let Kf := Finset.univ.filter fun g : G => g ∈ K
      have hKf_ge2 : 2 ≤ Kf.card := by
        obtain ⟨g, hg, hne⟩ : ∃ g ∈ K, g ≠ 0 := by
          by_contra hall; push Not at hall; apply hK_bot
          ext x; simp only [AddSubgroup.mem_bot]
          exact ⟨fun hx => hall x hx, fun hx => hx ▸ K.zero_mem⟩
        have hsub : ({0, g} : Finset G) ⊆ Kf := fun x hx => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hx with rfl | rfl; exact K.zero_mem; exact hg
        have : ({0, g} : Finset G).card = 2 := Finset.card_pair (Ne.symm hne)
        exact this ▸ Finset.card_le_card hsub
      let Aq := A.image π; let Bq := B.image π
      have hSq_eq : addFinset Aq Bq = S.image π := by
        ext q; simp only [mem_addFinset, Finset.mem_image, Aq, Bq, S]
        constructor
        · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
          exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, map_add π a b⟩
        · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
          exact ⟨π a, ⟨a, ha, rfl⟩, π b, ⟨b, hb, rfl⟩, (map_add π a b).symm⟩
      have hS_mul : S.card = Kf.card * (addFinset Aq Bq).card := by
        rw [hSq_eq]; have := card_cosetClos_eq_mul_quot S K
        rwa [cosetClos_eq_self_of_le_stab le_rfl] at this
      have hSq_pos : 1 ≤ (addFinset Aq Bq).card := by
        rw [hSq_eq]; exact Finset.card_pos.mpr (hS_ne.image π)
      have hmeas : (addFinset Aq Bq).card + Aq.card < m := by
        have h1 : (addFinset Aq Bq).card < S.card := by nlinarith
        have h2 : Aq.card ≤ A.card := Finset.card_image_le
        dsimp only [S] at h1
        omega
      have hres := ih _ hmeas Aq Bq (hA.image π) (hB.image π) le_rfl
      have hstab_q : addStab (addFinset Aq Bq) = ⊥ := by
        ext q; refine QuotientAddGroup.induction_on q fun g => ?_
        simp only [AddSubgroup.mem_bot, QuotientAddGroup.eq_zero_iff]
        constructor
        · intro hg x
          have hq := hg (π x)
          rw [hSq_eq] at hq
          have hmem : ∀ y : G, π y ∈ S.image π ↔ y ∈ S := fun y => by
            constructor
            · intro hy; obtain ⟨s, hs, hsy⟩ := Finset.mem_image.mp hy
              have hdiff : y - s ∈ K := QuotientAddGroup.eq_iff_sub_mem.mp hsy.symm
              exact (hdiff y).mpr (by simpa using hs)
            · intro hy; exact Finset.mem_image_of_mem π hy
          rw [hmem x, show (π x - (g : G ⧸ K)) = π (x - g) from (map_sub π x g).symm, hmem (x - g)] at hq
          exact hq
        · intro hg q2; rw [(QuotientAddGroup.eq_zero_iff g).mpr hg, sub_zero]
      rw [hstab_q] at hres
      have hbot1 : (Finset.univ.filter fun q : G ⧸ K => q ∈ (⊥ : AddSubgroup (G ⧸ K))).card = 1 := by
        rw [show (Finset.univ.filter fun q : G ⧸ K => q ∈ (⊥ : AddSubgroup (G ⧸ K))) = {0} by
          ext q; simp [AddSubgroup.mem_bot]]; simp
      have hclA_q : (cosetClos Aq ⊥).card = Aq.card := by
        rw [cosetClos_eq_self_of_le_stab bot_le]
      have hclB_q : (cosetClos Bq ⊥).card = Bq.card := by
        rw [cosetClos_eq_self_of_le_stab bot_le]
      rw [hbot1, hclA_q, hclB_q] at hres
      have hA_mul : (cosetClos A K).card = Kf.card * Aq.card := card_cosetClos_eq_mul_quot A K
      have hB_mul : (cosetClos B K).card = Kf.card * Bq.card := card_cosetClos_eq_mul_quot B K
      change S.card + Kf.card ≥ (cosetClos A K).card + (cosetClos B K).card
      rw [hS_mul, hA_mul, hB_mul]; nlinarith
    -- Case 3: `K = addStab S = ⊥`!
    push Not at hK_bot
    have hK1 : (Finset.univ.filter fun g : G => g ∈ K).card = 1 := by
      rw [show (Finset.univ.filter fun g : G => g ∈ K) = {0} by
        ext g; simp [hK_bot, AddSubgroup.mem_bot]]; simp
    have hclA : (cosetClos A K).card = A.card := by
      rw [hK_bot, cosetClos_eq_self_of_le_stab bot_le]
    have hclB : (cosetClos B K).card = B.card := by
      rw [hK_bot, cosetClos_eq_self_of_le_stab bot_le]
    change S.card + (Finset.univ.filter fun g : G => g ∈ K).card ≥ (cosetClos A K).card + (cosetClos B K).card
    rw [hK1, hclA, hclB]
    by_contra hlt; push Not at hlt
    -- Translate `B` so `X = A ∩ B'` satisfies `1 ≤ |X| < |A|`!
    have hex_tr : ∃ (a0 a1 : G) (b0 : G), a0 ∈ A ∧ a1 ∈ A ∧ b0 ∈ B ∧ a0 - a1 + b0 ∉ B := by
      by_contra hall; push Not at hall
      obtain ⟨b0, hb0⟩ := hB; obtain ⟨a1, ha1⟩ := hA
      have hAB : ∀ g : G, (∃ a0 ∈ A, g = a0 - a1) → g ∈ addStab B := by
        rintro _ ⟨a0, ha0, rfl⟩
        rw [mem_addStab_iff_add]; intro b hb; rw [add_comm]; exact hall a0 a1 b ha0 ha1 hb
      have hAB_S : ∀ a0 ∈ A, a0 - a1 ∈ K := fun a0 ha0 => by
        rw [mem_addStab_iff_add]; intro x hx
        obtain ⟨a, ha, b, hb, rfl⟩ := mem_addFinset.mp hx
        exact mem_addFinset.mpr ⟨a, ha, b + (a0 - a1),
          (mem_addStab_iff_add B _).mp (hAB _ ⟨a0, ha0, rfl⟩) b hb, by abel⟩
      obtain ⟨a0, ha0, hne⟩ : ∃ a0 ∈ A, a0 ≠ a1 := by
        obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
        by_cases hx1 : x = a1
        · exact ⟨y, hy, fun hy1 => hxy (hx1.trans hy1.symm)⟩
        · exact ⟨x, hx, hx1⟩
      have hmem := hAB_S a0 ha0; rw [hK_bot, AddSubgroup.mem_bot] at hmem
      exact hne (sub_eq_zero.mp hmem)
    obtain ⟨a0, a1, b0, ha0, ha1, hb0, hnot⟩ := hex_tr
    let sh : G := a1 - b0
    let Bt : Finset G := B.image (· + sh)
    have hBt_ne : Bt.Nonempty := hB.image _
    have hBt_card : Bt.card = B.card := Finset.card_image_of_injective _ (add_left_injective sh)
    have hSt_eq : addFinset A Bt = S.image (· + sh) := by
      ext x; simp only [mem_addFinset, Finset.mem_image, Bt, S]
      constructor
      · rintro ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩; exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, by abel⟩
      · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩; exact ⟨a, ha, b + sh, ⟨b, hb, rfl⟩, by abel⟩
    have hSt_card : (addFinset A Bt).card = S.card := by
      rw [hSt_eq, Finset.card_image_of_injective _ (add_left_injective sh)]
    have hSt_stab : addStab (addFinset A Bt) = ⊥ := by
      ext g; rw [hSt_eq, AddSubgroup.mem_bot]
      constructor
      · intro hg
        have : g ∈ K := fun x => by
          have hq := hg (x + sh)
          simp only [Finset.mem_image] at hq
          constructor
          · intro hx; obtain ⟨y, hy, hyx⟩ := hq.mp ⟨x, hx, rfl⟩
            have : y = x - g := by apply add_right_cancel (b := sh); rw [hyx]; abel
            exact this ▸ hy
          · intro hx; obtain ⟨y, hy, hyx⟩ := hq.mpr ⟨x - g, hx, by abel⟩
            have : y = x := add_right_cancel hyx; exact this ▸ hy
        rwa [hK_bot, AddSubgroup.mem_bot] at this
      · intro hg x; subst hg; simp
    let St := addFinset A Bt
    let X := A ∩ Bt; let Y := A ∪ Bt
    have hX_ne : X.Nonempty := ⟨a1, Finset.mem_inter.mpr ⟨ha1,
      Finset.mem_image.mpr ⟨b0, hb0, by simp [sh]⟩⟩⟩
    have hX_lt : X.card < A.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.inter_subset_left, fun heq => by
        have : a0 ∈ Bt := (Finset.mem_inter.mp (heq.symm ▸ ha0)).2
        obtain ⟨b, hb, hbeq⟩ := Finset.mem_image.mp this
        have : b = a0 - a1 + b0 := by
          have := congrArg (· - sh) hbeq; simp only [sh] at this
          rw [show b + (a1 - b0) - (a1 - b0) = b by abel] at this
          rw [this]; abel
        exact hnot (this ▸ hb)⟩)
    have hXY_sub : addFinset X Y ⊆ St := fun z hz => by
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_addFinset.mp hz
      obtain ⟨hxA, hxB⟩ := Finset.mem_inter.mp hx
      rcases Finset.mem_union.mp hy with hyA | hyB
      · exact mem_addFinset.mpr ⟨y, hyA, x, hxB, by abel⟩
      · exact mem_addFinset.mpr ⟨x, hxA, y, hyB, rfl⟩
    have hXY_card : X.card + Y.card = A.card + B.card := by
      have := Finset.card_union_add_card_inter A Bt; rw [hBt_card] at this
      dsimp only [X, Y]; omega
    -- A convergent is `(Z, H)` with `Z ⊆ St`, `Z.Nonempty`, `H ≤ addStab Z`,
    -- and `|Z| + |H| ≥ |X + H| + |Y + H|`.
    let Conv : ℕ → Prop := fun hsz =>
      ∃ (Z : Finset G) (H : AddSubgroup G), Z.Nonempty ∧ Z ⊆ St ∧ H ≤ addStab Z ∧
        (Finset.univ.filter fun g : G => g ∈ H).card = hsz ∧
        Z.card + hsz ≥ (cosetClos X H).card + (cosetClos Y H).card
    have hex_conv : ∃ hsz, Conv hsz := by
      let Z0 := addFinset X Y; let H0 := addStab Z0
      have hZ0_le : Z0.card ≤ St.card := Finset.card_le_card hXY_sub
      have hres := ih (Z0.card + X.card) (by rw [hSt_card] at hZ0_le; dsimp only [S] at hZ0_le; omega) X Y hX_ne
        (hA.mono Finset.subset_union_left) le_rfl
      exact ⟨(Finset.univ.filter fun g => g ∈ H0).card, Z0, H0,
        by obtain ⟨x, hx⟩ := hX_ne; obtain ⟨y, hy⟩ := hA.mono Finset.subset_union_left
           exact ⟨x + y, mem_addFinset.mpr ⟨x, hx, y, hy, rfl⟩⟩,
        hXY_sub, le_rfl, rfl, hres⟩
    classical
    let hmin := Nat.find hex_conv
    obtain ⟨Z, H, hZ_ne, hZ_sub, hH_stab, hH_card, hZ_ineq⟩ := Nat.find_spec hex_conv
    change (Finset.univ.filter fun g : G => g ∈ H).card = hmin at hH_card
    change Z.card + hmin ≥ (cosetClos X H).card + (cosetClos Y H).card at hZ_ineq
    -- Helper: cardinality of `H`-filter independent of `DecidablePred`.
    have hH_card' : ∀ (inst : DecidablePred fun g : G => g ∈ H),
        (@Finset.filter G (fun g : G => g ∈ H) inst Finset.univ).card = hmin := fun inst =>
      (congrArg Finset.card (Finset.ext fun g => by simp)).trans hH_card
    -- `H` cannot be trivial (`hmin = 1`):
    have hH_ge2 : 2 ≤ hmin := by
      have hpos : 1 ≤ hmin := by
        rw [← hH_card']
        exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.zero_mem⟩⟩
      by_contra h1; have hmin1 : hmin = 1 := by omega
      have hH_bot : H = ⊥ := by
        ext g; simp only [AddSubgroup.mem_bot]
        refine ⟨fun hg => ?_, fun hg => hg ▸ H.zero_mem⟩
        by_contra hne
        have hsub : ({0, g} : Finset G) ⊆ Finset.univ.filter fun x => x ∈ H := fun x hx => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hx with rfl | rfl; exact H.zero_mem; exact hg
        have : 2 ≤ hmin := by
          rw [← hH_card]; exact Finset.card_pair (Ne.symm hne) ▸ Finset.card_le_card hsub
        omega
      have hclX : (cosetClos X H).card = X.card := by
        rw [hH_bot, cosetClos_eq_self_of_le_stab bot_le]
      have hclY : (cosetClos Y H).card = Y.card := by
        rw [hH_bot, cosetClos_eq_self_of_le_stab bot_le]
      have hZ_le : Z.card ≤ S.card := (Finset.card_le_card hZ_sub).trans_eq hSt_card
      omega
    have hH_le_Z : hmin ≤ Z.card := by
      obtain ⟨z0, hz0⟩ := hZ_ne
      rw [← hH_card']
      exact Finset.card_le_card_of_injOn (fun g => z0 + g)
        (fun g hg => (mem_addStab_iff_add Z g).mp (hH_stab (Finset.mem_filter.mp hg).2) z0 hz0)
        (fun g1 _ g2 _ h => add_left_cancel h)
    -- Helper: cardinality of any `H`-coset equals `hmin`.
    have hCos_card : ∀ c : G, (Finset.univ.filter fun x => x - c ∈ H).card = hmin := fun c => by
      rw [← hH_card]
      refine Finset.card_bij (fun x _ => x - c)
        (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ _ _ h => sub_left_injective h)
        (fun g hg => ⟨g + c, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa using (Finset.mem_filter.mp hg).2⟩, by abel⟩)
    -- Helper: coset-drop bound when `H' ≤ H` (subtraction-free to avoid `ℕ` truncation!).
    have hcoset_drop_one : ∀ (W : Finset G) (H' : AddSubgroup G) (c : G),
        H' ≤ H → (∃ w ∈ W, w - c ∈ H) →
        (cosetClos W H).card + (cosetClos (W.filter fun w => w - c ∈ H) H').card ≥
          (cosetClos W H').card + hmin := by
      intro W H' c hle ⟨w0, hw0, hw0c⟩
      let Cos : Finset G := Finset.univ.filter fun x => x - c ∈ H
      let Wc := W.filter fun w => w - c ∈ H
      have hsub_all : cosetClos W H' ⊆ cosetClos W H := fun x hx => by
        obtain ⟨w, hw, hxw⟩ := mem_cosetClos.mp hx; exact mem_cosetClos.mpr ⟨w, hw, hle hxw⟩
      have hCos_sub : Cos ⊆ cosetClos W H := fun x hx =>
        mem_cosetClos.mpr ⟨w0, hw0, by
          have := H.sub_mem (Finset.mem_filter.mp hx).2 hw0c
          simpa [sub_sub_sub_cancel_right] using this⟩
      have hinter_eq : cosetClos W H' ∩ Cos = cosetClos Wc H' := by
        ext x; simp only [Finset.mem_inter, mem_cosetClos, Cos, Wc, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨w, hw, hxw⟩, hxc⟩
          exact ⟨w, ⟨hw, by
            have := H.sub_mem hxc (hle hxw); simpa [sub_sub_sub_cancel_right] using this⟩, hxw⟩
        · rintro ⟨w, ⟨hw, hwc⟩, hxw⟩
          exact ⟨⟨w, hw, hxw⟩, by
            have := H.add_mem (hle hxw) hwc; simpa [sub_add_sub_cancel] using this⟩
      have h1 := Finset.card_sdiff_add_card_eq_card hsub_all
      have h2 : Cos \ cosetClos W H' ⊆ cosetClos W H \ cosetClos W H' :=
        Finset.sdiff_subset_sdiff hCos_sub Subset.rfl
      have h3 := Finset.card_le_card h2
      have h4 : (Cos \ cosetClos W H').card + (cosetClos W H' ∩ Cos).card = Cos.card := by
        rw [Finset.inter_comm, Finset.card_sdiff_add_card_inter]
      rw [hinter_eq, hCos_card c] at h4
      change (cosetClos W H).card + (cosetClos Wc H').card ≥ (cosetClos W H').card + hmin
      omega
    have hcoset_drop_two : ∀ (W : Finset G) (H' : AddSubgroup G) (c1 c2 : G),
        H' ≤ H → c1 - c2 ∉ H →
        (∃ w ∈ W, w - c1 ∈ H) → (∃ w ∈ W, w - c2 ∈ H) →
        (cosetClos W H).card +
          (cosetClos (W.filter fun w => w - c1 ∈ H) H').card +
          (cosetClos (W.filter fun w => w - c2 ∈ H) H').card ≥
          (cosetClos W H').card + 2 * hmin := by
      intro W H' c1 c2 hle hne ⟨w1, hw1, hw1c⟩ ⟨w2, hw2, hw2c⟩
      let Cos1 : Finset G := Finset.univ.filter fun x => x - c1 ∈ H
      let Cos2 : Finset G := Finset.univ.filter fun x => x - c2 ∈ H
      let Wc1 := W.filter fun w => w - c1 ∈ H
      let Wc2 := W.filter fun w => w - c2 ∈ H
      have hdisjC : Disjoint Cos1 Cos2 := Finset.disjoint_filter.mpr fun x _ h1 h2 =>
        hne (by have := H.sub_mem h2 h1; simpa [sub_sub_sub_cancel_left] using this)
      have hsub_all : cosetClos W H' ⊆ cosetClos W H := fun x hx => by
        obtain ⟨w, hw, hxw⟩ := mem_cosetClos.mp hx; exact mem_cosetClos.mpr ⟨w, hw, hle hxw⟩
      have hC1_sub : Cos1 ⊆ cosetClos W H := fun x hx =>
        mem_cosetClos.mpr ⟨w1, hw1, by
          have := H.sub_mem (Finset.mem_filter.mp hx).2 hw1c; simpa [sub_sub_sub_cancel_right] using this⟩
      have hC2_sub : Cos2 ⊆ cosetClos W H := fun x hx =>
        mem_cosetClos.mpr ⟨w2, hw2, by
          have := H.sub_mem (Finset.mem_filter.mp hx).2 hw2c; simpa [sub_sub_sub_cancel_right] using this⟩
      have hinter_c : ∀ c : G, cosetClos W H' ∩ (Finset.univ.filter fun x => x - c ∈ H) =
          cosetClos (W.filter fun w => w - c ∈ H) H' := fun c => by
        ext x; simp only [Finset.mem_inter, mem_cosetClos, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨w, hw, hxw⟩, hxc⟩
          exact ⟨w, ⟨hw, by
            have := H.sub_mem hxc (hle hxw); simpa [sub_sub_sub_cancel_right] using this⟩, hxw⟩
        · rintro ⟨w, ⟨hw, hwc⟩, hxw⟩
          exact ⟨⟨w, hw, hxw⟩, by
            have := H.add_mem (hle hxw) hwc; simpa [sub_add_sub_cancel] using this⟩
      have hdisjD : Disjoint (Cos1 \ cosetClos W H') (Cos2 \ cosetClos W H') :=
        Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hdisjC
      have hsubU : (Cos1 \ cosetClos W H') ∪ (Cos2 \ cosetClos W H') ⊆
          cosetClos W H \ cosetClos W H' := Finset.union_subset
        (Finset.sdiff_subset_sdiff hC1_sub Subset.rfl)
        (Finset.sdiff_subset_sdiff hC2_sub Subset.rfl)
      have h1 := Finset.card_le_card hsubU
      rw [Finset.card_union_of_disjoint hdisjD] at h1
      have h2 := Finset.card_sdiff_add_card_eq_card hsub_all
      have hc1d : (Cos1 \ cosetClos W H').card + (cosetClos Wc1 H').card = hmin := by
        have := Finset.card_sdiff_add_card_inter Cos1 (cosetClos W H')
        rw [Finset.inter_comm, hinter_c c1, hCos_card c1] at this; exact this
      have hc2d : (Cos2 \ cosetClos W H').card + (cosetClos Wc2 H').card = hmin := by
        have := Finset.card_sdiff_add_card_inter Cos2 (cosetClos W H')
        rw [Finset.inter_comm, hinter_c c2, hCos_card c2] at this; exact this
      change (cosetClos W H).card + (cosetClos Wc1 H').card + (cosetClos Wc2 H').card ≥
        (cosetClos W H').card + 2 * hmin
      omega
    have hcoset_mono : ∀ (W : Finset G) (H' : AddSubgroup G), H' ≤ H →
        (cosetClos W H').card ≤ (cosetClos W H).card := fun W H' hle =>
      Finset.card_le_card fun x hx => by
        obtain ⟨w, hw, hxw⟩ := mem_cosetClos.mp hx; exact mem_cosetClos.mpr ⟨w, hw, hle hxw⟩
    -- Helper: if `T` is nonempty, `T ⊆ St`, `T ⊆ c + H`, and `∃ g ∈ H, c + g ∉ St`,
    -- then `addStab T < H`, `Disjoint Z T`, `addStab T ≤ addStab (Z ∪ T)`, and `T.card < hmin`.
    have hstep_ok : ∀ (T : Finset G) (c : G), T.Nonempty → T ⊆ St →
        (∀ t ∈ T, t - c ∈ H) → (∃ g ∈ H, c + g ∉ St) →
        let H' := addStab T
        H' ≤ H ∧ (Finset.univ.filter fun g => g ∈ H').card < hmin ∧
          Disjoint Z T ∧ H' ≤ addStab (Z ∪ T) ∧ T.card < hmin := by
      intro T c hTne hTsub hTcos ⟨g0, hg0H, hmiss⟩ H'
      have hH'_le : H' ≤ H := fun g hg => by
        obtain ⟨t0, ht0⟩ := hTne
        have ht0g : t0 + g ∈ T := (mem_addStab_iff_add T g).mp hg t0 ht0
        have := H.sub_mem (hTcos (t0 + g) ht0g) (hTcos t0 ht0)
        simpa [add_sub_right_comm] using this
      have hT_lt : T.card < hmin := by
        have hsub : T ⊆ Finset.univ.filter fun x => x - c ∈ H := fun t ht =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTcos t ht⟩
        have hss : T ⊂ Finset.univ.filter fun x => x - c ∈ H := Finset.ssubset_iff_subset_ne.mpr
          ⟨hsub, fun heq => hmiss (hTsub (heq ▸ Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by simpa using hg0H⟩))⟩
        exact hCos_card c ▸ Finset.card_lt_card hss
      have hH'_lt : (Finset.univ.filter fun g => g ∈ H').card < hmin := by
        obtain ⟨t0, ht0⟩ := hTne
        have hle : (Finset.univ.filter fun g => g ∈ H').card ≤ T.card :=
          Finset.card_le_card_of_injOn (fun g => t0 + g)
            (fun g hg => (mem_addStab_iff_add T g).mp (Finset.mem_filter.mp hg).2 t0 ht0)
            (fun _ _ _ _ h => add_left_cancel h)
        omega
      have hdisjZT : Disjoint Z T := Finset.disjoint_left.mpr fun t htZ htT => by
        have hdiff : c + g0 - t ∈ H := by
          rw [show c + g0 - t = g0 - (t - c) by abel]
          exact H.sub_mem hg0H (hTcos t htT)
        have hmemZ : c + g0 ∈ Z := by
          have := (mem_addStab_iff_add Z (c + g0 - t)).mp (hH_stab hdiff) t htZ
          simpa using this
        exact hmiss (hZ_sub hmemZ)
      have hH'_stab : H' ≤ addStab (Z ∪ T) := fun g hg x => by
        simp only [Finset.mem_union]; exact or_congr (hH_stab (hH'_le hg) x) (hg x)
      exact ⟨hH'_le, hH'_lt, hdisjZT, hH'_stab, hT_lt⟩
    -- **Step A:** Check if `∃ x ∈ X, y ∈ Y, g ∈ H` with `x + y + g ∉ St`.
    by_cases hXY_bad : ∃ x ∈ X, ∃ y ∈ Y, ∃ g ∈ H, x + y + g ∉ St
    · obtain ⟨x, hxX, y, hyY, g0, hg0H, hmiss⟩ := hXY_bad
      let X1 := X.filter fun w => w - x ∈ H
      let Y1 := Y.filter fun w => w - y ∈ H
      let T := addFinset X1 Y1
      have hX1_ne : X1.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hxX, by simp [H.zero_mem]⟩⟩
      have hY1_ne : Y1.Nonempty := ⟨y, Finset.mem_filter.mpr ⟨hyY, by simp [H.zero_mem]⟩⟩
      have hT_ne : T.Nonempty := ⟨x + y, mem_addFinset.mpr ⟨x, Finset.mem_filter.mpr ⟨hxX, by simp [H.zero_mem]⟩,
        y, Finset.mem_filter.mpr ⟨hyY, by simp [H.zero_mem]⟩, rfl⟩⟩
      have hT_sub : T ⊆ St := (addFinset_subset_addFinset (Finset.filter_subset _ _) (Finset.filter_subset _ _)).trans hXY_sub
      have hT_cos : ∀ t ∈ T, t - (x + y) ∈ H := fun t ht => by
        obtain ⟨u, hu, v, hv, rfl⟩ := mem_addFinset.mp ht
        have := H.add_mem (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
        simpa [add_sub_add_comm] using this
      obtain ⟨hH'_le, hH'_lt, hdisjZT, hH'_stab, hT_lt⟩ := hstep_ok T (x + y) hT_ne hT_sub hT_cos ⟨g0, hg0H, hmiss⟩
      let H' := addStab T
      have hih_T := ih (T.card + X1.card) (by
        have hX1_le : X1.card ≤ X.card := Finset.card_le_card (Finset.filter_subset _ _)
        have hH_le_S : hmin ≤ S.card := hH_le_Z.trans ((Finset.card_le_card hZ_sub).trans_eq hSt_card)
        dsimp only [S] at hH_le_S
        omega) X1 Y1 hX1_ne hY1_ne le_rfl
      have hdX := hcoset_drop_one X H' x hH'_le ⟨x, hxX, by simp [H.zero_mem]⟩
      have hdY := hcoset_drop_one Y H' y hH'_le ⟨y, hyY, by simp [H.zero_mem]⟩
      have hconv' : Conv (Finset.univ.filter fun g => g ∈ H').card :=
        ⟨Z ∪ T, H', hZ_ne.mono Finset.subset_union_left, Finset.union_subset hZ_sub hT_sub,
          hH'_stab, rfl, by
            rw [Finset.card_union_of_disjoint hdisjZT]
            change T.card + (Finset.univ.filter fun g : G => g ∈ H').card ≥
              (cosetClos X1 H').card + (cosetClos Y1 H').card at hih_T
            change (cosetClos X H).card + (cosetClos X1 H').card ≥ (cosetClos X H').card + hmin at hdX
            change (cosetClos Y H).card + (cosetClos Y1 H').card ≥ (cosetClos Y H').card + hmin at hdY
            omega⟩
      exact absurd (Nat.find_min' hex_conv hconv') (not_le.mpr hH'_lt)
    -- **Step B:** Every `x ∈ X, y ∈ Y` satisfies `x + y + H ⊆ St`!
    push Not at hXY_bad
    have hex_ab : ∃ a ∈ A, ∃ b ∈ Bt, ∃ g ∈ H, a + b + g ∉ St := by
      by_contra hall; push Not at hall
      obtain ⟨g, hgH, hne⟩ : ∃ g ∈ H, g ≠ 0 := by
        by_contra h0; push Not at h0
        have hbot : H = ⊥ := by
          ext z; simp only [AddSubgroup.mem_bot]; exact ⟨fun hz => h0 z hz, fun hz => hz ▸ H.zero_mem⟩
        have : hmin = 1 := by
          rw [← hH_card, show (Finset.univ.filter fun z => z ∈ H) = {0} by ext z; simp [hbot, AddSubgroup.mem_bot]]; simp
        omega
      have : g ∈ addStab St := (mem_addStab_iff_add St g).mpr fun z hz => by
        obtain ⟨a, ha, b, hb, rfl⟩ := mem_addFinset.mp hz
        exact hall a ha b hb g hgH
      rw [hSt_stab, AddSubgroup.mem_bot] at this; exact hne this
    obtain ⟨a, haA, b, hbB, g0, hg0H, hmiss⟩ := hex_ab
    have hXa_empty : X.filter (fun w => w - a ∈ H) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun w hw => by
      obtain ⟨hwX, hwa⟩ := Finset.mem_filter.mp hw
      have := hXY_bad w hwX b (Finset.mem_union_right _ hbB) (a + g0 - w)
        (by rw [show a + g0 - w = g0 - (w - a) by abel]; exact H.sub_mem hg0H hwa)
      exact hmiss (by convert this using 1; abel)
    have hXb_empty : X.filter (fun w => w - b ∈ H) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun w hw => by
      obtain ⟨hwX, hwb⟩ := Finset.mem_filter.mp hw
      have := hXY_bad w hwX a (Finset.mem_union_left _ haA) (b + g0 - w)
        (by rw [show b + g0 - w = g0 - (w - b) by abel]; exact H.sub_mem hg0H hwb)
      exact hmiss (by convert this using 1; abel)
    let A1 := A.filter fun w => w - a ∈ H
    let B1 := Bt.filter fun w => w - b ∈ H
    let A2 := A.filter fun w => w - b ∈ H
    let B2 := Bt.filter fun w => w - a ∈ H
    have hA1_ne : A1.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨haA, by simp [H.zero_mem]⟩⟩
    have hB1_ne : B1.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨hbB, by simp [H.zero_mem]⟩⟩
    have hYa_eq : Y.filter (fun w => w - a ∈ H) = A1 ∪ B2 := by ext w; simp [Y, A1, B2, or_and_right]
    have hYb_eq : Y.filter (fun w => w - b ∈ H) = A2 ∪ B1 := by ext w; simp [Y, A2, B1, or_and_right]
    have hT1_sub : addFinset A1 B1 ⊆ St := addFinset_subset_addFinset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hT1_cos : ∀ t ∈ addFinset A1 B1, t - (a + b) ∈ H := fun t ht => by
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_addFinset.mp ht
      have := H.add_mem (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
      simpa [add_sub_add_comm] using this
    -- Subcase B1: `a - b ∈ H` (same coset!) OR `A2 = ∅` OR `B2 = ∅` — use `T = A1 + B1`!
    by_cases hsingle : (a - b ∈ H) ∨ A2 = ∅ ∨ B2 = ∅
    · let T := addFinset A1 B1
      have hT_ne : T.Nonempty := ⟨a + b, mem_addFinset.mpr ⟨a, Finset.mem_filter.mpr ⟨haA, by simp [H.zero_mem]⟩,
        b, Finset.mem_filter.mpr ⟨hbB, by simp [H.zero_mem]⟩, rfl⟩⟩
      obtain ⟨hH'_le, hH'_lt, hdisjZT, hH'_stab, hT_lt⟩ := hstep_ok T (a + b) hT_ne hT1_sub hT1_cos ⟨g0, hg0H, hmiss⟩
      let H' := addStab T
      have hih_T := ih (T.card + A1.card) (by
        have hA1_le : A1.card ≤ A.card := Finset.card_le_card (Finset.filter_subset _ _)
        have hH_le_S : hmin ≤ S.card := hH_le_Z.trans ((Finset.card_le_card hZ_sub).trans_eq hSt_card)
        dsimp only [S] at hH_le_S
        omega) A1 B1 hA1_ne hB1_ne le_rfl
      have hX_mono := hcoset_mono X H' hH'_le
      have hcl_union : ∀ (U V : Finset G), (cosetClos (U ∪ V) H').card ≤
          (cosetClos U H').card + (cosetClos V H').card := fun U V => by
        have : cosetClos (U ∪ V) H' = cosetClos U H' ∪ cosetClos V H' := by
          ext x; simp [mem_cosetClos, or_and_right, exists_or]
        rw [this]; exact Finset.card_union_le _ _
      have hdY_ge : (cosetClos Y H).card + (cosetClos A1 H').card + (cosetClos B1 H').card ≥
          (cosetClos Y H').card + hmin := by
        by_cases hsame : a - b ∈ H
        · have hB2_eq : B2 = B1 := by
            ext w; simp only [B1, B2, Finset.mem_filter]; refine and_congr_right fun _ => ?_
            exact ⟨fun h => by have := H.add_mem h hsame; simpa [sub_add_sub_cancel] using this,
                   fun h => by have := H.sub_mem h hsame; simpa [sub_sub_sub_cancel_right] using this⟩
          have hd := hcoset_drop_one Y H' a hH'_le ⟨a, Finset.mem_union_left _ haA, by simp [H.zero_mem]⟩
          rw [hYa_eq, hB2_eq] at hd
          have := hcl_union A1 B1; omega
        · have hd := hcoset_drop_two Y H' a b hH'_le hsame
            ⟨a, Finset.mem_union_left _ haA, by simp [H.zero_mem]⟩
            ⟨b, Finset.mem_union_right _ hbB, by simp [H.zero_mem]⟩
          have hcl_le_H : ∀ (c : G) (U : Finset G), (∀ u ∈ U, u - c ∈ H) → (cosetClos U H').card ≤ hmin := by
            intro c U hU
            have hsub : cosetClos U H' ⊆ Finset.univ.filter fun x => x - c ∈ H := fun x hx => by
              obtain ⟨u, hu, hxu⟩ := mem_cosetClos.mp hx
              have := H.add_mem (hH'_le hxu) (hU u hu)
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [sub_add_sub_cancel] using this⟩
            exact hCos_card c ▸ Finset.card_le_card hsub
          have hpair : (cosetClos (A1 ∪ B2) H').card + (cosetClos (A2 ∪ B1) H').card ≤
              (cosetClos A1 H').card + (cosetClos B1 H').card + hmin := by
            rcases hsingle with hsame' | hA2e | hB2e
            · exact absurd hsame' hsame
            · rw [hA2e, Finset.empty_union]
              have h1 := hcl_le_H a (A1 ∪ B2) (fun u hu => by
                rcases Finset.mem_union.mp hu with h | h <;> exact (Finset.mem_filter.mp h).2)
              omega
            · rw [hB2e, Finset.union_empty]
              have h1 := hcl_le_H b (A2 ∪ B1) (fun u hu => by
                rcases Finset.mem_union.mp hu with h | h <;> exact (Finset.mem_filter.mp h).2)
              omega
          rw [hYa_eq, hYb_eq] at hd
          omega
      have hconv' : Conv (Finset.univ.filter fun g => g ∈ H').card :=
        ⟨Z ∪ T, H', hZ_ne.mono Finset.subset_union_left, Finset.union_subset hZ_sub hT1_sub,
          hH'_stab, rfl, by
            rw [Finset.card_union_of_disjoint hdisjZT]
            change T.card + (Finset.univ.filter fun g : G => g ∈ H').card ≥
              (cosetClos A1 H').card + (cosetClos B1 H').card at hih_T
            omega⟩
      exact absurd (Nat.find_min' hex_conv hconv') (not_le.mpr hH'_lt)
    -- Subcase B2: `a - b ∉ H`, `A2 ≠ ∅`, `B2 ≠ ∅` — delegate to `kneser_subcase_B2_aux`!
    push Not at hsingle
    obtain ⟨hab_ne, hA2_ne, hB2_ne⟩ := hsingle
    let T := addFinset A1 B1 ∪ addFinset A2 B2
    have hT_ne : T.Nonempty := ⟨a + b, Finset.mem_union_left _ (mem_addFinset.mpr
      ⟨a, Finset.mem_filter.mpr ⟨haA, by simp [H.zero_mem]⟩,
       b, Finset.mem_filter.mpr ⟨hbB, by simp [H.zero_mem]⟩, rfl⟩)⟩
    have hT_sub : T ⊆ St := Finset.union_subset hT1_sub
      (addFinset_subset_addFinset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have hT_cos : ∀ t ∈ T, t - (a + b) ∈ H := fun t ht => by
      rcases Finset.mem_union.mp ht with h1 | h2
      · exact hT1_cos t h1
      · obtain ⟨u, hu, v, hv, rfl⟩ := mem_addFinset.mp h2
        have := H.add_mem (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
        simpa [show u + v - (a + b) = (u - b) + (v - a) by abel] using this
    obtain ⟨hH'_le, hH'_lt, hdisjZT, hH'_stab, hT_lt⟩ := hstep_ok T (a + b) hT_ne hT_sub hT_cos ⟨g0, hg0H, hmiss⟩
    let H' := addStab T
    have hd12_H : hmin + T.card + (Finset.univ.filter fun g : G => g ∈ H').card ≥
        (cosetClos (A1 ∪ B2) H').card + (cosetClos (A2 ∪ B1) H').card := by
      have hH_le_S : hmin ≤ S.card := hH_le_Z.trans ((Finset.card_le_card hZ_sub).trans_eq hSt_card)
      dsimp only [S] at hH_le_S
      have hcardH : Fintype.card H = hmin := by rw [← hH_card, card_subgrp]
      rw [← hcardH]
      exact kneser_subcase_B2_aux H H' hH'_le A1 B1 A2 B2 a b
        hA1_ne hB1_ne hA2_ne hB2_ne
        (fun _ h => (Finset.mem_filter.mp h).2)
        (fun _ h => (Finset.mem_filter.mp h).2)
        (fun _ h => (Finset.mem_filter.mp h).2)
        (fun _ h => (Finset.mem_filter.mp h).2)
        rfl (by rw [hcardH]; exact hT_lt)
        (fun U V hU hV hltU hleA =>
          ih ((addFinset U V).card + U.card)
            (by have hA1_le_A : A1.card ≤ A.card := Finset.card_le_card (Finset.filter_subset _ _)
                have hA2_le_A : A2.card ≤ A.card := Finset.card_le_card (Finset.filter_subset _ _)
                rw [hcardH] at hltU
                omega)
            U V hU hV le_rfl)
    have hX_mono := hcoset_mono X H' hH'_le
    have hdY := hcoset_drop_two Y H' a b hH'_le hab_ne
      ⟨a, Finset.mem_union_left _ haA, by simp [H.zero_mem]⟩
      ⟨b, Finset.mem_union_right _ hbB, by simp [H.zero_mem]⟩
    rw [hYa_eq, hYb_eq] at hdY
    have hconv' : Conv (Finset.univ.filter fun g => g ∈ H').card :=
      ⟨Z ∪ T, H', hZ_ne.mono Finset.subset_union_left, Finset.union_subset hZ_sub hT_sub,
        hH'_stab, rfl, by rw [Finset.card_union_of_disjoint hdisjZT]; omega⟩
    exact absurd (Nat.find_min' hex_conv hconv') (not_le.mpr hH'_lt)

/-- Clean wrapper for 2-fold Kneser's Theorem. -/
theorem kneser_two {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A B : Finset G) (hA : A.Nonempty) (hB : B.Nonempty) :
    let K := addStab (addFinset A B)
    (addFinset A B).card + (Finset.univ.filter fun g : G => g ∈ K).card ≥
      (cosetClos A K).card + (cosetClos B K).card :=
  kneser_add _ A B hA hB le_rfl

/-- **5-Line `t`-Fold Kneser Lift (`AG-4B`):**
    For any `t ≥ 1` and `S0 = insert 0 S`, putting `K = addStab (iterSumset S0 t)`,
    `|t S0| + (t - 1) |K| ≥ t |S0 + K|`. -/
theorem kneser_iterSumset_insert_zero {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S : Finset G) (t : ℕ) (ht : 1 ≤ t) :
    let S0 := insert 0 S
    let K := addStab (iterSumset S0 t)
    (iterSumset S0 t).card + (t - 1) * (Finset.univ.filter fun g : G => g ∈ K).card ≥
      t * (cosetClos S0 K).card := by
  induction t generalizing G with
  | zero => omega
  | succ t ih =>
      intro S0 K
      by_cases ht0 : t = 0
      · subst ht0
        have h1 : iterSumset S0 1 = S0 := by ext x; simp
        have hcl : cosetClos S0 (addStab S0) = S0 := cosetClos_eq_self_of_le_stab le_rfl
        change (iterSumset S0 1).card + 0 * (Finset.univ.filter fun g => g ∈ addStab (iterSumset S0 1)).card ≥
          1 * (cosetClos S0 (addStab (iterSumset S0 1))).card
        rw [h1, hcl]; simp
      have ht1 : 1 ≤ t := by omega
      let U := iterSumset S0 t
      have hU_succ : iterSumset S0 (t + 1) = addFinset U S0 := by
        ext x; simp [U, mem_iterSumset_succ, mem_addFinset]
      have h0_mem : ∀ j, (0 : G) ∈ iterSumset S0 j := fun j => by
        induction j with
        | zero => simp
        | succ j ihj => exact mem_iterSumset_succ.mpr ⟨0, ihj, 0, Finset.mem_insert_self 0 S, by abel⟩
      have hU_ne : U.Nonempty := ⟨0, h0_mem t⟩
      have hS0_ne : S0.Nonempty := ⟨0, Finset.mem_insert_self 0 S⟩
      have h2 := kneser_two U S0 hU_ne hS0_ne
      rw [← hU_succ] at h2
      -- Pass to quotient `Q = G ⧸ K` so `addStab (t π(S0)) = ⊥`!
      let π := QuotientAddGroup.mk' K
      let Sq := S.image π
      have hS0q : S0.image π = insert 0 Sq := by simp [S0, Sq, Finset.image_insert]
      have hUq_eq : ∀ j, iterSumset (insert 0 Sq) j = (iterSumset S0 j).image π := fun j => by
        induction j with
        | zero => simp [iterSumset]
        | succ j ihj =>
            ext q; simp only [mem_iterSumset_succ, Finset.mem_image]
            rw [ihj, ← hS0q]
            constructor
            · rintro ⟨_, hx, _, hy, rfl⟩
              obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
              obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
              exact ⟨a + s, ⟨a, ha, s, hs, rfl⟩, map_add π a s⟩
            · rintro ⟨_, ⟨a, ha, s, hs, rfl⟩, rfl⟩
              exact ⟨π a, Finset.mem_image_of_mem π ha, π s, Finset.mem_image_of_mem π hs, (map_add π a s).symm⟩
      have hstab_Uq : addStab (iterSumset (insert 0 Sq) t) = ⊥ := by
        ext q; refine QuotientAddGroup.induction_on q fun g => ?_
        simp only [AddSubgroup.mem_bot, QuotientAddGroup.eq_zero_iff]
        refine ⟨fun hg => ?_, fun hg q2 => by rw [(QuotientAddGroup.eq_zero_iff g).mpr hg, sub_zero]⟩
        -- Show `g ∈ K = addStab (iterSumset S0 (t+1))`!
        change g ∈ addStab (iterSumset S0 (t + 1))
        rw [hU_succ, mem_addStab_iff_add]
        intro x hx
        obtain ⟨u, hu, s, hs, rfl⟩ := mem_addFinset.mp hx
        have h1 : π (u + g) ∈ iterSumset (insert 0 Sq) t := by
          have := (mem_addStab_iff_add _ (π g)).mp hg (π u) (by rw [hUq_eq]; exact Finset.mem_image_of_mem π hu)
          rwa [← map_add] at this
        rw [hUq_eq] at h1
        obtain ⟨u', hu', hu'eq⟩ := Finset.mem_image.mp h1
        -- `u + g - u' ∈ K` ⇒ `u + g + s = (u' + s) + (u + g - u') ∈ (t+1)S0 + K = (t+1)S0`!
        have hdiff : u + g - u' ∈ K := QuotientAddGroup.eq_iff_sub_mem.mp hu'eq.symm
        have hu's : u' + s ∈ iterSumset S0 (t + 1) := by
          rw [hU_succ]; exact mem_addFinset.mpr ⟨u', hu', s, hs, rfl⟩
        have := (mem_addStab_iff_add _ (u + g - u')).mp hdiff (u' + s) hu's
        rw [← hU_succ]
        exact (show u + s + g = u' + s + (u + g - u') by abel) ▸ this
      have hih_q := ih Sq ht1
      dsimp only at hih_q
      rw [hstab_Uq] at hih_q
      have hbot1 : (Finset.univ.filter fun q : G ⧸ K => q ∈ (⊥ : AddSubgroup (G ⧸ K))).card = 1 := by
        rw [show (Finset.univ.filter fun q : G ⧸ K => q ∈ (⊥ : AddSubgroup (G ⧸ K))) = {0} by
          ext q; simp [AddSubgroup.mem_bot]]; simp
      have hcl_bot : (cosetClos (insert 0 Sq) (⊥ : AddSubgroup (G ⧸ K))).card = (insert 0 Sq).card := by
        rw [cosetClos_eq_self_of_le_stab bot_le]
      rw [hbot1, hcl_bot, mul_one, hUq_eq t, ← hS0q] at hih_q
      have hU_cl : (cosetClos U K).card =
          (Finset.univ.filter fun g : G => g ∈ K).card * (U.image π).card :=
        card_cosetClos_eq_mul_quot U K
      have hS0_cl : (cosetClos S0 K).card =
          (Finset.univ.filter fun g : G => g ∈ K).card * (S0.image π).card :=
        card_cosetClos_eq_mul_quot S0 K
      have hmul := Nat.mul_le_mul_left (Finset.univ.filter fun g : G => g ∈ K).card hih_q
      rw [Nat.mul_add, ← hU_cl, ← mul_assoc, mul_comm _ t, mul_assoc, ← hS0_cl] at hmul
      change (iterSumset S0 (t + 1)).card + t * (Finset.univ.filter fun g : G => g ∈ K).card ≥
        (t + 1) * (cosetClos S0 K).card
      have ht_sub : t - 1 + 1 = t := by omega
      nlinarith

/-- **Theorem `AG-4B(1)+(2)` (6-Line Kneser Abelian Cayley Ball-Growth Theorem):**
    For EVERY finite Abelian Cayley digraph `D = Cay(H, S)` in `QFree(q)` (`q ≥ 2`):
    1. `|B_t^+(0)| ≥ t * |S|` for ALL `1 ≤ t ≤ q` (including half-girth `t = q`!),
    2. `|H| ≥ q * |S| + 1` (Hamidoune's Abelian `CH(q)` theorem!). -/
theorem abelian_cayley_ball_ge_td {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    {q : ℕ} (hq : 2 ≤ q) (S : Finset H) (h0 : (0 : H) ∉ S)
    (hqfree : ∀ j : ℕ, 1 ≤ j → j ≤ q → (0 : H) ∉ iterSumset S j) :
    (∀ t : ℕ, 1 ≤ t → t ≤ q → t * S.card ≤ (sumsetUnion S t).card) ∧
    q * S.card + 1 ≤ Fintype.card H := by
  let S0 : Finset H := insert 0 S
  have hS0_eq : ∀ t : ℕ, iterSumset S0 t = insert 0 (sumsetUnion S t) := fun t => by
    induction t with
    | zero => ext x; simp [iterSumset, sumsetUnion]
    | succ t ih =>
        ext x; simp only [mem_iterSumset_succ, ih, S0, Finset.mem_insert, mem_sumsetUnion]
        constructor
        · rintro ⟨a, ha, s, hs, rfl⟩
          rcases ha with rfl | ⟨j, hj1, hjt, haj⟩ <;> rcases hs with rfl | hs
          · exact Or.inl (by abel)
          · exact Or.inr ⟨1, le_rfl, by omega, by simpa [mem_iterSumset_one] using hs⟩
          · exact Or.inr ⟨j, hj1, by omega, by simpa using haj⟩
          · exact Or.inr ⟨j + 1, by omega, by omega, iterSumset_add_mem haj (mem_iterSumset_one.mpr hs)⟩
        · rintro (rfl | ⟨j, hj1, hjt, hxj⟩)
          · exact ⟨0, Or.inl rfl, 0, Or.inl rfl, by abel⟩
          · by_cases hjt' : j ≤ t
            · exact ⟨x, Or.inr ⟨j, hj1, hjt', hxj⟩, 0, Or.inl rfl, by abel⟩
            · have hj_eq : j = t + 1 := by omega
              subst hj_eq; obtain ⟨a, ha, s, hs, rfl⟩ := mem_iterSumset_succ.mp hxj
              by_cases ht0 : t = 0
              · subst ht0; rw [mem_iterSumset_zero.mp ha]
                exact ⟨0, Or.inl rfl, s, Or.inr hs, rfl⟩
              · exact ⟨a, Or.inr ⟨t, by omega, le_rfl, ha⟩, s, Or.inr hs, rfl⟩
  have h0_not_union : ∀ t : ℕ, t ≤ q → (0 : H) ∉ sumsetUnion S t := fun t ht h => by
    obtain ⟨j, h1, h2, hj⟩ := mem_sumsetUnion.mp h
    exact hqfree j h1 (h2.trans ht) hj
  have hcard_S0 : ∀ t : ℕ, t ≤ q → (iterSumset S0 t).card = (sumsetUnion S t).card + 1 :=
    fun t ht => by rw [hS0_eq t, Finset.card_insert_of_notMem (h0_not_union t ht)]
  have h0_in_S0 : ∀ t : ℕ, (0 : H) ∈ iterSumset S0 t := fun t => by
    rw [hS0_eq t]; exact Finset.mem_insert_self 0 _
  -- Part (1): `1 ≤ t ≤ q - 1`.
  have hpart1 : ∀ t : ℕ, 1 ≤ t → t ≤ q - 1 → t * S.card ≤ (sumsetUnion S t).card := by
    intro t ht1 htq
    let K := addStab (iterSumset S0 t)
    let Kf := Finset.univ.filter fun g : H => g ∈ K
    have hK_sub : Kf ⊆ iterSumset S0 t := fun g hg => by
      have := (mem_addStab_iff_add _ g).mp (Finset.mem_filter.mp hg).2 0 (h0_in_S0 t)
      simpa using this
    have hSK_disj : Disjoint S Kf := Finset.disjoint_left.mpr fun x hxS hxK => by
      have hneg : -x ∈ Kf := Finset.mem_filter.mpr ⟨Finset.mem_univ _, K.neg_mem (Finset.mem_filter.mp hxK).2⟩
      have hmem := hK_sub hneg; rw [hS0_eq t, Finset.mem_insert] at hmem
      rcases hmem with hneg0 | hnegU
      · exact h0 (by have := neg_eq_zero.mp hneg0; rwa [this] at hxS)
      · obtain ⟨j, hj1, hjt, hj⟩ := mem_sumsetUnion.mp hnegU
        have hcyc := iterSumset_add_mem hj (mem_iterSumset_one.mpr hxS)
        rw [neg_add_cancel] at hcyc
        exact hqfree (j + 1) (by omega) (by omega) hcyc
    have hKf_sub_cl : Kf ⊆ cosetClos S0 K := fun g hg =>
      mem_cosetClos.mpr ⟨0, Finset.mem_insert_self 0 S, by simpa using (Finset.mem_filter.mp hg).2⟩
    have hS_sub_cl : S ⊆ cosetClos S0 K \ Kf := fun x hx =>
      Finset.mem_sdiff.mpr ⟨subset_cosetClos S0 K (Finset.mem_insert_of_mem hx),
        Finset.disjoint_left.mp hSK_disj hx⟩
    have hSle : S.card + Kf.card ≤ (cosetClos S0 K).card := by
      have h := Finset.card_le_card hS_sub_cl
      rw [Finset.card_sdiff_of_subset hKf_sub_cl] at h
      have hKf_le_cl : Kf.card ≤ (cosetClos S0 K).card := Finset.card_le_card hKf_sub_cl
      omega
    have hkn := kneser_iterSumset_insert_zero S t ht1
    have hKf_pos : 1 ≤ Kf.card := Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, K.zero_mem⟩⟩
    have hU := hcard_S0 t (by omega)
    have hmul : t * S.card + t * Kf.card ≤ t * (cosetClos S0 K).card := by
      rw [← mul_add]; exact Nat.mul_le_mul_left t hSle
    have hK_split : (t - 1) * Kf.card + Kf.card = t * Kf.card := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel ht1]
    change (iterSumset S0 t).card + (t - 1) * Kf.card ≥ t * (cosetClos S0 K).card at hkn
    omega
  -- Part (1b): `|H| ≥ q * |S| + 1`.
  have hH_ge : q * S.card + 1 ≤ Fintype.card H := by
    have h1 := hpart1 (q - 1) (by omega) le_rfl
    let nS := S.image Neg.neg
    have hdisj : Disjoint (iterSumset S0 (q - 1)) nS := Finset.disjoint_left.mpr fun y hy1 hy2 => by
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy2
      rw [hS0_eq (q - 1), Finset.mem_insert] at hy1
      rcases hy1 with heq0 | hyU
      · exact h0 (by have := neg_eq_zero.mp heq0; rwa [this] at hs)
      · obtain ⟨j, hj1, hjq, hj⟩ := mem_sumsetUnion.mp hyU
        have hcyc := iterSumset_add_mem hj (mem_iterSumset_one.mpr hs)
        rw [neg_add_cancel] at hcyc
        exact hqfree (j + 1) (by omega) (by omega) hcyc
    have hle : (iterSumset S0 (q - 1)).card + nS.card ≤ Fintype.card H := by
      rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_univ _
    have hnSc : nS.card = S.card := Finset.card_image_of_injective _ neg_injective
    rw [hcard_S0 (q - 1) (by omega), hnSc] at hle
    have : (q - 1) * S.card + S.card = q * S.card := by zify [show 1 ≤ q by omega]; ring
    omega
  -- Part (2): half-girth `t = q`!
  have hpart2 : q * S.card ≤ (sumsetUnion S q).card := by
    let K := addStab (iterSumset S0 q)
    let Kf := Finset.univ.filter fun g : H => g ∈ K
    let S1 := S.filter fun x => x ∈ K
    let S2 := S.filter fun x => x ∉ K
    have hS_split : S1.card + S2.card = S.card := by
      have hdisj : Disjoint S1 S2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext x; simp only [Finset.mem_union, S1, S2, Finset.mem_filter]; tauto
    -- Apply `hH_ge` inside subgroup `K` to `S1`!
    let S1k : Finset K := Finset.univ.filter fun g : K => g.val ∈ S1
    have hS1k_card : S1k.card = S1.card :=
      Finset.card_bij (fun g _ => g.val)
        (fun g hg => (Finset.mem_filter.mp hg).2)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
    have hiter_sub : ∀ (j : ℕ) (g : K), g ∈ iterSumset S1k j → g.val ∈ iterSumset S j := by
      intro j; induction j with
      | zero => intro g hg; simp at hg; simp [hg]
      | succ j ih =>
          intro g hg; obtain ⟨a, ha, s, hs, rfl⟩ := mem_iterSumset_succ.mp hg
          exact mem_iterSumset_succ.mpr ⟨a.val, ih a ha, s.val,
            (Finset.mem_filter.mp (Finset.mem_filter.mp hs).2).1, rfl⟩
    have hK_ge : q * S1.card + 1 ≤ Kf.card := by
      have h1 : ∀ t : ℕ, 1 ≤ t → t ≤ q - 1 → t * S1k.card ≤ (sumsetUnion S1k t).card := by
        intro t ht1 htq
        let S0k := insert (0 : K) S1k
        let Kk := addStab (iterSumset S0k t)
        let Kkf := Finset.univ.filter fun g : K => g ∈ Kk
        have h0k_in : ∀ j, (0 : K) ∈ iterSumset S0k j := fun j => by
          induction j with
          | zero => simp
          | succ j ihj => exact mem_iterSumset_succ.mpr ⟨0, ihj, 0, Finset.mem_insert_self _ _, by abel⟩
        have hS0k_eq : iterSumset S0k t = insert 0 (sumsetUnion S1k t) := by
          cases t with
          | zero => omega
          | succ t' =>
              ext x; simp only [mem_iterSumset_succ, Finset.mem_insert, mem_sumsetUnion]
              constructor
              · rintro ⟨a, ha, s, hs, rfl⟩
                have hmem_s0 : ∀ j y, y ∈ iterSumset S0k j → y = 0 ∨ ∃ i, 1 ≤ i ∧ i ≤ j ∧ y ∈ iterSumset S1k i := by
                  intro j; induction j with
                  | zero => intro y hy; exact Or.inl (mem_iterSumset_zero.mp hy)
                  | succ j ihj =>
                      intro y hy; obtain ⟨u, hu, v, hv, rfl⟩ := mem_iterSumset_succ.mp hy
                      rcases ihj u hu with rfl | ⟨i, hi1, hij, hui⟩ <;>
                      rcases Finset.mem_insert.mp hv with rfl | hv1
                      · exact Or.inl (by abel)
                      · exact Or.inr ⟨1, le_rfl, by omega, by rw [zero_add]; exact mem_iterSumset_one.mpr hv1⟩
                      · exact Or.inr ⟨i, hi1, by omega, by simpa using hui⟩
                      · exact Or.inr ⟨i + 1, by omega, by omega, iterSumset_add_mem hui (mem_iterSumset_one.mpr hv1)⟩
                rcases hmem_s0 t' a ha with rfl | ⟨i, hi1, hit', hai⟩ <;>
                rcases Finset.mem_insert.mp hs with rfl | hs1
                · exact Or.inl (by abel)
                · exact Or.inr ⟨1, le_rfl, by omega, by rw [zero_add]; exact mem_iterSumset_one.mpr hs1⟩
                · exact Or.inr ⟨i, hi1, by omega, by simpa using hai⟩
                · exact Or.inr ⟨i + 1, by omega, by omega, iterSumset_add_mem hai (mem_iterSumset_one.mpr hs1)⟩
              · rintro (rfl | ⟨i, hi1, hit', hxi⟩)
                · exact ⟨0, h0k_in t', 0, Finset.mem_insert_self _ _, by abel⟩
                · have hlift : ∀ j i y, i ≤ j → y ∈ iterSumset S1k i → y ∈ iterSumset S0k j := by
                    intro j; induction j with
                    | zero => intro i y hi hy; have := Nat.le_zero.mp hi; subst this; simpa using hy
                    | succ j ihj =>
                        intro i y hi hy
                        by_cases hij : i ≤ j
                        · exact mem_iterSumset_succ.mpr ⟨y, ihj i y hij hy, 0, Finset.mem_insert_self _ _, by abel⟩
                        · have hi_eq : i = j + 1 := by omega
                          subst hi_eq; obtain ⟨u, hu, v, hv, rfl⟩ := mem_iterSumset_succ.mp hy
                          exact mem_iterSumset_succ.mpr ⟨u, ihj j u le_rfl hu, v, Finset.mem_insert_of_mem hv, rfl⟩
                  obtain ⟨u, hu, v, hv, rfl⟩ := mem_iterSumset_succ.mp (hlift (t' + 1) i x hit' hxi)
                  exact ⟨u, hu, v, hv, rfl⟩
        have h0k_nu : (0 : K) ∉ sumsetUnion S1k t := fun h => by
          obtain ⟨j, h1', h2', hj⟩ := mem_sumsetUnion.mp h
          exact hqfree j h1' (by omega) (hiter_sub j 0 hj)
        have hKk_sub : Kkf ⊆ iterSumset S0k t := fun g hg => by
          have := (mem_addStab_iff_add _ g).mp (Finset.mem_filter.mp hg).2 0 (h0k_in t)
          simpa using this
        have hdisj : Disjoint S1k Kkf := Finset.disjoint_left.mpr fun x hxS hxK => by
          have hneg : -x ∈ Kkf := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Kk.neg_mem (Finset.mem_filter.mp hxK).2⟩
          have hm := hKk_sub hneg; rw [hS0k_eq, Finset.mem_insert] at hm
          rcases hm with h0' | hU'
          · have : x.val = 0 := by simpa using neg_eq_zero.mp h0'
            exact h0 (this ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hxS).2).1)
          · obtain ⟨j, hj1, hjt, hj⟩ := mem_sumsetUnion.mp hU'
            have hcyc := iterSumset_add_mem (hiter_sub j (-x) hj)
              (mem_iterSumset_one.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hxS).2).1)
            change -x.val + x.val ∈ iterSumset S (j + 1) at hcyc
            rw [neg_add_cancel] at hcyc
            exact hqfree (j + 1) (by omega) (by omega) hcyc
        have hKkf_cl : Kkf ⊆ cosetClos S0k Kk := fun g hg =>
          mem_cosetClos.mpr ⟨0, Finset.mem_insert_self _ _, by simpa using (Finset.mem_filter.mp hg).2⟩
        have hS1_cl : S1k.card + Kkf.card ≤ (cosetClos S0k Kk).card := by
          have h := Finset.card_le_card (fun x hx => Finset.mem_sdiff.mpr
            ⟨subset_cosetClos S0k Kk (Finset.mem_insert_of_mem hx), Finset.disjoint_left.mp hdisj hx⟩)
          rw [Finset.card_sdiff_of_subset hKkf_cl] at h
          have hKkf_le : Kkf.card ≤ (cosetClos S0k Kk).card := Finset.card_le_card hKkf_cl
          omega
        have hkn := kneser_iterSumset_insert_zero S1k t ht1
        have hKkf_pos : 1 ≤ Kkf.card := Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Kk.zero_mem⟩⟩
        have hcard : (iterSumset S0k t).card = (sumsetUnion S1k t).card + 1 := by
          rw [hS0k_eq, Finset.card_insert_of_notMem h0k_nu]
        have hmul : t * S1k.card + t * Kkf.card ≤ t * (cosetClos S0k Kk).card := by
          rw [← mul_add]; exact Nat.mul_le_mul_left t hS1_cl
        have hK_split : (t - 1) * Kkf.card + Kkf.card = t * Kkf.card := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel ht1]
        change (iterSumset S0k t).card + (t - 1) * Kkf.card ≥ t * (cosetClos S0k Kk).card at hkn
        omega
      have hq1 := h1 (q - 1) (by omega) le_rfl
      let nS1 := S1k.image Neg.neg
      have hdisj : Disjoint (sumsetUnion S1k (q - 1) |> insert 0) nS1 :=
        Finset.disjoint_left.mpr fun y hy1 hy2 => by
          obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy2
          rw [Finset.mem_insert] at hy1
          rcases hy1 with h0' | hU'
          · have : s.val = 0 := by simpa using neg_eq_zero.mp h0'
            exact h0 (this ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hs).2).1)
          · obtain ⟨j, hj1, hjq, hj⟩ := mem_sumsetUnion.mp hU'
            have hcyc := iterSumset_add_mem (hiter_sub j (-s) hj)
              (mem_iterSumset_one.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hs).2).1)
            change -s.val + s.val ∈ iterSumset S (j + 1) at hcyc
            rw [neg_add_cancel] at hcyc
            exact hqfree (j + 1) (by omega) (by omega) hcyc
      have h0k_nu : (0 : K) ∉ sumsetUnion S1k (q - 1) := fun h => by
        obtain ⟨j, h1', h2', hj⟩ := mem_sumsetUnion.mp h
        exact hqfree j h1' (by omega) (hiter_sub j 0 hj)
      have hle : (insert 0 (sumsetUnion S1k (q - 1))).card + nS1.card ≤ Fintype.card K := by
        rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_univ _
      rw [Finset.card_insert_of_notMem h0k_nu, Finset.card_image_of_injective _ neg_injective,
        ← card_subgrp K] at hle
      have : (q - 1) * S1k.card + S1k.card = q * S1k.card := by zify [show 1 ≤ q by omega]; ring
      rw [hS1k_card] at this hq1 hle
      change q * S1.card + 1 ≤ Kf.card; dsimp only [Kf]; omega
    -- Meanwhile `S2 ⊆ (S0 + K) \ K` gives `|S2| ≤ |S0 + K| - |K|`!
    have hKf_cl : Kf ⊆ cosetClos S0 K := fun g hg =>
      mem_cosetClos.mpr ⟨0, Finset.mem_insert_self 0 S, by simpa using (Finset.mem_filter.mp hg).2⟩
    have hS2_le : S2.card + Kf.card ≤ (cosetClos S0 K).card := by
      have h := Finset.card_le_card (s := S2) (t := cosetClos S0 K \ Kf) fun x hx => by
        obtain ⟨hxS, hxNK⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_sdiff.mpr ⟨subset_cosetClos S0 K (Finset.mem_insert_of_mem hxS),
          fun hk => hxNK (Finset.mem_filter.mp hk).2⟩
      rw [Finset.card_sdiff_of_subset hKf_cl] at h
      have hKf_le : Kf.card ≤ (cosetClos S0 K).card := Finset.card_le_card hKf_cl
      omega
    have hkn := kneser_iterSumset_insert_zero S q (by omega)
    have hU := hcard_S0 q le_rfl
    have hmul : q * S2.card + q * Kf.card ≤ q * (cosetClos S0 K).card := by
      rw [← mul_add]; exact Nat.mul_le_mul_left q hS2_le
    have hK_split : (q - 1) * Kf.card + Kf.card = q * Kf.card := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ q)]
    change (iterSumset S0 q).card + (q - 1) * Kf.card ≥ q * (cosetClos S0 K).card at hkn
    have hS_mul : q * S1.card + q * S2.card = q * S.card := by rw [← mul_add, hS_split]
    omega
  refine ⟨fun t ht1 htq => ?_, hH_ge⟩
  by_cases hlt : t ≤ q - 1
  · exact hpart1 t ht1 hlt
  · have : t = q := by omega
    exact this ▸ hpart2

/-- Helper: exact ball sizes in `abelianCayleyDigraph S`. -/
private lemma abelian_cayley_ball_card {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    (S : Finset H) (h0 : (0 : H) ∉ S) (hno2 : (0 : H) ∉ iterSumset S 2)
    (t : ℕ) (i : Fin (Fintype.card H)) :
    let D := abelianCayleyDigraph S h0 hno2
    (D.outNbrs i).card = S.card ∧
    (D.kOutBall t i).card = (sumsetUnion S t).card ∧
    (D.kInBall t i).card = (sumsetUnion S t).card := by
  intro D
  let e := Fintype.equivFin H
  have hwalk : ∀ (k : ℕ) (a b : Fin (Fintype.card H)),
      D.hasWalk k a b ↔ e.symm b - e.symm a ∈ iterSumset S k := by
    intro k; induction k with
    | zero =>
        intro a b; constructor
        · intro h; change a = b at h; subst h; simp
        · intro h; rw [mem_iterSumset_zero] at h; exact e.symm.injective (sub_eq_zero.mp h).symm
    | succ k ih =>
        intro a b; constructor
        · rintro ⟨w, haw, hwb⟩
          have h1 : e.symm w - e.symm a ∈ iterSumset S 1 :=
            mem_iterSumset_one.mpr (of_decide_eq_true haw)
          have h2 : e.symm b - e.symm w ∈ iterSumset S k := (ih w b).mp hwb
          have hadd := iterSumset_add_mem h2 h1
          rwa [show e.symm b - e.symm w + (e.symm w - e.symm a) = e.symm b - e.symm a by abel] at hadd
        · intro h
          obtain ⟨u, hu, s, hs, heq⟩ := mem_iterSumset_succ.mp h
          let w := e (e.symm b - u)
          refine ⟨w, ?_, (ih w b).mpr ?_⟩
          · change decide (e.symm w - e.symm a ∈ S) = true
            rw [decide_eq_true_eq, e.symm_apply_apply]
            have : e.symm b - u - e.symm a = s := by
              have h1 : u + s = e.symm b - e.symm a := heq
              calc e.symm b - u - e.symm a = (e.symm b - e.symm a) - u := by abel
                _ = (u + s) - u := by rw [← h1]
                _ = s := by abel
            rwa [this]
          · rw [e.symm_apply_apply]; simpa using hu
  have hball_iff : ∀ a b, D.cumBall t a b = true ↔ e.symm b - e.symm a ∈ sumsetUnion S t := fun a b => by
    rw [D.cumBall_eq_true_iff, mem_sumsetUnion]
    exact exists_congr fun k => and_congr_right fun _ => and_congr_right fun _ => hwalk k a b
  refine ⟨?_, ?_, ?_⟩
  · refine Finset.card_bij (fun j _ => e.symm j - e.symm i)
      (fun j hj => of_decide_eq_true (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h => e.symm.injective (sub_left_injective h))
      (fun s hs => ⟨e (e.symm i + s),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          decide_eq_true (by dsimp only [e]; rw [Equiv.symm_apply_apply]; simpa using hs)⟩,
        by simp [e.symm_apply_apply]⟩)
  · refine Finset.card_bij (fun j _ => e.symm j - e.symm i)
      (fun j hj => (hball_iff i j).mp (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h => e.symm.injective (sub_left_injective h))
      (fun s hs => ⟨e (e.symm i + s),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hball_iff i _).mpr (by simpa [e.symm_apply_apply] using hs)⟩,
        by simp [e.symm_apply_apply]⟩)
  · refine Finset.card_bij (fun j _ => e.symm i - e.symm j)
      (fun j hj => (hball_iff j i).mp (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h => e.symm.injective (sub_right_injective h))
      (fun s hs => ⟨e (e.symm i - s),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hball_iff _ i).mpr (by simpa [e.symm_apply_apply] using hs)⟩,
        by simp [e.symm_apply_apply]⟩)

private lemma abelian_cayley_qfree {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    {q : ℕ} (S : Finset H) (h0 : (0 : H) ∉ S) (hno2 : (0 : H) ∉ iterSumset S 2)
    (hqfree : ∀ j : ℕ, 1 ≤ j → j ≤ q → (0 : H) ∉ iterSumset S j) :
    ¬(abelianCayleyDigraph S h0 hno2).hasDirectedCycleLe q := by
  let D := abelianCayleyDigraph S h0 hno2
  let e := Fintype.equivFin H
  have hwalk : ∀ (k : ℕ) (a b : Fin (Fintype.card H)),
      D.hasWalk k a b → e.symm b - e.symm a ∈ iterSumset S k := by
    intro k; induction k with
    | zero => intro a b h; change a = b at h; subst h; simp
    | succ k ih =>
        intro a b ⟨w, haw, hwb⟩
        have h1 := mem_iterSumset_one.mpr (of_decide_eq_true haw)
        have h2 := ih w b hwb
        have hadd := iterSumset_add_mem h2 h1
        rwa [show e.symm b - e.symm w + (e.symm w - e.symm a) = e.symm b - e.symm a by abel] at hadd
  rintro ⟨k, h1, h2, v, hw⟩
  have := hwalk k v v hw; rw [sub_self] at this
  exact hqfree k h1 h2 this

/-- **Theorem `AG-4B(3)` — Uniform Dual Closure of `G_{a,b}`, `M_comp^{(q,r)}`, `Gbar_q`,
    Half-Girth `Gbar_{2m}`, `OAI(t)`, `PB(t)`, & Hamidoune `CH(q)` on ALL Finite Abelian Cayley
    `QFree(q)` Digraphs!** -/
theorem abelian_cayley_splitGame_nonpos {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    {q a b : ℕ} (hq : 2 ≤ q) (hab : a + b = q) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (S : Finset H) (h0 : (0 : H) ∉ S)
    (hqfree : ∀ j : ℕ, 1 ≤ j → j ≤ q → (0 : H) ∉ iterSumset S j) :
    let D := abelianCayleyDigraph S h0 (hqfree 2 (by omega) hq)
    let y : Fin (Fintype.card H) → ℝ := fun _ => (1 : ℝ) / (Fintype.card H : ℝ)
    (∀ i, 0 ≤ y i) ∧ (∑ i, y i = 1) ∧
      ∀ j, ((splitGameMat D q a b).transpose.mulVec y) j ≤ 0 := by
  intro D y
  have hcard_pos : 0 < Fintype.card H := Fintype.card_pos_iff.mpr ⟨0⟩
  have ⟨hball, _⟩ := abelian_cayley_ball_ge_td hq S h0 hqfree
  refine ⟨fun _ => by positivity, by simp [y, Finset.sum_const, hcard_pos.ne'], fun j => ?_⟩
  have hrow : ((splitGameMat D q a b).transpose.mulVec (fun _ => 1)) j ≤ 0 := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, splitGameMat_apply, mul_one,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h1 : ∑ i, D.adjMat i j = ((D.inNbrs j).card : ℝ) := by
      simp only [OrientedDigraph.adjMat, OrientedDigraph.inNbrs, Matrix.of_apply, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ => by split_ifs <;> norm_num
    have h2 : ∑ i, kBallMat a D i j = ((D.kInBall a j).card : ℝ) := by
      simp only [kBallMat, OrientedDigraph.kInBall, Matrix.of_apply, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ => by split_ifs <;> norm_num
    have h3 : ∑ i, kBallMat b D j i = ((D.kOutBall b j).card : ℝ) := by
      simp only [kBallMat, OrientedDigraph.kOutBall, Matrix.of_apply, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ => by split_ifs <;> norm_num
    rw [h1, h2, h3]
    have hdin : (D.inNbrs j).card = S.card := by
      let e := Fintype.equivFin H
      refine Finset.card_bij (fun i _ => e.symm j - e.symm i)
        (fun i hi => of_decide_eq_true (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h => e.symm.injective (sub_right_injective h))
        (fun s hs => ⟨e (e.symm j - s),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            decide_eq_true (by dsimp only [e]; rw [Equiv.symm_apply_apply]; simpa using hs)⟩,
          by simp [e.symm_apply_apply]⟩)
    have hba := (abelian_cayley_ball_card S h0 (hqfree 2 (by omega) hq) a j).2.2
    have hbb := (abelian_cayley_ball_card S h0 (hqfree 2 (by omega) hq) b j).2.1
    rw [hdin, hba, hbb]
    have hga : (a : ℝ) * (S.card : ℝ) ≤ ((sumsetUnion S a).card : ℝ) := by
      exact_mod_cast hball a ha1 (by omega)
    have hgb : (b : ℝ) * (S.card : ℝ) ≤ ((sumsetUnion S b).card : ℝ) := by
      exact_mod_cast hball b hb1 (by omega)
    have habR : (a : ℝ) + (b : ℝ) = (q : ℝ) := by exact_mod_cast hab
    nlinarith
  have hsc : ((splitGameMat D q a b).transpose.mulVec y) j =
      ((splitGameMat D q a b).transpose.mulVec (fun _ => 1)) j / (Fintype.card H : ℝ) := by
    simp only [y, Matrix.mulVec, dotProduct, mul_one]
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsc]; exact div_nonpos_of_nonpos_of_nonneg hrow (by positivity)

theorem abelian_cayley_compBall_nonpos {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    {q r : ℕ} (hq : 2 ≤ q) (hr1 : 1 ≤ r) (hr : r ≤ q - 1)
    (S : Finset H) (h0 : (0 : H) ∉ S)
    (hqfree : ∀ j : ℕ, 1 ≤ j → j ≤ q → (0 : H) ∉ iterSumset S j) :
    let D := abelianCayleyDigraph S h0 (hqfree 2 (by omega) hq)
    let y : Fin (Fintype.card H) → ℝ := fun _ => (1 : ℝ) / (Fintype.card H : ℝ)
    (∀ i, 0 ≤ y i) ∧ (∑ i, y i = 1) ∧
      ∀ j, ((compBallMat D q r).transpose.mulVec y) j ≤ 0 := by
  intro D y
  have h1 := abelian_cayley_splitGame_nonpos hq (show r + (q - r) = q by omega) hr1 (by omega) S h0 hqfree
  have h2 := abelian_cayley_splitGame_nonpos hq (show (q - r) + r = q by omega) (by omega) hr1 S h0 hqfree
  refine ⟨h1.1, h1.2.1, fun j => ?_⟩
  have heq : ((compBallMat D q r).transpose.mulVec y) j =
      (1 / 2 : ℝ) * (((splitGameMat D q r (q - r)).transpose.mulVec y) j +
        ((splitGameMat D q (q - r) r).transpose.mulVec y) j) := by
    simp only [compBallMat, Matrix.transpose_smul, Matrix.transpose_add, Matrix.mulVec, dotProduct,
      Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum]
  rw [heq]; linarith [h1.2.2 j, h2.2.2 j]

theorem abelian_cayley_gBar_nonpos {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    {q : ℕ} (hq : 3 ≤ q) (S : Finset H) (h0 : (0 : H) ∉ S)
    (hqfree : ∀ j : ℕ, 1 ≤ j → j ≤ q → (0 : H) ∉ iterSumset S j) :
    let D := abelianCayleyDigraph S h0 (hqfree 2 (by omega) (by omega))
    let y : Fin (Fintype.card H) → ℝ := fun _ => (1 : ℝ) / (Fintype.card H : ℝ)
    (∀ i, 0 ≤ y i) ∧ (∑ i, y i = 1) ∧
      ∀ j, ((gBarMat D q).transpose.mulVec y) j ≤ 0 :=
  abelian_cayley_compBall_nonpos (by omega) (by omega) (by omega) S h0 hqfree

/-- **Half-Girth Upgrade (`AG-4B(2)+(3)`):** `y = (1/|H|) · 1` certifies `v(Gbar_{2m}) ≤ 0` on
    ALL finite Abelian Cayley `QFree(m)` digraphs (`m ≥ 2`)! -/
theorem abelian_cayley_half_girth_gBar_2m_nonpos {H : Type*} [AddCommGroup H] [Fintype H]
    [DecidableEq H] {m : ℕ} (hm : 2 ≤ m) (S : Finset H) (h0 : (0 : H) ∉ S)
    (hqfree : ∀ j : ℕ, 1 ≤ j → j ≤ m → (0 : H) ∉ iterSumset S j) :
    let D := abelianCayleyDigraph S h0 (hqfree 2 (by omega) hm)
    let y : Fin (Fintype.card H) → ℝ := fun _ => (1 : ℝ) / (Fintype.card H : ℝ)
    (∀ i, 0 ≤ y i) ∧ (∑ i, y i = 1) ∧
      ∀ j, ((gBarMat D (2 * m)).transpose.mulVec y) j ≤ 0 := by
  intro D y
  have hcard_pos : 0 < Fintype.card H := Fintype.card_pos_iff.mpr ⟨0⟩
  have ⟨hball, _⟩ := abelian_cayley_ball_ge_td hm S h0 hqfree
  refine ⟨fun _ => by positivity, by simp [y, Finset.sum_const, hcard_pos.ne'], fun j => ?_⟩
  have hrow : ((gBarMat D (2 * m)).transpose.mulVec (fun _ => 1)) j ≤ 0 := by
    rw [gBarMat_even_eq]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, mul_one, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h1 : ∑ i, D.adjMat i j = ((D.inNbrs j).card : ℝ) := by
      simp only [OrientedDigraph.adjMat, OrientedDigraph.inNbrs, Matrix.of_apply, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ => by split_ifs <;> norm_num
    have h2 : ∑ i, kBallMat m D i j = ((D.kInBall m j).card : ℝ) := by
      simp only [kBallMat, OrientedDigraph.kInBall, Matrix.of_apply, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ => by split_ifs <;> norm_num
    have h3 : ∑ i, kBallMat m D j i = ((D.kOutBall m j).card : ℝ) := by
      simp only [kBallMat, OrientedDigraph.kOutBall, Matrix.of_apply, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ => by split_ifs <;> norm_num
    rw [h1, h2, h3]
    have hdin : (D.inNbrs j).card = S.card := by
      let e := Fintype.equivFin H
      refine Finset.card_bij (fun i _ => e.symm j - e.symm i)
        (fun i hi => of_decide_eq_true (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h => e.symm.injective (sub_right_injective h))
        (fun s hs => ⟨e (e.symm j - s),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            decide_eq_true (by dsimp only [e]; rw [Equiv.symm_apply_apply]; simpa using hs)⟩,
          by simp [e.symm_apply_apply]⟩)
    have hbm := abelian_cayley_ball_card S h0 (hqfree 2 (by omega) hm) m j
    rw [hdin, hbm.2.1, hbm.2.2]
    have hg : (m : ℝ) * (S.card : ℝ) ≤ ((sumsetUnion S m).card : ℝ) := by
      exact_mod_cast hball m (by omega) le_rfl
    linarith
  have hsc : ((gBarMat D (2 * m)).transpose.mulVec y) j =
      ((gBarMat D (2 * m)).transpose.mulVec (fun _ => 1)) j / (Fintype.card H : ℝ) := by
    simp only [y, Matrix.mulVec, dotProduct, mul_one]
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsc]; exact div_nonpos_of_nonpos_of_nonneg hrow (by positivity)

/-- Uniform dual closures of `OAI(t)` and `PB(t)` for ALL `1 ≤ t ≤ q` on Abelian Cayley `QFree(q)`. -/
theorem abelian_cayley_oai_pb_nonpos {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    {q t : ℕ} (hq : 2 ≤ q) (ht1 : 1 ≤ t) (htq : t ≤ q) (S : Finset H) (h0 : (0 : H) ∉ S)
    (hqfree : ∀ j : ℕ, 1 ≤ j → j ≤ q → (0 : H) ∉ iterSumset S j) :
    let D := abelianCayleyDigraph S h0 (hqfree 2 (by omega) hq)
    let y : Fin (Fintype.card H) → ℝ := fun _ => (1 : ℝ) / (Fintype.card H : ℝ)
    (∀ j, (((t : ℝ) • D.adjMat - kBallMat t D).transpose.mulVec y) j ≤ 0) ∧
    (∀ j, ((pbkMat t D).transpose.mulVec y) j ≤ 0) := by
  intro D y
  have ⟨hball, _⟩ := abelian_cayley_ball_ge_td hq S h0 hqfree
  have hdin : ∀ j, (D.inNbrs j).card = S.card := fun j => by
    let e := Fintype.equivFin H
    refine Finset.card_bij (fun i _ => e.symm j - e.symm i)
      (fun i hi => of_decide_eq_true (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h => e.symm.injective (sub_right_injective h))
      (fun s hs => ⟨e (e.symm j - s),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          decide_eq_true (by dsimp only [e]; rw [Equiv.symm_apply_apply]; simpa using hs)⟩,
        by simp [e.symm_apply_apply]⟩)
  have hg : (t : ℝ) * (S.card : ℝ) ≤ ((sumsetUnion S t).card : ℝ) := by
    exact_mod_cast hball t ht1 htq
  constructor <;> intro j
  · have hrow : (((t : ℝ) • D.adjMat - kBallMat t D).transpose.mulVec (fun _ => 1)) j ≤ 0 := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul, mul_one, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have h1 : ∑ i, D.adjMat i j = ((D.inNbrs j).card : ℝ) := by
        simp only [OrientedDigraph.adjMat, OrientedDigraph.inNbrs, Matrix.of_apply, Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun i _ => by split_ifs <;> norm_num
      have h2 : ∑ i, kBallMat t D i j = ((D.kInBall t j).card : ℝ) := by
        simp only [kBallMat, OrientedDigraph.kInBall, Matrix.of_apply, Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun i _ => by split_ifs <;> norm_num
      rw [h1, h2, hdin j, (abelian_cayley_ball_card S h0 (hqfree 2 (by omega) hq) t j).2.2]
      linarith
    have hsc : (((t : ℝ) • D.adjMat - kBallMat t D).transpose.mulVec y) j =
        (((t : ℝ) • D.adjMat - kBallMat t D).transpose.mulVec (fun _ => 1)) j / (Fintype.card H : ℝ) := by
      simp only [y, Matrix.mulVec, dotProduct, mul_one]
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hsc]; exact div_nonpos_of_nonpos_of_nonneg hrow (by positivity)
  · have hrow : ((pbkMat t D).transpose.mulVec (fun _ => 1)) j ≤ 0 := by
      simp only [pbkMat, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul, mul_one, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have h1 : ∑ i, D.adjMat i j = ((D.inNbrs j).card : ℝ) := by
        simp only [OrientedDigraph.adjMat, OrientedDigraph.inNbrs, Matrix.of_apply, Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun i _ => by split_ifs <;> norm_num
      have h2 : ∑ i, kBallMat t D j i = ((D.kOutBall t j).card : ℝ) := by
        simp only [kBallMat, OrientedDigraph.kOutBall, Matrix.of_apply, Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun i _ => by split_ifs <;> norm_num
      rw [h1, h2, hdin j, (abelian_cayley_ball_card S h0 (hqfree 2 (by omega) hq) t j).2.1]
      linarith
    have hsc : ((pbkMat t D).transpose.mulVec y) j =
        ((pbkMat t D).transpose.mulVec (fun _ => 1)) j / (Fintype.card H : ℝ) := by
      simp only [y, Matrix.mulVec, dotProduct, mul_one]
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hsc]; exact div_nonpos_of_nonpos_of_nonneg hrow (by positivity)

/-- **Hamidoune's Abelian Cayley `CH(q)` Theorem (5-Line Kneser Proof):** -/
theorem hamidoune_abelian_cayley_CH {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    {q : ℕ} (hq : 2 ≤ q) (S : Finset H) (h0 : (0 : H) ∉ S)
    (hqfree : ∀ j : ℕ, 1 ≤ j → j ≤ q → (0 : H) ∉ iterSumset S j) :
    let D := abelianCayleyDigraph S h0 (hqfree 2 (by omega) hq)
    ∃ i : Fin (Fintype.card H), q * (D.outNbrs i).card + 1 ≤ Fintype.card H := by
  intro D
  have hcard_pos : 0 < Fintype.card H := Fintype.card_pos_iff.mpr ⟨0⟩
  let i0 : Fin (Fintype.card H) := ⟨0, hcard_pos⟩
  refine ⟨i0, ?_⟩
  rw [(abelian_cayley_ball_card S h0 (hqfree 2 (by omega) hq) 1 i0).1]
  exact (abelian_cayley_ball_ge_td hq S h0 hqfree).2

end KneserSection

/-! ### Part 5 — Dyadic-Sum VT Closure (`AG-4C`), Unweighted `Δ⁺ ≤ 2` (`AG-4D`),
    & `lexSub` Product-Dual Closure (`AG-4E`) -/

/-- Helper: vertex-transitive `QFree(2^a)` digraph has `|B_{2^a}^+(u)| ≥ 2^a * d` (via `dyadic_oai_pow_bound`). -/
private lemma vt_oai_pow_ball_ge {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n)
    (hvt : ∀ u v : Fin n, ∃ σ : Equiv.Perm (Fin n),
      (∀ x y, D.adj (σ x) (σ y) = D.adj x y) ∧ σ u = v) :
    ∀ (a : ℕ), ¬D.hasDirectedCycleLe (2 ^ a) →
      ∀ u : Fin n, 2 ^ a * (D.outNbrs u).card ≤ (D.kOutBall (2 ^ a) u).card := by
  have hball_eq : ∀ (k : ℕ) (u v : Fin n), (D.kOutBall k u).card = (D.kOutBall k v).card := by
    intro k u v; obtain ⟨σ, hσ, huv⟩ := hvt u v
    have hwalk : ∀ t x y, D.hasWalk t (σ x) (σ y) ↔ D.hasWalk t x y := by
      intro t; induction t with
      | zero => intro x y; exact σ.injective.eq_iff
      | succ t ih =>
          intro x y; constructor
          · rintro ⟨w, h1, h2⟩; refine ⟨σ.symm w, ?_, (ih _ _).mp (by simpa using h2)⟩
            rw [← hσ x (σ.symm w)]; simpa using h1
          · rintro ⟨w, h1, h2⟩; exact ⟨σ w, by rwa [hσ], (ih _ _).mpr h2⟩
    refine Finset.card_bij (fun x _ => σ x)
      (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        obtain ⟨t, h1, h2, hw⟩ := (D.cumBall_eq_true_iff k u x).mp (Finset.mem_filter.mp hx).2
        rw [← huv]; exact (D.cumBall_eq_true_iff k (σ u) (σ x)).mpr ⟨t, h1, h2, (hwalk t u x).mpr hw⟩⟩)
      (fun _ _ _ _ h => σ.injective h)
      (fun y hy => ⟨σ.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        obtain ⟨t, h1, h2, hw⟩ := (D.cumBall_eq_true_iff k v y).mp (Finset.mem_filter.mp hy).2
        rw [← huv] at hw
        exact (D.cumBall_eq_true_iff k u (σ.symm y)).mpr ⟨t, h1, h2, (hwalk t u (σ.symm y)).mp (by simpa using hw)⟩⟩,
        σ.apply_symm_apply y⟩)
  have hdeg_eq : ∀ u v : Fin n, (D.outNbrs u).card = (D.outNbrs v).card := by
    intro u v; obtain ⟨σ, hσ, huv⟩ := hvt u v
    refine Finset.card_bij (fun x _ => σ x)
      (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [← huv, hσ]; exact (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ _ _ h => σ.injective h)
      (fun y hy => ⟨σ.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [← hσ u (σ.symm y), huv, σ.apply_symm_apply]; exact (Finset.mem_filter.mp hy).2⟩,
        σ.apply_symm_apply y⟩)
  intro a; induction a with
  | zero =>
      intro _ u; simp only [pow_zero, one_mul]
      exact Finset.card_le_card fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (D.cumBall_eq_true_iff 1 u v).mpr ⟨1, le_rfl, le_rfl, v, (Finset.mem_filter.mp hv).2, rfl⟩⟩
  | succ a ih =>
      intro hfree u
      have hfree_a : ¬D.hasDirectedCycleLe (2 ^ a) := D.not_hasDirectedCycleLe_of_le
        (by rw [pow_succ]; omega) hfree
      have hih := ih hfree_a u
      have h2r : 2 * 2 ^ a = 2 ^ (a + 1) := by ring
      have hdy := dyadic_oai_pow_bound (r := 2 ^ a) (Nat.one_le_two_pow) hn D (by rwa [h2r])
        (fun _ => (1 : ℝ) / (n : ℝ)) (fun _ => by positivity)
        (by simp [Finset.sum_const, hn.ne'])
      obtain ⟨i, hi⟩ := hdy
      have hst : ∀ k : ℕ, ¬D.hasDirectedCycleLe k → D.kStrictBall k i = D.kOutBall k i := fun k hf =>
        D.kStrictBall_eq_kOutBall hf i
      rw [hst (2 ^ a) hfree_a, hst (2 * 2 ^ a) (by rwa [h2r]), h2r] at hi
      simp only [Finset.sum_const, nsmul_eq_mul] at hi
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have hR : 2 * ((D.kOutBall (2 ^ a) i).card : ℝ) ≤ ((D.kOutBall (2 ^ (a + 1)) i).card : ℝ) := by
        have := mul_le_mul_of_nonneg_right hi hn_pos.le
        field_simp [hn_pos.ne'] at this; linarith
      have hN : 2 * (D.kOutBall (2 ^ a) i).card ≤ (D.kOutBall (2 ^ (a + 1)) i).card := by
        exact_mod_cast hR
      rw [hball_eq (2 ^ a) i u, hball_eq (2 ^ (a + 1)) i u] at hN
      calc 2 ^ (a + 1) * (D.outNbrs u).card
          = 2 * (2 ^ a * (D.outNbrs u).card) := by ring
        _ ≤ 2 * (D.kOutBall (2 ^ a) u).card := Nat.mul_le_mul_left 2 hih
        _ ≤ (D.kOutBall (2 ^ (a + 1)) u).card := hN

/-- **Theorem `AG-4C` (Non-Abelian Vertex-Transitive Closure at All Dyadic Sums `q = 2^a + 2^b`):**
    For every `a, b ≥ 1` and every finite vertex-transitive `QFree(2^a + 2^b)` digraph `D`,
    the uniform dual `y = (1/n) · 1` certifies `yᵀ M_comp^{(2^a + 2^b, 2^a)} ≤ 0`! -/
theorem dyadic_sum_vt_compBall_nonpos {n a b : ℕ} (hn : 0 < n) (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe (2 ^ a + 2 ^ b))
    (hvt : ∀ u v : Fin n, ∃ σ : Equiv.Perm (Fin n),
      (∀ x y, D.adj (σ x) (σ y) = D.adj x y) ∧ σ u = v) :
    let y : Fin n → ℝ := fun _ => (1 : ℝ) / (n : ℝ)
    (∀ i, 0 ≤ y i) ∧ (∑ i, y i = 1) ∧
      ∀ j, ((compBallMat D (2 ^ a + 2 ^ b) (2 ^ a)).transpose.mulVec y) j ≤ 0 := by
  intro y
  have hba := vt_oai_pow_ball_ge hn D hvt a (D.not_hasDirectedCycleLe_of_le (Nat.le_add_right _ _) hfree)
  have hbb := vt_oai_pow_ball_ge hn D hvt b (D.not_hasDirectedCycleLe_of_le (Nat.le_add_left _ _) hfree)
  have hdeg_in_eq_out : ∀ u : Fin n, (D.inNbrs u).card = (D.outNbrs u).card := by
    have hall : ∀ v w : Fin n, (D.outNbrs v).card = (D.outNbrs w).card := fun v w => by
      obtain ⟨σ, hσ, hvw⟩ := hvt v w
      refine Finset.card_bij (fun x _ => σ x)
        (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hvw, hσ]; exact (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ _ _ h => σ.injective h)
        (fun z hz => ⟨σ.symm z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [← hσ v (σ.symm z), hvw, σ.apply_symm_apply]; exact (Finset.mem_filter.mp hz).2⟩,
          σ.apply_symm_apply z⟩)
    have hall_in : ∀ v w : Fin n, (D.inNbrs v).card = (D.inNbrs w).card := fun v w => by
      obtain ⟨σ, hσ, hvw⟩ := hvt v w
      refine Finset.card_bij (fun x _ => σ x)
        (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hvw, hσ]; exact (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ _ _ h => σ.injective h)
        (fun z hz => ⟨σ.symm z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [← hσ (σ.symm z) v, hvw, σ.apply_symm_apply]; exact (Finset.mem_filter.mp hz).2⟩,
          σ.apply_symm_apply z⟩)
    have hsum : ∑ v : Fin n, (D.inNbrs v).card = ∑ v : Fin n, (D.outNbrs v).card := by
      simp_rw [OrientedDigraph.inNbrs, OrientedDigraph.outNbrs, Finset.card_filter]
      exact Finset.sum_comm
    intro u
    have h1 : ∑ v : Fin n, (D.inNbrs v).card = n * (D.inNbrs u).card := by
      simp_rw [hall_in _ u]; simp
    have h2 : ∑ v : Fin n, (D.outNbrs v).card = n * (D.outNbrs u).card := by
      simp_rw [hall _ u]; simp
    rw [h1, h2] at hsum; exact Nat.eq_of_mul_eq_mul_left hn hsum
  have hkin_eq_kout : ∀ (k : ℕ) (u : Fin n), (D.kInBall k u).card = (D.kOutBall k u).card := by
    intro k
    have hwalk : ∀ (σ : Equiv.Perm (Fin n)), (∀ x y, D.adj (σ x) (σ y) = D.adj x y) →
        ∀ t x y, D.hasWalk t (σ x) (σ y) ↔ D.hasWalk t x y := fun σ hσ t => by
      induction t with
      | zero => intro x y; exact σ.injective.eq_iff
      | succ t ih =>
          intro x y; constructor
          · rintro ⟨w, h1, h2⟩; refine ⟨σ.symm w, ?_, (ih _ _).mp (by simpa using h2)⟩
            rw [← hσ x (σ.symm w)]; simpa using h1
          · rintro ⟨w, h1, h2⟩; exact ⟨σ w, by rwa [hσ], (ih _ _).mpr h2⟩
    have hall_o : ∀ v w : Fin n, (D.kOutBall k v).card = (D.kOutBall k w).card := fun v w => by
      obtain ⟨σ, hσ, hvw⟩ := hvt v w
      refine Finset.card_bij (fun x _ => σ x)
        (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          obtain ⟨t, h1, h2, hw⟩ := (D.cumBall_eq_true_iff k v x).mp (Finset.mem_filter.mp hx).2
          rw [← hvw]; exact (D.cumBall_eq_true_iff k (σ v) (σ x)).mpr ⟨t, h1, h2, (hwalk σ hσ t v x).mpr hw⟩⟩)
        (fun _ _ _ _ h => σ.injective h)
        (fun z hz => ⟨σ.symm z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          obtain ⟨t, h1, h2, hw⟩ := (D.cumBall_eq_true_iff k w z).mp (Finset.mem_filter.mp hz).2
          rw [← hvw] at hw
          exact (D.cumBall_eq_true_iff k v (σ.symm z)).mpr ⟨t, h1, h2, (hwalk σ hσ t v (σ.symm z)).mp (by simpa using hw)⟩⟩,
          σ.apply_symm_apply z⟩)
    have hall_i : ∀ v w : Fin n, (D.kInBall k v).card = (D.kInBall k w).card := fun v w => by
      obtain ⟨σ, hσ, hvw⟩ := hvt v w
      refine Finset.card_bij (fun x _ => σ x)
        (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          obtain ⟨t, h1, h2, hw⟩ := (D.cumBall_eq_true_iff k x v).mp (Finset.mem_filter.mp hx).2
          rw [← hvw]; exact (D.cumBall_eq_true_iff k (σ x) (σ v)).mpr ⟨t, h1, h2, (hwalk σ hσ t x v).mpr hw⟩⟩)
        (fun _ _ _ _ h => σ.injective h)
        (fun z hz => ⟨σ.symm z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          obtain ⟨t, h1, h2, hw⟩ := (D.cumBall_eq_true_iff k z w).mp (Finset.mem_filter.mp hz).2
          rw [← hvw] at hw
          exact (D.cumBall_eq_true_iff k (σ.symm z) v).mpr ⟨t, h1, h2, (hwalk σ hσ t (σ.symm z) v).mp (by simpa using hw)⟩⟩,
          σ.apply_symm_apply z⟩)
    have hsum : ∑ v : Fin n, (D.kInBall k v).card = ∑ v : Fin n, (D.kOutBall k v).card := by
      simp_rw [OrientedDigraph.kInBall, OrientedDigraph.kOutBall, Finset.card_filter]
      exact Finset.sum_comm
    intro u
    have h1 : ∑ v : Fin n, (D.kInBall k v).card = n * (D.kInBall k u).card := by
      simp_rw [hall_i _ u]; simp
    have h2 : ∑ v : Fin n, (D.kOutBall k v).card = n * (D.kOutBall k u).card := by
      simp_rw [hall_o _ u]; simp
    rw [h1, h2] at hsum; exact Nat.eq_of_mul_eq_mul_left hn hsum
  refine ⟨fun _ => by positivity, by simp [y, Finset.sum_const, hn.ne'], fun j => ?_⟩
  have hrow : ((compBallMat D (2 ^ a + 2 ^ b) (2 ^ a)).transpose.mulVec (fun _ => 1)) j ≤ 0 := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, compBallMat_apply, mul_one]
    have hsub : 2 ^ a + 2 ^ b - 2 ^ a = 2 ^ b := Nat.add_sub_cancel_left _ _
    rw [hsub]
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
    have h1 : ∑ i, D.adjMat i j = ((D.inNbrs j).card : ℝ) := by
      simp only [OrientedDigraph.adjMat, OrientedDigraph.inNbrs, Matrix.of_apply, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ => by split_ifs <;> norm_num
    have h2 : ∀ k, ∑ i, kBallMat k D i j = ((D.kInBall k j).card : ℝ) := fun k => by
      simp only [kBallMat, OrientedDigraph.kInBall, Matrix.of_apply, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ => by split_ifs <;> norm_num
    have h3 : ∀ k, ∑ i, kBallMat k D j i = ((D.kOutBall k j).card : ℝ) := fun k => by
      simp only [kBallMat, OrientedDigraph.kOutBall, Matrix.of_apply, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ => by split_ifs <;> norm_num
    rw [h1, h2 (2 ^ a), h3 (2 ^ a), h2 (2 ^ b), h3 (2 ^ b),
      hdeg_in_eq_out j, hkin_eq_kout (2 ^ a) j, hkin_eq_kout (2 ^ b) j]
    have hbaR : (2 ^ a : ℝ) * ((D.outNbrs j).card : ℝ) ≤ ((D.kOutBall (2 ^ a) j).card : ℝ) := by
      exact_mod_cast hba j
    have hbbR : (2 ^ b : ℝ) * ((D.outNbrs j).card : ℝ) ≤ ((D.kOutBall (2 ^ b) j).card : ℝ) := by
      exact_mod_cast hbb j
    push_cast; linarith
  have hsc : ((compBallMat D (2 ^ a + 2 ^ b) (2 ^ a)).transpose.mulVec y) j =
      ((compBallMat D (2 ^ a + 2 ^ b) (2 ^ a)).transpose.mulVec (fun _ => 1)) j / (n : ℝ) := by
    simp only [y, Matrix.mulVec, dotProduct, mul_one]
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsc]; exact div_nonpos_of_nonpos_of_nonneg hrow (by positivity)

/-- Corollary (`AG-4C`): `Gbar_{2^{a+1}}` holds on ALL finite vertex-transitive `QFree(2^{a+1})`. -/
theorem dyadic_pow_vt_gBar_nonpos {n a : ℕ} (hn : 0 < n) (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe (2 ^ (a + 1)))
    (hvt : ∀ u v : Fin n, ∃ σ : Equiv.Perm (Fin n),
      (∀ x y, D.adj (σ x) (σ y) = D.adj x y) ∧ σ u = v) :
    let y : Fin n → ℝ := fun _ => (1 : ℝ) / (n : ℝ)
    (∀ i, 0 ≤ y i) ∧ (∑ i, y i = 1) ∧
      ∀ j, ((gBarMat D (2 ^ (a + 1))).transpose.mulVec y) j ≤ 0 := by
  have hq : 2 ^ (a + 1) = 2 ^ a + 2 ^ a := by ring
  have hd : 2 ^ (a + 1) / 2 = 2 ^ a := by rw [hq]; omega
  change (∀ i, 0 ≤ _) ∧ _ ∧ ∀ j, ((compBallMat D (2 ^ (a + 1)) (2 ^ (a + 1) / 2)).transpose.mulVec _ ) j ≤ 0
  rw [hd, hq]
  exact dyadic_sum_vt_compBall_nonpos hn D (by rwa [← hq]) hvt

/-- Corollary (`AG-4C`): `M_comp^{(6, 2)}` holds on ALL finite vertex-transitive `QFree(6)`. -/
theorem vt_qfree6_compBall_6_2_nonpos {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 6)
    (hvt : ∀ u v : Fin n, ∃ σ : Equiv.Perm (Fin n),
      (∀ x y, D.adj (σ x) (σ y) = D.adj x y) ∧ σ u = v) :
    let y : Fin n → ℝ := fun _ => (1 : ℝ) / (n : ℝ)
    (∀ i, 0 ≤ y i) ∧ (∑ i, y i = 1) ∧
      ∀ j, ((compBallMat D 6 2).transpose.mulVec y) j ≤ 0 := by
  have h := dyadic_sum_vt_compBall_nonpos (a := 1) (b := 2) hn D (by simpa using hfree) hvt
  exact h

/-- **Theorem `AG-4D` (Part 1):** Every strongly connected `QFree(q)` digraph with `δ⁺(D) ≤ 1`
    (no `Δ⁺` bound!) has a vertex `u` with `(Gbar_q *ᵥ 1)_u ≤ 0`! -/
theorem sc_minOutDeg1_gBar_nonpos {n q : ℕ} (hq : 3 ≤ q) (hn : 0 < n)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe q)
    (hsc : ∀ u v : Fin n, u ≠ v → ∃ t : ℕ, 1 ≤ t ∧ D.hasWalk t u v)
    (hmin : ∃ u : Fin n, (D.outNbrs u).card ≤ 1) :
    ∃ u : Fin n, (gBarMat D q).mulVec (fun _ => 1) u ≤ 0 := by
  obtain ⟨u, hu⟩ := hmin
  refine ⟨u, ?_⟩
  have hrow : (gBarMat D q).mulVec (fun _ => 1) u =
      (q : ℝ) * ((D.outNbrs u).card : ℝ) -
        (1 / 2 : ℝ) * (((D.kOutBall (q / 2) u).card : ℝ) + ((D.kInBall (q / 2) u).card : ℝ) +
          ((D.kOutBall (q - q / 2) u).card : ℝ) + ((D.kInBall (q - q / 2) u).card : ℝ)) := by
    rw [gBarMat, compBallMat_mulVec_apply]; simp
  rw [hrow]
  by_cases hd0 : (D.outNbrs u).card = 0
  · rw [hd0]; simp; positivity
  have hd1 : (D.outNbrs u).card = 1 := by omega
  have hne1 : 2 ≤ n := by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (D.outNbrs u).card)
    have hvu : v ≠ u := fun h => by subst h; have := (Finset.mem_filter.mp hv).2; rw [D.irrefl] at this; cases this
    have : ({u, v} : Finset (Fin n)).card = 2 := Finset.card_pair hvu.symm
    have hle := Finset.card_le_univ ({u, v} : Finset (Fin n))
    rw [this, Fintype.card_fin] at hle; exact hle
  have hout_ex : ∀ v : Fin n, ∃ w : Fin n, D.adj v w = true := fun v => by
    let w0 : Fin n := ⟨(v.val + 1) % n, Nat.mod_lt _ hn⟩
    have hne : v ≠ w0 := fun h => by
      have hv := congrArg Fin.val h; dsimp [w0] at hv; have := v.isLt
      by_cases h1 : v.val + 1 < n
      · rw [Nat.mod_eq_of_lt h1] at hv; omega
      · rw [show v.val + 1 = n by omega, Nat.mod_self] at hv; omega
    obtain ⟨t, ht1, hw⟩ := hsc v w0 hne
    cases t with
    | zero => omega
    | succ t' => obtain ⟨w, hvw, _⟩ := hw; exact ⟨w, hvw⟩
  have hin_ex : ∀ v : Fin n, ∃ w : Fin n, D.adj w v = true := fun v => by
    let w0 : Fin n := ⟨(v.val + 1) % n, Nat.mod_lt _ hn⟩
    have hne : w0 ≠ v := fun h => by
      have hv := congrArg Fin.val h; dsimp [w0] at hv; have := v.isLt
      by_cases h1 : v.val + 1 < n
      · rw [Nat.mod_eq_of_lt h1] at hv; omega
      · rw [show v.val + 1 = n by omega, Nat.mod_self] at hv; omega
    obtain ⟨t, ht1, hw⟩ := hsc w0 v hne
    have hlast : ∀ t' a b, D.hasWalk (t' + 1) a b → ∃ w, D.adj w b = true := by
      intro t'; induction t' with
      | zero => intro a b ⟨c, hac, hcb⟩; change c = b at hcb; subst c; exact ⟨a, hac⟩
      | succ t' ih => intro a b ⟨c, _, hcb⟩; exact ih c b hcb
    cases t with
    | zero => omega
    | succ t' => exact hlast t' w0 v hw
  have hwalk_out_ge : ∀ k, k ≤ q → k ≤ (D.kOutBall k u).card := fun k hk => by
    have hpath : ∀ t, ∃ f : Fin (t + 1) → Fin n,
        f 0 = u ∧ ∀ i : Fin t, D.adj (f i.castSucc) (f i.succ) = true := by
      intro t; induction t with
      | zero => exact ⟨fun _ => u, rfl, fun i => Fin.elim0 i⟩
      | succ t ih =>
          obtain ⟨f, hf0, hfA⟩ := ih
          obtain ⟨w, hw⟩ := hout_ex (f (Fin.last t))
          refine ⟨Fin.snoc f w, by simpa using hf0, fun i => ?_⟩
          refine Fin.lastCases ?_ (fun j => ?_) i
          · rw [show (Fin.last t).succ = Fin.last (t + 1) from rfl, Fin.snoc_last,
              Fin.snoc_castSucc]; exact hw
          · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hfA j
    obtain ⟨f, hf0, hfA⟩ := hpath k
    have hwalk_seg : ∀ a b : Fin (k + 1), a.val ≤ b.val → D.hasWalk (b.val - a.val) (f a) (f b) := by
      intro a b hab
      obtain ⟨d, hd⟩ : ∃ d, b.val = a.val + d := ⟨b.val - a.val, by omega⟩
      have hsub : b.val - a.val = d := by omega
      rw [hsub]; clear hsub
      induction d generalizing b with
      | zero =>
          have : a = b := Fin.ext (by omega)
          subst this; rfl
      | succ d ih =>
          let b' : Fin (k + 1) := ⟨a.val + d, by omega⟩
          have hb'_last : D.adj (f b') (f b) = true := by
            have := hfA ⟨a.val + d, by omega⟩
            have h1 : (⟨a.val + d, by omega⟩ : Fin k).castSucc = b' := Fin.ext rfl
            have h2 : (⟨a.val + d, by omega⟩ : Fin k).succ = b := Fin.ext (by show a.val + d + 1 = b.val; omega)
            rwa [h1, h2] at this
          have h1 : D.hasWalk d (f a) (f b') := ih b' (show a.val ≤ a.val + d by omega) (by show a.val + d = a.val + d; rfl)
          have h2 : D.hasWalk 1 (f b') (f b) := ⟨f b, hb'_last, rfl⟩
          have ht := D.hasWalk_trans h1 h2
          exact ht
    have hinj : Function.Injective f := fun a b hab => by
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hw := hwalk_seg a b hlt.le; rw [hab] at hw
        exact hfree ⟨b.val - a.val, by omega, by omega, f b, hw⟩
      · have hw := hwalk_seg b a hgt.le; rw [hab] at hw
        exact hfree ⟨a.val - b.val, by omega, by omega, f b, hw⟩
    let S : Finset (Fin n) := (Finset.univ.filter fun i : Fin (k + 1) => 1 ≤ i.val).image f
    have hSc : S.card = k := by
      rw [Finset.card_image_of_injective _ hinj]
      have : (Finset.univ.filter fun i : Fin (k + 1) => 1 ≤ i.val) = Finset.univ.erase 0 := by
        ext i; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
        exact ⟨fun h heq => by subst heq; exact absurd h (by simp),
               fun h => Nat.pos_of_ne_zero fun hv => h (Fin.ext hv)⟩
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin]; omega
    calc k = S.card := hSc.symm
      _ ≤ (D.kOutBall k u).card := Finset.card_le_card fun v hv => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
        have hi1 := (Finset.mem_filter.mp hi).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (D.cumBall_eq_true_iff k u (f i)).mpr ⟨i.val, hi1, by omega, by
            have := hwalk_seg 0 i (Nat.zero_le _); simpa [hf0] using this⟩⟩
  have hwalk_in_ge : ∀ k, k ≤ q → k ≤ (D.kInBall k u).card := fun k hk => by
    have hpath : ∀ t, ∃ f : Fin (t + 1) → Fin n,
        f 0 = u ∧ ∀ i : Fin t, D.adj (f i.succ) (f i.castSucc) = true := by
      intro t; induction t with
      | zero => exact ⟨fun _ => u, rfl, fun i => Fin.elim0 i⟩
      | succ t ih =>
          obtain ⟨f, hf0, hfA⟩ := ih
          obtain ⟨w, hw⟩ := hin_ex (f (Fin.last t))
          refine ⟨Fin.snoc f w, by simpa using hf0, fun i => ?_⟩
          refine Fin.lastCases ?_ (fun j => ?_) i
          · rw [show (Fin.last t).succ = Fin.last (t + 1) from rfl, Fin.snoc_last,
              Fin.snoc_castSucc]; exact hw
          · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hfA j
    obtain ⟨f, hf0, hfA⟩ := hpath k
    have hwalk_seg : ∀ a b : Fin (k + 1), a.val ≤ b.val → D.hasWalk (b.val - a.val) (f b) (f a) := by
      intro a b hab
      obtain ⟨d, hd⟩ : ∃ d, b.val = a.val + d := ⟨b.val - a.val, by omega⟩
      have hsub : b.val - a.val = d := by omega
      rw [hsub]; clear hsub
      induction d generalizing b with
      | zero =>
          have : a = b := Fin.ext (by omega)
          subst this; rfl
      | succ d ih =>
          let b' : Fin (k + 1) := ⟨a.val + d, by omega⟩
          have hb'_last : D.adj (f b) (f b') = true := by
            have := hfA ⟨a.val + d, by omega⟩
            have h1 : (⟨a.val + d, by omega⟩ : Fin k).castSucc = b' := Fin.ext rfl
            have h2 : (⟨a.val + d, by omega⟩ : Fin k).succ = b := Fin.ext (by show a.val + d + 1 = b.val; omega)
            rwa [h1, h2] at this
          exact ⟨f b', hb'_last, ih b' (show a.val ≤ a.val + d by omega) (by show a.val + d = a.val + d; rfl)⟩
    have hinj : Function.Injective f := fun a b hab => by
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hw := hwalk_seg a b hlt.le; rw [hab] at hw
        exact hfree ⟨b.val - a.val, by omega, by omega, f b, hw⟩
      · have hw := hwalk_seg b a hgt.le; rw [hab] at hw
        exact hfree ⟨a.val - b.val, by omega, by omega, f b, hw⟩
    let S : Finset (Fin n) := (Finset.univ.filter fun i : Fin (k + 1) => 1 ≤ i.val).image f
    have hSc : S.card = k := by
      rw [Finset.card_image_of_injective _ hinj]
      have : (Finset.univ.filter fun i : Fin (k + 1) => 1 ≤ i.val) = Finset.univ.erase 0 := by
        ext i; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
        exact ⟨fun h heq => by subst heq; exact absurd h (by simp),
               fun h => Nat.pos_of_ne_zero fun hv => h (Fin.ext hv)⟩
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin]; omega
    calc k = S.card := hSc.symm
      _ ≤ (D.kInBall k u).card := Finset.card_le_card fun v hv => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
        have hi1 := (Finset.mem_filter.mp hi).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (D.cumBall_eq_true_iff k (f i) u).mpr ⟨i.val, hi1, by omega, by
            have := hwalk_seg 0 i (Nat.zero_le _); simpa [hf0] using this⟩⟩
  have ho1 : ((q / 2 : ℕ) : ℝ) ≤ ((D.kOutBall (q / 2) u).card : ℝ) := by
    exact_mod_cast hwalk_out_ge (q / 2) (by omega)
  have hi1 : ((q / 2 : ℕ) : ℝ) ≤ ((D.kInBall (q / 2) u).card : ℝ) := by
    exact_mod_cast hwalk_in_ge (q / 2) (by omega)
  have ho2 : ((q - q / 2 : ℕ) : ℝ) ≤ ((D.kOutBall (q - q / 2) u).card : ℝ) := by
    exact_mod_cast hwalk_out_ge (q - q / 2) (by omega)
  have hi2 : ((q - q / 2 : ℕ) : ℝ) ≤ ((D.kInBall (q - q / 2) u).card : ℝ) := by
    exact_mod_cast hwalk_in_ge (q - q / 2) (by omega)
  have hsumq : ((q / 2 : ℕ) : ℝ) + ((q - q / 2 : ℕ) : ℝ) = (q : ℝ) := by
    exact_mod_cast Nat.add_sub_cancel' (Nat.div_le_self q 2)
  rw [hd1]; push_cast; linarith

/-- **Theorem `AG-4D` (All-`q` Unweighted `Δ⁺(D) ≤ 2` Closure for `Gbar_q`):**
    For EVERY `q ≥ 3` and EVERY finite `QFree(q)` digraph `D` with `Δ⁺(D) ≤ 2`,
    there exists a vertex `u` with `(Gbar_q *ᵥ 1)_u ≤ 0`! -/
theorem maxDegOut2_unweighted_gBar_nonpos {n q : ℕ} (hq : 3 ≤ q) (hn : 0 < n)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe q)
    (hmax : ∀ v : Fin n, (D.outNbrs v).card ≤ 2) :
    ∃ u : Fin n, (gBarMat D q).mulVec (fun _ => 1) u ≤ 0 := by
  obtain ⟨S, hSne, hS_closed, hS_sc⟩ := exists_terminal_scc_local hn D
  let m := S.card
  have hm_pos : 0 < m := Finset.card_pos.mpr hSne
  let eS : Fin m ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let DS : OrientedDigraph m :=
    { adj := fun a b => D.adj (eS a).val (eS b).val
      irrefl := fun a => D.irrefl _
      antisymm := fun a b h => D.antisymm _ _ h }
  have hwalk_lift : ∀ k a b, DS.hasWalk k a b → D.hasWalk k (eS a).val (eS b).val := by
    intro k; induction k with
    | zero => intro a b h; change a = b at h; subst h; rfl
    | succ k ih => intro a b ⟨w, h1, h2⟩; exact ⟨(eS w).val, h1, ih w b h2⟩
  have hDS_free : ¬DS.hasDirectedCycleLe q := fun ⟨t, h1, h2, a, hw⟩ =>
    hfree ⟨t, h1, h2, (eS a).val, hwalk_lift t a a hw⟩
  have hDS_out_eq : ∀ a : Fin m, (DS.outNbrs a).card = (D.outNbrs (eS a).val).card := fun a =>
    Finset.card_bij (fun b _ => (eS b).val)
      (fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩)
      (fun _ _ _ _ h => eS.injective (Subtype.ext h))
      (fun v hv => by
        have hvS : v ∈ S := hS_closed _ (eS a).property v (Finset.mem_filter.mp hv).2
        exact ⟨eS.symm ⟨v, hvS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          dsimp only [DS]; rw [show (eS (eS.symm ⟨v, hvS⟩)).val = v from
            congrArg Subtype.val (eS.apply_symm_apply _)]; exact (Finset.mem_filter.mp hv).2⟩,
          congrArg Subtype.val (eS.apply_symm_apply _)⟩)
  have hDS_row_ge : ∀ a : Fin m, (gBarMat D q).mulVec (fun _ => 1) (eS a).val ≤
      (gBarMat DS q).mulVec (fun _ => 1) a := fun a => by
    rw [gBarMat, gBarMat, compBallMat_mulVec_apply, compBallMat_mulVec_apply]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hDS_out_eq a]
    have hO : ∀ k, (DS.kOutBall k a).card ≤ (D.kOutBall k (eS a).val).card := fun k =>
      Finset.card_le_card_of_injOn (fun b => (eS b).val)
        (fun b hb => by
          obtain ⟨t, h1, h2, hw⟩ := (DS.cumBall_eq_true_iff k a b).mp (Finset.mem_filter.mp hb).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (D.cumBall_eq_true_iff k _ _).mpr ⟨t, h1, h2, hwalk_lift t a b hw⟩⟩)
        (fun _ _ _ _ h => eS.injective (Subtype.ext h))
    have hI : ∀ k, (DS.kInBall k a).card ≤ (D.kInBall k (eS a).val).card := fun k =>
      Finset.card_le_card_of_injOn (fun b => (eS b).val)
        (fun b hb => by
          obtain ⟨t, h1, h2, hw⟩ := (DS.cumBall_eq_true_iff k b a).mp (Finset.mem_filter.mp hb).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (D.cumBall_eq_true_iff k _ _).mpr ⟨t, h1, h2, hwalk_lift t b a hw⟩⟩)
        (fun _ _ _ _ h => eS.injective (Subtype.ext h))
    have h1 : ((DS.kOutBall (q / 2) a).card : ℝ) ≤ ((D.kOutBall (q / 2) (eS a).val).card : ℝ) := by exact_mod_cast hO _
    have h2 : ((DS.kInBall (q / 2) a).card : ℝ) ≤ ((D.kInBall (q / 2) (eS a).val).card : ℝ) := by exact_mod_cast hI _
    have h3 : ((DS.kOutBall (q - q / 2) a).card : ℝ) ≤ ((D.kOutBall (q - q / 2) (eS a).val).card : ℝ) := by exact_mod_cast hO _
    have h4 : ((DS.kInBall (q - q / 2) a).card : ℝ) ≤ ((D.kInBall (q - q / 2) (eS a).val).card : ℝ) := by exact_mod_cast hI _
    linarith
  have hDS_sc : ∀ a b : Fin m, a ≠ b → ∃ t : ℕ, 1 ≤ t ∧ DS.hasWalk t a b := by
    have hlift : ∀ t (u v : Fin n) (hu : u ∈ S) (hv : v ∈ S), D.hasWalk t u v →
        DS.hasWalk t (eS.symm ⟨u, hu⟩) (eS.symm ⟨v, hv⟩) := by
      intro t; induction t with
      | zero => intro u v hu hv h; change u = v at h; subst h; rfl
      | succ t ih =>
          intro u v hu hv ⟨w, huw, hwv⟩
          have hwS : w ∈ S := hS_closed u hu w huw
          refine ⟨eS.symm ⟨w, hwS⟩, ?_, ih w v hwS hv hwv⟩
          dsimp only [DS]
          rw [show (eS (eS.symm ⟨u, hu⟩)).val = u from congrArg Subtype.val (eS.apply_symm_apply _),
              show (eS (eS.symm ⟨w, hwS⟩)).val = w from congrArg Subtype.val (eS.apply_symm_apply _)]
          exact huw
    intro a b hab
    obtain ⟨t, ht1, hw⟩ := hS_sc _ (eS a).property _ (eS b).property (fun h => hab (eS.injective (Subtype.ext h)))
    have h := hlift t (eS a).val (eS b).val (eS a).property (eS b).property hw
    simp only [Subtype.coe_eta, eS.symm_apply_apply] at h; exact ⟨t, ht1, h⟩
  by_cases hmin1 : ∃ a : Fin m, (DS.outNbrs a).card ≤ 1
  · obtain ⟨a, ha⟩ := sc_minOutDeg1_gBar_nonpos hq hm_pos DS hDS_free hDS_sc hmin1
    exact ⟨(eS a).val, (hDS_row_ge a).trans ha⟩
  -- Every vertex in `DS` has out-degree EXACTLY `2`!
  push Not at hmin1
  have hdeg2 : ∀ a : Fin m, (DS.outNbrs a).card = 2 := fun a =>
    le_antisymm (by rw [hDS_out_eq a]; exact hmax _) (hmin1 a)
  -- Key induction: `|B_t^+(a)| ≥ min(2 * t, q + 1)` for every `a : Fin m` and `t ≥ 1`!
  have hball_ge : ∀ (a : Fin m) (t : ℕ), 1 ≤ t → min (2 * t) (q + 1) ≤ (DS.kOutBall t a).card := by
    intro a t ht1; induction t with
    | zero => omega
    | succ t ih =>
        cases t with
        | zero =>
            have hsub : DS.outNbrs a ⊆ DS.kOutBall 1 a := fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (DS.cumBall_eq_true_iff 1 a v).mpr ⟨1, le_rfl, le_rfl, v, (Finset.mem_filter.mp hv).2, rfl⟩⟩
            have hle := Finset.card_le_card hsub; rw [hdeg2 a] at hle
            exact le_trans (min_le_left _ _) (by simpa using hle)
        | succ t' =>
            have hprev := ih (by omega)
            let B := DS.kOutBall (t' + 1) a
            let Bn := DS.kOutBall (t' + 2) a
            have hB_sub : B ⊆ Bn := fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              obtain ⟨k, h1, h2, hw⟩ := (DS.cumBall_eq_true_iff (t' + 1) a v).mp (Finset.mem_filter.mp hv).2
              exact (DS.cumBall_eq_true_iff (t' + 2) a v).mpr ⟨k, h1, by omega, hw⟩⟩
            have hB_ne : B.Nonempty := Finset.card_pos.mp (by
              have : 1 ≤ min (2 * (t' + 1)) (q + 1) := by omega
              exact lt_of_lt_of_le (by omega : 0 < min (2 * (t' + 1)) (q + 1)) hprev)
            by_cases hsink : ∃ w ∈ B, ∀ z ∈ B, DS.adj w z ≠ true
            · obtain ⟨w, hwB, hno⟩ := hsink
              have hdisj : Disjoint B (DS.outNbrs w) := Finset.disjoint_left.mpr fun z hzB hzw =>
                hno z hzB (Finset.mem_filter.mp hzw).2
              have hsub : B ∪ DS.outNbrs w ⊆ Bn := Finset.union_subset hB_sub fun z hz => by
                obtain ⟨k, h1, h2, hw⟩ := (DS.cumBall_eq_true_iff (t' + 1) a w).mp (Finset.mem_filter.mp hwB).2
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (DS.cumBall_eq_true_iff (t' + 2) a z).mpr
                    ⟨k + 1, by omega, by omega, DS.hasWalk_trans hw (show DS.hasWalk 1 w z from ⟨z, (Finset.mem_filter.mp hz).2, rfl⟩)⟩⟩
              have hle := Finset.card_le_card hsub
              rw [Finset.card_union_of_disjoint hdisj, hdeg2 w] at hle
              change min (2 * (t' + 2)) (q + 1) ≤ Bn.card
              change min (2 * (t' + 1)) (q + 1) ≤ B.card at hprev
              omega
            · push Not at hsink
              obtain ⟨k, h1, h2, c, hc⟩ := exists_cycle_of_min_outdeg_pos DS B hB_ne hsink
              have hB_gt : q + 1 ≤ B.card := by
                by_contra hlt; exact hDS_free ⟨k, h1, by omega, c, hc⟩
              have hle := Finset.card_le_card hB_sub
              change min (2 * (t' + 2)) (q + 1) ≤ Bn.card
              exact le_trans (min_le_right _ _) (hB_gt.trans hle)
  -- Sum `(Gbar_q(DS) 1)_a` over `a : Fin m`!
  have hsum_le : ∑ a : Fin m, (gBarMat DS q).mulVec (fun _ => 1) a ≤ 0 := by
    have hrow : ∀ a : Fin m, (gBarMat DS q).mulVec (fun _ => 1) a =
        2 * (q : ℝ) - (1 / 2 : ℝ) * (((DS.kOutBall (q / 2) a).card : ℝ) +
          ((DS.kInBall (q / 2) a).card : ℝ) + ((DS.kOutBall (q - q / 2) a).card : ℝ) +
          ((DS.kInBall (q - q / 2) a).card : ℝ)) := fun a => by
      rw [gBarMat, compBallMat_mulVec_apply]; simp [hdeg2 a]; ring
    simp_rw [hrow, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
    have hswap : ∀ k : ℕ, ∑ a : Fin m, ((DS.kInBall k a).card : ℝ) =
        ∑ a : Fin m, ((DS.kOutBall k a).card : ℝ) := fun k => by
      have : ∑ a : Fin m, (DS.kInBall k a).card = ∑ a : Fin m, (DS.kOutBall k a).card := by
        simp_rw [OrientedDigraph.kInBall, OrientedDigraph.kOutBall, Finset.card_filter]
        exact Finset.sum_comm
      exact_mod_cast this
    rw [hswap (q / 2), hswap (q - q / 2)]
    have h1 : ∀ a : Fin m, 2 * ((q / 2 : ℕ) : ℝ) ≤ ((DS.kOutBall (q / 2) a).card : ℝ) := fun a => by
      have hmin_eq : min (2 * (q / 2)) (q + 1) = 2 * (q / 2) := by omega
      have hnat := hball_ge a (q / 2) (by omega); rw [hmin_eq] at hnat; exact_mod_cast hnat
    have h2 : ∀ a : Fin m, 2 * ((q - q / 2 : ℕ) : ℝ) ≤ ((DS.kOutBall (q - q / 2) a).card : ℝ) := fun a => by
      have hmin_eq : min (2 * (q - q / 2)) (q + 1) = 2 * (q - q / 2) := by omega
      have hnat := hball_ge a (q - q / 2) (by omega); rw [hmin_eq] at hnat; exact_mod_cast hnat
    have hs1 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => h1 a
    have hs2 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => h2 a
    have hqeq : (2 * ((q / 2 : ℕ) : ℝ)) + (2 * ((q - q / 2 : ℕ) : ℝ)) = 2 * (q : ℝ) := by
      have : (q / 2 : ℕ) + (q - q / 2) = q := by omega
      have : ((q / 2 : ℕ) : ℝ) + ((q - q / 2 : ℕ) : ℝ) = (q : ℝ) := by exact_mod_cast this
      linarith
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs1 hs2 ⊢
    nlinarith
  obtain ⟨a, ha⟩ : ∃ a : Fin m, (gBarMat DS q).mulVec (fun _ => 1) a ≤ 0 := by
    by_contra hall; push Not at hall
    have hpos : 0 < ∑ a : Fin m, (gBarMat DS q).mulVec (fun _ => 1) a :=
      Finset.sum_pos (fun a _ => hall a) ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
    linarith
  exact ⟨(eS a).val, (hDS_row_ge a).trans ha⟩

/-- **`lexSub` Cumulative Ball Formula (`AG-4E(1)`):**
    For `1 ≤ t ≤ q` and `QFree(q)` factors `H, B_a`, `cumBall t` in `lexSub H B` equals
    `(B a).cumBall t` inside a block and `H.cumBall t` across distinct blocks! -/
lemma lexSub_cumBall_eq {r q t : ℕ} (H : OrientedDigraph r) {sz : Fin r → ℕ}
    (hsz : ∀ a : Fin r, 0 < sz a) (B : (a : Fin r) → OrientedDigraph (sz a))
    (hH : ¬H.hasDirectedCycleLe q) (ht1 : 1 ≤ t) (htq : t ≤ q)
    (x y : Fin (Fintype.card (Σ a : Fin r, Fin (sz a)))) :
    let e := Fintype.equivFin (Σ a : Fin r, Fin (sz a))
    (lexSub H B).cumBall t x y =
      if h : (e.symm x).1 = (e.symm y).1 then (B (e.symm x).1).cumBall t (e.symm x).2 (h ▸ (e.symm y).2)
      else H.cumBall t (e.symm x).1 (e.symm y).1 := by
  intro e
  have _ := ht1
  have hadj_s : ∀ (a : Fin r) (u v : Fin (sz a)) (p q : Fin (Fintype.card (Σ x : Fin r, Fin (sz x)))),
      e.symm p = ⟨a, u⟩ → e.symm q = ⟨a, v⟩ → (lexSub H B).adj p q = (B a).adj u v :=
    fun a u v p q hp hq => by
      have hgen : ∀ (s1 s2 : Σ x : Fin r, Fin (sz x)), s1 = ⟨a, u⟩ → s2 = ⟨a, v⟩ →
          (if h : s1.1 = s2.1 then (B s1.1).adj s1.2 (h ▸ s2.2) else H.adj s1.1 s2.1) = (B a).adj u v := by
        rintro _ _ rfl rfl; simp
      exact hgen _ _ hp hq
  have hadj_d : ∀ (a b : Fin r) (u : Fin (sz a)) (v : Fin (sz b))
      (p q : Fin (Fintype.card (Σ x : Fin r, Fin (sz x)))),
      a ≠ b → e.symm p = ⟨a, u⟩ → e.symm q = ⟨b, v⟩ → (lexSub H B).adj p q = H.adj a b :=
    fun a b u v p q hab hp hq => by
      have hgen : ∀ (s1 s2 : Σ x : Fin r, Fin (sz x)), s1 = ⟨a, u⟩ → s2 = ⟨b, v⟩ →
          (if h : s1.1 = s2.1 then (B s1.1).adj s1.2 (h ▸ s2.2) else H.adj s1.1 s2.1) = H.adj a b := by
        rintro _ _ rfl rfl; simp [hab]
      exact hgen _ _ hp hq
  have hproj : ∀ k p q, 1 ≤ k → (lexSub H B).hasWalk k p q →
      (∃ h : (e.symm p).1 = (e.symm q).1, (B (e.symm p).1).hasWalk k (e.symm p).2 (h ▸ (e.symm q).2)) ∨
      ∃ k', 1 ≤ k' ∧ k' ≤ k ∧ H.hasWalk k' (e.symm p).1 (e.symm q).1 := by
    intro k; induction k with
    | zero => intro _ _ hk; omega
    | succ k ih =>
        intro p q _ ⟨w, hpw, hwq⟩
        rcases hp : e.symm p with ⟨a, u⟩
        rcases hw : e.symm w with ⟨c, z⟩
        rcases hq : e.symm q with ⟨b, v⟩
        cases k with
        | zero =>
            change w = q at hwq; subst hwq
            have hcb : c = b := congrArg Sigma.fst (hw.symm.trans hq)
            subst hcb
            have hzv : z = v := eq_of_heq (Sigma.ext_iff.mp (hw.symm.trans hq)).2
            subst hzv
            by_cases hab : a = c
            · subst hab
              have : (B a).adj u z = true := by rwa [← hadj_s a u z p w hp hw]
              exact Or.inl ⟨rfl, z, this, rfl⟩
            · have : H.adj a c = true := by rwa [← hadj_d a c u z p w hab hp hw]
              exact Or.inr ⟨1, le_rfl, le_rfl, c, this, rfl⟩
        | succ k' =>
            have ih' := ih w q (by omega) hwq
            by_cases hac : a = c
            · subst hac
              have hpw' : (B a).adj u z = true := by rwa [← hadj_s a u z p w hp hw]
              rcases ih' with ⟨hcb, hwalk⟩ | ⟨k', hk1, hk2, hwalk⟩
              · rw [hw, hq] at hcb; dsimp only at hcb; subst hcb
                have hwalk' : (B a).hasWalk (k' + 1) z v := by
                  have hcast : ∀ (s1 s2 : Σ x : Fin r, Fin (sz x)) (h12 : s1.1 = s2.1),
                      s1 = ⟨a, z⟩ → s2 = ⟨a, v⟩ →
                      (B s1.1).hasWalk (k' + 1) s1.2 (h12 ▸ s2.2) →
                      (B a).hasWalk (k' + 1) z v := by
                    rintro _ _ _ rfl rfl hw0; exact hw0
                  exact hcast _ _ hcb hw hq hwalk
                exact Or.inl ⟨rfl, z, hpw', hwalk'⟩
              · exact Or.inr ⟨k', hk1, by omega, by simpa [hp, hw, hq] using hwalk⟩
            · have hpw' : H.adj a c = true := by rwa [← hadj_d a c u z p w hac hp hw]
              rcases ih' with ⟨hcb, _⟩ | ⟨k', hk1, hk2, hwalk⟩
              · rw [hw, hq] at hcb; dsimp only at hcb; subst hcb
                exact Or.inr ⟨1, le_rfl, by omega, c, hpw', rfl⟩
              · exact Or.inr ⟨k' + 1, by omega, by omega,
                  ⟨c, hpw', by simpa [hw, hq] using hwalk⟩⟩
  have hlift_same : ∀ k a u v, (B a).hasWalk k u v →
      (lexSub H B).hasWalk k (e ⟨a, u⟩) (e ⟨a, v⟩) := by
    intro k; induction k with
    | zero => intro a u v h; change u = v at h; subst h; rfl
    | succ k ih =>
        intro a u v ⟨w, huw, hwv⟩
        exact ⟨e ⟨a, w⟩, by rw [hadj_s a u w _ _ (e.symm_apply_apply _) (e.symm_apply_apply _)]; exact huw,
          ih a w v hwv⟩
  have hlift_diff : ∀ k a b (u : Fin (sz a)) (v : Fin (sz b)), 1 ≤ k → H.hasWalk k a b →
      (lexSub H B).hasWalk k (e ⟨a, u⟩) (e ⟨b, v⟩) := by
    intro k; induction k with
    | zero => intro _ _ _ _ hk; omega
    | succ k ih =>
        intro a b u v _ ⟨c, hac, hcb⟩
        have hne : a ≠ c := fun h => by subst h; rw [H.irrefl] at hac; cases hac
        cases k with
        | zero =>
            change c = b at hcb; subst hcb
            exact ⟨e ⟨c, v⟩, by rw [hadj_d a c u v _ _ hne (e.symm_apply_apply _) (e.symm_apply_apply _)]; exact hac, rfl⟩
        | succ k' =>
            let z : Fin (sz c) := ⟨0, hsz c⟩
            exact ⟨e ⟨c, z⟩, by rw [hadj_d a c u z _ _ hne (e.symm_apply_apply _) (e.symm_apply_apply _)]; exact hac,
              ih c b z v (by omega) hcb⟩
  rcases hx : e.symm x with ⟨a, u⟩
  rcases hy : e.symm y with ⟨b, v⟩
  have hx' : x = e ⟨a, u⟩ := by rw [← hx, e.apply_symm_apply]
  have hy' : y = e ⟨b, v⟩ := by rw [← hy, e.apply_symm_apply]
  subst hx'; subst hy'
  apply Bool.eq_iff_iff.mpr
  by_cases hab : a = b
  · subst hab; simp only [↓reduceDIte]
    rw [(lexSub H B).cumBall_eq_true_iff, (B a).cumBall_eq_true_iff]
    constructor
    · rintro ⟨m, hm1, hmt, hw⟩
      rcases hproj m (e ⟨a, u⟩) (e ⟨a, v⟩) hm1 hw with ⟨heq, hwB⟩ | ⟨m', hm'1, hm'2, hwH⟩
      · have hcast : ∀ (s1 s2 : Σ x : Fin r, Fin (sz x)) (h12 : s1.1 = s2.1),
            s1 = ⟨a, u⟩ → s2 = ⟨a, v⟩ →
            (B s1.1).hasWalk m s1.2 (h12 ▸ s2.2) → (B a).hasWalk m u v := by
          rintro _ _ _ rfl rfl hw0; exact hw0
        exact ⟨m, hm1, hmt, hcast _ _ heq (e.symm_apply_apply _) (e.symm_apply_apply _) hwB⟩
      · exact absurd ⟨m', hm'1, by omega, a, by simpa [e.symm_apply_apply] using hwH⟩ hH
    · rintro ⟨m, hm1, hmt, hw⟩; exact ⟨m, hm1, hmt, hlift_same m a u v hw⟩
  · simp only [hab, ↓reduceDIte]
    rw [(lexSub H B).cumBall_eq_true_iff, H.cumBall_eq_true_iff]
    constructor
    · rintro ⟨m, hm1, hmt, hw⟩
      rcases hproj m (e ⟨a, u⟩) (e ⟨b, v⟩) hm1 hw with ⟨heq, _⟩ | ⟨m', hm'1, hm'2, hwH⟩
      · simp [e.symm_apply_apply] at heq; exact absurd heq hab
      · exact ⟨m', hm'1, by omega, by simpa [e.symm_apply_apply] using hwH⟩
    · rintro ⟨m, hm1, hmt, hw⟩; exact ⟨m, hm1, hmt, hlift_diff m a b u v hm1 hw⟩

/-- **Theorem `AG-4E(1)` (`lexSub` Product-Dual Closure for `M_comp^{(q,r)}`):**
    If `H, B_a ∈ QFree(q)` with nonempty blocks `sz a > 0`, `pᵀ M_comp^{(q,r)}(H) ≤ 0ᵀ`,
    and `(y^{(a)})ᵀ M_comp^{(q,r)}(B_a) ≤ 0ᵀ` (`p, y^{(a)} ≥ 0`), then
    `Y_{(a, u)} := p_a * y^{(a)}_u` certifies `Yᵀ M_comp^{(q,r)}(lexSub H B) ≤ 0ᵀ`! -/
theorem lexSub_compBall_dual_closure {r q k : ℕ} (H : OrientedDigraph r) {sz : Fin r → ℕ}
    (hsz : ∀ a : Fin r, 0 < sz a) (B : (a : Fin r) → OrientedDigraph (sz a))
    (hH : ¬H.hasDirectedCycleLe q) (hkq : k ≤ q) (hk1 : 1 ≤ k) (hqk : q - k ≤ q)
    (p : Fin r → ℝ) (hp_nn : ∀ a, 0 ≤ p a)
    (hp_dual : ∀ b : Fin r, ((compBallMat H q k).transpose.mulVec p) b ≤ 0)
    (y : (a : Fin r) → Fin (sz a) → ℝ) (hy_nn : ∀ a u, 0 ≤ y a u)
    (hy_sum : ∀ a, ∑ u : Fin (sz a), y a u = 1)
    (hy_dual : ∀ a u, ((compBallMat (B a) q k).transpose.mulVec (y a)) u ≤ 0) :
    let e := Fintype.equivFin (Σ a : Fin r, Fin (sz a))
    let Y : Fin (Fintype.card (Σ a : Fin r, Fin (sz a))) → ℝ :=
      fun x => p (e.symm x).1 * y (e.symm x).1 (e.symm x).2
    (∀ x, 0 ≤ Y x) ∧
      ∀ z, ((compBallMat (lexSub H B) q k).transpose.mulVec Y) z ≤ 0 := by
  intro e Y
  refine ⟨fun x => mul_nonneg (hp_nn _) (hy_nn _ _), fun z => ?_⟩
  rcases hz : e.symm z with ⟨b, v⟩
  have hz' : z = e ⟨b, v⟩ := by rw [← hz, e.apply_symm_apply]
  subst hz'
  have hent : ∀ a u, compBallMat (lexSub H B) q k (e ⟨a, u⟩) (e ⟨b, v⟩) =
      if h : a = b then compBallMat (B b) q k (h ▸ u) v else compBallMat H q k a b := by
    intro a u
    by_cases hab : a = b
    · subst hab; simp only [↓reduceDIte, compBallMat_apply]
      have ha_eq : (lexSub H B).adjMat (e ⟨a, u⟩) (e ⟨a, v⟩) = (B a).adjMat u v := by
        have hbool : (lexSub H B).adj (e ⟨a, u⟩) (e ⟨a, v⟩) = (B a).adj u v := by
          have hgen : ∀ (s1 s2 : Σ x : Fin r, Fin (sz x)), s1 = ⟨a, u⟩ → s2 = ⟨a, v⟩ →
              (if h : s1.1 = s2.1 then (B s1.1).adj s1.2 (h ▸ s2.2) else H.adj s1.1 s2.1) = (B a).adj u v := by
            rintro _ _ rfl rfl; simp
          exact hgen _ _ (e.symm_apply_apply _) (e.symm_apply_apply _)
        simp only [OrientedDigraph.adjMat, Matrix.of_apply, hbool]
      have hb_eq : ∀ m, 1 ≤ m → m ≤ q →
          kBallMat m (lexSub H B) (e ⟨a, u⟩) (e ⟨a, v⟩) = kBallMat m (B a) u v ∧
          kBallMat m (lexSub H B) (e ⟨a, v⟩) (e ⟨a, u⟩) = kBallMat m (B a) v u := fun m h1 h2 => by
        have hbool : ∀ u1 u2 : Fin (sz a), (lexSub H B).cumBall m (e ⟨a, u1⟩) (e ⟨a, u2⟩) = (B a).cumBall m u1 u2 :=
          fun u1 u2 => by
            have h := lexSub_cumBall_eq H hsz B hH h1 h2 (e ⟨a, u1⟩) (e ⟨a, u2⟩)
            have hgen : ∀ (s1 s2 : Σ x : Fin r, Fin (sz x)), s1 = ⟨a, u1⟩ → s2 = ⟨a, u2⟩ →
                (if h : s1.1 = s2.1 then (B s1.1).cumBall m s1.2 (h ▸ s2.2) else H.cumBall m s1.1 s2.1) =
                  (B a).cumBall m u1 u2 := by
              rintro _ _ rfl rfl; simp
            exact h.trans (hgen _ _ (e.symm_apply_apply _) (e.symm_apply_apply _))
        exact ⟨by simp only [kBallMat, Matrix.of_apply, hbool u v],
               by simp only [kBallMat, Matrix.of_apply, hbool v u]⟩
      by_cases hqk1 : 1 ≤ q - k
      · rw [ha_eq, (hb_eq k hk1 hkq).1, (hb_eq k hk1 hkq).2,
          (hb_eq (q - k) hqk1 hqk).1, (hb_eq (q - k) hqk1 hqk).2]
      · have hqk0 : q - k = 0 := by omega
        have h0eq : ∀ (n' : ℕ) (D' : OrientedDigraph n') (x1 x2 : Fin n'), kBallMat 0 D' x1 x2 = 0 :=
          fun _ D' x1 x2 => by
            simp only [kBallMat, Matrix.of_apply]
            have : D'.cumBall 0 x1 x2 ≠ true := fun h => by
              obtain ⟨t, ht1, ht2, _⟩ := (D'.cumBall_eq_true_iff 0 x1 x2).mp h; omega
            simp [this]
        rw [ha_eq, (hb_eq k hk1 hkq).1, (hb_eq k hk1 hkq).2, hqk0, h0eq, h0eq, h0eq, h0eq]
    · simp only [hab, ↓reduceDIte, compBallMat_apply]
      have ha_eq : (lexSub H B).adjMat (e ⟨a, u⟩) (e ⟨b, v⟩) = H.adjMat a b := by
        have hbool : (lexSub H B).adj (e ⟨a, u⟩) (e ⟨b, v⟩) = H.adj a b := by
          have hgen : ∀ (s1 s2 : Σ x : Fin r, Fin (sz x)), s1 = ⟨a, u⟩ → s2 = ⟨b, v⟩ →
              (if h : s1.1 = s2.1 then (B s1.1).adj s1.2 (h ▸ s2.2) else H.adj s1.1 s2.1) = H.adj a b := by
            rintro _ _ rfl rfl; simp [hab]
          exact hgen _ _ (e.symm_apply_apply _) (e.symm_apply_apply _)
        simp only [OrientedDigraph.adjMat, Matrix.of_apply, hbool]
      have hb_eq : ∀ m, 1 ≤ m → m ≤ q →
          kBallMat m (lexSub H B) (e ⟨a, u⟩) (e ⟨b, v⟩) = kBallMat m H a b ∧
          kBallMat m (lexSub H B) (e ⟨b, v⟩) (e ⟨a, u⟩) = kBallMat m H b a := fun m h1 h2 => by
        have hbool : ∀ (a1 b1 : Fin r) (u1 : Fin (sz a1)) (v1 : Fin (sz b1)), a1 ≠ b1 →
            (lexSub H B).cumBall m (e ⟨a1, u1⟩) (e ⟨b1, v1⟩) = H.cumBall m a1 b1 :=
          fun a1 b1 u1 v1 hne => by
            have h := lexSub_cumBall_eq H hsz B hH h1 h2 (e ⟨a1, u1⟩) (e ⟨b1, v1⟩)
            have hgen : ∀ (s1 s2 : Σ x : Fin r, Fin (sz x)), s1 = ⟨a1, u1⟩ → s2 = ⟨b1, v1⟩ →
                (if h : s1.1 = s2.1 then (B s1.1).cumBall m s1.2 (h ▸ s2.2) else H.cumBall m s1.1 s2.1) =
                  H.cumBall m a1 b1 := by
              rintro _ _ rfl rfl; simp [hne]
            exact h.trans (hgen _ _ (e.symm_apply_apply _) (e.symm_apply_apply _))
        exact ⟨by simp only [kBallMat, Matrix.of_apply, hbool a b u v hab],
               by simp only [kBallMat, Matrix.of_apply, hbool b a v u (Ne.symm hab)]⟩
      by_cases hqk1 : 1 ≤ q - k
      · rw [ha_eq, (hb_eq k hk1 hkq).1, (hb_eq k hk1 hkq).2,
          (hb_eq (q - k) hqk1 hqk).1, (hb_eq (q - k) hqk1 hqk).2]
      · have hqk0 : q - k = 0 := by omega
        have h0eq : ∀ (n' : ℕ) (D' : OrientedDigraph n') (x1 x2 : Fin n'), kBallMat 0 D' x1 x2 = 0 :=
          fun _ D' x1 x2 => by
            simp only [kBallMat, Matrix.of_apply]
            have : D'.cumBall 0 x1 x2 ≠ true := fun h => by
              obtain ⟨t, ht1, ht2, _⟩ := (D'.cumBall_eq_true_iff 0 x1 x2).mp h; omega
            simp [this]
        rw [ha_eq, (hb_eq k hk1 hkq).1, (hb_eq k hk1 hkq).2, hqk0, h0eq, h0eq, h0eq, h0eq]
  have hsum : ((compBallMat (lexSub H B) q k).transpose.mulVec Y) (e ⟨b, v⟩) =
      ((compBallMat H q k).transpose.mulVec p) b +
        p b * ((compBallMat (B b) q k).transpose.mulVec (y b)) v := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [← Equiv.sum_comp e, Fintype.sum_sigma]
    have hdiag : ∀ a : Fin r,
        ∑ u : Fin (sz a), compBallMat (lexSub H B) q k (e ⟨a, u⟩) (e ⟨b, v⟩) * Y (e ⟨a, u⟩) =
        compBallMat H q k a b * p a +
          if h : a = b then p b * ∑ u : Fin (sz b), compBallMat (B b) q k u v * y b u else 0 := by
      intro a
      have hY_eq : ∀ u : Fin (sz a), Y (e ⟨a, u⟩) = p a * y a u := fun u => by
        dsimp only [Y]; rw [e.symm_apply_apply]
      rw [Finset.sum_congr rfl fun u _ => by rw [hent a u, hY_eq u]]
      by_cases hab : a = b
      · subst hab; simp only [↓reduceDIte]
        have hHbb : compBallMat H q k a a = 0 := by
          rw [compBallMat_apply]
          have h0 : ∀ m, m ≤ q → kBallMat m H a a = 0 := fun m hm => by
            simp only [kBallMat, Matrix.of_apply]
            have : H.cumBall m a a ≠ true := fun h => by
              obtain ⟨t, h1, h2, hw⟩ := (H.cumBall_eq_true_iff m a a).mp h
              exact hH ⟨t, h1, by omega, a, hw⟩
            simp [this]
          simp [OrientedDigraph.adjMat, H.irrefl, h0 k hkq, h0 (q - k) hqk]
        rw [hHbb, zero_mul, zero_add, Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ => by ring
      · simp only [hab, ↓reduceDIte, add_zero]
        calc ∑ u : Fin (sz a), compBallMat H q k a b * (p a * y a u)
            = compBallMat H q k a b * p a * ∑ u : Fin (sz a), y a u := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
          _ = compBallMat H q k a b * p a := by rw [hy_sum a, mul_one]
    simp_rw [hdiag, Finset.sum_add_distrib]
    simp
  rw [hsum]
  exact add_nonpos (hp_dual b) (mul_nonpos_of_nonneg_of_nonpos (hp_nn b) (hy_dual b v))

end DATG.Capstone
