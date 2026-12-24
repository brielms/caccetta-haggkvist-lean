/-
  LeanCH/DATG/AllQComplementaryPencil.lean
  Stage `§5.23` Modular Leaf Module #2 (Module 26) — All-`q` Complementary-Ball
  Pencil `M^{(q,r)}(λ)`, Left Endpoint `G̲_q^{(r)}`, Exact 4-Way
  Parabolic–Clipping–Cut-Minimization–Tilted-Cut Equivalence, Quadruple-Coincidence
  Deletion Ceiling, Growing-Height-`(⌊q/2⌋ + 1)` DAG `PE(q)` Closures, Duality &
  Shell-Skew Dual-Cone Comparison (`Ext #4` E4-1, E4-2(2B), E4-3(3A–3B), E4-5(5A–5B)),
  and Finite Simultaneous Signed Transport Sufficiency (`Astra DATG v12 §V.1`).

  Part of the modularized `DATG.Capstone` theorem catalog.
-/
import LeanCH.DATG.AllQComplementaryGames
import LeanCH.DATG.ParabolicAndPKER

open scoped BigOperators Classical
open Finset

namespace DATG.Capstone

/-! ==========================================================================
    §5.23B. All-`q` Complementary Pencil, Sharp-Window DAG `PE(q)`,
            Duality/Shell-Skew Cones, and Signed Transport Sufficiency
    ========================================================================== -/

/-! ### Part 1 — Canonical All-`q` Pencil & 4-Way Equivalence (`Ext #4 E4-1`) -/

/-- Symmetric complementary ball matrix
    `H_comp^{(q,r)} = (1/2) (H_r + H_rᵀ + H_{q-r} + H_{q-r}ᵀ)`. -/
noncomputable def compBallSymMat {n : ℕ} (D : OrientedDigraph n) (q r : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (kBallMat r D + (kBallMat r D).transpose +
    kBallMat (q - r) D + (kBallMat (q - r) D).transpose)

/-- Symmetric core matrix `E^{(q,r)} = (q/2) (A + Aᵀ) - H_comp^{(q,r)}`. -/
noncomputable def compSymCoreMat {n : ℕ} (D : OrientedDigraph n) (q r : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ((q : ℝ) / 2) • (D.adjMat + D.adjMat.transpose) - compBallSymMat D q r

/-- Poset-normalized symmetric core matrix `Ẽ^{(q,r)} = (1 / (q - 2)) E^{(q,r)}`. -/
noncomputable def compNormCoreMat {n : ℕ} (D : OrientedDigraph n) (q r : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (1 / ((q : ℝ) - 2)) • compSymCoreMat D q r

/-- All-`q` pure-skew complementary pencil `M^{(q,r)}(λ) = E^{(q,r)} + λ (A - Aᵀ)`. -/
noncomputable def compPencilMat {n : ℕ} (D : OrientedDigraph n) (q r : ℕ) (lam : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  compSymCoreMat D q r + lam • (D.adjMat - D.adjMat.transpose)

/-- All-`q` left endpoint `G̲_q^{(r)} = M^{(q,r)}((q - 2) / 2)`. -/
noncomputable def gUnderMat {n : ℕ} (D : OrientedDigraph n) (q r : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  compPencilMat D q r (((q : ℝ) - 2) / 2)

/-- Pointwise All-`q` Parabolic Envelope `PE^{(q,r)}(φ)` on `(D, w)`. -/
def AllQParabolicEnvelopeHolds {n : ℕ} (D : OrientedDigraph n) (q r : ℕ)
    (w : Fin n → ℝ) (phi : ℝ) : Prop :=
  (1 + phi ^ 2 / 4) * (∑ i : Fin n, w i * ((compNormCoreMat D q r).mulVec w) i) ≤
    ∑ i : Fin n, |w i * ((D.adjMat - D.adjMat.transpose).mulVec w) i +
      phi * (w i * ((compNormCoreMat D q r).mulVec w) i)|

lemma compBallSymMat_apply {n : ℕ} (D : OrientedDigraph n) (q r : ℕ) (i j : Fin n) :
    compBallSymMat D q r i j =
      (1 / 2 : ℝ) * (kBallMat r D i j + kBallMat r D j i +
        kBallMat (q - r) D i j + kBallMat (q - r) D j i) := by
  simp [compBallSymMat, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply]

lemma compSymCoreMat_apply {n : ℕ} (D : OrientedDigraph n) (q r : ℕ) (i j : Fin n) :
    compSymCoreMat D q r i j =
      ((q : ℝ) / 2) * (D.adjMat i j + D.adjMat j i) - compBallSymMat D q r i j := by
  simp [compSymCoreMat, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.transpose_apply]; ring

lemma compSymCoreMat_symm {n : ℕ} (D : OrientedDigraph n) (q r : ℕ) (i j : Fin n) :
    compSymCoreMat D q r j i = compSymCoreMat D q r i j := by
  simp only [compSymCoreMat_apply, compBallSymMat_apply]; ring

lemma compPencilMat_apply {n : ℕ} (D : OrientedDigraph n) (q r : ℕ) (lam : ℝ) (i j : Fin n) :
    compPencilMat D q r lam i j =
      (lam + (q : ℝ) / 2) * D.adjMat i j - (lam - (q : ℝ) / 2) * D.adjMat j i -
        compBallSymMat D q r i j := by
  simp only [compPencilMat, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.transpose_apply, smul_eq_mul, compSymCoreMat_apply]
  ring

/-- Midpoint identity: `M^{(q,r)}(q / 2) = compBallMat D q r`. -/
theorem compPencilMat_midpoint_eq_compBallMat {n : ℕ} (D : OrientedDigraph n) (q r : ℕ) :
    compPencilMat D q r ((q : ℝ) / 2) = compBallMat D q r := by
  ext i j
  rw [compPencilMat_apply, compBallMat_apply, compBallSymMat_apply]
  ring

private lemma kBallMat_eq_adjMat_of_isTransitive {n t : ℕ} (ht : 1 ≤ t)
    (D : OrientedDigraph n) (htr : D.IsTransitive) :
    kBallMat t D = D.adjMat := by
  have hwalk_adj : ∀ (m : ℕ) (u v : Fin n), 1 ≤ m → D.hasWalk m u v → D.adj u v = true := by
    intro m; induction m with
    | zero => intro _ _ h; omega
    | succ m ih =>
        intro u v _ ⟨w, huw, hwv⟩
        cases m with
        | zero => change w = v at hwv; rwa [← hwv]
        | succ m' => exact htr u w v huw (ih w v (by omega) hwv)
  ext i j
  simp only [kBallMat, OrientedDigraph.adjMat, Matrix.of_apply]
  have hiff : D.cumBall t i j = true ↔ D.adj i j = true := by
    rw [D.cumBall_eq_true_iff]
    exact ⟨fun ⟨m, hm1, _, hw⟩ => hwalk_adj m i j hm1 hw,
      fun h => ⟨1, le_rfl, ht, ⟨j, h, rfl⟩⟩⟩
  by_cases ha : D.adj i j = true <;> simp [ha, hiff]

/-- **Theorem `E4-1(1)` (Universal Poset Invariance):**
    On any finite poset `D`, `Ẽ^{(q,r)}(D) = (1/2) (A + Aᵀ)` independently of `q ≥ 3` and `1 ≤ r < q`. -/
theorem compNormCoreMat_poset_invariant {n q r : ℕ} (hq : 3 ≤ q) (hr1 : 1 ≤ r) (hrq : r < q)
    (D : OrientedDigraph n) (htr : D.IsTransitive) :
    compNormCoreMat D q r = (1 / 2 : ℝ) • (D.adjMat + D.adjMat.transpose) := by
  have hq2 : (q : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have h1 := kBallMat_eq_adjMat_of_isTransitive hr1 D htr
  have h2 := kBallMat_eq_adjMat_of_isTransitive (show 1 ≤ q - r by omega) D htr
  ext i j
  simp only [compNormCoreMat, compSymCoreMat_apply, compBallSymMat_apply, h1, h2,
    Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
  field_simp [hq2]; ring

private lemma qfree_kBallMat_pair_le {n q a b : ℕ} (D : OrientedDigraph n)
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

/-- **Theorem `E4-1(2a)` (Left-Endpoint `CH(q - 1)` Domination on `QFree(q)`):**
    `G̲_q^{(r)} ≥ I + (q - 1) A - J` entrywise on every `QFree(q)` digraph. -/
theorem gUnder_qfree_ge_ch_pred {n q r : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe q) (hr : r ≤ q) (i j : Fin n) :
    (if i = j then (1 : ℝ) else 0) + ((q : ℝ) - 1) * D.adjMat i j - 1 ≤
      gUnderMat D q r i j := by
  rw [gUnderMat, compPencilMat_apply, compBallSymMat_apply]
  have h1 := qfree_kBallMat_pair_le D hfree (a := r) (b := q - r) (by omega) i j
  have h2 := qfree_kBallMat_pair_le D hfree (a := q - r) (b := r) (by omega) i j
  have hAji : 0 ≤ D.adjMat j i := D.adjMat_nonneg j i
  split_ifs at h1 h2 ⊢ <;> linarith

/-- **Theorem `E4-1(2a)` (Exact `WeightedCHAt (q - 1)` on `QFree(q)` from `v(G̲_q^{(r)}) ≤ 0`):** -/
theorem gUnder_qfree_le_zero_implies_weightedCH_pred {n q r : ℕ} (hq : 1 ≤ q) (hr : r ≤ q)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe q)
    (hdual : ∃ y : Fin n → ℝ, (∀ i, 0 ≤ y i) ∧ (∑ i, y i = 1) ∧
      ∀ j, ((gUnderMat D q r).transpose.mulVec y) j ≤ 0)
    (x : Fin n → ℝ) (hx_nn : ∀ i, 0 ≤ x i) (hx_sum : ∑ i, x i = 1) :
    ∃ i : Fin n, x i + ((q - 1 : ℕ) : ℝ) * (∑ j ∈ D.outNbrs i, x j) ≤ 1 := by
  obtain ⟨y, hy_nn, hy_sum, hy_le⟩ := hdual
  have hqsub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub hq, Nat.cast_one]
  rw [hqsub]
  have hsum_le : ∑ i : Fin n, y i * (x i + ((q : ℝ) - 1) * (∑ j ∈ D.outNbrs i, x j) - 1) ≤ 0 := by
    calc ∑ i, y i * (x i + ((q : ℝ) - 1) * (∑ j ∈ D.outNbrs i, x j) - 1)
        = ∑ i, ∑ j, y i * ((if i = j then (1 : ℝ) else 0) + ((q : ℝ) - 1) * D.adjMat i j - 1) * x j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← D.adjMat_mulVec_eq_sum_outNbrs x i]
            have h1 : x i + ((q : ℝ) - 1) * ∑ j, D.adjMat i j * x j - 1 =
                ∑ j, ((if i = j then (1 : ℝ) else 0) + ((q : ℝ) - 1) * D.adjMat i j - 1) * x j := by
              have hpt : ∀ j : Fin n,
                  ((if i = j then (1 : ℝ) else 0) + ((q : ℝ) - 1) * D.adjMat i j - 1) * x j =
                  (if i = j then x j else 0) + ((q : ℝ) - 1) * (D.adjMat i j * x j) - x j :=
                fun j => by split_ifs <;> ring
              simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
              simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hx_sum]
            rw [h1, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ i, ∑ j, y i * gUnderMat D q r i j * x j :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
              have hnn : 0 ≤ y i * x j := mul_nonneg (hy_nn i) (hx_nn j)
              nlinarith [gUnder_qfree_ge_ch_pred D hfree hr i j]
      _ = ∑ j, ((gUnderMat D q r).transpose.mulVec y) j * x j := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ 0 := Finset.sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (hy_le j) (hx_nn j)
  by_contra hall; push Not at hall
  obtain ⟨i0, hi0⟩ : ∃ i0 : Fin n, 0 < y i0 := by
    by_contra h0; push Not at h0
    have : ∑ i, y i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (h0 i) (hy_nn i)
    linarith
  have hpos : 0 < ∑ i : Fin n, y i * (x i + ((q : ℝ) - 1) * (∑ j ∈ D.outNbrs i, x j) - 1) :=
    lt_of_lt_of_le (mul_pos hi0 (by linarith [hall i0]))
      (Finset.single_le_sum (f := fun i => y i * (x i + ((q : ℝ) - 1) * (∑ j ∈ D.outNbrs i, x j) - 1))
        (fun i _ => mul_nonneg (hy_nn i) (by linarith [hall i])) (Finset.mem_univ i0))
  linarith

/-- **Theorem `E4-1(2a)` (Literal `CH(q - 1)` on `QFree(q)` from `v(G̲_q^{(r)}) ≤ 0`):** -/
theorem gUnder_qfree_le_zero_implies_literalCH_pred {n q r : ℕ} (hn : 0 < n) (hq : 1 ≤ q)
    (hr : r ≤ q) (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe q)
    (hdual : ∃ y : Fin n → ℝ, (∀ i, 0 ≤ y i) ∧ (∑ i, y i = 1) ∧
      ∀ j, ((gUnderMat D q r).transpose.mulVec y) j ≤ 0) :
    ∃ i : Fin n, (q - 1) * D.outDeg i + 1 ≤ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hrow := gUnder_qfree_le_zero_implies_weightedCH_pred hq hr D hfree hdual
    (fun _ => (1 : ℝ) / (n : ℝ)) (fun _ => by positivity)
    (by simp [Finset.sum_const, hn.ne'])
  obtain ⟨i, hi⟩ := hrow
  have hmul : (n : ℝ) * (1 / (n : ℝ) + ((q - 1 : ℕ) : ℝ) *
      (∑ _j ∈ D.outNbrs i, (1 : ℝ) / (n : ℝ))) ≤ (n : ℝ) := by
    have := mul_le_mul_of_nonneg_left hi hn_pos.le; rwa [mul_one] at this
  simp only [Finset.sum_const, nsmul_eq_mul] at hmul
  field_simp [hn_pos.ne'] at hmul
  have hN : ((q - 1) * D.outDeg i + 1 : ℕ) ≤ n := by
    have hR : (((q - 1) * D.outDeg i + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast; change (1 : ℝ) + ((q - 1 : ℕ) : ℝ) * ((D.outNbrs i).card : ℝ) ≤ (n : ℝ) at hmul
      change ((q - 1 : ℕ) : ℝ) * ((D.outNbrs i).card : ℝ) + 1 ≤ (n : ℝ); linarith
    exact_mod_cast hR
  exact ⟨i, hN⟩

/-- **Theorem `E4-1(2b)` (Left-Endpoint Half-Girth Domination on `QFree(m)`):**
    For `q = 2 m, r = m` on `QFree(m)`, `G̲_{2m} ≥ 2(I + m A - J) - (A - Aᵀ)` entrywise. -/
theorem gUnder_halfGirth_ge_eulerian_ch {n m : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe m) (i j : Fin n) :
    2 * ((if i = j then (1 : ℝ) else 0) + (m : ℝ) * D.adjMat i j - 1) -
      (D.adjMat i j - D.adjMat j i) ≤ gUnderMat D (2 * m) m i j := by
  rw [gUnderMat, compPencilMat_apply, compBallSymMat_apply]
  have hm : 2 * m - m = m := by omega
  rw [hm]
  have h1 : kBallMat m D i j ≤ if i = j then 0 else 1 := by
    have h := qfree_kBallMat_pair_le D hfree (a := m) (b := 0) (by omega) i j
    have hk0 : 0 ≤ kBallMat 0 D j i := by simp only [kBallMat, Matrix.of_apply]; split_ifs <;> norm_num
    linarith
  have h2 : kBallMat m D j i ≤ if i = j then 0 else 1 := by
    have h := qfree_kBallMat_pair_le D hfree (a := 0) (b := m) (by omega) i j
    have hk0 : 0 ≤ kBallMat 0 D i j := by simp only [kBallMat, Matrix.of_apply]; split_ifs <;> norm_num
    linarith
  push_cast
  split_ifs at h1 h2 ⊢ <;> linarith

/-- **Theorem `E4-1(2b)` (Weighted-Eulerian `CH(m)` Row Closure from `v(G̲_{2m}) ≤ 0`):** -/
theorem gUnder_halfGirth_le_zero_implies_weightedEulerianCH_row {n m : ℕ}
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe m)
    (hdual : ∃ y : Fin n → ℝ, (∀ i, 0 ≤ y i) ∧ (∑ i, y i = 1) ∧
      ∀ j, ((gUnderMat D (2 * m) m).transpose.mulVec y) j ≤ 0)
    (x : Fin n → ℝ) (hx_nn : ∀ i, 0 ≤ x i) (hx_sum : ∑ i, x i = 1)
    (heul : ∀ i : Fin n, ∑ j ∈ D.outNbrs i, x j = ∑ j ∈ D.inNbrs i, x j) :
    ∃ i : Fin n, x i + (m : ℝ) * (∑ j ∈ D.outNbrs i, x j) ≤ 1 := by
  obtain ⟨y, hy_nn, hy_sum, hy_le⟩ := hdual
  have hsum_le : 2 * ∑ i : Fin n, y i * (x i + (m : ℝ) * (∑ j ∈ D.outNbrs i, x j) - 1) ≤ 0 := by
    calc 2 * ∑ i, y i * (x i + (m : ℝ) * (∑ j ∈ D.outNbrs i, x j) - 1)
        = ∑ i, ∑ j, y i *
            (2 * ((if i = j then (1 : ℝ) else 0) + (m : ℝ) * D.adjMat i j - 1) -
              (D.adjMat i j - D.adjMat j i)) * x j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
            have hskew0 : ∑ j : Fin n, (D.adjMat i j - D.adjMat j i) * x j = 0 := by
              simp_rw [sub_mul, Finset.sum_sub_distrib]
              rw [D.adjMat_mulVec_eq_sum_outNbrs x i, D.adjMat_transpose_mulVec_eq_sum_inNbrs x i,
                heul i, sub_self]
            have h1 : x i + (m : ℝ) * (∑ j ∈ D.outNbrs i, x j) - 1 =
                ∑ j, ((if i = j then (1 : ℝ) else 0) + (m : ℝ) * D.adjMat i j - 1) * x j := by
              rw [← D.adjMat_mulVec_eq_sum_outNbrs x i]
              simp_rw [sub_mul, add_mul, one_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
                Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
              simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hx_sum, one_mul]
            rw [h1]
            have h2 : 2 * (y i * ∑ j, ((if i = j then (1 : ℝ) else 0) + (m : ℝ) * D.adjMat i j - 1) * x j) -
                y i * (∑ j, (D.adjMat i j - D.adjMat j i) * x j) =
                ∑ j, y i * (2 * ((if i = j then (1 : ℝ) else 0) + (m : ℝ) * D.adjMat i j - 1) -
                  (D.adjMat i j - D.adjMat j i)) * x j := by
              simp_rw [mul_assoc, Finset.mul_sum, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun j _ => by ring
            rw [hskew0, mul_zero, sub_zero] at h2
            linarith
      _ ≤ ∑ i, ∑ j, y i * gUnderMat D (2 * m) m i j * x j :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
              have hnn : 0 ≤ y i * x j := mul_nonneg (hy_nn i) (hx_nn j)
              nlinarith [gUnder_halfGirth_ge_eulerian_ch D hfree i j]
      _ = ∑ j, ((gUnderMat D (2 * m) m).transpose.mulVec y) j * x j := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ 0 := Finset.sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (hy_le j) (hx_nn j)
  by_contra hall; push Not at hall
  obtain ⟨i0, hi0⟩ : ∃ i0 : Fin n, 0 < y i0 := by
    by_contra h0; push Not at h0
    have : ∑ i, y i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (h0 i) (hy_nn i)
    linarith
  have hpos : 0 < ∑ i : Fin n, y i * (x i + (m : ℝ) * (∑ j ∈ D.outNbrs i, x j) - 1) :=
    lt_of_lt_of_le (mul_pos hi0 (by linarith [hall i0]))
      (Finset.single_le_sum (f := fun i => y i * (x i + (m : ℝ) * (∑ j ∈ D.outNbrs i, x j) - 1))
        (fun i _ => mul_nonneg (hy_nn i) (by linarith [hall i])) (Finset.mem_univ i0))
  linarith

/-- Helper: `compPencilMat` quadratic form equals `compSymCoreMat` quadratic form (skew vanishes). -/
lemma compPencilMat_quad_eq {n : ℕ} (D : OrientedDigraph n) (q r : ℕ) (lam : ℝ)
    (w : Fin n → ℝ) :
    ∑ i : Fin n, w i * ((compPencilMat D q r lam).mulVec w) i =
      ∑ i : Fin n, w i * ((compSymCoreMat D q r).mulVec w) i := by
  have hskew : ∑ i : Fin n, w i * ((D.adjMat - D.adjMat.transpose).mulVec w) i = 0 := by
    have h1 : ∑ i : Fin n, ∑ j : Fin n, w i * D.adjMat i j * w j =
        ∑ i : Fin n, ∑ j : Fin n, w i * D.adjMat j i * w j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.transpose_apply,
      sub_mul, Finset.sum_sub_distrib]
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    have h2 : ∑ i, ∑ j, w i * (D.adjMat i j * w j) = ∑ i, ∑ j, w i * D.adjMat i j * w j :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have h3 : ∑ i, ∑ j, w i * (D.adjMat j i * w j) = ∑ i, ∑ j, w i * D.adjMat j i * w j :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    linarith
  have hexp : ∀ i : Fin n, ((compPencilMat D q r lam).mulVec w) i =
      ((compSymCoreMat D q r).mulVec w) i + lam * ((D.adjMat - D.adjMat.transpose).mulVec w) i :=
    fun i => by
      simp only [compPencilMat, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
  simp_rw [hexp, mul_add, Finset.sum_add_distrib,
    show ∀ i, w i * (lam * ((D.adjMat - D.adjMat.transpose).mulVec w) i) =
      lam * (w i * ((D.adjMat - D.adjMat.transpose).mulVec w) i) from fun _ => by ring,
    ← Finset.mul_sum, hskew, mul_zero, add_zero]

/-- **Theorem `E4-1(3)` Exact Algebraic Identity (Parabolic ↔ Clipping):**
    For `q ≥ 3`, `lam > (q - 2) / 2`, `phi = (q - 2) / lam`, `s = (2 + phi) / (2 - phi)`,
    `S_+ - s² S_- = ((s² - 1) / 2) * λ * ((1 + φ² / 4) ẽ - ∑ |a_i + φ b̃_i|)`. -/
theorem allQ_parabolic_clipping_exact_identity {n q r : ℕ} (hq : 3 ≤ q)
    (D : OrientedDigraph n) (w : Fin n → ℝ) (hw_nn : ∀ i, 0 ≤ w i)
    {lam : ℝ} (hlam : ((q : ℝ) - 2) / 2 < lam) :
    let phi : ℝ := ((q : ℝ) - 2) / lam
    let s : ℝ := (2 + phi) / (2 - phi)
    let rv : Fin n → ℝ := (compPencilMat D q r lam).mulVec w
    let htilde : ℝ := ∑ i : Fin n, w i * ((compNormCoreMat D q r).mulVec w) i
    (∑ i : Fin n, w i * max (rv i) 0) - s ^ 2 * (∑ i : Fin n, w i * max (-rv i) 0) =
      ((s ^ 2 - 1) / 2) * lam *
        ((1 + phi ^ 2 / 4) * htilde -
          ∑ i : Fin n, |w i * ((D.adjMat - D.adjMat.transpose).mulVec w) i +
            phi * (w i * ((compNormCoreMat D q r).mulVec w) i)|) := by
  intro phi s rv htilde
  have hq2_pos : (0 : ℝ) < (q : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hlam_pos : 0 < lam := by linarith
  have hphi_pos : 0 < phi := div_pos hq2_pos hlam_pos
  have hphi_lt2 : phi < 2 := by dsimp [phi]; rw [div_lt_iff₀ hlam_pos]; linarith
  have h2mp_pos : 0 < 2 - phi := by linarith
  set Sp : ℝ := ∑ i : Fin n, w i * max (rv i) 0
  set Sm : ℝ := ∑ i : Fin n, w i * max (-rv i) 0
  have hdiff : Sp - Sm = lam * phi * htilde := by
    have h1 : Sp - Sm = ∑ i : Fin n, w i * rv i := by
      dsimp [Sp, Sm]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases le_total 0 (rv i) with hi | hi
      · rw [max_eq_left hi, max_eq_right (by linarith)]; ring
      · rw [max_eq_right hi, max_eq_left (by linarith)]; ring
    have h2 : ∑ i : Fin n, w i * ((compSymCoreMat D q r).mulVec w) i = lam * phi * htilde := by
      have hlp : lam * phi = (q : ℝ) - 2 := by dsimp [phi]; field_simp [hlam_pos.ne']
      rw [hlp]; dsimp [htilde]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      simp only [compNormCoreMat, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
      field_simp [hq2_pos.ne']
    rw [h1, compPencilMat_quad_eq, h2]
  have hsum : Sp + Sm = lam * ∑ i : Fin n,
      |w i * ((D.adjMat - D.adjMat.transpose).mulVec w) i +
        phi * (w i * ((compNormCoreMat D q r).mulVec w) i)| := by
    dsimp [Sp, Sm]; rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hri : rv i = lam * (((D.adjMat - D.adjMat.transpose).mulVec w) i +
        phi * ((compNormCoreMat D q r).mulVec w) i) := by
      simp only [rv, compPencilMat, compNormCoreMat, Matrix.add_mulVec, Matrix.smul_mulVec,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      dsimp [phi]; field_simp [hq2_pos.ne', hlam_pos.ne']; ring
    have hwa : w i * |rv i| = lam * |w i * ((D.adjMat - D.adjMat.transpose).mulVec w) i +
        phi * (w i * ((compNormCoreMat D q r).mulVec w) i)| := by
      rw [hri, abs_mul, abs_of_pos hlam_pos]
      have : w i * (lam * |((D.adjMat - D.adjMat.transpose).mulVec w) i +
          phi * ((compNormCoreMat D q r).mulVec w) i|) =
          lam * (|w i| * |((D.adjMat - D.adjMat.transpose).mulVec w) i +
          phi * ((compNormCoreMat D q r).mulVec w) i|) := by
        rw [abs_of_nonneg (hw_nn i)]; ring
      rw [this, ← abs_mul]; congr 2; ring
    rw [← hwa]
    rcases le_total 0 (rv i) with hi | hi
    · rw [max_eq_left hi, max_eq_right (by linarith), abs_of_nonneg hi]; ring
    · rw [max_eq_right hi, max_eq_left (by linarith), abs_of_nonpos hi]; ring
  set S : ℝ := Sp + Sm
  have hSp : Sp = (S + lam * phi * htilde) / 2 := by linarith
  have hSm : Sm = (S - lam * phi * htilde) / 2 := by linarith
  rw [hSp, hSm, hsum]
  dsimp [s]
  field_simp [h2mp_pos.ne']
  ring

/-- **Theorem `E4-1(3)` (i) ⇔ (ii):** `PE^{(q,r)}(φ) ⇔ s²`-clipping on `M^{(q,r)}(λ)`. -/
theorem allQ_parabolic_iff_clipping {n q r : ℕ} (hq : 3 ≤ q)
    (D : OrientedDigraph n) (w : Fin n → ℝ) (hw_nn : ∀ i, 0 ≤ w i)
    {lam : ℝ} (hlam : ((q : ℝ) - 2) / 2 < lam) :
    let phi : ℝ := ((q : ℝ) - 2) / lam
    let s : ℝ := (2 + phi) / (2 - phi)
    AllQParabolicEnvelopeHolds D q r w phi ↔
      ∑ i : Fin n, w i * max ((compPencilMat D q r lam).mulVec w i) 0 ≤
        s ^ 2 * ∑ i : Fin n, w i * max (-((compPencilMat D q r lam).mulVec w i)) 0 := by
  intro phi s
  have hq2_pos : (0 : ℝ) < (q : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hlam_pos : 0 < lam := by linarith
  have hphi_pos : 0 < phi := div_pos hq2_pos hlam_pos
  have hphi_lt2 : phi < 2 := by dsimp [phi]; rw [div_lt_iff₀ hlam_pos]; linarith
  have hs_gt1 : 1 < s := by dsimp [s]; rw [lt_div_iff₀ (by linarith)]; linarith
  have hcoef_pos : 0 < ((s ^ 2 - 1) / 2) * lam := mul_pos (by nlinarith) hlam_pos
  have hid := allQ_parabolic_clipping_exact_identity hq D w hw_nn hlam (r := r)
  change ∑ i, w i * max ((compPencilMat D q r lam).mulVec w i) 0 -
      s ^ 2 * ∑ i, w i * max (-(compPencilMat D q r lam).mulVec w i) 0 =
    ((s ^ 2 - 1) / 2) * lam *
      ((1 + phi ^ 2 / 4) * ∑ i, w i * ((compNormCoreMat D q r).mulVec w) i -
        ∑ i, |w i * ((D.adjMat - D.adjMat.transpose).mulVec w) i +
          phi * (w i * ((compNormCoreMat D q r).mulVec w) i)|) at hid
  unfold AllQParabolicEnvelopeHolds
  constructor
  · intro hle
    have hneg : (1 + phi ^ 2 / 4) * ∑ i, w i * ((compNormCoreMat D q r).mulVec w) i -
        ∑ i, |w i * ((D.adjMat - D.adjMat.transpose).mulVec w) i +
          phi * (w i * ((compNormCoreMat D q r).mulVec w) i)| ≤ 0 := by linarith
    have : ((s ^ 2 - 1) / 2) * lam *
        ((1 + phi ^ 2 / 4) * ∑ i, w i * ((compNormCoreMat D q r).mulVec w) i -
          ∑ i, |w i * ((D.adjMat - D.adjMat.transpose).mulVec w) i +
            phi * (w i * ((compNormCoreMat D q r).mulVec w) i)|) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hcoef_pos.le hneg
    linarith
  · intro hle
    have : ((s ^ 2 - 1) / 2) * lam *
        ((1 + phi ^ 2 / 4) * ∑ i, w i * ((compNormCoreMat D q r).mulVec w) i -
          ∑ i, |w i * ((D.adjMat - D.adjMat.transpose).mulVec w) i +
            phi * (w i * ((compNormCoreMat D q r).mulVec w) i)|) ≤ 0 := by linarith
    have := nonpos_of_mul_nonpos_right this hcoef_pos
    linarith

/-- **Theorem `E4-1(3)` (i) ⇔ (iii):** `PE^{(q,r)}(φ) ⇔ ∃ S ⊆ V, (y^S)ᵀ M^{(q,r)}(λ) w ≤ 0`. -/
theorem allQ_parabolic_iff_cutMin {n q r : ℕ} (hq : 3 ≤ q)
    (D : OrientedDigraph n) (w : Fin n → ℝ) (hw_nn : ∀ i, 0 ≤ w i)
    {lam : ℝ} (hlam : ((q : ℝ) - 2) / 2 < lam) :
    let phi : ℝ := ((q : ℝ) - 2) / lam
    let s : ℝ := (2 + phi) / (2 - phi)
    AllQParabolicEnvelopeHolds D q r w phi ↔
      ∃ S : Finset (Fin n),
        dotProduct (fun i => w i * if i ∈ S then 1 else s ^ 2)
          ((compPencilMat D q r lam).mulVec w) ≤ 0 := by
  intro phi s
  have hq2_pos : (0 : ℝ) < (q : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hlam_pos : 0 < lam := by linarith
  have hphi_pos : 0 < phi := div_pos hq2_pos hlam_pos
  have hphi_lt2 : phi < 2 := by dsimp [phi]; rw [div_lt_iff₀ hlam_pos]; linarith
  have hs1 : 1 ≤ s := by dsimp [s]; rw [le_div_iff₀ (by linarith)]; linarith
  exact (allQ_parabolic_iff_clipping hq D w hw_nn hlam (r := r)).trans
    (cut_minimization_identity (compPencilMat D q r lam) hs1 w hw_nn).2.2

/-- **Theorem `E4-1(3)` (i) ⇔ (iv):** `PE^{(q,r)}(φ) ⇔` Tilted-Energy Cut `∃ f ∈ [0,1]^V`. -/
theorem allQ_parabolic_iff_tiltedCut {n q r : ℕ} (D : OrientedDigraph n)
    (w : Fin n → ℝ) (phi : ℝ) :
    let a : Fin n → ℝ := fun i => w i * ((D.adjMat - D.adjMat.transpose).mulVec w) i
    let b : Fin n → ℝ := fun i => w i * ((compNormCoreMat D q r).mulVec w) i
    let htilde : ℝ := ∑ i : Fin n, b i
    AllQParabolicEnvelopeHolds D q r w phi ↔
      ∃ f : Fin n → ℝ, (∀ i : Fin n, 0 ≤ f i ∧ f i ≤ 1) ∧
        (1 + phi ^ 2 / 4) * htilde ≤
          (2 * ∑ i : Fin n, f i * a i) + phi * (2 * ∑ i : Fin n, f i * b i - htilde) := by
  intro a b htilde
  have ha_sum : ∑ i : Fin n, a i = 0 := by
    have hsw : ∑ i : Fin n, ∑ j : Fin n, w i * D.adjMat i j * w j =
        ∑ i : Fin n, ∑ j : Fin n, w i * D.adjMat j i * w j := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    dsimp [a]; simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.transpose_apply,
      sub_mul, Finset.sum_sub_distrib]
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    have h2 : ∑ i, ∑ j, w i * (D.adjMat i j * w j) = ∑ i, ∑ j, w i * D.adjMat i j * w j :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have h3 : ∑ i, ∑ j, w i * (D.adjMat j i * w j) = ∑ i, ∑ j, w i * D.adjMat j i * w j :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    linarith
  have hlin : ∀ f : Fin n → ℝ,
      (2 * ∑ i : Fin n, f i * a i) + phi * (2 * ∑ i : Fin n, f i * b i - htilde) =
      ∑ i : Fin n, (2 * f i - 1) * (a i + phi * b i) := fun f => by
    have hpt : ∀ i : Fin n, (2 * f i - 1) * (a i + phi * b i) =
        2 * (f i * a i) + phi * (2 * (f i * b i) - b i) - a i := fun i => by ring
    simp_rw [hpt]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ha_sum]
    dsimp [htilde]; ring
  unfold AllQParabolicEnvelopeHolds
  change (1 + phi ^ 2 / 4) * htilde ≤ ∑ i, |a i + phi * b i| ↔ _
  constructor
  · intro hle
    let f : Fin n → ℝ := fun i => if 0 ≤ a i + phi * b i then 1 else 0
    refine ⟨f, fun i => by dsimp [f]; split_ifs <;> norm_num, ?_⟩
    rw [hlin f]
    have hsum_eq : ∑ i : Fin n, (2 * f i - 1) * (a i + phi * b i) = ∑ i : Fin n, |a i + phi * b i| :=
      Finset.sum_congr rfl fun i _ => by
        dsimp [f]; by_cases h : 0 ≤ a i + phi * b i
        · simp [h, abs_of_nonneg h]; ring
        · push Not at h; simp [not_le.mpr h, abs_of_neg h]
    linarith
  · rintro ⟨f, hf, hle⟩
    rw [hlin f] at hle
    refine hle.trans (Finset.sum_le_sum fun i _ => ?_)
    have habs : |2 * f i - 1| ≤ 1 := abs_le.mpr ⟨by linarith [(hf i).1], by linarith [(hf i).2]⟩
    calc (2 * f i - 1) * (a i + phi * b i)
        ≤ |(2 * f i - 1) * (a i + phi * b i)| := le_abs_self _
      _ = |2 * f i - 1| * |a i + phi * b i| := abs_mul _ _
      _ ≤ 1 * |a i + phi * b i| := mul_le_mul_of_nonneg_right habs (abs_nonneg _)
      _ = |a i + phi * b i| := one_mul _

/-- **Theorem `E4-1(3)` Boundary Endpoints:** `PE^{(q,r)}(±2)` holds unconditionally! -/
theorem allQ_parabolic_endpoints_unconditional {n q r : ℕ} (D : OrientedDigraph n)
    (w : Fin n → ℝ) {phi : ℝ} (hphi : phi = 2 ∨ phi = -2) :
    AllQParabolicEnvelopeHolds D q r w phi := by
  have ha_sum : ∑ i : Fin n, w i * ((D.adjMat - D.adjMat.transpose).mulVec w) i = 0 := by
    have hsw : ∑ i : Fin n, ∑ j : Fin n, w i * D.adjMat i j * w j =
        ∑ i : Fin n, ∑ j : Fin n, w i * D.adjMat j i * w j := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.transpose_apply,
      sub_mul, Finset.sum_sub_distrib]
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    have h2 : ∑ i, ∑ j, w i * (D.adjMat i j * w j) = ∑ i, ∑ j, w i * D.adjMat i j * w j :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have h3 : ∑ i, ∑ j, w i * (D.adjMat j i * w j) = ∑ i, ∑ j, w i * D.adjMat j i * w j :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    linarith
  unfold AllQParabolicEnvelopeHolds
  rcases hphi with rfl | rfl
  · calc (1 + (2 : ℝ) ^ 2 / 4) * ∑ i, w i * ((compNormCoreMat D q r).mulVec w) i
        = ∑ i, (w i * ((D.adjMat - D.adjMat.transpose).mulVec w) i +
            2 * (w i * ((compNormCoreMat D q r).mulVec w) i)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ha_sum]; ring
      _ ≤ ∑ i, |w i * ((D.adjMat - D.adjMat.transpose).mulVec w) i +
            2 * (w i * ((compNormCoreMat D q r).mulVec w) i)| :=
            Finset.sum_le_sum fun _ _ => le_abs_self _
  · calc (1 + (-2 : ℝ) ^ 2 / 4) * ∑ i, w i * ((compNormCoreMat D q r).mulVec w) i
        = ∑ i, -(w i * ((D.adjMat - D.adjMat.transpose).mulVec w) i +
            (-2) * (w i * ((compNormCoreMat D q r).mulVec w) i)) := by
            rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ha_sum]; ring
      _ ≤ ∑ i, |w i * ((D.adjMat - D.adjMat.transpose).mulVec w) i +
            (-2) * (w i * ((compNormCoreMat D q r).mulVec w) i)| :=
            Finset.sum_le_sum fun _ _ => neg_le_abs _

/-- **Theorem `E4-1(4)` Direct `Goal 9` Bridge:** `PE^{(q, ⌊q/2⌋)}(2(q-2)/q)` on `QFree(q)`
    implies unrestricted `LiteralAllQCH q`! -/
theorem allQ_parabolic_at_gBar_implies_literalAllQCH {q : ℕ} (hq : 3 ≤ q)
    (hPE : ∀ (n : ℕ), 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe q →
      ∀ w : Fin n → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
        AllQParabolicEnvelopeHolds D q (q / 2) w (2 * ((q : ℝ) - 2) / (q : ℝ))) :
    LiteralAllQCH q := by
  refine gBar_le_zero_implies_literalAllQCH fun n hn D hfree => ?_
  rcases exists_dual_or_strict_primal hn (gBarMat D q) with hdual | ⟨w, hw_nn, hw_sum, hw_pos⟩
  · exact hdual
  · exfalso
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    have hlam : ((q : ℝ) - 2) / 2 < (q : ℝ) / 2 := by linarith
    have hphi_eq : ((q : ℝ) - 2) / ((q : ℝ) / 2) = 2 * ((q : ℝ) - 2) / (q : ℝ) := by
      field_simp [hq_pos.ne']
    have hs_eq : (2 + 2 * ((q : ℝ) - 2) / (q : ℝ)) / (2 - 2 * ((q : ℝ) - 2) / (q : ℝ)) =
        (q : ℝ) - 1 := by field_simp [hq_pos.ne']; ring
    have hclip := (allQ_parabolic_iff_clipping hq D w hw_nn hlam (r := q / 2)).mp
      (by simpa [hphi_eq] using hPE n hn D hfree w hw_nn hw_sum)
    rw [hphi_eq, hs_eq, compPencilMat_midpoint_eq_compBallMat] at hclip
    obtain ⟨y, hy_nn, hy_sum, hle⟩ :=
      clipping_sq_implies_compBall_nonpos_of_ge2 (by omega) D w hw_nn hw_sum hclip
    obtain ⟨i0, hi0⟩ : ∃ i0, 0 < y i0 := by
      by_contra h0; push Not at h0
      have : ∑ i, y i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (h0 i) (hy_nn i)
      linarith
    have hpos : 0 < dotProduct y ((gBarMat D q).mulVec w) :=
      Finset.sum_pos' (fun i _ => mul_nonneg (hy_nn i) (hw_pos i).le)
        ⟨i0, Finset.mem_univ _, mul_pos hi0 (hw_pos i0)⟩
    change dotProduct y ((gBarMat D q).mulVec w) ≤ 0 at hle
    linarith

/-- **Theorem `E4-1(4)` Half-Girth Bridge:** `PE^{(2m, m)}(2(m-1)/m)` on `QFree(m)`
    simultaneously closes `LiteralAllQCH m ∧ LiteralAllQCH (2 * m)`! -/
theorem allQ_parabolic_at_halfGirth_gBar_implies_literalCH_m_and_2m {m : ℕ} (hm : 2 ≤ m)
    (hPE : ∀ (n : ℕ), 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe m →
      ∀ w : Fin n → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
        AllQParabolicEnvelopeHolds D (2 * m) m w (2 * ((m : ℝ) - 1) / (m : ℝ))) :
    LiteralAllQCH m ∧ LiteralAllQCH (2 * m) := by
  refine half_girth_gBar_2m_implies_literalCH_m_and_2m fun n hn D hfree => ?_
  rcases exists_dual_or_strict_primal hn (gBarMat D (2 * m)) with hdual | ⟨w, hw_nn, hw_sum, hw_pos⟩
  · exact hdual
  · exfalso
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hq3 : 3 ≤ 2 * m := by omega
    have hlam : (((2 * m : ℕ) : ℝ) - 2) / 2 < ((2 * m : ℕ) : ℝ) / 2 := by linarith
    have hphi_eq : (((2 * m : ℕ) : ℝ) - 2) / (((2 * m : ℕ) : ℝ) / 2) =
        2 * ((m : ℝ) - 1) / (m : ℝ) := by push_cast; field_simp [hm_pos.ne']
    have hs_eq : (2 + 2 * ((m : ℝ) - 1) / (m : ℝ)) / (2 - 2 * ((m : ℝ) - 1) / (m : ℝ)) =
        ((2 * m : ℕ) : ℝ) - 1 := by push_cast; field_simp [hm_pos.ne']; ring
    have hclip := (allQ_parabolic_iff_clipping hq3 D w hw_nn hlam (r := m)).mp
      (by
        have hp := hPE n hn D hfree w hw_nn hw_sum
        rwa [← hphi_eq] at hp)
    rw [hphi_eq, hs_eq, compPencilMat_midpoint_eq_compBallMat] at hclip
    have hcomp_eq : compBallMat D (2 * m) m = gBarMat D (2 * m) := by
      rw [gBarMat, show 2 * m / 2 = m by omega]
    obtain ⟨y, hy_nn, hy_sum, hle⟩ :=
      clipping_sq_implies_compBall_nonpos_of_ge2 (by omega) D w hw_nn hw_sum hclip
    rw [hcomp_eq] at hle
    obtain ⟨i0, hi0⟩ : ∃ i0, 0 < y i0 := by
      by_contra h0; push Not at h0
      have : ∑ i, y i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (h0 i) (hy_nn i)
      linarith
    have hpos : 0 < dotProduct y ((gBarMat D (2 * m)).mulVec w) :=
      Finset.sum_pos' (fun i _ => mul_nonneg (hy_nn i) (hw_pos i).le)
        ⟨i0, Finset.mem_univ _, mul_pos hi0 (hw_pos i0)⟩
    linarith

/-- **Theorem `E4-1(4)` Exact Quadratic Margin:**
    `φ(Gbar_q)² - φ_min(q)² = 4(q - 2)² / q² - 4(q - 4) / q = 16 / q² > 0`. -/
theorem phi_gBar_sq_sub_phiMin_sq_eq {q : ℝ} (hq : q ≠ 0) :
    4 * (q - 2) ^ 2 / q ^ 2 - 4 * (q - 4) / q = 16 / q ^ 2 ∧ 0 < 16 / q ^ 2 :=
  ⟨by field_simp [hq]; ring, by positivity⟩

/-! ### Part 2 — Quadruple-Coincidence Deletion Ceiling & Growing-Height DAG `PE(q)`
    (`Ext #4 E4-2(2B), E4-3(3A–3B)`) -/

/-- **Theorem `E4-5(5A)` (Transpose–Reversal Self-Duality for `M^{(q,r)}(λ)`):** -/
theorem compPencilMat_transpose_eq_rev {n : ℕ} (D : OrientedDigraph n) (q r : ℕ) (lam : ℝ) :
    (compPencilMat D q r lam).transpose = compPencilMat D.rev q r lam := by
  have hk_rev : ∀ (t : ℕ) (i j : Fin n), kBallMat t D.rev i j = kBallMat t D j i := fun t i j => by
    simp only [kBallMat, Matrix.of_apply]
    have hiff : D.rev.cumBall t i j = true ↔ D.cumBall t j i = true := by
      rw [D.rev.cumBall_eq_true_iff, D.cumBall_eq_true_iff]
      constructor
      · rintro ⟨m, h1, h2, hw⟩; exact ⟨m, h1, h2, D.rev_hasWalk_iff hw⟩
      · rintro ⟨m, h1, h2, hw⟩
        have hw' : D.rev.rev.hasWalk m j i := by
          have hrr : D.rev.rev = D := by cases D; rfl
          rwa [hrr]
        exact ⟨m, h1, h2, D.rev.rev_hasWalk_iff hw'⟩
    by_cases h : D.cumBall t j i = true <;> simp [h, hiff]
  ext i j
  rw [Matrix.transpose_apply, compPencilMat_apply, compPencilMat_apply,
    compBallSymMat_apply, compBallSymMat_apply, hk_rev r i j, hk_rev r j i,
    hk_rev (q - r) i j, hk_rev (q - r) j i]
  have ha1 : D.rev.adjMat i j = D.adjMat j i := rfl
  have ha2 : D.rev.adjMat j i = D.adjMat i j := rfl
  rw [ha1, ha2]

/-- **Theorem `E4-5(5A)` (Transpose–Reversal Self-Duality for `G_{a,b}`):** -/
theorem splitGameMat_transpose_eq_rev {n : ℕ} (D : OrientedDigraph n) (q a b : ℕ) :
    (splitGameMat D q a b).transpose = splitGameMat D.rev q a b := by
  have hk_rev : ∀ (t : ℕ) (i j : Fin n), kBallMat t D.rev i j = kBallMat t D j i := fun t i j => by
    simp only [kBallMat, Matrix.of_apply]
    have hiff : D.rev.cumBall t i j = true ↔ D.cumBall t j i = true := by
      rw [D.rev.cumBall_eq_true_iff, D.cumBall_eq_true_iff]
      constructor
      · rintro ⟨m, h1, h2, hw⟩; exact ⟨m, h1, h2, D.rev_hasWalk_iff hw⟩
      · rintro ⟨m, h1, h2, hw⟩
        have hrr : D.rev.rev = D := by cases D; rfl
        exact ⟨m, h1, h2, D.rev.rev_hasWalk_iff (by rwa [hrr])⟩
    by_cases h : D.cumBall t j i = true <;> simp [h, hiff]
  ext i j
  rw [Matrix.transpose_apply, splitGameMat_apply, splitGameMat_apply,
    hk_rev a i j, hk_rev b j i]
  have ha : D.rev.adjMat i j = D.adjMat j i := rfl
  rw [ha]

private lemma compNormCoreMat_rev {n : ℕ} (D : OrientedDigraph n) (q r : ℕ) :
    compNormCoreMat D.rev q r = compNormCoreMat D q r := by
  have hk_rev : ∀ (t : ℕ) (i j : Fin n), kBallMat t D.rev i j = kBallMat t D j i := fun t i j => by
    simp only [kBallMat, Matrix.of_apply]
    have hiff : D.rev.cumBall t i j = true ↔ D.cumBall t j i = true := by
      rw [D.rev.cumBall_eq_true_iff, D.cumBall_eq_true_iff]
      constructor
      · rintro ⟨m, h1, h2, hw⟩; exact ⟨m, h1, h2, D.rev_hasWalk_iff hw⟩
      · rintro ⟨m, h1, h2, hw⟩
        have hrr : D.rev.rev = D := by cases D; rfl
        exact ⟨m, h1, h2, D.rev.rev_hasWalk_iff (by rwa [hrr])⟩
    by_cases h : D.cumBall t j i = true <;> simp [h, hiff]
  ext i j
  simp only [compNormCoreMat, Matrix.smul_apply, smul_eq_mul, compSymCoreMat_apply,
    compBallSymMat_apply, hk_rev r i j, hk_rev r j i, hk_rev (q - r) i j, hk_rev (q - r) j i]
  have ha1 : D.rev.adjMat i j = D.adjMat j i := rfl
  have ha2 : D.rev.adjMat j i = D.adjMat i j := rfl
  rw [ha1, ha2]; ring

private lemma allQ_parabolic_rev_iff {n q r : ℕ} (D : OrientedDigraph n)
    (w : Fin n → ℝ) (phi : ℝ) :
    AllQParabolicEnvelopeHolds D.rev q r w phi ↔ AllQParabolicEnvelopeHolds D q r w (-phi) := by
  unfold AllQParabolicEnvelopeHolds
  rw [compNormCoreMat_rev]
  have hskew : ∀ i : Fin n, ((D.rev.adjMat - D.rev.adjMat.transpose).mulVec w) i =
      -((D.adjMat - D.adjMat.transpose).mulVec w) i := fun i => by
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.transpose_apply,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by
      have ha1 : D.rev.adjMat i j = D.adjMat j i := rfl
      have ha2 : D.rev.adjMat j i = D.adjMat i j := rfl
      rw [ha1, ha2]; ring
  have hsum : ∑ i : Fin n, |w i * ((D.rev.adjMat - D.rev.adjMat.transpose).mulVec w) i +
        phi * (w i * ((compNormCoreMat D q r).mulVec w) i)| =
      ∑ i : Fin n, |w i * ((D.adjMat - D.adjMat.transpose).mulVec w) i +
        (-phi) * (w i * ((compNormCoreMat D q r).mulVec w) i)| :=
    Finset.sum_congr rfl fun i _ => by rw [hskew i, ← abs_neg]; congr 1; ring
  rw [hsum, neg_sq]

/-- **Theorem `E4-2(2B)` Exact Rational Deletion-Ceiling Identity:**
    For `s = (2 λ + q - 2) / (2 λ - q + 2)`,
    `(λ - q / 2) s² - (λ + q / 2) = ((q - 4)(2 λ)² - q(q - 2)²) / (2 λ - q + 2)²`. -/
theorem ballPreserving_deletion_exact_ratio_identity {q lam : ℝ}
    (hden : 2 * lam - q + 2 ≠ 0) :
    let s : ℝ := (2 * lam + q - 2) / (2 * lam - q + 2)
    (lam - q / 2) * s ^ 2 - (lam + q / 2) =
      ((q - 4) * (2 * lam) ^ 2 - q * (q - 2) ^ 2) / (2 * lam - q + 2) ^ 2 := by
  intro s; dsimp [s]
  rw [show (lam - q / 2) * ((2 * lam + q - 2) / (2 * lam - q + 2)) ^ 2 - (lam + q / 2) =
      ((lam - q / 2) * (2 * lam + q - 2) ^ 2 - (lam + q / 2) * (2 * lam - q + 2) ^ 2) /
        (2 * lam - q + 2) ^ 2 by
      rw [div_pow, mul_div_assoc', eq_div_iff (pow_ne_zero 2 hden), sub_mul,
        div_mul_cancel₀ _ (pow_ne_zero 2 hden)]]
  congr 1; ring

/-- **Theorem `E4-2(2B)` — Ball-Preserving Arc-Deletion Transfer of `PE^{(q,r)}(φ)`:**
    If `D` is obtained from `D₀` by deleting arcs while preserving `cumBall r` and `cumBall (q - r)`,
    then for ALL `q ≥ 4`, `1 ≤ r ≤ q / 2`, and `4 (1 - 4 / q) ≤ φ² ≤ 4`,
    `PE^{(q,r)}(φ)` transfers unconditionally from `D₀` to `D`! -/
theorem ballPreserving_arcDeletion_transfers_allQ_PE {n q r : ℕ} (hq : 4 ≤ q)
    (D D₀ : OrientedDigraph n)
    (hsub : ∀ i j : Fin n, D.adj i j = true → D₀.adj i j = true)
    (hHr : D.cumBall r = D₀.cumBall r)
    (hHqr : D.cumBall (q - r) = D₀.cumBall (q - r))
    (w : Fin n → ℝ) (hw_nn : ∀ i, 0 ≤ w i)
    {phi : ℝ} (hlo : 4 * (1 - 4 / (q : ℝ)) ≤ phi ^ 2) (hhi : phi ^ 2 ≤ 4)
    (hPE0 : AllQParabolicEnvelopeHolds D₀ q r w phi) :
    AllQParabolicEnvelopeHolds D q r w phi := by
  have hpos_transfer : ∀ (G G₀ : OrientedDigraph n),
      (∀ i j, G.adj i j = true → G₀.adj i j = true) →
      G.cumBall r = G₀.cumBall r → G.cumBall (q - r) = G₀.cumBall (q - r) →
      ∀ {φ : ℝ}, 0 < φ → φ < 2 → 4 * (1 - 4 / (q : ℝ)) ≤ φ ^ 2 →
      AllQParabolicEnvelopeHolds G₀ q r w φ → AllQParabolicEnvelopeHolds G q r w φ := by
    intro G G₀ hsub' hHr' hHqr' φ hφ_pos hφ_lt2 hφ_lo hG0
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    have hq2_pos : (0 : ℝ) < (q : ℝ) - 2 := by
      have : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
    let lam : ℝ := ((q : ℝ) - 2) / φ
    have hlam_gt : ((q : ℝ) - 2) / 2 < lam := by
      dsimp [lam]; rw [div_lt_div_iff₀ (by norm_num) hφ_pos]; nlinarith
    have hφ_eq : ((q : ℝ) - 2) / lam = φ := by dsimp [lam]; field_simp [hq2_pos.ne', hφ_pos.ne']
    let s : ℝ := (2 + φ) / (2 - φ)
    have hs_eq : (2 * lam + (q : ℝ) - 2) / (2 * lam - (q : ℝ) + 2) = s := by
      dsimp [s, lam]
      rw [div_eq_div_iff (by linarith) (by linarith)]
      field_simp [hφ_pos.ne']; ring
    have hden_ne : 2 * lam - (q : ℝ) + 2 ≠ 0 := by linarith
    have hs_gt1 : 1 < s := by dsimp [s]; rw [lt_div_iff₀ (by linarith)]; linarith
    have hs2_ge1 : 1 ≤ s ^ 2 := by nlinarith
    obtain ⟨S, hS⟩ := (allQ_parabolic_iff_cutMin (by omega : 3 ≤ q) G₀ w hw_nn hlam_gt (r := r)).mp
      (by simpa [hφ_eq] using hG0)
    rw [hφ_eq] at hS
    have hres := (allQ_parabolic_iff_cutMin (by omega : 3 ≤ q) G w hw_nn hlam_gt (r := r)).mpr ?_
    · rwa [hφ_eq] at hres
    rw [hφ_eq]
    refine ⟨S, le_trans ?_ hS⟩
    have hcoeff_le : (lam - (q : ℝ) / 2) * s ^ 2 - (lam + (q : ℝ) / 2) ≤ 0 := by
      rw [← hs_eq, ballPreserving_deletion_exact_ratio_identity hden_ne]
      refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
      have hmul : (q : ℝ) * (4 * (1 - 4 / (q : ℝ))) ≤ (q : ℝ) * φ ^ 2 :=
        mul_le_mul_of_nonneg_left hφ_lo hq_pos.le
      have hLHS : (q : ℝ) * (4 * (1 - 4 / (q : ℝ))) = 4 * ((q : ℝ) - 4) := by field_simp [hq_pos.ne']
      rw [hLHS] at hmul
      have hnum : ((q : ℝ) - 4) * (2 * lam) ^ 2 - (q : ℝ) * ((q : ℝ) - 2) ^ 2 =
          ((q : ℝ) - 2) ^ 2 / φ ^ 2 * (4 * ((q : ℝ) - 4) - (q : ℝ) * φ ^ 2) := by
        dsimp [lam]; field_simp [hφ_pos.ne']; ring
      rw [hnum]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    have hH_eq : compBallSymMat G q r = compBallSymMat G₀ q r := by
      ext i j; simp only [compBallSymMat_apply, kBallMat, Matrix.of_apply, hHr', hHqr']
    let α : Fin n → ℝ := fun i => if i ∈ S then 1 else s ^ 2
    have hα_lo : ∀ i, 1 ≤ α i := fun i => by dsimp [α]; split_ifs <;> linarith
    have hα_hi : ∀ i, α i ≤ s ^ 2 := fun i => by dsimp [α]; split_ifs <;> linarith
    have hdiff_eq :
        dotProduct (fun i => w i * α i) ((compPencilMat G q r lam).mulVec w) -
        dotProduct (fun i => w i * α i) ((compPencilMat G₀ q r lam).mulVec w) =
        ∑ i : Fin n, ∑ j : Fin n,
          w i * w j * (G₀.adjMat i j - G.adjMat i j) *
            (α j * (lam - (q : ℝ) / 2) - α i * (lam + (q : ℝ) / 2)) := by
      have hL : dotProduct (fun i => w i * α i) ((compPencilMat G q r lam).mulVec w) -
          dotProduct (fun i => w i * α i) ((compPencilMat G₀ q r lam).mulVec w) =
          ∑ i : Fin n, ∑ j : Fin n,
            w i * w j * α i * (compPencilMat G q r lam i j - compPencilMat G₀ q r lam i j) := by
        simp only [dotProduct, Matrix.mulVec, ← Finset.sum_sub_distrib, Finset.mul_sum,
          ← mul_sub, mul_assoc]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have hM : ∀ i j : Fin n, compPencilMat G q r lam i j - compPencilMat G₀ q r lam i j =
          -(lam + (q : ℝ) / 2) * (G₀.adjMat i j - G.adjMat i j) +
          (lam - (q : ℝ) / 2) * (G₀.adjMat j i - G.adjMat j i) := fun i j => by
        rw [compPencilMat_apply, compPencilMat_apply, hH_eq]; ring
      rw [hL]; simp_rw [hM, mul_add, Finset.sum_add_distrib]
      have hsw : ∑ i : Fin n, ∑ j : Fin n,
            w i * w j * α i * ((lam - (q : ℝ) / 2) * (G₀.adjMat j i - G.adjMat j i)) =
          ∑ i : Fin n, ∑ j : Fin n,
            w i * w j * α j * ((lam - (q : ℝ) / 2) * (G₀.adjMat i j - G.adjMat i j)) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hsw, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    have hdiff_le :
        dotProduct (fun i => w i * α i) ((compPencilMat G q r lam).mulVec w) -
        dotProduct (fun i => w i * α i) ((compPencilMat G₀ q r lam).mulVec w) ≤ 0 := by
      rw [hdiff_eq]
      refine Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => ?_
      have hdel_nn : 0 ≤ G₀.adjMat i j - G.adjMat i j := by
        simp only [OrientedDigraph.adjMat, Matrix.of_apply]
        by_cases hG : G.adj i j = true
        · simp [hG, hsub' i j hG]
        · simp only [hG, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> norm_num
      have hterm_le : α j * (lam - (q : ℝ) / 2) - α i * (lam + (q : ℝ) / 2) ≤ 0 := by
        have hpos_sum : 0 ≤ lam + (q : ℝ) / 2 := by linarith
        by_cases hl : lam - (q : ℝ) / 2 ≤ 0
        · nlinarith [hα_lo i, hα_lo j]
        · nlinarith [hα_lo i, hα_hi j, hcoeff_le]
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (mul_nonneg (hw_nn i) (hw_nn j)) hdel_nn) hterm_le
    linarith
  by_cases hphi2 : phi = 2 ∨ phi = -2
  · exact allQ_parabolic_endpoints_unconditional D w hphi2
  · push Not at hphi2
    have habs_lt2 : |phi| < 2 := abs_lt.mpr
      ⟨lt_of_le_of_ne (by nlinarith) (Ne.symm hphi2.2), lt_of_le_of_ne (by nlinarith) hphi2.1⟩
    rcases lt_trichotomy phi 0 with hneg | rfl | hpos
    · have hrev_sub : ∀ i j, D.rev.adj i j = true → D₀.rev.adj i j = true := fun i j h => hsub j i h
      have hrev_ball : ∀ t, D.cumBall t = D₀.cumBall t → D.rev.cumBall t = D₀.rev.cumBall t :=
        fun t ht => by
          funext i j; apply Bool.eq_iff_iff.mpr
          rw [D.rev.cumBall_eq_true_iff, D₀.rev.cumBall_eq_true_iff]
          constructor
          · rintro ⟨m, h1, h2, hw⟩
            have hD : D.cumBall t j i = true := (D.cumBall_eq_true_iff t j i).mpr
              ⟨m, h1, h2, D.rev_hasWalk_iff hw⟩
            rw [ht] at hD
            obtain ⟨m', h1', h2', hw'⟩ := (D₀.cumBall_eq_true_iff t j i).mp hD
            have hrr : D₀.rev.rev = D₀ := by cases D₀; rfl
            exact ⟨m', h1', h2', D₀.rev.rev_hasWalk_iff (by rwa [hrr])⟩
          · rintro ⟨m, h1, h2, hw⟩
            have hD0 : D₀.cumBall t j i = true := (D₀.cumBall_eq_true_iff t j i).mpr
              ⟨m, h1, h2, D₀.rev_hasWalk_iff hw⟩
            rw [← ht] at hD0
            obtain ⟨m', h1', h2', hw'⟩ := (D.cumBall_eq_true_iff t j i).mp hD0
            have hrr : D.rev.rev = D := by cases D; rfl
            exact ⟨m', h1', h2', D.rev.rev_hasWalk_iff (by rwa [hrr])⟩
      have htr := hpos_transfer D.rev D₀.rev hrev_sub (hrev_ball r hHr) (hrev_ball (q - r) hHqr)
        (by linarith) (by linarith [(abs_lt.mp habs_lt2).1]) (by simpa [neg_sq] using hlo)
        ((allQ_parabolic_rev_iff D₀ w (-phi)).mpr (by simpa using hPE0))
      have htr' := (allQ_parabolic_rev_iff D w (-phi)).mp htr
      simpa using htr'
    · -- `φ = 0` forces `q = 4`, where `h̃(D) - h̃(D₀) = -2 w(F)` and `∑|a| ≥ ∑|a₀| - 2 w(F)`!
      have hq4 : q = 4 := by
        have : 4 * (1 - 4 / (q : ℝ)) ≤ 0 := by simpa using hlo
        have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
        have : (q : ℝ) ≤ 4 := by
          have : 1 ≤ 4 / (q : ℝ) := by linarith
          rwa [one_le_div hq_pos] at this
        have : q ≤ 4 := by exact_mod_cast this
        omega
      subst hq4
      unfold AllQParabolicEnvelopeHolds at hPE0 ⊢
      simp only [zero_pow (by omega : 2 ≠ 0), zero_div, add_zero, one_mul, zero_mul] at hPE0 ⊢
      let dW : Fin n → Fin n → ℝ := fun i j => w i * w j * (D₀.adjMat i j - D.adjMat i j)
      have hdW_nn : ∀ i j, 0 ≤ dW i j := fun i j => by
        refine mul_nonneg (mul_nonneg (hw_nn i) (hw_nn j)) ?_
        simp only [OrientedDigraph.adjMat, Matrix.of_apply]
        by_cases hD : D.adj i j = true
        · simp [hD, hsub i j hD]
        · simp only [hD, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> norm_num
      have hH_eq : compBallSymMat D 4 r = compBallSymMat D₀ 4 r := by
        ext i j; simp only [compBallSymMat_apply, kBallMat, Matrix.of_apply, hHr, hHqr]
      have hh_diff : (∑ i, w i * ((compNormCoreMat D₀ 4 r).mulVec w) i) -
          (∑ i, w i * ((compNormCoreMat D 4 r).mulVec w) i) =
          2 * ∑ i, ∑ j, dW i j := by
        have hpt : ∀ i j : Fin n, compNormCoreMat D₀ 4 r i j - compNormCoreMat D 4 r i j =
            (D₀.adjMat i j - D.adjMat i j) + (D₀.adjMat j i - D.adjMat j i) := fun i j => by
          simp only [compNormCoreMat, Matrix.smul_apply, smul_eq_mul, compSymCoreMat_apply, hH_eq]
          norm_num; ring
        have hL : (∑ i, w i * ((compNormCoreMat D₀ 4 r).mulVec w) i) -
            (∑ i, w i * ((compNormCoreMat D 4 r).mulVec w) i) =
            ∑ i, ∑ j, w i * w j * (compNormCoreMat D₀ 4 r i j - compNormCoreMat D 4 r i j) := by
          simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [hL]; simp_rw [hpt, mul_add, Finset.sum_add_distrib]
        have hsw : ∑ i, ∑ j, w i * w j * (D₀.adjMat j i - D.adjMat j i) = ∑ i, ∑ j, dW i j := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by dsimp [dW]; ring
        rw [hsw]; dsimp [dW]; ring
      have ha_diff : (∑ i, |w i * ((D₀.adjMat - D₀.adjMat.transpose).mulVec w) i|) -
          (∑ i, |w i * ((D.adjMat - D.adjMat.transpose).mulVec w) i|) ≤
          2 * ∑ i, ∑ j, dW i j := by
        rw [← Finset.sum_sub_distrib]
        calc ∑ i, (|w i * ((D₀.adjMat - D₀.adjMat.transpose).mulVec w) i| -
              |w i * ((D.adjMat - D.adjMat.transpose).mulVec w) i|)
            ≤ ∑ i, |w i * ((D₀.adjMat - D₀.adjMat.transpose).mulVec w) i -
                w i * ((D.adjMat - D.adjMat.transpose).mulVec w) i| :=
                Finset.sum_le_sum fun i _ => abs_sub_abs_le_abs_sub _ _
          _ ≤ ∑ i, ∑ j, (dW i j + dW j i) := Finset.sum_le_sum fun i _ => by
                have heq : w i * ((D₀.adjMat - D₀.adjMat.transpose).mulVec w) i -
                    w i * ((D.adjMat - D.adjMat.transpose).mulVec w) i =
                    ∑ j, (dW i j - dW j i) := by
                  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.transpose_apply,
                    ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
                  exact Finset.sum_congr rfl fun j _ => by dsimp [dW]; ring
                rw [heq]
                exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
                  have h1 := hdW_nn i j; have h2 := hdW_nn j i
                  exact abs_le.mpr ⟨by linarith, by linarith⟩)
          _ = 2 * ∑ i, ∑ j, dW i j := by
                simp_rw [Finset.sum_add_distrib]
                have hsw : ∑ i, ∑ j, dW j i = ∑ i, ∑ j, dW i j := Finset.sum_comm
                linarith
      linarith [hPE0, hh_diff, ha_diff]
    · exact hpos_transfer D D₀ hsub hHr hHqr hpos (abs_lt.mp habs_lt2).2 hlo hPE0

/-- **Theorem `E4-3(3A)` (All Weighted Posets, Full Interval `φ ∈ [-2, 2]`):** -/
theorem allQ_PE_all_weighted_posets {n q r : ℕ} (hq : 3 ≤ q) (hr1 : 1 ≤ r) (hrq : r < q)
    (P : OrientedDigraph n) (htr : P.IsTransitive)
    (w : Fin n → ℝ) (hw_nn : ∀ i, 0 ≤ w i) {phi : ℝ} (hlo : -2 ≤ phi) (hhi : phi ≤ 2) :
    AllQParabolicEnvelopeHolds P q r w phi := by
  have hE := compNormCoreMat_poset_invariant hq hr1 hrq P htr
  have hE_old : P.symCoreMat = (1 / 2 : ℝ) • (P.adjMat + P.adjMat.transpose) := by
    have hk2 : P.twoBallMat = P.adjMat := by
      have : P.twoBallMat = kBallMat 2 P := rfl
      rw [this]; exact kBallMat_eq_adjMat_of_isTransitive (by omega) P htr
    ext i j
    simp only [OrientedDigraph.symCoreMat, hk2, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]
    ring
  unfold AllQParabolicEnvelopeHolds
  rw [hE, ← hE_old]
  exact parabolicEnvelope_all_weighted_posets P htr w hw_nn phi hlo hhi

/-- **Theorem `E4-3(3A)` (All Weighted Height-3 Non-Transitive DAGs, Full Interval `φ ∈ [-2, 2]`):** -/
theorem allQ_PE_all_weighted_height3_dags {n q r : ℕ} (hq : 4 ≤ q) (hr2 : 2 ≤ r) (hrq : r ≤ q / 2)
    (D : OrientedDigraph n) (layer : Fin n → Fin 3)
    (hlayer : ∀ u v : Fin n, D.adj u v = true → layer u < layer v)
    (w : Fin n → ℝ) (hw_nn : ∀ i, 0 ≤ w i) {phi : ℝ} (hlo : -2 ≤ phi) (hhi : phi ≤ 2) :
    AllQParabolicEnvelopeHolds D q r w phi := by
  -- Helper: on any 3-layer DAG, `compPencilMat G q r lam` admits a 2-level cut `S` for all `lam > (q-2)/2`.
  have hcut : ∀ (G : OrientedDigraph n) (lay : Fin n → Fin 3),
      (∀ u v : Fin n, G.adj u v = true → lay u < lay v) →
      ∀ {lam : ℝ}, ((q : ℝ) - 2) / 2 < lam →
        let s : ℝ := (2 * lam + (q : ℝ) - 2) / (2 * lam - (q : ℝ) + 2)
        ∃ S : Finset (Fin n),
          dotProduct (fun i => w i * if i ∈ S then 1 else s ^ 2)
            ((compPencilMat G q r lam).mulVec w) ≤ 0 := by
    intro G lay hlay lam hlam s
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    have hq2_pos : (0 : ℝ) < (q : ℝ) - 2 := by
      have : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
    have hden_pos : 0 < 2 * lam - (q : ℝ) + 2 := by linarith
    have hs_gt1 : 1 < s := by dsimp [s]; rw [lt_div_iff₀ hden_pos]; linarith
    have hs_nn : 0 ≤ s := by linarith
    -- For every `t ≥ 2`, `N_t = H_t - A ≥ 0` is supported strictly on `L_0 × L_2`.
    have hk_ge_adj : ∀ (t : ℕ), 1 ≤ t → ∀ i j : Fin n, G.adjMat i j ≤ kBallMat t G i j :=
      fun t ht i j => by
        simp only [OrientedDigraph.adjMat, kBallMat, Matrix.of_apply]
        by_cases ha : G.adj i j = true
        · have hc := (G.cumBall_eq_true_iff t i j).mpr ⟨1, le_rfl, ht, ⟨j, ha, rfl⟩⟩
          simp [ha, hc]
        · simp only [ha, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> norm_num
    have hk_supp : ∀ (t : ℕ), 1 ≤ t → ∀ i j : Fin n,
        kBallMat t G i j - G.adjMat i j ≠ 0 → lay i = 0 ∧ lay j = 2 := fun t ht i j hne => by
      simp only [kBallMat, OrientedDigraph.adjMat, Matrix.of_apply] at hne
      by_cases ha : G.adj i j = true
      · have hc := (G.cumBall_eq_true_iff t i j).mpr ⟨1, le_rfl, ht, ⟨j, ha, rfl⟩⟩
        simp [ha, hc] at hne
      · have hc : G.cumBall t i j = true := by by_contra hf; simp [ha, hf] at hne
        obtain ⟨m, hm1, _, hw⟩ := (G.cumBall_eq_true_iff t i j).mp hc
        have hstep : ∀ m' a b, G.hasWalk m' a b → (lay a).val + m' ≤ (lay b).val := by
          intro m'; induction m' with
          | zero => intro a b h; change a = b at h; subst h; omega
          | succ m' ih =>
              intro a b ⟨c, hac, hcb⟩
              have := hlay a c hac; have := ih c b hcb; omega
        have hst := hstep m i j hw
        have hm2 : 2 ≤ m := by
          by_contra hlt; have hm1' : m = 1 := by omega
          subst hm1'; rcases hw with ⟨c, hic, hcj⟩; change c = j at hcj; subst c; exact ha hic
        have hi := (lay i).isLt; have hj := (lay j).isLt
        exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    have hK_nn : ∀ i j : Fin n, 0 ≤ compBallSymMat G q r i j - (G.adjMat i j + G.adjMat j i) :=
      fun i j => by
        rw [compBallSymMat_apply]
        have h1 := hk_ge_adj r (by omega) i j
        have h2 := hk_ge_adj r (by omega) j i
        have h3 := hk_ge_adj (q - r) (by omega) i j
        have h4 := hk_ge_adj (q - r) (by omega) j i
        linarith
    have hK_supp : ∀ i j : Fin n,
        compBallSymMat G q r i j - (G.adjMat i j + G.adjMat j i) ≠ 0 →
        (lay i = 0 ∧ lay j = 2) ∨ (lay i = 2 ∧ lay j = 0) := fun i j hne => by
      rw [compBallSymMat_apply] at hne
      have h1 : kBallMat r G i j - G.adjMat i j ≠ 0 ∨ kBallMat r G j i - G.adjMat j i ≠ 0 ∨
          kBallMat (q - r) G i j - G.adjMat i j ≠ 0 ∨ kBallMat (q - r) G j i - G.adjMat j i ≠ 0 := by
        by_contra hall; push Not at hall; apply hne; linarith
      rcases h1 with h | h | h | h
      · exact Or.inl (hk_supp r (by omega) i j h)
      · exact Or.inr (hk_supp r (by omega) j i h).symm
      · exact Or.inl (hk_supp (q - r) (by omega) i j h)
      · exact Or.inr (hk_supp (q - r) (by omega) j i h).symm
    let M := compPencilMat G q r lam
    let S : Finset (Fin n) := Finset.univ.filter fun i =>
      lay i = 0 ∨ (lay i = 1 ∧ 0 < M.mulVec w i)
    let α : Fin n → ℝ := fun i => if i ∈ S then 1 else s ^ 2
    refine ⟨S, ?_⟩
    have hM2 : ∀ i j : Fin n, 2 * M i j =
        (2 * lam + (q : ℝ) - 2) * G.adjMat i j - (2 * lam - (q : ℝ) + 2) * G.adjMat j i -
          2 * (compBallSymMat G q r i j - (G.adjMat i j + G.adjMat j i)) := fun i j => by
      dsimp [M]; rw [compPencilMat_apply]; ring
    have hcoeff_id : 2 * lam + (q : ℝ) - 2 = s * (2 * lam - (q : ℝ) + 2) := by
      dsimp [s]; field_simp [hden_pos.ne']
    have hcoeff_diff : (2 * lam + (q : ℝ) - 2) - s ^ 2 * (2 * lam - (q : ℝ) + 2) =
        -2 * s * ((q : ℝ) - 2) := by dsimp [s]; field_simp [hden_pos.ne']; ring
    have hzero_eq : ∀ i j : Fin n, lay i = lay j → M i j = 0 := fun i j heq => by
      have hA1 : G.adjMat i j = 0 := by
        simp only [OrientedDigraph.adjMat, Matrix.of_apply]
        have hf : G.adj i j = false := Bool.eq_false_iff.mpr fun h => by have := hlay i j h; omega
        simp [hf]
      have hA2 : G.adjMat j i = 0 := by
        simp only [OrientedDigraph.adjMat, Matrix.of_apply]
        have hf : G.adj j i = false := Bool.eq_false_iff.mpr fun h => by have := hlay j i h; omega
        simp [hf]
      have hK0 : compBallSymMat G q r i j - (G.adjMat i j + G.adjMat j i) = 0 := by
        by_contra hne
        rcases hK_supp i j hne with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      have h := hM2 i j; rw [hK0, hA1, hA2] at h; linarith
    have h2sum : 2 * dotProduct (fun i => w i * α i) (M.mulVec w) =
        ∑ i : Fin n, ∑ j : Fin n, if lay i < lay j then
          w i * w j * (α i * (2 * M i j) + α j * (2 * M j i)) else 0 := by
      have hL : 2 * dotProduct (fun i => w i * α i) (M.mulVec w) =
          ∑ i : Fin n, ∑ j : Fin n, w i * w j * (α i * (2 * M i j)) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have hsp : ∑ i : Fin n, ∑ j : Fin n, w i * w j * (α i * (2 * M i j)) =
          (∑ i : Fin n, ∑ j : Fin n, if lay i < lay j then
            w i * w j * (α i * (2 * M i j)) else 0) +
          (∑ i : Fin n, ∑ j : Fin n, if lay j < lay i then
            w i * w j * (α i * (2 * M i j)) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rcases lt_trichotomy (lay i) (lay j) with h1 | h2 | h3
        · simp [h1, not_lt.mpr h1.le]
        · simp [h2, hzero_eq i j h2]
        · simp [h3, not_lt.mpr h3.le]
      have hsw : (∑ i : Fin n, ∑ j : Fin n, if lay j < lay i then
            w i * w j * (α i * (2 * M i j)) else 0) =
          ∑ i : Fin n, ∑ j : Fin n, if lay i < lay j then
            w i * w j * (α j * (2 * M j i)) else 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      rw [hL, hsp, hsw, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    let L0 : Finset (Fin n) := Finset.univ.filter fun i => lay i = 0
    let L1 : Finset (Fin n) := Finset.univ.filter fun i => lay i = 1
    let L2 : Finset (Fin n) := Finset.univ.filter fun i => lay i = 2
    have hK_sym : ∀ i j, compBallSymMat G q r j i = compBallSymMat G q r i j := fun i j => by
      simp only [compBallSymMat_apply]; ring
    have hpair02 : ∀ i ∈ L0, ∀ j ∈ L2,
        w i * w j * (α i * (2 * M i j) + α j * (2 * M j i)) ≤ 0 := fun i hi j hj => by
      have hi0 : lay i = 0 := (Finset.mem_filter.mp hi).2
      have hj2 : lay j = 2 := (Finset.mem_filter.mp hj).2
      have hαi : α i = 1 := by simp [α, S, hi0]
      have hαj : α j = s ^ 2 := by simp [α, S, hj2]
      have hAji : G.adjMat j i = 0 := by
        simp only [OrientedDigraph.adjMat, Matrix.of_apply]
        have hf : G.adj j i = false := Bool.eq_false_iff.mpr fun h => by have := hlay j i h; omega
        simp [hf]
      have hval : α i * (2 * M i j) + α j * (2 * M j i) =
          -2 * s * ((q : ℝ) - 2) * G.adjMat i j -
            2 * (1 + s ^ 2) * (compBallSymMat G q r i j - (G.adjMat i j + G.adjMat j i)) := by
        rw [hαi, hαj, hM2 i j, hM2 j i, hK_sym i j, hAji]
        linear_combination hcoeff_diff * G.adjMat i j
      rw [hval]
      have ht1 : 0 ≤ 2 * s * ((q : ℝ) - 2) * G.adjMat i j :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hs_nn) hq2_pos.le) (G.adjMat_nonneg i j)
      have ht2 : 0 ≤ 2 * (1 + s ^ 2) * (compBallSymMat G q r i j - (G.adjMat i j + G.adjMat j i)) :=
        mul_nonneg (by nlinarith [sq_nonneg s]) (hK_nn i j)
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hw_nn i) (hw_nn j)) (by linarith)
    have hmid_le :
        (∑ i ∈ L0, ∑ j ∈ L1, w i * w j * (α i * (2 * M i j) + α j * (2 * M j i))) +
        (∑ j ∈ L1, ∑ k ∈ L2, w j * w k * (α j * (2 * M j k) + α k * (2 * M k j))) ≤ 0 := by
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_nonpos fun j hj => ?_
      have hj1 : lay j = 1 := (Finset.mem_filter.mp hj).2
      have hK_mid : ∀ a : Fin n,
          compBallSymMat G q r a j - (G.adjMat a j + G.adjMat j a) = 0 ∧
          compBallSymMat G q r j a - (G.adjMat j a + G.adjMat a j) = 0 := fun a =>
        ⟨by by_contra hne; rcases hK_supp a j hne with ⟨_, h⟩ | ⟨_, h⟩ <;> omega,
         by by_contra hne; rcases hK_supp j a hne with ⟨h, _⟩ | ⟨h, _⟩ <;> omega⟩
      have hsum_l : ∑ i ∈ L0, G.adjMat i j * w i = ∑ i : Fin n, G.adjMat i j * w i :=
        Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
          have hf : G.adj i j = false := Bool.eq_false_iff.mpr fun h =>
            (by simpa [L0] using hi : lay i ≠ 0) (Fin.ext (by have := hlay i j h; omega))
          simp [OrientedDigraph.adjMat, hf]
      have hsum_d : ∑ k ∈ L2, G.adjMat j k * w k = ∑ k : Fin n, G.adjMat j k * w k :=
        Finset.sum_subset (Finset.subset_univ _) fun k _ hk => by
          have hf : G.adj j k = false := Bool.eq_false_iff.mpr fun h =>
            (by simpa [L2] using hk : lay k ≠ 2) (Fin.ext (by have := hlay j k h; omega))
          simp [OrientedDigraph.adjMat, hf]
      have hL0_eq : ∑ i ∈ L0, w i * w j * (α i * (2 * M i j) + α j * (2 * M j i)) =
          w j * ((2 * lam + (q : ℝ) - 2) - α j * (2 * lam - (q : ℝ) + 2)) *
            ∑ i : Fin n, G.adjMat i j * w i := by
        rw [← hsum_l, Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi => ?_
        have hi0 : lay i = 0 := (Finset.mem_filter.mp hi).2
        have hαi : α i = 1 := by simp [α, S, hi0]
        have hAji : G.adjMat j i = 0 := by
          simp only [OrientedDigraph.adjMat, Matrix.of_apply]
          have hf : G.adj j i = false := Bool.eq_false_iff.mpr fun h => by have := hlay j i h; omega
          simp [hf]
        rw [hαi, hM2 i j, hM2 j i, (hK_mid i).1, (hK_mid i).2, hAji]; ring
      have hL2_eq : ∑ k ∈ L2, w j * w k * (α j * (2 * M j k) + α k * (2 * M k j)) =
          w j * (α j * (2 * lam + (q : ℝ) - 2) - s ^ 2 * (2 * lam - (q : ℝ) + 2)) *
            ∑ k : Fin n, G.adjMat j k * w k := by
        rw [← hsum_d, Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk => ?_
        have hk2 : lay k = 2 := (Finset.mem_filter.mp hk).2
        have hαk : α k = s ^ 2 := by simp [α, S, hk2]
        have hAkj : G.adjMat k j = 0 := by
          simp only [OrientedDigraph.adjMat, Matrix.of_apply]
          have hf : G.adj k j = false := Bool.eq_false_iff.mpr fun h => by have := hlay k j h; omega
          simp [hf]
        rw [hαk, hM2 j k, hM2 k j, (hK_mid k).2, (hK_mid k).1, hAkj]; ring
      have hmid_M : 2 * M.mulVec w j =
          (2 * lam + (q : ℝ) - 2) * (∑ k : Fin n, G.adjMat j k * w k) -
          (2 * lam - (q : ℝ) + 2) * (∑ i : Fin n, G.adjMat i j * w i) := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by
          rw [← mul_assoc, hM2 j k, (hK_mid k).2]; ring
      rw [hL0_eq, hL2_eq]
      set d_j := ∑ k : Fin n, G.adjMat j k * w k
      set l_j := ∑ i : Fin n, G.adjMat i j * w i
      by_cases hrpos : 0 < M.mulVec w j
      · have hαj : α j = 1 := by simp [α, S, hj1, hrpos]
        rw [hαj]
        have hval : w j * ((2 * lam + (q : ℝ) - 2) - 1 * (2 * lam - (q : ℝ) + 2)) * l_j +
            w j * (1 * (2 * lam + (q : ℝ) - 2) - s ^ 2 * (2 * lam - (q : ℝ) + 2)) * d_j =
            -2 * ((q : ℝ) - 2) * w j * (s * d_j - l_j) := by
          linear_combination w j * d_j * hcoeff_diff
        rw [hval]
        have hsd : 0 ≤ s * d_j - l_j := by
          have : (2 * lam - (q : ℝ) + 2) * (s * d_j - l_j) =
              (2 * lam + (q : ℝ) - 2) * d_j - (2 * lam - (q : ℝ) + 2) * l_j := by
            linear_combination d_j * hcoeff_id.symm
          nlinarith
        have hnn : 0 ≤ ((q : ℝ) - 2) * w j * (s * d_j - l_j) :=
          mul_nonneg (mul_nonneg hq2_pos.le (hw_nn j)) hsd
        linarith
      · have hαj : α j = s ^ 2 := by simp [α, S, hj1, hrpos]
        rw [hαj]
        have hval : w j * ((2 * lam + (q : ℝ) - 2) - s ^ 2 * (2 * lam - (q : ℝ) + 2)) * l_j +
            w j * (s ^ 2 * (2 * lam + (q : ℝ) - 2) - s ^ 2 * (2 * lam - (q : ℝ) + 2)) * d_j =
            -2 * s * ((q : ℝ) - 2) * w j * (l_j - s * d_j) := by
          linear_combination w j * l_j * hcoeff_diff
        rw [hval]
        have hls : 0 ≤ l_j - s * d_j := by
          have : (2 * lam - (q : ℝ) + 2) * (s * d_j - l_j) =
              (2 * lam + (q : ℝ) - 2) * d_j - (2 * lam - (q : ℝ) + 2) * l_j := by
            linear_combination d_j * hcoeff_id.symm
          nlinarith [not_lt.mp hrpos]
        have hnn : 0 ≤ s * ((q : ℝ) - 2) * w j * (l_j - s * d_j) :=
          mul_nonneg (mul_nonneg (mul_nonneg hs_nn hq2_pos.le) (hw_nn j)) hls
        linarith
    have hsplit_all :
        (∑ i : Fin n, ∑ j : Fin n, if lay i < lay j then
          w i * w j * (α i * (2 * M i j) + α j * (2 * M j i)) else 0) =
        (∑ i ∈ L0, ∑ j ∈ L1, w i * w j * (α i * (2 * M i j) + α j * (2 * M j i))) +
        (∑ i ∈ L0, ∑ j ∈ L2, w i * w j * (α i * (2 * M i j) + α j * (2 * M j i))) +
        (∑ j ∈ L1, ∑ k ∈ L2, w j * w k * (α j * (2 * M j k) + α k * (2 * M k j))) := by
      let g : Fin n → Fin n → ℝ := fun i j =>
        w i * w j * (α i * (2 * M i j) + α j * (2 * M j i))
      have hd01 : Disjoint L0 L1 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
      have hd02 : Disjoint L0 L2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
      have hd12 : Disjoint L1 L2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
      have hun : L0 ∪ L1 ∪ L2 = Finset.univ := by
        ext i; simp only [Finset.mem_union, L0, L1, L2, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]
        have := (lay i).isLt
        have : (lay i).val = 0 ∨ (lay i).val = 1 ∨ (lay i).val = 2 := by omega
        rcases this with h | h | h
        · exact Or.inl (Or.inl (Fin.ext h))
        · exact Or.inl (Or.inr (Fin.ext h))
        · exact Or.inr (Fin.ext h)
      have h0 : ∑ i ∈ L0, ∑ j : Fin n, (if lay i < lay j then g i j else 0) =
          (∑ i ∈ L0, ∑ j ∈ L1, g i j) + (∑ i ∈ L0, ∑ j ∈ L2, g i j) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i hi => ?_
        have hi0 := (Finset.mem_filter.mp hi).2
        rw [← hun, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
          Finset.sum_union hd01]
        have z0 : ∑ j ∈ L0, (if lay i < lay j then g i j else 0) = 0 :=
          Finset.sum_eq_zero fun j hj => by simp [hi0, (Finset.mem_filter.mp hj).2]
        have z1 : ∑ j ∈ L1, (if lay i < lay j then g i j else 0) = ∑ j ∈ L1, g i j :=
          Finset.sum_congr rfl fun j hj => by simp [hi0, (Finset.mem_filter.mp hj).2]
        have z2 : ∑ j ∈ L2, (if lay i < lay j then g i j else 0) = ∑ j ∈ L2, g i j :=
          Finset.sum_congr rfl fun j hj => by simp [hi0, (Finset.mem_filter.mp hj).2]
        rw [z0, z1, z2, zero_add]
      have h1 : ∑ i ∈ L1, ∑ j : Fin n, (if lay i < lay j then g i j else 0) =
          ∑ i ∈ L1, ∑ j ∈ L2, g i j := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi1 := (Finset.mem_filter.mp hi).2
        rw [← hun, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
          Finset.sum_union hd01]
        have z0 : ∑ j ∈ L0, (if lay i < lay j then g i j else 0) = 0 :=
          Finset.sum_eq_zero fun j hj => by simp [hi1, (Finset.mem_filter.mp hj).2]
        have z1 : ∑ j ∈ L1, (if lay i < lay j then g i j else 0) = 0 :=
          Finset.sum_eq_zero fun j hj => by simp [hi1, (Finset.mem_filter.mp hj).2]
        have z2 : ∑ j ∈ L2, (if lay i < lay j then g i j else 0) = ∑ j ∈ L2, g i j :=
          Finset.sum_congr rfl fun j hj => by simp [hi1, (Finset.mem_filter.mp hj).2]
        rw [z0, z1, z2]; ring
      have h2 : ∑ i ∈ L2, ∑ j : Fin n, (if lay i < lay j then g i j else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => by
          have hi2 := (Finset.mem_filter.mp hi).2
          have := (lay j).isLt; simp [hi2, show ¬(2 : Fin 3) < lay j by omega]
      calc ∑ i : Fin n, ∑ j : Fin n, (if lay i < lay j then g i j else 0)
          = ∑ i ∈ L0 ∪ L1 ∪ L2, ∑ j : Fin n, (if lay i < lay j then g i j else 0) := by rw [hun]
        _ = (∑ i ∈ L0, ∑ j : Fin n, _) + (∑ i ∈ L1, ∑ j : Fin n, _) + (∑ i ∈ L2, ∑ j : Fin n, _) := by
              rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
                Finset.sum_union hd01]
        _ = _ := by rw [h0, h1, h2]; ring
    have h02_le : ∑ i ∈ L0, ∑ j ∈ L2,
        w i * w j * (α i * (2 * M i j) + α j * (2 * M j i)) ≤ 0 :=
      Finset.sum_nonpos fun i hi => Finset.sum_nonpos fun j hj => hpair02 i hi j hj
    linarith [h2sum, hsplit_all, hmid_le, h02_le]
  have hopen : ∀ φ : ℝ, -2 < φ → φ < 2 → φ ≠ 0 → AllQParabolicEnvelopeHolds D q r w φ := by
    intro φ hlo' hhi' hne
    have hq2_pos : (0 : ℝ) < (q : ℝ) - 2 := by
      have : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · let lam : ℝ := ((q : ℝ) - 2) / (-φ)
      have hlam : ((q : ℝ) - 2) / 2 < lam := by
        dsimp [lam]; rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; nlinarith
      have hlam_pos : 0 < lam := by linarith
      have hphi_eq : ((q : ℝ) - 2) / lam = -φ := by
        dsimp [lam]; field_simp [hq2_pos.ne', (show -φ ≠ 0 by linarith)]
      have hs_eq : (2 * lam + (q : ℝ) - 2) / (2 * lam - (q : ℝ) + 2) =
          (2 + ((q : ℝ) - 2) / lam) / (2 - ((q : ℝ) - 2) / lam) := by
        rw [div_eq_div_iff (by linarith) (by
          have : ((q : ℝ) - 2) / lam < 2 := by rw [div_lt_iff₀ hlam_pos]; linarith
          linarith)]
        field_simp [hlam_pos.ne']; ring
      have hrev_lay : ∀ u v : Fin n, D.rev.adj u v = true →
          (⟨2 - (layer u).val, by omega⟩ : Fin 3) < ⟨2 - (layer v).val, by omega⟩ :=
        fun u v h => by have := hlayer v u h; exact Fin.mk_lt_mk.mpr (by omega)
      have hcw := hcut D.rev (fun u => ⟨2 - (layer u).val, by omega⟩) hrev_lay hlam
      dsimp only at hcw
      rw [hs_eq] at hcw
      have hrev := (allQ_parabolic_iff_cutMin (by omega : 3 ≤ q) D.rev w hw_nn hlam (r := r)).mpr hcw
      rw [hphi_eq] at hrev
      simpa using (allQ_parabolic_rev_iff D w (-φ)).mp hrev
    · let lam : ℝ := ((q : ℝ) - 2) / φ
      have hlam : ((q : ℝ) - 2) / 2 < lam := by
        dsimp [lam]; rw [div_lt_div_iff₀ (by norm_num) hpos]; nlinarith
      have hlam_pos : 0 < lam := by linarith
      have hphi_eq : ((q : ℝ) - 2) / lam = φ := by dsimp [lam]; field_simp [hq2_pos.ne', hpos.ne']
      have hs_eq : (2 * lam + (q : ℝ) - 2) / (2 * lam - (q : ℝ) + 2) =
          (2 + ((q : ℝ) - 2) / lam) / (2 - ((q : ℝ) - 2) / lam) := by
        rw [div_eq_div_iff (by linarith) (by
          have : ((q : ℝ) - 2) / lam < 2 := by rw [div_lt_iff₀ hlam_pos]; linarith
          linarith)]
        field_simp [hlam_pos.ne']; ring
      have hcw := hcut D layer hlayer hlam
      dsimp only at hcw
      rw [hs_eq] at hcw
      have hres := (allQ_parabolic_iff_cutMin (by omega : 3 ≤ q) D w hw_nn hlam (r := r)).mpr hcw
      rwa [hphi_eq] at hres
  by_cases h2 : phi = 2 ∨ phi = -2
  · exact allQ_parabolic_endpoints_unconditional D w h2
  · push Not at h2
    by_cases h0 : phi = 0
    · subst h0
      have hcontL : Continuous fun θ : ℝ =>
          (1 + θ ^ 2 / 4) * ∑ i : Fin n, w i * ((compNormCoreMat D q r).mulVec w) i := by fun_prop
      have hcontR : Continuous fun θ : ℝ =>
          ∑ i : Fin n, |w i * ((D.adjMat - D.adjMat.transpose).mulVec w) i +
            θ * (w i * ((compNormCoreMat D q r).mulVec w) i)| := by fun_prop
      have hseq : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      exact le_of_tendsto_of_tendsto (hcontL.continuousAt.tendsto.comp hseq)
        (hcontR.continuousAt.tendsto.comp hseq)
        (Filter.Eventually.of_forall fun m =>
          have hp : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
          have hle1 : 1 / ((m : ℝ) + 1) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m]
          hopen _ (by linarith) (by linarith) hp.ne')
    · exact hopen phi (lt_of_le_of_ne hlo (Ne.symm h2.2)) (lt_of_le_of_ne hhi h2.1) h0

/-- **Theorem `E4-3(3B)` (All Weighted `H_r`-Saturated DAGs, Entire Sharp Window):**
    If `D` is acyclic and `cumBall r` equals the transitive closure of `D`, then
    `PE^{(q,r)}(φ)` holds for all `w ≥ 0` and all `4 (1 - 4 / q) ≤ φ² ≤ 4`. -/
theorem allQ_PE_hrSaturated_dags_sharpWindow {n q r : ℕ} (hq : 4 ≤ q) (hr2 : 2 ≤ r) (hrq : r ≤ q / 2)
    (D : OrientedDigraph n) (hacyc : D.IsAcyclic)
    (hSat : ∀ u v : Fin n, (∃ t : ℕ, 1 ≤ t ∧ D.hasWalk t u v) → D.cumBall r u v = true)
    (w : Fin n → ℝ) (hw_nn : ∀ i, 0 ≤ w i)
    {phi : ℝ} (hlo : 4 * (1 - 4 / (q : ℝ)) ≤ phi ^ 2) (hhi : phi ^ 2 ≤ 4) :
    AllQParabolicEnvelopeHolds D q r w phi := by
  let P : OrientedDigraph n :=
    { adj := D.cumBall r
      irrefl := fun i => Bool.eq_false_iff.mpr fun h => by
        obtain ⟨t, h1, _, hw⟩ := (D.cumBall_eq_true_iff r i i).mp h
        exact hacyc t h1 i hw
      antisymm := fun i j hij => Bool.eq_false_iff.mpr fun hji => by
        obtain ⟨t1, h1, _, hw1⟩ := (D.cumBall_eq_true_iff r i j).mp hij
        obtain ⟨t2, h2, _, hw2⟩ := (D.cumBall_eq_true_iff r j i).mp hji
        exact hacyc (t1 + t2) (by omega) i (D.hasWalk_trans hw1 hw2) }
  have hPtr : P.IsTransitive := fun u v z huv hvz => by
    obtain ⟨t1, h1, _, hw1⟩ := (D.cumBall_eq_true_iff r u v).mp huv
    obtain ⟨t2, h2, _, hw2⟩ := (D.cumBall_eq_true_iff r v z).mp hvz
    exact hSat u z ⟨t1 + t2, by omega, D.hasWalk_trans hw1 hw2⟩
  have hsub : ∀ i j : Fin n, D.adj i j = true → P.adj i j = true := fun i j h =>
    (D.cumBall_eq_true_iff r i j).mpr ⟨1, le_rfl, by omega, ⟨j, h, rfl⟩⟩
  have hball_eq : ∀ (t : ℕ), r ≤ t → D.cumBall t = P.cumBall t := fun t hrt => by
    funext i j; apply Bool.eq_iff_iff.mpr
    rw [D.cumBall_eq_true_iff, P.cumBall_eq_true_iff]
    constructor
    · rintro ⟨m, h1, h2, hw⟩
      exact ⟨1, le_rfl, by omega, ⟨j, hSat i j ⟨m, h1, hw⟩, rfl⟩⟩
    · rintro ⟨m, h1, _, hw⟩
      have hPij : P.adj i j = true := by
        have hwa : ∀ m' a b, 1 ≤ m' → P.hasWalk m' a b → P.adj a b = true := by
          intro m'; induction m' with
          | zero => intro _ _ h; omega
          | succ m' ih =>
              intro a b _ ⟨c, hac, hcb⟩
              cases m' with
              | zero => change c = b at hcb; rwa [← hcb]
              | succ _ => exact hPtr a c b hac (ih c b (by omega) hcb)
        exact hwa m i j h1 hw
      obtain ⟨m', h1', h2', hw'⟩ := (D.cumBall_eq_true_iff r i j).mp hPij
      exact ⟨m', h1', h2'.trans hrt, hw'⟩
  have hP_PE := allQ_PE_all_weighted_posets (by omega : 3 ≤ q) (by omega : 1 ≤ r)
    (by omega : r < q) P hPtr w hw_nn (phi := phi) (by nlinarith) (by nlinarith)
  exact ballPreserving_arcDeletion_transfers_allQ_PE hq D P hsub
    (hball_eq r le_rfl) (hball_eq (q - r) (by omega)) w hw_nn hlo hhi hP_PE

/-- **Theorem `E4-3(3B)` Corollary (Growing-Height-`(r + 1)` DAGs, incl. `⌊q/2⌋ + 1` for `Gbar_q`):** -/
theorem allQ_PE_boundedHeight_dags_sharpWindow {n q r : ℕ} (hq : 4 ≤ q) (hr2 : 2 ≤ r)
    (hrq : r ≤ q / 2) (D : OrientedDigraph n)
    (height : Fin n → Fin (r + 1))
    (hheight : ∀ u v : Fin n, D.adj u v = true → height u < height v)
    (w : Fin n → ℝ) (hw_nn : ∀ i, 0 ≤ w i)
    {phi : ℝ} (hlo : 4 * (1 - 4 / (q : ℝ)) ≤ phi ^ 2) (hhi : phi ^ 2 ≤ 4) :
    AllQParabolicEnvelopeHolds D q r w phi := by
  have hstep : ∀ (t : ℕ) (u v : Fin n), D.hasWalk t u v → (height u).val + t ≤ (height v).val := by
    intro t; induction t with
    | zero => intro u v h; change u = v at h; subst h; omega
    | succ t ih =>
        intro u v ⟨z, huz, hzv⟩
        have := hheight u z huz; have := ih z v hzv; omega
  have hacyc : D.IsAcyclic := fun t ht1 u hw => by have := hstep t u u hw; omega
  have hSat : ∀ u v : Fin n, (∃ t : ℕ, 1 ≤ t ∧ D.hasWalk t u v) → D.cumBall r u v = true := by
    rintro u v ⟨t, ht1, hw⟩
    have := hstep t u v hw
    have hv := (height v).isLt
    exact (D.cumBall_eq_true_iff r u v).mpr ⟨t, ht1, by omega, hw⟩
  exact allQ_PE_hrSaturated_dags_sharpWindow hq hr2 hrq D hacyc hSat w hw_nn hlo hhi

/-! ### Part 3 — Shell-Skew Dual-Cone Comparison (`Ext #4 E4-5(5B)`)
    & Finite Simultaneous Signed Transport Sufficiency (`Astra DATG v12 §V.1`) -/

/-- **Theorem `E4-5(5B)` (Shell-Skew Dual-Cone Comparison):**
    For `Δ = H_{q-r} - H_r`, every shell-downstream vector `y` (`Δᵀ y ≤ Δ y`) satisfies
    `G_{r, q-r}ᵀ y ≤ (M_comp^{(q,r)})ᵀ y ≤ G_{q-r, r}ᵀ y` entrywise! -/
theorem shellSkew_dualCone_comparison {n q r : ℕ} (D : OrientedDigraph n)
    (y : Fin n → ℝ)
    (hdown : ∀ j : Fin n,
      ((kBallMat (q - r) D - kBallMat r D).transpose.mulVec y) j ≤
      ((kBallMat (q - r) D - kBallMat r D).mulVec y) j) :
    ∀ j : Fin n,
      ((splitGameMat D q r (q - r)).transpose.mulVec y) j ≤
        ((compBallMat D q r).transpose.mulVec y) j ∧
      ((compBallMat D q r).transpose.mulVec y) j ≤
        ((splitGameMat D q (q - r) r).transpose.mulVec y) j := by
  let Δ := kBallMat (q - r) D - kBallMat r D
  have hL : ∀ j : Fin n, ((compBallMat D q r).transpose.mulVec y) j -
      ((splitGameMat D q r (q - r)).transpose.mulVec y) j =
      (1 / 2 : ℝ) * ((Δ.mulVec y) j - (Δ.transpose.mulVec y) j) := fun j => by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Δ, compBallMat_apply, splitGameMat_apply, Matrix.sub_apply]; ring
  have hR : ∀ j : Fin n, ((splitGameMat D q (q - r) r).transpose.mulVec y) j -
      ((compBallMat D q r).transpose.mulVec y) j =
      (1 / 2 : ℝ) * ((Δ.mulVec y) j - (Δ.transpose.mulVec y) j) := fun j => by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Δ, compBallMat_apply, splitGameMat_apply, Matrix.sub_apply]; ring
  intro j
  have hj := hdown j
  constructor <;> linarith [hL j, hR j, hj]

/-- **Exact Knot Identity & Finite Simultaneous Signed Transport Sufficiency
    (`Astra DATG v12 §V.1`, Eq. 5.1):**
    For any sorted knot partition `-2 = z_0 < ... < z_s = 2` with adjacent-interval midpoint
    masses `p_j`, if a real matrix `c` satisfies `∑_j |c_{ij}| ≤ 1` and
    `∑_i c_{ij} (a_i, b_i) = h * p_j * (z_j, 1)`, then:
    1. `∑_j p_j * |z_j - z_k| = 1 + (z_k)² / 4` identically at every knot `k`;
    2. `∀ θ ∈ [-2, 2], (1 + θ² / 4) * h ≤ ∑_i |a_i + θ * b_i|`. -/
theorem signedTransport_implies_parabolicEnvelope {m s : ℕ} (hs : 1 ≤ s)
    (a b : Fin m → ℝ) (_ha_sum : ∑ i : Fin m, a i = 0) (_hh_pos : 0 < ∑ i : Fin m, b i)
    (z : Fin (s + 1) → ℝ) (hz_mono : StrictMono z)
    (hz0 : z ⟨0, by omega⟩ = -2) (hzs : z ⟨s, by omega⟩ = 2)
    (c : Fin m → Fin (s + 1) → ℝ)
    (hc_bd : ∀ i : Fin m, ∑ j : Fin (s + 1), |c i j| ≤ 1)
    (hc_a : ∀ j : Fin (s + 1),
      ∑ i : Fin m, c i j * a i = (∑ i : Fin m, b i) *
        ((if h0 : 0 < j.val then (z j - z ⟨j.val - 1, by omega⟩) / 8 else 0) +
         (if hlt : j.val < s then (z ⟨j.val + 1, by omega⟩ - z j) / 8 else 0)) * z j)
    (hc_b : ∀ j : Fin (s + 1),
      ∑ i : Fin m, c i j * b i = (∑ i : Fin m, b i) *
        ((if h0 : 0 < j.val then (z j - z ⟨j.val - 1, by omega⟩) / 8 else 0) +
         (if hlt : j.val < s then (z ⟨j.val + 1, by omega⟩ - z j) / 8 else 0))) :
    let p : Fin (s + 1) → ℝ := fun j =>
      (if h0 : 0 < j.val then (z j - z ⟨j.val - 1, by omega⟩) / 8 else 0) +
      (if hlt : j.val < s then (z ⟨j.val + 1, by omega⟩ - z j) / 8 else 0)
    (∀ k : Fin (s + 1), ∑ j : Fin (s + 1), p j * |z j - z k| = 1 + (z k) ^ 2 / 4) ∧
    (∀ θ : ℝ, -2 ≤ θ → θ ≤ 2 →
      (1 + θ ^ 2 / 4) * (∑ i : Fin m, b i) ≤ ∑ i : Fin m, |a i + θ * b i|) := by
  intro p
  set h : ℝ := ∑ i : Fin m, b i
  -- Rewrite any knot sum `∑_j p_j f(z_j)` as the trapezoid sum over intervals `[z_r, z_{r+1}]`.
  have htrap : ∀ (f : ℝ → ℝ),
      ∑ j : Fin (s + 1), p j * f (z j) =
      ∑ r : Fin s, (z ⟨r.val + 1, by omega⟩ - z ⟨r.val, by omega⟩) *
        (f (z ⟨r.val, by omega⟩) + f (z ⟨r.val + 1, by omega⟩)) / 8 := fun f => by
    have hL : ∑ j : Fin (s + 1), p j * f (z j) =
        (∑ j : Fin (s + 1), if h0 : 0 < j.val then
          ((z j - z ⟨j.val - 1, by omega⟩) / 8) * f (z j) else 0) +
        (∑ j : Fin (s + 1), if hlt : j.val < s then
          ((z ⟨j.val + 1, by omega⟩ - z j) / 8) * f (z j) else 0) := by
      simp only [p, add_mul, Finset.sum_add_distrib]
      congr 1 <;> exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    have h1 : (∑ j : Fin (s + 1), if h0 : 0 < j.val then
          ((z j - z ⟨j.val - 1, by omega⟩) / 8) * f (z j) else 0) =
        ∑ r : Fin s, ((z ⟨r.val + 1, by omega⟩ - z ⟨r.val, by omega⟩) / 8) *
          f (z ⟨r.val + 1, by omega⟩) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add]
      exact Finset.sum_congr rfl fun r _ => by
        simp only [Fin.val_succ, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]; rfl
    have h2 : (∑ j : Fin (s + 1), if hlt : j.val < s then
          ((z ⟨j.val + 1, by omega⟩ - z j) / 8) * f (z j) else 0) =
        ∑ r : Fin s, ((z ⟨r.val + 1, by omega⟩ - z ⟨r.val, by omega⟩) / 8) *
          f (z ⟨r.val, by omega⟩) := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, add_zero]
      exact Finset.sum_congr rfl fun r _ => by
        simp only [Fin.val_castSucc, r.isLt, ↓reduceDIte]; rfl
    rw [hL, h1, h2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring
  -- Exact telescoping of `(b - a)(|a + θ| + |b + θ|)/8` on any interval `[a, b]`.
  have hseg_ge : ∀ (u v θ : ℝ), u ≤ v →
      ((v + θ) * |v + θ| - (u + θ) * |u + θ|) / 8 ≤ (v - u) * (|u + θ| + |v + θ|) / 8 := by
    intro u v θ huv
    by_cases hu : 0 ≤ u + θ
    · have hv : 0 ≤ v + θ := by linarith
      rw [abs_of_nonneg hu, abs_of_nonneg hv]; linarith
    · by_cases hv : 0 ≤ v + θ
      · push Not at hu
        rw [abs_of_neg hu, abs_of_nonneg hv]
        have : 0 ≤ -2 * (u + θ) * (v + θ) := by nlinarith
        nlinarith
      · push Not at hu hv
        rw [abs_of_neg hu, abs_of_neg hv]; linarith
  have hseg_eq : ∀ (u v θ : ℝ), u ≤ v → (0 ≤ u + θ ∨ v + θ ≤ 0) →
      (v - u) * (|u + θ| + |v + θ|) / 8 = ((v + θ) * |v + θ| - (u + θ) * |u + θ|) / 8 := by
    intro u v θ huv hside
    rcases hside with hu | hv
    · have hv' : 0 ≤ v + θ := by linarith
      rw [abs_of_nonneg hu, abs_of_nonneg hv']; ring
    · have hu' : u + θ ≤ 0 := by linarith
      rw [abs_of_nonpos hu', abs_of_nonpos hv]; ring
  have hteles : ∀ (θ : ℝ),
      ∑ r : Fin s, ((z ⟨r.val + 1, by omega⟩ + θ) * |z ⟨r.val + 1, by omega⟩ + θ| -
        (z ⟨r.val, by omega⟩ + θ) * |z ⟨r.val, by omega⟩ + θ|) / 8 =
      ((2 + θ) * |2 + θ| - (-2 + θ) * |-2 + θ|) / 8 := fun θ => by
    let G : ℕ → ℝ := fun k =>
      if hk : k ≤ s then (z ⟨k, by omega⟩ + θ) * |z ⟨k, by omega⟩ + θ| / 8 else 0
    have h1 : ∀ r : Fin s,
        ((z ⟨r.val + 1, by omega⟩ + θ) * |z ⟨r.val + 1, by omega⟩ + θ| -
         (z ⟨r.val, by omega⟩ + θ) * |z ⟨r.val, by omega⟩ + θ|) / 8 =
        G (r.val + 1) - G r.val := fun r => by
      have h1' : r.val + 1 ≤ s := by omega
      have h0' : r.val ≤ s := by omega
      simp only [G, h1', h0', ↓reduceDIte]; ring
    simp_rw [h1]
    have hsum : ∀ t : ℕ, ∑ r ∈ Finset.range t, (G (r + 1) - G r) = G t - G 0 := fun t => by
      induction t with
      | zero => simp
      | succ t ih => rw [Finset.sum_range_succ, ih]; ring
    have hcast : ∑ r : Fin s, (G (r.val + 1) - G r.val) =
        ∑ r ∈ Finset.range s, (G (r + 1) - G r) :=
      Fin.sum_univ_eq_sum_range (fun r => G (r + 1) - G r) s
    rw [hcast, hsum s]
    simp only [G, le_rfl, Nat.zero_le, ↓reduceDIte, hzs, hz0]; ring
  have hquad_val : ∀ θ : ℝ, -2 ≤ θ → θ ≤ 2 →
      ((2 + θ) * |2 + θ| - (-2 + θ) * |-2 + θ|) / 8 = 1 + θ ^ 2 / 4 := fun θ h1 h2 => by
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; ring
  constructor
  · intro k
    rw [htrap (fun t => |t - z k|)]
    have heq_s : ∑ r : Fin s, (z ⟨r.val + 1, by omega⟩ - z ⟨r.val, by omega⟩) *
          (|z ⟨r.val, by omega⟩ - z k| + |z ⟨r.val + 1, by omega⟩ - z k|) / 8 =
        ∑ r : Fin s, ((z ⟨r.val + 1, by omega⟩ + (-z k)) * |z ⟨r.val + 1, by omega⟩ + (-z k)| -
          (z ⟨r.val, by omega⟩ + (-z k)) * |z ⟨r.val, by omega⟩ + (-z k)|) / 8 :=
      Finset.sum_congr rfl fun r _ => by
        have hle : z ⟨r.val, by omega⟩ ≤ z ⟨r.val + 1, by omega⟩ :=
          (hz_mono (Fin.mk_lt_mk.mpr (by omega))).le
        have hside : 0 ≤ z ⟨r.val, by omega⟩ + (-z k) ∨ z ⟨r.val + 1, by omega⟩ + (-z k) ≤ 0 := by
          by_cases hk : k.val ≤ r.val
          · left; have := hz_mono.monotone (show k ≤ ⟨r.val, by omega⟩ from hk); linarith
          · right; have := hz_mono.monotone (Fin.mk_le_mk.mpr (by omega) : (⟨r.val + 1, by omega⟩ : Fin (s + 1)) ≤ k); linarith
        simpa [sub_eq_add_neg] using hseg_eq (z ⟨r.val, by omega⟩) (z ⟨r.val + 1, by omega⟩) (-z k) hle hside
    rw [heq_s, hteles (-z k)]
    have hzk_lo : -2 ≤ z k := by
      rw [← hz0]; exact hz_mono.monotone (Fin.zero_le k)
    have hzk_hi : z k ≤ 2 := by
      rw [← hzs]; exact hz_mono.monotone (Fin.le_last k)
    have := hquad_val (-z k) (by linarith) (by linarith)
    linarith [neg_sq (z k)]
  · intro θ hlo hhi
    have hknots_ge : 1 + θ ^ 2 / 4 ≤ ∑ j : Fin (s + 1), p j * |z j + θ| := by
      rw [htrap (fun t => |t + θ|), ← hquad_val θ hlo hhi, ← hteles θ]
      exact Finset.sum_le_sum fun r _ =>
        hseg_ge (z ⟨r.val, by omega⟩) (z ⟨r.val + 1, by omega⟩) θ
          (hz_mono (Fin.mk_lt_mk.mpr (by omega))).le
    have hp_nn : ∀ j : Fin (s + 1), 0 ≤ p j := fun j =>
      add_nonneg
        (by split_ifs with h0
            · have := hz_mono (show (⟨j.val - 1, by omega⟩ : Fin (s + 1)) < j from
                Fin.mk_lt_mk.mpr (by omega))
              linarith
            · exact le_rfl)
        (by split_ifs with hlt
            · have := hz_mono (show j < (⟨j.val + 1, by omega⟩ : Fin (s + 1)) from
                Fin.mk_lt_mk.mpr (by omega))
              linarith
            · exact le_rfl)
    calc (1 + θ ^ 2 / 4) * h
        ≤ h * ∑ j : Fin (s + 1), p j * |z j + θ| := by nlinarith [_hh_pos, hknots_ge]
      _ = ∑ j : Fin (s + 1), |h * p j * (z j + θ)| := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
            rw [abs_mul, abs_of_nonneg (mul_nonneg _hh_pos.le (hp_nn j))]; ring
      _ = ∑ j : Fin (s + 1), |∑ i : Fin m, c i j * (a i + θ * b i)| :=
            Finset.sum_congr rfl fun j _ => by
              congr 1
              simp_rw [mul_add, Finset.sum_add_distrib,
                show ∀ i, c i j * (θ * b i) = θ * (c i j * b i) from fun _ => by ring,
                ← Finset.mul_sum, hc_a j, hc_b j]
              ring
      _ ≤ ∑ j : Fin (s + 1), ∑ i : Fin m, |c i j| * |a i + θ * b i| :=
            Finset.sum_le_sum fun j _ =>
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by rw [abs_mul])
      _ = ∑ i : Fin m, (∑ j : Fin (s + 1), |c i j|) * |a i + θ * b i| := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ i : Fin m, |a i + θ * b i| :=
            Finset.sum_le_sum fun i _ => by
              calc (∑ j, |c i j|) * |a i + θ * b i|
                  ≤ 1 * |a i + θ * b i| := mul_le_mul_of_nonneg_right (hc_bd i) (abs_nonneg _)
                _ = |a i + θ * b i| := one_mul _

end DATG.Capstone
