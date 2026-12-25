/-
  LeanCH/DATG/HalfCircleBreachAndWinding.lean
  Stage `§5.26` Modular Leaf Module #2 (Module 34) — Simultaneous Outside-Column
  Schur Duality & Homomorphism Rigidity, Common-Parent Energy Transfer, Exact
  Half-Circle Breach `β(G_k) = 2/(2q+1)` (`k ≤ 2q-1`) & Sharpened Word Bound,
  Arbitrary-Depth Long Common-Prefix Alternating-Rectangle Winding Obstruction,
  Compressed `O(q(1 + log* N))` Universal Host Embedding, Fixed-Depth Non-Embeddability,
  and Restricted Word-Bound Criterion (`V48` §§1–4, 6 + `V49` §§2–5):

  - **Part 1 — Simultaneous Outside-Column Schur Duality & Rigidity (`V48` §4; Thm 4.3(2)–(3)):**
    `outside_schur_simultaneous_duality`, `outside_schur_single_tie_bound`,
    `level_maximizer_homomorphism_rigidity`.
  - **Part 2 — Common-Parent Energy Transfer & Forced Loss (`V48` §6; Prop 14.1):**
    `common_parent_energy_transfer`.
  - **Part 3 — Exact `baseHost` Characterization & Arbitrary-Depth Integer-Interval Data (`V48` §3, `V49` §2.1):**
    `baseHost_exact_optimum_and_unique_minimizer`,
    `IntervalStateData`, `IntervalStateData.walkTrans`, `IntervalStateData.walkShift`,
    `intervalStateData_not_hasDirectedCycleLe`,
    `intervalStateData_no_strict_test_and_min_order`.
  - **Part 4 — Long Common-Prefix Winding, Depth `k ≤ 2q - 1` Breach, & Sharpened Word Bound (`V48` §§1–3, 6.1; `V49` §§2.2–2.3, 3.2):**
    `circleStep`, `windowStepSum`, `altRectDiff`,
    `altRectDiff_dvd_circumference`, `altRectDiff_abs_le_two_mul_tail`,
    `long_prefix_zero_rect_implies_no_strict_test`,
    `hostTower_exact_optimum_le_2q_sub_one`,
    `hostTower_sharpened_word_bound_le_2q_sub_one`,
    `winding_hitting_set_quantitative_bounds`,
    `marked_edge_winding_quantitative_bounds`.

  Part of the modularized `DATG.Capstone` theorem catalog.
-/
import LeanCH.DATG.MinimalDetSignAndWordBound

open scoped BigOperators Classical
open Finset

namespace DATG.Capstone

/-! ==========================================================================
    §5.26B. Simultaneous Outside-Column Schur Duality, Common-Parent Energy
            Transfer, Half-Circle Breach (`k ≤ 2q-1`), Arbitrary-Depth Winding,
            Compressed `O(q(1+log* N))` Embedding, and Restricted Word Criterion
    ========================================================================== -/

/-! ### Part 1 — Simultaneous Outside-Column Schur Duality & Homomorphism Rigidity (`V48` §4) -/

/-- **Simultaneous Outside-Column Schur Duality with Old-Row Slack (`V48` §4, Eqs. 10–11;
    Monograph Theorem 4.3(2)):**
    Let `A` (`h × h`, `h > 0`) be invertible with `A x = 1`, `Aᵀ p = 1`, `x, p > 0`,
    `s = ∑ x > 0`, embedded as top-left block of `M = [[A, B], [C, D]]` with `C x ≥ 1`.
    Set `R = C A⁻¹`, `Q = D - R B`, `σ = Bᵀ p - 1`. Then the following three conditions
    are equivalent:
    1. No probability law on `Fin h ⊕ Fin k` scores strictly above `1 / s` in every row of `M`.
    2. There exists `λ : Fin k → ℝ` (`λ ≥ 0`) with `λ_i = 0` whenever `(C x)_i > 1`,
       `p - Rᵀ λ ≥ 0`, and `σ + Qᵀ λ ≤ 0`.
    3. There exist no `r : Fin h → ℝ`, `z : Fin k → ℝ` (`r, z ≥ 0`) with `p · r < σ · z`
       and `(R r + Q z)_i ≥ 0` on all tied rows `(C x)_i = 1`. -/
theorem outside_schur_simultaneous_duality {h k : ℕ} (hh : 0 < h)
    (A : Matrix (Fin h) (Fin h) ℝ) (B : Matrix (Fin h) (Fin k) ℝ)
    (C : Matrix (Fin k) (Fin h) ℝ) (D : Matrix (Fin k) (Fin k) ℝ)
    (hA_unit : IsUnit A.det) (x p : Fin h → ℝ)
    (hx_pos : ∀ i, 0 < x i) (_hp_pos : ∀ i, 0 < p i)
    (hAx : A.mulVec x = fun _ => 1) (hpA : A.transpose.mulVec p = fun _ => 1)
    (hCx : ∀ i : Fin k, 1 ≤ (C.mulVec x) i) :
    let s : ℝ := ∑ i : Fin h, x i
    let R : Matrix (Fin k) (Fin h) ℝ := C * A⁻¹
    let Q : Matrix (Fin k) (Fin k) ℝ := D - R * B
    let σ : Fin k → ℝ := fun j => (B.transpose.mulVec p) j - 1
    let M : Matrix (Fin h ⊕ Fin k) (Fin h ⊕ Fin k) ℝ := Matrix.fromBlocks A B C D
    ((¬∃ w : Fin h ⊕ Fin k → ℝ, (∀ z, 0 ≤ w z) ∧ (∑ z, w z = 1) ∧
        ∀ z, 1 / s < (M.mulVec w) z) ↔
     (∃ lam : Fin k → ℝ, (∀ i, 0 ≤ lam i) ∧
        (∀ i, 1 < (C.mulVec x) i → lam i = 0) ∧
        (∀ j, 0 ≤ p j - (R.transpose.mulVec lam) j) ∧
        (∀ j, σ j + (Q.transpose.mulVec lam) j ≤ 0))) ∧
    ((¬∃ w : Fin h ⊕ Fin k → ℝ, (∀ z, 0 ≤ w z) ∧ (∑ z, w z = 1) ∧
        ∀ z, 1 / s < (M.mulVec w) z) ↔
     (¬∃ (r : Fin h → ℝ) (z : Fin k → ℝ),
        (∀ i, 0 ≤ r i) ∧ (∀ j, 0 ≤ z j) ∧
        dotProduct p r < dotProduct σ z ∧
        ∀ i, (C.mulVec x) i = 1 → 0 ≤ (R.mulVec r + Q.mulVec z) i)) := by
  intro s R Q σ M
  have hs_pos : 0 < s := Finset.sum_pos (fun i _ => hx_pos i) ⟨⟨0, hh⟩, Finset.mem_univ _⟩
  have hps : ∑ i : Fin h, p i = s := by
    calc ∑ i : Fin h, p i = dotProduct p (fun _ => 1) := by simp [dotProduct]
      _ = dotProduct p (A.mulVec x) := by rw [hAx]
      _ = dotProduct (A.transpose.mulVec p) x := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = dotProduct (fun _ => 1) x := by rw [hpA]
      _ = s := by simp [dotProduct, s]
  have hAT_unit : IsUnit A.transpose.det := by rwa [Matrix.det_transpose]
  have hp_eq : p = A.transpose⁻¹.mulVec (fun _ => 1) := by
    rw [← hpA, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hAT_unit, Matrix.one_mulVec]
  -- (1) → (2) via `exists_dual_or_strict_primal` on `Fin (h + k)`.
  have h12 : (¬∃ w : Fin h ⊕ Fin k → ℝ, (∀ z, 0 ≤ w z) ∧ (∑ z, w z = 1) ∧
        ∀ z, 1 / s < (M.mulVec w) z) →
      ∃ lam : Fin k → ℝ, (∀ i, 0 ≤ lam i) ∧
        (∀ i, 1 < (C.mulVec x) i → lam i = 0) ∧
        (∀ j, 0 ≤ p j - (R.transpose.mulVec lam) j) ∧
        (∀ j, σ j + (Q.transpose.mulVec lam) j ≤ 0) := by
    intro hno
    let e : Fin h ⊕ Fin k ≃ Fin (h + k) := finSumFinEquiv
    let M' : Matrix (Fin (h + k)) (Fin (h + k)) ℝ :=
      Matrix.of fun u v => M (e.symm u) (e.symm v) - 1 / s
    rcases exists_dual_or_strict_primal (by omega : 0 < h + k) M' with
      ⟨y, hy_nn, hy_sum, hy_le⟩ | ⟨w', hw'_nn, hw'_sum, hw'_pos⟩
    · -- Scale `(a, lam) = s • (y ∘ e)` so `∑ a + ∑ lam = s` and `Mᵀ (a, lam) ≤ 1`.
      let a : Fin h → ℝ := fun i => s * y (e (Sum.inl i))
      let lam : Fin k → ℝ := fun i => s * y (e (Sum.inr i))
      have ha_nn : ∀ i, 0 ≤ a i := fun i => mul_nonneg hs_pos.le (hy_nn _)
      have hlam_nn : ∀ i, 0 ≤ lam i := fun i => mul_nonneg hs_pos.le (hy_nn _)
      have hsum_al : (∑ i : Fin h, a i) + (∑ i : Fin k, lam i) = s := by
        dsimp [a, lam]
        rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
        have h1 : (∑ i : Fin h, y (e (Sum.inl i))) + (∑ i : Fin k, y (e (Sum.inr i))) =
            ∑ z : Fin (h + k), y z := by
          rw [← Fintype.sum_sum_type (f := fun z => y (e z)), Equiv.sum_comp e y]
        rw [h1, hy_sum, mul_one]
      have hcol_A : ∀ j : Fin h, (A.transpose.mulVec a) j + (C.transpose.mulVec lam) j ≤ 1 := fun j => by
        have hj := hy_le (e (Sum.inl j))
        have heq : (M'.transpose.mulVec y) (e (Sum.inl j)) =
            ((A.transpose.mulVec a) j + (C.transpose.mulVec lam) j - 1) / s := by
          simp only [M', Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply]
          rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
          simp only [Equiv.symm_apply_apply, sub_mul, Finset.sum_sub_distrib]
          have h1 : (∑ i : Fin h, y (e (Sum.inl i))) + (∑ i : Fin k, y (e (Sum.inr i))) = 1 := by
            rw [← Fintype.sum_sum_type (f := fun z => y (e z)), Equiv.sum_comp e y]; exact hy_sum
          dsimp [M, a, lam, Matrix.fromBlocks]
          have hA : ∑ i : Fin h, A i j * (s * y (e (Sum.inl i))) =
              s * ∑ i : Fin h, A i j * y (e (Sum.inl i)) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
          have hC : ∑ i : Fin k, C i j * (s * y (e (Sum.inr i))) =
              s * ∑ i : Fin k, C i j * y (e (Sum.inr i)) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
          have hys : (∑ i : Fin h, 1 / s * y (e (Sum.inl i))) + (∑ i : Fin k, 1 / s * y (e (Sum.inr i))) =
              1 / s := by rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, h1, mul_one]
          rw [hA, hC]
          have hsub : (∑ x : Fin h, A x j * y (e (Sum.inl x))) - (∑ x : Fin h, 1 / s * y (e (Sum.inl x))) +
              ((∑ x : Fin k, C x j * y (e (Sum.inr x))) - (∑ x : Fin k, 1 / s * y (e (Sum.inr x)))) =
              (∑ x : Fin h, A x j * y (e (Sum.inl x))) + (∑ x : Fin k, C x j * y (e (Sum.inr x))) - 1 / s := by
            linarith
          rw [hsub]; field_simp [hs_pos.ne']
        rw [heq, div_le_iff₀ hs_pos, zero_mul] at hj; linarith
      have hcol_B : ∀ j : Fin k, (B.transpose.mulVec a) j + (D.transpose.mulVec lam) j ≤ 1 := fun j => by
        have hj := hy_le (e (Sum.inr j))
        have heq : (M'.transpose.mulVec y) (e (Sum.inr j)) =
            ((B.transpose.mulVec a) j + (D.transpose.mulVec lam) j - 1) / s := by
          simp only [M', Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply]
          rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
          simp only [Equiv.symm_apply_apply, sub_mul, Finset.sum_sub_distrib]
          have h1 : (∑ i : Fin h, y (e (Sum.inl i))) + (∑ i : Fin k, y (e (Sum.inr i))) = 1 := by
            rw [← Fintype.sum_sum_type (f := fun z => y (e z)), Equiv.sum_comp e y]; exact hy_sum
          dsimp [M, a, lam, Matrix.fromBlocks]
          have hB : ∑ i : Fin h, B i j * (s * y (e (Sum.inl i))) =
              s * ∑ i : Fin h, B i j * y (e (Sum.inl i)) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
          have hD : ∑ i : Fin k, D i j * (s * y (e (Sum.inr i))) =
              s * ∑ i : Fin k, D i j * y (e (Sum.inr i)) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
          have hys : (∑ i : Fin h, 1 / s * y (e (Sum.inl i))) + (∑ i : Fin k, 1 / s * y (e (Sum.inr i))) =
              1 / s := by rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, h1, mul_one]
          rw [hB, hD]
          have hsub : (∑ x : Fin h, B x j * y (e (Sum.inl x))) - (∑ x : Fin h, 1 / s * y (e (Sum.inl x))) +
              ((∑ x : Fin k, D x j * y (e (Sum.inr x))) - (∑ x : Fin k, 1 / s * y (e (Sum.inr x)))) =
              (∑ x : Fin h, B x j * y (e (Sum.inl x))) + (∑ x : Fin k, D x j * y (e (Sum.inr x))) - 1 / s := by
            linarith
          rw [hsub]; field_simp [hs_pos.ne']
        rw [heq, div_le_iff₀ hs_pos, zero_mul] at hj; linarith
      -- Pairing with `(x, 0)` forces exact equality on all old columns and on `lam_i * ((C x)_i - 1)`.
      have hpair : ∑ j : Fin h, x j * ((A.transpose.mulVec a) j + (C.transpose.mulVec lam) j) =
          (∑ i : Fin h, a i) + ∑ i : Fin k, lam i * (C.mulVec x) i := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        · calc ∑ j : Fin h, x j * (A.transpose.mulVec a) j
              = dotProduct x (A.transpose.mulVec a) := rfl
            _ = dotProduct (A.mulVec x) a := by
                  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
            _ = ∑ i : Fin h, a i := by rw [hAx]; simp [dotProduct]
        · calc ∑ j : Fin h, x j * (C.transpose.mulVec lam) j
              = dotProduct x (C.transpose.mulVec lam) := rfl
            _ = dotProduct (C.mulVec x) lam := by
                  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
            _ = ∑ i : Fin k, lam i * (C.mulVec x) i := by
                  simp [dotProduct, mul_comm]
      have hge_s : s ≤ (∑ i : Fin h, a i) + ∑ i : Fin k, lam i * (C.mulVec x) i := by
        rw [← hsum_al]
        refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
        nlinarith [hlam_nn i, hCx i]
      have hle_s : ∑ j : Fin h, x j * ((A.transpose.mulVec a) j + (C.transpose.mulVec lam) j) ≤ s := by
        calc _ ≤ ∑ j : Fin h, x j * 1 :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hcol_A j) (hx_pos j).le
          _ = s := by simp [s]
      have hlam_zero : ∀ i : Fin k, 1 < (C.mulVec x) i → lam i = 0 := fun i hgt => by
        have hsum_zero : ∑ r : Fin k, lam r * ((C.mulVec x) r - 1) = 0 := by
          have : ∑ r : Fin k, lam r * ((C.mulVec x) r - 1) =
              (∑ r : Fin k, lam r * (C.mulVec x) r) - ∑ r : Fin k, lam r := by
            simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
          linarith
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun r _ =>
          mul_nonneg (hlam_nn r) (by linarith [hCx r])).mp hsum_zero i (Finset.mem_univ i)
        rcases mul_eq_zero.mp hterm with h | h
        · exact h
        · linarith
      have hcol_A_eq : A.transpose.mulVec a + C.transpose.mulVec lam = fun _ => 1 := by
        ext j
        have hsum_zero : ∑ r : Fin h, x r * (1 - ((A.transpose.mulVec a) r + (C.transpose.mulVec lam) r)) = 0 := by
          have : ∑ r : Fin h, x r * (1 - ((A.transpose.mulVec a) r + (C.transpose.mulVec lam) r)) =
              s - ∑ r : Fin h, x r * ((A.transpose.mulVec a) r + (C.transpose.mulVec lam) r) := by
            simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]; rfl
          linarith
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun r _ =>
          mul_nonneg (hx_pos r).le (by linarith [hcol_A r])).mp hsum_zero j (Finset.mem_univ j)
        rcases mul_eq_zero.mp hterm with h | h
        · linarith [hx_pos j]
        · simp only [Pi.add_apply]; linarith
      have ha_eq : a = p - R.transpose.mulVec lam := by
        have h1 : A.transpose.mulVec a = (fun _ => 1) - C.transpose.mulVec lam := by
          ext j; have := congrFun hcol_A_eq j; simp only [Pi.add_apply, Pi.sub_apply] at this ⊢; linarith
        calc a = A.transpose⁻¹.mulVec (A.transpose.mulVec a) := by
                rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hAT_unit, Matrix.one_mulVec]
          _ = A.transpose⁻¹.mulVec ((fun _ => 1) - C.transpose.mulVec lam) := by rw [h1]
          _ = p - (A.transpose⁻¹ * C.transpose).mulVec lam := by
                rw [Matrix.mulVec_sub, ← hp_eq, Matrix.mulVec_mulVec]
          _ = p - R.transpose.mulVec lam := by
                congr 2; dsimp [R]; rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv]
      refine ⟨lam, hlam_nn, hlam_zero, fun j => ?_, fun j => ?_⟩
      · have := ha_nn j; rw [ha_eq] at this; exact this
      · have hB := hcol_B j
        rw [ha_eq, Matrix.mulVec_sub] at hB
        have hQ_eq : (Q.transpose.mulVec lam) j =
            (D.transpose.mulVec lam) j - (B.transpose.mulVec (R.transpose.mulVec lam)) j := by
          dsimp [Q]; rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.sub_mulVec, Matrix.mulVec_mulVec]
          rfl
        dsimp [σ]; rw [hQ_eq]; simp only [Pi.sub_apply] at hB; linarith
    · exfalso
      refine hno ⟨fun z => w' (e z), fun z => hw'_nn (e z), by rw [Equiv.sum_comp e w']; exact hw'_sum, fun z => ?_⟩
      have hz := hw'_pos (e z)
      have heq : (M'.mulVec w') (e z) = (M.mulVec (fun t => w' (e t))) z - 1 / s := by
        simp only [M', Matrix.mulVec, dotProduct, Matrix.of_apply]
        rw [← Equiv.sum_comp e]
        simp only [Equiv.symm_apply_apply, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [Equiv.sum_comp e w', hw'_sum, mul_one]
      rw [heq] at hz; linarith
  -- (2) → (1): direct pairing with `(a, lam)` where `a = p - Rᵀ lam`.
  have h21 : (∃ lam : Fin k → ℝ, (∀ i, 0 ≤ lam i) ∧
        (∀ i, 1 < (C.mulVec x) i → lam i = 0) ∧
        (∀ j, 0 ≤ p j - (R.transpose.mulVec lam) j) ∧
        (∀ j, σ j + (Q.transpose.mulVec lam) j ≤ 0)) →
      ¬∃ w : Fin h ⊕ Fin k → ℝ, (∀ z, 0 ≤ w z) ∧ (∑ z, w z = 1) ∧
        ∀ z, 1 / s < (M.mulVec w) z := by
    rintro ⟨lam, hlam_nn, hlam_z, ha_nn, hσ_le⟩ ⟨w, hw_nn, hw_sum, hw_gt⟩
    let a : Fin h → ℝ := fun j => p j - (R.transpose.mulVec lam) j
    let y : Fin h ⊕ Fin k → ℝ := Sum.elim a lam
    have hy_nn : ∀ z, 0 ≤ y z := fun z => by rcases z with j | i; exact ha_nn j; exact hlam_nn i
    have hsum_y : ∑ z : Fin h ⊕ Fin k, y z = s := by
      rw [Fintype.sum_sum_type]
      have hlam_Cx : ∑ i : Fin k, lam i = dotProduct lam (C.mulVec x) := by
        dsimp [dotProduct]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hgt : 1 < (C.mulVec x) i
        · rw [hlam_z i hgt, zero_mul]
        · have heq : (C.mulVec x) i = 1 := le_antisymm (not_lt.mp hgt) (hCx i)
          rw [heq, mul_one]
      have hR_sum : ∑ j : Fin h, (R.transpose.mulVec lam) j = dotProduct lam (C.mulVec x) := by
        calc ∑ j : Fin h, (R.transpose.mulVec lam) j
            = dotProduct (fun _ => 1) (R.transpose.mulVec lam) := by simp [dotProduct]
          _ = dotProduct (R.mulVec (fun _ => 1)) lam := by
                rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
          _ = dotProduct lam (C.mulVec x) := by
                rw [dotProduct_comm]; congr 1
                dsimp [R]; rw [← hAx, Matrix.mulVec_mulVec, Matrix.mul_assoc,
                  Matrix.nonsing_inv_mul _ hA_unit, Matrix.mul_one]
      dsimp [y, a]; rw [Finset.sum_sub_distrib, hps, hR_sum, hlam_Cx]; ring
    have hcol_le : ∀ z : Fin h ⊕ Fin k, (M.transpose.mulVec y) z ≤ 1 := by
      have hAR : A.transpose.mulVec (R.transpose.mulVec lam) = C.transpose.mulVec lam := by
        rw [Matrix.mulVec_mulVec]; dsimp [R]
        rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, ← Matrix.mul_assoc,
          Matrix.mul_nonsing_inv _ hAT_unit, Matrix.one_mul]
      rintro (j | j)
      · have heq : (M.transpose.mulVec y) (Sum.inl j) =
            (A.transpose.mulVec a) j + (C.transpose.mulVec lam) j := by
          simp [M, y, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks]
        rw [heq]
        have ha_v : a = p - R.transpose.mulVec lam := rfl
        rw [ha_v, Matrix.mulVec_sub, hAR]
        simp only [Pi.sub_apply]; rw [congrFun hpA j]; ring_nf; rfl
      · have heq : (M.transpose.mulVec y) (Sum.inr j) =
            (B.transpose.mulVec a) j + (D.transpose.mulVec lam) j := by
          simp [M, y, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks]
        rw [heq]
        have ha_v : a = p - R.transpose.mulVec lam := rfl
        rw [ha_v, Matrix.mulVec_sub]
        have hQ_eq : (Q.transpose.mulVec lam) j =
            (D.transpose.mulVec lam) j - (B.transpose.mulVec (R.transpose.mulVec lam)) j := by
          dsimp [Q]; rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.sub_mulVec, Matrix.mulVec_mulVec]
          rfl
        have hσ := hσ_le j; dsimp [σ] at hσ; simp only [Pi.sub_apply]; linarith
    have hpair_le : dotProduct y (M.mulVec w) ≤ 1 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
      calc ∑ z, w z * (M.transpose.mulVec y) z ≤ ∑ z, w z * 1 :=
            Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hcol_le z) (hw_nn z)
        _ = 1 := by simp [hw_sum]
    have hy_pos_ex : ∃ z0, 0 < y z0 := by
      by_contra h0; push Not at h0
      have : ∑ z, y z = 0 := Finset.sum_eq_zero fun z _ => le_antisymm (h0 z) (hy_nn z)
      linarith
    obtain ⟨z0, hz0⟩ := hy_pos_ex
    have hpair_gt : 1 < dotProduct y (M.mulVec w) := by
      calc 1 = ∑ z, y z * (1 / s) := by rw [← Finset.sum_mul, hsum_y]; field_simp [hs_pos.ne']
        _ < ∑ z, y z * (M.mulVec w) z :=
            Finset.sum_lt_sum (fun z _ => mul_le_mul_of_nonneg_left (hw_gt z).le (hy_nn z))
              ⟨z0, Finset.mem_univ _, mul_lt_mul_of_pos_left (hw_gt z0) hz0⟩
    linarith
  -- (2) → (3): direct pairing `(σ + Qᵀ lam) · z - (p - Rᵀ lam) · r ≤ 0`.
  have h23 : (∃ lam : Fin k → ℝ, (∀ i, 0 ≤ lam i) ∧
        (∀ i, 1 < (C.mulVec x) i → lam i = 0) ∧
        (∀ j, 0 ≤ p j - (R.transpose.mulVec lam) j) ∧
        (∀ j, σ j + (Q.transpose.mulVec lam) j ≤ 0)) →
      ¬∃ (r : Fin h → ℝ) (z : Fin k → ℝ),
        (∀ i, 0 ≤ r i) ∧ (∀ j, 0 ≤ z j) ∧
        dotProduct p r < dotProduct σ z ∧
        ∀ i, (C.mulVec x) i = 1 → 0 ≤ (R.mulVec r + Q.mulVec z) i := by
    rintro ⟨lam, hlam_nn, hlam_z, ha_nn, hσ_le⟩ ⟨r, z, hr_nn, hz_nn, hgain, htie⟩
    have h1 : 0 ≤ dotProduct lam (R.mulVec r + Q.mulVec z) :=
      Finset.sum_nonneg fun i _ => by
        by_cases hgt : 1 < (C.mulVec x) i
        · rw [hlam_z i hgt, zero_mul]
        · exact mul_nonneg (hlam_nn i) (htie i (le_antisymm (not_lt.mp hgt) (hCx i)))
    have h2 : dotProduct (fun j => σ j + (Q.transpose.mulVec lam) j) z ≤ 0 :=
      Finset.sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (hσ_le j) (hz_nn j)
    have h3 : 0 ≤ dotProduct (fun j => p j - (R.transpose.mulVec lam) j) r :=
      Finset.sum_nonneg fun j _ => mul_nonneg (ha_nn j) (hr_nn j)
    have hid : dotProduct σ z - dotProduct p r + dotProduct lam (R.mulVec r + Q.mulVec z) =
        dotProduct (fun j => σ j + (Q.transpose.mulVec lam) j) z -
        dotProduct (fun j => p j - (R.transpose.mulVec lam) j) r := by
      have hlamR : dotProduct lam (R.mulVec r) = dotProduct (R.transpose.mulVec lam) r := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      have hlamQ : dotProduct lam (Q.mulVec z) = dotProduct (Q.transpose.mulVec lam) z := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      have hadd : dotProduct lam (R.mulVec r + Q.mulVec z) =
          dotProduct lam (R.mulVec r) + dotProduct lam (Q.mulVec z) := dotProduct_add _ _ _
      have hsub1 : dotProduct (fun j => σ j + (Q.transpose.mulVec lam) j) z =
          dotProduct σ z + dotProduct (Q.transpose.mulVec lam) z := by
        dsimp [dotProduct]; simp_rw [add_mul, Finset.sum_add_distrib]
      have hsub2 : dotProduct (fun j => p j - (R.transpose.mulVec lam) j) r =
          dotProduct p r - dotProduct (R.transpose.mulVec lam) r := by
        dsimp [dotProduct]; simp_rw [sub_mul, Finset.sum_sub_distrib]
      linarith
    linarith
  -- (3) → (1): contrapositive — a strict improvement `(r, z)` yields `M w > (1/s) 1` via `x(ε)`.
  have h31 : (¬∃ (r : Fin h → ℝ) (z : Fin k → ℝ),
        (∀ i, 0 ≤ r i) ∧ (∀ j, 0 ≤ z j) ∧
        dotProduct p r < dotProduct σ z ∧
        ∀ i, (C.mulVec x) i = 1 → 0 ≤ (R.mulVec r + Q.mulVec z) i) →
      ¬∃ w : Fin h ⊕ Fin k → ℝ, (∀ z, 0 ≤ w z) ∧ (∑ z, w z = 1) ∧
        ∀ z, 1 / s < (M.mulVec w) z := by
    intro hno ⟨w, hw_nn, hw_sum, hw_gt⟩
    obtain ⟨zmin, _, hzmin⟩ := Finset.exists_min_image Finset.univ (fun z => (M.mulVec w) z)
      ⟨Sum.inl ⟨0, hh⟩, Finset.mem_univ _⟩
    set β : ℝ := (M.mulVec w) zmin
    have hβ_gt : 1 / s < β := hw_gt zmin
    have hβ_pos : 0 < β := lt_trans (div_pos one_pos hs_pos) hβ_gt
    let u : Fin h → ℝ := fun i => w (Sum.inl i) / β
    let z : Fin k → ℝ := fun j => w (Sum.inr j) / β
    have hz_nn : ∀ j, 0 ≤ z j := fun j => div_nonneg (hw_nn _) hβ_pos.le
    have hM_ge : ∀ t, 1 ≤ (M.mulVec (Sum.elim u z)) t := fun t => by
      have ht : β ≤ (M.mulVec w) t := hzmin t (Finset.mem_univ t)
      have heq : (M.mulVec (Sum.elim u z)) t = (M.mulVec w) t / β := by
        calc (M.mulVec (Sum.elim u z)) t
            = (∑ a₁, M t (Sum.inl a₁) * (w (Sum.inl a₁) / β)) +
                (∑ a₂, M t (Sum.inr a₂) * (w (Sum.inr a₂) / β)) := by
                  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, u, z]
          _ = ((∑ a₁, M t (Sum.inl a₁) * w (Sum.inl a₁)) +
                (∑ a₂, M t (Sum.inr a₂) * w (Sum.inr a₂))) / β := by
                  simp_rw [← mul_div_assoc, ← Finset.sum_div, ← add_div]
          _ = (M.mulVec w) t / β := by
                  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      rw [heq, one_le_div hβ_pos]; exact ht
    let r : Fin h → ℝ := fun i => (A.mulVec u + B.mulVec z) i - 1
    have hr_nn : ∀ i, 0 ≤ r i := fun i => by
      have hi := hM_ge (Sum.inl i)
      have heq : (M.mulVec (Sum.elim u z)) (Sum.inl i) = (A.mulVec u + B.mulVec z) i := by
        simp [M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks]
      rw [heq] at hi; simp only [Pi.add_apply] at hi; dsimp [r]; linarith
    have hsum_uz : (∑ i, u i) + (∑ j, z j) < s := by
      have htot : (∑ i, u i) + (∑ j, z j) = 1 / β := by
        dsimp [u, z]; rw [← Finset.sum_div, ← Finset.sum_div, ← add_div, ← Fintype.sum_sum_type, hw_sum]
      rw [htot, div_lt_iff₀ hβ_pos]
      have := (div_lt_iff₀ hs_pos).mp hβ_gt; linarith
    have hu_eq : u = x + A⁻¹.mulVec (r - B.mulVec z) := by
      have hAu : A.mulVec u = (fun _ => 1) + r - B.mulVec z := by
        ext i; simp only [Pi.add_apply, Pi.sub_apply, r]; ring
      calc u = A⁻¹.mulVec (A.mulVec u) := by
              rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA_unit, Matrix.one_mulVec]
        _ = A⁻¹.mulVec (A.mulVec x + (r - B.mulVec z)) := by rw [hAu, hAx]; congr 1; ext i; simp; ring
        _ = x + A⁻¹.mulVec (r - B.mulVec z) := by
              rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA_unit, Matrix.one_mulVec]
    have hgain : dotProduct p r < dotProduct σ z := by
      have hsum_u : ∑ i, u i = s + dotProduct p r - dotProduct p (B.mulVec z) := by
        rw [hu_eq]
        have hlin : ∑ i, (x + A⁻¹.mulVec (r - B.mulVec z)) i =
            s + dotProduct (fun _ => 1) (A⁻¹.mulVec (r - B.mulVec z)) := by
          simp [s, dotProduct, Finset.sum_add_distrib]
        rw [hlin]
        have hdot : dotProduct (fun _ => 1) (A⁻¹.mulVec (r - B.mulVec z)) =
            dotProduct p (r - B.mulVec z) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_nonsing_inv, ← hp_eq]
        rw [hdot, dotProduct_sub]; ring
      have hσz : dotProduct σ z = dotProduct p (B.mulVec z) - ∑ j, z j := by
        calc dotProduct σ z = dotProduct (B.transpose.mulVec p) z - ∑ j, z j := by
                dsimp [σ, dotProduct]; simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib]
          _ = dotProduct p (B.mulVec z) - ∑ j, z j := by
                congr 1; rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      linarith
    have htie : ∀ i, (C.mulVec x) i = 1 → 0 ≤ (R.mulVec r + Q.mulVec z) i := fun i hci => by
      have hi := hM_ge (Sum.inr i)
      have heq : (M.mulVec (Sum.elim u z)) (Sum.inr i) = (C.mulVec u + D.mulVec z) i := by
        simp [M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks]
      rw [heq, hu_eq, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_sub] at hi
      have hrew : (C.mulVec x + (C.mulVec (A⁻¹.mulVec r) - C.mulVec (A⁻¹.mulVec (B.mulVec z))) + D.mulVec z) i =
          (C.mulVec x) i + (R.mulVec r + Q.mulVec z) i := by
        dsimp [R, Q]
        rw [Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        simp only [Pi.sub_apply]; ring
      rw [hrew, hci] at hi; linarith
    exact hno ⟨r, z, hr_nn, hz_nn, hgain, htie⟩
  exact ⟨⟨h12, h21⟩, ⟨fun h1 => h23 (h12 h1), h31⟩⟩

/-- **Single-Tie Schur Lower Bound (`V48` §4, Eq. 12):**
    For a single tied outside vertex (`k = 1`, `C x = 1`, `D = 0`, `σ = pᵀ B - 1 > 0`),
    level optimality yields `(C A⁻¹ B) 0 0 ≥ σ * ((C A⁻¹) 0 j / p j)` for every `j`. -/
theorem outside_schur_single_tie_bound {h : ℕ} (hh : 0 < h)
    (A : Matrix (Fin h) (Fin h) ℝ) (B : Matrix (Fin h) (Fin 1) ℝ)
    (C : Matrix (Fin 1) (Fin h) ℝ) (hA_unit : IsUnit A.det) (x p : Fin h → ℝ)
    (hx_pos : ∀ i, 0 < x i) (hp_pos : ∀ i, 0 < p i)
    (hAx : A.mulVec x = fun _ => 1) (hpA : A.transpose.mulVec p = fun _ => 1)
    (hCx : (C.mulVec x) 0 = 1)
    (hno : ¬∃ w : Fin h ⊕ Fin 1 → ℝ, (∀ z, 0 ≤ w z) ∧ (∑ z, w z = 1) ∧
      ∀ z, 1 / (∑ i, x i) < ((Matrix.fromBlocks A B C (0 : Matrix (Fin 1) (Fin 1) ℝ)).mulVec w) z)
    (hσ_pos : 0 < (B.transpose.mulVec p) 0 - 1) :
    ∀ j : Fin h, ((B.transpose.mulVec p) 0 - 1) * ((C * A⁻¹) 0 j / p j) ≤ (C * A⁻¹ * B) 0 0 := by
  obtain ⟨lam, hlam_nn, _, ha_nn, hσ_le⟩ :=
    (outside_schur_simultaneous_duality hh A B C 0 hA_unit x p hx_pos hp_pos hAx hpA
      (fun i => by fin_cases i; exact le_of_eq hCx.symm)).1.mp hno
  have hQ0 : ((0 - C * A⁻¹ * B).transpose.mulVec lam) 0 = -((C * A⁻¹ * B) 0 0) * lam 0 := by
    simp [Matrix.mulVec, dotProduct]
  have hσ0 := hσ_le 0
  rw [hQ0] at hσ0
  have hlam0_pos : 0 < lam 0 := by
    by_contra hle; have hz : lam 0 = 0 := le_antisymm (not_lt.mp hle) (hlam_nn 0)
    rw [hz, mul_zero, add_zero] at hσ0; linarith
  have hCAB_ge : (B.transpose.mulVec p) 0 - 1 ≤ (C * A⁻¹ * B) 0 0 * lam 0 := by linarith
  have hCAB_pos : 0 < (C * A⁻¹ * B) 0 0 := by nlinarith
  intro j
  have haj := ha_nn j
  have hRj : ((C * A⁻¹).transpose.mulVec lam) j = (C * A⁻¹) 0 j * lam 0 := by
    simp [Matrix.mulVec, dotProduct]
  rw [hRj] at haj
  by_cases hneg : (C * A⁻¹) 0 j ≤ 0
  · have : ((B.transpose.mulVec p) 0 - 1) * ((C * A⁻¹) 0 j / p j) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hσ_pos.le (div_nonpos_of_nonpos_of_nonneg hneg (hp_pos j).le)
    linarith
  · push Not at hneg
    have hmul : ((B.transpose.mulVec p) 0 - 1) * ((C * A⁻¹) 0 j * lam 0) ≤
        ((C * A⁻¹ * B) 0 0 * lam 0) * p j :=
      mul_le_mul hCAB_ge (by linarith) (mul_nonneg hneg.le hlam0_pos.le) (by positivity)
    have hcancel : ((B.transpose.mulVec p) 0 - 1) * (C * A⁻¹) 0 j ≤ (C * A⁻¹ * B) 0 0 * p j := by
      nlinarith
    rw [mul_div_assoc', div_le_iff₀ (hp_pos j)]; exact hcancel

/-- **Homomorphism Rigidity of a Level-Maximizing Support (`V48` §4; Monograph Thm 4.3(3)):**
    If `D_A` (order `h > 0`) has `A x = 1, Aᵀ p = 1, x > 0, p > 0, IsUnit A.det`, and `G` admits
    no strict test above `β = 1 / ∑ x`, then EVERY homomorphism `φ : D_A → G` is an induced embedding! -/
theorem level_maximizer_homomorphism_rigidity {h m : ℕ} (hh : 0 < h)
    (D_A : OrientedDigraph h) (G : OrientedDigraph m)
    (hA_unit : IsUnit D_A.adjMat.det) (x p : Fin h → ℝ)
    (hx_pos : ∀ i, 0 < x i) (hp_pos : ∀ i, 0 < p i)
    (hAx : D_A.adjMat.mulVec x = fun _ => 1) (hpA : D_A.adjMat.transpose.mulVec p = fun _ => 1)
    (hopt : ∀ w : Fin m → ℝ, ¬PassesStrictTest G.adjMat (1 / ∑ i, x i) w)
    (φ : DigraphHom D_A G) :
    Function.Injective φ.map ∧ ∀ i j : Fin h, G.adj (φ.map i) (φ.map j) = D_A.adj i j := by
  have hs_pos : 0 < ∑ i : Fin h, x i := Finset.sum_pos (fun i _ => hx_pos i) ⟨⟨0, hh⟩, Finset.mem_univ _⟩
  have hAdj_eq : ∀ i j : Fin h, G.adj (φ.map i) (φ.map j) = D_A.adj i j := by
    intro i j
    cases hij : D_A.adj i j
    · -- Suppose `G.adj (φ.map i) (φ.map j) = true` while `D_A.adj i j = false` -> beat `β`!
      by_contra hne
      have hGij : G.adj (φ.map i) (φ.map j) = true := by
        cases h : G.adj (φ.map i) (φ.map j)
        · exact absurd h hne
        · rfl
      let v : Fin h → ℝ := D_A.adjMat⁻¹.mulVec (Pi.single i 1)
      have hAv : D_A.adjMat.mulVec v = Pi.single i 1 := by
        dsimp [v]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA_unit, Matrix.one_mulVec]
      have hsum_v : ∑ r : Fin h, v r = p i := by
        calc ∑ r : Fin h, v r = dotProduct (fun _ => 1) v := by simp [dotProduct]
          _ = dotProduct (D_A.adjMat.transpose.mulVec p) v := by rw [hpA]
          _ = dotProduct p (D_A.adjMat.mulVec v) := by
                rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
          _ = dotProduct p (Pi.single i 1) := by rw [hAv]
          _ = p i := by simp [dotProduct, Pi.single_apply]
      -- Choose small `ε > 0` so `x(ε) = x - ε v > 0` and `x(ε)_j ≥ ε`!
      let Mv : ℝ := 1 + ∑ r : Fin h, |v r|
      obtain ⟨r0, _, hr0_min⟩ := Finset.exists_min_image Finset.univ x ⟨⟨0, hh⟩, Finset.mem_univ _⟩
      set xmin := x r0
      have hxmin_pos : 0 < xmin := hx_pos r0
      let ε : ℝ := min (xmin / (2 * Mv)) (x j / (2 * (1 + |v j|)))
      have hε_pos : 0 < ε := lt_min (div_pos hxmin_pos (by dsimp [Mv]; positivity))
        (div_pos (hx_pos j) (by positivity))
      let xe : Fin h → ℝ := fun r => x r - ε * v r
      have hxe_pos : ∀ r : Fin h, 0 < xe r := fun r => by
        have hvr : |v r| < Mv := by
          dsimp [Mv]
          linarith [Finset.single_le_sum (f := fun t => |v t|) (fun _ _ => abs_nonneg _) (Finset.mem_univ r)]
        have h1 : ε * |v r| ≤ xmin / 2 := by
          have hle : ε ≤ xmin / (2 * Mv) := min_le_left _ _
          have hMv_pos : 0 < Mv := by dsimp [Mv]; positivity
          calc ε * |v r| ≤ (xmin / (2 * Mv)) * Mv :=
                mul_le_mul hle hvr.le (abs_nonneg _) (by positivity)
            _ = xmin / 2 := by field_simp [hMv_pos.ne']
        have hle_x : xmin ≤ x r := hr0_min r (Finset.mem_univ r)
        dsimp [xe]; linarith [(abs_le.mp (show |ε * v r| ≤ xmin / 2 by rw [abs_mul, abs_of_pos hε_pos]; exact h1)).2]
      have hxe_j : ε ≤ xe j := by
        have hle : ε ≤ x j / (2 * (1 + |v j|)) := min_le_right _ _
        have hmul : ε * (2 * (1 + |v j|)) ≤ x j := (le_div_iff₀ (by positivity)).mp hle
        have h1 : ε * v j ≤ ε * |v j| := mul_le_mul_of_nonneg_left (le_abs_self _) hε_pos.le
        dsimp [xe]; nlinarith [abs_nonneg (v j), hε_pos]
      have hsum_xe : ∑ r : Fin h, xe r = (∑ r : Fin h, x r) - ε * p i := by
        dsimp [xe]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_v]
      have hsum_xe_pos : 0 < ∑ r : Fin h, xe r :=
        Finset.sum_pos (fun r _ => hxe_pos r) ⟨⟨0, hh⟩, Finset.mem_univ _⟩
      have hsum_xe_lt : ∑ r : Fin h, xe r < ∑ r : Fin h, x r := by nlinarith [hp_pos i, hε_pos]
      -- Push `xe / ∑ xe` forward along `φ` into `G`!
      let w : Fin m → ℝ := fun u => (∑ r ∈ Finset.univ.filter (fun r => φ.map r = u), xe r) / ∑ r, xe r
      have hw_law : IsProbLaw w := by
        refine ⟨fun u => div_nonneg (Finset.sum_nonneg fun r _ => (hxe_pos r).le) hsum_xe_pos.le, ?_⟩
        dsimp [w]; rw [← Finset.sum_div, Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _),
          div_self hsum_xe_pos.ne']
      refine hopt w ⟨hw_law, fun u hu => ?_⟩
      -- Pick some `r` with `φ.map r = u`.
      have hex_r : ∃ r : Fin h, φ.map r = u := by
        by_contra hnone; push Not at hnone
        have : w u = 0 := by
          dsimp [w]; rw [Finset.sum_eq_zero fun r hr => absurd (Finset.mem_filter.mp hr).2 (hnone r), zero_div]
        linarith
      obtain ⟨r, rfl⟩ := hex_r
      have hscore_ge : 1 ≤ ∑ t : Fin h, G.adjMat (φ.map r) (φ.map t) * xe t := by
        have hA_xe : (D_A.adjMat.mulVec xe) r = 1 - ε * (Pi.single (M := fun _ => ℝ) i (1 : ℝ) r) := by
          have : xe = x - ε • v := rfl
          rw [this, Matrix.mulVec_sub, Matrix.mulVec_smul, hAx, hAv]; simp
        have hdom : ∀ t : Fin h, D_A.adjMat r t * xe t ≤ G.adjMat (φ.map r) (φ.map t) * xe t := fun t => by
          refine mul_le_mul_of_nonneg_right ?_ (hxe_pos t).le
          dsimp [OrientedDigraph.adjMat]; split_ifs with h1 h2
          · rfl
          · exact absurd (φ.map_adj r t h1) h2
          · norm_num
          · rfl
        by_cases hri : r = i
        · subst hri
          have hge_rest : ∑ t ∈ Finset.univ.erase j, D_A.adjMat r t * xe t ≤
              ∑ t ∈ Finset.univ.erase j, G.adjMat (φ.map r) (φ.map t) * xe t :=
            Finset.sum_le_sum fun t _ => hdom t
          have hDj : D_A.adjMat r j = 0 := by simp [OrientedDigraph.adjMat, hij]
          have hGj : G.adjMat (φ.map r) (φ.map j) = 1 := by simp [OrientedDigraph.adjMat, hGij]
          have hsplit1 := Finset.add_sum_erase Finset.univ (fun t => D_A.adjMat r t * xe t) (Finset.mem_univ j)
          have hsplit2 := Finset.add_sum_erase Finset.univ (fun t => G.adjMat (φ.map r) (φ.map t) * xe t) (Finset.mem_univ j)
          rw [hDj, zero_mul, zero_add] at hsplit1
          rw [hGj, one_mul] at hsplit2
          simp only [Pi.single_eq_same, mul_one] at hA_xe
          change ∑ t, D_A.adjMat r t * xe t = 1 - ε at hA_xe
          linarith
        · have hge := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hdom t
          simp only [Pi.single_eq_of_ne hri, mul_zero, sub_zero] at hA_xe
          change ∑ t, D_A.adjMat r t * xe t = 1 at hA_xe
          linarith
      have hGw_eq : (G.adjMat.mulVec w) (φ.map r) =
          (∑ t : Fin h, G.adjMat (φ.map r) (φ.map t) * xe t) / ∑ t, xe t := by
        change (∑ v : Fin m, G.adjMat (φ.map r) v *
            ((∑ t ∈ Finset.univ.filter (fun t => φ.map t = v), xe t) / ∑ t, xe t)) = _
        simp_rw [← mul_div_assoc, ← Finset.sum_div]
        congr 1
        calc ∑ v : Fin m, G.adjMat (φ.map r) v * ∑ t ∈ Finset.univ.filter (fun t => φ.map t = v), xe t
            = ∑ v : Fin m, ∑ t ∈ Finset.univ.filter (fun t => φ.map t = v), G.adjMat (φ.map r) (φ.map t) * xe t :=
                Finset.sum_congr rfl fun v _ => by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]
          _ = ∑ t : Fin h, G.adjMat (φ.map r) (φ.map t) * xe t :=
                Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
      rw [hGw_eq]
      calc 1 / ∑ t, x t < 1 / ∑ t, xe t := one_div_lt_one_div_of_lt hsum_xe_pos hsum_xe_lt
        _ ≤ _ := div_le_div_of_nonneg_right hscore_ge hsum_xe_pos.le
    · exact φ.map_adj i j hij
  refine ⟨fun i j heq => ?_, hAdj_eq⟩
  by_contra hne
  have hrow : ∀ l : Fin h, D_A.adjMat i l = D_A.adjMat j l := fun l => by
    dsimp [OrientedDigraph.adjMat]; rw [← hAdj_eq i l, ← hAdj_eq j l, heq]
  exact (isUnit_iff_ne_zero.mp hA_unit) (Matrix.det_zero_of_row_eq hne (funext hrow))

/-! ### Part 2 — Common-Parent Energy Transfer & Forced Loss (`V48` §6; Prop 14.1) -/

/-- Helper bias-variance identity over `ℂ` for any nonnegative weights. -/
private lemma complex_weighted_bias_variance {h : ℕ} (α : Fin h → ℝ) (f : Fin h → ℂ) (z : ℂ)
    (hα : ∀ j, 0 ≤ α j) :
    let c : ℝ := ∑ j : Fin h, α j
    let g : ℂ := if c = 0 then 0 else ((c⁻¹ : ℝ) : ℂ) * ∑ j : Fin h, (α j : ℂ) * f j
    let V : ℝ := if c = 0 then 0 else c⁻¹ * ∑ j : Fin h, α j * ‖f j - g‖ ^ 2
    ∑ j : Fin h, α j * ‖z - f j‖ ^ 2 = c * (‖z - g‖ ^ 2 + V) := by
  intro c g V
  by_cases hc : c = 0
  · have hα0 : ∀ j, α j = 0 := fun j =>
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hα k).mp hc j (Finset.mem_univ j)
    simp [hc, hα0]
  · have hmean : ∑ j : Fin h, (α j : ℂ) * (g - f j) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      have hsc : ∑ j : Fin h, (α j : ℂ) = (c : ℂ) := by dsimp [c]; push_cast; rfl
      rw [hsc]; dsimp [g]; rw [ite_eq_right hc, ← mul_assoc]
      have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
      have hinv : (c : ℂ) * ((c⁻¹ : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ hc, Complex.ofReal_one]
      rw [hinv, one_mul, sub_self]
    have hpt : ∀ j : Fin h, ‖z - f j‖ ^ 2 =
        ‖z - g‖ ^ 2 + ‖f j - g‖ ^ 2 + 2 * ((z - g) * starRingEnd ℂ (g - f j)).re := fun j => by
      have h1 : z - f j = (z - g) + (g - f j) := by ring
      rw [h1, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_add, show Complex.normSq (g - f j) = Complex.normSq (f j - g) from by
          rw [← neg_sub, Complex.normSq_neg]]
    simp_rw [hpt, mul_add, Finset.sum_add_distrib]
    have hcross : ∑ j : Fin h, α j * (2 * ((z - g) * starRingEnd ℂ (g - f j)).re) = 0 := by
      have hrew : ∀ j : Fin h, α j * (2 * ((z - g) * starRingEnd ℂ (g - f j)).re) =
          2 * ((z - g) * starRingEnd ℂ ((α j : ℂ) * (g - f j))).re := fun j => by
        rw [map_mul, Complex.conj_ofReal]
        have : (z - g) * ((α j : ℂ) * starRingEnd ℂ (g - f j)) =
            (α j : ℂ) * ((z - g) * starRingEnd ℂ (g - f j)) := by ring
        rw [this, Complex.re_ofReal_mul]; ring
      simp_rw [hrew, ← Finset.mul_sum, ← Complex.re_sum, ← Finset.mul_sum, ← map_sum, hmean,
        map_zero, mul_zero, Complex.zero_re, mul_zero]
    rw [hcross, add_zero, ← Finset.sum_mul]
    dsimp [V]; rw [ite_eq_right hc, mul_inv_cancel_left₀ hc]

/-- **Common-Parent Energy Transfer & Forced Parent Row Loss (`V48` §6, Eqs. 16–18;
    Monograph Proposition 14.1):**
    Given a support on maximal pairs `(T_i, U_i)` in `R(G)` with `A x = 1, Aᵀ p = 1, x, p > 0`,
    any arc witness map `wit i j ∈ U_i ∩ T_j`, and induced parent weights `d_{jv}, r_{iv}, c_v, b_{ij}`,
    proves all four parts: (1) probability laws & `0 ≤ c_v ≤ 1`, (2) exact row bias-variance
    energy transfer (Eq. 16), (3) stationary arc expectations `≤ E_f` and `≤ 4 E_f` (Eq. 17),
    and (4) forced row loss `L_i ≥ 1 - s β_- + c(O_G(u) \ U_i)` (Eq. 18). -/
theorem common_parent_energy_transfer {m h : ℕ} (hh : 0 < h) (G : OrientedDigraph m)
    (T U : Fin h → Finset (Fin m)) (hmax : ∀ i, IsMaxCompletePair G (T i, U i))
    (A : Matrix (Fin h) (Fin h) ℝ)
    (hA_def : ∀ i j, A i j = if (U i ∩ T j).Nonempty then 1 else 0)
    (x p : Fin h → ℝ) (hx_pos : ∀ i, 0 < x i) (hp_pos : ∀ i, 0 < p i)
    (hAx : A.mulVec x = fun _ => 1) (hpA : A.transpose.mulVec p = fun _ => 1)
    (wit : Fin h → Fin h → Fin m)
    (hwit : ∀ i j, (U i ∩ T j).Nonempty → wit i j ∈ U i ∩ T j) :
    let d_mat (j : Fin h) (v : Fin m) : ℝ :=
      ∑ i : Fin h, if (U i ∩ T j).Nonempty ∧ wit i j = v then p i else 0
    let r_mat (i : Fin h) (v : Fin m) : ℝ :=
      ∑ j : Fin h, if (U i ∩ T j).Nonempty ∧ wit i j = v then x j else 0
    let c_mass (v : Fin m) : ℝ := ∑ j : Fin h, x j * d_mat j v
    let b_mat (i j : Fin h) : ℝ := ∑ v ∈ U i, d_mat j v
    let L_loss (i : Fin h) : ℝ := ∑ j : Fin h, A i j * x j * (1 - b_mat i j)
    let g_mean (f : Fin h → ℂ) (v : Fin m) : ℂ :=
      if c_mass v = 0 then 0 else ((c_mass v)⁻¹ : ℂ) * ∑ j : Fin h, ((x j * d_mat j v : ℝ) : ℂ) * f j
    let V_var (f : Fin h → ℂ) (v : Fin m) : ℝ :=
      if c_mass v = 0 then 0 else (c_mass v)⁻¹ * ∑ j : Fin h, x j * d_mat j v * ‖f j - g_mean f v‖ ^ 2
    -- (1) Marginals, symmetry, bounds
    ((∀ j, ∑ v ∈ T j, d_mat j v = 1) ∧
     (∀ i, ∑ v ∈ U i, r_mat i v = 1) ∧
     (∀ v, c_mass v = ∑ i : Fin h, p i * r_mat i v) ∧
     (∑ v : Fin m, c_mass v = ∑ j : Fin h, x j) ∧
     (∀ v, 0 ≤ c_mass v ∧ c_mass v ≤ 1) ∧
     (∀ i j, 0 ≤ b_mat i j ∧ b_mat i j ≤ A i j)) ∧
    -- (2) Exact row energy identity (Eq. 16)
    (∀ (f : Fin h → ℂ) (i : Fin h),
      ∑ j : Fin h, A i j * x j * ‖f i - f j‖ ^ 2 =
        (∑ v ∈ U i, c_mass v * (‖f i - g_mean f v‖ ^ 2 + V_var f v)) +
        ∑ j : Fin h, A i j * x j * (1 - b_mat i j) * ‖f i - f j‖ ^ 2) ∧
    -- (3) Stationary arc expectations (Eq. 17)
    (∀ (π : Fin h → ℝ), (∀ i, 0 ≤ π i) →
      ∀ (f : Fin h → ℂ),
        let Ef : ℝ := ∑ i : Fin h, ∑ j : Fin h, π i * A i j * x j * ‖f i - f j‖ ^ 2
        (∑ i : Fin h, ∑ j : Fin h, π i * A i j * x j * c_mass (wit i j) * ‖f i - g_mean f (wit i j)‖ ^ 2 ≤ Ef) ∧
        (∑ i : Fin h, ∑ j : Fin h, π i * A i j * x j * c_mass (wit i j) * ‖f j - g_mean f (wit i j)‖ ^ 2 ≤ 4 * Ef)) ∧
    -- (4) Exact parent score identity & forced row loss (Eq. 18)
    ((∀ i, ∀ u ∈ T i, ∑ v ∈ G.outNbrs u, c_mass v = 1 - L_loss i + ∑ v ∈ G.outNbrs u \ U i, c_mass v) ∧
     (∀ β_minus : ℝ, (∀ w : Fin m → ℝ, IsProbLaw w → ∃ u, 0 < w u ∧ (G.adjMat.mulVec w) u ≤ β_minus) →
       ∃ u : Fin m, 0 < c_mass u ∧ ∀ i : Fin h, u ∈ T i →
         1 - (∑ j : Fin h, x j) * β_minus + ∑ v ∈ G.outNbrs u \ U i, c_mass v ≤ L_loss i)) := by
  intro d_mat r_mat c_mass b_mat L_loss g_mean V_var
  have hd_nn : ∀ j v, 0 ≤ d_mat j v := fun j v =>
    Finset.sum_nonneg fun i _ => by split_ifs; exact (hp_pos i).le; rfl
  have hr_nn : ∀ i v, 0 ≤ r_mat i v := fun i v =>
    Finset.sum_nonneg fun j _ => by split_ifs; exact (hx_pos j).le; rfl
  have hd_supp : ∀ j v, v ∉ T j → d_mat j v = 0 := fun j v hv =>
    Finset.sum_eq_zero fun i _ => by
      split_ifs with h1
      · exfalso; exact hv (h1.2 ▸ (Finset.mem_inter.mp (hwit i j h1.1)).2)
      · rfl
  have hr_supp : ∀ i v, v ∉ U i → r_mat i v = 0 := fun i v hv =>
    Finset.sum_eq_zero fun j _ => by
      split_ifs with h1
      · exfalso; exact hv (h1.2 ▸ (Finset.mem_inter.mp (hwit i j h1.1)).1)
      · rfl
  have hd_sum : ∀ j, ∑ v ∈ T j, d_mat j v = 1 := fun j => by
    have h1 : ∑ v ∈ T j, d_mat j v = ∑ v : Fin m, d_mat j v :=
      Finset.sum_subset (Finset.subset_univ _) fun v _ hv => hd_supp j v hv
    rw [h1]; dsimp [d_mat]; rw [Finset.sum_comm]
    calc ∑ i : Fin h, ∑ v : Fin m, (if (U i ∩ T j).Nonempty ∧ wit i j = v then p i else 0)
        = ∑ i : Fin h, if (U i ∩ T j).Nonempty then p i else 0 :=
            Finset.sum_congr rfl fun i _ => by
              by_cases hne : (U i ∩ T j).Nonempty
              · simp [hne]
              · simp [hne]
      _ = (A.transpose.mulVec p) j := by
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hA_def]
            exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
      _ = 1 := congrFun hpA j
  have hr_sum : ∀ i, ∑ v ∈ U i, r_mat i v = 1 := fun i => by
    have h1 : ∑ v ∈ U i, r_mat i v = ∑ v : Fin m, r_mat i v :=
      Finset.sum_subset (Finset.subset_univ _) fun v _ hv => hr_supp i v hv
    rw [h1]; dsimp [r_mat]; rw [Finset.sum_comm]
    calc ∑ j : Fin h, ∑ v : Fin m, (if (U i ∩ T j).Nonempty ∧ wit i j = v then x j else 0)
        = ∑ j : Fin h, if (U i ∩ T j).Nonempty then x j else 0 :=
            Finset.sum_congr rfl fun j _ => by
              by_cases hne : (U i ∩ T j).Nonempty
              · simp [hne]
              · simp [hne]
      _ = (A.mulVec x) i := by
            simp only [Matrix.mulVec, dotProduct, hA_def]
            exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      _ = 1 := congrFun hAx i
  have hr_le1 : ∀ i v, r_mat i v ≤ 1 := fun i v => by
    by_cases hv : v ∈ U i
    · rw [← hr_sum i]; exact Finset.single_le_sum (fun u _ => hr_nn i u) hv
    · rw [hr_supp i v hv]; exact zero_le_one
  have hc_sym : ∀ v, c_mass v = ∑ i : Fin h, p i * r_mat i v := fun v => by
    dsimp [c_mass, d_mat, r_mat]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  have hc_sum : ∑ v : Fin m, c_mass v = ∑ j : Fin h, x j := by
    dsimp [c_mass]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, show ∑ v : Fin m, d_mat j v = ∑ v ∈ T j, d_mat j v from
      (Finset.sum_subset (Finset.subset_univ _) fun v _ hv => hd_supp j v hv).symm, hd_sum j, mul_one]
  have hc_bounds : ∀ v, 0 ≤ c_mass v ∧ c_mass v ≤ 1 := fun v => by
    refine ⟨Finset.sum_nonneg fun j _ => mul_nonneg (hx_pos j).le (hd_nn j v), ?_⟩
    by_cases hpos : ∃ i j : Fin h, (U i ∩ T j).Nonempty ∧ wit i j = v
    · obtain ⟨i0, j0, hne0, hw0⟩ := hpos
      have hv_Ui0 : v ∈ U i0 := hw0 ▸ (Finset.mem_inter.mp (hwit i0 j0 hne0)).1
      have hv_Tj0 : v ∈ T j0 := hw0 ▸ (Finset.mem_inter.mp (hwit i0 j0 hne0)).2
      have hLv : ∑ i : Fin h, (if v ∈ U i then p i else 0) ≤ 1 := by
        calc _ ≤ ∑ i : Fin h, A i j0 * p i := Finset.sum_le_sum fun i _ => by
              rw [hA_def i j0]; split_ifs with h1 h2
              · linarith
              · exact absurd ⟨v, Finset.mem_inter.mpr ⟨h1, hv_Tj0⟩⟩ h2
              · linarith [hp_pos i]
              · simp
          _ = (A.transpose.mulVec p) j0 := rfl
          _ = 1 := congrFun hpA j0
      have hHv : ∑ j : Fin h, (if v ∈ T j then x j else 0) ≤ 1 := by
        calc _ ≤ ∑ j : Fin h, A i0 j * x j := Finset.sum_le_sum fun j _ => by
              rw [hA_def i0 j]; split_ifs with h1 h2
              · linarith
              · exact absurd ⟨v, Finset.mem_inter.mpr ⟨hv_Ui0, h1⟩⟩ h2
              · linarith [hx_pos j]
              · simp
          _ = (A.mulVec x) i0 := rfl
          _ = 1 := congrFun hAx i0
      have hle_prod : c_mass v ≤ (∑ i : Fin h, if v ∈ U i then p i else 0) *
          (∑ j : Fin h, if v ∈ T j then x j else 0) := by
        rw [Finset.sum_mul]; dsimp [c_mass, d_mat]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun i _ => ?_
        refine Finset.sum_le_sum fun j _ => ?_
        split_ifs with h1 h2 h3
        · linarith
        · exfalso; exact h3 (h1.2 ▸ (Finset.mem_inter.mp (hwit i j h1.1)).2)
        · exfalso; exact h2 (h1.2 ▸ (Finset.mem_inter.mp (hwit i j h1.1)).1)
        · exfalso; exact h2 (h1.2 ▸ (Finset.mem_inter.mp (hwit i j h1.1)).1)
        · rw [mul_zero]; exact mul_nonneg (hp_pos i).le (hx_pos j).le
        · simp
        · simp
        · simp
      have hnn1 : 0 ≤ ∑ i : Fin h, if v ∈ U i then p i else 0 :=
        Finset.sum_nonneg fun i _ => by split_ifs; exact (hp_pos i).le; rfl
      have hnn2 : 0 ≤ ∑ j : Fin h, if v ∈ T j then x j else 0 :=
        Finset.sum_nonneg fun j _ => by split_ifs; exact (hx_pos j).le; rfl
      nlinarith
    · push Not at hpos
      have hz : c_mass v = 0 := Finset.sum_eq_zero fun j _ => by
        have : d_mat j v = 0 := Finset.sum_eq_zero fun i _ => by
          split_ifs with h1; exact absurd h1.2 (hpos i j h1.1); rfl
        rw [this, mul_zero]
      linarith
  have hb_bounds : ∀ i j, 0 ≤ b_mat i j ∧ b_mat i j ≤ A i j := fun i j => by
    refine ⟨Finset.sum_nonneg fun v _ => hd_nn j v, ?_⟩
    rw [hA_def i j]; split_ifs with hne
    · calc b_mat i j = ∑ v ∈ U i, d_mat j v := rfl
        _ ≤ ∑ v : Fin m, d_mat j v := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => hd_nn j v
        _ = ∑ v ∈ T j, d_mat j v := (Finset.sum_subset (Finset.subset_univ _) fun v _ hv => hd_supp j v hv).symm
        _ = 1 := hd_sum j
    · have hz : b_mat i j = 0 := Finset.sum_eq_zero fun v hv =>
        hd_supp j v fun hvT => hne ⟨v, Finset.mem_inter.mpr ⟨hv, hvT⟩⟩
      linarith
  -- (2) Exact row energy transfer (Eq. 16).
  have hEq16 : ∀ (f : Fin h → ℂ) (i : Fin h),
      ∑ j : Fin h, A i j * x j * ‖f i - f j‖ ^ 2 =
        (∑ v ∈ U i, c_mass v * (‖f i - g_mean f v‖ ^ 2 + V_var f v)) +
        ∑ j : Fin h, A i j * x j * (1 - b_mat i j) * ‖f i - f j‖ ^ 2 := fun f i => by
    have hbv : ∑ v ∈ U i, c_mass v * (‖f i - g_mean f v‖ ^ 2 + V_var f v) =
        ∑ j : Fin h, x j * b_mat i j * ‖f i - f j‖ ^ 2 := by
      have h1 : ∀ v ∈ U i, c_mass v * (‖f i - g_mean f v‖ ^ 2 + V_var f v) =
          ∑ j : Fin h, (x j * d_mat j v) * ‖f i - f j‖ ^ 2 := fun v _ => by
        have hbv0 := (complex_weighted_bias_variance (fun j => x j * d_mat j v) f (f i)
          (fun j => mul_nonneg (hx_pos j).le (hd_nn j v))).symm
        simpa [c_mass, g_mean, V_var, Complex.ofReal_inv] using hbv0
      calc ∑ v ∈ U i, c_mass v * (‖f i - g_mean f v‖ ^ 2 + V_var f v)
          = ∑ v ∈ U i, ∑ j : Fin h, (x j * d_mat j v) * ‖f i - f j‖ ^ 2 := Finset.sum_congr rfl h1
        _ = ∑ j : Fin h, ∑ v ∈ U i, (x j * d_mat j v) * ‖f i - f j‖ ^ 2 := Finset.sum_comm
        _ = ∑ j : Fin h, x j * b_mat i j * ‖f i - f j‖ ^ 2 :=
              Finset.sum_congr rfl fun j _ => by
                dsimp [b_mat]; rw [Finset.mul_sum, Finset.sum_mul]
    rw [hbv, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hAb : A i j * b_mat i j = b_mat i j := by
      rw [hA_def i j]; split_ifs with hne
      · rw [one_mul]
      · have := hb_bounds i j; rw [hA_def i j, ite_eq_right hne] at this; linarith
    linear_combination (x j * ‖f i - f j‖ ^ 2) * hAb
  -- (3) Stationary arc expectations (Eq. 17).
  have hEq17 : ∀ (π : Fin h → ℝ), (∀ i, 0 ≤ π i) →
      ∀ (f : Fin h → ℂ),
        let Ef : ℝ := ∑ i : Fin h, ∑ j : Fin h, π i * A i j * x j * ‖f i - f j‖ ^ 2
        (∑ i : Fin h, ∑ j : Fin h, π i * A i j * x j * c_mass (wit i j) * ‖f i - g_mean f (wit i j)‖ ^ 2 ≤ Ef) ∧
        (∑ i : Fin h, ∑ j : Fin h, π i * A i j * x j * c_mass (wit i j) * ‖f j - g_mean f (wit i j)‖ ^ 2 ≤ 4 * Ef) := by
    intro π hπ f Ef
    have hbound1 : ∑ i : Fin h, ∑ j : Fin h, π i * A i j * x j * c_mass (wit i j) * ‖f i - g_mean f (wit i j)‖ ^ 2 ≤ Ef := by
      dsimp [Ef]
      refine Finset.sum_le_sum fun i _ => ?_
      have hgroup : ∑ j : Fin h, π i * A i j * x j * c_mass (wit i j) * ‖f i - g_mean f (wit i j)‖ ^ 2 =
          π i * ∑ v ∈ U i, r_mat i v * (c_mass v * ‖f i - g_mean f v‖ ^ 2) := by
        rw [Finset.mul_sum]
        calc ∑ j : Fin h, π i * A i j * x j * c_mass (wit i j) * ‖f i - g_mean f (wit i j)‖ ^ 2
            = ∑ j : Fin h, ∑ v ∈ U i,
                if (U i ∩ T j).Nonempty ∧ wit i j = v then
                  π i * x j * c_mass v * ‖f i - g_mean f v‖ ^ 2
                else 0 := Finset.sum_congr rfl fun j _ => by
                  rw [hA_def i j]; split_ifs with hne
                  · have hm : wit i j ∈ U i := (Finset.mem_inter.mp (hwit i j hne)).1
                    rw [Finset.sum_eq_single (wit i j)]
                    · simp [hne]
                    · intro v _ hv; simp [hv.symm]
                    · intro hnm; exact absurd hm hnm
                  · simp [hne]
          _ = ∑ v ∈ U i, ∑ j : Fin h,
                if (U i ∩ T j).Nonempty ∧ wit i j = v then
                  π i * x j * c_mass v * ‖f i - g_mean f v‖ ^ 2
                else 0 := Finset.sum_comm
          _ = ∑ v ∈ U i, π i * (r_mat i v * (c_mass v * ‖f i - g_mean f v‖ ^ 2)) :=
                Finset.sum_congr rfl fun v _ => by
                  dsimp [r_mat]; rw [Finset.sum_mul, Finset.mul_sum]
                  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      rw [hgroup]
      have hrow_eq : ∑ j : Fin h, π i * A i j * x j * ‖f i - f j‖ ^ 2 =
          π i * ∑ j : Fin h, A i j * x j * ‖f i - f j‖ ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [hrow_eq]; refine mul_le_mul_of_nonneg_left ?_ (hπ i)
      rw [hEq16 f i]
      have hnonneg2 : 0 ≤ ∑ j : Fin h, A i j * x j * (1 - b_mat i j) * ‖f i - f j‖ ^ 2 :=
        Finset.sum_nonneg fun j _ => by
          have hAnn : 0 ≤ A i j := by rw [hA_def i j]; split_ifs <;> norm_num
          have hb1 : b_mat i j ≤ 1 := (hb_bounds i j).2.trans (by rw [hA_def i j]; split_ifs <;> norm_num)
          exact mul_nonneg (mul_nonneg (mul_nonneg hAnn (hx_pos j).le) (by linarith)) (sq_nonneg _)
      have hle_sum : ∑ v ∈ U i, r_mat i v * (c_mass v * ‖f i - g_mean f v‖ ^ 2) ≤
          ∑ v ∈ U i, c_mass v * (‖f i - g_mean f v‖ ^ 2 + V_var f v) :=
        Finset.sum_le_sum fun v _ => by
          have hVnn : 0 ≤ V_var f v := by
            dsimp [V_var]; split_ifs; rfl
            exact mul_nonneg (inv_nonneg.mpr (hc_bounds v).1)
              (Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hx_pos j).le (hd_nn j v)) (sq_nonneg _))
          have h1 : r_mat i v * (c_mass v * ‖f i - g_mean f v‖ ^ 2) ≤ 1 * (c_mass v * ‖f i - g_mean f v‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (hr_le1 i v) (mul_nonneg (hc_bounds v).1 (sq_nonneg _))
          nlinarith [(hc_bounds v).1]
      linarith
    have hbound2 : ∑ i : Fin h, ∑ j : Fin h, π i * A i j * x j * c_mass (wit i j) * ‖f j - g_mean f (wit i j)‖ ^ 2 ≤ 4 * Ef := by
      have hpt : ∀ i j : Fin h,
          π i * A i j * x j * c_mass (wit i j) * ‖f j - g_mean f (wit i j)‖ ^ 2 ≤
          2 * (π i * A i j * x j * ‖f i - f j‖ ^ 2) +
          2 * (π i * A i j * x j * c_mass (wit i j) * ‖f i - g_mean f (wit i j)‖ ^ 2) := fun i j => by
        have hAnn : 0 ≤ A i j := by rw [hA_def i j]; split_ifs <;> norm_num
        have htri : ‖f j - g_mean f (wit i j)‖ ^ 2 ≤
            2 * ‖f i - f j‖ ^ 2 + 2 * ‖f i - g_mean f (wit i j)‖ ^ 2 := by
          have h1 : f j - g_mean f (wit i j) = (f i - g_mean f (wit i j)) - (f i - f j) := by ring
          have h2 : ‖f j - g_mean f (wit i j)‖ ≤ ‖f i - g_mean f (wit i j)‖ + ‖f i - f j‖ := by
            rw [h1]; exact norm_sub_le _ _
          nlinarith [norm_nonneg (f j - g_mean f (wit i j)), norm_nonneg (f i - f j),
            norm_nonneg (f i - g_mean f (wit i j)), sq_nonneg (‖f i - f j‖ - ‖f i - g_mean f (wit i j)‖)]
        have hcoeff : 0 ≤ π i * A i j * x j := mul_nonneg (mul_nonneg (hπ i) hAnn) (hx_pos j).le
        have hc01 := hc_bounds (wit i j)
        have h1 := mul_le_mul_of_nonneg_left htri (mul_nonneg hcoeff hc01.1)
        have h2 : c_mass (wit i j) * (2 * (π i * A i j * x j * ‖f i - f j‖ ^ 2)) ≤
            1 * (2 * (π i * A i j * x j * ‖f i - f j‖ ^ 2)) :=
          mul_le_mul_of_nonneg_right hc01.2 (by positivity)
        linarith
      calc _ ≤ ∑ i : Fin h, ∑ j : Fin h,
            (2 * (π i * A i j * x j * ‖f i - f j‖ ^ 2) +
             2 * (π i * A i j * x j * c_mass (wit i j) * ‖f i - g_mean f (wit i j)‖ ^ 2)) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
        _ = 2 * Ef + 2 * ∑ i : Fin h, ∑ j : Fin h, π i * A i j * x j * c_mass (wit i j) * ‖f i - g_mean f (wit i j)‖ ^ 2 := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
        _ ≤ 4 * Ef := by linarith
    exact ⟨hbound1, hbound2⟩
  -- (4) Parent score identity & forced row loss (Eq. 18).
  have hscore_id : ∀ i, ∀ u ∈ T i,
      ∑ v ∈ G.outNbrs u, c_mass v = 1 - L_loss i + ∑ v ∈ G.outNbrs u \ U i, c_mass v := by
    intro i u hu
    have hU_sub : U i ⊆ G.outNbrs u := fun v hv =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_outCommon.mp ((hmax i).1 ▸ hv)) u hu⟩
    have hc_Ui : ∑ v ∈ U i, c_mass v = 1 - L_loss i := by
      have h1 : ∑ v ∈ U i, c_mass v = ∑ j : Fin h, x j * b_mat i j := by
        dsimp [c_mass, b_mat]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      have h2 : ∑ j : Fin h, x j * b_mat i j + L_loss i = (A.mulVec x) i := by
        dsimp [L_loss]; rw [← Finset.sum_add_distrib]
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hAb : A i j * b_mat i j = b_mat i j := by
          rw [hA_def i j]; split_ifs with hne
          · rw [one_mul]
          · have := hb_bounds i j; rw [hA_def i j, ite_eq_right hne] at this; linarith
        linear_combination -(x j) * hAb
      rw [congrFun hAx i] at h2; linarith
    have hsplit := Finset.sum_sdiff hU_sub (f := c_mass)
    linarith
  have hforced : ∀ β_minus : ℝ,
      (∀ w : Fin m → ℝ, IsProbLaw w → ∃ u, 0 < w u ∧ (G.adjMat.mulVec w) u ≤ β_minus) →
      ∃ u : Fin m, 0 < c_mass u ∧ ∀ i : Fin h, u ∈ T i →
        1 - (∑ j : Fin h, x j) * β_minus + ∑ v ∈ G.outNbrs u \ U i, c_mass v ≤ L_loss i := by
    intro β_minus hβ
    set s : ℝ := ∑ j : Fin h, x j
    have hs_pos : 0 < s := Finset.sum_pos (fun j _ => hx_pos j) ⟨⟨0, hh⟩, Finset.mem_univ _⟩
    let w : Fin m → ℝ := fun v => c_mass v / s
    have hw_law : IsProbLaw w :=
      ⟨fun v => div_nonneg (hc_bounds v).1 hs_pos.le,
       by dsimp [w]; rw [← Finset.sum_div, hc_sum, div_self hs_pos.ne']⟩
    obtain ⟨u, hu_pos, hu_le⟩ := hβ w hw_law
    have hcu_pos : 0 < c_mass u := by dsimp [w] at hu_pos; rwa [div_pos_iff_of_pos_right hs_pos] at hu_pos
    refine ⟨u, hcu_pos, fun i hui => ?_⟩
    have hG_eq : (G.adjMat.mulVec w) u = (∑ v ∈ G.outNbrs u, c_mass v) / s := by
      simp only [Matrix.mulVec, dotProduct]; rw [G.adjMat_mulVec_eq_sum_outNbrs]; dsimp [w]; rw [Finset.sum_div]
    rw [hG_eq, div_le_iff₀ hs_pos] at hu_le
    linarith [hscore_id i u hui]
  exact ⟨⟨hd_sum, hr_sum, hc_sym, hc_sum, hc_bounds, hb_bounds⟩, hEq16, hEq17, hscore_id, hforced⟩

/-! ### Part 3 — Exact `baseHost` Characterization & Arbitrary-Depth Integer-Interval Data (`V48` §3, `V49` §2.1) -/

/-- **Exact Optimum & Unique Minimizer on `G_0 = C_{2q+1}^{1,2}` (`V48` §3, `V49` §2.1):**
    For every `q ≥ 2`, `p = 2q + 1`, and `G₀ = baseHost q hq`:
    1. No probability law passes a strict test above `2 / p` on `G₀`.
    2. If `F` is a subdigraph of `G₀` and `w` is a probability law scoring `≥ 2 / p` on its
       positive support, then `w i = 1 / p` for ALL `i` AND `F = G₀` identically!
    3. The uniform law `w_i = 1 / p` attains `(G₀.adjMat *ᵥ w) i = 2 / p` everywhere. -/
theorem baseHost_exact_optimum_and_unique_minimizer {q : ℕ} (hq : 2 ≤ q) :
    let p₀ : ℕ := 2 * q + 1
    let G₀ := baseHost q hq
    (∀ w : Fin p₀ → ℝ, ¬PassesStrictTest G₀.adjMat (2 / (p₀ : ℝ)) w) ∧
    (∀ (F : OrientedDigraph p₀), (∀ u v, F.adj u v = true → G₀.adj u v = true) →
      ∀ w : Fin p₀ → ℝ, IsProbLaw w →
        (∀ i : Fin p₀, 0 < w i → 2 / (p₀ : ℝ) ≤ (F.adjMat.mulVec w) i) →
        (∀ i : Fin p₀, w i = 1 / (p₀ : ℝ)) ∧ (∀ u v : Fin p₀, F.adj u v = G₀.adj u v)) ∧
    (∀ i : Fin p₀, (G₀.adjMat.mulVec (fun _ => 1 / (p₀ : ℝ))) i = 2 / (p₀ : ℝ)) := by
  intro p₀ G₀
  have hp₀_pos : (0 : ℝ) < (p₀ : ℝ) := by dsimp [p₀]; positivity
  have hstep1_adj : ∀ i : Fin p₀, G₀.adj i ⟨(i.val + 1) % p₀, Nat.mod_lt _ (by omega)⟩ = true := by
    intro i; unfold G₀ baseHost; rw [decide_eq_true_iff]; left
    have hi : i.val < 2 * q + 1 := i.isLt
    change ((i.val + 1) % (2 * q + 1) + (2 * q + 1) - i.val) % (2 * q + 1) = 1
    by_cases h : i.val + 1 < 2 * q + 1
    · rw [Nat.mod_eq_of_lt h, show i.val + 1 + (2 * q + 1) - i.val = 1 + (2 * q + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have heq : i.val = 2 * q := by omega
      rw [heq, Nat.mod_self, zero_add, show 2 * q + 1 - 2 * q = 1 by omega,
        Nat.mod_eq_of_lt (by omega)]
  have hstep2_adj : ∀ i : Fin p₀, G₀.adj i ⟨(i.val + 2) % p₀, Nat.mod_lt _ (by omega)⟩ = true := by
    intro i; unfold G₀ baseHost; rw [decide_eq_true_iff]; right
    have hi : i.val < 2 * q + 1 := i.isLt
    change ((i.val + 2) % (2 * q + 1) + (2 * q + 1) - i.val) % (2 * q + 1) = 2
    by_cases h : i.val + 2 < 2 * q + 1
    · rw [Nat.mod_eq_of_lt h, show i.val + 2 + (2 * q + 1) - i.val = 2 + (2 * q + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [show i.val + 2 = (i.val + 2 - (2 * q + 1)) + (2 * q + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (show i.val + 2 - (2 * q + 1) < 2 * q + 1 by omega),
        show i.val + 2 - (2 * q + 1) + (2 * q + 1) - i.val = 2 by omega,
        Nat.mod_eq_of_lt (show 2 < 2 * q + 1 by omega)]
  let nxt1 (i : Fin p₀) : Fin p₀ := ⟨(i.val + 1) % p₀, Nat.mod_lt _ (by omega)⟩
  let nxt2 (i : Fin p₀) : Fin p₀ := ⟨(i.val + 2) % p₀, Nat.mod_lt _ (by omega)⟩
  have hne12 : ∀ i : Fin p₀, nxt1 i ≠ nxt2 i := fun i heq => by
    have hv := congrArg Fin.val heq; dsimp [nxt1, nxt2] at hv
    have hc := i.isLt
    by_cases h1 : i.val + 1 < p₀
    · rw [Nat.mod_eq_of_lt h1] at hv
      by_cases h2 : i.val + 2 < p₀
      · rw [Nat.mod_eq_of_lt h2] at hv; omega
      · rw [show i.val + 2 = p₀ by omega, Nat.mod_self] at hv; omega
    · rw [show i.val + 1 = p₀ by omega, Nat.mod_self,
        show i.val + 2 = 1 + p₀ by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hout_eq : ∀ i : Fin p₀, G₀.outNbrs i = {nxt1 i, nxt2 i} := fun i => by
    ext j
    simp only [OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    have hi : i.val < 2 * q + 1 := i.isLt; have hj : j.val < 2 * q + 1 := j.isLt
    constructor
    · intro ha; unfold G₀ baseHost at ha; rw [decide_eq_true_iff] at ha
      rcases ha with h1 | h2
      · left; apply Fin.ext; dsimp only [nxt1, p₀]
        by_cases hle : i.val ≤ j.val
        · rw [show j.val + (2 * q + 1) - i.val = (j.val - i.val) + (2 * q + 1) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1
          rw [show j.val = i.val + 1 by omega, Nat.mod_eq_of_lt (by omega)]
        · rw [Nat.mod_eq_of_lt (by omega)] at h1
          have : i.val = 2 * q ∧ j.val = 0 := by omega
          rw [this.1, this.2, Nat.mod_self]
      · right; apply Fin.ext; dsimp only [nxt2, p₀]
        by_cases hle : i.val ≤ j.val
        · rw [show j.val + (2 * q + 1) - i.val = (j.val - i.val) + (2 * q + 1) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h2
          rw [show j.val = i.val + 2 by omega, Nat.mod_eq_of_lt (by omega)]
        · rw [Nat.mod_eq_of_lt (by omega)] at h2
          have heq : i.val + 2 = j.val + (2 * q + 1) := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    · rintro (rfl | rfl); exact hstep1_adj i; exact hstep2_adj i
  -- Shared farthest-successor cycle engine for ANY probability law `w` with no zero-score supported site.
  have hcycle : ∀ (w : Fin p₀ → ℝ), IsProbLaw w →
      (∀ i : Fin p₀, 0 < w i → 0 < (G₀.adjMat.mulVec w) i) →
      ∃ (r0 h : ℕ) (c : ℕ → Fin p₀),
        1 ≤ r0 ∧ r0 ≤ p₀ ∧ 1 ≤ h ∧ p₀ * h ≤ 2 * r0 ∧
        (∀ t : ℕ, 0 < w (c t)) ∧
        (∀ t₁ t₂ : Fin r0, c t₁.val = c t₂.val → t₁ = t₂) ∧
        (∑ t ∈ Finset.range r0, (G₀.adjMat.mulVec w) (c t)) ≤ (h : ℝ) := by
    intro w hw hpos_score
    let supp : Finset (Fin p₀) := Finset.univ.filter fun i => 0 < w i
    have hsupp_ne : supp.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have : ∑ i, w i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (not_lt.mp fun hp => by
        have hm : i ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
        rw [hemp] at hm; exact Finset.notMem_empty _ hm) (hw.1 i)
      linarith [hw.2]
    let f (i : Fin p₀) : Fin p₀ := if 0 < w (nxt2 i) then nxt2 i else nxt1 i
    let δ (i : Fin p₀) : ℕ := if 0 < w (nxt2 i) then 2 else 1
    have hf_supp : ∀ i ∈ supp, f i ∈ supp := fun i hi => by
      dsimp [f]; by_cases h2 : 0 < w (nxt2 i)
      · rw [ite_eq_left h2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
      · rw [ite_eq_right h2]
        have hsc := hpos_score i (Finset.mem_filter.mp hi).2
        simp only [Matrix.mulVec, dotProduct] at hsc
        rw [G₀.adjMat_mulVec_eq_sum_outNbrs, hout_eq i, Finset.sum_pair (hne12 i)] at hsc
        have hw2 : w (nxt2 i) = 0 := le_antisymm (not_lt.mp h2) (hw.1 _)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
    have hf_val : ∀ i : Fin p₀, (f i).val = (i.val + δ i) % p₀ := fun i => by
      dsimp [f, δ, nxt1, nxt2]; split_ifs <;> rfl
    obtain ⟨s0, hs0⟩ := hsupp_ne
    have hiter_supp : ∀ k : ℕ, f^[k] s0 ∈ supp := fun k => by
      induction k with
      | zero => exact hs0
      | succ k ih => rw [Function.iterate_succ_apply']; exact hf_supp _ ih
    have hcoll : ∃ a b : ℕ, a < b ∧ f^[a] s0 = f^[b] s0 := by
      by_contra hno; push Not at hno
      have hinj : Function.Injective (fun k : Fin (p₀ + 1) => f^[k.val] s0) := fun a b hab => by
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact hno a.val b.val hlt hab
        · exact hno b.val a.val hgt hab.symm
      have hcard := Fintype.card_le_of_injective _ hinj; simp at hcard
    have hex_d : ∃ d : ℕ, 1 ≤ d ∧ ∃ a : ℕ, f^[a + d] s0 = f^[a] s0 := by
      obtain ⟨a, b, hab, heq⟩ := hcoll
      exact ⟨b - a, by omega, a, by rw [show a + (b - a) = b by omega]; exact heq.symm⟩
    let r0 : ℕ := Nat.find hex_d
    obtain ⟨hr0_pos, a0, ha0⟩ := Nat.find_spec hex_d
    let c (t : ℕ) : Fin p₀ := f^[a0 + t] s0
    have hc_supp : ∀ t : ℕ, 0 < w (c t) := fun t => (Finset.mem_filter.mp (hiter_supp (a0 + t))).2
    have hc_step : ∀ t : ℕ, c (t + 1) = f (c t) := fun t => by
      dsimp [c]; rw [show a0 + (t + 1) = (a0 + t) + 1 by omega, Function.iterate_succ_apply']
    have hc_per : c r0 = c 0 := by simpa [c] using ha0
    have hc_inj : ∀ t₁ t₂ : Fin r0, c t₁.val = c t₂.val → t₁ = t₂ := fun t₁ t₂ heq => by
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact Nat.find_min hex_d (show t₂.val - t₁.val < r0 by omega)
          ⟨by omega, a0 + t₁.val, by rw [show a0 + t₁.val + (t₂.val - t₁.val) = a0 + t₂.val by omega]; exact heq.symm⟩
      · exact Nat.find_min hex_d (show t₁.val - t₂.val < r0 by omega)
          ⟨by omega, a0 + t₂.val, by rw [show a0 + t₂.val + (t₁.val - t₂.val) = a0 + t₁.val by omega]; exact heq⟩
    have hr0_le : r0 ≤ p₀ := by
      have := Fintype.card_le_of_injective (fun t : Fin r0 => c t.val) hc_inj
      simpa using this
    let S : ℕ := ∑ t ∈ Finset.range r0, δ (c t)
    have hc_mod : ∀ k : ℕ, (c k).val = ((c 0).val + ∑ t ∈ Finset.range k, δ (c t)) % p₀ := fun k => by
      induction k with
      | zero => simp [Nat.mod_eq_of_lt (c 0).isLt]
      | succ k ih =>
          rw [hc_step k, hf_val, ih, Finset.sum_range_succ, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
    have hS_dvd : p₀ ∣ S := by
      have hmod := hc_mod r0; rw [hc_per] at hmod
      have h0 := (c 0).isLt
      have heqm : ((c 0).val + S) % p₀ = (c 0).val % p₀ := by rw [← hmod, Nat.mod_eq_of_lt h0]
      have h1 : S % p₀ = 0 := by
        have := Nat.add_mod (c 0).val S p₀
        rw [heqm, Nat.mod_eq_of_lt h0] at this
        have hm := Nat.mod_lt S (by omega : 0 < p₀)
        by_cases hlt : (c 0).val + S % p₀ < p₀
        · rw [Nat.mod_eq_of_lt hlt] at this; omega
        · rw [show (c 0).val + S % p₀ = ((c 0).val + S % p₀ - p₀) + p₀ by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at this; omega
      exact Nat.dvd_of_mod_eq_zero h1
    obtain ⟨h, hS_eq⟩ := hS_dvd
    have hh_pos : 1 ≤ h := by
      have hS_pos : 1 ≤ S := le_trans (by dsimp [δ]; split_ifs <;> omega : 1 ≤ δ (c 0))
        (Finset.single_le_sum (f := fun t => δ (c t)) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hr0_pos))
      by_contra h0; have : h = 0 := by omega
      rw [this, mul_zero] at hS_eq; omega
    have hS_le : p₀ * h ≤ 2 * r0 := by
      rw [← hS_eq]
      calc ∑ t ∈ Finset.range r0, δ (c t) ≤ ∑ _t ∈ Finset.range r0, 2 :=
            Finset.sum_le_sum fun t _ => by dsimp [δ]; split_ifs <;> omega
        _ = 2 * r0 := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
    have harc_sum : ∑ t ∈ Finset.range r0, (G₀.adjMat.mulVec w) (c t) ≤ (h : ℝ) := by
      have hstep_arc : ∀ t : ℕ, (G₀.adjMat.mulVec w) (c t) ≤
          ∑ d ∈ Finset.range (δ (c t)), w ⟨((c t).val + 1 + d) % p₀, Nat.mod_lt _ (by omega)⟩ := fun t => by
        simp only [Matrix.mulVec, dotProduct]
        rw [G₀.adjMat_mulVec_eq_sum_outNbrs, hout_eq (c t), Finset.sum_pair (hne12 (c t))]
        dsimp [δ]; by_cases h2 : 0 < w (nxt2 (c t))
        · rw [ite_eq_left h2, Finset.sum_range_succ, Finset.sum_range_one]
        · rw [ite_eq_right h2, Finset.sum_range_one]
          have hw2 : w (nxt2 (c t)) = 0 := le_antisymm (not_lt.mp h2) (hw.1 _)
          simp [nxt1, hw2]
      have hwalk_sum : ∀ k : ℕ,
          ∑ t ∈ Finset.range k, ∑ d ∈ Finset.range (δ (c t)), w ⟨((c t).val + 1 + d) % p₀, Nat.mod_lt _ (by omega)⟩ =
          ∑ m ∈ Finset.range (∑ t ∈ Finset.range k, δ (c t)), w ⟨((c 0).val + 1 + m) % p₀, Nat.mod_lt _ (by omega)⟩ := fun k => by
        induction k with
        | zero => simp
        | succ k ih =>
            rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_add, ih]
            congr 1; refine Finset.sum_congr rfl fun d _ => ?_
            congr 1; apply Fin.ext; dsimp only
            rw [hc_mod k, show ((c 0).val + ∑ t ∈ Finset.range k, δ (c t)) % p₀ + 1 + d =
              ((c 0).val + ∑ t ∈ Finset.range k, δ (c t)) % p₀ + (1 + d) by omega,
              Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; ring
      have hfull_eq : ∀ m : ℕ, ∑ k ∈ Finset.range (p₀ * m),
          w ⟨((c 0).val + 1 + k) % p₀, Nat.mod_lt _ (by omega)⟩ = (m : ℝ) := fun m => by
        induction m with
        | zero => simp
        | succ m ih =>
            rw [Nat.mul_succ, Finset.sum_range_add, ih]
            have hblock : ∑ k ∈ Finset.range p₀,
                w ⟨((c 0).val + 1 + (p₀ * m + k)) % p₀, Nat.mod_lt _ (by omega)⟩ = 1 := by
              rw [← hw.2]
              refine Finset.sum_bij
                (fun k _ => (⟨((c 0).val + 1 + (p₀ * m + k)) % p₀, Nat.mod_lt _ (by omega)⟩ : Fin p₀))
                (fun _ _ => Finset.mem_univ _)
                (fun m1 hm1 m2 hm2 heq => by
                  have h1 := Finset.mem_range.mp hm1; have h2 := Finset.mem_range.mp hm2
                  have hv := congrArg Fin.val heq; dsimp at hv
                  have hs : ∀ x, ((c 0).val + 1 + (p₀ * m + x)) % p₀ = ((c 0).val + 1 + x) % p₀ := fun x => by
                    rw [show (c 0).val + 1 + (p₀ * m + x) = ((c 0).val + 1 + x) + p₀ * m by ring,
                      Nat.add_mul_mod_self_left]
                  rw [hs, hs] at hv
                  have hmZ : ((((c 0).val + 1 + m1 : ℕ) : ℤ)) % (p₀ : ℤ) =
                      ((((c 0).val + 1 + m2 : ℕ) : ℤ)) % (p₀ : ℤ) := by exact_mod_cast hv
                  have hsub := Int.ModEq.add_left (-((c 0).val + 1 : ℤ)) hmZ
                  have hmodZ : (m1 : ℤ) % (p₀ : ℤ) = (m2 : ℤ) % (p₀ : ℤ) := by
                    simpa [Int.ModEq, add_assoc] using hsub
                  have hmod : m1 % p₀ = m2 % p₀ := by exact_mod_cast hmodZ
                  rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod)
                (fun j _ => by
                  let k : ℕ := (j.val + p₀ - ((c 0).val + 1) % p₀) % p₀
                  refine ⟨k, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), Fin.ext ?_⟩
                  dsimp [k]
                  rw [show (c 0).val + 1 + (p₀ * m + (j.val + p₀ - ((c 0).val + 1) % p₀) % p₀) =
                    ((c 0).val + 1 + (j.val + p₀ - ((c 0).val + 1) % p₀) % p₀) + p₀ * m by ring,
                    Nat.add_mul_mod_self_left, Nat.add_mod_mod]
                  have hlt := Nat.mod_lt ((c 0).val + 1) (by omega : 0 < p₀)
                  have hdiv := Nat.div_add_mod ((c 0).val + 1) p₀
                  have hj := j.isLt
                  have hmul : p₀ * (((c 0).val + 1) / p₀ + 1) = p₀ * (((c 0).val + 1) / p₀) + p₀ := by ring
                  rw [show (c 0).val + 1 + (j.val + p₀ - ((c 0).val + 1) % p₀) =
                    j.val + p₀ * (((c 0).val + 1) / p₀ + 1) by omega,
                    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj])
                (fun _ _ => rfl)
            rw [hblock]; push_cast; ring
      calc ∑ t ∈ Finset.range r0, (G₀.adjMat.mulVec w) (c t)
          ≤ ∑ t ∈ Finset.range r0, ∑ d ∈ Finset.range (δ (c t)),
              w ⟨((c t).val + 1 + d) % p₀, Nat.mod_lt _ (by omega)⟩ := Finset.sum_le_sum fun t _ => hstep_arc t
        _ = ∑ m ∈ Finset.range S, w ⟨((c 0).val + 1 + m) % p₀, Nat.mod_lt _ (by omega)⟩ := hwalk_sum r0
        _ = (h : ℝ) := by rw [hS_eq]; exact hfull_eq h
    exact ⟨r0, h, c, hr0_pos, hr0_le, hh_pos, hS_le, hc_supp, hc_inj, harc_sum⟩
  refine ⟨?_, ?_, ?_⟩
  · -- (1) No strict test above `2 / p₀`.
    intro w ⟨hw_law, hw_gt⟩
    obtain ⟨r0, h, c, hr0_pos, _, _, hS_le, hc_supp, _, harc_sum⟩ :=
      hcycle w hw_law fun i hi => lt_trans (by positivity) (hw_gt i hi)
    have hgt : (r0 : ℝ) * (2 / (p₀ : ℝ)) < ∑ t ∈ Finset.range r0, (G₀.adjMat.mulVec w) (c t) := by
      calc (r0 : ℝ) * (2 / (p₀ : ℝ)) = ∑ _t ∈ Finset.range r0, (2 / (p₀ : ℝ)) := by simp
        _ < ∑ t ∈ Finset.range r0, (G₀.adjMat.mulVec w) (c t) :=
            Finset.sum_lt_sum (fun t _ => (hw_gt (c t) (hc_supp t)).le)
              ⟨0, Finset.mem_range.mpr hr0_pos, hw_gt (c 0) (hc_supp 0)⟩
    have hleR : (p₀ : ℝ) * (h : ℝ) ≤ 2 * (r0 : ℝ) := by exact_mod_cast hS_le
    have : (h : ℝ) ≤ (r0 : ℝ) * (2 / (p₀ : ℝ)) := by rw [← mul_div_assoc, le_div_iff₀ hp₀_pos]; linarith
    linarith
  · -- (2) Weak `≥ 2 / p₀` test forces uniform `w = 1/p₀` AND `F = G₀`!
    intro F hFsub w hw_law hFge
    have hG_ge : ∀ i : Fin p₀, (F.adjMat.mulVec w) i ≤ (G₀.adjMat.mulVec w) i := fun i => by
      show ∑ j : Fin p₀, F.adjMat i j * w j ≤ ∑ j : Fin p₀, G₀.adjMat i j * w j
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (by
        dsimp [OrientedDigraph.adjMat]; split_ifs with h1 h2
        · rfl
        · exact absurd (hFsub i j h1) h2
        · norm_num
        · rfl) (hw_law.1 j)
    obtain ⟨r0, h, c, hr0_pos, hr0_le, hh_pos, hS_le, hc_supp, hc_inj, harc_sum⟩ :=
      hcycle w hw_law fun i hi => lt_of_lt_of_le (by positivity) ((hFge i hi).trans (hG_ge i))
    have hge_sum : (r0 : ℝ) * (2 / (p₀ : ℝ)) ≤ ∑ t ∈ Finset.range r0, (G₀.adjMat.mulVec w) (c t) := by
      calc (r0 : ℝ) * (2 / (p₀ : ℝ)) = ∑ _t ∈ Finset.range r0, (2 / (p₀ : ℝ)) := by simp
        _ ≤ ∑ t ∈ Finset.range r0, (G₀.adjMat.mulVec w) (c t) :=
            Finset.sum_le_sum fun t _ => (hFge (c t) (hc_supp t)).trans (hG_ge (c t))
    have hleR : (p₀ : ℝ) * (h : ℝ) ≤ 2 * (r0 : ℝ) := by exact_mod_cast hS_le
    have h2r_le : 2 * (r0 : ℝ) ≤ (p₀ : ℝ) * (h : ℝ) := by
      have : (r0 : ℝ) * (2 / (p₀ : ℝ)) ≤ (h : ℝ) := hge_sum.trans harc_sum
      rw [← mul_div_assoc, div_le_iff₀ hp₀_pos] at this; linarith
    have heq_nat : p₀ * h = 2 * r0 := by exact_mod_cast le_antisymm hleR h2r_le
    -- Since `p₀ = 2q + 1` is odd and `r0 ≤ p₀`, `p₀ ∣ 2 * r0` forces `r0 = p₀`!
    have hr0_eq : r0 = p₀ := by
      have hdvd : p₀ ∣ 2 * r0 := ⟨h, heq_nat.symm⟩
      have hcop : Nat.Coprime p₀ 2 := by
        dsimp [p₀]; rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega
      have hdvd_r : p₀ ∣ r0 := hcop.dvd_of_dvd_mul_left hdvd
      exact le_antisymm hr0_le (Nat.le_of_dvd (by omega) hdvd_r)
    -- Hence `c` hits EVERY vertex of `Fin p₀`, so `w i > 0` for ALL `i`!
    have hbij : Function.Bijective (fun t : Fin r0 => c t.val) :=
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨hc_inj, by simp [hr0_eq]⟩
    have hw_all_pos : ∀ i : Fin p₀, 0 < w i := fun i => by
      obtain ⟨t, ht⟩ := hbij.2 i; rw [← ht]; exact hc_supp t.val
    -- Total score on `G₀` equals `2`, matching the lower bound `p₀ * (2 / p₀) = 2`!
    have hsum_G : ∑ i : Fin p₀, (G₀.adjMat.mulVec w) i = 2 := by
      have hpt : ∀ i : Fin p₀, (G₀.adjMat.mulVec w) i = w (nxt1 i) + w (nxt2 i) := fun i => by
        simp only [Matrix.mulVec, dotProduct]
        rw [G₀.adjMat_mulVec_eq_sum_outNbrs, hout_eq i, Finset.sum_pair (hne12 i)]
      simp_rw [hpt, Finset.sum_add_distrib]
      have hbij1 : Function.Bijective nxt1 := by
        refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b hab => Fin.ext ?_, rfl⟩
        have hv := congrArg Fin.val hab; dsimp [nxt1] at hv
        have ha := a.isLt; have hb := b.isLt
        by_cases h1 : a.val + 1 < p₀ <;> by_cases h2 : b.val + 1 < p₀
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
        · rw [Nat.mod_eq_of_lt h1, show b.val + 1 = p₀ by omega, Nat.mod_self] at hv; omega
        · rw [Nat.mod_eq_of_lt h2, show a.val + 1 = p₀ by omega, Nat.mod_self] at hv; omega
        · omega
      have hbij2 : Function.Bijective nxt2 := by
        refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b hab => Fin.ext ?_, rfl⟩
        have hv := congrArg Fin.val hab; dsimp [nxt2] at hv
        have hmZ : (((a.val + 2 : ℕ) : ℤ)) % (p₀ : ℤ) = (((b.val + 2 : ℕ) : ℤ)) % (p₀ : ℤ) := by exact_mod_cast hv
        have hsub := Int.ModEq.add_right (-2 : ℤ) hmZ
        have hmodZ : (a.val : ℤ) % (p₀ : ℤ) = (b.val : ℤ) % (p₀ : ℤ) := by
          simpa [Int.ModEq, add_assoc] using hsub
        have hmod : a.val % p₀ = b.val % p₀ := by exact_mod_cast hmodZ
        rwa [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at hmod
      rw [Fintype.sum_bijective nxt1 hbij1 _ _ (fun _ => rfl),
        Fintype.sum_bijective nxt2 hbij2 _ _ (fun _ => rfl), hw_law.2]; ring
    have hscore_eq : ∀ i : Fin p₀, (F.adjMat.mulVec w) i = 2 / (p₀ : ℝ) ∧
        (G₀.adjMat.mulVec w) i = 2 / (p₀ : ℝ) := by
      have hsum_F_ge : 2 ≤ ∑ i : Fin p₀, (F.adjMat.mulVec w) i := by
        calc 2 = ∑ _i : Fin p₀, (2 / (p₀ : ℝ)) := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hp₀_pos.ne']
          _ ≤ ∑ i : Fin p₀, (F.adjMat.mulVec w) i := Finset.sum_le_sum fun i _ => hFge i (hw_all_pos i)
      have hsum_FG : ∑ i : Fin p₀, ((G₀.adjMat.mulVec w) i - (F.adjMat.mulVec w) i) = 0 := by
        rw [Finset.sum_sub_distrib, hsum_G]
        have : ∑ i : Fin p₀, (F.adjMat.mulVec w) i ≤ 2 := by
          rw [← hsum_G]; exact Finset.sum_le_sum fun i _ => hG_ge i
        linarith
      have hsum_G2 : ∑ i : Fin p₀, ((G₀.adjMat.mulVec w) i - 2 / (p₀ : ℝ)) = 0 := by
        rw [Finset.sum_sub_distrib, hsum_G, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        field_simp [hp₀_pos.ne']; ring
      intro i
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => by linarith [hG_ge k]).mp hsum_FG i (Finset.mem_univ i)
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => by
        linarith [hFge k (hw_all_pos k), hG_ge k]).mp hsum_G2 i (Finset.mem_univ i)
      exact ⟨by linarith, by linarith⟩
    -- Period 2 on odd `p₀` forces `w i = 1 / p₀` identically!
    have hper2 : ∀ i : Fin p₀, w (nxt2 (nxt1 i)) = w (nxt1 i) := fun i => by
      have h1 := (hscore_eq i).2
      have h2 := (hscore_eq (nxt1 i)).2
      simp only [Matrix.mulVec, dotProduct] at h1 h2
      rw [G₀.adjMat_mulVec_eq_sum_outNbrs, hout_eq i, Finset.sum_pair (hne12 i)] at h1
      rw [G₀.adjMat_mulVec_eq_sum_outNbrs, hout_eq (nxt1 i), Finset.sum_pair (hne12 (nxt1 i))] at h2
      have h11 : nxt1 (nxt1 i) = nxt2 i := Fin.ext (by
        dsimp [nxt1, nxt2]; rw [Nat.mod_add_mod, add_assoc])
      rw [h11] at h2; linarith
    have hw_step2 : ∀ i : Fin p₀, w (nxt2 i) = w i := fun i => by
      let prev : Fin p₀ := ⟨(i.val + p₀ - 1) % p₀, Nat.mod_lt _ (by omega)⟩
      have hprev : nxt1 prev = i := Fin.ext (by
        dsimp [nxt1, prev]; rw [Nat.mod_add_mod]
        have hi := i.isLt
        rw [show i.val + p₀ - 1 + 1 = i.val + p₀ by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi])
      simpa [hprev] using hper2 prev
    have hw_step2k : ∀ (k : ℕ) (i : Fin p₀),
        w ⟨(i.val + 2 * k) % p₀, Nat.mod_lt _ (by omega)⟩ = w i := fun k => by
      induction k with
      | zero => intro i; simp [Nat.mod_eq_of_lt i.isLt]
      | succ k ih =>
          intro i
          have h1 := hw_step2 ⟨(i.val + 2 * k) % p₀, Nat.mod_lt _ (by omega)⟩
          have h2 : nxt2 ⟨(i.val + 2 * k) % p₀, Nat.mod_lt _ (by omega)⟩ =
              ⟨(i.val + 2 * (k + 1)) % p₀, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by
            dsimp [nxt2]; rw [Nat.mod_add_mod, show i.val + 2 * k + 2 = i.val + 2 * (k + 1) by ring])
          rw [h2] at h1; exact h1.trans (ih i)
    have hw_const : ∀ i : Fin p₀, w i = w ⟨0, by omega⟩ := fun i => by
      -- Since `2 * (q + 1) ≡ 1 (mod 2q + 1)`, `w(i) = w(0 + 2 * ((q + 1) * i)) = w(0)`!
      have h := hw_step2k ((q + 1) * i.val) ⟨0, by omega⟩
      have hmod : (0 + 2 * ((q + 1) * i.val)) % p₀ = i.val := by
        rw [zero_add, show 2 * ((q + 1) * i.val) = i.val + p₀ * i.val by dsimp [p₀]; ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
      have hfin : (⟨(0 + 2 * ((q + 1) * i.val)) % p₀, Nat.mod_lt _ (by omega)⟩ : Fin p₀) = i := Fin.ext hmod
      rwa [hfin] at h
    have hw_unif : ∀ i : Fin p₀, w i = 1 / (p₀ : ℝ) := fun i => by
      have hsum := hw_law.2
      have hsum2 : ∑ k : Fin p₀, w k = (p₀ : ℝ) * w ⟨0, by omega⟩ := by
        simp_rw [hw_const]; simp
      rw [hw_const i]; rw [hsum2] at hsum; field_simp [hp₀_pos.ne']; linarith
    -- Every arc of `G₀` must be present in `F` (else row `u` drops by `w v > 0`)!
    have hF_eq : ∀ u v : Fin p₀, F.adj u v = G₀.adj u v := fun u v => by
      cases hG : G₀.adj u v
      · cases hF : F.adj u v
        · rfl
        · rw [hFsub u v hF] at hG; cases hG
      · cases hF : F.adj u v
        · exfalso
          have hlt : (F.adjMat.mulVec w) u < (G₀.adjMat.mulVec w) u := by
            show ∑ j : Fin p₀, F.adjMat u j * w j < ∑ j : Fin p₀, G₀.adjMat u j * w j
            exact Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_right (by
                dsimp [OrientedDigraph.adjMat]; split_ifs with h1 h2
                · rfl
                · exact absurd (hFsub u j h1) h2
                · norm_num
                · rfl) (hw_law.1 j))
              ⟨v, Finset.mem_univ _, by
                dsimp [OrientedDigraph.adjMat]; rw [hF, hG]; simp [hw_all_pos v]⟩
          linarith [(hscore_eq u).1, (hscore_eq u).2]
        · rfl
    exact ⟨hw_unif, hF_eq⟩
  · -- (3) Attainment by uniform law.
    intro i
    simp only [Matrix.mulVec, dotProduct]
    rw [G₀.adjMat_mulVec_eq_sum_outNbrs, hout_eq i, Finset.sum_pair (hne12 i)]; ring

/-- **Single-Interval Graph Theorem (`V48` §3, `V49` §2.1):**
    If every vertex `v` of `F` carries an integer interval `[a v, b v]` (`a v ≤ b v`) such that
    every arc `u → v` has a `p`-multiple translate fitting in `W([a v, b v]) = [a v - 2, b v - 1]`
    (`p = 2q + 1, q ≥ 2`), then:
    1. No probability law passes a strict `> 2 / p` test on `F`.
    2. If `n ≤ p` and `w` passes a weak `≥ 2 / p` test on `F`, then `n = p`, `F ≅ baseHost q hq`,
       and `w i = 1 / p` for all `i`. -/
private theorem singleInterval_no_strict_test_and_min_order {q : ℕ} (hq : 2 ≤ q) :
    ∀ (n : ℕ) (F : OrientedDigraph n) (a b : Fin n → ℤ),
      (∀ v, a v ≤ b v) →
      (∀ u v, F.adj u v = true →
        ∃ k : ℤ, a v - 2 ≤ a u + k * ((2 * q + 1 : ℕ) : ℤ) ∧
          b u + k * ((2 * q + 1 : ℕ) : ℤ) ≤ b v - 1) →
      ∀ (w : Fin n → ℝ), IsProbLaw w →
        ((∀ i, 0 < w i → 2 / ((2 * q + 1 : ℕ) : ℝ) < (F.adjMat.mulVec w) i) → False) ∧
        (n ≤ 2 * q + 1 → (∀ i, 0 < w i → 2 / ((2 * q + 1 : ℕ) : ℝ) ≤ (F.adjMat.mulVec w) i) →
          n = 2 * q + 1 ∧
          (∃ e : Fin n ≃ Fin (2 * q + 1), ∀ u v, F.adj u v = (baseHost q hq).adj (e u) (e v)) ∧
          (∀ i, w i = 1 / ((2 * q + 1 : ℕ) : ℝ))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro F a b hab hedge w hw
    set p₀ : ℕ := 2 * q + 1
    have hp₀_ge5 : 5 ≤ p₀ := by dsimp [p₀]; omega
    -- Helper: unified contradiction whenever a strict test or `n ≤ p₀` weak test reduces to `m < n`.
    have hdrop : ∀ (strict : Bool), (strict = false → n ≤ p₀) →
        (∀ i, 0 < w i → if strict then 2 / (p₀ : ℝ) < (F.adjMat.mulVec w) i
          else 2 / (p₀ : ℝ) ≤ (F.adjMat.mulVec w) i) →
        (∀ (m : ℕ), m < n → ∀ (F' : OrientedDigraph m) (a' b' : Fin m → ℤ),
          (∀ v, a' v ≤ b' v) →
          (∀ u v, F'.adj u v = true → ∃ k : ℤ, a' v - 2 ≤ a' u + k * (p₀ : ℤ) ∧ b' u + k * (p₀ : ℤ) ≤ b' v - 1) →
          ∀ (w' : Fin m → ℝ), IsProbLaw w' →
          (∀ i, 0 < w' i → if strict then 2 / (p₀ : ℝ) < (F'.adjMat.mulVec w') i
            else 2 / (p₀ : ℝ) ≤ (F'.adjMat.mulVec w') i) → False) := by
      intro strict hle _ m hm F' a' b' hab' hedge' w' hw' htest'
      have hih := ih m hm F' a' b' hab' hedge' w' hw'
      cases strict
      · simp only [Bool.false_eq_true, ↓reduceIte] at htest'
        have hn_le : n ≤ p₀ := hle rfl
        have hm_le : m ≤ p₀ := by omega
        have h1 := (hih.2 hm_le htest').1; change m = p₀ at h1; omega
      · simp only [↓reduceIte] at htest'
        exact hih.1 htest'
    -- Unified core lemma handling both `strict = true` and `strict = false ∧ n ≤ p₀`!
    have hcore : ∀ (strict : Bool), (strict = false → n ≤ p₀) →
        (∀ i, 0 < w i → if strict then 2 / (p₀ : ℝ) < (F.adjMat.mulVec w) i
          else 2 / (p₀ : ℝ) ≤ (F.adjMat.mulVec w) i) →
        (strict = true → False) ∧
        (strict = false → n = p₀ ∧
          (∃ e : Fin n ≃ Fin p₀, ∀ u v, F.adj u v = (baseHost q hq).adj (e u) (e v)) ∧
          (∀ i, w i = 1 / (p₀ : ℝ))) := by
      intro strict hle htest
      -- First restrict to positive support (`∀ i, 0 < w i`); any zero-weight vertex drops order to `n - 1`.
      by_cases hall_pos : ∀ i : Fin n, 0 < w i
      swap
      · exfalso
        push Not at hall_pos
        obtain ⟨u0, hu0⟩ := hall_pos
        have hw0_u0 : w u0 = 0 := le_antisymm hu0 (hw.1 u0)
        let S : Finset (Fin n) := Finset.univ.erase u0
        have hS_card : S.card = n - 1 := by
          dsimp [S]; rw [Finset.card_erase_of_mem (Finset.mem_univ u0), Finset.card_fin]
        have hn_pos : 1 ≤ n := by have := u0.isLt; omega
        let eS : Fin S.card ≃ S := S.equivFin.symm
        let emb (i : Fin S.card) : Fin n := (eS i).1
        let F' : OrientedDigraph S.card := inducedDigraph F emb
        let w' : Fin S.card → ℝ := fun i => w (emb i)
        have hw' : IsProbLaw w' :=
          ⟨fun i => hw.1 (emb i), by
            have h1 : ∑ i : Fin S.card, w (emb i) = ∑ x ∈ S, w x := by
              rw [Equiv.sum_comp eS (fun x : S => w x.1), Finset.sum_coe_sort S w]
            rw [h1]
            have h2 := Finset.add_sum_erase Finset.univ w (Finset.mem_univ u0)
            dsimp [S]; linarith [hw.2, hw0_u0]⟩
        have hscore_eq : ∀ i : Fin S.card, (F'.adjMat.mulVec w') i = (F.adjMat.mulVec w) (emb i) := fun i => by
          have h1 : ∑ j : Fin S.card, F'.adjMat i j * w' j = ∑ x ∈ S, F.adjMat (emb i) x * w x := by
            change ∑ j : Fin S.card, F.adjMat (emb i) (emb j) * w (emb j) = _
            rw [Equiv.sum_comp eS (fun x : S => F.adjMat (emb i) x.1 * w x.1),
              Finset.sum_coe_sort S (fun x => F.adjMat (emb i) x * w x)]
          have h2 := Finset.add_sum_erase Finset.univ (fun x => F.adjMat (emb i) x * w x) (Finset.mem_univ u0)
          rw [hw0_u0, mul_zero, zero_add] at h2
          change ∑ j : Fin S.card, F'.adjMat i j * w' j = ∑ x : Fin n, F.adjMat (emb i) x * w x
          rw [h1, h2]
        exact hdrop strict hle htest S.card (by omega) F' (fun i => a (emb i)) (fun i => b (emb i))
          (fun i => hab (emb i)) (fun i j hij => hedge (emb i) (emb j) hij) w' hw'
          (fun i hi => by rw [hscore_eq i]; exact htest (emb i) hi)
      -- Now `∀ i, 0 < w i`! Check if containment `∃ u ≠ v, ∃ k, a v ≤ a u + k * p₀ ∧ b u + k * p₀ ≤ b v` occurs!
      by_cases hcont : ∃ u v : Fin n, u ≠ v ∧
          ∃ k : ℤ, a v ≤ a u + k * (p₀ : ℤ) ∧ b u + k * (p₀ : ℤ) ≤ b v
      · exfalso
        obtain ⟨u, v, huv, k, hka, hkb⟩ := hcont
        -- Neither `v → u` nor any 2-path `v → x → u` can exist!
        have hvu_false : F.adj v u = false := Bool.eq_false_iff.mpr fun hvu => by
          obtain ⟨k', h1, h2⟩ := hedge v u hvu
          have hlo : -2 ≤ (k' + k) * (p₀ : ℤ) := by nlinarith
          have hhi : (k' + k) * (p₀ : ℤ) ≤ -1 := by nlinarith
          have hpos : (5 : ℤ) ≤ (p₀ : ℤ) := by exact_mod_cast hp₀_ge5
          have hneg : k' + k < 0 := by nlinarith
          have hle1 : k' + k ≤ -1 := by omega
          nlinarith
        have h2path_false : ∀ x : Fin n, ¬(F.adj v x = true ∧ F.adj x u = true) := fun x ⟨hvx, hxu⟩ => by
          obtain ⟨k₁, h1a, h1b⟩ := hedge v x hvx
          obtain ⟨k₂, h2a, h2b⟩ := hedge x u hxu
          have hlo : -4 ≤ (k₁ + k₂ + k) * (p₀ : ℤ) := by nlinarith
          have hhi : (k₁ + k₂ + k) * (p₀ : ℤ) ≤ -2 := by nlinarith
          have hpos : (5 : ℤ) ≤ (p₀ : ℤ) := by exact_mod_cast hp₀_ge5
          have hneg : k₁ + k₂ + k < 0 := by nlinarith
          have hle1 : k₁ + k₂ + k ≤ -1 := by omega
          nlinarith
        -- Delete `u` and redirect all `x → u` to `x → v`, adding `w u` to `w v`!
        let S : Finset (Fin n) := Finset.univ.erase u
        have hS_card : S.card = n - 1 := by
          dsimp [S]; rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin]
        have hn_pos : 1 ≤ n := by
          have := u.isLt; omega
        let eS : Fin S.card ≃ S := S.equivFin.symm
        let emb (i : Fin S.card) : Fin n := (eS i).1
        have hemb_ne : ∀ i : Fin S.card, emb i ≠ u := fun i => (Finset.mem_erase.mp (eS i).2).1
        let vS : Fin S.card := eS.symm ⟨v, Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ _⟩⟩
        have hvS : emb vS = v := by dsimp [emb, vS]; simp
        let F' : OrientedDigraph S.card :=
          { adj := fun i j =>
              if j = vS then F.adj (emb i) v || F.adj (emb i) u
              else F.adj (emb i) (emb j)
            irrefl := fun i => by
              split_ifs with hj
              · subst hj; rw [hvS, F.irrefl, hvu_false]; rfl
              · exact F.irrefl (emb i)
            antisymm := fun i j hij => by
              by_cases hj : j = vS
              · subst hj
                simp only [↓reduceIte] at hij
                by_cases hi : i = vS
                · subst hi; rw [hvS, F.irrefl, hvu_false] at hij; cases hij
                · simp only [hi, ↓reduceIte, hvS]
                  rw [Bool.or_eq_true] at hij
                  rcases hij with h1 | h2
                  · exact F.antisymm _ _ h1
                  · exact Bool.eq_false_iff.mpr fun hvi => h2path_false (emb i) ⟨hvi, h2⟩
              · simp only [hj, ↓reduceIte] at hij
                by_cases hi : i = vS
                · subst hi
                  simp only [↓reduceIte, hvS] at hij ⊢
                  rw [Bool.or_eq_false_iff]
                  exact ⟨F.antisymm _ _ hij, Bool.eq_false_iff.mpr fun hju => h2path_false (emb j) ⟨hij, hju⟩⟩
                · simp only [hi, ↓reduceIte]; exact F.antisymm _ _ hij }
        have hedge' : ∀ i j : Fin S.card, F'.adj i j = true →
            ∃ k' : ℤ, a (emb j) - 2 ≤ a (emb i) + k' * (p₀ : ℤ) ∧
              b (emb i) + k' * (p₀ : ℤ) ≤ b (emb j) - 1 := fun i j hij => by
          dsimp [F'] at hij; split_ifs at hij with hj
          · subst hj; rw [hvS]
            rw [Bool.or_eq_true] at hij
            rcases hij with h1 | h2
            · exact hedge (emb i) v h1
            · obtain ⟨k', h1, h2⟩ := hedge (emb i) u h2
              exact ⟨k' + k, by nlinarith, by nlinarith⟩
          · exact hedge (emb i) (emb j) hij
        let w' : Fin S.card → ℝ := fun i => if i = vS then w v + w u else w (emb i)
        have hw' : IsProbLaw w' := by
          refine ⟨fun i => by dsimp [w']; split_ifs; linarith [hw.1 v, hw.1 u]; exact hw.1 _, ?_⟩
          have hsum_S : ∑ i : Fin S.card, w (emb i) = 1 - w u := by
            have h1 : ∑ i : Fin S.card, w (emb i) = ∑ x ∈ S, w x := by
              rw [Equiv.sum_comp eS (fun x : S => w x.1), Finset.sum_coe_sort S w]
            rw [h1]
            have := Finset.add_sum_erase Finset.univ w (Finset.mem_univ u)
            dsimp [S]; linarith [hw.2]
          have hdiff : ∑ i : Fin S.card, (w' i - w (emb i)) = w u := by
            have hpt : ∀ i : Fin S.card, w' i - w (emb i) = if i = vS then w u else 0 := fun i => by
              dsimp [w']; split_ifs with h
              · subst h; rw [hvS]; ring
              · ring
            simp only [hpt, Finset.sum_ite_eq' Finset.univ vS, Finset.mem_univ, ↓reduceIte]
          rw [Finset.sum_sub_distrib] at hdiff; linarith
        have hscore_ge : ∀ i : Fin S.card, (F.adjMat.mulVec w) (emb i) ≤ (F'.adjMat.mulVec w') i := fun i => by
          have hF_split : (F.adjMat.mulVec w) (emb i) =
              F.adjMat (emb i) u * w u + F.adjMat (emb i) v * w v +
              ∑ j ∈ Finset.univ.erase vS, F.adjMat (emb i) (emb j) * w (emb j) := by
            have h1 := Finset.add_sum_erase Finset.univ (fun x => F.adjMat (emb i) x * w x) (Finset.mem_univ u)
            have h2 : ∑ x ∈ S, F.adjMat (emb i) x * w x =
                ∑ j : Fin S.card, F.adjMat (emb i) (emb j) * w (emb j) := by
              rw [← Finset.sum_coe_sort S, ← Equiv.sum_comp eS]
            have h3 := Finset.add_sum_erase Finset.univ (fun j : Fin S.card => F.adjMat (emb i) (emb j) * w (emb j))
              (Finset.mem_univ vS)
            rw [hvS] at h3
            change ∑ x : Fin n, F.adjMat (emb i) x * w x = _; linarith
          have hF'_split : (F'.adjMat.mulVec w') i =
              F'.adjMat i vS * (w v + w u) +
              ∑ j ∈ Finset.univ.erase vS, F.adjMat (emb i) (emb j) * w (emb j) := by
            have h3 := Finset.add_sum_erase Finset.univ (fun j : Fin S.card => F'.adjMat i j * w' j)
              (Finset.mem_univ vS)
            have hv_w : w' vS = w v + w u := by simp [w']
            have hrest : ∑ j ∈ Finset.univ.erase vS, F'.adjMat i j * w' j =
                ∑ j ∈ Finset.univ.erase vS, F.adjMat (emb i) (emb j) * w (emb j) :=
              Finset.sum_congr rfl fun j hj => by
                have hne : j ≠ vS := (Finset.mem_erase.mp hj).1
                dsimp [F', w', OrientedDigraph.adjMat]; simp [hne]
            rw [hv_w, hrest] at h3
            change ∑ j : Fin S.card, F'.adjMat i j * w' j = _; exact h3.symm
          have hterm : F.adjMat (emb i) u * w u + F.adjMat (emb i) v * w v ≤ F'.adjMat i vS * (w v + w u) := by
            dsimp [F', OrientedDigraph.adjMat]; simp only [↓reduceIte]
            cases h1 : F.adj (emb i) v <;> cases h2 : F.adj (emb i) u <;> simp <;>
              linarith [hw.1 u, hw.1 v]
          linarith
        have htest' : ∀ i : Fin S.card, 0 < w' i →
            if strict then 2 / (p₀ : ℝ) < (F'.adjMat.mulVec w') i
            else 2 / (p₀ : ℝ) ≤ (F'.adjMat.mulVec w') i := fun i hi => by
          by_cases hiv : i = vS
          · subst hiv
            have hv_t := htest v (hall_pos v)
            have hs := hscore_ge vS; rw [hvS] at hs
            cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte] at hv_t ⊢ <;> linarith
          · have hwi : 0 < w (emb i) := by dsimp [w'] at hi; rwa [ite_eq_right hiv] at hi
            have ht := htest (emb i) hwi
            have hs := hscore_ge i
            cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte] at ht ⊢ <;> linarith
        exact hdrop strict hle htest S.card (by omega) F' (fun i => a (emb i)) (fun i => b (emb i))
          (fun i => hab (emb i)) hedge' w' hw' htest'
      · -- Antichain case: project to left endpoints mod `p₀` -> injective homomorphism `φ : F → baseHost q hq`!
        let G₀ := baseHost q hq
        let φ : Fin n → Fin p₀ := fun v =>
          ⟨((a v) % (p₀ : ℤ)).toNat, by
            have h1 := Int.emod_nonneg (a v) (by positivity : (p₀ : ℤ) ≠ 0)
            have h2 := Int.emod_lt_of_pos (a v) (by positivity : (0 : ℤ) < (p₀ : ℤ))
            omega⟩
        have hφ_hom : ∀ u v : Fin n, F.adj u v = true → G₀.adj (φ u) (φ v) = true := fun u v huv => by
          obtain ⟨k, hka, hkb⟩ := hedge u v huv
          have hne : u ≠ v := fun h => by subst h; rw [F.irrefl] at huv; cases huv
          have hlt : a u + k * (p₀ : ℤ) < a v := by
            by_contra hge; push Not at hge
            exact hcont ⟨u, v, hne, k, hge, by linarith⟩
          have hdiff : a v - (a u + k * (p₀ : ℤ)) = 1 ∨ a v - (a u + k * (p₀ : ℤ)) = 2 := by omega
          unfold G₀ baseHost; rw [decide_eq_true_iff]
          have hmod_u : ((φ u).val : ℤ) = a u % (p₀ : ℤ) := by
            dsimp [φ]; exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))
          have hmod_v : ((φ v).val : ℤ) = a v % (p₀ : ℤ) := by
            dsimp [φ]; exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))
          have hcalc : ((((φ v).val + p₀ - (φ u).val) % p₀ : ℕ) : ℤ) = (a v - a u) % (p₀ : ℤ) := by
            have hge0 : (φ u).val ≤ (φ v).val + p₀ := by have := (φ u).isLt; omega
            rw [Int.natCast_emod, Nat.cast_sub hge0, Nat.cast_add, hmod_u, hmod_v]
            have h1 : (a v % (p₀ : ℤ) + (p₀ : ℤ) - a u % (p₀ : ℤ)) % (p₀ : ℤ) =
                (a v % (p₀ : ℤ) - a u % (p₀ : ℤ)) % (p₀ : ℤ) := by
              rw [show a v % (p₀ : ℤ) + (p₀ : ℤ) - a u % (p₀ : ℤ) =
                (a v % (p₀ : ℤ) - a u % (p₀ : ℤ)) + (p₀ : ℤ) by ring, Int.add_emod_right]
            rw [h1, ← Int.sub_emod]
          rcases hdiff with h1 | h2
          · left
            have hsub : (a v - a u) % (p₀ : ℤ) = 1 := by
              rw [show a v - a u = 1 + (p₀ : ℤ) * k by linarith, Int.add_mul_emod_self_left,
                Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast (by omega : 1 < p₀))]
            rw [hsub] at hcalc; exact_mod_cast hcalc
          · right
            have hsub : (a v - a u) % (p₀ : ℤ) = 2 := by
              rw [show a v - a u = 2 + (p₀ : ℤ) * k by linarith, Int.add_mul_emod_self_left,
                Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast (by omega : 2 < p₀))]
            rw [hsub] at hcalc; exact_mod_cast hcalc
        have hφ_inj : Function.Injective φ := fun u v huv => by
          by_contra hne
          have hmod : a u % (p₀ : ℤ) = a v % (p₀ : ℤ) := by
            have hv := congrArg Fin.val huv; dsimp [φ] at hv
            have h1 := Int.emod_nonneg (a u) (by positivity : (p₀ : ℤ) ≠ 0)
            have h2 := Int.emod_nonneg (a v) (by positivity : (p₀ : ℤ) ≠ 0)
            omega
          have hdvd : (p₀ : ℤ) ∣ (a v - a u) := Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hmod, sub_self, Int.zero_emod])
          obtain ⟨k, hk⟩ := hdvd
          have ha_eq : a u + k * (p₀ : ℤ) = a v := by linarith
          by_cases hble : b u + k * (p₀ : ℤ) ≤ b v
          · exact hcont ⟨u, v, hne, k, ha_eq.ge, hble⟩
          · exact hcont ⟨v, u, Ne.symm hne, -k, by linarith, by linarith⟩
        -- Push `w` forward along injective `φ` onto `G₀`!
        let w₀ : Fin p₀ → ℝ := fun x => ∑ u ∈ Finset.univ.filter (fun u => φ u = x), w u
        have hw₀ : IsProbLaw w₀ :=
          ⟨fun x => Finset.sum_nonneg fun u _ => hw.1 u,
           by dsimp [w₀]; rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]; exact hw.2⟩
        have hw₀_val : ∀ u : Fin n, w₀ (φ u) = w u := fun u => by
          dsimp [w₀]; rw [Finset.sum_eq_single u]
          · intro v hv hne; exfalso; exact hne (hφ_inj (Finset.mem_filter.mp hv).2)
          · intro hm
            have hu_mem : u ∈ Finset.univ.filter (fun u' => φ u' = φ u) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩
            exact absurd hu_mem hm
        -- Define the image subdigraph `F₀` of `G₀`!
        let F₀ : OrientedDigraph p₀ :=
          { adj := fun x y => decide (∃ u v : Fin n, φ u = x ∧ φ v = y ∧ F.adj u v = true)
            irrefl := fun x => by
              rw [decide_eq_false_iff_not]; rintro ⟨u, v, hu, hv, huv⟩
              have : u = v := hφ_inj (hu.trans hv.symm); subst this; rw [F.irrefl] at huv; cases huv
            antisymm := fun x y hxy => by
              rw [decide_eq_true_iff] at hxy; obtain ⟨u, v, rfl, rfl, huv⟩ := hxy
              rw [decide_eq_false_iff_not]; rintro ⟨u', v', hu', hv', hvu'⟩
              have h1 := hφ_inj hu'; have h2 := hφ_inj hv'; subst h1; subst h2
              rw [F.antisymm u' v' hvu'] at huv; cases huv }
        have hF₀_sub : ∀ x y, F₀.adj x y = true → G₀.adj x y = true := fun x y hxy => by
          rw [show F₀.adj x y = true ↔ ∃ u v, φ u = x ∧ φ v = y ∧ F.adj u v = true from decide_eq_true_iff] at hxy
          obtain ⟨u, v, rfl, rfl, huv⟩ := hxy; exact hφ_hom u v huv
        have hF₀_score : ∀ u : Fin n, (F₀.adjMat.mulVec w₀) (φ u) = (F.adjMat.mulVec w) u := fun u => by
          have h1 : ∀ v : Fin n, F₀.adjMat (φ u) (φ v) = F.adjMat u v := fun v => by
            dsimp [OrientedDigraph.adjMat, F₀]
            by_cases huv : F.adj u v = true
            · have he : ∃ u' v', φ u' = φ u ∧ φ v' = φ v ∧ F.adj u' v' = true := ⟨u, v, rfl, rfl, huv⟩
              simp only [huv, decide_eq_true_iff.mpr he]
            · have hne : ¬∃ u' v', φ u' = φ u ∧ φ v' = φ v ∧ F.adj u' v' = true := by
                rintro ⟨u', v', h1, h2, h3⟩
                rw [hφ_inj h1, hφ_inj h2] at h3; exact huv h3
              simp only [Bool.eq_false_iff.mpr huv, decide_eq_false_iff_not.mpr hne]
          calc (F₀.adjMat.mulVec w₀) (φ u)
              = ∑ x : Fin p₀, F₀.adjMat (φ u) x * w₀ x := rfl
            _ = ∑ x : Fin p₀, ∑ v ∈ Finset.univ.filter (fun v => φ v = x), F₀.adjMat (φ u) (φ v) * w v :=
                  Finset.sum_congr rfl fun x _ => by
                    dsimp [w₀]; rw [Finset.mul_sum]
                    exact Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2]
            _ = ∑ v : Fin n, F₀.adjMat (φ u) (φ v) * w v :=
                  Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
            _ = (F.adjMat.mulVec w) u := Finset.sum_congr rfl fun v _ => by rw [h1 v]
        have hbase := baseHost_exact_optimum_and_unique_minimizer hq
        constructor
        · intro hst; subst hst
          refine hbase.1 w₀ ⟨hw₀, fun x hx => ?_⟩
          have hex : ∃ u : Fin n, φ u = x := by
            by_contra hnone; push Not at hnone
            have : w₀ x = 0 := Finset.sum_eq_zero fun u hu => absurd (Finset.mem_filter.mp hu).2 (hnone u)
            linarith
          obtain ⟨u, rfl⟩ := hex
          rw [hw₀_val u] at hx
          have hlt := htest u hx; simp only [↓reduceIte] at hlt
          have hle_G : (F₀.adjMat.mulVec w₀) (φ u) ≤ (G₀.adjMat.mulVec w₀) (φ u) := by
            show ∑ y : Fin p₀, F₀.adjMat (φ u) y * w₀ y ≤ ∑ y : Fin p₀, G₀.adjMat (φ u) y * w₀ y
            exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (by
              dsimp [OrientedDigraph.adjMat]; split_ifs with h1 h2
              · rfl
              · exact absurd (hF₀_sub _ _ h1) h2
              · norm_num
              · rfl) (hw₀.1 y)
          linarith [hF₀_score u]
        · intro hst; subst hst
          have hF₀_ge : ∀ x : Fin p₀, 0 < w₀ x → 2 / (p₀ : ℝ) ≤ (F₀.adjMat.mulVec w₀) x := fun x hx => by
            have hex : ∃ u : Fin n, φ u = x := by
              by_contra hnone; push Not at hnone
              have : w₀ x = 0 := Finset.sum_eq_zero fun u hu => absurd (Finset.mem_filter.mp hu).2 (hnone u)
              linarith
            obtain ⟨u, rfl⟩ := hex
            rw [hw₀_val u] at hx; rw [hF₀_score u]
            simpa using htest u hx
          obtain ⟨hw₀_unif, hF₀_eq⟩ := hbase.2.1 F₀ hF₀_sub w₀ hw₀ hF₀_ge
          have hφ_surj : Function.Surjective φ := fun x => by
            by_contra hnone; push Not at hnone
            have : w₀ x = 0 := Finset.sum_eq_zero fun u hu => absurd (Finset.mem_filter.mp hu).2 (hnone u)
            rw [hw₀_unif x] at this
            have hp : (0 : ℝ) < (p₀ : ℝ) := by positivity
            have : (0 : ℝ) < 1 / (p₀ : ℝ) := one_div_pos.mpr hp
            linarith
          let e : Fin n ≃ Fin p₀ := Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
          have hn_eq : n = p₀ := by simpa using Fintype.card_congr e
          refine ⟨hn_eq, ⟨e, fun u v => ?_⟩, fun u => by rw [← hw₀_val u, hw₀_unif (φ u)]⟩
          have h1 := hF₀_eq (φ u) (φ v)
          dsimp [F₀] at h1
          have he_eq : ∀ x, e x = φ x := fun _ => rfl
          rw [he_eq u, he_eq v]
          cases hF : F.adj u v
          · symm; rw [← h1, decide_eq_false_iff_not]; rintro ⟨u', v', hu', hv', huv'⟩
            rw [hφ_inj hu', hφ_inj hv'] at huv'; rw [hF] at huv'; cases huv'
          · symm; rw [← h1, decide_eq_true_iff]; exact ⟨u, v, rfl, rfl, hF⟩
    -- Apply `hcore` for strict (`true`) and weak (`false`)!
    constructor
    · intro hst; exact (hcore true (fun h => by cases h) (fun i hi => by simpa [p₀] using hst i hi)).1 rfl
    · intro hle hwk; exact (hcore false (fun _ => hle) (fun i hi => by simpa [p₀] using hwk i hi)).2 rfl

/-- Raw transition composition along a `t`-walk in `F` (non-dependent on `Fin S`!). -/
def walkTransRaw {n S : ℕ} {F : OrientedDigraph n}
    (tr : ∀ {v w : Fin n}, F.adj v w = true → Fin S → Fin S) :
    ∀ {t : ℕ}, WalkK F t → Fin S → Fin S
  | 0, _, s => s
  | t + 1, w, s =>
      walkTransRaw tr (⟨fun k => w.vert k.succ, fun k => w.step k.succ⟩ : WalkK F t)
        (tr (w.step ⟨0, Nat.zero_lt_succ t⟩) s)

/-- Raw cumulative shift along a `t`-walk in `F` (non-dependent on `Fin S`!). -/
def walkShiftRaw {n S : ℕ} {F : OrientedDigraph n}
    (tr : ∀ {v w : Fin n}, F.adj v w = true → Fin S → Fin S)
    (sh : ∀ {v w : Fin n}, F.adj v w = true → Fin S → ℤ) :
    ∀ {t : ℕ}, WalkK F t → Fin S → ℤ
  | 0, _, _ => 0
  | t + 1, w, s =>
      sh (w.step ⟨0, Nat.zero_lt_succ t⟩) s +
        walkShiftRaw tr sh (⟨fun k => w.vert k.succ, fun k => w.step k.succ⟩ : WalkK F t)
          (tr (w.step ⟨0, Nat.zero_lt_succ t⟩) s)

/-- **Arbitrary-Depth Integer-Interval State Data (`V49` §2.1, items 1–3):**
    Every vertex `v` carries a finite nonempty subset `states v ⊆ Fin S`, each state `s ∈ states v`
    carries an integer interval `[lo v s, hi v s]` (no upper bound on length!), every edge `v → w`
    has a transition `trans` (`states v → states w`) and `p`-multiple shift `shift` obeying
    `I_{v,s} + shift ⊆ W(I_{w, trans s})`, and every `(q - 1)`-walk has constant composite `trans`. -/
structure IntervalStateData (q : ℕ) {n : ℕ} (F : OrientedDigraph n) where
  S : ℕ
  states : Fin n → Finset (Fin S)
  states_nonempty : ∀ v : Fin n, (states v).Nonempty
  lo : Fin n → Fin S → ℤ
  hi : Fin n → Fin S → ℤ
  lo_le_hi : ∀ v, ∀ s ∈ states v, lo v s ≤ hi v s
  trans : ∀ {v w : Fin n}, F.adj v w = true → Fin S → Fin S
  trans_mem : ∀ {v w : Fin n} (h : F.adj v w = true) {s : Fin S}, s ∈ states v → trans h s ∈ states w
  shift : ∀ {v w : Fin n}, F.adj v w = true → Fin S → ℤ
  shift_dvd : ∀ {v w : Fin n} (h : F.adj v w = true) {s : Fin S}, s ∈ states v →
    ((2 * q + 1 : ℕ) : ℤ) ∣ shift h s
  window_fit : ∀ {v w : Fin n} (h : F.adj v w = true) {s : Fin S}, s ∈ states v →
    lo w (trans h s) - 2 ≤ lo v s + shift h s ∧ hi v s + shift h s ≤ hi w (trans h s) - 1
  const_after_pred : ∀ (w : WalkK F (q - 1)) {s₁ s₂ : Fin S},
    s₁ ∈ states (w.vert 0) → s₂ ∈ states (w.vert 0) →
    walkTransRaw trans w s₁ = walkTransRaw trans w s₂

/-- Composite state transition along a `t`-edge walk. -/
def IntervalStateData.walkTrans {q n : ℕ} {F : OrientedDigraph n} (D : IntervalStateData q F)
    {t : ℕ} (w : WalkK F t) (s : Fin D.S) : Fin D.S :=
  walkTransRaw D.trans w s

/-- Cumulative `p`-multiple shift along a `t`-edge walk. -/
def IntervalStateData.walkShift {q n : ℕ} {F : OrientedDigraph n} (D : IntervalStateData q F)
    {t : ℕ} (w : WalkK F t) (s : Fin D.S) : ℤ :=
  walkShiftRaw D.trans D.shift w s

private lemma WalkK.ext {n t : ℕ} {F : OrientedDigraph n} {w₁ w₂ : WalkK F t}
    (h : w₁.vert = w₂.vert) : w₁ = w₂ := by
  cases w₁; cases w₂; simp only [WalkK.mk.injEq]; exact h

private lemma walkTransRaw_cast {n S : ℕ} {F : OrientedDigraph n}
    (tr : ∀ {v w : Fin n}, F.adj v w = true → Fin S → Fin S)
    {t₁ t₂ : ℕ} (ht : t₁ = t₂) (w₁ : WalkK F t₁) (w₂ : WalkK F t₂)
    (hv : ∀ k : Fin (t₁ + 1), w₁.vert k = w₂.vert ⟨k.val, by omega⟩) (s : Fin S) :
    walkTransRaw tr w₁ s = walkTransRaw tr w₂ s := by
  subst ht
  have : w₁ = w₂ := WalkK.ext (funext fun k => by simpa using hv k)
  subst this; rfl

/-- Prepend a single edge `u → w.vert 0` to a `t`-walk `w`. -/
private def walkCons {n t : ℕ} {F : OrientedDigraph n} {u : Fin n}
    (w : WalkK F t) (he : F.adj u (w.vert 0) = true) : WalkK F (t + 1) where
  vert := fun i => Fin.cases u w.vert i
  step := fun i => by
    refine Fin.cases ?_ (fun j => w.step j) i
    exact he

/-- Append a single edge `w.vert t → b` to a `t`-walk `w`. -/
private def walkSnoc {n t : ℕ} {F : OrientedDigraph n} {b : Fin n}
    (w : WalkK F t) (he : F.adj (w.vert ⟨t, Nat.lt_succ_self t⟩) b = true) : WalkK F (t + 1) where
  vert := fun i => if h : i.val ≤ t then w.vert ⟨i.val, by omega⟩ else b
  step := fun i => by
    by_cases h1 : i.val + 1 ≤ t
    · simp only [Fin.val_castSucc, Fin.val_succ, show i.val ≤ t by omega, h1, ↓reduceDIte]
      exact w.step ⟨i.val, by omega⟩
    · have hi : i.val = t := by omega
      simp only [Fin.val_castSucc, Fin.val_succ, hi, le_refl, show ¬(t + 1 ≤ t) by omega, ↓reduceDIte]
      exact he

/-- Truncate a `(t + 1)`-walk to its first `t` edges. -/
private def walkTrunc {n t : ℕ} {F : OrientedDigraph n} (w : WalkK F (t + 1)) : WalkK F t where
  vert := fun i => w.vert i.castSucc
  step := fun i => w.step i.castSucc

private lemma walkSnoc_trunc {n t : ℕ} {F : OrientedDigraph n} (w : WalkK F (t + 1)) :
    walkSnoc (walkTrunc w) (w.step ⟨t, Nat.lt_succ_self t⟩) = w := by
  apply WalkK.ext; funext i; dsimp [walkSnoc, walkTrunc]
  by_cases h : i.val ≤ t
  · simp only [h]; rfl
  · have hi : i = ⟨t + 1, Nat.lt_succ_self (t + 1)⟩ := Fin.ext (by dsimp; have := i.isLt; omega)
    rw [hi]; simp

private lemma walkTransRaw_cons {n S t : ℕ} {F : OrientedDigraph n}
    (tr : ∀ {v w : Fin n}, F.adj v w = true → Fin S → Fin S)
    {u : Fin n} (w : WalkK F t) (he : F.adj u (w.vert 0) = true) (s : Fin S) :
    walkTransRaw tr (walkCons w he) s = walkTransRaw tr w (tr he s) := rfl

private lemma walkShiftRaw_cons {n S t : ℕ} {F : OrientedDigraph n}
    (tr : ∀ {v w : Fin n}, F.adj v w = true → Fin S → Fin S)
    (sh : ∀ {v w : Fin n}, F.adj v w = true → Fin S → ℤ)
    {u : Fin n} (w : WalkK F t) (he : F.adj u (w.vert 0) = true) (s : Fin S) :
    walkShiftRaw tr sh (walkCons w he) s = sh he s + walkShiftRaw tr sh w (tr he s) := rfl

private lemma walkTransRaw_snoc {n S : ℕ} {F : OrientedDigraph n}
    (tr : ∀ {v w : Fin n}, F.adj v w = true → Fin S → Fin S) :
    ∀ {t : ℕ} {b : Fin n} (w : WalkK F t) (he : F.adj (w.vert ⟨t, Nat.lt_succ_self t⟩) b = true) (s : Fin S),
      walkTransRaw tr (walkSnoc w he) s = tr he (walkTransRaw tr w s)
  | 0, b, w, he, s => by
      simp [walkTransRaw, walkSnoc]
  | t + 1, b, w, he, s => by
      let wt : WalkK F t := ⟨fun k => w.vert k.succ, fun k => w.step k.succ⟩
      have htail : (⟨fun k => (walkSnoc w he).vert k.succ,
          fun k => (walkSnoc w he).step k.succ⟩ : WalkK F (t + 1)) = walkSnoc wt he := by
        apply WalkK.ext; funext k; dsimp [walkSnoc, wt]
        by_cases hk : k.val + 1 ≤ t + 1
        · simp only [hk, show k.val ≤ t by omega, ↓reduceDIte]
        · simp only [hk, show ¬(k.val ≤ t) by omega, ↓reduceDIte]
      change walkTransRaw tr (⟨fun k => (walkSnoc w he).vert k.succ,
        fun k => (walkSnoc w he).step k.succ⟩ : WalkK F (t + 1))
        (tr ((walkSnoc w he).step ⟨0, Nat.zero_lt_succ _⟩) s) = _
      rw [htail]
      have htr0 : tr ((walkSnoc w he).step ⟨0, Nat.zero_lt_succ _⟩) s = tr (w.step ⟨0, Nat.zero_lt_succ _⟩) s := by
        have hv0 : (walkSnoc w he).vert 0 = w.vert 0 := by simp [walkSnoc]
        have hv1 : (walkSnoc w he).vert ⟨1, by omega⟩ = w.vert ⟨1, by omega⟩ := by
          dsimp [walkSnoc]; simp
        revert hv0 hv1; generalize (walkSnoc w he).vert 0 = a; generalize (walkSnoc w he).vert ⟨1, by omega⟩ = c
        rintro rfl rfl; rfl
      rw [htr0, walkTransRaw_snoc tr wt he]; rfl

private lemma walkShiftRaw_snoc {n S : ℕ} {F : OrientedDigraph n}
    (tr : ∀ {v w : Fin n}, F.adj v w = true → Fin S → Fin S)
    (sh : ∀ {v w : Fin n}, F.adj v w = true → Fin S → ℤ) :
    ∀ {t : ℕ} {b : Fin n} (w : WalkK F t) (he : F.adj (w.vert ⟨t, Nat.lt_succ_self t⟩) b = true) (s : Fin S),
      walkShiftRaw tr sh (walkSnoc w he) s = walkShiftRaw tr sh w s + sh he (walkTransRaw tr w s)
  | 0, b, w, he, s => by
      simp [walkShiftRaw, walkTransRaw, walkSnoc]
  | t + 1, b, w, he, s => by
      let wt : WalkK F t := ⟨fun k => w.vert k.succ, fun k => w.step k.succ⟩
      have htail : (⟨fun k => (walkSnoc w he).vert k.succ,
          fun k => (walkSnoc w he).step k.succ⟩ : WalkK F (t + 1)) = walkSnoc wt he := by
        apply WalkK.ext; funext k; dsimp [walkSnoc, wt]
        by_cases hk : k.val + 1 ≤ t + 1
        · simp only [hk, show k.val ≤ t by omega, ↓reduceDIte]
        · simp only [hk, show ¬(k.val ≤ t) by omega, ↓reduceDIte]
      have hstep0 : tr ((walkSnoc w he).step ⟨0, Nat.zero_lt_succ _⟩) s = tr (w.step ⟨0, Nat.zero_lt_succ _⟩) s ∧
          sh ((walkSnoc w he).step ⟨0, Nat.zero_lt_succ _⟩) s = sh (w.step ⟨0, Nat.zero_lt_succ _⟩) s := by
        have hv0 : (walkSnoc w he).vert 0 = w.vert 0 := by simp [walkSnoc]
        have hv1 : (walkSnoc w he).vert ⟨1, by omega⟩ = w.vert ⟨1, by omega⟩ := by
          dsimp [walkSnoc]; simp
        revert hv0 hv1; generalize (walkSnoc w he).vert 0 = a; generalize (walkSnoc w he).vert ⟨1, by omega⟩ = c
        rintro rfl rfl; exact ⟨rfl, rfl⟩
      change sh ((walkSnoc w he).step ⟨0, Nat.zero_lt_succ _⟩) s +
        walkShiftRaw tr sh (⟨fun k => (walkSnoc w he).vert k.succ,
          fun k => (walkSnoc w he).step k.succ⟩ : WalkK F (t + 1))
          (tr ((walkSnoc w he).step ⟨0, Nat.zero_lt_succ _⟩) s) = _
      rw [htail, hstep0.1, hstep0.2, walkShiftRaw_snoc tr sh wt he]; dsimp [walkShiftRaw, walkTransRaw]; ring

private lemma walkTrans_mem {q n : ℕ} {F : OrientedDigraph n} (D : IntervalStateData q F) :
    ∀ {t : ℕ} (w : WalkK F t) {s : Fin D.S}, s ∈ D.states (w.vert 0) →
      D.walkTrans w s ∈ D.states (w.vert ⟨t, Nat.lt_succ_self t⟩)
  | 0, _, _, hs => hs
  | _ + 1, w, _, hs => walkTrans_mem D ⟨fun k => w.vert k.succ, fun k => w.step k.succ⟩ (D.trans_mem _ hs)

private lemma walkShift_dvd {q n : ℕ} {F : OrientedDigraph n} (D : IntervalStateData q F) :
    ∀ {t : ℕ} (w : WalkK F t) {s : Fin D.S}, s ∈ D.states (w.vert 0) →
      ((2 * q + 1 : ℕ) : ℤ) ∣ D.walkShift w s
  | 0, _, _, _ => dvd_zero _
  | _ + 1, w, _, hs =>
      dvd_add (D.shift_dvd _ hs)
        (walkShift_dvd D ⟨fun k => w.vert k.succ, fun k => w.step k.succ⟩ (D.trans_mem _ hs))

private lemma walkShift_window_fit {q n : ℕ} {F : OrientedDigraph n} (D : IntervalStateData q F) :
    ∀ {t : ℕ} (w : WalkK F t) {s : Fin D.S}, s ∈ D.states (w.vert 0) →
      D.lo (w.vert ⟨t, Nat.lt_succ_self t⟩) (D.walkTrans w s) - 2 * (t : ℤ) ≤
        D.lo (w.vert 0) s + D.walkShift w s ∧
      D.hi (w.vert 0) s + D.walkShift w s ≤
        D.hi (w.vert ⟨t, Nat.lt_succ_self t⟩) (D.walkTrans w s) - (t : ℤ)
  | 0, w, s, _ => by simp [IntervalStateData.walkTrans, IntervalStateData.walkShift, walkTransRaw, walkShiftRaw]
  | t + 1, w, s, hs => by
      let wt : WalkK F t := ⟨fun k => w.vert k.succ, fun k => w.step k.succ⟩
      have h1 := D.window_fit (w.step ⟨0, Nat.zero_lt_succ t⟩) hs
      have h2 := walkShift_window_fit D wt (D.trans_mem (w.step ⟨0, Nat.zero_lt_succ t⟩) hs)
      have hEq : wt.vert ⟨t, Nat.lt_succ_self t⟩ = w.vert ⟨t + 1, Nat.lt_succ_self (t + 1)⟩ := rfl
      have hEq0 : wt.vert 0 = w.vert ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ t)⟩ := rfl
      change D.lo (w.vert ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ t)⟩) (D.trans (w.step ⟨0, Nat.zero_lt_succ t⟩) s) - 2 ≤
          D.lo (w.vert 0) s + D.shift (w.step ⟨0, Nat.zero_lt_succ t⟩) s ∧
          D.hi (w.vert 0) s + D.shift (w.step ⟨0, Nat.zero_lt_succ t⟩) s ≤
          D.hi (w.vert ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ t)⟩) (D.trans (w.step ⟨0, Nat.zero_lt_succ t⟩) s) - 1 at h1
      rw [hEq, hEq0] at h2
      change D.lo (w.vert ⟨t + 1, _⟩) (D.walkTrans wt (D.trans (w.step ⟨0, _⟩) s)) - 2 * ((t + 1 : ℕ) : ℤ) ≤
        D.lo (w.vert 0) s + (D.shift (w.step ⟨0, _⟩) s + D.walkShift wt (D.trans (w.step ⟨0, _⟩) s)) ∧
        D.hi (w.vert 0) s + (D.shift (w.step ⟨0, _⟩) s + D.walkShift wt (D.trans (w.step ⟨0, _⟩) s)) ≤
        D.hi (w.vert ⟨t + 1, _⟩) (D.walkTrans wt (D.trans (w.step ⟨0, _⟩) s)) - ((t + 1 : ℕ) : ℤ)
      push_cast; constructor <;> linarith

/-- Walk concatenation of a `t₁`-walk and a `t₂`-walk matching at the midpoint. -/
private def walkAppend {n : ℕ} {F : OrientedDigraph n} {t₁ t₂ : ℕ}
    (w₁ : WalkK F t₁) (w₂ : WalkK F t₂)
    (hmid : w₁.vert ⟨t₁, Nat.lt_succ_self t₁⟩ = w₂.vert 0) : WalkK F (t₁ + t₂) where
  vert := fun i => if h : i.val ≤ t₁ then w₁.vert ⟨i.val, by omega⟩ else w₂.vert ⟨i.val - t₁, by omega⟩
  step := fun i => by
    by_cases h1 : i.val + 1 ≤ t₁
    · simp only [Fin.val_castSucc, Fin.val_succ, show i.val ≤ t₁ by omega, h1, ↓reduceDIte]
      exact w₁.step ⟨i.val, by omega⟩
    · by_cases h2 : i.val ≤ t₁
      · have heq : i.val = t₁ := by omega
        simp only [Fin.val_castSucc, Fin.val_succ, heq, le_refl,
          show ¬(t₁ + 1 ≤ t₁) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
        rw [hmid]; exact w₂.step ⟨0, by omega⟩
      · simp only [Fin.val_castSucc, Fin.val_succ, h2, show ¬(i.val + 1 ≤ t₁) by omega, ↓reduceDIte]
        have hs := w₂.step ⟨i.val - t₁, by omega⟩
        have hcs : (⟨i.val - t₁, by omega⟩ : Fin t₂).castSucc = ⟨i.val - t₁, by omega⟩ := rfl
        have hsc : (⟨i.val - t₁, by omega⟩ : Fin t₂).succ = ⟨i.val + 1 - t₁, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rwa [hcs, hsc] at hs

private lemma walkTransRaw_append {n S : ℕ} {F : OrientedDigraph n}
    (tr : ∀ {v w : Fin n}, F.adj v w = true → Fin S → Fin S) :
    ∀ {t₁ t₂ : ℕ} (w₁ : WalkK F t₁) (w₂ : WalkK F t₂)
      (hmid : w₁.vert ⟨t₁, Nat.lt_succ_self t₁⟩ = w₂.vert 0) (s : Fin S),
      walkTransRaw tr (walkAppend w₁ w₂ hmid) s = walkTransRaw tr w₂ (walkTransRaw tr w₁ s)
  | 0, t₂, w₁, w₂, hmid, s => by
      refine walkTransRaw_cast tr (zero_add t₂) (walkAppend w₁ w₂ hmid) w₂ (fun k => ?_) s
      dsimp [walkAppend]; split_ifs with hk
      · have hk0 : k.val = 0 := by omega
        have h1 : (⟨k.val, by omega⟩ : Fin 1) = ⟨0, Nat.lt_succ_self 0⟩ := Fin.ext hk0
        have h2 : (⟨k.val, by omega⟩ : Fin (t₂ + 1)) = 0 := Fin.ext hk0
        rw [h1, hmid, h2]
      · exact congrArg w₂.vert (Fin.ext (by dsimp))
  | t₁ + 1, t₂, w₁, w₂, hmid, s => by
      let wA := walkAppend w₁ w₂ hmid
      let wB : WalkK F ((t₁ + t₂) + 1) :=
        { vert := fun k => wA.vert ⟨k.val, by omega⟩
          step := fun k => wA.step ⟨k.val, by omega⟩ }
      have hAB : walkTransRaw tr wA s = walkTransRaw tr wB s :=
        walkTransRaw_cast tr (by omega) wA wB (fun _ => rfl) s
      rw [hAB]
      let w₁t : WalkK F t₁ := ⟨fun k => w₁.vert k.succ, fun k => w₁.step k.succ⟩
      have htail : (⟨fun k => wB.vert k.succ, fun k => wB.step k.succ⟩ : WalkK F (t₁ + t₂)) =
          walkAppend w₁t w₂ hmid := by
        apply WalkK.ext; funext k; dsimp [wB, wA, walkAppend, w₁t]
        by_cases hk : k.val + 1 ≤ t₁ + 1
        · simp only [hk, show k.val ≤ t₁ by omega, ↓reduceDIte]
        · simp only [hk, show ¬(k.val ≤ t₁) by omega, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp; omega)
      have hstep0 : tr (wB.step ⟨0, Nat.zero_lt_succ _⟩) s = tr (w₁.step ⟨0, Nat.zero_lt_succ _⟩) s := by
        have hv0 : wB.vert 0 = w₁.vert 0 := by simp [wB, wA, walkAppend]
        have hv1 : wB.vert ⟨1, by omega⟩ = w₁.vert ⟨1, by omega⟩ := by
          dsimp [wB, wA, walkAppend]; simp
        revert hv0 hv1; generalize wB.vert 0 = a; generalize wB.vert ⟨1, by omega⟩ = c
        rintro rfl rfl; rfl
      change walkTransRaw tr (⟨fun k => wB.vert k.succ, fun k => wB.step k.succ⟩ : WalkK F (t₁ + t₂))
        (tr (wB.step ⟨0, Nat.zero_lt_succ _⟩) s) = _
      rw [htail, hstep0, walkTransRaw_append tr w₁t w₂ hmid]; rfl

private lemma walkTrans_const_of_ge {q n : ℕ} {F : OrientedDigraph n} (D : IntervalStateData q F)
    {t : ℕ} (ht : q - 1 ≤ t) (w : WalkK F t) {s₁ s₂ : Fin D.S}
    (hs₁ : s₁ ∈ D.states (w.vert 0)) (hs₂ : s₂ ∈ D.states (w.vert 0)) :
    D.walkTrans w s₁ = D.walkTrans w s₂ := by
  let w₁ : WalkK F (q - 1) := ⟨fun k => w.vert ⟨k.val, by omega⟩, fun k => w.step ⟨k.val, by omega⟩⟩
  let w₂ : WalkK F (t - (q - 1)) := ⟨fun k => w.vert ⟨(q - 1) + k.val, by omega⟩, fun k => by
    have hs := w.step ⟨(q - 1) + k.val, by omega⟩
    have h1 : (⟨(q - 1) + k.val, by omega⟩ : Fin t).castSucc = ⟨(q - 1) + k.val, by omega⟩ := rfl
    have h2 : (⟨(q - 1) + k.val, by omega⟩ : Fin t).succ = ⟨(q - 1) + (k.val + 1), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rwa [h1, h2] at hs⟩
  have hmid : w₁.vert ⟨q - 1, Nat.lt_succ_self _⟩ = w₂.vert 0 := by
    dsimp [w₁, w₂]
  have hv : ∀ k : Fin (((q - 1) + (t - (q - 1))) + 1),
      (walkAppend w₁ w₂ hmid).vert k = w.vert ⟨k.val, by omega⟩ := fun k => by
    dsimp [walkAppend, w₁, w₂]; split_ifs with hk
    · rfl
    · congr 1; exact Fin.ext (by dsimp; omega)
  dsimp only [IntervalStateData.walkTrans]
  rw [← walkTransRaw_cast D.trans (by omega) (walkAppend w₁ w₂ hmid) w hv s₁,
      ← walkTransRaw_cast D.trans (by omega) (walkAppend w₁ w₂ hmid) w hv s₂,
      walkTransRaw_append, walkTransRaw_append, D.const_after_pred w₁ hs₁ hs₂]

/-- **Automatic `QFree(q)` from `IntervalStateData` (`V49` §2.1):**
    Any finite digraph admitting `IntervalStateData q F` (`q ≥ 2`) is automatically `QFree(q)`! -/
theorem intervalStateData_not_hasDirectedCycleLe {q n : ℕ} (hq : 2 ≤ q) {F : OrientedDigraph n}
    (D : IntervalStateData q F) : ¬F.hasDirectedCycleLe q := by
  rintro ⟨t, ht1, htq, v, hv⟩
  have hmk : ∀ (k : ℕ) (a b : Fin n), F.hasWalk k a b →
      ∃ w : WalkK F k, w.vert 0 = a ∧ w.vert ⟨k, Nat.lt_succ_self k⟩ = b := by
    intro k; induction k with
    | zero => intro a b h; change a = b at h; subst h; exact ⟨⟨fun _ => a, fun i => Fin.elim0 i⟩, rfl, rfl⟩
    | succ k ih =>
        intro a b ⟨c, hac, hcb⟩
        obtain ⟨w, hw0, hwk⟩ := ih c b hcb
        exact ⟨walkCons w (hw0.symm ▸ hac), rfl, by simpa [walkCons] using hwk⟩
  obtain ⟨w, hw0, hwt⟩ := hmk t v v hv
  let σ : Fin D.S → Fin D.S := fun s => D.walkTrans w s
  have hσ_mem : ∀ s ∈ D.states v, σ s ∈ D.states v := fun s hs => by
    have := walkTrans_mem D w (hw0.symm ▸ hs); rwa [hwt] at this
  have hpow : ∀ r : ℕ, ∃ wr : WalkK F (r * t), wr.vert 0 = v ∧
      wr.vert ⟨r * t, Nat.lt_succ_self _⟩ = v ∧ ∀ s : Fin D.S, D.walkTrans wr s = σ^[r] s := by
    intro r; induction r with
    | zero =>
        let w0 : WalkK F (0 * t) := ⟨fun _ => v, fun i => Fin.elim0 (by simpa using i)⟩
        refine ⟨w0, rfl, rfl, fun s => ?_⟩
        exact walkTransRaw_cast D.trans (Nat.zero_mul t) w0 ⟨fun _ => v, fun i => Fin.elim0 i⟩ (fun _ => rfl) s
    | succ r ih =>
        obtain ⟨wr, hwr0, hwrt, hwr_tr⟩ := ih
        have hmid : wr.vert ⟨r * t, Nat.lt_succ_self _⟩ = w.vert 0 := hwrt.trans hw0.symm
        have hmul : (r + 1) * t = r * t + t := Nat.succ_mul r t
        let w' : WalkK F ((r + 1) * t) :=
          { vert := fun i => (walkAppend wr w hmid).vert ⟨i.val, by omega⟩
            step := fun i => (walkAppend wr w hmid).step ⟨i.val, by omega⟩ }
        have hw'0 : w'.vert 0 = v := by simp [w', walkAppend, hwr0]
        have hw't : w'.vert ⟨(r + 1) * t, Nat.lt_succ_self _⟩ = v := by
          dsimp [w', walkAppend]; rw [dite_eq_right (by omega)]
          have : (r + 1) * t - r * t = t := by omega
          simpa [this] using hwt
        refine ⟨w', hw'0, hw't, fun s => ?_⟩
        dsimp only [IntervalStateData.walkTrans]
        rw [walkTransRaw_cast D.trans hmul w' (walkAppend wr w hmid) (fun _ => rfl) s,
          walkTransRaw_append, Function.iterate_succ_apply']
        exact congrArg σ (hwr_tr s)
  obtain ⟨wq, hwq0, _, hwq_tr⟩ := hpow (q - 1)
  obtain ⟨sBase, hsBase⟩ := D.states_nonempty v
  have hconst_σ : ∀ s₁ ∈ D.states v, ∀ s₂ ∈ D.states v, σ^[q - 1] s₁ = σ^[q - 1] s₂ := fun s₁ h1 s₂ h2 => by
    rw [← hwq_tr s₁, ← hwq_tr s₂]
    exact walkTrans_const_of_ge D (by nlinarith : q - 1 ≤ (q - 1) * t) wq (hwq0.symm ▸ h1) (hwq0.symm ▸ h2)
  let s0 : Fin D.S := σ^[q - 1] sBase
  have hs0_mem : s0 ∈ D.states v := by
    have hiter : ∀ k, σ^[k] sBase ∈ D.states v := fun k => by
      induction k with
      | zero => exact hsBase
      | succ k ih => rw [Function.iterate_succ_apply']; exact hσ_mem _ ih
    exact hiter (q - 1)
  have hs0_fix : σ s0 = s0 := by
    dsimp [s0]; rw [← Function.iterate_succ_apply' σ (q - 1), Function.iterate_succ_apply σ (q - 1)]
    exact hconst_σ (σ sBase) (hσ_mem sBase hsBase) sBase hsBase
  have hfit := walkShift_window_fit D w (hw0.symm ▸ hs0_mem)
  change D.lo (w.vert ⟨t, Nat.lt_succ_self t⟩) (σ s0) - 2 * (t : ℤ) ≤ D.lo (w.vert 0) s0 + D.walkShift w s0 ∧
    D.hi (w.vert 0) s0 + D.walkShift w s0 ≤ D.hi (w.vert ⟨t, Nat.lt_succ_self t⟩) (σ s0) - (t : ℤ) at hfit
  rw [hw0, hwt, hs0_fix] at hfit
  obtain ⟨k, hk⟩ := walkShift_dvd D w (hw0.symm ▸ hs0_mem)
  have hqZ : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
  have ht1Z : (1 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht1
  have htqZ : (t : ℤ) ≤ (q : ℤ) := by exact_mod_cast htq
  have hpZ : ((2 * q + 1 : ℕ) : ℤ) = 2 * (q : ℤ) + 1 := by push_cast; ring
  rw [hpZ] at hk
  have hk_neg : k < 0 := by nlinarith
  have hk_le : k ≤ -1 := by omega
  nlinarith

/-- **Main Integer-Interval State Data Theorem (`V49` §2.1, Unified Strict + Equality Form):**
    For every `q ≥ 2`, `p = 2q + 1`, and finite digraph `F` on `Fin n` admitting
    `D : IntervalStateData q F`:
    1. No probability law passes a strict `> 2 / p` test on `F`.
    2. Every probability law passing a weak `≥ 2 / p` test on `F` satisfies `2q + 1 ≤ n`, and
       if `n = 2q + 1` then `F ≅ baseHost q hq` and `w i = 1 / p` for all `i`. -/
theorem intervalStateData_no_strict_test_and_min_order {q : ℕ} (hq : 2 ≤ q) :
    ∀ {n : ℕ} (F : OrientedDigraph n) (_D : IntervalStateData q F) (w : Fin n → ℝ), IsProbLaw w →
      ((∀ i, 0 < w i → 2 / ((2 * q + 1 : ℕ) : ℝ) < (F.adjMat.mulVec w) i) → False) ∧
      ((∀ i, 0 < w i → 2 / ((2 * q + 1 : ℕ) : ℝ) ≤ (F.adjMat.mulVec w) i) →
        2 * q + 1 ≤ n ∧
        (n = 2 * q + 1 →
          (∃ e : Fin n ≃ Fin (2 * q + 1), ∀ u v, F.adj u v = (baseHost q hq).adj (e u) (e v)) ∧
          (∀ i, w i = 1 / ((2 * q + 1 : ℕ) : ℝ)))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro F D w hw
    set p₀ : ℕ := 2 * q + 1
    set l : ℕ := q - 1
    have hp₀_eq : (p₀ : ℤ) = 2 * (l : ℤ) + 3 := by dsimp [p₀, l]; omega
    have hfree : ¬F.hasDirectedCycleLe q := intervalStateData_not_hasDirectedCycleLe hq D
    -- Helper: dropping to ANY `m < n` with `IntervalStateData` gives `False` when `strict = true` or `n ≤ p₀`.
    have hdrop : ∀ (strict : Bool), (strict = false → n ≤ p₀) →
        ∀ (m : ℕ), m < n → ∀ (F' : OrientedDigraph m) (D' : IntervalStateData q F')
          (w' : Fin m → ℝ), IsProbLaw w' →
          (∀ i, 0 < w' i → if strict then 2 / (p₀ : ℝ) < (F'.adjMat.mulVec w') i
            else 2 / (p₀ : ℝ) ≤ (F'.adjMat.mulVec w') i) → False := by
      intro strict hle m hm F' D' w' hw' htest'
      have hih := ih m hm F' D' w' hw'
      cases strict
      · simp only [Bool.false_eq_true, ↓reduceIte] at htest'
        have := (hih.2 htest').1; have := hle rfl; omega
      · simp only [↓reduceIte] at htest'
        exact hih.1 htest'
    -- Helper: restricting `IntervalStateData` to an induced subdigraph via an embedding `emb : Fin m → Fin n`.
    have hrestrict : ∀ {m : ℕ} (emb : Fin m → Fin n), IntervalStateData q (inducedDigraph F emb) := fun emb =>
      { S := D.S
        states := fun i => D.states (emb i)
        states_nonempty := fun i => D.states_nonempty (emb i)
        lo := fun i => D.lo (emb i)
        hi := fun i => D.hi (emb i)
        lo_le_hi := fun i s hs => D.lo_le_hi (emb i) s hs
        trans := fun h => D.trans h
        trans_mem := fun {_ _} h {_} hs => D.trans_mem h hs
        shift := fun h => D.shift h
        shift_dvd := fun {_ _} h {_} hs => D.shift_dvd h hs
        window_fit := fun {_ _} h {_} hs => D.window_fit h hs
        const_after_pred := fun w s₁ s₂ h1 h2 => by
          let wF : WalkK F (q - 1) := ⟨fun k => emb (w.vert k), fun k => w.step k⟩
          have heq : ∀ (t : ℕ) (wA : WalkK (inducedDigraph F emb) t) (s : Fin D.S),
              walkTransRaw (F := inducedDigraph F emb) (fun h => D.trans h) wA s =
              walkTransRaw (F := F) D.trans ⟨fun k => emb (wA.vert k), fun k => wA.step k⟩ s := by
            intro t; induction t with
            | zero => intro _ _; rfl
            | succ t iht => intro wA s; exact iht ⟨fun k => wA.vert k.succ, fun k => wA.step k.succ⟩ _
          rw [heq, heq]
          exact D.const_after_pred wF h1 h2 }
    -- Unified core engine for `strict = true` and `strict = false ∧ n ≤ p₀`!
    have hcore : ∀ (strict : Bool), (strict = false → n ≤ p₀) →
        (∀ i, 0 < w i → if strict then 2 / (p₀ : ℝ) < (F.adjMat.mulVec w) i
          else 2 / (p₀ : ℝ) ≤ (F.adjMat.mulVec w) i) →
        (strict = true → False) ∧
        (strict = false → n = p₀ ∧
          (∃ e : Fin n ≃ Fin p₀, ∀ u v, F.adj u v = (baseHost q hq).adj (e u) (e v)) ∧
          (∀ i, w i = 1 / (p₀ : ℝ))) := by
      intro strict hle htest
      -- Step 1: Restrict to positive support (`∀ i, 0 < w i`).
      by_cases hall_pos : ∀ i : Fin n, 0 < w i
      swap
      · exfalso; push Not at hall_pos; obtain ⟨u0, hu0⟩ := hall_pos
        have hw0_u0 : w u0 = 0 := le_antisymm hu0 (hw.1 u0)
        let S : Finset (Fin n) := Finset.univ.erase u0
        have hS_card : S.card = n - 1 := by
          dsimp [S]; rw [Finset.card_erase_of_mem (Finset.mem_univ u0), Finset.card_fin]
        have hn_pos : 1 ≤ n := by have := u0.isLt; omega
        let eS : Fin S.card ≃ S := S.equivFin.symm
        let emb (i : Fin S.card) : Fin n := (eS i).1
        let F' := inducedDigraph F emb
        let w' : Fin S.card → ℝ := fun i => w (emb i)
        have hw' : IsProbLaw w' :=
          ⟨fun i => hw.1 (emb i), by
            have h1 : ∑ i : Fin S.card, w (emb i) = ∑ x ∈ S, w x := by
              rw [Equiv.sum_comp eS (fun x : S => w x.1), Finset.sum_coe_sort S w]
            rw [h1]; have := Finset.add_sum_erase Finset.univ w (Finset.mem_univ u0)
            dsimp [S]; linarith [hw.2, hw0_u0]⟩
        have hscore_eq : ∀ i : Fin S.card, (F'.adjMat.mulVec w') i = (F.adjMat.mulVec w) (emb i) := fun i => by
          have h1 : ∑ j : Fin S.card, F'.adjMat i j * w' j = ∑ x ∈ S, F.adjMat (emb i) x * w x := by
            change ∑ j : Fin S.card, F.adjMat (emb i) (emb j) * w (emb j) = _
            rw [Equiv.sum_comp eS (fun x : S => F.adjMat (emb i) x.1 * w x.1),
              Finset.sum_coe_sort S (fun x => F.adjMat (emb i) x * w x)]
          have h2 := Finset.add_sum_erase Finset.univ (fun x => F.adjMat (emb i) x * w x) (Finset.mem_univ u0)
          rw [hw0_u0, mul_zero, zero_add] at h2
          change ∑ j : Fin S.card, F'.adjMat i j * w' j = ∑ x : Fin n, F.adjMat (emb i) x * w x
          rw [h1, h2]
        exact hdrop strict hle S.card (by omega) F' (hrestrict emb) w' hw'
          (fun i hi => by rw [hscore_eq i]; exact htest (emb i) hi)
      -- Step 2: Restrict to a strongly connected terminal component (hence `n ≥ 2` and positive in/out degrees!).
      have hn_ge2 : 2 ≤ n := by
        by_contra hlt
        by_cases hn0 : n = 0
        · subst hn0; have := hw.2; simp at this
        · have hn1 : n = 1 := by omega
          subst hn1
          have ht := htest ⟨0, by omega⟩ (hall_pos ⟨0, by omega⟩)
          have hsc : (F.adjMat.mulVec w) ⟨0, by omega⟩ = 0 := by
            simp [Matrix.mulVec, dotProduct, F.adjMat_diag]
          rw [hsc] at ht
          have hp_pos : (0 : ℝ) < 2 / (p₀ : ℝ) := by positivity
          cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte] at ht <;> linarith
      by_cases hsc : ∀ u v : Fin n, ∃ k : ℕ, F.hasWalk k u v
      swap
      · exfalso; push Not at hsc; obtain ⟨u0, v0, hno⟩ := hsc
        let C : Finset (Fin n) := Finset.univ.filter fun x => ∃ k : ℕ, F.hasWalk k u0 x
        have hu0C : u0 ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, rfl⟩
        have hv0nC : v0 ∉ C := fun hm => let ⟨k, hk⟩ := (Finset.mem_filter.mp hm).2; hno k hk
        have hC_lt : C.card < n := by
          have hlt : C ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.subset_univ _, fun heq => hv0nC (heq.symm ▸ Finset.mem_univ v0)⟩
          simpa using Finset.card_lt_card hlt
        have hC_closed : ∀ u ∈ C, ∀ v : Fin n, F.adj u v = true → v ∈ C := fun u hu v huv => by
          obtain ⟨k, hwalk⟩ := (Finset.mem_filter.mp hu).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k + 1, F.hasWalk_trans hwalk ⟨v, huv, rfl⟩⟩
        let eC : Fin C.card ≃ C := C.equivFin.symm
        let emb (i : Fin C.card) : Fin n := (eC i).1
        let F' := inducedDigraph F emb
        let massC : ℝ := ∑ x ∈ C, w x
        have hmass_pos : 0 < massC := Finset.sum_pos (fun x _ => hall_pos x) ⟨u0, hu0C⟩
        have hmass_le : massC ≤ 1 := by
          rw [← hw.2]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => hw.1 x
        let w' : Fin C.card → ℝ := fun i => w (emb i) / massC
        have hw' : IsProbLaw w' :=
          ⟨fun i => div_nonneg (hw.1 _) hmass_pos.le, by
            dsimp [w']; rw [← Finset.sum_div, Equiv.sum_comp eC (fun x : C => w x.1),
              Finset.sum_coe_sort C w, div_self hmass_pos.ne']⟩
        have hscore_ge : ∀ i : Fin C.card, (F.adjMat.mulVec w) (emb i) ≤ (F'.adjMat.mulVec w') i := fun i => by
          have h1 : (F'.adjMat.mulVec w') i = (F.adjMat.mulVec w) (emb i) / massC := by
            change (∑ j : Fin C.card, F.adjMat (emb i) (emb j) * (w (emb j) / massC)) = _
            simp_rw [← mul_div_assoc, ← Finset.sum_div]
            congr 1
            rw [Equiv.sum_comp eC (fun x : C => F.adjMat (emb i) x.1 * w x.1),
              Finset.sum_coe_sort C (fun x => F.adjMat (emb i) x * w x)]
            exact Finset.sum_subset (Finset.subset_univ C) fun x _ hx => by
              have hf : F.adj (emb i) x = false := Bool.eq_false_iff.mpr fun h => hx (hC_closed _ (eC i).2 x h)
              simp [OrientedDigraph.adjMat, hf]
          rw [h1, le_div_iff₀ hmass_pos]
          have hnn : 0 ≤ (F.adjMat.mulVec w) (emb i) := by
            show 0 ≤ ∑ x : Fin n, F.adjMat (emb i) x * w x
            exact Finset.sum_nonneg fun x _ => mul_nonneg (F.adjMat_nonneg _ _) (hw.1 x)
          nlinarith
        exact hdrop strict hle C.card hC_lt F' (hrestrict emb) w' hw' fun i _ => by
          have ht := htest (emb i) (hall_pos (emb i))
          have hs := hscore_ge i
          cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte] at ht ⊢ <;> linarith
      -- Since `F` is strongly connected and `n ≥ 2`, every vertex has an out-neighbor AND an in-neighbor!
      have hout : ∀ v : Fin n, ∃ u : Fin n, F.adj v u = true := fun v => by
        let w0 : Fin n := ⟨(v.val + 1) % n, Nat.mod_lt _ (by omega)⟩
        have hne : v ≠ w0 := fun h => by
          have hv := congrArg Fin.val h; dsimp [w0] at hv
          by_cases hlt : v.val + 1 < n
          · rw [Nat.mod_eq_of_lt hlt] at hv; omega
          · have hvn : v.val + 1 = n := by omega
            rw [hvn, Nat.mod_self] at hv; omega
        obtain ⟨k, hw_walk⟩ := hsc v w0
        cases k with
        | zero => exact absurd hw_walk hne
        | succ _ => obtain ⟨u, hvu, _⟩ := hw_walk; exact ⟨u, hvu⟩
      have hin : ∀ v : Fin n, ∃ u : Fin n, F.adj u v = true := fun v => by
        let w0 : Fin n := ⟨(v.val + 1) % n, Nat.mod_lt _ (by omega)⟩
        have hne : w0 ≠ v := fun h => by
          have hv := congrArg Fin.val h; dsimp [w0] at hv
          by_cases hlt : v.val + 1 < n
          · rw [Nat.mod_eq_of_lt hlt] at hv; omega
          · have hvn : v.val + 1 = n := by omega
            rw [hvn, Nat.mod_self] at hv; omega
        obtain ⟨k, hw_walk⟩ := hsc w0 v
        have hlast : ∀ (m : ℕ) (a b : Fin n), a ≠ b → F.hasWalk m a b → ∃ u, F.adj u b = true := by
          intro m; induction m with
          | zero => intro a b hne h; exact absurd h hne
          | succ m ihm =>
              intro a b _ ⟨c, hac, hcb⟩
              by_cases hcb_eq : c = b
              · subst hcb_eq; exact ⟨a, hac⟩
              · exact ihm c b hcb_eq hcb
        exact hlast k w0 v hne hw_walk
      -- Existence of a `k`-walk ending at any `v` and starting at any `v`.
      have hex_walk_end : ∀ (k : ℕ) (v : Fin n), ∃ w : WalkK F k, w.vert ⟨k, Nat.lt_succ_self k⟩ = v := fun k => by
        induction k with
        | zero => intro v; exact ⟨⟨fun _ => v, fun i => Fin.elim0 i⟩, rfl⟩
        | succ k ih =>
            intro v; obtain ⟨u, huv⟩ := hin v; obtain ⟨w, hwu⟩ := ih u
            exact ⟨walkSnoc w (hwu.symm ▸ huv), by dsimp [walkSnoc]; rw [dite_eq_right (by omega)]⟩
      have hex_walk_start : ∀ (k : ℕ) (v : Fin n), ∃ w : WalkK F k, w.vert 0 = v := fun k => by
        induction k with
        | zero => intro v; exact ⟨⟨fun _ => v, fun i => Fin.elim0 i⟩, rfl⟩
        | succ k ih =>
            intro v; obtain ⟨u, hvu⟩ := hout v; obtain ⟨w, hwu⟩ := ih u
            exact ⟨walkCons w (hwu.symm ▸ hvu), rfl⟩
      -- Step 3: State trimming — keep only states reachable by walks of arbitrarily large length!
      let Reach (m : ℕ) (v : Fin n) (s : Fin D.S) : Prop :=
        s ∈ D.states v ∧ ∃ w : WalkK F m, w.vert ⟨m, Nat.lt_succ_self m⟩ = v ∧
          ∃ s₀ ∈ D.states (w.vert 0), D.walkTrans w s₀ = s
      have hReach_mono : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → ∀ v s, Reach m₂ v s → Reach m₁ v s := by
        intro m₁ m₂ hle
        have hstep : ∀ k v s, Reach (k + 1) v s → Reach k v s := fun k v s ⟨hsv, w, hwv, s₀, hs₀, htr⟩ =>
          ⟨hsv, ⟨fun j => w.vert j.succ, fun j => w.step j.succ⟩, hwv,
            D.trans (w.step ⟨0, Nat.zero_lt_succ k⟩) s₀, D.trans_mem _ hs₀, htr⟩
        have hdiff : ∀ d v s, Reach (m₁ + d) v s → Reach m₁ v s := fun d => by
          induction d with
          | zero => intro v s h; exact h
          | succ d ihd => intro v s h; exact ihd v s (hstep (m₁ + d) v s h)
        intro v s h; exact hdiff (m₂ - m₁) v s (by rwa [Nat.add_sub_cancel' hle])
      let trimStates (v : Fin n) : Finset (Fin D.S) := (D.states v).filter fun s => ∀ m : ℕ, Reach m v s
      have htrim_ne : ∀ v : Fin n, (trimStates v).Nonempty := fun v => by
        by_contra hemp
        have hall : ∀ s ∈ D.states v, ∃ m : ℕ, ¬Reach m v s := fun s hs => by
          by_contra hallm; push Not at hallm
          exact hemp ⟨s, Finset.mem_filter.mpr ⟨hs, hallm⟩⟩
        choose mf hmf using hall
        let M : ℕ := (D.states v).sup fun s => if hs : s ∈ D.states v then mf s hs else 0
        obtain ⟨wM, hwM⟩ := hex_walk_end M v
        obtain ⟨s0, hs0⟩ := D.states_nonempty (wM.vert 0)
        let sM : Fin D.S := D.walkTrans wM s0
        have hsM_mem : sM ∈ D.states v := hwM ▸ walkTrans_mem D wM hs0
        have hRM : Reach M v sM := ⟨hsM_mem, wM, hwM, s0, hs0, rfl⟩
        have hle_M : mf sM hsM_mem ≤ M := by
          have h := Finset.le_sup (f := fun s => if hs : s ∈ D.states v then mf s hs else 0) hsM_mem
          simpa [hsM_mem] using h
        exact hmf sM hsM_mem (hReach_mono hle_M v sM hRM)
      have htrim_sub : ∀ v, trimStates v ⊆ D.states v := fun v => Finset.filter_subset _ _
      have htrim_trans : ∀ {v u : Fin n} (h : F.adj v u = true) {s : Fin D.S},
          s ∈ trimStates v → D.trans h s ∈ trimStates u := fun {v u} h {s} hs => by
        have hsv := (Finset.mem_filter.mp hs).1
        have hRm := (Finset.mem_filter.mp hs).2
        refine Finset.mem_filter.mpr ⟨D.trans_mem h hsv, fun m => ?_⟩
        obtain ⟨_, wm, hwm, s0, hs0, htr⟩ := hRm m
        have hsn : Reach (m + 1) u (D.trans h s) :=
          ⟨D.trans_mem h hsv, walkSnoc wm (hwm.symm ▸ h), by dsimp [walkSnoc]; rw [dite_eq_right (by omega)],
            s0, hs0, by
              dsimp only [IntervalStateData.walkTrans]
              rw [walkTransRaw_snoc, ← htr]
              revert hwm; generalize wm.vert ⟨m, Nat.lt_succ_self m⟩ = a; rintro rfl; rfl⟩
        exact hReach_mono (Nat.le_succ m) u _ hsn
      have htrim_hit : ∀ (v : Fin n), ∀ s ∈ trimStates v,
          ∃ u : Fin n, ∃ h : F.adj u v = true, ∃ s' ∈ trimStates u, D.trans h s' = s := fun v s hs => by
        by_contra hno
        let P : Finset (Fin n × Fin D.S) := Finset.univ.filter fun pr =>
          ∃ h : F.adj pr.1 v = true, pr.2 ∈ D.states pr.1 ∧ D.trans h pr.2 = s
        have hnot_trim : ∀ pr ∈ P, ∃ m : ℕ, ¬Reach m pr.1 pr.2 := fun pr hpr => by
          obtain ⟨h, hmem, htr⟩ := (Finset.mem_filter.mp hpr).2
          by_contra hallm; push Not at hallm
          exact hno ⟨pr.1, h, pr.2, Finset.mem_filter.mpr ⟨hmem, hallm⟩, htr⟩
        choose mf hmf using hnot_trim
        let M : ℕ := P.sup fun pr => if hpr : pr ∈ P then mf pr hpr else 0
        obtain ⟨_, wM, hwM, s0, hs0, htr⟩ := (Finset.mem_filter.mp hs).2 (M + 1)
        let wt := walkTrunc wM
        let u : Fin n := wt.vert ⟨M, Nat.lt_succ_self M⟩
        have huv : F.adj u v = true := by
          have hs_last : F.adj u (wM.vert ⟨M + 1, Nat.lt_succ_self (M + 1)⟩) = true :=
            wM.step ⟨M, Nat.lt_succ_self M⟩
          rwa [hwM] at hs_last
        let s' : Fin D.S := D.walkTrans wt s0
        have hs'_mem : s' ∈ D.states u := walkTrans_mem D wt hs0
        have htr' : D.trans huv s' = s := by
          let he_last : F.adj (wt.vert ⟨M, Nat.lt_succ_self M⟩) (wM.vert ⟨M + 1, Nat.lt_succ_self (M + 1)⟩) = true :=
            wM.step ⟨M, Nat.lt_succ_self M⟩
          have hsn : walkSnoc wt he_last = wM := walkSnoc_trunc wM
          have h1 : D.walkTrans (walkSnoc wt he_last) s0 = s := by rw [hsn]; exact htr
          dsimp only [IntervalStateData.walkTrans] at h1
          rw [walkTransRaw_snoc D.trans wt he_last s0] at h1
          have htr_gen : ∀ (b : Fin n) (hb : b = v) (he : F.adj u b = true),
              D.trans he s' = s → D.trans huv s' = s := by
            rintro b rfl _ h; exact h
          exact htr_gen _ hwM he_last h1
        have hpr_mem : (u, s') ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hs'_mem, htr'⟩
        have hRM : Reach M u s' := ⟨hs'_mem, wt, rfl, s0, hs0, rfl⟩
        have hle_M : mf (u, s') hpr_mem ≤ M := by
          have h := Finset.le_sup (f := fun pr => if hpr : pr ∈ P then mf pr hpr else 0) hpr_mem
          simpa [hpr_mem] using h
        exact hmf (u, s') hpr_mem (hReach_mono hle_M u s' hRM)
      -- Work with the trimmed `IntervalStateData` `D1`!
      let D1 : IntervalStateData q F :=
        { S := D.S
          states := trimStates
          states_nonempty := htrim_ne
          lo := D.lo
          hi := D.hi
          lo_le_hi := fun v s hs => D.lo_le_hi v s (htrim_sub v hs)
          trans := D.trans
          trans_mem := fun {_ _} h {_} hs => htrim_trans h hs
          shift := D.shift
          shift_dvd := fun {_ _} h {_} hs => D.shift_dvd h (htrim_sub _ hs)
          window_fit := fun {_ _} h {_} hs => D.window_fit h (htrim_sub _ hs)
          const_after_pred := fun w s₁ s₂ h1 h2 => D.const_after_pred w (htrim_sub _ h1) (htrim_sub _ h2) }
      -- Define lifted hulls `hullLo v f` and `hullHi v f` for any `l`-future `f : WalkK F l` starting at `v`!
      let hullLo (v : Fin n) (f : WalkK F l) : ℤ :=
        (D1.states v).inf' (D1.states_nonempty v) fun s => D1.lo v s + D1.walkShift f s
      let hullHi (v : Fin n) (f : WalkK F l) : ℤ :=
        (D1.states v).sup' (D1.states_nonempty v) fun s => D1.hi v s + D1.walkShift f s
      have hhull_le : ∀ v (f : WalkK F l), hullLo v f ≤ hullHi v f := fun v f => by
        obtain ⟨s0, hs0⟩ := D1.states_nonempty v
        have hmid : D1.lo v s0 + D1.walkShift f s0 ≤ D1.hi v s0 + D1.walkShift f s0 := by
          linarith [D1.lo_le_hi v s0 hs0]
        exact (Finset.inf'_le (f := fun s => D1.lo v s + D1.walkShift f s) hs0).trans
          (hmid.trans (Finset.le_sup' (f := fun s => D1.hi v s + D1.walkShift f s) hs0))
      -- Step 4: Containment Exclusion (`V49` §2.1)!
      have hcont_excl : ∀ (u w0 : Fin n), u ≠ w0 → ∀ (f : WalkK F l), f.vert 0 = u →
          ∀ s0 ∈ D1.states w0, ∀ k : ℤ,
            ¬(D1.lo w0 s0 + k * (p₀ : ℤ) ≤ hullLo u f ∧ hullHi u f ≤ D1.hi w0 s0 + k * (p₀ : ℤ)) := by
        intro u w0 huw f hfu s0 hs0 k ⟨hlo_c, hhi_c⟩
        have hlo_pt : ∀ s ∈ D1.states u, D1.lo w0 s0 + k * (p₀ : ℤ) ≤ D1.lo u s + D1.walkShift f s := fun s hs =>
          hlo_c.trans (Finset.inf'_le (f := fun t => D1.lo u t + D1.walkShift f t) hs)
        have hhi_pt : ∀ s ∈ D1.states u, D1.hi u s + D1.walkShift f s ≤ D1.hi w0 s0 + k * (p₀ : ℤ) := fun s hs =>
          (Finset.le_sup' (f := fun t => D1.hi u t + D1.walkShift f t) hs).trans hhi_c
        -- Neither `w0 → u` nor `w0 → x → u` can exist!
        have hp₀_ge5 : (5 : ℤ) ≤ (p₀ : ℤ) := by dsimp [p₀]; omega
        have hwu_false : F.adj w0 u = false := Bool.eq_false_iff.mpr fun hwu => by
          let t := D1.trans hwu s0
          have ht : t ∈ D1.states u := D1.trans_mem hwu hs0
          have h1 := D1.window_fit hwu hs0
          have h2a := hlo_pt t ht; have h2b := hhi_pt t ht
          have hdvd : (p₀ : ℤ) ∣ (D1.shift hwu s0 + D1.walkShift f t - k * (p₀ : ℤ)) :=
            dvd_sub (dvd_add (D1.shift_dvd hwu hs0) (walkShift_dvd D1 f (hfu.symm ▸ ht))) (dvd_mul_left _ _)
          obtain ⟨m, hm⟩ := hdvd
          have hlo : -2 ≤ (p₀ : ℤ) * m := by linarith
          have hhi : (p₀ : ℤ) * m ≤ -1 := by linarith
          have hm_neg : m < 0 := by nlinarith
          have hm_le : m ≤ -1 := by omega
          nlinarith
        have h2path_false : ∀ x : Fin n, ¬(F.adj w0 x = true ∧ F.adj x u = true) := fun x ⟨hwx, hxu⟩ => by
          let sx := D1.trans hwx s0
          have hsx : sx ∈ D1.states x := D1.trans_mem hwx hs0
          let tu := D1.trans hxu sx
          have htu : tu ∈ D1.states u := D1.trans_mem hxu hsx
          have h1 := D1.window_fit hwx hs0
          have h2 := D1.window_fit hxu hsx
          have h3a := hlo_pt tu htu; have h3b := hhi_pt tu htu
          have hdvd : (p₀ : ℤ) ∣ (D1.shift hwx s0 + D1.shift hxu sx + D1.walkShift f tu - k * (p₀ : ℤ)) :=
            dvd_sub (dvd_add (dvd_add (D1.shift_dvd hwx hs0) (D1.shift_dvd hxu hsx))
              (walkShift_dvd D1 f (hfu.symm ▸ htu))) (dvd_mul_left _ _)
          obtain ⟨m, hm⟩ := hdvd
          have hlo : -4 ≤ (p₀ : ℤ) * m := by linarith
          have hhi : (p₀ : ℤ) * m ≤ -2 := by linarith
          have hm_neg : m < 0 := by nlinarith
          have hm_le : m ≤ -1 := by omega
          nlinarith
        -- Redirect incoming edges of `u` to `w0`, delete `u`, move `w u` to `w0`!
        let S : Finset (Fin n) := Finset.univ.erase u
        have hS_card : S.card = n - 1 := by
          dsimp [S]; rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin]
        let eS : Fin S.card ≃ S := S.equivFin.symm
        let emb (i : Fin S.card) : Fin n := (eS i).1
        let wS : Fin S.card := eS.symm ⟨w0, Finset.mem_erase.mpr ⟨huw.symm, Finset.mem_univ _⟩⟩
        have hwS : emb wS = w0 := by dsimp [emb, wS]; simp
        let F' : OrientedDigraph S.card :=
          { adj := fun i j => if j = wS then F.adj (emb i) w0 || F.adj (emb i) u else F.adj (emb i) (emb j)
            irrefl := fun i => by
              split_ifs with hj
              · subst hj; rw [hwS, F.irrefl, hwu_false]; rfl
              · exact F.irrefl (emb i)
            antisymm := fun i j hij => by
              by_cases hj : j = wS
              · subst hj; simp only [↓reduceIte] at hij
                by_cases hi : i = wS
                · subst hi; rw [hwS, F.irrefl, hwu_false] at hij; cases hij
                · simp only [hi, ↓reduceIte, hwS]; rw [Bool.or_eq_true] at hij
                  rcases hij with h1 | h2
                  · exact F.antisymm _ _ h1
                  · exact Bool.eq_false_iff.mpr fun hwi => h2path_false (emb i) ⟨hwi, h2⟩
              · simp only [hj, ↓reduceIte] at hij
                by_cases hi : i = wS
                · subst hi; simp only [↓reduceIte, hwS] at hij ⊢; rw [Bool.or_eq_false_iff]
                  exact ⟨F.antisymm _ _ hij, Bool.eq_false_iff.mpr fun hju => h2path_false (emb j) ⟨hij, hju⟩⟩
                · simp only [hi, ↓reduceIte]; exact F.antisymm _ _ hij }
        -- Build `IntervalStateData q F'`: keep old edges unchanged, give new `i → wS` edges constant `trans = s0`!
        let tr' : ∀ {i j : Fin S.card}, F'.adj i j = true → Fin D1.S → Fin D1.S := fun {i j} hij s =>
          if h1 : F.adj (emb i) (emb j) = true then D1.trans h1 s else s0
        let sh' : ∀ {i j : Fin S.card}, F'.adj i j = true → Fin D1.S → ℤ := fun {i j} hij s =>
          if h1 : F.adj (emb i) (emb j) = true then D1.shift h1 s
          else
            if h2 : F.adj (emb i) u = true then
              D1.shift h2 s + D1.walkShift f (D1.trans h2 s) - k * (p₀ : ℤ)
            else 0
        have hnew_edge : ∀ {i j : Fin S.card} (hij : F'.adj i j = true),
            F.adj (emb i) (emb j) = false → j = wS ∧ F.adj (emb i) u = true := fun {i j} hij hnf => by
          dsimp [F'] at hij; split_ifs at hij with hj
          · subst hj; rw [hwS] at hnf; simp [hnf] at hij; exact ⟨rfl, hij⟩
          · rw [hnf] at hij; cases hij
        let D' : IntervalStateData q F' :=
          { S := D1.S
            states := fun i => D1.states (emb i)
            states_nonempty := fun i => D1.states_nonempty (emb i)
            lo := fun i => D1.lo (emb i)
            hi := fun i => D1.hi (emb i)
            lo_le_hi := fun i s hs => D1.lo_le_hi (emb i) s hs
            trans := tr'
            trans_mem := fun {i j} hij {s} hs => by
              dsimp only [tr']; split_ifs with h1
              · exact D1.trans_mem h1 hs
              · have hne := hnew_edge hij (Bool.eq_false_iff.mpr h1)
                rw [hne.1, hwS]; exact hs0
            shift := sh'
            shift_dvd := fun {i j} hij {s} hs => by
              dsimp only [sh']; split_ifs with h1 h2
              · exact D1.shift_dvd h1 hs
              · exact dvd_sub (dvd_add (D1.shift_dvd h2 hs) (walkShift_dvd D1 f (hfu.symm ▸ D1.trans_mem h2 hs)))
                  (dvd_mul_left _ _)
              · exact dvd_zero _
            window_fit := fun {i j} hij {s} hs => by
              dsimp only [tr', sh']; split_ifs with h1 h2
              · exact D1.window_fit h1 hs
              · have hne := hnew_edge hij (Bool.eq_false_iff.mpr h1)
                rw [hne.1, hwS]
                have hwf := D1.window_fit h2 hs
                have hta := hlo_pt (D1.trans h2 s) (D1.trans_mem h2 hs)
                have htb := hhi_pt (D1.trans h2 s) (D1.trans_mem h2 hs)
                constructor <;> linarith
              · exfalso; exact h2 (hnew_edge hij (Bool.eq_false_iff.mpr h1)).2
            const_after_pred := fun wk {s₁ s₂} h1 h2 => by
              -- Either ALL edges of `wk` are old edges of `F` (use `D1.const_after_pred`) or one edge is new (constant `s0`)!
              by_cases hall_old : ∀ r : Fin (q - 1), F.adj (emb (wk.vert r.castSucc)) (emb (wk.vert r.succ)) = true
              · have heq_old : ∀ (t : ℕ) (wA : WalkK F' t)
                    (hold : ∀ r : Fin t, F.adj (emb (wA.vert r.castSucc)) (emb (wA.vert r.succ)) = true)
                    (s : Fin D1.S),
                    walkTransRaw tr' wA s =
                    walkTransRaw (F := F) D1.trans ⟨fun r => emb (wA.vert r), fun r => hold r⟩ s := by
                  intro t; induction t with
                  | zero => intro _ _ _; rfl
                  | succ t iht =>
                      intro wA hold s
                      have h0 : tr' (wA.step ⟨0, Nat.zero_lt_succ t⟩) s = D1.trans (hold ⟨0, Nat.zero_lt_succ t⟩) s := by
                        dsimp only [tr']; rw [dite_eq_left (hold ⟨0, Nat.zero_lt_succ t⟩)]
                      change walkTransRaw tr' ⟨fun r => wA.vert r.succ, fun r => wA.step r.succ⟩
                        (tr' (wA.step ⟨0, Nat.zero_lt_succ t⟩) s) = _
                      rw [h0, iht _ (fun r => hold r.succ)]; rfl
                rw [heq_old _ wk hall_old s₁, heq_old _ wk hall_old s₂]
                exact D1.const_after_pred ⟨fun r => emb (wk.vert r), fun r => hall_old r⟩ h1 h2
              · push Not at hall_old; obtain ⟨r0, hr0⟩ := hall_old
                have hconst_new : ∀ (t : ℕ) (wA : WalkK F' t)
                    (hex : ∃ r : Fin t, F.adj (emb (wA.vert r.castSucc)) (emb (wA.vert r.succ)) = false)
                    (a b : Fin D1.S), walkTransRaw tr' wA a = walkTransRaw tr' wA b := by
                  intro t; induction t with
                  | zero => intro _ ⟨r, _⟩; exact Fin.elim0 r
                  | succ t iht =>
                      intro wA ⟨r, hr⟩ a b
                      cases r using Fin.cases with
                      | zero =>
                          have hnf : ¬F.adj (emb (wA.vert 0)) (emb (wA.vert 1)) = true := by
                            simpa using hr
                          have ha : tr' (wA.step ⟨0, Nat.zero_lt_succ t⟩) a = s0 := by dsimp [tr']; rw [dite_eq_right hnf]
                          have hb : tr' (wA.step ⟨0, Nat.zero_lt_succ t⟩) b = s0 := by dsimp [tr']; rw [dite_eq_right hnf]
                          change walkTransRaw tr' _ (tr' (wA.step ⟨0, Nat.zero_lt_succ t⟩) a) =
                            walkTransRaw tr' _ (tr' (wA.step ⟨0, Nat.zero_lt_succ t⟩) b)
                          rw [ha, hb]
                      | succ r' =>
                          exact iht ⟨fun j => wA.vert j.succ, fun j => wA.step j.succ⟩ ⟨r', hr⟩ _ _
                exact hconst_new (q - 1) wk ⟨r0, Bool.eq_false_iff.mpr hr0⟩ s₁ s₂ }
        let w' : Fin S.card → ℝ := fun i => if i = wS then w w0 + w u else w (emb i)
        have hw' : IsProbLaw w' := by
          refine ⟨fun i => by dsimp [w']; split_ifs; linarith [hw.1 w0, hw.1 u]; exact hw.1 _, ?_⟩
          have hsum_S : ∑ i : Fin S.card, w (emb i) = 1 - w u := by
            have h1 : ∑ i : Fin S.card, w (emb i) = ∑ x ∈ S, w x := by
              rw [Equiv.sum_comp eS (fun x : S => w x.1), Finset.sum_coe_sort S w]
            rw [h1]; have := Finset.add_sum_erase Finset.univ w (Finset.mem_univ u)
            dsimp [S]; linarith [hw.2]
          have hdiff : ∑ i : Fin S.card, (w' i - w (emb i)) = w u := by
            have hpt : ∀ i : Fin S.card, w' i - w (emb i) = if i = wS then w u else 0 := fun i => by
              dsimp [w']; split_ifs with h
              · subst h; rw [hwS]; ring
              · ring
            simp only [hpt, Finset.sum_ite_eq' Finset.univ wS, Finset.mem_univ, ↓reduceIte]
          rw [Finset.sum_sub_distrib] at hdiff; linarith
        have hscore_ge : ∀ i : Fin S.card, (F.adjMat.mulVec w) (emb i) ≤ (F'.adjMat.mulVec w') i := fun i => by
          have hF_split : (F.adjMat.mulVec w) (emb i) =
              F.adjMat (emb i) u * w u + F.adjMat (emb i) w0 * w w0 +
              ∑ j ∈ Finset.univ.erase wS, F.adjMat (emb i) (emb j) * w (emb j) := by
            have h1 := Finset.add_sum_erase Finset.univ (fun x => F.adjMat (emb i) x * w x) (Finset.mem_univ u)
            have h2 : ∑ x ∈ S, F.adjMat (emb i) x * w x =
                ∑ j : Fin S.card, F.adjMat (emb i) (emb j) * w (emb j) := by
              rw [← Finset.sum_coe_sort S, ← Equiv.sum_comp eS]
            have h3 := Finset.add_sum_erase Finset.univ (fun j : Fin S.card => F.adjMat (emb i) (emb j) * w (emb j))
              (Finset.mem_univ wS)
            rw [hwS] at h3
            change ∑ x : Fin n, F.adjMat (emb i) x * w x = _; linarith
          have hF'_split : (F'.adjMat.mulVec w') i =
              F'.adjMat i wS * (w w0 + w u) +
              ∑ j ∈ Finset.univ.erase wS, F.adjMat (emb i) (emb j) * w (emb j) := by
            have h3 := Finset.add_sum_erase Finset.univ (fun j : Fin S.card => F'.adjMat i j * w' j)
              (Finset.mem_univ wS)
            have hv_w : w' wS = w w0 + w u := by simp [w']
            have hrest : ∑ j ∈ Finset.univ.erase wS, F'.adjMat i j * w' j =
                ∑ j ∈ Finset.univ.erase wS, F.adjMat (emb i) (emb j) * w (emb j) :=
              Finset.sum_congr rfl fun j hj => by
                have hne : j ≠ wS := (Finset.mem_erase.mp hj).1
                dsimp [F', w', OrientedDigraph.adjMat]; simp [hne]
            rw [hv_w, hrest] at h3
            change ∑ j : Fin S.card, F'.adjMat i j * w' j = _; exact h3.symm
          have hterm : F.adjMat (emb i) u * w u + F.adjMat (emb i) w0 * w w0 ≤ F'.adjMat i wS * (w w0 + w u) := by
            dsimp [F', OrientedDigraph.adjMat]; simp only [↓reduceIte]
            cases h1 : F.adj (emb i) w0 <;> cases h2 : F.adj (emb i) u <;> simp <;>
              linarith [hw.1 u, hw.1 w0]
          linarith
        exact hdrop strict hle S.card (by omega) F' D' w' hw' fun i _ => by
          have ht := htest (emb i) (hall_pos (emb i))
          have hs := hscore_ge i
          cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte] at ht ⊢ <;> linarith
      -- Pullback formula for `walkShift` along an incoming edge `e : u → v`!
      have hpull : ∀ {u v : Fin n} (he : F.adj u v = true) (f : WalkK F l) (hfv : f.vert 0 = v),
          let ef : WalkK F l := walkTrunc (walkCons f (hfv.symm ▸ he))
          ∃ C : ℤ, (p₀ : ℤ) ∣ C ∧ ef.vert 0 = u ∧
            ∀ s ∈ D1.states u, D1.walkShift ef s + C = D1.shift he s + D1.walkShift f (D1.trans he s) := by
        intro u v he f hfv ef
        let ffull : WalkK F (l + 1) := walkCons f (hfv.symm ▸ he)
        let he_f : F.adj (ef.vert ⟨l, Nat.lt_succ_self l⟩) (ffull.vert ⟨l + 1, Nat.lt_succ_self (l + 1)⟩) = true :=
          ffull.step ⟨l, Nat.lt_succ_self l⟩
        have hsn : walkSnoc ef he_f = ffull := walkSnoc_trunc ffull
        obtain ⟨su, hsu⟩ := D1.states_nonempty u
        have hef0 : ef.vert 0 = u := rfl
        let smid : Fin D1.S := D1.walkTrans ef su
        have hsmid_mem : smid ∈ D1.states (ef.vert ⟨l, Nat.lt_succ_self l⟩) := walkTrans_mem D1 ef (hef0.symm ▸ hsu)
        let C : ℤ := D1.shift he_f smid
        have hC_dvd : (p₀ : ℤ) ∣ C := D1.shift_dvd _ hsmid_mem
        refine ⟨C, hC_dvd, hef0, fun s hs => ?_⟩
        have hconst : D1.walkTrans ef s = smid := D1.const_after_pred ef (hef0.symm ▸ hs) (hef0.symm ▸ hsu)
        have h1 : D1.walkShift ffull s = D1.walkShift ef s + D1.shift he_f (D1.walkTrans ef s) :=
          (congrArg (fun wk => D1.walkShift wk s) hsn).symm.trans (walkShiftRaw_snoc D1.trans D1.shift ef he_f s)
        have h2 : D1.walkShift ffull s = D1.shift (hfv.symm ▸ he) s + D1.walkShift f (D1.trans (hfv.symm ▸ he) s) :=
          walkShiftRaw_cons D1.trans D1.shift f (hfv.symm ▸ he) s
        have hcast_e : ∀ {a b : Fin n} (hab : a = b) (h : F.adj u b = true),
            D1.shift (hab.symm ▸ h) s = D1.shift h s ∧ D1.trans (hab.symm ▸ h) s = D1.trans h s := by
          rintro a b rfl h; exact ⟨rfl, rfl⟩
        have hc := hcast_e hfv he
        rw [hc.1, hc.2] at h2
        rw [hconst] at h1; linarith
      -- Step 5: Opposite-Translations Contradiction (`V49` §2.1, Eq. 11)!
      have huniq_shift : ∀ (v : Fin n) (f₁ f₂ : WalkK F l), f₁.vert 0 = v → f₂.vert 0 = v →
          ∀ s₁ ∈ D1.states v, ∀ s₂ ∈ D1.states v,
            D1.walkShift f₁ s₁ - D1.walkShift f₂ s₁ = D1.walkShift f₁ s₂ - D1.walkShift f₂ s₂ := by
        by_contra hnot
        push Not at hnot
        let HasDiff (r : ℕ) : Prop :=
          ∃ (v : Fin n) (f₁ f₂ : WalkK F l), f₁.vert 0 = v ∧ f₂.vert 0 = v ∧
            (∀ t : Fin (l + 1), t.val ≤ r → f₁.vert t = f₂.vert t) ∧
            ∃ s₁ ∈ D1.states v, ∃ s₂ ∈ D1.states v,
              D1.walkShift f₁ s₁ - D1.walkShift f₂ s₁ ≠ D1.walkShift f₁ s₂ - D1.walkShift f₂ s₂
        have h0 : HasDiff 0 := by
          obtain ⟨v, f₁, f₂, h1, h2, s₁, hs1, s₂, hs2, hne⟩ := hnot
          refine ⟨v, f₁, f₂, h1, h2, fun t ht => ?_, s₁, hs1, s₂, hs2, hne⟩
          have ht0 : t = 0 := Fin.ext (Nat.eq_zero_of_le_zero ht)
          rw [ht0, h1, h2]
        have hl_false : ¬HasDiff l := by
          rintro ⟨v, f₁, f₂, _, _, hagree, s₁, _, s₂, _, hne⟩
          have hfeq : f₁ = f₂ := by
            cases f₁; cases f₂; congr 1; funext t; exact hagree t (by omega)
          subst hfeq; simp at hne
        -- Pick maximal `r < l` with `HasDiff r`!
        let Sdiff : Finset ℕ := (Finset.range l).filter HasDiff
        have hSdiff_ne : Sdiff.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp [l]; omega), h0⟩⟩
        let r : ℕ := Sdiff.max' hSdiff_ne
        have hr_mem : r ∈ Sdiff := Finset.max'_mem Sdiff hSdiff_ne
        have hr_lt : r < l := Finset.mem_range.mp (Finset.mem_filter.mp hr_mem).1
        have hr_diff : HasDiff r := (Finset.mem_filter.mp hr_mem).2
        have hr_next_false : ¬HasDiff (r + 1) := by
          by_cases hrl : r + 1 = l
          · rw [hrl]; exact hl_false
          · intro hnext
            have hm : r + 1 ∈ Sdiff := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnext⟩
            have := Finset.le_max' Sdiff (r + 1) hm; omega
        obtain ⟨v, f₁, f₂, hf1v, hf2v, hagree, s₁, hs1, s₂, hs2, hne_ex⟩ := hr_diff
        -- Every incoming edge `e : u → v` has constant `(walkShift f₁ - walkShift f₂) ∘ trans e` on `D1.states u`!
        have hpred_const : ∀ {u : Fin n} (he : F.adj u v = true),
            ∀ i₁ ∈ D1.states u, ∀ i₂ ∈ D1.states u,
              D1.walkShift f₁ (D1.trans he i₁) - D1.walkShift f₂ (D1.trans he i₁) =
              D1.walkShift f₁ (D1.trans he i₂) - D1.walkShift f₂ (D1.trans he i₂) := by
          intro u he i₁ hi1 i₂ hi2
          obtain ⟨C₁, _, hef1u, hpf1⟩ := hpull he f₁ hf1v
          obtain ⟨C₂, _, hef2u, hpf2⟩ := hpull he f₂ hf2v
          let ef₁ := walkTrunc (walkCons f₁ (hf1v.symm ▸ he))
          let ef₂ := walkTrunc (walkCons f₂ (hf2v.symm ▸ he))
          have hagree' : ∀ t : Fin (l + 1), t.val ≤ r + 1 → ef₁.vert t = ef₂.vert t := fun t ht => by
            cases t using Fin.cases with
            | zero => rfl
            | succ t' =>
                change f₁.vert t'.castSucc = f₂.vert t'.castSucc
                exact hagree t'.castSucc (by simp at ht ⊢; omega)
          have hconst : D1.walkShift ef₁ i₁ - D1.walkShift ef₂ i₁ = D1.walkShift ef₁ i₂ - D1.walkShift ef₂ i₂ := by
            by_contra hne
            exact hr_next_false ⟨u, ef₁, ef₂, hef1u, hef2u, hagree', i₁, hi1, i₂, hi2, hne⟩
          have h1a := hpf1 i₁ hi1; have h1b := hpf1 i₂ hi2
          have h2a := hpf2 i₁ hi1; have h2b := hpf2 i₂ hi2
          linarith
        -- Compute min and max of `diff s = walkShift f₁ s - walkShift f₂ s` on `D1.states v`!
        let diff (s : Fin D1.S) : ℤ := D1.walkShift f₁ s - D1.walkShift f₂ s
        obtain ⟨sQ, hsQ_mem, hsQ_min⟩ := Finset.exists_min_image (D1.states v) diff (D1.states_nonempty v)
        obtain ⟨sP, hsP_mem, hsP_max⟩ := Finset.exists_max_image (D1.states v) diff (D1.states_nonempty v)
        let dmin : ℤ := diff sQ
        have hdmin_dvd : (p₀ : ℤ) ∣ dmin :=
          dvd_sub (walkShift_dvd D1 f₁ (hf1v.symm ▸ hsQ_mem)) (walkShift_dvd D1 f₂ (hf2v.symm ▸ hsQ_mem))
        have hdiff_gt : dmin < diff sP := by
          have hle_all := hsQ_min sP hsP_mem
          by_contra hge
          have heq_mm : dmin = diff sP := le_antisymm hle_all (not_lt.mp hge)
          have hall_eq : ∀ s ∈ D1.states v, diff s = dmin := fun s hs =>
            le_antisymm (heq_mm ▸ hsP_max s hs) (hsQ_min s hs)
          exact hne_ex ((hall_eq s₁ hs1).trans (hall_eq s₂ hs2).symm)
        -- Bind `s₁, s₂` cleanly before `hdiff_gt`? Let's bind them directly:
        obtain ⟨P, eP, iP, hiP_mem, htransP⟩ := htrim_hit v sP hsP_mem
        obtain ⟨Q, eQ, iQ, hiQ_mem, htransQ⟩ := htrim_hit v sQ hsQ_mem
        have hdvd_gap : (p₀ : ℤ) ∣ (diff sP - dmin) :=
          dvd_sub (dvd_sub (walkShift_dvd D1 f₁ (hf1v.symm ▸ hsP_mem))
            (walkShift_dvd D1 f₂ (hf2v.symm ▸ hsP_mem))) hdmin_dvd
        obtain ⟨m, hm_eq⟩ := hdvd_gap
        have hm_ge1 : 1 ≤ m := by
          have hp_pos : (0 : ℤ) < (p₀ : ℤ) := by dsimp [p₀]; omega
          have hpos : 0 < (p₀ : ℤ) * m := by linarith
          nlinarith
        have hP_level : ∀ i ∈ D1.states P, diff (D1.trans eP i) = dmin + (p₀ : ℤ) * m := fun i hi => by
          have h := hpred_const eP i hi iP hiP_mem
          dsimp [diff] at h ⊢; rw [htransP] at h; linarith
        have hQ_level : ∀ i ∈ D1.states Q, diff (D1.trans eQ i) = dmin := fun i hi => by
          have h := hpred_const eQ i hi iQ hiQ_mem
          dsimp [diff] at h ⊢; rw [htransQ] at h; exact h
        -- Pull `f₁` back along `eP` and `f₂` back along `eQ`, and verify Eq. (11)!
        obtain ⟨CF, hCF_dvd, hefP0, hpfP⟩ := hpull eP f₁ hf1v
        obtain ⟨CG, hCG_dvd, hefQ0, hpfQ⟩ := hpull eQ f₂ hf2v
        let fP := walkTrunc (walkCons f₁ (hf1v.symm ▸ eP))
        let fQ := walkTrunc (walkCons f₂ (hf2v.symm ▸ eQ))
        let AF : ℤ := hullLo v f₁
        let AG : ℤ := hullLo v f₂ + dmin
        let wF : Fin n := f₁.vert ⟨l, Nat.lt_succ_self l⟩
        let wG : Fin n := f₂.vert ⟨l, Nat.lt_succ_self l⟩
        obtain ⟨sv0, hsv0⟩ := D1.states_nonempty v
        let tF : Fin D1.S := D1.walkTrans f₁ sv0
        let tG : Fin D1.S := D1.walkTrans f₂ sv0
        have htF_mem : tF ∈ D1.states wF := walkTrans_mem D1 f₁ (hf1v.symm ▸ hsv0)
        have htG_mem : tG ∈ D1.states wG := walkTrans_mem D1 f₂ (hf2v.symm ▸ hsv0)
        have hf1_tr : ∀ s ∈ D1.states v, D1.walkTrans f₁ s = tF := fun s hs =>
          D1.const_after_pred f₁ (hf1v.symm ▸ hs) (hf1v.symm ▸ hsv0)
        have hf2_tr : ∀ s ∈ D1.states v, D1.walkTrans f₂ s = tG := fun s hs =>
          D1.const_after_pred f₂ (hf2v.symm ▸ hs) (hf2v.symm ▸ hsv0)
        let sF : ℤ := D1.lo wF tF
        let eF : ℤ := D1.hi wF tF
        let sG : ℤ := D1.lo wG tG + dmin
        let eG : ℤ := D1.hi wG tG + dmin
        let Plo : ℤ := hullLo P fP + CF
        let Phi : ℤ := hullHi P fP + CF
        let Qlo : ℤ := hullLo Q fQ + CG + dmin
        let Qhi : ℤ := hullHi Q fQ + CG + dmin
        -- (11.1) `Plo ≥ AG + m * p₀ - 2`
        have h11_1 : AG + (p₀ : ℤ) * m - 2 ≤ Plo := by
          obtain ⟨i, hi_mem, hi_eq⟩ := Finset.exists_min_image (D1.states P)
            (fun i => D1.lo P i + D1.walkShift fP i) (D1.states_nonempty P)
          have hPlo_eq : Plo = D1.lo P i + D1.walkShift fP i + CF := by
            dsimp [Plo, hullLo]
            have hle1 : (D1.states P).inf' (D1.states_nonempty P) (fun s => D1.lo P s + D1.walkShift fP s) =
                D1.lo P i + D1.walkShift fP i :=
              le_antisymm (Finset.inf'_le _ hi_mem) (Finset.le_inf' _ _ hi_eq)
            rw [hle1]
          have hpull_i := hpfP i hi_mem
          have hwf := D1.window_fit eP hi_mem
          have hlev := hP_level i hi_mem
          have hAG_le : AG ≤ D1.lo v (D1.trans eP i) + D1.walkShift f₂ (D1.trans eP i) + dmin := by
            have := Finset.inf'_le (f := fun s => D1.lo v s + D1.walkShift f₂ s) (D1.trans_mem eP hi_mem)
            dsimp [AG, hullLo]; linarith
          dsimp [diff] at hlev; linarith
        -- (11.2) `sG ≤ AG + 2 * l`
        have h11_2 : sG ≤ AG + 2 * (l : ℤ) := by
          obtain ⟨s, hs_mem, hs_eq⟩ := Finset.exists_min_image (D1.states v)
            (fun s => D1.lo v s + D1.walkShift f₂ s) (D1.states_nonempty v)
          have hAG_eq : AG = D1.lo v s + D1.walkShift f₂ s + dmin := by
            dsimp [AG, hullLo]
            have : (D1.states v).inf' (D1.states_nonempty v) (fun s => D1.lo v s + D1.walkShift f₂ s) =
                D1.lo v s + D1.walkShift f₂ s :=
              le_antisymm (Finset.inf'_le _ hs_mem) (Finset.le_inf' _ _ hs_eq)
            rw [this]
          have hwf := (walkShift_window_fit D1 f₂ (hf2v.symm ▸ hs_mem)).1
          rw [hf2v, hf2_tr s hs_mem] at hwf; dsimp [sG]; linarith
        -- (11.3) `Qhi + 1 + l ≤ eG`
        have h11_3 : Qhi + 1 + (l : ℤ) ≤ eG := by
          obtain ⟨i, hi_mem, hi_eq⟩ := Finset.exists_max_image (D1.states Q)
            (fun i => D1.hi Q i + D1.walkShift fQ i) (D1.states_nonempty Q)
          have hQhi_eq : Qhi = D1.hi Q i + D1.walkShift fQ i + CG + dmin := by
            dsimp [Qhi, hullHi]
            have : (D1.states Q).sup' (D1.states_nonempty Q) (fun s => D1.hi Q s + D1.walkShift fQ s) =
                D1.hi Q i + D1.walkShift fQ i :=
              le_antisymm (Finset.sup'_le _ _ hi_eq) (Finset.le_sup' (f := fun s => D1.hi Q s + D1.walkShift fQ s) hi_mem)
            rw [this]
          have hpull_i := hpfQ i hi_mem
          have hwf1 := (D1.window_fit eQ hi_mem).2
          have hs2 : D1.trans eQ i ∈ D1.states (f₂.vert 0) := by rw [hf2v]; exact D1.trans_mem eQ hi_mem
          have hwf2 := (walkShift_window_fit D1 f₂ hs2).2
          rw [hf2v, hf2_tr _ (D1.trans_mem eQ hi_mem)] at hwf2
          dsimp [eG]; linarith
        -- (11.4) `AF - 2 ≤ Qlo`
        have h11_4 : AF - 2 ≤ Qlo := by
          obtain ⟨i, hi_mem, hi_eq⟩ := Finset.exists_min_image (D1.states Q)
            (fun i => D1.lo Q i + D1.walkShift fQ i) (D1.states_nonempty Q)
          have hQlo_eq : Qlo = D1.lo Q i + D1.walkShift fQ i + CG + dmin := by
            dsimp [Qlo, hullLo]
            have : (D1.states Q).inf' (D1.states_nonempty Q) (fun s => D1.lo Q s + D1.walkShift fQ s) =
                D1.lo Q i + D1.walkShift fQ i :=
              le_antisymm (Finset.inf'_le _ hi_mem) (Finset.le_inf' _ _ hi_eq)
            rw [this]
          have hpull_i := hpfQ i hi_mem
          have hwf := (D1.window_fit eQ hi_mem).1
          have hlev := hQ_level i hi_mem
          have hAF_le : AF ≤ D1.lo v (D1.trans eQ i) + D1.walkShift f₁ (D1.trans eQ i) :=
            Finset.inf'_le (f := fun s => D1.lo v s + D1.walkShift f₁ s) (D1.trans_mem eQ hi_mem)
          dsimp [diff] at hlev; linarith
        -- (11.5) `sF ≤ AF + 2 * l`
        have h11_5 : sF ≤ AF + 2 * (l : ℤ) := by
          obtain ⟨s, hs_mem, hs_eq⟩ := Finset.exists_min_image (D1.states v)
            (fun s => D1.lo v s + D1.walkShift f₁ s) (D1.states_nonempty v)
          have hAF_eq : AF = D1.lo v s + D1.walkShift f₁ s := by
            dsimp [AF, hullLo]
            exact le_antisymm (Finset.inf'_le _ hs_mem) (Finset.le_inf' _ _ hs_eq)
          have hwf := (walkShift_window_fit D1 f₁ (hf1v.symm ▸ hs_mem)).1
          rw [hf1v, hf1_tr s hs_mem] at hwf; dsimp [sF]; linarith
        -- (11.6) `Phi + 1 + l ≤ eF`
        have h11_6 : Phi + 1 + (l : ℤ) ≤ eF := by
          obtain ⟨i, hi_mem, hi_eq⟩ := Finset.exists_max_image (D1.states P)
            (fun i => D1.hi P i + D1.walkShift fP i) (D1.states_nonempty P)
          have hPhi_eq : Phi = D1.hi P i + D1.walkShift fP i + CF := by
            dsimp [Phi, hullHi]
            have : (D1.states P).sup' (D1.states_nonempty P) (fun s => D1.hi P s + D1.walkShift fP s) =
                D1.hi P i + D1.walkShift fP i :=
              le_antisymm (Finset.sup'_le _ _ hi_eq) (Finset.le_sup' (f := fun s => D1.hi P s + D1.walkShift fP s) hi_mem)
            rw [this]
          have hpull_i := hpfP i hi_mem
          have hwf1 := (D1.window_fit eP hi_mem).2
          have hs1 : D1.trans eP i ∈ D1.states (f₁.vert 0) := by rw [hf1v]; exact D1.trans_mem eP hi_mem
          have hwf2 := (walkShift_window_fit D1 f₁ hs1).2
          rw [hf1v, hf1_tr _ (D1.trans_mem eP hi_mem)] at hwf2
          dsimp [eF]; linarith
        -- Distinctness `P ≠ wG` and `Q ≠ wF` via `q`-freeness!
        have hwalk_to_hasWalk : ∀ {t : ℕ} (wk : WalkK F t), F.hasWalk t (wk.vert 0) (wk.vert ⟨t, Nat.lt_succ_self t⟩) := by
          intro t; induction t with
          | zero => intro wk; rfl
          | succ t iht =>
              intro wk
              exact ⟨wk.vert ⟨1, by omega⟩, wk.step ⟨0, Nat.zero_lt_succ t⟩,
                iht ⟨fun k => wk.vert k.succ, fun k => wk.step k.succ⟩⟩
        have hP_ne_wG : P ≠ wG := fun heq => by
          have hwG : F.hasWalk (l + 1) P wG := ⟨v, eP, hf2v ▸ hwalk_to_hasWalk f₂⟩
          rw [← heq] at hwG
          exact hfree ⟨l + 1, by omega, by dsimp [l]; omega, P, hwG⟩
        have hQ_ne_wF : Q ≠ wF := fun heq => by
          have hwF : F.hasWalk (l + 1) Q wF := ⟨v, eQ, hf1v ▸ hwalk_to_hasWalk f₁⟩
          rw [← heq] at hwF
          exact hfree ⟨l + 1, by omega, by dsimp [l]; omega, Q, hwF⟩
        -- Apply containment exclusion to `(P, wG)` and `(Q, wF)`!
        obtain ⟨kmin, hkmin⟩ := hdmin_dvd
        obtain ⟨kCF, hkCF⟩ := hCF_dvd
        obtain ⟨kCG, hkCG⟩ := hCG_dvd
        have hP_hi_gt : eG + (m - 1) * (p₀ : ℤ) + 1 ≤ Phi := by
          by_contra hle_c
          have hlo_ok : D1.lo wG tG + (kmin + (m - 1) - kCF) * (p₀ : ℤ) ≤ hullLo P fP := by
            have h1 : sG + (m - 1) * (p₀ : ℤ) < Plo := by
              have hmul : (p₀ : ℤ) * m - (m - 1) * (p₀ : ℤ) = (p₀ : ℤ) := by ring
              linarith [h11_1, h11_2, hp₀_eq, hmul]
            have hmul2 : (kmin + (m - 1) - kCF) * (p₀ : ℤ) = dmin + (m - 1) * (p₀ : ℤ) - CF := by
              rw [hkmin, hkCF]; ring
            dsimp only [sG, Plo] at h1; linarith
          have hhi_ok : hullHi P fP ≤ D1.hi wG tG + (kmin + (m - 1) - kCF) * (p₀ : ℤ) := by
            have hmul2 : (kmin + (m - 1) - kCF) * (p₀ : ℤ) = dmin + (m - 1) * (p₀ : ℤ) - CF := by
              rw [hkmin, hkCF]; ring
            dsimp only [eG, Phi] at hle_c; linarith
          exact hcont_excl P wG hP_ne_wG fP hefP0 tG htG_mem (kmin + (m - 1) - kCF) ⟨hlo_ok, hhi_ok⟩
        have hQ_hi_gt : eF - (p₀ : ℤ) + 1 ≤ Qhi := by
          by_contra hle_c
          have hlo_ok : D1.lo wF tF + (-1 - kCG - kmin) * (p₀ : ℤ) ≤ hullLo Q fQ := by
            have h1 : sF - (p₀ : ℤ) < Qlo := by linarith [h11_4, h11_5, hp₀_eq]
            have hmul2 : (-1 - kCG - kmin) * (p₀ : ℤ) = -(p₀ : ℤ) - CG - dmin := by
              rw [hkCG, hkmin]; ring
            dsimp only [sF, Qlo] at h1; linarith
          have hhi_ok : hullHi Q fQ ≤ D1.hi wF tF + (-1 - kCG - kmin) * (p₀ : ℤ) := by
            have hmul2 : (-1 - kCG - kmin) * (p₀ : ℤ) = -(p₀ : ℤ) - CG - dmin := by
              rw [hkCG, hkmin]; ring
            dsimp only [eF, Qhi] at hle_c; linarith
          exact hcont_excl Q wF hQ_ne_wF fQ hefQ0 tF htF_mem (-1 - kCG - kmin) ⟨hlo_ok, hhi_ok⟩
        -- Final contradiction: `0 ≥ 2 * (l + 2) + (m - 2) * p₀ = (m - 1) * p₀ + 1 ≥ 1`!
        have hm_nonneg : 0 ≤ (m - 1) * (p₀ : ℤ) := mul_nonneg (by omega) (by positivity)
        linarith [h11_3, h11_6, hP_hi_gt, hQ_hi_gt, hp₀_eq, hm_nonneg]
      -- Step 6: Unique lifted hull `[a v, b v]` per vertex -> invoke `singleInterval_no_strict_test_and_min_order`!
      choose fref hfref using hex_walk_start l
      let a : Fin n → ℤ := fun v => hullLo v (fref v)
      let b : Fin n → ℤ := fun v => hullHi v (fref v)
      have hab : ∀ v, a v ≤ b v := fun v => hhull_le v (fref v)
      have hedge : ∀ u v : Fin n, F.adj u v = true →
          ∃ k : ℤ, a v - 2 ≤ a u + k * (p₀ : ℤ) ∧ b u + k * (p₀ : ℤ) ≤ b v - 1 := fun u v huv => by
        obtain ⟨C, hCdvd, hef0, hpf⟩ := hpull huv (fref v) (hfref v)
        let ef := walkTrunc (walkCons (fref v) ((hfref v).symm ▸ huv))
        obtain ⟨su0, hsu0⟩ := D1.states_nonempty u
        let K : ℤ := D1.walkShift ef su0 - D1.walkShift (fref u) su0
        have hKdvd : (p₀ : ℤ) ∣ K :=
          dvd_sub (walkShift_dvd D1 ef (hef0.symm ▸ hsu0)) (walkShift_dvd D1 (fref u) ((hfref u).symm ▸ hsu0))
        have hK_all : ∀ s ∈ D1.states u, D1.walkShift ef s = D1.walkShift (fref u) s + K := fun s hs => by
          have := huniq_shift u ef (fref u) hef0 (hfref u) s hs su0 hsu0
          dsimp [K]; linarith
        obtain ⟨k, hk⟩ := dvd_add hKdvd hCdvd
        refine ⟨k, ?_, ?_⟩
        · obtain ⟨s, hs_mem, hs_min⟩ := Finset.exists_min_image (D1.states u)
            (fun s => D1.lo u s + D1.walkShift (fref u) s) (D1.states_nonempty u)
          have hau : a u = D1.lo u s + D1.walkShift (fref u) s :=
            le_antisymm (Finset.inf'_le _ hs_mem) (Finset.le_inf' _ _ hs_min)
          have hav : a v ≤ D1.lo v (D1.trans huv s) + D1.walkShift (fref v) (D1.trans huv s) :=
            Finset.inf'_le (f := fun t => D1.lo v t + D1.walkShift (fref v) t) (D1.trans_mem huv hs_mem)
          have hwf := (D1.window_fit huv hs_mem).1
          have h1 := hpf s hs_mem; have h2 := hK_all s hs_mem
          nlinarith
        · obtain ⟨s, hs_mem, hs_max⟩ := Finset.exists_max_image (D1.states u)
            (fun s => D1.hi u s + D1.walkShift (fref u) s) (D1.states_nonempty u)
          have hbu : b u = D1.hi u s + D1.walkShift (fref u) s :=
            le_antisymm (Finset.sup'_le _ _ hs_max)
              (Finset.le_sup' (f := fun t => D1.hi u t + D1.walkShift (fref u) t) hs_mem)
          have hbv : D1.hi v (D1.trans huv s) + D1.walkShift (fref v) (D1.trans huv s) ≤ b v :=
            Finset.le_sup' (f := fun t => D1.hi v t + D1.walkShift (fref v) t) (D1.trans_mem huv hs_mem)
          have hwf := (D1.window_fit huv hs_mem).2
          have h1 := hpf s hs_mem; have h2 := hK_all s hs_mem
          nlinarith
      have hsi := singleInterval_no_strict_test_and_min_order hq n F a b hab hedge w hw
      constructor
      · intro hst; subst hst; exact hsi.1 (fun i hi => by simpa [p₀] using htest i hi)
      · intro hst; subst hst; exact hsi.2 (hle rfl) (fun i hi => by simpa [p₀] using htest i hi)
    -- Package final strict + weak conclusions!
    refine ⟨fun hst => (hcore true (fun h => by cases h) (fun i hi => by simpa [p₀] using hst i hi)).1 rfl, fun hwk => ?_⟩
    by_cases hgt : p₀ < n
    · exact ⟨by omega, fun heq => absurd heq (by omega)⟩
    · have hle : n ≤ p₀ := by omega
      have hres := (hcore false (fun _ => hle) (fun i hi => by simpa [p₀] using hwk i hi)).2 rfl
      exact ⟨by omega, fun _ => hres.2⟩

/-! ### Part 4 — Walk Colorings, Long-Prefix Winding, Depth `k ≤ 2q - 1` Breach, & Sharpened Word Bound -/

/-- General strict-test reversal duality (`V49` §3.2): for any digraph `F` and `b > 0`,
    `F` passes a strict `b`-test iff `F.rev` passes a strict `b`-test! -/
theorem passesStrictTest_iff_rev {n : ℕ} (F : OrientedDigraph n) {b : ℝ} (hb : 0 < b) :
    (∃ w : Fin n → ℝ, PassesStrictTest F.adjMat b w) ↔
    (∃ w : Fin n → ℝ, PassesStrictTest F.rev.adjMat b w) := by
  have hdir : ∀ (G : OrientedDigraph n), (∃ w, PassesStrictTest G.adjMat b w) →
      ∃ w, PassesStrictTest G.rev.adjMat b w := by
    rintro G ⟨w, hw⟩
    obtain ⟨S, hS_ne, hmin⟩ := exists_minimal_strict_support G hw
    have hS_pos : 0 < S.card := Finset.Nonempty.card_pos hS_ne
    let eS : Fin S.card ≃ S := S.equivFin.symm
    let emb : Fin S.card → Fin n := fun i => (eS i).1
    let DS := inducedDigraph G emb
    have hprops := minimalStrictSupport_zeroDiag_properties (q := 2) hS_pos DS hb hmin
    have hA_unit : IsUnit DS.adjMat.det := hprops.2.1
    have hAT_unit : IsUnit DS.adjMat.transpose.det := by rwa [Matrix.det_transpose]
    let p := DS.adjMat.transpose⁻¹.mulVec (fun _ => 1)
    have hp_pos : ∀ i, 0 < p i := hprops.2.2.2.1
    have hAp : ∀ j, (DS.adjMat.transpose.mulVec p) j = 1 := fun j => by
      dsimp [p]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hAT_unit, Matrix.one_mulVec]
    have hs_lt : ∑ i, p i < 1 / b := by
      have h1 := hprops.2.2.2.2.1
      rw [h1.2.1]; exact h1.2.2
    set s : ℝ := ∑ i, p i
    have hs_pos : 0 < s := Finset.sum_pos (fun i _ => hp_pos i) ⟨⟨0, hS_pos⟩, Finset.mem_univ _⟩
    let w' : Fin n → ℝ := fun u => if hu : u ∈ S then p (eS.symm ⟨u, hu⟩) / s else 0
    refine ⟨w', ⟨fun u => by dsimp [w']; split_ifs; exact div_nonneg (hp_pos _).le hs_pos.le; rfl, ?_⟩, ?_⟩
    · calc ∑ u : Fin n, w' u = ∑ u ∈ S, w' u :=
              (Finset.sum_subset (Finset.subset_univ S) fun u _ hu => by dsimp [w']; simp [hu]).symm
        _ = ∑ i : Fin S.card, p i / s := by
              rw [← Finset.sum_coe_sort S w', ← Equiv.sum_comp eS]
              exact Finset.sum_congr rfl fun i _ => by dsimp [w']; simp [(eS i).2]
        _ = 1 := by rw [← Finset.sum_div, div_self hs_pos.ne']
    · intro u hu
      have huS : u ∈ S := by
        by_contra hnot; dsimp [w'] at hu; rw [dite_eq_right hnot] at hu; linarith
      let i0 : Fin S.card := eS.symm ⟨u, huS⟩
      have hi0 : emb i0 = u := by dsimp [emb, i0]; simp
      have hge : 1 / s ≤ (G.rev.adjMat.mulVec w') u := by
        have h1 : (DS.adjMat.transpose.mulVec p) i0 / s = 1 / s := by rw [hAp i0]
        have h2 : (G.rev.adjMat.mulVec w') u = (DS.adjMat.transpose.mulVec p) i0 / s := by
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
          rw [← Finset.sum_subset (Finset.subset_univ S) fun v _ hv => by dsimp [w']; simp [hv]]
          rw [← Finset.sum_coe_sort S (fun v => G.rev.adjMat u v * w' v), ← Equiv.sum_comp eS, Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hwj : w' (eS j).1 = p j / s := by
            simp only [w', (eS j).2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
          rw [hwj]
          have hadj : G.rev.adjMat u (eS j).1 = DS.adjMat j i0 := by
            rw [← hi0]; rfl
          rw [hadj]; ring
        rw [h2, h1]
      have hlt : b < 1 / s := by
        rw [lt_div_iff₀ hs_pos]
        have := (lt_div_iff₀ hb).mp hs_lt; linarith
      linarith
  exact ⟨hdir F, fun h => hdir F.rev h⟩

/-- Two `k`-walks in `F` form a one-edge shift (`IsWalkShift w₁ w₂`) if there is a `(k + 1)`-walk
    whose prefix is `w₁` and suffix is `w₂` (works uniformly for ALL `k ≥ 0`!). -/
def IsWalkShift {n k : ℕ} {F : OrientedDigraph n} (w₁ w₂ : WalkK F k) : Prop :=
  ∃ w : WalkK F (k + 1),
    (∀ i : Fin (k + 1), w₁.vert i = w.vert i.castSucc) ∧
    (∀ i : Fin (k + 1), w₂.vert i = w.vert i.succ)

/-- A map `c : WalkK F k → Fin m` is a `k`-walk homomorphism into `G` if every one-edge shift
    maps to an arc of `G`. -/
def IsWalkHom {n m : ℕ} (F : OrientedDigraph n) (G : OrientedDigraph m) (k : ℕ)
    (c : WalkK F k → Fin m) : Prop :=
  ∀ w₁ w₂ : WalkK F k, IsWalkShift w₁ w₂ → G.adj (c w₁) (c w₂) = true

/-- **Exact Iterated Line-Graph / Host-Tower Adjunction for ALL `k ≥ 0` (`V48` §1, `V49` §4.1):**
    `F → hostTower q hq k` iff `L^k(F) → baseHost q hq` (expressed uniformly via `IsWalkHom`). -/
theorem hom_hostTower_iff_isWalkHom {n q : ℕ} (hq : 2 ≤ q) (F : OrientedDigraph n) (k : ℕ) :
    Nonempty (DigraphHom F (hostTower q hq k)) ↔
    ∃ c : WalkK F k → Fin (2 * q + 1), IsWalkHom F (baseHost q hq) k c := by
  have hgen : ∀ (t : ℕ) {n' : ℕ} (H : OrientedDigraph n'),
      Nonempty (DigraphHom H (hostTower q hq t)) ↔
      ∃ c : WalkK H t → Fin (2 * q + 1), IsWalkHom H (baseHost q hq) t c := by
    intro t; induction t with
    | zero =>
        intro n' H
        change Nonempty (DigraphHom H (baseHost q hq)) ↔ _
        constructor
        · rintro ⟨φ⟩
          refine ⟨fun w => φ.map (w.vert 0), fun w₁ w₂ ⟨w, h1, h2⟩ => ?_⟩
          dsimp only; rw [h1 0, h2 0]; exact φ.map_adj _ _ (w.step ⟨0, Nat.zero_lt_one⟩)
        · rintro ⟨c, hc⟩
          refine ⟨{ map := fun u => c ⟨fun _ => u, fun i => Fin.elim0 i⟩
                    map_adj := fun u v huv =>
                      hc ⟨fun _ => u, fun i => Fin.elim0 i⟩ ⟨fun _ => v, fun i => Fin.elim0 i⟩
                        ⟨⟨fun i => if i.val = 0 then u else v,
                          fun i => by fin_cases i; simpa using huv⟩,
                        fun i => by fin_cases i; rfl, fun i => by fin_cases i; rfl⟩ }⟩
    | succ t iht =>
        intro n' H
        -- Step 1: `DigraphHom H (bicliqueAdj G_t)` ↔ `DigraphHom (lineDigraph H) G_t`.
        have hstep1 : Nonempty (DigraphHom H (hostTower q hq (t + 1))) ↔
            Nonempty (DigraphHom (lineDigraph H) (hostTower q hq t)) :=
          (lineDigraph_hom_iff_bicliqueAdj_hom H (hostTower q hq t)).symm
        -- Step 2: `IsWalkHom (lineDigraph H) G_0 t` ↔ `IsWalkHom H G_0 (t + 1)` via `WalkK H (m+1) ≃ WalkK (lineDigraph H) m`!
        let eA : Fin (arcCard H) ≃ ArcType H := (Fintype.equivFin (ArcType H)).symm
        let toLine {m : ℕ} (w : WalkK H (m + 1)) : WalkK (lineDigraph H) m :=
          { vert := fun i => eA.symm ⟨(w.vert i.castSucc, w.vert i.succ), w.step i⟩
            step := fun i => by
              unfold lineDigraph; rw [decide_eq_true_iff]
              change (eA (eA.symm ⟨(w.vert i.castSucc.castSucc, w.vert i.castSucc.succ), w.step i.castSucc⟩)).1.2 =
                (eA (eA.symm ⟨(w.vert i.succ.castSucc, w.vert i.succ.succ), w.step i.succ⟩)).1.1
              rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl }
        let ofLine {m : ℕ} (w : WalkK (lineDigraph H) m) : WalkK H (m + 1) :=
          { vert := fun i =>
              if h : i.val < m + 1 then (eA (w.vert ⟨i.val, h⟩)).1.1
              else (eA (w.vert ⟨m, Nat.lt_succ_self m⟩)).1.2
            step := fun i => by
              by_cases h1 : i.val + 1 < m + 1
              · simp only [Fin.val_castSucc, Fin.val_succ, show i.val < m + 1 by omega, h1, ↓reduceDIte]
                have hst := w.step ⟨i.val, by omega⟩
                unfold lineDigraph at hst; rw [decide_eq_true_iff] at hst
                have hcs : (⟨i.val, by omega⟩ : Fin m).castSucc = ⟨i.val, by omega⟩ := rfl
                have hsc : (⟨i.val, by omega⟩ : Fin m).succ = ⟨i.val + 1, h1⟩ := Fin.ext (by simp)
                rw [hcs, hsc] at hst
                change H.adj (eA (w.vert ⟨i.val, _⟩)).1.1 (eA (w.vert ⟨i.val + 1, h1⟩)).1.1 = true
                rw [← hst]; exact (eA (w.vert ⟨i.val, by omega⟩)).2
              · have hit : i.val = m := by omega
                simp only [Fin.val_castSucc, Fin.val_succ, hit, show m < m + 1 by omega,
                  show ¬(m + 1 < m + 1) by omega, ↓reduceDIte]
                exact (eA (w.vert ⟨m, Nat.lt_succ_self m⟩)).2 }
        have hleft : ∀ {m : ℕ} (w : WalkK H (m + 1)), ofLine (toLine w) = w := fun {m} w => by
          apply WalkK.ext; funext i; dsimp [ofLine, toLine]
          by_cases hi : i.val < m + 1
          · simp only [hi, ↓reduceDIte, Equiv.apply_symm_apply]
          · have hit : i.val = m + 1 := by omega
            simp only [hi, ↓reduceDIte, Equiv.apply_symm_apply]
            congr 1; exact Fin.ext hit.symm
        have hright : ∀ {m : ℕ} (w : WalkK (lineDigraph H) m), toLine (ofLine w) = w := fun {m} w => by
          apply WalkK.ext; funext i; dsimp [toLine, ofLine]
          apply eA.injective; rw [Equiv.apply_symm_apply]; apply Subtype.ext; apply Prod.ext
          · simp [i.isLt]
          · by_cases h1 : i.val + 1 < m + 1
            · simp only [h1, ↓reduceDIte]
              have hst := w.step ⟨i.val, by omega⟩
              unfold lineDigraph at hst; rw [decide_eq_true_iff] at hst
              exact hst.symm
            · have hit : i.val = m := by omega
              simp only [h1, ↓reduceDIte]
              have : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hit
              rw [this]
        have hsh_iff : ∀ w₁ w₂ : WalkK H (t + 1),
            IsWalkShift w₁ w₂ ↔ IsWalkShift (toLine w₁) (toLine w₂) := fun w₁ w₂ => by
          constructor
          · rintro ⟨w, h1, h2⟩
            refine ⟨toLine w, fun i => ?_, fun i => ?_⟩
            · dsimp [toLine]; apply congrArg eA.symm; apply Subtype.ext; apply Prod.ext
              · exact h1 i.castSucc
              · exact h1 i.succ
            · dsimp [toLine]; apply congrArg eA.symm; apply Subtype.ext; apply Prod.ext
              · exact h2 i.castSucc
              · exact h2 i.succ
          · rintro ⟨w, h1, h2⟩
            refine ⟨ofLine w, fun i => ?_, fun i => ?_⟩
            · have heq := hleft w₁; rw [← heq]; dsimp [ofLine]
              by_cases hi : i.val < t + 1
              · simp only [hi, show i.val < t + 2 by omega, ↓reduceDIte]
                exact congrArg (fun a => (eA a).1.1) (h1 ⟨i.val, hi⟩)
              · have hit : i.val = t + 1 := by omega
                simp only [hi, show i.val < t + 2 by omega, ↓reduceDIte]
                have hst := w.step ⟨t, Nat.lt_succ_self t⟩
                unfold lineDigraph at hst; rw [decide_eq_true_iff] at hst
                have he1 := congrArg (fun a => (eA a).1.2) (h1 ⟨t, Nat.lt_succ_self t⟩)
                have hcs : (⟨t, Nat.lt_succ_self t⟩ : Fin (t + 1)).castSucc = ⟨t, by omega⟩ := rfl
                have hsc : (⟨t, Nat.lt_succ_self t⟩ : Fin (t + 1)).succ = ⟨i.val, by omega⟩ := Fin.ext (by simp [hit])
                rw [hcs, hsc] at hst; exact he1.trans hst
            · have heq := hleft w₂; rw [← heq]; dsimp [ofLine]
              by_cases hi : i.val < t + 1
              · simp only [hi, show i.val + 1 < t + 2 by omega, ↓reduceDIte]
                exact congrArg (fun a => (eA a).1.1) (h2 ⟨i.val, hi⟩)
              · have hit : i.val = t + 1 := by omega
                simp only [hi, show ¬(i.val + 1 < t + 2) by omega, ↓reduceDIte]
                exact congrArg (fun a => (eA a).1.2) (h2 ⟨t, Nat.lt_succ_self t⟩)
        rw [hstep1, iht (lineDigraph H)]
        constructor
        · rintro ⟨c, hc⟩
          exact ⟨fun w => c (toLine w), fun w₁ w₂ hsh => hc _ _ ((hsh_iff w₁ w₂).mp hsh)⟩
        · rintro ⟨c, hc⟩
          refine ⟨fun w => c (ofLine w), fun w₁ w₂ hsh => hc _ _ ((hsh_iff _ _).mpr ?_)⟩
          rwa [hright w₁, hright w₂]
  exact hgen k F

/-- Forward step `∈ {1, 2}` between two adjacent colors in `baseHost q hq`. -/
def circleStep (q : ℕ) (a b : Fin (2 * q + 1)) : ℤ :=
  if (b.val + (2 * q + 1) - a.val) % (2 * q + 1) = 1 then 1 else 2

lemma circleStep_bounds (q : ℕ) (a b : Fin (2 * q + 1)) :
    1 ≤ circleStep q a b ∧ circleStep q a b ≤ 2 := by
  unfold circleStep; split_ifs <;> omega

lemma circleStep_mod {q : ℕ} (hq : 2 ≤ q) {a b : Fin (2 * q + 1)}
    (hab : (baseHost q hq).adj a b = true) :
    ((2 * q + 1 : ℕ) : ℤ) ∣ ((b.val : ℤ) - (a.val : ℤ) - circleStep q a b) := by
  unfold baseHost at hab; rw [decide_eq_true_iff] at hab
  unfold circleStep
  have ha := a.isLt; have hb := b.isLt
  have hmod : ((((b.val + (2 * q + 1) - a.val) % (2 * q + 1) : ℕ) : ℤ)) =
      ((b.val : ℤ) - (a.val : ℤ)) % ((2 * q + 1 : ℕ) : ℤ) := by
    rw [Int.natCast_emod, Nat.cast_sub (by omega), Nat.cast_add]
    rw [show (b.val : ℤ) + ((2 * q + 1 : ℕ) : ℤ) - (a.val : ℤ) =
      ((b.val : ℤ) - (a.val : ℤ)) + ((2 * q + 1 : ℕ) : ℤ) by ring, Int.add_emod_right]
  rcases hab with h1 | h2
  · simp only [h1, ↓reduceIte]
    refine Int.dvd_of_emod_eq_zero ?_
    rw [Int.sub_emod, ← hmod, h1]; simp
  · simp only [show ¬(b.val + (2 * q + 1) - a.val) % (2 * q + 1) = 1 by omega, ↓reduceIte]
    refine Int.dvd_of_emod_eq_zero ?_
    rw [Int.sub_emod, ← hmod, h2]; simp

/-- Sliding `k`-window at offset `j ∈ Fin (k + 1)` inside the concatenation `h · f` (`h.vert k = f.vert 0`). -/
def slideWindow {n k : ℕ} {F : OrientedDigraph n}
    (h f : WalkK F k) (hmid : h.vert ⟨k, Nat.lt_succ_self k⟩ = f.vert 0) (j : Fin (k + 1)) : WalkK F k where
  vert := fun i => (walkAppend h f hmid).vert ⟨j.val + i.val, by omega⟩
  step := fun i => by
    have hs := (walkAppend h f hmid).step ⟨j.val + i.val, by omega⟩
    have h1 : (⟨j.val + i.val, by omega⟩ : Fin (k + k)).castSucc = ⟨j.val + i.val, by omega⟩ := rfl
    have h2 : (⟨j.val + i.val, by omega⟩ : Fin (k + k)).succ = ⟨j.val + (i.val + 1), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rwa [h1, h2] at hs

private lemma slideWindow_zero {n k : ℕ} {F : OrientedDigraph n}
    (h f : WalkK F k) (hmid : h.vert ⟨k, Nat.lt_succ_self k⟩ = f.vert 0) :
    slideWindow h f hmid 0 = h := by
  apply WalkK.ext; funext i; dsimp [slideWindow, walkAppend]
  simp [show i.val ≤ k by omega]

private lemma slideWindow_last {n k : ℕ} {F : OrientedDigraph n}
    (h f : WalkK F k) (hmid : h.vert ⟨k, Nat.lt_succ_self k⟩ = f.vert 0) :
    slideWindow h f hmid ⟨k, Nat.lt_succ_self k⟩ = f := by
  apply WalkK.ext; funext i; dsimp [slideWindow, walkAppend]
  by_cases hi : i.val = 0
  · simp only [hi, add_zero, le_refl, ↓reduceDIte]
    have h0 : i = 0 := Fin.ext hi
    exact hmid.trans (congrArg f.vert h0.symm)
  · simp only [show ¬(k + i.val ≤ k) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]

private lemma slideWindow_shift {n k : ℕ} {F : OrientedDigraph n}
    (h f : WalkK F k) (hmid : h.vert ⟨k, Nat.lt_succ_self k⟩ = f.vert 0) (j : Fin k) :
    IsWalkShift (slideWindow h f hmid j.castSucc) (slideWindow h f hmid j.succ) := by
  refine ⟨{ vert := fun i => (walkAppend h f hmid).vert ⟨j.val + i.val, by omega⟩
            step := fun i => by
              have hs := (walkAppend h f hmid).step ⟨j.val + i.val, by omega⟩
              have h1 : (⟨j.val + i.val, by omega⟩ : Fin (k + k)).castSucc = ⟨j.val + i.val, by omega⟩ := rfl
              have h2 : (⟨j.val + i.val, by omega⟩ : Fin (k + k)).succ = ⟨j.val + (i.val + 1), by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rwa [h1, h2] at hs },
    fun _ => rfl, fun i => by dsimp [slideWindow]; congr 1; exact Fin.ext (by dsimp; omega)⟩

/-- Total integer color advance `T(h, f)` as the `k`-window slides from history `h` to future `f` (`V49` §2). -/
def windowStepSum {n q k : ℕ} {F : OrientedDigraph n}
    (c : WalkK F k → Fin (2 * q + 1)) (h f : WalkK F k)
    (hmid : h.vert ⟨k, Nat.lt_succ_self k⟩ = f.vert 0) : ℤ :=
  ∑ j : Fin k, circleStep q (c (slideWindow h f hmid j.castSucc)) (c (slideWindow h f hmid j.succ))

lemma windowStepSum_bounds {n q k : ℕ} {F : OrientedDigraph n}
    (c : WalkK F k → Fin (2 * q + 1)) (h f : WalkK F k)
    (hmid : h.vert ⟨k, Nat.lt_succ_self k⟩ = f.vert 0) :
    (k : ℤ) ≤ windowStepSum c h f hmid ∧ windowStepSum c h f hmid ≤ 2 * (k : ℤ) := by
  unfold windowStepSum
  constructor
  · calc (k : ℤ) = ∑ _j : Fin k, (1 : ℤ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun j _ => (circleStep_bounds q _ _).1
  · calc _ ≤ ∑ _j : Fin k, (2 : ℤ) := Finset.sum_le_sum fun j _ => (circleStep_bounds q _ _).2
      _ = 2 * (k : ℤ) := by simp [mul_comm]

lemma windowStepSum_mod {n q k : ℕ} (hq : 2 ≤ q) {F : OrientedDigraph n}
    (c : WalkK F k → Fin (2 * q + 1)) (hc : IsWalkHom F (baseHost q hq) k c)
    (h f : WalkK F k) (hmid : h.vert ⟨k, Nat.lt_succ_self k⟩ = f.vert 0) :
    ((2 * q + 1 : ℕ) : ℤ) ∣ ((c f).val - (c h).val - windowStepSum c h f hmid) := by
  have htel : (c f).val - (c h).val =
      ∑ j : Fin k, (((c (slideWindow h f hmid j.succ)).val : ℤ) -
        ((c (slideWindow h f hmid j.castSucc)).val : ℤ)) := by
    let stepDiff (j : ℕ) : ℤ :=
      if hj : j < k then
        (((c (slideWindow h f hmid ⟨j + 1, by omega⟩)).val : ℤ) -
          ((c (slideWindow h f hmid ⟨j, by omega⟩)).val : ℤ))
      else 0
    have hsum : ∀ m : ℕ, (hm : m ≤ k) →
        ∑ j ∈ Finset.range m, stepDiff j =
        ((c (slideWindow h f hmid ⟨m, by omega⟩)).val : ℤ) -
          ((c (slideWindow h f hmid 0)).val : ℤ) := fun m => by
      induction m with
      | zero => intro _; simp
      | succ m ih =>
          intro hm; rw [Finset.sum_range_succ, ih (by omega)]
          dsimp [stepDiff]; rw [dite_eq_left (by omega : m < k)]; ring
    have hk := hsum k le_rfl
    rw [slideWindow_zero, slideWindow_last] at hk
    rw [← hk, ← Fin.sum_univ_eq_sum_range stepDiff]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [stepDiff]; rw [dite_eq_left j.isLt]; rfl
  rw [htel, windowStepSum, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun j _ => circleStep_mod hq (hc _ _ (slideWindow_shift h f hmid j))

/-- Alternating-rectangle winding difference `Δ(h₁, h₂; f₁, f₂)` (`V49` §2). -/
def altRectDiff {n q k : ℕ} {F : OrientedDigraph n}
    (c : WalkK F k → Fin (2 * q + 1)) (h₁ h₂ f₁ f₂ : WalkK F k) {v : Fin n}
    (hh1 : h₁.vert ⟨k, Nat.lt_succ_self k⟩ = v) (hh2 : h₂.vert ⟨k, Nat.lt_succ_self k⟩ = v)
    (hf1 : f₁.vert 0 = v) (hf2 : f₂.vert 0 = v) : ℤ :=
  windowStepSum c h₁ f₁ (hh1.trans hf1.symm) + windowStepSum c h₂ f₂ (hh2.trans hf2.symm) -
  windowStepSum c h₁ f₂ (hh1.trans hf2.symm) - windowStepSum c h₂ f₁ (hh2.trans hf1.symm)

/-- `Δ(h₁, h₂; f₁, f₂)` is ALWAYS an integer multiple of `2q + 1` (`V49` §2). -/
theorem altRectDiff_dvd_circumference {n q k : ℕ} (hq : 2 ≤ q) {F : OrientedDigraph n}
    (c : WalkK F k → Fin (2 * q + 1)) (hc : IsWalkHom F (baseHost q hq) k c)
    (h₁ h₂ f₁ f₂ : WalkK F k) {v : Fin n}
    (hh1 : h₁.vert ⟨k, Nat.lt_succ_self k⟩ = v) (hh2 : h₂.vert ⟨k, Nat.lt_succ_self k⟩ = v)
    (hf1 : f₁.vert 0 = v) (hf2 : f₂.vert 0 = v) :
    ((2 * q + 1 : ℕ) : ℤ) ∣ altRectDiff c h₁ h₂ f₁ f₂ hh1 hh2 hf1 hf2 := by
  have d1 := windowStepSum_mod hq c hc h₁ f₁ (hh1.trans hf1.symm)
  have d2 := windowStepSum_mod hq c hc h₂ f₂ (hh2.trans hf2.symm)
  have d3 := windowStepSum_mod hq c hc h₁ f₂ (hh1.trans hf2.symm)
  have d4 := windowStepSum_mod hq c hc h₂ f₁ (hh2.trans hf1.symm)
  have heq : altRectDiff c h₁ h₂ f₁ f₂ hh1 hh2 hf1 hf2 =
      -(((c f₁).val - (c h₁).val - windowStepSum c h₁ f₁ (hh1.trans hf1.symm)) +
        ((c f₂).val - (c h₂).val - windowStepSum c h₂ f₂ (hh2.trans hf2.symm)) -
        ((c f₂).val - (c h₁).val - windowStepSum c h₁ f₂ (hh1.trans hf2.symm)) -
        ((c f₁).val - (c h₂).val - windowStepSum c h₂ f₁ (hh2.trans hf1.symm))) := by
    unfold altRectDiff; ring
  rw [heq]; exact dvd_neg.mpr (dvd_sub (dvd_sub (dvd_add d1 d2) d3) d4)

/-- **Common-Prefix Cancellation Bound `Eq. (12)` (`V49` §2.3):**
    If `f₁, f₂` share their first `r ≤ k` edges, then `|Δ(h₁, h₂; f₁, f₂)| ≤ 2 * (k - r)`.
    In particular, for `k ≤ 2q - 1` and `r = min k (q - 1)`, `Δ = 0` automatically! -/
theorem altRectDiff_abs_le_two_mul_tail {n q k r : ℕ} {F : OrientedDigraph n}
    (c : WalkK F k → Fin (2 * q + 1)) (h₁ h₂ f₁ f₂ : WalkK F k) {v : Fin n}
    (hh1 : h₁.vert ⟨k, Nat.lt_succ_self k⟩ = v) (hh2 : h₂.vert ⟨k, Nat.lt_succ_self k⟩ = v)
    (hf1 : f₁.vert 0 = v) (hf2 : f₂.vert 0 = v)
    (hr : r ≤ k) (hagree : ∀ t : Fin (k + 1), t.val ≤ r → f₁.vert t = f₂.vert t) :
    |altRectDiff c h₁ h₂ f₁ f₂ hh1 hh2 hf1 hf2| ≤ 2 * ((k - r : ℕ) : ℤ) := by
  -- For `j ≤ r`, `slideWindow h f₁ j = slideWindow h f₂ j`!
  have hwin_eq : ∀ (h : WalkK F k) (hh : h.vert ⟨k, Nat.lt_succ_self k⟩ = v) (j : Fin (k + 1)),
      j.val ≤ r → slideWindow h f₁ (hh.trans hf1.symm) j = slideWindow h f₂ (hh.trans hf2.symm) j := by
    intro h hh j hj
    apply WalkK.ext; funext i; dsimp [slideWindow, walkAppend]
    by_cases hle : j.val + i.val ≤ k
    · simp only [hle, ↓reduceDIte]
    · simp only [hle, ↓reduceDIte]
      exact hagree ⟨j.val + i.val - k, by omega⟩ (by dsimp; omega)
  have hrew : altRectDiff c h₁ h₂ f₁ f₂ hh1 hh2 hf1 hf2 =
      ∑ j : Fin k, if j.val < r then (0 : ℤ) else
        (circleStep q (c (slideWindow h₁ f₁ (hh1.trans hf1.symm) j.castSucc))
            (c (slideWindow h₁ f₁ (hh1.trans hf1.symm) j.succ)) -
         circleStep q (c (slideWindow h₁ f₂ (hh1.trans hf2.symm) j.castSucc))
            (c (slideWindow h₁ f₂ (hh1.trans hf2.symm) j.succ))) +
        (circleStep q (c (slideWindow h₂ f₂ (hh2.trans hf2.symm) j.castSucc))
            (c (slideWindow h₂ f₂ (hh2.trans hf2.symm) j.succ)) -
         circleStep q (c (slideWindow h₂ f₁ (hh2.trans hf1.symm) j.castSucc))
            (c (slideWindow h₂ f₁ (hh2.trans hf1.symm) j.succ))) := by
    unfold altRectDiff windowStepSum
    simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hlt : j.val < r
    · simp only [hlt, ↓reduceIte]
      rw [hwin_eq h₁ hh1 j.castSucc (by dsimp; omega), hwin_eq h₁ hh1 j.succ (by dsimp; omega),
        hwin_eq h₂ hh2 j.castSucc (by dsimp; omega), hwin_eq h₂ hh2 j.succ (by dsimp; omega)]; ring
    · simp only [hlt, ↓reduceIte]; ring
  rw [hrew]
  calc |∑ j : Fin k, _| ≤ ∑ j : Fin k, |(if j.val < r then (0 : ℤ) else _)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin k, if j.val < r then (0 : ℤ) else 2 := Finset.sum_le_sum fun j _ => by
          by_cases hlt : j.val < r
          · simp [hlt]
          · simp only [hlt, ↓reduceIte]
            have b1 := circleStep_bounds q (c (slideWindow h₁ f₁ (hh1.trans hf1.symm) j.castSucc))
              (c (slideWindow h₁ f₁ (hh1.trans hf1.symm) j.succ))
            have b2 := circleStep_bounds q (c (slideWindow h₁ f₂ (hh1.trans hf2.symm) j.castSucc))
              (c (slideWindow h₁ f₂ (hh1.trans hf2.symm) j.succ))
            have b3 := circleStep_bounds q (c (slideWindow h₂ f₂ (hh2.trans hf2.symm) j.castSucc))
              (c (slideWindow h₂ f₂ (hh2.trans hf2.symm) j.succ))
            have b4 := circleStep_bounds q (c (slideWindow h₂ f₁ (hh2.trans hf1.symm) j.castSucc))
              (c (slideWindow h₂ f₁ (hh2.trans hf1.symm) j.succ))
            rw [abs_le]; constructor <;> omega
    _ = 2 * ((k - r : ℕ) : ℤ) := by
          have hcard : (Finset.univ.filter fun j : Fin k => ¬j.val < r).card = k - r := by
            have hbij : (Finset.univ.filter fun j : Fin k => ¬j.val < r).card =
                (Finset.univ : Finset (Fin (k - r))).card :=
              Finset.card_bij (fun j hj => ⟨j.val - r, by have := (Finset.mem_filter.mp hj).2; omega⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun a ha b hb heq => by
                  have h1 := (Finset.mem_filter.mp ha).2; have h2 := (Finset.mem_filter.mp hb).2
                  have hv := Fin.mk.inj heq; exact Fin.ext (by omega))
                (fun m _ => ⟨⟨r + m.val, by omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
                  Fin.ext (by dsimp; omega)⟩)
            rw [hbij, Finset.card_fin]
          have hrew2 : ∀ j : Fin k, (if j.val < r then (0 : ℤ) else 2) = if ¬j.val < r then 2 else 0 :=
            fun j => by by_cases h : j.val < r <;> simp [h]
          simp_rw [hrew2, ← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul, mul_comm]

lemma altRectDiff_eq_zero_of_le_2q_sub_one {n q k : ℕ} (hq : 2 ≤ q) (hk : k ≤ 2 * q - 1)
    {F : OrientedDigraph n} (c : WalkK F k → Fin (2 * q + 1)) (hc : IsWalkHom F (baseHost q hq) k c)
    (h₁ h₂ f₁ f₂ : WalkK F k) {v : Fin n}
    (hh1 : h₁.vert ⟨k, Nat.lt_succ_self k⟩ = v) (hh2 : h₂.vert ⟨k, Nat.lt_succ_self k⟩ = v)
    (hf1 : f₁.vert 0 = v) (hf2 : f₂.vert 0 = v)
    (hagree : ∀ t : Fin (k + 1), t.val ≤ min k (q - 1) → f₁.vert t = f₂.vert t) :
    altRectDiff c h₁ h₂ f₁ f₂ hh1 hh2 hf1 hf2 = 0 := by
  obtain ⟨m, hm⟩ := altRectDiff_dvd_circumference hq c hc h₁ h₂ f₁ f₂ hh1 hh2 hf1 hf2
  have habs := altRectDiff_abs_le_two_mul_tail c h₁ h₂ f₁ f₂ hh1 hh2 hf1 hf2 (min_le_left k (q - 1)) hagree
  rw [hm, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ ((2 * q + 1 : ℕ) : ℤ))] at habs
  have hlt : 2 * ((k - min k (q - 1) : ℕ) : ℤ) < ((2 * q + 1 : ℕ) : ℤ) := by
    have : k - min k (q - 1) ≤ q := by omega
    omega
  have hm0 : |m| = 0 := by nlinarith [abs_nonneg m]
  rw [abs_eq_zero.mp hm0, mul_zero] at hm; exact hm

/-- **Long Common-Prefix Alternating-Rectangle Winding Theorem (`V49` §2.2):**
    For ANY depth `k : ℕ` (no bound on `k`!), if `c : WalkK F k → Fin (2q + 1)` is a valid
    `k`-walk homomorphism into `baseHost q hq` (`q ≥ 2`) whose alternating rectangle differences
    `Δ(h₁, h₂; f₁, f₂)` vanish whenever `f₁, f₂` share their first `min k (q - 1)` edges, then:
    1. `F` admits NO strict `> 2 / (2q + 1)` test,
    2. `F.rev` admits NO strict `> 2 / (2q + 1)` test,
    3. Every weak `≥ 2 / (2q + 1)` test on `F` satisfies `2q + 1 ≤ n`, with unique minimizer
       `baseHost q hq` and uniform weights `1 / (2q + 1)` at `n = 2q + 1`! -/
theorem long_prefix_zero_rect_implies_no_strict_test {q k : ℕ} (hq : 2 ≤ q) :
    ∀ {n : ℕ} (F : OrientedDigraph n) (c : WalkK F k → Fin (2 * q + 1)),
      IsWalkHom F (baseHost q hq) k c →
      (∀ (v : Fin n) (h₁ h₂ f₁ f₂ : WalkK F k)
          (hh1 : h₁.vert ⟨k, Nat.lt_succ_self k⟩ = v) (hh2 : h₂.vert ⟨k, Nat.lt_succ_self k⟩ = v)
          (hf1 : f₁.vert 0 = v) (hf2 : f₂.vert 0 = v),
          (∀ t : Fin (k + 1), t.val ≤ min k (q - 1) → f₁.vert t = f₂.vert t) →
          altRectDiff c h₁ h₂ f₁ f₂ hh1 hh2 hf1 hf2 = 0) →
      (∀ w : Fin n → ℝ, ¬PassesStrictTest F.adjMat (2 / ((2 * q + 1 : ℕ) : ℝ)) w) ∧
      (∀ w : Fin n → ℝ, ¬PassesStrictTest F.rev.adjMat (2 / ((2 * q + 1 : ℕ) : ℝ)) w) ∧
      (∀ w : Fin n → ℝ, IsProbLaw w →
        (∀ i : Fin n, 0 < w i → 2 / ((2 * q + 1 : ℕ) : ℝ) ≤ (F.adjMat.mulVec w) i) →
        2 * q + 1 ≤ n ∧
        (n = 2 * q + 1 →
          (∃ e : Fin n ≃ Fin (2 * q + 1), ∀ u v, F.adj u v = (baseHost q hq).adj (e u) (e v)) ∧
          (∀ i, w i = 1 / ((2 * q + 1 : ℕ) : ℝ)))) := by
  -- First prove the constructive reduction to `IntervalStateData` on any positive in/out-degree digraph!
  have hbuild_data : ∀ {n : ℕ} (F : OrientedDigraph n)
      (hout : ∀ v : Fin n, ∃ u, F.adj v u = true) (hin : ∀ v : Fin n, ∃ u, F.adj u v = true)
      (c : WalkK F k → Fin (2 * q + 1)),
      IsWalkHom F (baseHost q hq) k c →
      (∀ (v : Fin n) (h₁ h₂ f₁ f₂ : WalkK F k)
          (hh1 : h₁.vert ⟨k, Nat.lt_succ_self k⟩ = v) (hh2 : h₂.vert ⟨k, Nat.lt_succ_self k⟩ = v)
          (hf1 : f₁.vert 0 = v) (hf2 : f₂.vert 0 = v),
          (∀ t : Fin (k + 1), t.val ≤ min k (q - 1) → f₁.vert t = f₂.vert t) →
          altRectDiff c h₁ h₂ f₁ f₂ hh1 hh2 hf1 hf2 = 0) →
      Nonempty (IntervalStateData q F) := by
    intro n F hout hin c hc hrect
    by_cases hk0 : k = 0
    · subst hk0
      -- `k = 0`: `c` is a direct homomorphism `F → baseHost q hq` -> 1-state `IntervalStateData`!
      let w0 (v : Fin n) : WalkK F 0 := ⟨fun _ => v, fun i => Fin.elim0 i⟩
      refine ⟨{
        S := 1
        states := fun _ => {0}
        states_nonempty := fun _ => Finset.singleton_nonempty 0
        lo := fun v _ => ((c (w0 v)).val : ℤ)
        hi := fun v _ => ((c (w0 v)).val : ℤ)
        lo_le_hi := fun _ _ _ => le_rfl
        trans := fun _ _ => 0
        trans_mem := fun {_ _} _ {_} _ => Finset.mem_singleton_self 0
        shift := fun {v w} _ _ => ((c (w0 w)).val : ℤ) - ((c (w0 v)).val : ℤ) - circleStep q (c (w0 v)) (c (w0 w))
        shift_dvd := fun {v w} h {_} _ => circleStep_mod hq (hc (w0 v) (w0 w)
          ⟨⟨fun i => if i.val = 0 then v else w, fun i => by fin_cases i; simpa using h⟩,
            fun i => by fin_cases i; rfl, fun i => by fin_cases i; rfl⟩)
        window_fit := fun {v w} _ {_} _ => by
          have hb := circleStep_bounds q (c (w0 v)) (c (w0 w)); constructor <;> omega
        const_after_pred := fun _ {s₁ s₂} h1 h2 => by
          rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2]
      }⟩
    · -- `k ≥ 1`: history equivalence classes (`V49` §2.2)!
      have hex_end : ∀ (t : ℕ) (v : Fin n), ∃ w : WalkK F t, w.vert ⟨t, Nat.lt_succ_self t⟩ = v := fun t => by
        induction t with
        | zero => intro v; exact ⟨⟨fun _ => v, fun i => Fin.elim0 i⟩, rfl⟩
        | succ t ih =>
            intro v; obtain ⟨u, huv⟩ := hin v; obtain ⟨w, hwu⟩ := ih u
            exact ⟨walkSnoc w (hwu.symm ▸ huv), by dsimp [walkSnoc]; rw [dite_eq_right (by omega)]⟩
      have hex_start : ∀ (t : ℕ) (v : Fin n), ∃ w : WalkK F t, w.vert 0 = v := fun t => by
        induction t with
        | zero => intro v; exact ⟨⟨fun _ => v, fun i => Fin.elim0 i⟩, rfl⟩
        | succ t ih =>
            intro v; obtain ⟨u, hvu⟩ := hout v; obtain ⟨w, hwu⟩ := ih u
            exact ⟨walkCons w (hwu.symm ▸ hvu), rfl⟩
      choose fref hfref using hex_start k
      let eW : Fin (walkKCard F k) ≃
          { f : Fin (k + 1) → Fin n // ∀ i : Fin k, F.adj (f i.castSucc) (f i.succ) = true } :=
        (Fintype.equivFin _).symm
      let toWalk (idx : Fin (walkKCard F k)) : WalkK F k := ⟨(eW idx).1, (eW idx).2⟩
      let ofWalk (w : WalkK F k) : Fin (walkKCard F k) := eW.symm ⟨w.vert, w.step⟩
      have hto_of : ∀ w : WalkK F k, toWalk (ofWalk w) = w := fun w => by
        cases w; dsimp [toWalk, ofWalk]; simp
      -- One-edge shift of a `k`-history `h` ending at `v` along `e : v → w` (tail of `walkSnoc h e`),
      -- and one-edge pullback of a `k`-future `f` starting at `w` along `e : v → w` (trunc of `walkCons f e`).
      let shiftHist {v w : Fin n} (h : WalkK F k) (hh : h.vert ⟨k, Nat.lt_succ_self k⟩ = v)
          (he : F.adj v w = true) : WalkK F k :=
        let hs := walkSnoc h (hh.symm ▸ he)
        ⟨fun i => hs.vert i.succ, fun i => hs.step i.succ⟩
      let pullFut {v w : Fin n} (f : WalkK F k) (hf : f.vert 0 = w) (he : F.adj v w = true) : WalkK F k :=
        walkTrunc (walkCons f (hf.symm ▸ he))
      have hsh_end : ∀ {v w : Fin n} (h : WalkK F k) (hh : h.vert ⟨k, Nat.lt_succ_self k⟩ = v)
          (he : F.adj v w = true), (shiftHist h hh he).vert ⟨k, Nat.lt_succ_self k⟩ = w := fun h hh he => by
        dsimp [shiftHist, walkSnoc]; rw [dite_eq_right (by omega)]
      have hsh_isShift : ∀ {v w : Fin n} (h : WalkK F k) (hh : h.vert ⟨k, Nat.lt_succ_self k⟩ = v)
          (he : F.adj v w = true), IsWalkShift h (shiftHist h hh he) := fun h hh he =>
        ⟨walkSnoc h (hh.symm ▸ he), fun i => by dsimp [walkSnoc]; simp [show i.val ≤ k by omega], fun _ => rfl⟩
      have hpf_start : ∀ {v w : Fin n} (f : WalkK F k) (hf : f.vert 0 = w) (he : F.adj v w = true),
          (pullFut f hf he).vert 0 = v := fun _ _ _ => rfl
      have hpf_isShift : ∀ {v w : Fin n} (f : WalkK F k) (hf : f.vert 0 = w) (he : F.adj v w = true),
          IsWalkShift (pullFut f hf he) f := fun f hf he =>
        ⟨walkCons f (hf.symm ▸ he), fun _ => rfl, fun _ => rfl⟩
      -- Counting the `k + 1` steps of `h · e · f` in two ways:
      -- `circleStep(h, h_e) + T(h_e, f) = T(h, ef) + circleStep(ef, f)`!
      have hstep_id : ∀ {v w : Fin n} (h f : WalkK F k) (hh : h.vert ⟨k, Nat.lt_succ_self k⟩ = v)
          (hf : f.vert 0 = w) (he : F.adj v w = true),
          circleStep q (c h) (c (shiftHist h hh he)) +
            windowStepSum c (shiftHist h hh he) f ((hsh_end h hh he).trans hf.symm) =
          windowStepSum c h (pullFut f hf he) hh +
            circleStep q (c (pullFut f hf he)) (c f) := by
        intro v w h f hh hf he
        -- Both sides sum `circleStep q (c (W_j)) (c (W_{j+1}))` over `j = 0, ..., k` where `W_j` slides through `h · e · f`!
        let hf1 := walkAppend (walkSnoc h (hh.symm ▸ he)) f (by dsimp [walkSnoc]; rw [dite_eq_right (by omega)]; exact hf.symm)
        let W (j : Fin (k + 2)) : WalkK F k :=
          { vert := fun i => hf1.vert ⟨j.val + i.val, by omega⟩
            step := fun i => by
              have hs := hf1.step ⟨j.val + i.val, by omega⟩
              have h1 : (⟨j.val + i.val, by omega⟩ : Fin (k + 1 + k)).castSucc = ⟨j.val + i.val, by omega⟩ := rfl
              have h2 : (⟨j.val + i.val, by omega⟩ : Fin (k + 1 + k)).succ = ⟨j.val + (i.val + 1), by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rwa [h1, h2] at hs }
        have hW_left : ∀ j : Fin (k + 1), W j.succ = slideWindow (shiftHist h hh he) f ((hsh_end h hh he).trans hf.symm) j := by
          intro j; apply WalkK.ext; funext i; dsimp [W, hf1, slideWindow, walkAppend, shiftHist, walkSnoc]
          by_cases h1 : j.val + i.val ≤ k
          · simp only [h1, show j.val + 1 + i.val ≤ k + 1 by omega, ↓reduceDIte]
            by_cases h2 : j.val + i.val + 1 ≤ k
            · simp only [h2, show j.val + 1 + i.val ≤ k by omega, ↓reduceDIte]
              congr 1; exact Fin.ext (by dsimp; omega)
            · simp only [h2, show ¬(j.val + 1 + i.val ≤ k) by omega, ↓reduceDIte]
          · simp only [h1, show ¬(j.val + 1 + i.val ≤ k + 1) by omega, ↓reduceDIte]
            congr 1; exact Fin.ext (by dsimp; omega)
        have hW_right : ∀ j : Fin (k + 1), W j.castSucc = slideWindow h (pullFut f hf he) (hh.trans (hpf_start f hf he).symm) j := by
          intro j; apply WalkK.ext; funext i; dsimp [W, hf1, slideWindow, walkAppend, pullFut, walkTrunc, walkCons, walkSnoc]
          by_cases h1 : j.val + i.val ≤ k
          · simp only [h1, show j.val + i.val ≤ k + 1 by omega, ↓reduceDIte]
          · simp only [h1, ↓reduceDIte]
            by_cases h2 : j.val + i.val ≤ k + 1
            · have heq : j.val + i.val = k + 1 := by omega
              simp only [heq, le_refl, ↓reduceDIte]
              have hfin : (⟨k + 1 - k, by omega⟩ : Fin (k + 2)) = (0 : Fin (k + 1)).succ := Fin.ext (by simp)
              rw [hfin, Fin.cases_succ, hf]
            · simp only [h2, ↓reduceDIte]
              have hfin : (⟨j.val + i.val - k, by omega⟩ : Fin (k + 2)) = (⟨j.val + i.val - k - 1, by omega⟩ : Fin (k + 1)).succ :=
                Fin.ext (by dsimp; omega)
              rw [hfin, Fin.cases_succ]; exact congrArg f.vert (Fin.ext (by dsimp; omega))
        have hW0 : W 0 = h := by
          rw [show (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc from rfl, hW_right 0, slideWindow_zero]
        have hW1 : W ⟨1, by omega⟩ = shiftHist h hh he := by
          rw [show (⟨1, by omega⟩ : Fin (k + 2)) = (0 : Fin (k + 1)).succ from rfl, hW_left 0, slideWindow_zero]
        have hWk : W ⟨k, by omega⟩ = pullFut f hf he := by
          rw [show (⟨k, by omega⟩ : Fin (k + 2)) = (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).castSucc from rfl,
            hW_right ⟨k, Nat.lt_succ_self k⟩, slideWindow_last]
        have hWk1 : W ⟨k + 1, by omega⟩ = f := by
          rw [show (⟨k + 1, by omega⟩ : Fin (k + 2)) = (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).succ from rfl,
            hW_left ⟨k, Nat.lt_succ_self k⟩, slideWindow_last]
        let term (j : Fin (k + 1)) : ℤ := circleStep q (c (W j.castSucc)) (c (W j.succ))
        have hLHS : ∑ j : Fin (k + 1), term j =
            circleStep q (c h) (c (shiftHist h hh he)) +
            windowStepSum c (shiftHist h hh he) f ((hsh_end h hh he).trans hf.symm) := by
          rw [Fin.sum_univ_succ]; congr 1
          · dsimp [term]; rw [hW0, show (1 : Fin (k + 2)) = ⟨1, by omega⟩ from rfl, hW1]
          · unfold windowStepSum; refine Finset.sum_congr rfl fun j _ => ?_
            dsimp [term]
            rw [hW_left j.castSucc, hW_left j.succ]
        have hRHS : ∑ j : Fin (k + 1), term j =
            windowStepSum c h (pullFut f hf he) (hh.trans (hpf_start f hf he).symm) +
            circleStep q (c (pullFut f hf he)) (c f) := by
          rw [Fin.sum_univ_castSucc]; congr 1
          · unfold windowStepSum; refine Finset.sum_congr rfl fun j _ => ?_
            dsimp [term]
            rw [show j.castSucc.succ = j.succ.castSucc from rfl, hW_right j.castSucc, hW_right j.succ]
          · dsimp [term]; rw [show (Fin.last k).castSucc = ⟨k, by omega⟩ from rfl, hWk,
              show Fin.last (k + 1) = ⟨k + 1, by omega⟩ from rfl, hWk1]
        linarith
      -- Define `gVal v f h := (c f).val - T(h, f)` and history equivalence `hRel v i j`.
      let gVal {v : Fin n} (f h : WalkK F k) (hf : f.vert 0 = v) (hh : h.vert ⟨k, Nat.lt_succ_self k⟩ = v) : ℤ :=
        ((c f).val : ℤ) - windowStepSum c h f (hh.trans hf.symm)
      let histSet (v : Fin n) : Finset (Fin (walkKCard F k)) :=
        Finset.univ.filter fun i => (toWalk i).vert ⟨k, Nat.lt_succ_self k⟩ = v
      have hhist_ne : ∀ v : Fin n, (histSet v).Nonempty := fun v => by
        obtain ⟨h, hh⟩ := hex_end k v
        exact ⟨ofWalk h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hto_of]; exact hh⟩⟩
      let hEqv (v : Fin n) (i j : Fin (walkKCard F k)) : Prop :=
        ∃ (hi : (toWalk i).vert ⟨k, Nat.lt_succ_self k⟩ = v)
          (hj : (toWalk j).vert ⟨k, Nat.lt_succ_self k⟩ = v),
          ∀ (f : WalkK F k) (hf : f.vert 0 = v),
            altRectDiff c (toWalk i) (toWalk j) f (fref v) hi hj hf (hfref v) = 0
      have hEqv_refl : ∀ v, ∀ i ∈ histSet v, hEqv v i i := fun v i hi =>
        ⟨(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hi).2, fun f hf => by unfold altRectDiff; ring⟩
      have hEqv_symm : ∀ v i j, hEqv v i j → hEqv v j i := fun v i j ⟨hi, hj, h⟩ =>
        ⟨hj, hi, fun f hf => by have := h f hf; unfold altRectDiff at this ⊢; linarith⟩
      have hEqv_trans : ∀ v i j l0, hEqv v i j → hEqv v j l0 → hEqv v i l0 :=
        fun v i j l0 ⟨hi, hj, h1⟩ ⟨_, hl, h2⟩ =>
        ⟨hi, hl, fun f hf => by have a1 := h1 f hf; have a2 := h2 f hf; unfold altRectDiff at a1 a2 ⊢; linarith⟩
      let cls (v : Fin n) (i : Fin (walkKCard F k)) : Finset (Fin (walkKCard F k)) :=
        (histSet v).filter fun j => hEqv v i j
      have hcls_ne : ∀ v, ∀ i ∈ histSet v, (cls v i).Nonempty := fun v i hi =>
        ⟨i, Finset.mem_filter.mpr ⟨hi, hEqv_refl v i hi⟩⟩
      let rep (v : Fin n) (i : Fin (walkKCard F k)) : Fin (walkKCard F k) :=
        if h : (cls v i).Nonempty then (cls v i).min' h else i
      have hrep_eqv : ∀ v, ∀ i ∈ histSet v, hEqv v i (rep v i) := fun v i hi => by
        dsimp [rep]; rw [dite_eq_left (hcls_ne v i hi)]
        exact (Finset.mem_filter.mp (Finset.min'_mem (cls v i) (hcls_ne v i hi))).2
      have hrep_eq : ∀ v i j, hEqv v i j → rep v i = rep v j := fun v i j hij => by
        have hcls_eq : cls v i = cls v j := by
          ext r; simp only [cls, Finset.mem_filter]; constructor
          · rintro ⟨hr, hir⟩; exact ⟨hr, hEqv_trans v j i r (hEqv_symm v i j hij) hir⟩
          · rintro ⟨hr, hjr⟩; exact ⟨hr, hEqv_trans v i j r hij hjr⟩
        have hne_i : (cls v i).Nonempty := hcls_ne v i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij.1⟩)
        have hne_j : (cls v j).Nonempty := hcls_eq ▸ hne_i
        dsimp [rep]; rw [dite_eq_left hne_i, dite_eq_left hne_j]; congr 1
      have hrep_mem_hist : ∀ v, ∀ i ∈ histSet v, rep v i ∈ histSet v := fun v i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hrep_eqv v i hi).2.1⟩
      -- One-edge shift preserves `hEqv`!
      let stepIdx {v w : Fin n} (he : F.adj v w = true) (i : Fin (walkKCard F k)) : Fin (walkKCard F k) :=
        if hi : (toWalk i).vert ⟨k, Nat.lt_succ_self k⟩ = v then ofWalk (shiftHist (toWalk i) hi he) else i
      have hstep_mem : ∀ {v w : Fin n} (he : F.adj v w = true) {i : Fin (walkKCard F k)},
          i ∈ histSet v → stepIdx he i ∈ histSet w := fun {v w} he {i} hi => by
        have hiv := (Finset.mem_filter.mp hi).2
        dsimp [stepIdx]; rw [dite_eq_left hiv]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hto_of]; exact hsh_end _ hiv he⟩
      have hstep_eqv : ∀ {v w : Fin n} (he : F.adj v w = true) {i j : Fin (walkKCard F k)},
          hEqv v i j → hEqv w (stepIdx he i) (stepIdx he j) := fun {v w} he {i j} ⟨hi, hj, hij⟩ => by
        have h1 : toWalk (stepIdx he i) = shiftHist (toWalk i) hi he := by
          dsimp [stepIdx]; rw [dite_eq_left hi, hto_of]
        have h2 : toWalk (stepIdx he j) = shiftHist (toWalk j) hj he := by
          dsimp [stepIdx]; rw [dite_eq_left hj, hto_of]
        refine ⟨by rw [h1]; exact hsh_end _ hi he, by rw [h2]; exact hsh_end _ hj he, fun f hf => ?_⟩
        -- Express `altRectDiff` on `(h_e, h'_e; f, fref w)` via `hstep_id`!
        have hs1 := hstep_id (toWalk i) f hi hf he
        have hs2 := hstep_id (toWalk j) f hj hf he
        have hs3 := hstep_id (toWalk i) (fref w) hi (hfref w) he
        have hs4 := hstep_id (toWalk j) (fref w) hj (hfref w) he
        have hr1 := hij (pullFut f hf he) rfl
        have hr2 := hij (pullFut (fref w) (hfref w) he) rfl
        have heq_f : altRectDiff c (toWalk (stepIdx he i)) (toWalk (stepIdx he j)) f (fref w)
              (by rw [h1]; exact hsh_end _ hi he) (by rw [h2]; exact hsh_end _ hj he) hf (hfref w) =
            altRectDiff c (shiftHist (toWalk i) hi he) (shiftHist (toWalk j) hj he) f (fref w)
              (hsh_end _ hi he) (hsh_end _ hj he) hf (hfref w) := by
          congr 1
        rw [heq_f]; unfold altRectDiff at hr1 hr2 ⊢; linarith
      -- Define the `IntervalStateData` fields!
      let statesV (v : Fin n) : Finset (Fin (walkKCard F k)) := (histSet v).image (rep v)
      have hstates_ne : ∀ v, (statesV v).Nonempty := fun v => (hhist_ne v).image _
      have hstates_hist : ∀ v, ∀ r ∈ statesV v, r ∈ histSet v := fun v r hr => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr; exact hrep_mem_hist v i hi
      let gRef (v : Fin n) (i : Fin (walkKCard F k)) : ℤ :=
        if hi : (toWalk i).vert ⟨k, Nat.lt_succ_self k⟩ = v then
          gVal (fref v) (toWalk i) (hfref v) hi
        else 0
      let loV (v : Fin n) (r : Fin (walkKCard F k)) : ℤ :=
        if h : (cls v r).Nonempty then (cls v r).inf' h (gRef v) else 0
      let hiV (v : Fin n) (r : Fin (walkKCard F k)) : ℤ :=
        if h : (cls v r).Nonempty then (cls v r).sup' h (gRef v) else 0
      let transV {v w : Fin n} (he : F.adj v w = true) (r : Fin (walkKCard F k)) : Fin (walkKCard F k) :=
        rep w (stepIdx he r)
      let shiftV {v w : Fin n} (he : F.adj v w = true) (r : Fin (walkKCard F k)) : ℤ :=
        if hr : (toWalk r).vert ⟨k, Nat.lt_succ_self k⟩ = v then
          (gVal (pullFut (fref w) (hfref w) he) (toWalk r) rfl hr -
            gVal (fref v) (toWalk r) (hfref v) hr) +
          (((c (fref w)).val : ℤ) - ((c (pullFut (fref w) (hfref w) he)).val : ℤ) -
            circleStep q (c (pullFut (fref w) (hfref w) he)) (c (fref w)))
        else 0
      -- Direct non-recursive `shiftWalk` & `pullWalk` via `walkAppend`!
      let shiftWalk {t : ℕ} (P : WalkK F t) (h : WalkK F k)
          (hh : h.vert ⟨k, Nat.lt_succ_self k⟩ = P.vert 0) : WalkK F k :=
        { vert := fun i => (walkAppend h P hh).vert ⟨t + i.val, by omega⟩
          step := fun i => by
            have hs := (walkAppend h P hh).step ⟨t + i.val, by omega⟩
            have h1 : (⟨t + i.val, by omega⟩ : Fin (k + t)).castSucc = ⟨t + i.val, by omega⟩ := rfl
            have h2 : (⟨t + i.val, by omega⟩ : Fin (k + t)).succ = ⟨t + (i.val + 1), by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rwa [h1, h2] at hs }
      let pullWalk {t : ℕ} (P : WalkK F t) (f : WalkK F k)
          (hf : f.vert 0 = P.vert ⟨t, Nat.lt_succ_self t⟩) : WalkK F k :=
        { vert := fun i => (walkAppend P f hf.symm).vert ⟨i.val, by omega⟩
          step := fun i => by
            have hs := (walkAppend P f hf.symm).step ⟨i.val, by omega⟩
            have h1 : (⟨i.val, by omega⟩ : Fin (t + k)).castSucc = ⟨i.val, by omega⟩ := rfl
            have h2 : (⟨i.val, by omega⟩ : Fin (t + k)).succ = ⟨i.val + 1, by omega⟩ := rfl
            rwa [h1, h2] at hs }
      have hshiftWalk_end : ∀ {t : ℕ} (P : WalkK F t) (h : WalkK F k)
          (hh : h.vert ⟨k, Nat.lt_succ_self k⟩ = P.vert 0),
          (shiftWalk P h hh).vert ⟨k, Nat.lt_succ_self k⟩ = P.vert ⟨t, Nat.lt_succ_self t⟩ := fun {t} P h hh => by
        dsimp [shiftWalk, walkAppend]
        by_cases ht : t = 0
        · subst ht; simp only [zero_add, le_refl, ↓reduceDIte]; exact hh
        · simp only [show ¬(t + k ≤ k) by omega, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp; omega)
      have hpullWalk_start : ∀ {t : ℕ} (P : WalkK F t) (f : WalkK F k)
          (hf : f.vert 0 = P.vert ⟨t, Nat.lt_succ_self t⟩),
          (pullWalk P f hf).vert 0 = P.vert 0 := fun {_} _ _ _ => by
        dsimp [pullWalk, walkAppend]
      have hpullWalk_prefix : ∀ {t : ℕ} (P : WalkK F t) (f : WalkK F k)
          (hf : f.vert 0 = P.vert ⟨t, Nat.lt_succ_self t⟩) (r : Fin (k + 1)) (hr : r.val ≤ min k t),
          (pullWalk P f hf).vert r = P.vert ⟨r.val, Nat.lt_succ_of_le (le_trans hr (min_le_right _ _))⟩ := fun {t} P f hf r hr => by
        dsimp [pullWalk, walkAppend]; rw [dite_eq_left (le_trans hr (min_le_right _ _))]
      -- One-step recurrence for `shiftWalk` and `pullWalk`!
      have hshiftWalk_succ : ∀ {t : ℕ} (P : WalkK F (t + 1)) (h : WalkK F k)
          (hh : h.vert ⟨k, Nat.lt_succ_self k⟩ = P.vert 0),
          let Pt : WalkK F t := ⟨fun i => P.vert i.succ, fun i => P.step i.succ⟩
          shiftWalk P h hh = shiftWalk Pt (shiftHist h hh (P.step ⟨0, Nat.zero_lt_succ t⟩))
            (hsh_end h hh (P.step ⟨0, Nat.zero_lt_succ t⟩)) := by
        intro t P h hh Pt
        apply WalkK.ext; funext i; dsimp [shiftWalk, walkAppend, shiftHist, walkSnoc, Pt]
        by_cases h1 : t + i.val ≤ k
        · simp only [h1, ↓reduceDIte]
          by_cases h2 : t + 1 + i.val ≤ k
          · simp only [h2, show t + i.val + 1 ≤ k by omega, ↓reduceDIte]
            congr 1; exact Fin.ext (by dsimp; omega)
          · simp only [h2, show ¬(t + i.val + 1 ≤ k) by omega, ↓reduceDIte]
            exact congrArg P.vert (Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (show 1 < t + 1 + 1 by omega)]; omega))
        · simp only [h1, show ¬(t + 1 + i.val ≤ k) by omega, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp; omega)
      have hpullWalk_succ : ∀ {t : ℕ} (P : WalkK F (t + 1)) (f : WalkK F k)
          (hf : f.vert 0 = P.vert ⟨t + 1, Nat.lt_succ_self (t + 1)⟩),
          let Pt : WalkK F t := ⟨fun i => P.vert i.succ, fun i => P.step i.succ⟩
          pullWalk P f hf = pullFut (pullWalk Pt f hf) (hpullWalk_start Pt f hf) (P.step ⟨0, Nat.zero_lt_succ t⟩) := by
        intro t P f hf Pt
        apply WalkK.ext; funext i; dsimp [pullWalk, walkAppend, pullFut, walkTrunc, walkCons, Pt]
        cases i using Fin.cases with
        | zero => simp
        | succ i' =>
            rw [show i'.succ.castSucc = i'.castSucc.succ from rfl, Fin.cases_succ]
            simp only [Fin.val_succ, Fin.val_castSucc]
            by_cases h1 : i'.val ≤ t
            · simp only [h1, show i'.val + 1 ≤ t + 1 by omega, ↓reduceDIte]
            · simp only [h1, show ¬(i'.val + 1 ≤ t + 1) by omega, ↓reduceDIte]
              exact congrArg f.vert (Fin.ext (by dsimp; omega))
      -- Telescoping `altRectDiff` along any `t`-walk `P`!
      have halt_walk : ∀ (t : ℕ) (P : WalkK F t) (h₁ h₂ f₁ f₂ : WalkK F k)
          (hh1 : h₁.vert ⟨k, Nat.lt_succ_self k⟩ = P.vert 0)
          (hh2 : h₂.vert ⟨k, Nat.lt_succ_self k⟩ = P.vert 0)
          (hf1 : f₁.vert 0 = P.vert ⟨t, Nat.lt_succ_self t⟩)
          (hf2 : f₂.vert 0 = P.vert ⟨t, Nat.lt_succ_self t⟩),
          altRectDiff c (shiftWalk P h₁ hh1) (shiftWalk P h₂ hh2) f₁ f₂
            (hshiftWalk_end P h₁ hh1) (hshiftWalk_end P h₂ hh2) hf1 hf2 =
          altRectDiff c h₁ h₂ (pullWalk P f₁ hf1) (pullWalk P f₂ hf2)
            hh1 hh2 (hpullWalk_start P f₁ hf1) (hpullWalk_start P f₂ hf2) := by
        intro t; induction t with
        | zero =>
            intro P h₁ h₂ f₁ f₂ hh1 hh2 hf1 hf2
            have hs1 : shiftWalk P h₁ hh1 = h₁ := by
              apply WalkK.ext; funext i; dsimp [shiftWalk, walkAppend]; simp [show i.val ≤ k by omega]
            have hs2 : shiftWalk P h₂ hh2 = h₂ := by
              apply WalkK.ext; funext i; dsimp [shiftWalk, walkAppend]; simp [show i.val ≤ k by omega]
            have hp1 : pullWalk P f₁ hf1 = f₁ := by
              apply WalkK.ext; funext i; dsimp [pullWalk, walkAppend]
              by_cases hi : i.val = 0
              · simp only [hi, le_refl, ↓reduceDIte]; exact hf1.symm.trans (congrArg f₁.vert (Fin.ext hi).symm)
              · simp [hi]
            have hp2 : pullWalk P f₂ hf2 = f₂ := by
              apply WalkK.ext; funext i; dsimp [pullWalk, walkAppend]
              by_cases hi : i.val = 0
              · simp only [hi, le_refl, ↓reduceDIte]; exact hf2.symm.trans (congrArg f₂.vert (Fin.ext hi).symm)
              · simp [hi]
            simp only [hs1, hs2, hp1, hp2]
        | succ t iht =>
            intro P h₁ h₂ f₁ f₂ hh1 hh2 hf1 hf2
            let Pt : WalkK F t := ⟨fun i => P.vert i.succ, fun i => P.step i.succ⟩
            let e0 := P.step ⟨0, Nat.zero_lt_succ t⟩
            have hs1 := hshiftWalk_succ P h₁ hh1
            have hs2 := hshiftWalk_succ P h₂ hh2
            have hp1 := hpullWalk_succ P f₁ hf1
            have hp2 := hpullWalk_succ P f₂ hf2
            have hih := iht Pt (shiftHist h₁ hh1 e0) (shiftHist h₂ hh2 e0) f₁ f₂
              (hsh_end h₁ hh1 e0) (hsh_end h₂ hh2 e0) hf1 hf2
            have hstep1 := hstep_id h₁ (pullWalk Pt f₁ hf1) hh1 (hpullWalk_start Pt f₁ hf1) e0
            have hstep2 := hstep_id h₂ (pullWalk Pt f₁ hf1) hh2 (hpullWalk_start Pt f₁ hf1) e0
            have hstep3 := hstep_id h₁ (pullWalk Pt f₂ hf2) hh1 (hpullWalk_start Pt f₂ hf2) e0
            have hstep4 := hstep_id h₂ (pullWalk Pt f₂ hf2) hh2 (hpullWalk_start Pt f₂ hf2) e0
            have hL : altRectDiff c (shiftWalk P h₁ hh1) (shiftWalk P h₂ hh2) f₁ f₂
                  (hshiftWalk_end P h₁ hh1) (hshiftWalk_end P h₂ hh2) hf1 hf2 =
                altRectDiff c (shiftWalk Pt (shiftHist h₁ hh1 e0) (hsh_end h₁ hh1 e0))
                  (shiftWalk Pt (shiftHist h₂ hh2 e0) (hsh_end h₂ hh2 e0)) f₁ f₂
                  (hshiftWalk_end Pt _ _) (hshiftWalk_end Pt _ _) hf1 hf2 := by
              dsimp only [Pt, e0] at hs1 hs2 ⊢; simp only [hs1, hs2]
            have hR : altRectDiff c h₁ h₂ (pullWalk P f₁ hf1) (pullWalk P f₂ hf2)
                  hh1 hh2 (hpullWalk_start P f₁ hf1) (hpullWalk_start P f₂ hf2) =
                altRectDiff c h₁ h₂ (pullFut (pullWalk Pt f₁ hf1) (hpullWalk_start Pt f₁ hf1) e0)
                  (pullFut (pullWalk Pt f₂ hf2) (hpullWalk_start Pt f₂ hf2) e0) hh1 hh2 rfl rfl := by
              dsimp only [Pt, e0] at hp1 hp2 ⊢; simp only [hp1, hp2]
            rw [hL, hih, hR]; unfold altRectDiff
            have hsub : ∀ {a₁ a₂ b₁ b₂ l11 l22 l12 l21 r11 r22 r12 r21 : ℤ},
                a₁ + l11 = r11 + b₁ → a₂ + l21 = r21 + b₁ →
                a₁ + l12 = r12 + b₂ → a₂ + l22 = r22 + b₂ →
                l11 + l22 - l12 - l21 = r11 + r22 - r12 - r21 := by
              intro _ _ _ _ _ _ _ _ _ _ _ _ e1 e2 e3 e4; linarith
            exact hsub hstep1 hstep2 hstep3 hstep4
      -- Relate `walkTransRaw transV P r` to `rep (P.vert t) (ofWalk (shiftWalk P (toWalk r) hr))`!
      have hwalkTrans_eq : ∀ (t : ℕ) (P : WalkK F t) (r : Fin (walkKCard F k))
          (hr : (toWalk r).vert ⟨k, Nat.lt_succ_self k⟩ = P.vert 0),
          walkTransRaw (fun he => transV he) P (rep (P.vert 0) r) =
            rep (P.vert ⟨t, Nat.lt_succ_self t⟩) (ofWalk (shiftWalk P (toWalk r) hr)) := by
        intro t; induction t with
        | zero =>
            intro P r hr
            have hs : shiftWalk P (toWalk r) hr = toWalk r := by
              apply WalkK.ext; funext i; dsimp [shiftWalk, walkAppend]
              simp [show i.val ≤ k by omega]
            simp only [walkTransRaw, hs, ofWalk, toWalk]
            rw [Subtype.coe_eta, Equiv.symm_apply_apply]; rfl
        | succ t iht =>
            intro P r hr
            let Pt : WalkK F t := ⟨fun i => P.vert i.succ, fun i => P.step i.succ⟩
            let e0 := P.step ⟨0, Nat.zero_lt_succ t⟩
            have hr_mem : r ∈ histSet (P.vert 0) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩
            have hrep_e : hEqv (P.vert 0) r (rep (P.vert 0) r) := hrep_eqv (P.vert 0) r hr_mem
            have hst_e : hEqv (Pt.vert 0) (stepIdx e0 r) (stepIdx e0 (rep (P.vert 0) r)) := hstep_eqv e0 hrep_e
            have htr0 : transV e0 (rep (P.vert 0) r) = rep (Pt.vert 0) (stepIdx e0 r) :=
              (hrep_eq (Pt.vert 0) _ _ hst_e).symm
            have hst_walk : stepIdx e0 r = ofWalk (shiftHist (toWalk r) hr e0) := by
              dsimp [stepIdx]; rw [dite_eq_left hr]
            change walkTransRaw (fun he => transV he) Pt (transV e0 (rep (P.vert 0) r)) = _
            rw [htr0, hst_walk]
            have hsh_hr : (toWalk (ofWalk (shiftHist (toWalk r) hr e0))).vert ⟨k, Nat.lt_succ_self k⟩ = Pt.vert 0 := by
              rw [hto_of]; exact hsh_end (toWalk r) hr e0
            rw [iht Pt (ofWalk (shiftHist (toWalk r) hr e0)) hsh_hr]
            have hsh_eq : shiftWalk P (toWalk r) hr =
                shiftWalk Pt (toWalk (ofWalk (shiftHist (toWalk r) hr e0))) hsh_hr := by
              have hs0 := hshiftWalk_succ P (toWalk r) hr
              dsimp only [Pt, e0] at hs0 ⊢; rw [hs0]; simp only [hto_of]
            rw [hsh_eq]; rfl
      -- Assemble `IntervalStateData q F`!
      refine ⟨{
        S := walkKCard F k
        states := statesV
        states_nonempty := hstates_ne
        lo := loV
        hi := hiV
        lo_le_hi := fun v r hr => by
          have hne := hcls_ne v r (hstates_hist v r hr)
          dsimp [loV, hiV]; rw [dite_eq_left hne, dite_eq_left hne]
          exact (Finset.inf'_le (f := gRef v) (Finset.mem_filter.mpr ⟨hstates_hist v r hr, hEqv_refl v r (hstates_hist v r hr)⟩)).trans
            (Finset.le_sup' (f := gRef v) (Finset.mem_filter.mpr ⟨hstates_hist v r hr, hEqv_refl v r (hstates_hist v r hr)⟩))
        trans := fun he => transV he
        trans_mem := fun {v w} he {r} hr =>
          Finset.mem_image.mpr ⟨stepIdx he r, hstep_mem he (hstates_hist v r hr), rfl⟩
        shift := fun he => shiftV he
        shift_dvd := fun {v w} he {r} hr => by
          have hrv := (Finset.mem_filter.mp (hstates_hist v r hr)).2
          dsimp [shiftV]; rw [dite_eq_left hrv]
          have hd1 := windowStepSum_mod hq c hc (toWalk r) (pullFut (fref w) (hfref w) he) hrv
          have hd2 := windowStepSum_mod hq c hc (toWalk r) (fref v) (hrv.trans (hfref v).symm)
          have hd3 := circleStep_mod hq (hc _ _ (hpf_isShift (fref w) (hfref w) he))
          have hsub : gVal (pullFut (fref w) (hfref w) he) (toWalk r) rfl hrv - gVal (fref v) (toWalk r) (hfref v) hrv =
              (((c (pullFut (fref w) (hfref w) he)).val : ℤ) - (c (toWalk r)).val - windowStepSum c (toWalk r) (pullFut (fref w) (hfref w) he) hrv) -
              (((c (fref v)).val : ℤ) - (c (toWalk r)).val - windowStepSum c (toWalk r) (fref v) (hrv.trans (hfref v).symm)) := by
            dsimp [gVal]; ring
          rw [hsub]; exact dvd_add (dvd_sub hd1 hd2) hd3
        window_fit := fun {v w} he {r} hr => by
          have hr_hist := hstates_hist v r hr
          have hrv := (Finset.mem_filter.mp hr_hist).2
          have hne_r := hcls_ne v r hr_hist
          have htr_hist : transV he r ∈ histSet w := hrep_mem_hist w _ (hstep_mem he hr_hist)
          have hne_tr := hcls_ne w (transV he r) htr_hist
          -- For EVERY `i ∈ cls v r`, `stepIdx he i ∈ cls w (transV he r)` AND
          -- `gRef w (stepIdx he i) = gRef v i + shiftV he r + circleStep(i, i_e)`!
          have hpt : ∀ i ∈ cls v r,
              stepIdx he i ∈ cls w (transV he r) ∧
              gRef w (stepIdx he i) = gRef v i + shiftV he r +
                circleStep q (c (toWalk i)) (c (toWalk (stepIdx he i))) := fun i hi => by
            have hi_hist := (Finset.mem_filter.mp hi).1
            have hir : hEqv v r i := (Finset.mem_filter.mp hi).2
            have hiv := (Finset.mem_filter.mp hi_hist).2
            have hst_mem := hstep_mem he hi_hist
            have hst_eqv_r : hEqv w (stepIdx he r) (stepIdx he i) := hstep_eqv he hir
            have htr_eqv : hEqv w (transV he r) (stepIdx he i) :=
              hEqv_trans w (transV he r) (stepIdx he r) (stepIdx he i)
                (hEqv_symm w _ _ (hrep_eqv w (stepIdx he r) (hstep_mem he hr_hist))) hst_eqv_r
            refine ⟨Finset.mem_filter.mpr ⟨hst_mem, htr_eqv⟩, ?_⟩
            have hst_walk : toWalk (stepIdx he i) = shiftHist (toWalk i) hiv he := by
              dsimp [stepIdx]; rw [dite_eq_left hiv, hto_of]
            have hst_end := (Finset.mem_filter.mp hst_mem).2
            have hs_id := hstep_id (toWalk i) (fref w) hiv (hfref w) he
            have hrect_ri := hir.2.2 (pullFut (fref w) (hfref w) he) rfl
            dsimp [gRef, shiftV]; rw [dite_eq_left hst_end, dite_eq_left hiv, dite_eq_left hrv]
            have hg_eq : gVal (fref w) (toWalk (stepIdx he i)) (hfref w) hst_end =
                gVal (fref w) (shiftHist (toWalk i) hiv he) (hfref w) (hsh_end _ hiv he) := by
              dsimp [gVal]; congr 2
            rw [hg_eq, hst_walk]; dsimp [gVal]; unfold altRectDiff at hrect_ri; linarith
          simp only [loV, hiV, hne_r, hne_tr, ↓reduceDIte]
          constructor
          · obtain ⟨i, hi_mem, hi_min⟩ := Finset.exists_min_image (cls v r) (gRef v) hne_r
            have hlo_r : (cls v r).inf' hne_r (gRef v) = gRef v i :=
              le_antisymm (Finset.inf'_le _ hi_mem) (Finset.le_inf' _ _ hi_min)
            obtain ⟨hmem_w, hval_w⟩ := hpt i hi_mem
            have hlo_w : (cls w (transV he r)).inf' hne_tr (gRef w) ≤ gRef w (stepIdx he i) :=
              Finset.inf'_le (f := gRef w) hmem_w
            have hb := (circleStep_bounds q (c (toWalk i)) (c (toWalk (stepIdx he i)))).2
            linarith
          · obtain ⟨i, hi_mem, hi_max⟩ := Finset.exists_max_image (cls v r) (gRef v) hne_r
            have hhi_r : (cls v r).sup' hne_r (gRef v) = gRef v i :=
              le_antisymm (Finset.sup'_le _ _ hi_max) (Finset.le_sup' _ hi_mem)
            obtain ⟨hmem_w, hval_w⟩ := hpt i hi_mem
            have hhi_w : gRef w (stepIdx he i) ≤ (cls w (transV he r)).sup' hne_tr (gRef w) :=
              Finset.le_sup' (f := gRef w) hmem_w
            have hb := (circleStep_bounds q (c (toWalk i)) (c (toWalk (stepIdx he i)))).1
            linarith
        const_after_pred := fun P {r₁ r₂} h1 h2 => by
          obtain ⟨i₁, hi1, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨i₂, hi2, rfl⟩ := Finset.mem_image.mp h2
          have hv1 := (Finset.mem_filter.mp hi1).2
          have hv2 := (Finset.mem_filter.mp hi2).2
          rw [hwalkTrans_eq (q - 1) P i₁ hv1, hwalkTrans_eq (q - 1) P i₂ hv2]
          refine hrep_eq _ _ _ ⟨by rw [hto_of]; exact hshiftWalk_end P _ hv1,
            by rw [hto_of]; exact hshiftWalk_end P _ hv2, fun f hf => ?_⟩
          have heq_w : altRectDiff c (toWalk (ofWalk (shiftWalk P (toWalk i₁) hv1)))
                (toWalk (ofWalk (shiftWalk P (toWalk i₂) hv2))) f (fref (P.vert ⟨q - 1, Nat.lt_succ_self _⟩))
                (by rw [hto_of]; exact hshiftWalk_end P _ hv1)
                (by rw [hto_of]; exact hshiftWalk_end P _ hv2) hf (hfref _) =
              altRectDiff c (shiftWalk P (toWalk i₁) hv1) (shiftWalk P (toWalk i₂) hv2) f
                (fref (P.vert ⟨q - 1, Nat.lt_succ_self _⟩))
                (hshiftWalk_end P _ hv1) (hshiftWalk_end P _ hv2) hf (hfref _) := by
            simp only [hto_of]
          rw [heq_w, halt_walk (q - 1) P (toWalk i₁) (toWalk i₂) f (fref _) hv1 hv2 hf (hfref _)]
          exact hrect (P.vert 0) (toWalk i₁) (toWalk i₂) (pullWalk P f hf) (pullWalk P (fref _) (hfref _))
            hv1 hv2 (hpullWalk_start P f hf) (hpullWalk_start P (fref _) (hfref _))
            (fun r hr => by rw [hpullWalk_prefix P f hf r hr, hpullWalk_prefix P (fref _) (hfref _) r hr])
      }⟩
  -- Now prove the main theorem for ALL `n` by strong induction (support + terminal SCC -> `hbuild_data`)!
  have hmain : ∀ (n : ℕ) (F : OrientedDigraph n) (c : WalkK F k → Fin (2 * q + 1)),
      IsWalkHom F (baseHost q hq) k c →
      (∀ (v : Fin n) (h₁ h₂ f₁ f₂ : WalkK F k)
          (hh1 : h₁.vert ⟨k, Nat.lt_succ_self k⟩ = v) (hh2 : h₂.vert ⟨k, Nat.lt_succ_self k⟩ = v)
          (hf1 : f₁.vert 0 = v) (hf2 : f₂.vert 0 = v),
          (∀ t : Fin (k + 1), t.val ≤ min k (q - 1) → f₁.vert t = f₂.vert t) →
          altRectDiff c h₁ h₂ f₁ f₂ hh1 hh2 hf1 hf2 = 0) →
      (∀ w : Fin n → ℝ, ¬PassesStrictTest F.adjMat (2 / ((2 * q + 1 : ℕ) : ℝ)) w) ∧
      (∀ w : Fin n → ℝ, IsProbLaw w →
        (∀ i : Fin n, 0 < w i → 2 / ((2 * q + 1 : ℕ) : ℝ) ≤ (F.adjMat.mulVec w) i) →
        2 * q + 1 ≤ n ∧
        (n = 2 * q + 1 →
          (∃ e : Fin n ≃ Fin (2 * q + 1), ∀ u v, F.adj u v = (baseHost q hq).adj (e u) (e v)) ∧
          (∀ i, w i = 1 / ((2 * q + 1 : ℕ) : ℝ)))) := by
    intro n; induction n using Nat.strong_induction_on with
    | h n ih =>
      intro F c hc hrect
      let p₀ : ℕ := 2 * q + 1
      -- Helper: restricting `(c, hc, hrect)` to any induced subdigraph `inducedDigraph F emb`!
      have hres_c : ∀ {m : ℕ} (emb : Fin m → Fin n) (hemb_inj : Function.Injective emb),
          ∃ c' : WalkK (inducedDigraph F emb) k → Fin (2 * q + 1),
            IsWalkHom (inducedDigraph F emb) (baseHost q hq) k c' ∧
            (∀ (v : Fin m) (h₁ h₂ f₁ f₂ : WalkK (inducedDigraph F emb) k)
              (hh1 : h₁.vert ⟨k, Nat.lt_succ_self k⟩ = v) (hh2 : h₂.vert ⟨k, Nat.lt_succ_self k⟩ = v)
              (hf1 : f₁.vert 0 = v) (hf2 : f₂.vert 0 = v),
              (∀ t : Fin (k + 1), t.val ≤ min k (q - 1) → f₁.vert t = f₂.vert t) →
              altRectDiff c' h₁ h₂ f₁ f₂ hh1 hh2 hf1 hf2 = 0) := fun emb _ => by
        let liftW {t : ℕ} (w : WalkK (inducedDigraph F emb) t) : WalkK F t :=
          ⟨fun i => emb (w.vert i), fun i => w.step i⟩
        refine ⟨fun w => c (liftW w), fun w₁ w₂ ⟨w, h1, h2⟩ =>
          hc (liftW w₁) (liftW w₂) ⟨liftW w, fun i => congrArg emb (h1 i), fun i => congrArg emb (h2 i)⟩, ?_⟩
        intro v h₁ h₂ f₁ f₂ hh1 hh2 hf1 hf2 hagree
        have hsum_eq : ∀ (h f : WalkK (inducedDigraph F emb) k)
            (hmid : h.vert ⟨k, Nat.lt_succ_self k⟩ = f.vert 0),
            windowStepSum (fun w => c (liftW w)) h f hmid =
            windowStepSum c (liftW h) (liftW f) (congrArg emb hmid) := fun h f hmid => by
          unfold windowStepSum
          refine Finset.sum_congr rfl fun j _ => by
            have heq : ∀ r : Fin (k + 1), liftW (slideWindow h f hmid r) =
                slideWindow (liftW h) (liftW f) (congrArg emb hmid) r := fun r => by
              apply WalkK.ext; funext i; dsimp [liftW, slideWindow, walkAppend]; split_ifs <;> rfl
            dsimp only; rw [heq j.castSucc, heq j.succ]
        unfold altRectDiff
        rw [hsum_eq, hsum_eq, hsum_eq, hsum_eq]
        exact hrect (emb v) (liftW h₁) (liftW h₂) (liftW f₁) (liftW f₂)
          (congrArg emb hh1) (congrArg emb hh2) (congrArg emb hf1) (congrArg emb hf2)
          (fun t ht => congrArg emb (hagree t ht))
      -- Unified runner for `w` passing strict or weak test on `F`:
      have hrun : ∀ (strict : Bool) (w : Fin n → ℝ), IsProbLaw w →
          (strict = false → n ≤ p₀) →
          (∀ i, 0 < w i → if strict then 2 / (p₀ : ℝ) < (F.adjMat.mulVec w) i
            else 2 / (p₀ : ℝ) ≤ (F.adjMat.mulVec w) i) →
          (strict = true → False) ∧
          (strict = false → n = p₀ ∧
            (∃ e : Fin n ≃ Fin p₀, ∀ u v, F.adj u v = (baseHost q hq).adj (e u) (e v)) ∧
            (∀ i, w i = 1 / (p₀ : ℝ))) := by
        intro strict w hw hle htest
        -- Support restriction:
        by_cases hall_pos : ∀ i : Fin n, 0 < w i
        swap
        · exfalso; push Not at hall_pos; obtain ⟨u0, hu0⟩ := hall_pos
          have hw0_u0 : w u0 = 0 := le_antisymm hu0 (hw.1 u0)
          let S : Finset (Fin n) := Finset.univ.erase u0
          have hS_card : S.card = n - 1 := by
            dsimp [S]; rw [Finset.card_erase_of_mem (Finset.mem_univ u0), Finset.card_fin]
          have hn_pos : 1 ≤ n := by have := u0.isLt; omega
          let eS : Fin S.card ≃ S := S.equivFin.symm
          let emb (i : Fin S.card) : Fin n := (eS i).1
          have hemb_inj : Function.Injective emb := fun a b hab => eS.injective (Subtype.ext hab)
          obtain ⟨c', hc', hrect'⟩ := hres_c emb hemb_inj
          let F' := inducedDigraph F emb
          let w' : Fin S.card → ℝ := fun i => w (emb i)
          have hw' : IsProbLaw w' :=
            ⟨fun i => hw.1 (emb i), by
              have h1 : ∑ i : Fin S.card, w (emb i) = ∑ x ∈ S, w x := by
                rw [Equiv.sum_comp eS (fun x : S => w x.1), Finset.sum_coe_sort S w]
              rw [h1]; have := Finset.add_sum_erase Finset.univ w (Finset.mem_univ u0)
              dsimp [S]; linarith [hw.2, hw0_u0]⟩
          have hsc : ∀ i : Fin S.card, (F'.adjMat.mulVec w') i = (F.adjMat.mulVec w) (emb i) := fun i => by
            have h1 : ∑ j : Fin S.card, F'.adjMat i j * w' j = ∑ x ∈ S, F.adjMat (emb i) x * w x := by
              change ∑ j : Fin S.card, F.adjMat (emb i) (emb j) * w (emb j) = _
              rw [Equiv.sum_comp eS (fun x : S => F.adjMat (emb i) x.1 * w x.1),
                Finset.sum_coe_sort S (fun x => F.adjMat (emb i) x * w x)]
            have h2 := Finset.add_sum_erase Finset.univ (fun x => F.adjMat (emb i) x * w x) (Finset.mem_univ u0)
            rw [hw0_u0, mul_zero, zero_add] at h2
            change ∑ j : Fin S.card, F'.adjMat i j * w' j = ∑ x : Fin n, F.adjMat (emb i) x * w x
            rw [h1, h2]
          have hih := ih S.card (by omega) F' c' hc' hrect'
          cases strict
          · have hwk' := (hih.2 w' hw' fun i hi => by rw [hsc i]; simpa [p₀] using htest (emb i) hi).1
            have := hle rfl; omega
          · exact hih.1 w' ⟨hw', fun i hi => by rw [hsc i]; simpa [p₀] using htest (emb i) hi⟩
        -- `n ≥ 2` and strong connectivity:
        have hn_ge2 : 2 ≤ n := by
          by_contra hlt
          by_cases hn0 : n = 0
          · subst hn0; have := hw.2; simp at this
          · have hn1 : n = 1 := by omega
            subst hn1
            have ht := htest ⟨0, by omega⟩ (hall_pos ⟨0, by omega⟩)
            have hsc : (F.adjMat.mulVec w) ⟨0, by omega⟩ = 0 := by
              simp [Matrix.mulVec, dotProduct, F.adjMat_diag]
            rw [hsc] at ht
            have hp_pos : (0 : ℝ) < 2 / (p₀ : ℝ) := by positivity
            cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte] at ht <;> linarith
        by_cases hsc : ∀ u v : Fin n, ∃ t : ℕ, F.hasWalk t u v
        swap
        · exfalso; push Not at hsc; obtain ⟨u0, v0, hno⟩ := hsc
          let C : Finset (Fin n) := Finset.univ.filter fun x => ∃ t : ℕ, F.hasWalk t u0 x
          have hu0C : u0 ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, rfl⟩
          have hv0nC : v0 ∉ C := fun hm => let ⟨t, ht⟩ := (Finset.mem_filter.mp hm).2; hno t ht
          have hC_lt : C.card < n := by
            have hlt : C ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.subset_univ _, fun heq => hv0nC (heq.symm ▸ Finset.mem_univ v0)⟩
            simpa using Finset.card_lt_card hlt
          have hC_closed : ∀ u ∈ C, ∀ v : Fin n, F.adj u v = true → v ∈ C := fun u hu v huv => by
            obtain ⟨t, hwalk⟩ := (Finset.mem_filter.mp hu).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t + 1, F.hasWalk_trans hwalk ⟨v, huv, rfl⟩⟩
          let eC : Fin C.card ≃ C := C.equivFin.symm
          let emb (i : Fin C.card) : Fin n := (eC i).1
          have hemb_inj : Function.Injective emb := fun a b hab => eC.injective (Subtype.ext hab)
          obtain ⟨c', hc', hrect'⟩ := hres_c emb hemb_inj
          let F' := inducedDigraph F emb
          let massC : ℝ := ∑ x ∈ C, w x
          have hmass_pos : 0 < massC := Finset.sum_pos (fun x _ => hall_pos x) ⟨u0, hu0C⟩
          have hmass_le : massC ≤ 1 := by
            rw [← hw.2]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => hw.1 x
          let w' : Fin C.card → ℝ := fun i => w (emb i) / massC
          have hw' : IsProbLaw w' :=
            ⟨fun i => div_nonneg (hw.1 _) hmass_pos.le, by
              dsimp [w']; rw [← Finset.sum_div, Equiv.sum_comp eC (fun x : C => w x.1),
                Finset.sum_coe_sort C w, div_self hmass_pos.ne']⟩
          have hscore_ge : ∀ i : Fin C.card, (F.adjMat.mulVec w) (emb i) ≤ (F'.adjMat.mulVec w') i := fun i => by
            have h1 : (F'.adjMat.mulVec w') i = (F.adjMat.mulVec w) (emb i) / massC := by
              change (∑ j : Fin C.card, F.adjMat (emb i) (emb j) * (w (emb j) / massC)) = _
              simp_rw [← mul_div_assoc, ← Finset.sum_div]; congr 1
              rw [Equiv.sum_comp eC (fun x : C => F.adjMat (emb i) x.1 * w x.1),
                Finset.sum_coe_sort C (fun x => F.adjMat (emb i) x * w x)]
              exact Finset.sum_subset (Finset.subset_univ C) fun x _ hx => by
                have hf : F.adj (emb i) x = false := Bool.eq_false_iff.mpr fun h => hx (hC_closed _ (eC i).2 x h)
                simp [OrientedDigraph.adjMat, hf]
            rw [h1, le_div_iff₀ hmass_pos]
            have hnn : 0 ≤ (F.adjMat.mulVec w) (emb i) := by
              show 0 ≤ ∑ x : Fin n, F.adjMat (emb i) x * w x
              exact Finset.sum_nonneg fun x _ => mul_nonneg (F.adjMat_nonneg _ _) (hw.1 x)
            nlinarith
          have hih := ih C.card hC_lt F' c' hc' hrect'
          cases strict
          · have hwk' := (hih.2 w' hw' fun i _ => by
              have ht := htest (emb i) (hall_pos (emb i)); simp only [Bool.false_eq_true, ↓reduceIte] at ht
              linarith [hscore_ge i]).1
            have := hle rfl; omega
          · exact hih.1 w' ⟨hw', fun i _ => by
              have ht := htest (emb i) (hall_pos (emb i)); simp only [↓reduceIte] at ht
              linarith [hscore_ge i]⟩
        -- Strongly connected `n ≥ 2` -> positive in/out degrees -> build `IntervalStateData`!
        have hout : ∀ v : Fin n, ∃ u : Fin n, F.adj v u = true := fun v => by
          let w0 : Fin n := ⟨(v.val + 1) % n, Nat.mod_lt _ (by omega)⟩
          have hne : v ≠ w0 := fun h => by
            have hv := congrArg Fin.val h; dsimp [w0] at hv
            by_cases hlt : v.val + 1 < n
            · rw [Nat.mod_eq_of_lt hlt] at hv; omega
            · have hvn : v.val + 1 = n := by omega
              rw [hvn, Nat.mod_self] at hv; omega
          obtain ⟨t, hw_walk⟩ := hsc v w0
          cases t with
          | zero => exact absurd hw_walk hne
          | succ _ => obtain ⟨u, hvu, _⟩ := hw_walk; exact ⟨u, hvu⟩
        have hin : ∀ v : Fin n, ∃ u : Fin n, F.adj u v = true := fun v => by
          let w0 : Fin n := ⟨(v.val + 1) % n, Nat.mod_lt _ (by omega)⟩
          have hne : w0 ≠ v := fun h => by
            have hv := congrArg Fin.val h; dsimp [w0] at hv
            by_cases hlt : v.val + 1 < n
            · rw [Nat.mod_eq_of_lt hlt] at hv; omega
            · have hvn : v.val + 1 = n := by omega
              rw [hvn, Nat.mod_self] at hv; omega
          obtain ⟨t, hw_walk⟩ := hsc w0 v
          have hlast : ∀ (m : ℕ) (a b : Fin n), a ≠ b → F.hasWalk m a b → ∃ u, F.adj u b = true := by
            intro m; induction m with
            | zero => intro a b hne h; exact absurd h hne
            | succ m ihm =>
                intro a b _ ⟨u, hau, hub⟩
                by_cases hcb : u = b
                · subst hcb; exact ⟨a, hau⟩
                · exact ihm u b hcb hub
          exact hlast t w0 v hne hw_walk
        obtain ⟨D⟩ := hbuild_data F hout hin c hc hrect
        have hres := intervalStateData_no_strict_test_and_min_order hq F D w hw
        constructor
        · intro hst; subst hst; exact hres.1 (fun i hi => by simpa [p₀] using htest i hi)
        · intro hst; subst hst
          have h2 := hres.2 (fun i hi => by simpa [p₀] using htest i hi)
          have hneq : n = p₀ := le_antisymm (hle rfl) h2.1
          exact ⟨hneq, h2.2 hneq⟩
      refine ⟨fun w ⟨hw, hst⟩ => (hrun true w hw (fun h => by cases h) (fun i hi => by simpa [p₀] using hst i hi)).1 rfl,
        fun w hw hwk => ?_⟩
      by_cases hgt : p₀ < n
      · exact ⟨by omega, fun heq => absurd heq (by omega)⟩
      · have hle : n ≤ p₀ := by omega
        have hres := (hrun false w hw (fun _ => hle) (fun i hi => by simpa [p₀] using hwk i hi)).2 rfl
        exact ⟨by omega, fun _ => hres.2⟩
  intro n F c hc hrect
  have hm := hmain n F c hc hrect
  refine ⟨hm.1, fun w hw => ?_, hm.2⟩
  obtain ⟨w', hw'⟩ := (passesStrictTest_iff_rev F (by positivity : (0 : ℝ) < 2 / ((2 * q + 1 : ℕ) : ℝ))).mpr ⟨w, hw⟩
  exact hm.1 w' hw'

/-- **Exact Half-Circle Breach Theorem (`V48` Main Theorem, `k ≤ 2q - 1`):**
    For every `q ≥ 2` and EVERY depth `0 ≤ k ≤ 2q - 1`:
    1. `hostTower q hq k` admits NO strict test above `2 / (2q + 1)` (in EITHER orientation!).
    2. `2 / (2q + 1)` is attained on `hostTower q hq k` (via `hostTower_hom_le : G_0 → G_k`).
    3. Every nonempty induced subdigraph `F` of `hostTower q hq k` on `h` vertices admitting a
       weak `≥ 2 / (2q + 1)` test satisfies `2q + 1 ≤ h`, and if `h = 2q + 1` then
       `F ≅ baseHost q hq` with uniform weight `1 / (2q + 1)`! -/
theorem hostTower_exact_optimum_le_2q_sub_one {q k : ℕ} (hq : 2 ≤ q) (hk : k ≤ 2 * q - 1) :
    let G := hostTower q hq k
    (∀ w : Fin (hostTowerCard q hq k) → ℝ, ¬PassesStrictTest G.adjMat (2 / ((2 * q + 1 : ℕ) : ℝ)) w) ∧
    (∀ w : Fin (hostTowerCard q hq k) → ℝ, ¬PassesStrictTest G.rev.adjMat (2 / ((2 * q + 1 : ℕ) : ℝ)) w) ∧
    (∃ w : Fin (hostTowerCard q hq k) → ℝ, IsProbLaw w ∧
      ∀ i, 0 < w i → 2 / ((2 * q + 1 : ℕ) : ℝ) ≤ (G.adjMat.mulVec w) i) ∧
    (∀ {h : ℕ} (emb : Fin h → Fin (hostTowerCard q hq k)) (w : Fin h → ℝ), IsProbLaw w →
      (∀ i, 0 < w i → 2 / ((2 * q + 1 : ℕ) : ℝ) ≤ ((inducedDigraph G emb).adjMat.mulVec w) i) →
      2 * q + 1 ≤ h ∧
      (h = 2 * q + 1 →
        (∃ e : Fin h ≃ Fin (2 * q + 1),
          ∀ u v, (inducedDigraph G emb).adj u v = (baseHost q hq).adj (e u) (e v)) ∧
        (∀ i, w i = 1 / ((2 * q + 1 : ℕ) : ℝ)))) := by
  intro G
  obtain ⟨c, hc⟩ := (hom_hostTower_iff_isWalkHom hq G k).mp ⟨DigraphHom.id G⟩
  have hrect : ∀ (v : Fin (hostTowerCard q hq k)) (h₁ h₂ f₁ f₂ : WalkK G k)
      (hh1 : h₁.vert ⟨k, Nat.lt_succ_self k⟩ = v) (hh2 : h₂.vert ⟨k, Nat.lt_succ_self k⟩ = v)
      (hf1 : f₁.vert 0 = v) (hf2 : f₂.vert 0 = v),
      (∀ t : Fin (k + 1), t.val ≤ min k (q - 1) → f₁.vert t = f₂.vert t) →
      altRectDiff c h₁ h₂ f₁ f₂ hh1 hh2 hf1 hf2 = 0 :=
    fun _ h₁ h₂ f₁ f₂ hh1 hh2 hf1 hf2 hagree =>
      altRectDiff_eq_zero_of_le_2q_sub_one hq hk c hc h₁ h₂ f₁ f₂ hh1 hh2 hf1 hf2 hagree
  have hG := long_prefix_zero_rect_implies_no_strict_test hq G c hc hrect
  refine ⟨hG.1, hG.2.1, ?_, ?_⟩
  · -- Attainment via pushforward of uniform law along `ι : baseHost q hq → G`!
    let ι : DigraphHom (baseHost q hq) G := hostTower_hom_le q hq (Nat.zero_le k)
    let p₀ := 2 * q + 1
    let w : Fin (hostTowerCard q hq k) → ℝ := fun u =>
      (∑ x ∈ Finset.univ.filter (fun x : Fin p₀ => ι.map x = u), (1 / (p₀ : ℝ)))
    have hw_law : IsProbLaw w :=
      ⟨fun u => Finset.sum_nonneg fun _ _ => by positivity, by
        dsimp [w]; rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
        simp [Finset.sum_const, nsmul_eq_mul, p₀]
        have hp : (0 : ℝ) < (2 * (q : ℝ) + 1) := by positivity
        field_simp [hp.ne']⟩
    refine ⟨w, hw_law, fun u hu => ?_⟩
    have hex : ∃ x : Fin p₀, ι.map x = u := by
      by_contra hnone; push Not at hnone
      have : w u = 0 := Finset.sum_eq_zero fun x hx => absurd (Finset.mem_filter.mp hx).2 (hnone x)
      linarith
    obtain ⟨x, rfl⟩ := hex
    have hpush : ∑ y : Fin p₀, (baseHost q hq).adjMat x y * (1 / (p₀ : ℝ)) ≤ (G.adjMat.mulVec w) (ι.map x) := by
      have heq : (G.adjMat.mulVec w) (ι.map x) = ∑ y : Fin p₀, G.adjMat (ι.map x) (ι.map y) * (1 / (p₀ : ℝ)) := by
        simp only [Matrix.mulVec, dotProduct, w]
        calc ∑ v, G.adjMat (ι.map x) v * ∑ y ∈ Finset.univ.filter (fun y => ι.map y = v), (1 / (p₀ : ℝ))
            = ∑ v, ∑ y ∈ Finset.univ.filter (fun y => ι.map y = v), G.adjMat (ι.map x) (ι.map y) * (1 / (p₀ : ℝ)) :=
                Finset.sum_congr rfl fun v _ => by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2]
          _ = _ := Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
      rw [heq]; refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (by
        dsimp [OrientedDigraph.adjMat]; split_ifs with h1 h2
        · rfl
        · exact absurd (ι.map_adj x y h1) h2
        · norm_num
        · rfl) (by positivity)
    have hbase := (baseHost_exact_optimum_and_unique_minimizer hq).2.2 x
    change ∑ y : Fin p₀, (baseHost q hq).adjMat x y * (1 / (p₀ : ℝ)) = 2 / (p₀ : ℝ) at hbase
    change 2 / (p₀ : ℝ) ≤ _; linarith
  · -- Smallest-order weak maximizer characterization for any induced `F = inducedDigraph G emb`!
    intro h emb w hw hwk
    let F := inducedDigraph G emb
    have hhom : Nonempty (DigraphHom F G) := ⟨⟨emb, fun _ _ hab => hab⟩⟩
    obtain ⟨cF, hcF⟩ := (hom_hostTower_iff_isWalkHom hq F k).mp hhom
    have hrectF : ∀ (v : Fin h) (h₁ h₂ f₁ f₂ : WalkK F k)
        (hh1 : h₁.vert ⟨k, Nat.lt_succ_self k⟩ = v) (hh2 : h₂.vert ⟨k, Nat.lt_succ_self k⟩ = v)
        (hf1 : f₁.vert 0 = v) (hf2 : f₂.vert 0 = v),
        (∀ t : Fin (k + 1), t.val ≤ min k (q - 1) → f₁.vert t = f₂.vert t) →
        altRectDiff cF h₁ h₂ f₁ f₂ hh1 hh2 hf1 hf2 = 0 :=
      fun _ h₁ h₂ f₁ f₂ hh1 hh2 hf1 hf2 hagree =>
        altRectDiff_eq_zero_of_le_2q_sub_one hq hk cF hcF h₁ h₂ f₁ f₂ hh1 hh2 hf1 hf2 hagree
    exact (long_prefix_zero_rect_implies_no_strict_test hq F cF hcF hrectF).2.2 w hw hwk

/-- Helper 2-coordinate concave rounding on `[0, 1]^h` (`V48` §3):
    if `0 ≤ y_j ≤ 1`, `∑ y_j = q + 1/2`, and `t > 0`, then
    `(1 + t)^q * (1 + t/2) ≤ ∏ j, (1 + t * y_j)`. -/
private lemma prod_one_add_mul_ge_half_integer {h q : ℕ} {t : ℝ} (ht : 0 < t) :
    ∀ (r : ℕ) (y : Fin h → ℝ),
      (∀ j, 0 ≤ y j ∧ y j ≤ 1) →
      (∑ j : Fin h, y j = (q : ℝ) + 1 / 2) →
      (Finset.univ.filter fun j : Fin h => 0 < y j ∧ y j < 1).card ≤ r →
      (1 + t) ^ q * (1 + t / 2) ≤ ∏ j : Fin h, (1 + t * y j) := by
  intro r
  induction r with
  | zero =>
      intro y hy hsum hcard
      have hemp : (Finset.univ.filter fun j : Fin h => 0 < y j ∧ y j < 1) = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      have h01 : ∀ j : Fin h, y j = 0 ∨ y j = 1 := fun j => by
        by_contra hne; push Not at hne
        have hm : j ∈ Finset.univ.filter (fun j : Fin h => 0 < y j ∧ y j < 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (hy j).1 hne.1.symm,
            lt_of_le_of_ne (hy j).2 hne.2⟩
        rw [hemp] at hm; exact Finset.notMem_empty _ hm
      have hint : ∑ j : Fin h, y j = ((Finset.univ.filter fun j : Fin h => y j = 1).card : ℝ) := by
        have hpt : ∀ j : Fin h, y j = if y j = 1 then (1 : ℝ) else 0 := fun j => by
          rcases h01 j with h0 | h1
          · simp [h0]
          · simp [h1]
        rw [Finset.sum_congr rfl fun j _ => hpt j, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have : (2 : ℝ) * ((Finset.univ.filter fun j : Fin h => y j = 1).card : ℝ) = (2 * q + 1 : ℕ) := by
        push_cast; linarith
      have hnat : 2 * (Finset.univ.filter fun j : Fin h => y j = 1).card = 2 * q + 1 := by exact_mod_cast this
      omega
  | succ r ih =>
      intro y hy hsum hcard
      let F : Finset (Fin h) := Finset.univ.filter fun j => 0 < y j ∧ y j < 1
      by_cases hle1 : F.card ≤ 1
      · -- At most 1 fractional coordinate -> MUST be exactly 1, equal to `1/2`, with `q` ones!
        have hne : F.Nonempty := by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have h01 : ∀ j : Fin h, y j = 0 ∨ y j = 1 := fun j => by
            by_contra hne; push Not at hne
            have hm : j ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              lt_of_le_of_ne (hy j).1 hne.1.symm, lt_of_le_of_ne (hy j).2 hne.2⟩
            rw [hemp] at hm; exact Finset.notMem_empty _ hm
          have hint : ∑ j : Fin h, y j = ((Finset.univ.filter fun j : Fin h => y j = 1).card : ℝ) := by
            have hpt : ∀ j : Fin h, y j = if y j = 1 then (1 : ℝ) else 0 := fun j => by
              rcases h01 j with h0 | h1
              · simp [h0]
              · simp [h1]
            rw [Finset.sum_congr rfl fun j _ => hpt j, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have : (2 : ℝ) * ((Finset.univ.filter fun j : Fin h => y j = 1).card : ℝ) = (2 * q + 1 : ℕ) := by
            push_cast; linarith
          have hnat : 2 * (Finset.univ.filter fun j : Fin h => y j = 1).card = 2 * q + 1 := by exact_mod_cast this
          omega
        obtain ⟨j0, hj0⟩ := Finset.card_eq_one.mp (le_antisymm hle1 (Finset.Nonempty.card_pos hne))
        have hj0_mem : j0 ∈ F := by rw [hj0]; exact Finset.mem_singleton_self j0
        have hj0_b : 0 < y j0 ∧ y j0 < 1 := (Finset.mem_filter.mp hj0_mem).2
        have h01_rest : ∀ j : Fin h, j ≠ j0 → y j = 0 ∨ y j = 1 := fun j hne => by
          by_contra hnot; push Not at hnot
          have hm : j ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            lt_of_le_of_ne (hy j).1 hnot.1.symm, lt_of_le_of_ne (hy j).2 hnot.2⟩
          rw [hj0, Finset.mem_singleton] at hm; exact hne hm
        let Ones : Finset (Fin h) := (Finset.univ.erase j0).filter fun j => y j = 1
        have hrest_sum : ∑ j ∈ Finset.univ.erase j0, y j = (Ones.card : ℝ) := by
          have hpt : ∀ j ∈ Finset.univ.erase j0, y j = if y j = 1 then (1 : ℝ) else 0 := fun j hj => by
            rcases h01_rest j (Finset.mem_erase.mp hj).1 with h0 | h1
            · simp [h0]
            · simp [h1]
          rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have htot := Finset.add_sum_erase Finset.univ y (Finset.mem_univ j0)
        rw [hsum, hrest_sum] at htot
        have hones_eq : Ones.card = q := by
          have h1 : (Ones.card : ℝ) < (q : ℝ) + 1 / 2 := by linarith
          have h2 : (q : ℝ) - 1 / 2 < (Ones.card : ℝ) := by linarith
          have h1' : (2 * Ones.card : ℕ) < 2 * q + 1 := by
            exact_mod_cast (by linarith : (2 * (Ones.card : ℝ)) < 2 * (q : ℝ) + 1)
          by_cases hq0 : q = 0
          · omega
          · have h2' : 2 * q - 1 < 2 * Ones.card := by
              exact_mod_cast (by rw [Nat.cast_sub (by omega : 1 ≤ 2 * q)]; push_cast; linarith :
                ((2 * q - 1 : ℕ) : ℝ) < ((2 * Ones.card : ℕ) : ℝ))
            omega
        have hj0_val : y j0 = 1 / 2 := by rw [hones_eq] at htot; linarith
        have hprod := Finset.mul_prod_erase Finset.univ (fun j => 1 + t * y j) (Finset.mem_univ j0)
        have hrest_prod : ∏ j ∈ Finset.univ.erase j0, (1 + t * y j) = (1 + t) ^ Ones.card := by
          have hpt : ∀ j ∈ Finset.univ.erase j0, (1 + t * y j) = if y j = 1 then (1 + t) else 1 := fun j hj => by
            rcases h01_rest j (Finset.mem_erase.mp hj).1 with h0 | h1
            · simp [h0]
            · simp [h1]
          rw [Finset.prod_congr rfl hpt, ← Finset.prod_filter, Finset.prod_const]
        rw [← hprod, hrest_prod, hones_eq, hj0_val]; ring_nf; rfl
      · -- At least 2 distinct fractional coordinates `i ≠ j` -> round one to `{0, 1}`!
        have hcard2 : 1 < F.card := by omega
        obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hcard2
        have hib : 0 < y i ∧ y i < 1 := (Finset.mem_filter.mp hi).2
        have hjb : 0 < y j ∧ y j < 1 := (Finset.mem_filter.mp hj).2
        let Sij : ℝ := y i + y j
        let yi' : ℝ := if Sij ≤ 1 then Sij else 1
        let yj' : ℝ := if Sij ≤ 1 then 0 else Sij - 1
        let y' : Fin h → ℝ := fun k => if k = i then yi' else if k = j then yj' else y k
        have hy'_b : ∀ k, 0 ≤ y' k ∧ y' k ≤ 1 := fun k => by
          dsimp [y', yi', yj', Sij]
          split_ifs <;> constructor <;> linarith [hib.1, hib.2, hjb.1, hjb.2, (hy k).1, (hy k).2]
        have hy'_sum : ∑ k : Fin h, y' k = (q : ℝ) + 1 / 2 := by
          rw [← hsum]
          have hdiff : ∑ k : Fin h, (y' k - y k) = 0 := by
            have hpt : ∀ k : Fin h, y' k - y k =
                (if k = i then yi' - y i else 0) + (if k = j then yj' - y j else 0) := fun k => by
              dsimp [y']; by_cases h1 : k = i
              · subst h1; simp [hij]
              · by_cases h2 : k = j
                · subst h2; simp [h1]
                · simp [h1, h2]
            simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ, Finset.mem_univ, ↓reduceIte]
            dsimp [yi', yj', Sij]; split_ifs <;> ring
          rw [Finset.sum_sub_distrib] at hdiff; linarith
        have hF'_sub : (Finset.univ.filter fun k : Fin h => 0 < y' k ∧ y' k < 1) ⊆ F.erase (if Sij ≤ 1 then j else i) := by
          intro k hk
          have hkb := (Finset.mem_filter.mp hk).2
          refine Finset.mem_erase.mpr ⟨?_, ?_⟩
          · split_ifs with hs
            · intro hkj; subst hkj; dsimp [y', yj'] at hkb; rw [ite_eq_right hij.symm, ite_eq_left rfl, ite_eq_left hs] at hkb; linarith
            · intro hki; subst hki; dsimp [y', yi'] at hkb; rw [ite_eq_left rfl, ite_eq_right hs] at hkb; linarith
          · by_cases h1 : k = i
            · subst h1; exact hi
            · by_cases h2 : k = j
              · subst h2; exact hj
              · dsimp [y'] at hkb; rw [ite_eq_right h1, ite_eq_right h2] at hkb
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkb⟩
        have hcard' : (Finset.univ.filter fun k : Fin h => 0 < y' k ∧ y' k < 1).card ≤ r := by
          have hmem : (if Sij ≤ 1 then j else i) ∈ F := by split_ifs; exact hj; exact hi
          have h1 := Finset.card_le_card hF'_sub
          rw [Finset.card_erase_of_mem hmem] at h1; dsimp [F] at h1; omega
        have hpair_le : (1 + t * yi') * (1 + t * yj') ≤ (1 + t * y i) * (1 + t * y j) := by
          dsimp [yi', yj', Sij]; split_ifs with hs
          · nlinarith [mul_pos hib.1 hjb.1, sq_pos_of_pos ht]
          · nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - y i) (by linarith : 0 ≤ 1 - y j), sq_pos_of_pos ht]
        have hprod_le : ∏ k : Fin h, (1 + t * y' k) ≤ ∏ k : Fin h, (1 + t * y k) := by
          have h1 := Finset.mul_prod_erase Finset.univ (fun k => 1 + t * y' k) (Finset.mem_univ i)
          have h2 := Finset.mul_prod_erase (Finset.univ.erase i) (fun k => 1 + t * y' k)
            (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
          have h3 := Finset.mul_prod_erase Finset.univ (fun k => 1 + t * y k) (Finset.mem_univ i)
          have h4 := Finset.mul_prod_erase (Finset.univ.erase i) (fun k => 1 + t * y k)
            (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
          have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, (1 + t * y' k) =
              ∏ k ∈ (Finset.univ.erase i).erase j, (1 + t * y k) :=
            Finset.prod_congr rfl fun k hk => by
              have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
              have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
              dsimp [y']; rw [ite_eq_right hki, ite_eq_right hkj]
          have hnn : 0 ≤ ∏ k ∈ (Finset.univ.erase i).erase j, (1 + t * y k) :=
            Finset.prod_nonneg fun k _ => by nlinarith [(hy k).1]
          have hy'i : y' i = yi' := by dsimp [y']; rw [ite_eq_left rfl]
          have hy'j : y' j = yj' := by dsimp [y']; rw [ite_eq_right hij.symm, ite_eq_left rfl]
          rw [← h1, ← h2, ← h3, ← h4, hrest, hy'i, hy'j]
          nlinarith
        exact (ih y' hy'_b hy'_sum hcard').trans hprod_le

/-- Helper: direct change-of-variables upper bound `|det A| * wordCountZm D t m ≤ ∏ (1 + t y_j)^{-(m+1)}`
    for ANY `y ≥ 0` with `A y ≤ 1`, reusing `integrableOn_pow_mul_exp_neg_mul_Ioi_nat` &
    `integral_pow_mul_exp_neg_mul_Ioi_nat` cleanly! -/
private lemma wordCountZm_upper_bound_from_y {h : ℕ} (D : OrientedDigraph h)
    (hdet0 : D.adjMat.det ≠ 0) (y : Fin h → ℝ) (hy_nn : ∀ i, 0 ≤ y i)
    (hy_row : ∀ i, (D.adjMat.mulVec y) i ≤ 1) {t : ℝ} (ht : 0 < t) (m : ℕ) :
    |D.adjMat.det| * wordCountZm D t m ≤ ∏ j : Fin h, ((1 + t * y j) ^ (m + 1))⁻¹ := by
  have hAT_unit : IsUnit D.adjMat.transpose.det := by
    rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hdet0
  rw [wordCountZm_eq_wordIntegralZm D ht m]
  let posOrth : Set (Fin h → ℝ) := Set.univ.pi fun _ => Set.Ioi (0 : ℝ)
  let g (v : Fin h → ℝ) : ℝ :=
    ∏ j : Fin h, v j ^ m * Real.exp (-(1 + t * y j) * v j) / (m.factorial : ℝ)
  have hle_pt : ∀ u ∈ posOrth,
      Real.exp (-t * ∑ i : Fin h, u i) *
        (∏ j : Fin h, Real.exp (-(D.adjMat.transpose.mulVec u) j) *
          ((D.adjMat.transpose.mulVec u) j) ^ m / (m.factorial : ℝ)) ≤
      g (D.adjMat.transpose.mulVec u) := fun u hu => by
    have hv_nn : ∀ j, 0 ≤ (D.adjMat.transpose.mulVec u) j := fun j => by
      show 0 ≤ ∑ i : Fin h, D.adjMat i j * u i
      exact Finset.sum_nonneg fun i _ => mul_nonneg (D.adjMat_nonneg i j) (le_of_lt (hu i (Set.mem_univ i)))
    have hy_le_sum : dotProduct y (D.adjMat.transpose.mulVec u) ≤ ∑ i : Fin h, u i := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      calc ∑ i : Fin h, (D.adjMat.mulVec y) i * u i
          ≤ ∑ i : Fin h, 1 * u i :=
              Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hy_row i) (le_of_lt (hu i (Set.mem_univ i)))
        _ = ∑ i : Fin h, u i := by simp
    have hexp_le : Real.exp (-t * ∑ i : Fin h, u i) ≤ Real.exp (-t * dotProduct y (D.adjMat.transpose.mulVec u)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hfactor_eq : Real.exp (-t * dotProduct y (D.adjMat.transpose.mulVec u)) *
          (∏ j : Fin h, Real.exp (-(D.adjMat.transpose.mulVec u) j) *
            ((D.adjMat.transpose.mulVec u) j) ^ m / (m.factorial : ℝ)) =
        g (D.adjMat.transpose.mulVec u) := by
      dsimp [g]
      have he : Real.exp (-t * dotProduct y (D.adjMat.transpose.mulVec u)) =
          ∏ j : Fin h, Real.exp (-t * y j * (D.adjMat.transpose.mulVec u) j) := by
        rw [← Real.exp_sum, dotProduct, Finset.mul_sum]
        exact congrArg Real.exp (Finset.sum_congr rfl fun j _ => by ring)
      rw [he, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hre : Real.exp (-t * y j * (D.adjMat.transpose.mulVec u) j) *
            Real.exp (-(D.adjMat.transpose.mulVec u) j) =
          Real.exp (-(1 + t * y j) * (D.adjMat.transpose.mulVec u) j) := by rw [← Real.exp_add]; congr 1; ring
      linear_combination (((D.adjMat.transpose.mulVec u) j) ^ m / (m.factorial : ℝ)) * hre
    have hprod_nn : 0 ≤ ∏ j : Fin h, Real.exp (-(D.adjMat.transpose.mulVec u) j) *
        ((D.adjMat.transpose.mulVec u) j) ^ m / (m.factorial : ℝ) :=
      Finset.prod_nonneg fun j _ => div_nonneg
        (mul_nonneg (le_of_lt (Real.exp_pos _)) (pow_nonneg (hv_nn j) m)) (Nat.cast_nonneg _)
    exact (mul_le_mul_of_nonneg_right hexp_le hprod_nn).trans_eq hfactor_eq
  let Lclm : (Fin h → ℝ) →L[ℝ] (Fin h → ℝ) := (D.adjMat.transpose.mulVecLin).toContinuousLinearMap
  have hinj : Set.InjOn Lclm posOrth := fun u _ v _ huv => by
    have huv' : D.adjMat.transpose.mulVec u = D.adjMat.transpose.mulVec v := huv
    have h1 := congrArg D.adjMat.transpose⁻¹.mulVec huv'
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hAT_unit,
      Matrix.one_mulVec, Matrix.one_mulVec] at h1; exact h1
  have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul MeasureTheory.volume
    (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioi).measurableSet
    (fun u _ => Lclm.hasFDerivAt.hasFDerivWithinAt) hinj g
  have himg_sub : Lclm '' posOrth ⊆ Set.univ.pi (fun _ => Set.Ici (0 : ℝ)) := by
    rintro _ ⟨u, hu, rfl⟩ j _
    show 0 ≤ ∑ i : Fin h, D.adjMat i j * u i
    exact Finset.sum_nonneg fun i _ => mul_nonneg (D.adjMat_nonneg i j) (le_of_lt (hu i (Set.mem_univ i)))
  have hpi : (MeasureTheory.volume : MeasureTheory.Measure (Fin h → ℝ)).restrict posOrth =
      MeasureTheory.Measure.pi fun _ : Fin h => (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Ioi (0 : ℝ)) := by
    rw [MeasureTheory.volume_pi, MeasureTheory.Measure.restrict_pi_pi]
  have hg_int_pos : MeasureTheory.IntegrableOn g posOrth MeasureTheory.volume := by
    change MeasureTheory.Integrable _ _; rw [hpi]
    exact MeasureTheory.Integrable.fintype_prod fun j =>
      (integrableOn_pow_mul_exp_neg_mul_Ioi_nat m (by nlinarith [hy_nn j])).div_const _
  have hg_val : ∫ v in posOrth, g v = ∏ j : Fin h, ((1 + t * y j) ^ (m + 1))⁻¹ := by
    rw [hpi, MeasureTheory.integral_fintype_prod_eq_prod
      (f := fun (j : Fin h) (v : ℝ) => v ^ m * Real.exp (-(1 + t * y j) * v) / (m.factorial : ℝ))]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [MeasureTheory.integral_div, integral_pow_mul_exp_neg_mul_Ioi_nat m (by nlinarith [hy_nn j])]
    have hfne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp [hfne]
  have hdet_clm : |Lclm.det| = |D.adjMat.det| := by
    congr 1; rw [show Lclm.det = LinearMap.det (Matrix.toLin' D.adjMat.transpose) from rfl,
      LinearMap.det_toLin', Matrix.det_transpose]
  have hIoi_ae : posOrth =ᵐ[MeasureTheory.volume] Set.univ.pi (fun _ => Set.Ici (0 : ℝ)) :=
    MeasureTheory.Measure.ae_eq_set_pi fun _ _ => MeasureTheory.Ioi_ae_eq_Ici
  have hg_int_ci : MeasureTheory.IntegrableOn g (Set.univ.pi (fun _ => Set.Ici (0 : ℝ))) MeasureTheory.volume :=
    hg_int_pos.congr_set_ae hIoi_ae.symm
  have hint_gL : MeasureTheory.IntegrableOn (fun u => g (Lclm u)) posOrth MeasureTheory.volume := by
    have hpull := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul MeasureTheory.volume
      (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioi).measurableSet
      (fun u _ => Lclm.hasFDerivAt.hasFDerivWithinAt) hinj g).mp (hg_int_ci.mono_set himg_sub)
    have hpos_det : 0 < |D.adjMat.det| := abs_pos.mpr hdet0
    have heq_f : (fun u => |Lclm.det| • g (Lclm u)) = fun u => |D.adjMat.det| * g (Lclm u) :=
      funext fun u => by rw [hdet_clm, smul_eq_mul]
    rw [heq_f] at hpull
    exact (hpull.const_mul |D.adjMat.det|⁻¹).congr
      (Filter.Eventually.of_forall fun u => inv_mul_cancel_left₀ (ne_of_gt hpos_det) (g (Lclm u)))
  have hint_int : MeasureTheory.IntegrableOn (fun u : Fin h → ℝ =>
      Real.exp (-t * ∑ i : Fin h, u i) *
        ∏ j : Fin h, Real.exp (-(D.adjMat.transpose.mulVec u) j) *
          ((D.adjMat.transpose.mulVec u) j) ^ m / (m.factorial : ℝ)) posOrth MeasureTheory.volume := by
    refine hint_gL.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioi).measurableSet]
      with u hu
    have hv_nn : ∀ j, 0 ≤ (D.adjMat.transpose.mulVec u) j := fun j => by
      show 0 ≤ ∑ i : Fin h, D.adjMat i j * u i
      exact Finset.sum_nonneg fun i _ => mul_nonneg (D.adjMat_nonneg i j) (le_of_lt (hu i (Set.mem_univ i)))
    have hnn : 0 ≤ Real.exp (-t * ∑ i : Fin h, u i) *
        ∏ j : Fin h, Real.exp (-(D.adjMat.transpose.mulVec u) j) *
          ((D.adjMat.transpose.mulVec u) j) ^ m / (m.factorial : ℝ) :=
      mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun j _ => div_nonneg
        (mul_nonneg (Real.exp_pos _).le (pow_nonneg (hv_nn j) m)) (Nat.cast_nonneg _))
    rw [Real.norm_of_nonneg hnn]; exact hle_pt u hu
  calc |D.adjMat.det| * wordIntegralZm D t m
      ≤ |D.adjMat.det| * ∫ u in posOrth, g (Lclm u) :=
          mul_le_mul_of_nonneg_left (MeasureTheory.setIntegral_mono_on hint_int hint_gL
            (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioi).measurableSet hle_pt) (abs_nonneg _)
    _ = ∫ v in Lclm '' posOrth, g v := by
          rw [hcov, hdet_clm]; simp_rw [smul_eq_mul]; rw [MeasureTheory.integral_const_mul]
    _ ≤ ∫ v in Set.univ.pi (fun _ => Set.Ici (0 : ℝ)), g v :=
          MeasureTheory.setIntegral_mono_set hg_int_ci
            (by filter_upwards [MeasureTheory.ae_restrict_mem (isClosed_set_pi fun _ _ => isClosed_Ici).measurableSet]
                  with v hv
                exact Finset.prod_nonneg fun j _ => div_nonneg
                  (mul_nonneg (pow_nonneg (hv j (Set.mem_univ j)) m) (Real.exp_pos _).le) (Nat.cast_nonneg _))
            himg_sub.eventuallyLE
    _ = ∫ v in posOrth, g v := MeasureTheory.setIntegral_congr_set hIoi_ae.symm
    _ = ∏ j : Fin h, ((1 + t * y j) ^ (m + 1))⁻¹ := hg_val

/-- **Sharpened Word Bound at Depths `k ≤ 2q - 1` (`V48` §3; Monograph Eq. 13.5):**
    For every `q ≥ 2`, `k ≤ 2q - 1`, every nonempty induced subdigraph `D` of `hostTower q hq k`,
    every `t > 0`, and every `m : ℕ`:
    `|det A| * Z_m(A, t) * ((1 + t)^q * (1 + t / 2))^(m + 1) ≤ 1`! -/
theorem hostTower_sharpened_word_bound_le_2q_sub_one {q k h : ℕ} (hq : 2 ≤ q) (hk : k ≤ 2 * q - 1)
    (hh : 0 < h) (emb : Fin h → Fin (hostTowerCard q hq k)) {t : ℝ} (ht : 0 < t) (m : ℕ) :
    let D := inducedDigraph (hostTower q hq k) emb
    |D.adjMat.det| * wordCountZm D t m * ((1 + t) ^ q * (1 + t / 2)) ^ (m + 1) ≤ 1 := by
  intro D
  by_cases hdet0 : D.adjMat.det = 0
  · simp [hdet0]
  -- Since `D → hostTower q hq k`, `D.rev` admits NO strict `> 2 / (2q + 1)` test!
  have hno_rev : ∀ r : Fin h → ℝ, ¬PassesStrictTest D.rev.adjMat (2 / ((2 * q + 1 : ℕ) : ℝ)) r := by
    obtain ⟨cD, hcD⟩ := (hom_hostTower_iff_isWalkHom hq D k).mp ⟨⟨emb, fun _ _ hab => hab⟩⟩
    exact (long_prefix_zero_rect_implies_no_strict_test hq D cD hcD
      (fun _ h₁ h₂ f₁ f₂ hh1 hh2 hf1 hf2 hagree =>
        altRectDiff_eq_zero_of_le_2q_sub_one hq hk cD hcD h₁ h₂ f₁ f₂ hh1 hh2 hf1 hf2 hagree)).2.1
  -- Separating hyperplane gives `y ≥ 0, A y ≤ 1, ∑ y = (2q + 1) / 2 = q + 1/2`!
  set b0 : ℝ := 2 / ((2 * q + 1 : ℕ) : ℝ)
  have hb0_pos : 0 < b0 := by dsimp [b0]; positivity
  let M : Matrix (Fin h) (Fin h) ℝ := D.adjMat.transpose - b0 • allOnesMat h
  have hy_ex : ∃ y : Fin h → ℝ, (∀ i, 0 ≤ y i) ∧ (∀ i, (D.adjMat.mulVec y) i ≤ 1) ∧
      ∑ i : Fin h, y i = (q : ℝ) + 1 / 2 := by
    rcases exists_dual_or_strict_primal hh M with ⟨y, hy_nn, hy_sum, hy_le⟩ | ⟨r, hr_nn, hr_sum, hr_pos⟩
    · refine ⟨fun i => (1 / b0) * y i, fun i => mul_nonneg (by positivity) (hy_nn i), fun i => ?_, ?_⟩
      · have hi := hy_le i
        have hmt : (M.transpose.mulVec y) i = (D.adjMat.mulVec y) i - b0 := by
          simp only [M, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.sub_apply,
            Matrix.smul_apply, allOnesMat, Matrix.of_apply, smul_eq_mul, mul_one,
            sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hy_sum]
        rw [hmt] at hi
        have hmul : (D.adjMat.mulVec (fun j => (1 / b0) * y j)) i = (1 / b0) * (D.adjMat.mulVec y) i := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [hmul]; have := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 1 / b0)
        field_simp [hb0_pos.ne'] at this ⊢; linarith
      · rw [← Finset.mul_sum, hy_sum, mul_one]; dsimp [b0]; rw [one_div, inv_div]; push_cast; ring
    · exfalso; refine hno_rev r ⟨⟨hr_nn, hr_sum⟩, fun i _ => ?_⟩
      have hi := hr_pos i
      have hm : (M.mulVec r) i = (D.rev.adjMat.mulVec r) i - b0 := by
        simp only [M, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply,
          allOnesMat, Matrix.of_apply, smul_eq_mul, mul_one,
          sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hr_sum]; rfl
      rw [hm] at hi; linarith
  obtain ⟨y, hy_nn, hy_row, hy_sum⟩ := hy_ex
  have hy_le1 : ∀ j : Fin h, y j ≤ 1 := fun j => by
    have hcol_ne : ∃ i : Fin h, D.adjMat i j = 1 := by
      by_contra hall; push Not at hall
      have h0 : ∀ i, D.adjMat i j = 0 := fun i => by
        dsimp [OrientedDigraph.adjMat] at hall ⊢
        cases ha : D.adj i j
        · rfl
        · exact absurd (by simp [ha]) (hall i)
      exact hdet0 (Matrix.det_eq_zero_of_column_eq_zero j h0)
    obtain ⟨i, hi⟩ := hcol_ne
    have hsingle : D.adjMat i j * y j ≤ (D.adjMat.mulVec y) i :=
      Finset.single_le_sum (fun r _ => mul_nonneg (D.adjMat_nonneg i r) (hy_nn r)) (Finset.mem_univ j)
    rw [hi, one_mul] at hsingle; linarith [hy_row i]
  have hstep1 := wordCountZm_upper_bound_from_y D hdet0 y hy_nn hy_row ht m
  have hprod_ge := prod_one_add_mul_ge_half_integer ht h y (fun j => ⟨hy_nn j, hy_le1 j⟩) hy_sum
    (Finset.card_le_univ _ |>.trans (by simp))
  have hpow_ge : ((1 + t) ^ q * (1 + t / 2)) ^ (m + 1) ≤ ∏ j : Fin h, (1 + t * y j) ^ (m + 1) := by
    rw [Finset.prod_pow]; exact pow_le_pow_left₀ (by positivity) hprod_ge (m + 1)
  have hprod_pos : 0 < ∏ j : Fin h, (1 + t * y j) ^ (m + 1) :=
    Finset.prod_pos fun j _ => pow_pos (by nlinarith [hy_nn j]) _
  calc |D.adjMat.det| * wordCountZm D t m * ((1 + t) ^ q * (1 + t / 2)) ^ (m + 1)
      ≤ (∏ j : Fin h, ((1 + t * y j) ^ (m + 1))⁻¹) * (∏ j : Fin h, (1 + t * y j) ^ (m + 1)) :=
          mul_le_mul hstep1 hpow_ge (by positivity)
            (Finset.prod_nonneg fun j _ => inv_nonneg.mpr (pow_nonneg (by nlinarith [hy_nn j]) _))
    _ = 1 := by rw [Finset.prod_inv_distrib, inv_mul_cancel₀ hprod_pos.ne']

/-- Helper greedy-deletion lemma powering BOTH `V49` §3.2 (Eq. 14) and `V48` §6.1 (Eq. 20)! -/
private theorem greedy_deleted_edge_and_vertex_bounds {h : ℕ} (hh : 0 < h) (F F' : OrientedDigraph h)
    (hsub : ∀ i j, F'.adj i j = true → F.adj i j = true)
    (z : Fin h → ℝ) (hz_pos : ∀ i, 0 < z i) (hFz : ∀ i, (F.adjMat.mulVec z) i = 1)
    {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hno_F' : ∀ w : Fin h → ℝ, ¬PassesStrictTest F'.adjMat b w) :
    let s : ℝ := ∑ i : Fin h, z i
    let δ : ℝ := 1 - b * s
    (0 < δ →
      δ ^ 2 / (2 * (1 - b)) ≤
        ∑ i : Fin h, ∑ j : Fin h, if F.adj i j = true ∧ F'.adj i j = false then z i * z j else 0) ∧
    (∀ S : Finset (Fin h),
      (∀ w : Fin h → ℝ, IsProbLaw w → (∀ i ∈ S, w i = 0) → ¬PassesStrictTest F.adjMat b w) →
      δ / (1 - b) ≤ ∑ i ∈ S, z i) := by
  intro s δ
  have hs_ge1 : 1 ≤ s := by
    have h0 := hFz ⟨0, hh⟩
    have hle : (F.adjMat.mulVec z) ⟨0, hh⟩ ≤ s := by
      show ∑ j : Fin h, F.adjMat ⟨0, hh⟩ j * z j ≤ ∑ j : Fin h, z j
      refine Finset.sum_le_sum fun j _ => ?_
      have := F.adjMat_le_one ⟨0, hh⟩ j; nlinarith [hz_pos j]
    linarith
  constructor
  · intro hδ
    have hind : ∀ (r : ℕ) (U : Finset (Fin h)), U.card ≤ r →
        let u : ℝ := ∑ i ∈ Uᶜ, z i
        (max 0 (δ - (1 - b) * u)) ^ 2 / (2 * (1 - b)) ≤
          ∑ i ∈ U, ∑ j ∈ U, if F.adj i j = true ∧ F'.adj i j = false then z i * z j else 0 := by
      intro r; induction r with
      | zero =>
          intro U hU u
          have hemp : U = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hU)
          have hu_eq : u = s := by dsimp [u, s]; rw [hemp, Finset.compl_empty]
          have hle0 : δ - (1 - b) * u ≤ 0 := by rw [hu_eq]; dsimp [δ]; linarith
          rw [max_eq_left hle0, hemp]; simp
      | succ r ih =>
          intro U hU u
          by_cases hneg : δ - (1 - b) * u ≤ 0
          · rw [max_eq_left hneg]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
            exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
              split_ifs; exact mul_nonneg (hz_pos i).le (hz_pos j).le; rfl
          · push Not at hneg
            have hU_ne : U.Nonempty := by
              by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
              have hu_eq : u = s := by dsimp [u, s]; rw [hemp, Finset.compl_empty]
              rw [hu_eq] at hneg; dsimp [δ] at hneg; linarith
            let M : ℝ := ∑ i ∈ U, z i
            have hM_eq : M = s - u := by
              have := Finset.sum_add_sum_compl U z; dsimp [M, u, s]; linarith
            have hM_pos : 0 < M := Finset.sum_pos (fun i _ => hz_pos i) hU_ne
            let w : Fin h → ℝ := fun i => if i ∈ U then z i / M else 0
            have hw_law : IsProbLaw w :=
              ⟨fun i => by dsimp [w]; split_ifs; exact div_nonneg (hz_pos i).le hM_pos.le; rfl, by
                dsimp [w]; rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
                  ← Finset.sum_div, div_self hM_pos.ne']⟩
            have hex_bad : ∃ i0 ∈ U, (F'.adjMat.mulVec w) i0 ≤ b := by
              by_contra hall; push Not at hall
              refine hno_F' w ⟨hw_law, fun i hi => ?_⟩
              have hiU : i ∈ U := by
                by_contra hnot; dsimp [w] at hi; rw [ite_eq_right hnot] at hi; linarith
              exact hall i hiU
            obtain ⟨i0, hi0_mem, hi0_le⟩ := hex_bad
            have hF'_sum : ∑ j ∈ U, F'.adjMat i0 j * z j ≤ b * M := by
              have heq : (F'.adjMat.mulVec w) i0 = (∑ j ∈ U, F'.adjMat i0 j * z j) / M := by
                change (∑ j : Fin h, F'.adjMat i0 j * (if j ∈ U then z j / M else 0)) = _
                calc ∑ j : Fin h, F'.adjMat i0 j * (if j ∈ U then z j / M else 0)
                    = ∑ j : Fin h, if j ∈ U then (F'.adjMat i0 j * z j) / M else 0 :=
                        Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
                  _ = ∑ j ∈ U, (F'.adjMat i0 j * z j) / M := by
                        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
                  _ = (∑ j ∈ U, F'.adjMat i0 j * z j) / M := (Finset.sum_div _ _ _).symm
              rw [heq, div_le_iff₀ hM_pos] at hi0_le; exact hi0_le
            have hF_sum : 1 - u ≤ ∑ j ∈ U, F.adjMat i0 j * z j := by
              have hsp := Finset.sum_add_sum_compl U (fun j => F.adjMat i0 j * z j)
              have hcomp : ∑ j ∈ Uᶜ, F.adjMat i0 j * z j ≤ u :=
                Finset.sum_le_sum fun j _ => by have := F.adjMat_le_one i0 j; nlinarith [hz_pos j]
              have h1 : (F.adjMat.mulVec z) i0 = 1 := hFz i0
              change ∑ j : Fin h, F.adjMat i0 j * z j = 1 at h1
              linarith
            have hrow_ge : δ - (1 - b) * u ≤
                ∑ j ∈ U, if F.adj i0 j = true ∧ F'.adj i0 j = false then z j else 0 := by
              have hpt : ∀ j ∈ U, F.adjMat i0 j * z j - F'.adjMat i0 j * z j =
                  if F.adj i0 j = true ∧ F'.adj i0 j = false then z j else 0 := fun j _ => by
                dsimp [OrientedDigraph.adjMat]
                cases h1 : F.adj i0 j <;> cases h2 : F'.adj i0 j
                · simp
                · exact absurd (hsub i0 j h2) (by simp [h1])
                · simp
                · simp
              have hsub_eq : (∑ j ∈ U, F.adjMat i0 j * z j) - (∑ j ∈ U, F'.adjMat i0 j * z j) =
                  ∑ j ∈ U, if F.adj i0 j = true ∧ F'.adj i0 j = false then z j else 0 := by
                rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl hpt
              rw [← hsub_eq]; dsimp [δ]; nlinarith [hM_eq]
            let U' := U.erase i0
            have hU'_card : U'.card ≤ r := by
              dsimp [U']; rw [Finset.card_erase_of_mem hi0_mem]; omega
            have hu'_eq : ∑ i ∈ U'ᶜ, z i = u + z i0 := by
              have h1 := Finset.sum_add_sum_compl U' z
              have h2 := Finset.add_sum_erase U z hi0_mem
              dsimp [U', u, M, s] at h1 h2 hM_eq ⊢; linarith
            have hih := ih U' hU'_card
            rw [hu'_eq] at hih
            have hsplit : ∑ i ∈ U, ∑ j ∈ U, (if F.adj i j = true ∧ F'.adj i j = false then z i * z j else 0) ≥
                (∑ j ∈ U, if F.adj i0 j = true ∧ F'.adj i0 j = false then z i0 * z j else 0) +
                ∑ i ∈ U', ∑ j ∈ U', if F.adj i j = true ∧ F'.adj i j = false then z i * z j else 0 := by
              have h1 := Finset.add_sum_erase U (fun i => ∑ j ∈ U, if F.adj i j = true ∧ F'.adj i j = false then z i * z j else 0) hi0_mem
              have h2 : ∑ i ∈ U', ∑ j ∈ U', (if F.adj i j = true ∧ F'.adj i j = false then z i * z j else 0) ≤
                  ∑ i ∈ U', ∑ j ∈ U, if F.adj i j = true ∧ F'.adj i j = false then z i * z j else 0 :=
                Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i0 U)
                  fun j _ _ => by split_ifs; exact mul_nonneg (hz_pos i).le (hz_pos j).le; rfl
              linarith
            have hrow_mul : z i0 * (δ - (1 - b) * u) ≤
                ∑ j ∈ U, if F.adj i0 j = true ∧ F'.adj i0 j = false then z i0 * z j else 0 := by
              have h1 : z i0 * (∑ j ∈ U, if F.adj i0 j = true ∧ F'.adj i0 j = false then z j else 0) =
                  ∑ j ∈ U, if F.adj i0 j = true ∧ F'.adj i0 j = false then z i0 * z j else 0 := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
              rw [← h1]; exact mul_le_mul_of_nonneg_left hrow_ge (hz_pos i0).le
            -- Pure 2-line quadratic step: `a^2 ≤ (max 0 (a - c))^2 + 2 * a * c`!
            set a : ℝ := δ - (1 - b) * u
            set c : ℝ := (1 - b) * z i0
            have hc_pos : 0 < c := mul_pos (by linarith) (hz_pos i0)
            have hquad : a ^ 2 ≤ (max 0 (a - c)) ^ 2 + 2 * a * c := by
              by_cases hac : a ≤ c
              · rw [max_eq_left (by linarith)]; nlinarith
              · rw [max_eq_right (by linarith)]; nlinarith [sq_nonneg c]
            have hdiv : a ^ 2 / (2 * (1 - b)) ≤ (max 0 (a - c)) ^ 2 / (2 * (1 - b)) + z i0 * a := by
              have hden : 0 < 2 * (1 - b) := by linarith
              rw [div_le_iff₀ hden, add_mul, div_mul_cancel₀ _ hden.ne']
              have : z i0 * a * (2 * (1 - b)) = 2 * a * c := by dsimp [c]; ring
              linarith
            have hrew_a : δ - (1 - b) * (u + z i0) = a - c := by dsimp [a, c]; ring
            dsimp only at hih; rw [hrew_a] at hih
            rw [max_eq_right hneg.le]; linarith
    have h0 := hind h Finset.univ (by simp)
    simp only [Finset.compl_univ, Finset.sum_empty, mul_zero, sub_zero, max_eq_right hδ.le] at h0
    exact h0
  · intro S hno_S
    by_cases hSc : Sᶜ.Nonempty
    · let M : ℝ := ∑ i ∈ Sᶜ, z i
      have hM_pos : 0 < M := Finset.sum_pos (fun i _ => hz_pos i) hSc
      have hM_eq : M = s - ∑ i ∈ S, z i := by
        have := Finset.sum_add_sum_compl S z; dsimp [M, s]; linarith
      let w : Fin h → ℝ := fun i => if i ∈ Sᶜ then z i / M else 0
      have hw_law : IsProbLaw w :=
        ⟨fun i => by dsimp [w]; split_ifs; exact div_nonneg (hz_pos i).le hM_pos.le; rfl, by
          dsimp [w]; rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            ← Finset.sum_div, div_self hM_pos.ne']⟩
      have hw_zero : ∀ i ∈ S, w i = 0 := fun i hi => by
        dsimp [w]; rw [ite_eq_right (by simpa using hi)]
      have hex_bad : ∃ i0 ∈ Sᶜ, (F.adjMat.mulVec w) i0 ≤ b := by
        by_contra hall; push Not at hall
        refine hno_S w hw_law hw_zero ⟨hw_law, fun i hi => ?_⟩
        have hiS : i ∈ Sᶜ := by by_contra hnot; dsimp [w] at hi; rw [ite_eq_right hnot] at hi; linarith
        exact hall i hiS
      obtain ⟨i0, _, hi0_le⟩ := hex_bad
      have hF_le : ∑ j ∈ Sᶜ, F.adjMat i0 j * z j ≤ b * M := by
        have heq : (F.adjMat.mulVec w) i0 = (∑ j ∈ Sᶜ, F.adjMat i0 j * z j) / M := by
          simp only [Matrix.mulVec, dotProduct, w]
          calc ∑ j : Fin h, F.adjMat i0 j * (if j ∈ Sᶜ then z j / M else 0)
              = ∑ j : Fin h, if j ∈ Sᶜ then (F.adjMat i0 j * z j) / M else 0 :=
                  Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
            _ = ∑ j ∈ Sᶜ, (F.adjMat i0 j * z j) / M := by
                  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
            _ = (∑ j ∈ Sᶜ, F.adjMat i0 j * z j) / M := (Finset.sum_div _ _ _).symm
        rw [heq, div_le_iff₀ hM_pos] at hi0_le; exact hi0_le
      have hF_ge : 1 - ∑ j ∈ S, z j ≤ ∑ j ∈ Sᶜ, F.adjMat i0 j * z j := by
        have hsp := Finset.sum_add_sum_compl S (fun j => F.adjMat i0 j * z j)
        have hS_le : ∑ j ∈ S, F.adjMat i0 j * z j ≤ ∑ j ∈ S, z j :=
          Finset.sum_le_sum fun j _ => by have := F.adjMat_le_one i0 j; nlinarith [hz_pos j]
        have h1 : (F.adjMat.mulVec z) i0 = 1 := hFz i0
        change ∑ j : Fin h, F.adjMat i0 j * z j = 1 at h1; linarith
      rw [div_le_iff₀ (by linarith : 0 < 1 - b)]; dsimp [δ]; nlinarith [hM_eq]
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hSc
      rw [hSc, div_le_iff₀ (by linarith : 0 < 1 - b)]; dsimp [δ, s] at *; nlinarith

/-- **Arbitrary-Depth Quantitative Long-Prefix Winding Hitting-Set Bounds (`V49` §3.2, Eq. 14):**
    Let `F` have `A x = Aᵀ y = 1, x, y > 0, s = ∑ x = ∑ y`, `b₀ = 2 / (2q + 1)`, `δ = 1 - b₀ s > 0`,
    and let `c : WalkK F k → Fin (2q + 1)` be ANY `k`-walk coloring (`k` arbitrary!).
    1. For ANY edge set `B` intersecting every nonzero `(q - 1)`-prefix alternating rectangle
       (i.e. removing `B` leaves all `min k (q - 1)`-prefix alternating rectangles equal to `0`),
       BOTH `z = x` and `z = y` satisfy `∑_{(i,j)∈B} z_i z_j ≥ δ² / (2(1 - b₀))`.
    2. For ANY vertex set `S` intersecting every nonzero `(q - 1)`-prefix alternating rectangle,
       BOTH `z = x` and `z = y` satisfy `∑_{i∈S} z_i ≥ δ / (1 - b₀)`. -/
theorem winding_hitting_set_quantitative_bounds {h q k : ℕ} (hh : 0 < h) (hq : 2 ≤ q) (F : OrientedDigraph h)
    (x y : Fin h → ℝ) (hx_pos : ∀ i, 0 < x i) (hy_pos : ∀ i, 0 < y i)
    (hAx : ∀ i, (F.adjMat.mulVec x) i = 1) (hAy : ∀ i, (F.adjMat.transpose.mulVec y) i = 1)
    (c : WalkK F k → Fin (2 * q + 1)) (hc : IsWalkHom F (baseHost q hq) k c) :
    let b₀ : ℝ := 2 / ((2 * q + 1 : ℕ) : ℝ)
    let s : ℝ := ∑ i : Fin h, x i
    let δ : ℝ := 1 - b₀ * s
    (∀ (B : Finset (Fin h × Fin h)),
      (∀ (v : Fin h) (h₁ h₂ f₁ f₂ : WalkK F k)
          (hh1 : h₁.vert ⟨k, Nat.lt_succ_self k⟩ = v) (hh2 : h₂.vert ⟨k, Nat.lt_succ_self k⟩ = v)
          (hf1 : f₁.vert 0 = v) (hf2 : f₂.vert 0 = v),
          (∀ t : Fin (k + 1), t.val ≤ min k (q - 1) → f₁.vert t = f₂.vert t) →
          (∀ j : Fin k, (h₁.vert j.castSucc, h₁.vert j.succ) ∉ B ∧
            (h₂.vert j.castSucc, h₂.vert j.succ) ∉ B ∧
            (f₁.vert j.castSucc, f₁.vert j.succ) ∉ B ∧
            (f₂.vert j.castSucc, f₂.vert j.succ) ∉ B) →
          altRectDiff c h₁ h₂ f₁ f₂ hh1 hh2 hf1 hf2 = 0) →
      0 < δ →
      δ ^ 2 / (2 * (1 - b₀)) ≤ (∑ i : Fin h, ∑ j : Fin h, if (i, j) ∈ B then x i * x j else 0) ∧
      δ ^ 2 / (2 * (1 - b₀)) ≤ (∑ i : Fin h, ∑ j : Fin h, if (i, j) ∈ B then y i * y j else 0)) ∧
    (∀ (S : Finset (Fin h)),
      (∀ (v : Fin h) (h₁ h₂ f₁ f₂ : WalkK F k)
          (hh1 : h₁.vert ⟨k, Nat.lt_succ_self k⟩ = v) (hh2 : h₂.vert ⟨k, Nat.lt_succ_self k⟩ = v)
          (hf1 : f₁.vert 0 = v) (hf2 : f₂.vert 0 = v),
          (∀ t : Fin (k + 1), t.val ≤ min k (q - 1) → f₁.vert t = f₂.vert t) →
          (∀ t : Fin (k + 1), h₁.vert t ∉ S ∧ h₂.vert t ∉ S ∧ f₁.vert t ∉ S ∧ f₂.vert t ∉ S) →
          altRectDiff c h₁ h₂ f₁ f₂ hh1 hh2 hf1 hf2 = 0) →
      δ / (1 - b₀) ≤ (∑ i ∈ S, x i) ∧ δ / (1 - b₀) ≤ (∑ i ∈ S, y i)) := by
  intro b₀ s δ
  have hb0_pos : 0 < b₀ := by dsimp [b₀]; positivity
  have hb0_lt1 : b₀ < 1 := by
    dsimp [b₀]; rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 2 < 2 * q + 1)
  have hsy_eq : ∑ i : Fin h, y i = s := by
    calc ∑ i : Fin h, y i = dotProduct y (fun _ => 1) := by simp [dotProduct]
      _ = dotProduct y (F.adjMat.mulVec x) := by rw [show F.adjMat.mulVec x = fun _ => 1 from funext hAx]
      _ = dotProduct (F.adjMat.transpose.mulVec y) x := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = dotProduct (fun _ => 1) x := by rw [show F.adjMat.transpose.mulVec y = fun _ => 1 from funext hAy]
      _ = s := by simp [dotProduct, s]
  constructor
  · intro B hB hδ
    let F' : OrientedDigraph h :=
      { adj := fun i j => F.adj i j && !decide ((i, j) ∈ B)
        irrefl := fun i => by simp [F.irrefl]
        antisymm := fun i j hij => by
          rw [Bool.and_eq_true] at hij; simp [F.antisymm i j hij.1] }
    have hF'_sub : ∀ i j, F'.adj i j = true → F.adj i j = true := fun i j hij => (Bool.and_eq_true _ _ |>.mp hij).1
    have hF'_notB : ∀ i j, F'.adj i j = true → (i, j) ∉ B := fun i j hij => by
      have h2 := (Bool.and_eq_true _ _ |>.mp hij).2; simpa using h2
    let liftW {t : ℕ} (w : WalkK F' t) : WalkK F t := ⟨w.vert, fun j => hF'_sub _ _ (w.step j)⟩
    let c' : WalkK F' k → Fin (2 * q + 1) := fun w => c (liftW w)
    have hc' : IsWalkHom F' (baseHost q hq) k c' := fun w₁ w₂ ⟨w, h1, h2⟩ =>
      hc (liftW w₁) (liftW w₂) ⟨liftW w, h1, h2⟩
    have hrect' : ∀ (v : Fin h) (h₁ h₂ f₁ f₂ : WalkK F' k)
        (hh1 : h₁.vert ⟨k, Nat.lt_succ_self k⟩ = v) (hh2 : h₂.vert ⟨k, Nat.lt_succ_self k⟩ = v)
        (hf1 : f₁.vert 0 = v) (hf2 : f₂.vert 0 = v),
        (∀ t : Fin (k + 1), t.val ≤ min k (q - 1) → f₁.vert t = f₂.vert t) →
        altRectDiff c' h₁ h₂ f₁ f₂ hh1 hh2 hf1 hf2 = 0 := fun v h₁ h₂ f₁ f₂ hh1 hh2 hf1 hf2 hagree => by
      have hsum_eq : ∀ (ha fa : WalkK F' k) (hm : ha.vert ⟨k, Nat.lt_succ_self k⟩ = fa.vert 0),
          windowStepSum c' ha fa hm = windowStepSum c (liftW ha) (liftW fa) hm := fun ha fa hm => by
        unfold windowStepSum; refine Finset.sum_congr rfl fun j _ => by
          have heq : ∀ r : Fin (k + 1), liftW (slideWindow ha fa hm r) = slideWindow (liftW ha) (liftW fa) hm r :=
            fun _ => WalkK.ext rfl
          dsimp [c']; rw [heq j.castSucc, heq j.succ]
      unfold altRectDiff; rw [hsum_eq, hsum_eq, hsum_eq, hsum_eq]
      exact hB v (liftW h₁) (liftW h₂) (liftW f₁) (liftW f₂) hh1 hh2 hf1 hf2 hagree fun j =>
        ⟨hF'_notB _ _ (h₁.step j), hF'_notB _ _ (h₂.step j), hF'_notB _ _ (f₁.step j), hF'_notB _ _ (f₂.step j)⟩
    have hno := long_prefix_zero_rect_implies_no_strict_test hq F' c' hc' hrect'
    have hgx := (greedy_deleted_edge_and_vertex_bounds hh F F' hF'_sub x hx_pos hAx hb0_pos hb0_lt1 hno.1).1 hδ
    have hgy := (greedy_deleted_edge_and_vertex_bounds hh F.rev F'.rev (fun i j hij => hF'_sub j i hij) y hy_pos
      (fun i => hAy i) hb0_pos hb0_lt1 hno.2.1).1 (by rwa [hsy_eq])
    rw [hsy_eq] at hgy
    refine ⟨hgx.trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_),
            hgy.trans ?_⟩
    · by_cases hm : (i, j) ∈ B
      · simp only [hm, ↓reduceIte]; split_ifs
        · rfl
        · exact mul_nonneg (hx_pos i).le (hx_pos j).le
      · have : ¬(F.adj i j = true ∧ F'.adj i j = false) := fun ⟨h1, h2⟩ => by
          dsimp [F'] at h2; simp [h1, hm] at h2
        simp [hm, this]
    · rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      by_cases hm : (i, j) ∈ B
      · simp only [hm, ↓reduceIte]; split_ifs
        · exact le_of_eq (mul_comm _ _)
        · exact mul_nonneg (hy_pos i).le (hy_pos j).le
      · have : ¬(F.rev.adj j i = true ∧ F'.rev.adj j i = false) := fun ⟨h1, h2⟩ => by
          dsimp [OrientedDigraph.rev, F'] at h1 h2; simp [h1, hm] at h2
        simp [hm, this]
  · intro S hS
    -- On `Sᶜ`, restricting `c` leaves no nonzero `(q - 1)`-prefix rectangle, so `F|_{Sᶜ}` has no strict `b₀`-test!
    have hno_Sc : ∀ (rev : Bool) (w : Fin h → ℝ), IsProbLaw w → (∀ i ∈ S, w i = 0) →
        ¬PassesStrictTest (if rev then F.rev.adjMat else F.adjMat) b₀ w := by
      intro rev w hw hwS hpass
      by_cases hSc : Sᶜ.Nonempty
      swap
      · rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hSc
        have : ∑ i, w i = 0 := Finset.sum_eq_zero fun i _ => hwS i (hSc.symm ▸ Finset.mem_univ i)
        linarith [hw.2]
      let Sc : Finset (Fin h) := Sᶜ
      let eSc : Fin Sc.card ≃ Sc := Sc.equivFin.symm
      let emb (i : Fin Sc.card) : Fin h := (eSc i).1
      let FSc := inducedDigraph F emb
      let liftW {t : ℕ} (wk : WalkK FSc t) : WalkK F t := ⟨fun i => emb (wk.vert i), fun i => wk.step i⟩
      let cSc : WalkK FSc k → Fin (2 * q + 1) := fun wk => c (liftW wk)
      have hcSc : IsWalkHom FSc (baseHost q hq) k cSc := fun w₁ w₂ ⟨wk, h1, h2⟩ =>
        hc (liftW w₁) (liftW w₂) ⟨liftW wk, fun i => congrArg emb (h1 i), fun i => congrArg emb (h2 i)⟩
      have hrectSc : ∀ (v : Fin Sc.card) (h₁ h₂ f₁ f₂ : WalkK FSc k)
          (hh1 : h₁.vert ⟨k, Nat.lt_succ_self k⟩ = v) (hh2 : h₂.vert ⟨k, Nat.lt_succ_self k⟩ = v)
          (hf1 : f₁.vert 0 = v) (hf2 : f₂.vert 0 = v),
          (∀ t : Fin (k + 1), t.val ≤ min k (q - 1) → f₁.vert t = f₂.vert t) →
          altRectDiff cSc h₁ h₂ f₁ f₂ hh1 hh2 hf1 hf2 = 0 := fun v h₁ h₂ f₁ f₂ hh1 hh2 hf1 hf2 hagree => by
        have hsum_eq : ∀ (ha fa : WalkK FSc k) (hm : ha.vert ⟨k, Nat.lt_succ_self k⟩ = fa.vert 0),
            windowStepSum cSc ha fa hm = windowStepSum c (liftW ha) (liftW fa) (congrArg emb hm) := fun ha fa hm => by
          unfold windowStepSum; refine Finset.sum_congr rfl fun j _ => by
            have heq : ∀ r : Fin (k + 1), liftW (slideWindow ha fa hm r) =
                slideWindow (liftW ha) (liftW fa) (congrArg emb hm) r := fun r => by
              apply WalkK.ext; funext i; dsimp [liftW, slideWindow, walkAppend]; split_ifs <;> rfl
            dsimp [cSc]; rw [heq j.castSucc, heq j.succ]
        unfold altRectDiff; rw [hsum_eq, hsum_eq, hsum_eq, hsum_eq]
        exact hS (emb v) (liftW h₁) (liftW h₂) (liftW f₁) (liftW f₂)
          (congrArg emb hh1) (congrArg emb hh2) (congrArg emb hf1) (congrArg emb hf2)
          (fun t ht => congrArg emb (hagree t ht))
          (fun t => ⟨Finset.mem_compl.mp (eSc (h₁.vert t)).2, Finset.mem_compl.mp (eSc (h₂.vert t)).2,
            Finset.mem_compl.mp (eSc (f₁.vert t)).2, Finset.mem_compl.mp (eSc (f₂.vert t)).2⟩)
      have hnoFSc := long_prefix_zero_rect_implies_no_strict_test hq FSc cSc hcSc hrectSc
      let wSc : Fin Sc.card → ℝ := fun i => w (emb i)
      have hwSc_law : IsProbLaw wSc :=
        ⟨fun i => hw.1 (emb i), by
          have h1 : ∑ i : Fin Sc.card, w (emb i) = ∑ x ∈ Sc, w x := by
            rw [Equiv.sum_comp eSc (fun x : Sc => w x.1), Finset.sum_coe_sort Sc w]
          rw [h1]; have := Finset.sum_add_sum_compl S w
          have h0 : ∑ x ∈ S, w x = 0 := Finset.sum_eq_zero fun x hx => hwS x hx
          linarith [hw.2]⟩
      cases rev
      · simp only [Bool.false_eq_true, ↓reduceIte] at hpass
        refine hnoFSc.1 wSc ⟨hwSc_law, fun i hi => ?_⟩
        have hsc : (FSc.adjMat.mulVec wSc) i = (F.adjMat.mulVec w) (emb i) := by
          have h1 : ∑ j : Fin Sc.card, FSc.adjMat i j * wSc j = ∑ x ∈ Sc, F.adjMat (emb i) x * w x := by
            change ∑ j : Fin Sc.card, F.adjMat (emb i) (emb j) * w (emb j) = _
            rw [Equiv.sum_comp eSc (fun x : Sc => F.adjMat (emb i) x.1 * w x.1),
              Finset.sum_coe_sort Sc (fun x => F.adjMat (emb i) x * w x)]
          have h2 := Finset.sum_add_sum_compl S (fun x => F.adjMat (emb i) x * w x)
          have h0 : ∑ x ∈ S, F.adjMat (emb i) x * w x = 0 := Finset.sum_eq_zero fun x hx => by rw [hwS x hx, mul_zero]
          change ∑ j : Fin Sc.card, FSc.adjMat i j * wSc j = ∑ x : Fin h, F.adjMat (emb i) x * w x
          linarith
        rw [hsc]; exact hpass.2 (emb i) hi
      · simp only [↓reduceIte] at hpass
        refine hnoFSc.2.1 wSc ⟨hwSc_law, fun i hi => ?_⟩
        have hsc : (FSc.rev.adjMat.mulVec wSc) i = (F.rev.adjMat.mulVec w) (emb i) := by
          have h1 : ∑ j : Fin Sc.card, FSc.rev.adjMat i j * wSc j = ∑ x ∈ Sc, F.rev.adjMat (emb i) x * w x := by
            change ∑ j : Fin Sc.card, F.rev.adjMat (emb i) (emb j) * w (emb j) = _
            rw [Equiv.sum_comp eSc (fun x : Sc => F.rev.adjMat (emb i) x.1 * w x.1),
              Finset.sum_coe_sort Sc (fun x => F.rev.adjMat (emb i) x * w x)]
          have h2 := Finset.sum_add_sum_compl S (fun x => F.rev.adjMat (emb i) x * w x)
          have h0 : ∑ x ∈ S, F.rev.adjMat (emb i) x * w x = 0 := Finset.sum_eq_zero fun x hx => by rw [hwS x hx, mul_zero]
          change ∑ j : Fin Sc.card, FSc.rev.adjMat i j * wSc j = ∑ x : Fin h, F.rev.adjMat (emb i) x * w x
          linarith
        rw [hsc]; exact hpass.2 (emb i) hi
    -- Invoke vertex bound directly with the empty subdigraph:
    have hv_bound : ∀ (G : OrientedDigraph h) (z : Fin h → ℝ) (hz : ∀ i, 0 < z i)
        (hGz : ∀ i, (G.adjMat.mulVec z) i = 1)
        (hno : ∀ w, IsProbLaw w → (∀ i ∈ S, w i = 0) → ¬PassesStrictTest G.adjMat b₀ w),
        (1 - b₀ * ∑ i, z i) / (1 - b₀) ≤ ∑ i ∈ S, z i := fun G z hz hGz hno =>
      (greedy_deleted_edge_and_vertex_bounds hh G { adj := fun _ _ => false, irrefl := fun _ => rfl, antisymm := fun _ _ h => by cases h }
        (fun _ _ h => by cases h) z hz hGz hb0_pos hb0_lt1 (fun w ⟨hw, hst⟩ => by
          have hex : ∃ i, 0 < w i := by
            by_contra hall; push Not at hall
            have : ∑ i, w i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (hall i) (hw.1 i)
            linarith [hw.2]
          obtain ⟨i, hi⟩ := hex; have h1 := hst i hi
          have h0 : ({ adj := fun _ _ => false, irrefl := fun _ => rfl, antisymm := fun _ _ h => by cases h } : OrientedDigraph h).adjMat.mulVec w i = 0 := by
            simp [Matrix.mulVec, dotProduct, OrientedDigraph.adjMat]
          linarith)).2 S hno
    exact ⟨hv_bound F x hx_pos hAx (fun w hw hwS => by simpa using hno_Sc false w hw hwS),
      by have := hv_bound F.rev y hy_pos hAy (fun w hw hwS => by simpa using hno_Sc true w hw hwS)
         rwa [hsy_eq] at this⟩

/-- **Arbitrary-Depth Marked-Edge Winding Obstruction (`V48` §6.1, Eq. 20):**
    For ANY finite `F` with `A x = Aᵀ p = 1, x, p > 0, s = ∑ x = ∑ p`, any threshold `b ∈ (0, 1)`
    with `δ = 1 - b s > 0`, and ANY edge set `B` such that `F \ B` admits no strict `> b` test
    (equivalently in EITHER orientation by `passesStrictTest_iff_rev`), BOTH `z = x` and `z = p` obey
    the simultaneous quadratic edge-mass bound `∑_{(i,j)∈B} z_i z_j ≥ δ² / (2(1 - b))` and the
    linear vertex-cover bound `∑_{i∈S} z_i ≥ δ / (1 - b)` for every vertex set `S` whose deletion
    leaves no strict `> b` test! -/
theorem marked_edge_winding_quantitative_bounds {h : ℕ} (hh : 0 < h) (F : OrientedDigraph h)
    (x p : Fin h → ℝ) (hx_pos : ∀ i, 0 < x i) (hp_pos : ∀ i, 0 < p i)
    (hAx : ∀ i, (F.adjMat.mulVec x) i = 1) (hAp : ∀ i, (F.adjMat.transpose.mulVec p) i = 1)
    {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    let s : ℝ := ∑ i : Fin h, x i
    let δ : ℝ := 1 - b * s
    (∀ (B : Finset (Fin h × Fin h)),
      let F' : OrientedDigraph h :=
        { adj := fun i j => F.adj i j && !decide ((i, j) ∈ B)
          irrefl := fun i => by simp [F.irrefl]
          antisymm := fun i j hij => by rw [Bool.and_eq_true] at hij; simp [F.antisymm i j hij.1] }
      (∀ w : Fin h → ℝ, ¬PassesStrictTest F'.adjMat b w) →
      0 < δ →
      (∀ w : Fin h → ℝ, ¬PassesStrictTest F'.rev.adjMat b w) ∧
      δ ^ 2 / (2 * (1 - b)) ≤ (∑ i : Fin h, ∑ j : Fin h, if (i, j) ∈ B then x i * x j else 0) ∧
      δ ^ 2 / (2 * (1 - b)) ≤ (∑ i : Fin h, ∑ j : Fin h, if (i, j) ∈ B then p i * p j else 0)) ∧
    (∀ (S : Finset (Fin h)),
      (∀ w : Fin h → ℝ, IsProbLaw w → (∀ i ∈ S, w i = 0) → ¬PassesStrictTest F.adjMat b w) →
      (∀ w : Fin h → ℝ, IsProbLaw w → (∀ i ∈ S, w i = 0) → ¬PassesStrictTest F.rev.adjMat b w) ∧
      δ / (1 - b) ≤ (∑ i ∈ S, x i) ∧ δ / (1 - b) ≤ (∑ i ∈ S, p i)) := by
  intro s δ
  have hsp_eq : ∑ i : Fin h, p i = s := by
    calc ∑ i : Fin h, p i = dotProduct p (fun _ => 1) := by simp [dotProduct]
      _ = dotProduct p (F.adjMat.mulVec x) := by rw [show F.adjMat.mulVec x = fun _ => 1 from funext hAx]
      _ = dotProduct (F.adjMat.transpose.mulVec p) x := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = dotProduct (fun _ => 1) x := by rw [show F.adjMat.transpose.mulVec p = fun _ => 1 from funext hAp]
      _ = s := by simp [dotProduct, s]
  constructor
  · intro B F' hno_F' hδ
    have hF'_sub : ∀ i j, F'.adj i j = true → F.adj i j = true := fun i j hij =>
      (Bool.and_eq_true _ _ |>.mp hij).1
    have hno_rev : ∀ w : Fin h → ℝ, ¬PassesStrictTest F'.rev.adjMat b w := fun w hw => by
      obtain ⟨w', hw'⟩ := (passesStrictTest_iff_rev F' hb0).mpr ⟨w, hw⟩
      exact hno_F' w' hw'
    have hgx := (greedy_deleted_edge_and_vertex_bounds hh F F' hF'_sub x hx_pos hAx hb0 hb1 hno_F').1 hδ
    have hgp := (greedy_deleted_edge_and_vertex_bounds hh F.rev F'.rev (fun i j hij => hF'_sub j i hij) p hp_pos
      hAp hb0 hb1 hno_rev).1 (by rwa [hsp_eq])
    rw [hsp_eq] at hgp
    refine ⟨hno_rev,
      hgx.trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_),
      hgp.trans ?_⟩
    · by_cases hm : (i, j) ∈ B
      · simp only [hm, ↓reduceIte]; split_ifs
        · rfl
        · exact mul_nonneg (hx_pos i).le (hx_pos j).le
      · have : ¬(F.adj i j = true ∧ F'.adj i j = false) := fun ⟨h1, h2⟩ => by
          dsimp [F'] at h2; simp [h1, hm] at h2
        simp [hm, this]
    · rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      by_cases hm : (i, j) ∈ B
      · simp only [hm, ↓reduceIte]; split_ifs
        · exact le_of_eq (mul_comm _ _)
        · exact mul_nonneg (hp_pos i).le (hp_pos j).le
      · have : ¬(F.rev.adj j i = true ∧ F'.rev.adj j i = false) := fun ⟨h1, h2⟩ => by
          dsimp [OrientedDigraph.rev, F'] at h1 h2; simp [h1, hm] at h2
        simp [hm, this]
  · intro S hno_S
    have hno_S_rev : ∀ w : Fin h → ℝ, IsProbLaw w → (∀ i ∈ S, w i = 0) → ¬PassesStrictTest F.rev.adjMat b w := by
      intro w hw hwS hpass
      by_cases hSc : Sᶜ.Nonempty
      swap
      · rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hSc
        have : ∑ i, w i = 0 := Finset.sum_eq_zero fun i _ => hwS i (hSc.symm ▸ Finset.mem_univ i)
        linarith [hw.2]
      let Sc : Finset (Fin h) := Sᶜ
      let eSc : Fin Sc.card ≃ Sc := Sc.equivFin.symm
      let emb (i : Fin Sc.card) : Fin h := (eSc i).1
      let FSc := inducedDigraph F emb
      let wSc : Fin Sc.card → ℝ := fun i => w (emb i)
      have hwSc_law : IsProbLaw wSc :=
        ⟨fun i => hw.1 (emb i), by
          have h1 : ∑ i : Fin Sc.card, w (emb i) = ∑ x ∈ Sc, w x := by
            rw [Equiv.sum_comp eSc (fun x : Sc => w x.1), Finset.sum_coe_sort Sc w]
          rw [h1]; have := Finset.sum_add_sum_compl S w
          have h0 : ∑ x ∈ S, w x = 0 := Finset.sum_eq_zero fun x hx => hwS x hx
          linarith [hw.2]⟩
      have hpass_Sc : PassesStrictTest FSc.rev.adjMat b wSc := ⟨hwSc_law, fun i hi => by
        have hsc : (FSc.rev.adjMat.mulVec wSc) i = (F.rev.adjMat.mulVec w) (emb i) := by
          have h1 : ∑ j : Fin Sc.card, FSc.rev.adjMat i j * wSc j = ∑ x ∈ Sc, F.rev.adjMat (emb i) x * w x := by
            change ∑ j : Fin Sc.card, F.rev.adjMat (emb i) (emb j) * w (emb j) = _
            rw [Equiv.sum_comp eSc (fun x : Sc => F.rev.adjMat (emb i) x.1 * w x.1),
              Finset.sum_coe_sort Sc (fun x => F.rev.adjMat (emb i) x * w x)]
          have h2 := Finset.sum_add_sum_compl S (fun x => F.rev.adjMat (emb i) x * w x)
          have h0 : ∑ x ∈ S, F.rev.adjMat (emb i) x * w x = 0 := Finset.sum_eq_zero fun x hx => by rw [hwS x hx, mul_zero]
          change ∑ j : Fin Sc.card, FSc.rev.adjMat i j * wSc j = ∑ x : Fin h, F.rev.adjMat (emb i) x * w x
          linarith
        rw [hsc]; exact hpass.2 (emb i) hi⟩
      obtain ⟨w', hw'⟩ := (passesStrictTest_iff_rev FSc hb0).mpr ⟨wSc, hpass_Sc⟩
      let wFull : Fin h → ℝ := fun u => if hu : u ∈ Sc then w' (eSc.symm ⟨u, hu⟩) else 0
      have hwFull_law : IsProbLaw wFull :=
        ⟨fun u => by dsimp [wFull]; split_ifs; exact hw'.1.1 _; rfl, by
          dsimp [wFull]; rw [← Finset.sum_subset (Finset.subset_univ Sc) fun u _ hu => by rw [dite_eq_right hu]]
          rw [← Finset.sum_coe_sort Sc, ← Equiv.sum_comp eSc]
          have hpt : ∀ j : Fin Sc.card, (if hu : (eSc j).1 ∈ Sc then w' (eSc.symm ⟨(eSc j).1, hu⟩) else 0) = w' j :=
            fun j => by simp only [(eSc j).2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
          simp_rw [hpt]; exact hw'.1.2⟩
      have hwFull_S : ∀ i ∈ S, wFull i = 0 := fun i hi => by
        dsimp [wFull]; rw [dite_eq_right (by simpa [Sc] using hi)]
      refine hno_S wFull hwFull_law hwFull_S ⟨hwFull_law, fun u hu => ?_⟩
      have huSc : u ∈ Sc := by
        by_contra hnot; dsimp [wFull] at hu; rw [dite_eq_right hnot] at hu; linarith
      let i0 : Fin Sc.card := eSc.symm ⟨u, huSc⟩
      have hi0 : emb i0 = u := by dsimp [emb, i0]; simp
      have hwi0 : 0 < w' i0 := by
        dsimp [wFull] at hu; rw [dite_eq_left huSc] at hu; exact hu
      have hsc : (F.adjMat.mulVec wFull) u = (FSc.adjMat.mulVec w') i0 := by
        change ∑ v : Fin h, F.adjMat u v * wFull v = ∑ j : Fin Sc.card, F.adjMat (emb i0) (emb j) * w' j
        rw [← Finset.sum_subset (Finset.subset_univ Sc) fun v _ hv => by dsimp [wFull]; rw [dite_eq_right hv, mul_zero]]
        rw [← Finset.sum_coe_sort Sc (fun v => F.adjMat u v * wFull v), ← Equiv.sum_comp eSc]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hi0]; dsimp [wFull, emb]; simp only [(eSc j).2, ↓reduceIte, Equiv.symm_apply_apply]
      rw [hsc]; exact hw'.2 i0 hwi0
    have hv_bound : ∀ (G : OrientedDigraph h) (z : Fin h → ℝ) (hz : ∀ i, 0 < z i)
        (hGz : ∀ i, (G.adjMat.mulVec z) i = 1)
        (hno : ∀ w, IsProbLaw w → (∀ i ∈ S, w i = 0) → ¬PassesStrictTest G.adjMat b w),
        (1 - b * ∑ i, z i) / (1 - b) ≤ ∑ i ∈ S, z i := fun G z hz hGz hno =>
      (greedy_deleted_edge_and_vertex_bounds hh G
        { adj := fun _ _ => false, irrefl := fun _ => rfl, antisymm := fun _ _ h => by cases h }
        (fun _ _ h => by cases h) z hz hGz hb0 hb1 (fun w ⟨hw, hst⟩ => by
          have hex : ∃ i, 0 < w i := by
            by_contra hall; push Not at hall
            have : ∑ i, w i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (hall i) (hw.1 i)
            linarith [hw.2]
          obtain ⟨i, hi⟩ := hex; have h1 := hst i hi
          have h0 : ({ adj := fun _ _ => false, irrefl := fun _ => rfl, antisymm := fun _ _ h => by cases h } : OrientedDigraph h).adjMat.mulVec w i = 0 := by
            simp [Matrix.mulVec, dotProduct, OrientedDigraph.adjMat]
          linarith)).2 S hno
    exact ⟨hno_S_rev, hv_bound F x hx_pos hAx hno_S,
      by have := hv_bound F.rev p hp_pos hAp hno_S_rev; rwa [hsp_eq] at this⟩

end DATG.Capstone
