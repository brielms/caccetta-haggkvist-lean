/-
  LeanCH/DATG/UnrestrictedGate2AndB1Rigidity.lean
  Stage `§5.37` Modular Leaf Module #2 (Module 69) — Unrestricted Gate 2 (`MasterDNN`)
  Closure for All Sinkless Shortcut-Free Digraphs via Construction A Difference-Square Gram,
  Exact Equivalence of Unrestricted All-`q` CH to Absence of Unsaturated Prime Connected
  Constant-Indegree `B1` Equal-Share Exceptions, Exact Rim-Trace Cancellation on `J_q`,
  AND Pairwise Mode-Locking Quotient Homomorphism `G_* → G` Preserving `QFree(q)`:

  - **Part 1 — Walk Budget, Predecessor Rerouting, & Construction A Closing Unrestricted Gate 2 (`DATG 108` §§1.1–1.2, Thm 2):**
    `IsArcShortcutFreeUpTo`, `walkBudgetCoeff`, `walkBudget_properties`,
    `masterDNN_predecessorRerouting_posInDeg_shortcutFree`,
    `fractional_packing_covering_duality`,
    `masterDNN_constructionA_sinkless_shortcutFree_allQ`.
  - **Part 2 — Exact Equivalence of Unrestricted All-`q` CH to `B1` Equal-Share Rigidity (`DATG 109` Thm 8):**
    `addArcDigraph`, `HasSafeArc`, `CommonSuccConnected`, `SatisfiesEqualShare`,
    `IsB1EqualShareException`, `IsUnsaturatedPrimeConnectedConstInDegB1Exception`,
    `literalAllQCH_iff_no_unsaturated_B1_exception`.
  - **Part 3 — Exact Rim-Trace Cancellation on `J_q` (`Carbon #5` Prop 1.1):**
    `jqRho`, `jqC1`, `jqCq`, `jqAlpha`, `jqBeta`, `jq_exact_rim_cancellation_allQ`.
  - **Part 4 — Pairwise Mode-Locking Quotient Homomorphism `G_* → G` (`Carbon #5` Thm 2.1):**
    `modeLockLift`, `modeLockPhi`, `modeLockQuotient`,
    `modeLockQuotient_homomorphism_qfree_and_deletion`.

  Part of the modularized `DATG.Capstone` theorem catalog.
-/
import LeanCH.DATG.MasterDNNAndPureLinearCH3
import LeanCH.DATG.PositiveIntertwinersAndMovableDiag

open scoped BigOperators Matrix Classical
open Finset

namespace DATG.Capstone

/-! ==========================================================================
    Part 1 — Walk Budget, Predecessor Rerouting, & Construction A (`DATG 108`)
    ========================================================================== -/

/-- `D` is arc-shortcut-free through `s`: no arc `u → v` admits an alternative directed walk
    from `u` to `v` of length `2 ≤ k ≤ s` (`DATG 108 §1.1`). -/
def IsArcShortcutFreeUpTo {n : ℕ} (D : OrientedDigraph n) (s : ℕ) : Prop :=
  ∀ (u v : Fin n) (k : ℕ), D.adj u v = true → 2 ≤ k → k ≤ s → ¬D.hasWalk k u v

private lemma hasWalk_snoc' {n : ℕ} {D : OrientedDigraph n} {k : ℕ} {u v w : Fin n}
    (h1 : D.hasWalk k u v) (h2 : D.adj v w = true) : D.hasWalk (k + 1) u w := by
  induction k generalizing u with
  | zero => exact ⟨w, by rwa [show u = v from h1], rfl⟩
  | succ k ih =>
    obtain ⟨z, huz, hzv⟩ := h1
    exact ⟨z, huz, ih hzv⟩

/-- Distinct successors (or distinct predecessors) of any vertex are incomparable by positive reach
    through `s` under `IsArcShortcutFreeUpTo D (s + 1)`. -/
lemma arcShortcutFree_twins_no_short_walk {n s : ℕ} {D : OrientedDigraph n}
    (hsf : IsArcShortcutFreeUpTo D (s + 1)) {x y : Fin n}
    (htwin : hasOutTwin D x y ∨ hasInTwin D x y) {m : ℕ} (hm1 : 1 ≤ m) (hms : m ≤ s) :
    ¬D.hasWalk m x y := by
  intro hw
  rcases htwin with ⟨w, hxw, hyw⟩ | ⟨u, hux, huy⟩
  · exact hsf x w (m + 1) hxw (by omega) (by omega) (hasWalk_snoc' hw hyw)
  · exact hsf u y (m + 1) huy (by omega) (by omega) ⟨x, hux, hw⟩

/-- Backward auxiliary recurrence for the `DATG 108 §1.1` walk budget `p_j`. -/
noncomputable def walkBudgetAux (q : ℕ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    let j := (q + 1) / 2 - (k + 1)
    let tj : ℝ := if 2 * (j + 1) ≤ q then 2 else 1
    (tj - walkBudgetAux q k) / (q : ℝ)

/-- Walk-budget weights `p_j` (`0 ≤ j ≤ s := (q + 1) / 2`) solving `p_s = 0` and
    `q * p_j + p_{j+1} = t_{j+1}` (`t_k = 1 + [2k ≤ q]`). -/
noncomputable def walkBudgetCoeff (q : ℕ) (j : ℕ) : ℝ :=
  walkBudgetAux q ((q + 1) / 2 - j)

/-- Exact recurrence, bounds, and closed-form sum `∑_{j<s} p_j = 1 - (1 - p_0)/(q + 1)`. -/
theorem walkBudget_properties {q : ℕ} (hq : 2 ≤ q) :
    let s := (q + 1) / 2
    walkBudgetCoeff q s = 0 ∧
    (∀ j < s, (q : ℝ) * walkBudgetCoeff q j + walkBudgetCoeff q (j + 1) =
      if 2 * (j + 1) ≤ q then (2 : ℝ) else 1) ∧
    (∀ j ≤ s, 0 ≤ walkBudgetCoeff q j ∧ walkBudgetCoeff q j ≤ 2 / (q : ℝ)) ∧
    (1 / (q : ℝ) ≤ walkBudgetCoeff q 0 ∧ walkBudgetCoeff q 0 ≤ 1) ∧
    (∑ j ∈ Finset.range s, walkBudgetCoeff q j = 1 - (1 - walkBudgetCoeff q 0) / ((q : ℝ) + 1)) := by
  intro s
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  have hps : walkBudgetCoeff q s = 0 := by simp [walkBudgetCoeff, walkBudgetAux, s]
  have hrec : ∀ j < s, (q : ℝ) * walkBudgetCoeff q j + walkBudgetCoeff q (j + 1) =
      if 2 * (j + 1) ≤ q then (2 : ℝ) else 1 := by
    intro j hj
    have heq : s - j = (s - (j + 1)) + 1 := by omega
    have hsub : s - ((s - (j + 1)) + 1) = j := by omega
    unfold walkBudgetCoeff
    change (q : ℝ) * walkBudgetAux q (s - j) + walkBudgetAux q (s - (j + 1)) = _
    rw [heq, walkBudgetAux]
    change (q : ℝ) * (((if 2 * (s - (s - (j + 1) + 1) + 1) ≤ q then (2 : ℝ) else 1) -
      walkBudgetAux q (s - (j + 1))) / (q : ℝ)) + walkBudgetAux q (s - (j + 1)) = _
    rw [hsub]
    field_simp [hq_ne]; ring
  have hbd : ∀ j ≤ s, 0 ≤ walkBudgetCoeff q j ∧ walkBudgetCoeff q j ≤ 2 / (q : ℝ) := by
    have haux : ∀ k ≤ s, 0 ≤ walkBudgetAux q k ∧ walkBudgetAux q k ≤ 2 / (q : ℝ) := by
      intro k
      induction k with
      | zero => intro _; simp [walkBudgetAux]; positivity
      | succ k ih =>
        intro hk
        obtain ⟨h1, h2⟩ := ih (by omega)
        unfold walkBudgetAux; dsimp only
        have h2q : 2 / (q : ℝ) ≤ 1 := by
          rw [div_le_one hq_pos]; exact_mod_cast hq
        split_ifs
        · constructor
          · exact div_nonneg (by linarith) hq_pos.le
          · exact div_le_div_of_nonneg_right (by linarith) hq_pos.le
        · constructor
          · exact div_nonneg (by linarith) hq_pos.le
          · exact div_le_div_of_nonneg_right (by linarith) hq_pos.le
    intro j hj
    exact haux (s - j) (by omega)
  have hp0 : 1 / (q : ℝ) ≤ walkBudgetCoeff q 0 ∧ walkBudgetCoeff q 0 ≤ 1 := by
    have hs1 : 1 ≤ s := by dsimp [s]; omega
    have hr0 := hrec 0 (by omega)
    rw [ite_eq_left (by omega : 2 * (0 + 1) ≤ q)] at hr0
    have hp1 := hbd 1 hs1
    have h2q : 2 / (q : ℝ) ≤ 1 := by rw [div_le_one hq_pos]; exact_mod_cast hq
    constructor
    · rw [div_le_iff₀ hq_pos, mul_comm]; linarith [hp1.2, h2q]
    · exact (hbd 0 (Nat.zero_le s)).2.trans h2q
  have hsum : ∑ j ∈ Finset.range s, walkBudgetCoeff q j =
      1 - (1 - walkBudgetCoeff q 0) / ((q : ℝ) + 1) := by
    have hsum_t : (∑ j ∈ Finset.range s, if 2 * (j + 1) ≤ q then (2 : ℝ) else 1) = (q : ℝ) := by
      have hsplit : ∀ k : ℕ, 2 * k ≤ q →
          (∑ j ∈ Finset.range k, if 2 * (j + 1) ≤ q then (2 : ℝ) else 1) = 2 * (k : ℝ) := by
        intro k hk
        have h1 : ∀ j ∈ Finset.range k, (if 2 * (j + 1) ≤ q then (2 : ℝ) else 1) = 2 := by
          intro j hj; have := Finset.mem_range.mp hj; rw [ite_eq_left (by omega)]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      by_cases heven : q % 2 = 0
      · have hs_eq : 2 * s = q := by dsimp [s]; omega
        rw [hsplit s (by omega)]
        exact_mod_cast hs_eq
      · have hs_eq : s = q / 2 + 1 := by dsimp [s]; omega
        rw [hs_eq, Finset.sum_range_succ, hsplit (q / 2) (by omega),
          ite_eq_right (by omega : ¬2 * (q / 2 + 1) ≤ q)]
        have hq_eq : 2 * (q / 2) + 1 = q := by omega
        exact_mod_cast hq_eq
    have hshift : ∑ j ∈ Finset.range s, walkBudgetCoeff q (j + 1) + walkBudgetCoeff q 0 =
        ∑ j ∈ Finset.range s, walkBudgetCoeff q j := by
      have h1 := Finset.sum_range_succ' (walkBudgetCoeff q) s
      have h2 := Finset.sum_range_succ (walkBudgetCoeff q) s
      rw [hps, add_zero] at h2
      linarith
    have htot : ((q : ℝ) + 1) * ∑ j ∈ Finset.range s, walkBudgetCoeff q j =
        walkBudgetCoeff q 0 + (q : ℝ) := by
      calc ((q : ℝ) + 1) * ∑ j ∈ Finset.range s, walkBudgetCoeff q j
          = (q : ℝ) * ∑ j ∈ Finset.range s, walkBudgetCoeff q j +
            (∑ j ∈ Finset.range s, walkBudgetCoeff q (j + 1) + walkBudgetCoeff q 0) := by
            rw [hshift]; ring
        _ = (∑ j ∈ Finset.range s, ((q : ℝ) * walkBudgetCoeff q j + walkBudgetCoeff q (j + 1))) +
            walkBudgetCoeff q 0 := by
            rw [Finset.mul_sum, ← add_assoc, ← Finset.sum_add_distrib]
        _ = (∑ j ∈ Finset.range s, if 2 * (j + 1) ≤ q then (2 : ℝ) else 1) +
            walkBudgetCoeff q 0 := by
            congr 1; exact Finset.sum_congr rfl fun j hj => hrec j (Finset.mem_range.mp hj)
        _ = walkBudgetCoeff q 0 + (q : ℝ) := by rw [hsum_t]; ring
    have hq1_ne : (q : ℝ) + 1 ≠ 0 := by linarith
    field_simp [hq1_ne]; linarith
  exact ⟨hps, hrec, hbd, hp0, hsum⟩

/-- Core walk-budget matrix `R` bound `(4)` of `DATG 108 §1.1` on sinkless arc-shortcut-free graphs. -/
private lemma walkBudget_matrix_core_bound {m q : ℕ} (hq : 2 ≤ q) (H : OrientedDigraph m)
    (hfree : ¬H.hasDirectedCycleLe q) (hsink : ∀ i : Fin m, (H.outNbrs i).Nonempty)
    (hsf : IsArcShortcutFreeUpTo H ((q + 1) / 2 + 1)) :
    let s := (q + 1) / 2
    let p0 := walkBudgetCoeff q 0
    let b := (1 - p0) / ((q : ℝ) + 1)
    ∃ R : Matrix (Fin m) (Fin m) ℝ,
      (∀ i j, 0 ≤ R i j) ∧
      (∀ i, ∑ j : Fin m, R i j = 1 - b) ∧
      (∀ i, R i i = p0) ∧
      (∀ i, (R * ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat)) i i = p0) ∧
      (∀ i j, i ≠ j →
        ((R * ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat)) i j ≠ 0 →
          H.cumBall s i j = true) ∧
        (R * ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat)) i j +
        (R * ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat)) j i ≤
        (if H.cumBall s i j = true ∨ H.cumBall (q / 2) j i = true then (1 : ℝ) else 0) +
        (if H.cumBall s j i = true ∨ H.cumBall (q / 2) i j = true then (1 : ℝ) else 0)) := by
  intro s p0 b
  choose succ hsucc using hsink
  have hsucc_adj : ∀ i : Fin m, H.adj i (succ i) = true := fun i => (Finset.mem_filter.mp (hsucc i)).2
  have hwalk_it : ∀ (t : ℕ) (i : Fin m), H.hasWalk t i (succ^[t] i) := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro i
      refine hasWalk_snoc' (ih i) ?_
      rw [Function.iterate_succ_apply']; exact hsucc_adj _
  obtain ⟨hps, hrec, hbd, hp0_bd, hsum_p⟩ := walkBudget_properties hq
  let R : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun i z => ∑ t ∈ Finset.range s, if z = succ^[t] i then walkBudgetCoeff q t else 0
  have hdistinct : ∀ (i : Fin m) (a c : ℕ), a < s → c < s → succ^[a] i = succ^[c] i → a = c := by
    intro i a c ha hc heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hw : H.hasWalk (c - a) (succ^[a] i) (succ^[a] i) := by
        have h := hwalk_it (c - a) (succ^[a] i)
        rwa [← Function.iterate_add_apply, show c - a + a = c by omega, ← heq] at h
      exact hfree ⟨c - a, by omega, by omega, succ^[a] i, hw⟩
    · have hw : H.hasWalk (a - c) (succ^[c] i) (succ^[c] i) := by
        have h := hwalk_it (a - c) (succ^[c] i)
        rwa [← Function.iterate_add_apply, show a - c + c = a by omega, heq] at h
      exact hfree ⟨a - c, by omega, by omega, succ^[c] i, hw⟩
  have hR_nn : ∀ i j, 0 ≤ R i j := fun i j => by
    dsimp [R, Matrix.of_apply]
    exact Finset.sum_nonneg fun t ht => by
      split_ifs
      · exact (hbd t (le_of_lt (Finset.mem_range.mp ht))).1
      · exact le_rfl
  have hR_row : ∀ i, ∑ j : Fin m, R i j = 1 - b := by
    intro i
    dsimp [R, Matrix.of_apply]
    rw [Finset.sum_comm]
    have hinner : ∀ t ∈ Finset.range s,
        (∑ j : Fin m, if j = succ^[t] i then walkBudgetCoeff q t else 0) = walkBudgetCoeff q t :=
      fun t _ => by simp
    rw [Finset.sum_congr rfl hinner, hsum_p]
  have hR_diag : ∀ i, R i i = p0 := by
    intro i
    dsimp [R, Matrix.of_apply]
    have hterm : ∀ t ∈ Finset.range s,
        (if i = succ^[t] i then walkBudgetCoeff q t else 0) =
        if t = 0 then walkBudgetCoeff q 0 else 0 := by
      intro t ht
      have hts := Finset.mem_range.mp ht
      by_cases ht0 : t = 0
      · subst ht0; simp
      · rw [ite_eq_right ht0, ite_eq_right]
        intro heq
        exact ht0 (hdistinct i 0 t (by dsimp [s]; omega) hts (by simpa using heq)).symm
    rw [Finset.sum_congr rfl hterm]
    simp [p0, show 0 ∈ Finset.range s by simp [s]; omega]
  -- Exact evaluation of `(R M) i y`
  have hRM_eq : ∀ i y : Fin m,
      (R * ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat)) i y =
      R i y + (q : ℝ) * ∑ t ∈ Finset.range s,
        if H.adj (succ^[t] i) y = true then walkBudgetCoeff q t else 0 := by
    intro i y
    rw [Matrix.mul_apply]
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib]
    congr 1
    · simp [mul_ite]
    · have hL : ∑ k : Fin m, R i k * ((q : ℝ) * H.adjMat k y) =
          (q : ℝ) * ∑ k : Fin m, R i k * H.adjMat k y := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      rw [hL]
      congr 1
      dsimp [R, Matrix.of_apply]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => by
        have h1 : ∀ k : Fin m, (if k = succ^[t] i then walkBudgetCoeff q t else 0) * H.adjMat k y =
            if k = succ^[t] i then walkBudgetCoeff q t * H.adjMat (succ^[t] i) y else 0 := fun k => by
          by_cases hk : k = succ^[t] i
          · subst hk; simp
          · simp [hk]
        simp_rw [h1]; simp [OrientedDigraph.adjMat]
  -- Uniqueness of hitting step along the walk `succ^[t] i → y`
  have hhit_unique : ∀ (i y : Fin m) (a c : ℕ), a < s → c < s →
      H.adj (succ^[a] i) y = true → H.adj (succ^[c] i) y = true → a = c := by
    intro i y a c ha hc hay hcy
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hw : H.hasWalk (c - a + 1) (succ^[a] i) y := by
        have h := hwalk_it (c - a) (succ^[a] i)
        rw [← Function.iterate_add_apply, show c - a + a = c by omega] at h
        exact hasWalk_snoc' h hcy
      exact hsf (succ^[a] i) y (c - a + 1) hay (by omega) (by omega) hw
    · have hw : H.hasWalk (a - c + 1) (succ^[c] i) y := by
        have h := hwalk_it (a - c) (succ^[c] i)
        rw [← Function.iterate_add_apply, show a - c + c = a by omega] at h
        exact hasWalk_snoc' h hay
      exact hsf (succ^[c] i) y (a - c + 1) hcy (by omega) (by omega) hw
  have hRM_diag : ∀ i : Fin m,
      (R * ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat)) i i = p0 := by
    intro i
    rw [hRM_eq i i, hR_diag i]
    have h0 : ∑ t ∈ Finset.range s, (if H.adj (succ^[t] i) i = true then walkBudgetCoeff q t else 0) = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      rw [ite_eq_right]
      intro hadj
      have hts := Finset.mem_range.mp ht
      exact hfree ⟨t + 1, by omega, by omega, i, hasWalk_snoc' (hwalk_it t i) hadj⟩
    rw [h0, mul_zero, add_zero]
  -- Pointwise off-diagonal bound on `(R M) i j`
  have hRM_entry : ∀ i j : Fin m, i ≠ j →
      ((R * ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat)) i j ≠ 0 →
        H.cumBall s i j = true) ∧
      ((R * ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat)) i j ≤
        if H.cumBall (q / 2) i j = true then 2
        else if H.cumBall s i j = true then 1 else 0) := by
    intro i j hij
    have hRM_nn : 0 ≤ (R * ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat)) i j := by
      rw [hRM_eq]
      exact add_nonneg (hR_nn i j) (mul_nonneg (Nat.cast_nonneg q)
        (Finset.sum_nonneg fun t ht => by
          split_ifs
          · exact (hbd t (le_of_lt (Finset.mem_range.mp ht))).1
          · exact le_rfl))
    by_cases hmem : ∃ k < s, j = succ^[k] i
    · obtain ⟨k, hks, rfl⟩ := hmem
      have hk1 : 1 ≤ k := by
        by_contra h0
        have : k = 0 := by omega
        subst this; exact hij rfl
      have hRj : R i (succ^[k] i) = walkBudgetCoeff q k := by
        dsimp [R, Matrix.of_apply]
        have h1 : ∀ t ∈ Finset.range s,
            (if succ^[k] i = succ^[t] i then walkBudgetCoeff q t else 0) =
            if t = k then walkBudgetCoeff q k else 0 := fun t ht => by
          by_cases htk : t = k
          · subst htk; simp
          · rw [ite_eq_right htk, ite_eq_right]; intro heq
            exact htk (hdistinct i k t hks (Finset.mem_range.mp ht) heq).symm
        rw [Finset.sum_congr rfl h1]; simp [hks]
      have hA_term : ∑ t ∈ Finset.range s,
            (if H.adj (succ^[t] i) (succ^[k] i) = true then walkBudgetCoeff q t else 0) =
          walkBudgetCoeff q (k - 1) := by
        have hprev_adj : H.adj (succ^[k - 1] i) (succ^[k] i) = true := by
          have : succ^[k] i = succ (succ^[k - 1] i) := by
            rw [← Function.iterate_succ_apply' succ (k - 1) i, show (k - 1).succ = k by omega]
          rw [this]; exact hsucc_adj _
        have h1 : ∀ t ∈ Finset.range s,
            (if H.adj (succ^[t] i) (succ^[k] i) = true then walkBudgetCoeff q t else 0) =
            if t = k - 1 then walkBudgetCoeff q (k - 1) else 0 := fun t ht => by
          by_cases htk : t = k - 1
          · subst htk; rw [ite_eq_left rfl, ite_eq_left hprev_adj]
          · rw [ite_eq_right htk, ite_eq_right]; intro hadj
            exact htk (hhit_unique i (succ^[k] i) t (k - 1) (Finset.mem_range.mp ht) (by omega) hadj hprev_adj)
        rw [Finset.sum_congr rfl h1]; simp [show k - 1 < s by omega]
      have hval : (R * ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat)) i (succ^[k] i) =
          if 2 * k ≤ q then 2 else 1 := by
        rw [hRM_eq, hRj, hA_term]
        have h := hrec (k - 1) (by omega)
        rw [show k - 1 + 1 = k by omega] at h
        linarith
      have hball_s : H.cumBall s i (succ^[k] i) = true :=
        (H.cumBall_eq_true_iff s i _).mpr ⟨k, hk1, le_of_lt hks, hwalk_it k i⟩
      refine ⟨fun _ => hball_s, ?_⟩
      rw [hval]
      by_cases h2k : 2 * k ≤ q
      · rw [ite_eq_left h2k]
        have hball_r : H.cumBall (q / 2) i (succ^[k] i) = true :=
          (H.cumBall_eq_true_iff (q / 2) i _).mpr ⟨k, hk1, by omega, hwalk_it k i⟩
        rw [ite_eq_left hball_r]
      · rw [ite_eq_right h2k, ite_eq_left hball_s]
        split_ifs <;> norm_num
    · have hRj : R i j = 0 := by
        dsimp [R, Matrix.of_apply]
        refine Finset.sum_eq_zero fun t ht => ?_
        rw [ite_eq_right]; intro heq; exact hmem ⟨t, Finset.mem_range.mp ht, heq⟩
      by_cases hhit : ∃ t < s, H.adj (succ^[t] i) j = true
      · obtain ⟨t0, ht0s, ht0adj⟩ := hhit
        have hA_term : ∑ t ∈ Finset.range s,
              (if H.adj (succ^[t] i) j = true then walkBudgetCoeff q t else 0) =
            walkBudgetCoeff q t0 := by
          have h1 : ∀ t ∈ Finset.range s,
              (if H.adj (succ^[t] i) j = true then walkBudgetCoeff q t else 0) =
              if t = t0 then walkBudgetCoeff q t0 else 0 := fun t ht => by
            by_cases hteq : t = t0
            · subst hteq; rw [ite_eq_left rfl, ite_eq_left ht0adj]
            · rw [ite_eq_right hteq, ite_eq_right]; intro hadj
              exact hteq (hhit_unique i j t t0 (Finset.mem_range.mp ht) ht0s hadj ht0adj)
          rw [Finset.sum_congr rfl h1]; simp [ht0s]
        have hval : (R * ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat)) i j =
            (if 2 * (t0 + 1) ≤ q then (2 : ℝ) else 1) - walkBudgetCoeff q (t0 + 1) := by
          rw [hRM_eq, hRj, zero_add, hA_term]
          linarith [hrec t0 ht0s]
        have hw_t0 : H.hasWalk (t0 + 1) i j := hasWalk_snoc' (hwalk_it t0 i) ht0adj
        have hball_s : H.cumBall s i j = true :=
          (H.cumBall_eq_true_iff s i j).mpr ⟨t0 + 1, by omega, by omega, hw_t0⟩
        have hp_nn := (hbd (t0 + 1) (by omega)).1
        refine ⟨fun _ => hball_s, ?_⟩
        rw [hval]
        by_cases h2t : 2 * (t0 + 1) ≤ q
        · rw [ite_eq_left h2t]
          have hball_r : H.cumBall (q / 2) i j = true :=
            (H.cumBall_eq_true_iff (q / 2) i j).mpr ⟨t0 + 1, by omega, by omega, hw_t0⟩
          rw [ite_eq_left hball_r]; linarith
        · rw [ite_eq_right h2t, ite_eq_left hball_s]
          split_ifs <;> linarith
      · have hzero : (R * ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat)) i j = 0 := by
          rw [hRM_eq, hRj, zero_add]
          have h0 : ∑ t ∈ Finset.range s,
              (if H.adj (succ^[t] i) j = true then walkBudgetCoeff q t else 0) = 0 := by
            refine Finset.sum_eq_zero fun t ht => ?_
            rw [ite_eq_right]; intro hadj; exact hhit ⟨t, Finset.mem_range.mp ht, hadj⟩
          rw [h0, mul_zero]
        refine ⟨fun h => absurd hzero h, ?_⟩
        rw [hzero]; split_ifs <;> norm_num
  refine ⟨R, hR_nn, hR_row, hR_diag, hRM_diag, ?_⟩
  intro i j hij
  have ⟨hi_supp, hi_bd⟩ := hRM_entry i j hij
  have ⟨hj_supp, hj_bd⟩ := hRM_entry j i (Ne.symm hij)
  refine ⟨hi_supp, ?_⟩
  -- Cannot have both `H.cumBall (q / 2) i j` and `H.cumBall s j i` (`q/2 + s = q`)
  have hno_opp : ∀ a c : Fin m, H.cumBall (q / 2) a c = true → H.cumBall s c a = true → False := by
    intro a c h1 h2
    obtain ⟨m1, hm1a, hm1b, hw1⟩ := (H.cumBall_eq_true_iff (q / 2) a c).mp h1
    obtain ⟨m2, hm2a, hm2b, hw2⟩ := (H.cumBall_eq_true_iff s c a).mp h2
    exact hfree ⟨m1 + m2, by omega, by dsimp [s] at hm2b; omega, a, H.hasWalk_trans hw1 hw2⟩
  have hmono : ∀ a c : Fin m, H.cumBall (q / 2) a c = true → H.cumBall s a c = true := by
    intro a c h
    obtain ⟨m1, h1, h2, hw⟩ := (H.cumBall_eq_true_iff (q / 2) a c).mp h
    exact (H.cumBall_eq_true_iff s a c).mpr ⟨m1, h1, by dsimp [s]; omega, hw⟩
  by_cases hr_ij : H.cumBall (q / 2) i j = true
  · have hs_ij : H.cumBall s i j = true := hmono i j hr_ij
    have hs_ji : H.cumBall s j i = false := Bool.eq_false_iff.mpr fun h => hno_opp i j hr_ij h
    have hr_ji : H.cumBall (q / 2) j i = false := Bool.eq_false_iff.mpr fun h => hno_opp i j hr_ij (hmono j i h)
    rw [ite_eq_left hr_ij] at hi_bd
    rw [ite_eq_right (by rw [hr_ji]; decide), ite_eq_right (by rw [hs_ji]; decide)] at hj_bd
    rw [ite_eq_left (Or.inl hs_ij), ite_eq_left (Or.inr hr_ij)]
    linarith
  · by_cases hr_ji : H.cumBall (q / 2) j i = true
    · have hs_ji : H.cumBall s j i = true := hmono j i hr_ji
      have hs_ij : H.cumBall s i j = false := Bool.eq_false_iff.mpr fun h => hno_opp j i hr_ji h
      rw [ite_eq_left hr_ji] at hj_bd
      rw [ite_eq_right hr_ij, ite_eq_right (by rw [hs_ij]; decide)] at hi_bd
      rw [ite_eq_left (Or.inr hr_ji), ite_eq_left (Or.inl hs_ji)]
      linarith
    · rw [ite_eq_right hr_ij] at hi_bd
      rw [ite_eq_right hr_ji] at hj_bd
      by_cases hs_ij : H.cumBall s i j = true <;> by_cases hs_ji : H.cumBall s j i = true
      · rw [ite_eq_left hs_ij] at hi_bd; rw [ite_eq_left hs_ji] at hj_bd
        rw [ite_eq_left (Or.inl hs_ij), ite_eq_left (Or.inl hs_ji)]; linarith
      · rw [ite_eq_left hs_ij] at hi_bd; rw [ite_eq_right hs_ji] at hj_bd
        rw [ite_eq_left (Or.inl hs_ij), ite_eq_right (by tauto)]; linarith
      · rw [ite_eq_right hs_ij] at hi_bd; rw [ite_eq_left hs_ji] at hj_bd
        rw [ite_eq_right (by tauto), ite_eq_left (Or.inl hs_ji)]; linarith
      · rw [ite_eq_right hs_ij] at hi_bd; rw [ite_eq_right hs_ji] at hj_bd
        rw [ite_eq_right (by tauto), ite_eq_right (by tauto)]; linarith

/-- **Pure-Linear Predecessor-Rerouting Closure of Positive-Indegree Shortcut-Free Digraphs (`DATG 108 §1.2`):**
    Every `QFree(q)` digraph (`q ≥ 2`) with `δ⁺ ≥ 1`, `δ⁻ ≥ 1`, and `IsArcShortcutFreeUpTo H (⌈q/2⌉ + 1)`
    (in particular ALL positive-indegree junctions of arbitrary diameter!) passes unrestricted Gate 2
    already at **PSD rank `0`** (`HasMasterDNNCertOfRank H q 0 1`, hence `HasMasterDNNCert H q 1`)! -/
theorem masterDNN_predecessorRerouting_posInDeg_shortcutFree {m q : ℕ} (hq : 2 ≤ q)
    (H : OrientedDigraph m) (hfree : ¬H.hasDirectedCycleLe q)
    (hsink : ∀ i : Fin m, (H.outNbrs i).Nonempty)
    (hsrc : ∀ i : Fin m, (H.inNbrs i).Nonempty)
    (hsf : IsArcShortcutFreeUpTo H ((q + 1) / 2 + 1)) :
    HasMasterDNNCertOfRank H q 0 1 ∧ HasMasterDNNCert H q 1 := by
  suffices h0 : HasMasterDNNCertOfRank H q 0 1 by
    exact ⟨h0, hasMasterDNNCertOfRank_implies_hasMasterDNNCert h0⟩
  let s := (q + 1) / 2
  let p0 := walkBudgetCoeff q 0
  let b := (1 - p0) / ((q : ℝ) + 1)
  obtain ⟨hps, _, _, hp0_bd, _⟩ := walkBudget_properties hq
  obtain ⟨R, hR_nn, hR_row, hR_diag, hRM_diag, hRM_off⟩ :=
    walkBudget_matrix_core_bound hq H hfree hsink hsf
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by linarith
  have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hqm1_ne : (q : ℝ) - 1 ≠ 0 := ne_of_gt hqm1_pos
  choose pred hpred using hsrc
  have hpred_adj : ∀ i : Fin m, H.adj (pred i) i = true := fun i => (Finset.mem_filter.mp (hpred i)).2
  let a : ℝ := (q : ℝ) * b / ((q : ℝ) - 1)
  have hb_nn : 0 ≤ b := div_nonneg (sub_nonneg.mpr hp0_bd.2) hq1_pos.le
  have ha_nn : 0 ≤ a := div_nonneg (mul_nonneg hq_pos.le hb_nn) hqm1_pos.le
  have hqa_le1 : (q : ℝ) * a ≤ 1 := by
    have h1 : 1 - p0 ≤ ((q : ℝ) - 1) / (q : ℝ) := by
      have := hp0_bd.1
      rw [show ((q : ℝ) - 1) / (q : ℝ) = 1 - 1 / (q : ℝ) by field_simp [hq_ne]]
      linarith
    have h2 : (q : ℝ) * a = (q : ℝ) ^ 2 * (1 - p0) / (((q : ℝ) + 1) * ((q : ℝ) - 1)) := by
      dsimp [a, b]; field_simp [hq1_pos.ne', hqm1_ne]
    rw [h2, div_le_one (mul_pos hq1_pos hqm1_pos)]
    have h3 : (q : ℝ) * (1 - p0) ≤ (q : ℝ) - 1 := by rwa [le_div_iff₀ hq_pos, mul_comm] at h1
    nlinarith
  have haq_le_p0 : a / (q : ℝ) ≤ p0 := by
    have h1 : a / (q : ℝ) ≤ 1 / (q : ℝ) := by
      have : (q : ℝ) * a ≤ (q : ℝ) := le_trans hqa_le1 (by exact_mod_cast (by omega : 1 ≤ q))
      rw [div_le_div_iff₀ hq_pos hq_pos]
      nlinarith [hqa_le1, show (1 : ℝ) ≤ (q : ℝ) by exact_mod_cast (by omega : 1 ≤ q)]
    exact h1.trans hp0_bd.1
  let Q : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j =>
    R i j - (a / (q : ℝ)) * (if j = i then 1 else 0) + a * (if j = pred i then 1 else 0)
  refine ⟨Q, fun x => Fin.elim0 x, ?_, ?_, ?_⟩
  · intro i j
    dsimp [Q, Matrix.of_apply]
    by_cases hji : j = i
    · subst hji
      rw [ite_eq_left rfl, hR_diag j, mul_one]
      have hne : j ≠ pred j := fun h => by have := hpred_adj j; rw [← h, H.irrefl] at this; cases this
      rw [ite_eq_right hne, mul_zero, add_zero]
      linarith [haq_le_p0]
    · rw [ite_eq_right hji, mul_zero, sub_zero]
      exact add_nonneg (hR_nn i j) (mul_nonneg ha_nn (by split_ifs <;> norm_num))
  · intro i
    dsimp [Q, Matrix.of_apply]
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h1 : (∑ j : Fin m, if j = i then (1 : ℝ) else 0) = 1 := by simp
    have h2 : (∑ j : Fin m, if j = pred i then (1 : ℝ) else 0) = 1 := by simp
    rw [hR_row i, h1, h2, mul_one, mul_one]
    dsimp [a, b, p0]; field_simp [hq_ne, hq1_pos.ne', hqm1_ne]; ring
  · intro i j
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    have hQM : ∀ u v : Fin m,
        (Q * ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat)) u v =
        (R * ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat)) u v -
        (a / (q : ℝ)) * (if u = v then 1 else 0) - a * H.adjMat u v +
        a * (if pred u = v then 1 else 0) + (q : ℝ) * a * H.adjMat (pred u) v := by
      intro u v
      have h1 : ∀ k : Fin m, Q u k * ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat) k v =
          R u k * ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat) k v -
          (a / (q : ℝ)) * (if k = u then ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat) u v else 0) +
          a * (if k = pred u then ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat) (pred u) v else 0) := by
        intro k; dsimp [Q, Matrix.of_apply]
        by_cases hku : k = u
        · have hne : k ≠ pred u := fun h => by
            have := hpred_adj u; rw [← h, hku, H.irrefl] at this; cases this
          simp only [ite_eq_left hku, ite_eq_right hne]; rw [hku]; ring
        · by_cases hkp : k = pred u
          · simp only [ite_eq_right hku, ite_eq_left hkp]; rw [hkp]; ring
          · simp only [ite_eq_right hku, ite_eq_right hkp]; ring
      rw [Matrix.mul_apply]
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [← Matrix.mul_apply]
      simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
      field_simp [hq_ne]; ring
    rw [hQM i j, hQM j i]
    by_cases hij : i = j
    · subst hij
      rw [hRM_diag i, ite_eq_left rfl, H.adjMat_diag i]
      have hne : pred i ≠ i := fun h => by have := hpred_adj i; rw [h, H.irrefl] at this; cases this
      rw [ite_eq_right hne]
      have hpi : H.adjMat (pred i) i = 1 := by simp [OrientedDigraph.adjMat, hpred_adj i]
      rw [hpi]
      have hom : omegaTwin H q i i = 1 := by simp [omegaTwin]
      rw [hom]
      have hdiag_val : p0 - a / (q : ℝ) * 1 - a * 0 + a * 0 + (q : ℝ) * a * 1 = 1 := by
        dsimp [a, b, p0]
        field_simp [hq_ne, hq1_pos.ne', hqm1_ne]; ring
      linarith
    · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij)]
      have hom_bare :
          (if H.cumBall s i j = true ∨ H.cumBall (q / 2) j i = true then (1 : ℝ) else 0) +
          (if H.cumBall s j i = true ∨ H.cumBall (q / 2) i j = true then (1 : ℝ) else 0) ≤
          omegaTwin H q i j + omegaTwin H q j i := by
        have h1 : ∀ u v : Fin m,
            (if H.cumBall s u v = true ∨ H.cumBall (q / 2) v u = true then (1 : ℝ) else 0) ≤
            omegaTwin H q u v := fun u v => by
          dsimp [omegaTwin, Matrix.of_apply, s]
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso; exact h2 (Or.inr (h1.elim Or.inl (fun h => Or.inr (Or.inl h))))
          · norm_num
          · exact le_rfl
        linarith [h1 i j, h1 j i]
      -- Case 1: arc between `i` and `j`
      by_cases hij_adj : H.adj i j = true
      · have hji_f : H.adj j i = false := H.antisymm i j hij_adj
        have hAij : H.adjMat i j = 1 := by simp [OrientedDigraph.adjMat, hij_adj]
        have hAji : H.adjMat j i = 0 := by simp [OrientedDigraph.adjMat, hji_f]
        have hpi_ne : pred i ≠ j := fun h => by
          have := hpred_adj i; rw [h, hji_f] at this; cases this
        have hpi_j : H.adjMat (pred i) j = 0 := by
          simp only [OrientedDigraph.adjMat, Matrix.of_apply, ite_eq_right_iff, one_ne_zero, imp_false]
          intro hadj
          exact hsf (pred i) j 2 hadj le_rfl (by omega) ⟨i, hpred_adj i, ⟨j, hij_adj, rfl⟩⟩
        have hpj_i : H.adjMat (pred j) i = 0 := by
          simp only [OrientedDigraph.adjMat, Matrix.of_apply, ite_eq_right_iff, one_ne_zero, imp_false]
          intro hadj
          exact hsf (pred j) j 2 (hpred_adj j) le_rfl (by omega) ⟨i, hadj, ⟨j, hij_adj, rfl⟩⟩
        rw [hAij, hAji, ite_eq_right hpi_ne, hpi_j, hpj_i]
        have hdpj : (if pred j = i then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
        have hcore := (hRM_off i j hij).2
        nlinarith [ha_nn, hcore, hom_bare]
      · by_cases hji_adj : H.adj j i = true
        · have hij_f : H.adj i j = false := H.antisymm j i hji_adj
          have hAji : H.adjMat j i = 1 := by simp [OrientedDigraph.adjMat, hji_adj]
          have hAij : H.adjMat i j = 0 := by simp [OrientedDigraph.adjMat, hij_f]
          have hpj_ne : pred j ≠ i := fun h => by
            have := hpred_adj j; rw [h, hij_f] at this; cases this
          have hpj_i : H.adjMat (pred j) i = 0 := by
            simp only [OrientedDigraph.adjMat, Matrix.of_apply, ite_eq_right_iff, one_ne_zero, imp_false]
            intro hadj
            exact hsf (pred j) i 2 hadj le_rfl (by omega) ⟨j, hpred_adj j, ⟨i, hji_adj, rfl⟩⟩
          have hpi_j : H.adjMat (pred i) j = 0 := by
            simp only [OrientedDigraph.adjMat, Matrix.of_apply, ite_eq_right_iff, one_ne_zero, imp_false]
            intro hadj
            exact hsf (pred i) i 2 (hpred_adj i) le_rfl (by omega) ⟨j, hadj, ⟨i, hji_adj, rfl⟩⟩
          rw [hAij, hAji, ite_eq_right hpj_ne, hpi_j, hpj_i]
          have hdpi : (if pred i = j then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
          have hcore := (hRM_off i j hij).2
          nlinarith [ha_nn, hcore, hom_bare]
        · -- Case 2: non-arc between `i` and `j`
          have hij_f : H.adj i j = false := Bool.eq_false_iff.mpr hij_adj
          have hji_f : H.adj j i = false := Bool.eq_false_iff.mpr hji_adj
          have hAij : H.adjMat i j = 0 := by simp [OrientedDigraph.adjMat, hij_f]
          have hAji : H.adjMat j i = 0 := by simp [OrientedDigraph.adjMat, hji_f]
          have hpi_ne : pred i ≠ j := fun h => by have := hpred_adj i; rw [h, hji_f] at this; cases this
          have hpj_ne : pred j ≠ i := fun h => by have := hpred_adj j; rw [h, hij_f] at this; cases this
          rw [hAij, hAji, ite_eq_right hpi_ne, ite_eq_right hpj_ne]
          by_cases htw : H.adj (pred i) j = true ∨ H.adj (pred j) i = true
          · have hin_tw : hasInTwin H i j := by
              rcases htw with h1 | h2
              · exact ⟨pred i, hpred_adj i, h1⟩
              · exact ⟨pred j, h2, hpred_adj j⟩
            have hin_tw' : hasInTwin H j i := by
              obtain ⟨u, h1, h2⟩ := hin_tw; exact ⟨u, h2, h1⟩
            have hRM_ij0 : (R * ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat)) i j = 0 := by
              by_contra hne
              have hc := (hRM_off i j hij).1 hne
              obtain ⟨k, hk1, hks, hwk⟩ := (H.cumBall_eq_true_iff s i j).mp hc
              exact arcShortcutFree_twins_no_short_walk hsf (Or.inr hin_tw) hk1 hks hwk
            have hRM_ji0 : (R * ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat)) j i = 0 := by
              by_contra hne
              have hc := (hRM_off j i (Ne.symm hij)).1 hne
              obtain ⟨k, hk1, hks, hwk⟩ := (H.cumBall_eq_true_iff s j i).mp hc
              exact arcShortcutFree_twins_no_short_walk hsf (Or.inr hin_tw') hk1 hks hwk
            have hom1 : omegaTwin H q i j = 1 := by simp [omegaTwin, hin_tw]
            have hom2 : omegaTwin H q j i = 1 := by simp [omegaTwin, hin_tw']
            have hle1 : H.adjMat (pred i) j ≤ 1 := by dsimp [OrientedDigraph.adjMat]; split_ifs <;> norm_num
            have hle2 : H.adjMat (pred j) i ≤ 1 := by dsimp [OrientedDigraph.adjMat]; split_ifs <;> norm_num
            rw [hRM_ij0, hRM_ji0, hom1, hom2]
            have h1 : (q : ℝ) * a * H.adjMat (pred i) j ≤ 1 :=
              (mul_le_of_le_one_right (mul_nonneg hq_pos.le ha_nn) hle1).trans hqa_le1
            have h2 : (q : ℝ) * a * H.adjMat (pred j) i ≤ 1 :=
              (mul_le_of_le_one_right (mul_nonneg hq_pos.le ha_nn) hle2).trans hqa_le1
            linarith [h1, h2]
          · rw [not_or] at htw
            have hpi_j : H.adjMat (pred i) j = 0 := by simp [OrientedDigraph.adjMat, htw.1]
            have hpj_i : H.adjMat (pred j) i = 0 := by simp [OrientedDigraph.adjMat, htw.2]
            rw [hpi_j, hpj_i]
            have hcore := (hRM_off i j hij).2
            linarith [hcore, hom_bare]

private lemma continuous_finset_inf' {α ι : Type*} [TopologicalSpace α]
    {s : Finset ι} (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x => s.inf' hs fun i => f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s ha ih =>
    by_cases hs' : s.Nonempty
    · have hfun : (fun x => (insert a s).inf' hs fun i => f i x) =
          fun x => min (f a x) (s.inf' hs' fun i => f i x) := by
        funext x; exact Finset.inf'_insert hs' (f := fun i => f i x)
      rw [hfun]
      exact (hf a (Finset.mem_insert_self a s)).min
        (ih hs' fun i hi => hf i (Finset.mem_insert_of_mem hi))
    · rw [Finset.not_nonempty_iff_eq_empty] at hs'
      subst hs'
      simpa using hf a (Finset.mem_insert_self a ∅)

/-- **Exact Fractional Packing–Covering Duality on Sinkless Digraphs (`DATG 108 §3.1`):**
    Using only `exists_dual_or_strict_primal`, every nonempty sinkless digraph `H` admits
    `τ > 0` and nonnegative `μ, lam` with `∑ μ = ∑ lam = τ`, `A μ ≥ 1`, and `Aᵀ lam ≤ 1`. -/
lemma fractional_packing_covering_duality {m : ℕ} (hm : 0 < m) (H : OrientedDigraph m)
    (hsink : ∀ i : Fin m, (H.outNbrs i).Nonempty) :
    ∃ (τ : ℝ) (μ lam : Fin m → ℝ),
      0 < τ ∧ (∀ j, 0 ≤ μ j) ∧ (∀ k, 0 ≤ lam k) ∧
      ∑ j : Fin m, μ j = τ ∧ ∑ k : Fin m, lam k = τ ∧
      (∀ i : Fin m, 1 ≤ ∑ j : Fin m, H.adjMat i j * μ j) ∧
      (∀ j : Fin m, ∑ k : Fin m, H.adjMat k j * lam k ≤ 1) := by
  let Δ : Set (Fin m → ℝ) := {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}
  let r0 : Fin m := ⟨0, hm⟩
  have hneU : (Finset.univ : Finset (Fin m)).Nonempty := ⟨r0, Finset.mem_univ _⟩
  let f : (Fin m → ℝ) → ℝ := fun p =>
    Finset.univ.inf' hneU (fun i => ∑ j : Fin m, H.adjMat i j * p j)
  have hΔ_ne : Δ.Nonempty := ⟨fun _ => 1 / (m : ℝ), fun _ => by positivity, by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    field_simp [hmR]⟩
  have hΔ_closed : IsClosed Δ := by
    have heq : Δ = (⋂ i : Fin m, {p : Fin m → ℝ | 0 ≤ p i}) ∩ {p | ∑ i, p i = 1} := by
      ext p; simp [Δ]
    rw [heq]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  have hΔ_bdd : Bornology.IsBounded Δ := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin m → ℝ)]
    refine ⟨1, fun p hp => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_of_nonneg (hp.1 i)]
    calc p i ≤ ∑ j : Fin m, p j := Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)
      _ = 1 := hp.2
  have hΔ_comp : IsCompact Δ := Metric.isCompact_of_isClosed_isBounded hΔ_closed hΔ_bdd
  have hf_cont : Continuous f := by
    dsimp [f]
    exact continuous_finset_inf' hneU fun i _ =>
      continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
  obtain ⟨μ0, hμ0_mem, hμ0_max⟩ := hΔ_comp.exists_isMaxOn hΔ_ne hf_cont.continuousOn
  set v := f μ0
  have hv_pos : 0 < v := by
    let unif : Fin m → ℝ := fun _ => 1 / (m : ℝ)
    have hunif_mem : unif ∈ Δ := ⟨fun _ => by positivity, by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      field_simp [hmR]⟩
    have hle : f unif ≤ v := hμ0_max hunif_mem
    have hpos_u : 1 / (m : ℝ) ≤ f unif := by
      rw [Finset.le_inf'_iff]
      intro i _
      obtain ⟨j0, hj0⟩ := hsink i
      have hterm : H.adjMat i j0 * unif j0 = 1 / (m : ℝ) := by
        simp [OrientedDigraph.adjMat, (Finset.mem_filter.mp hj0).2, unif]
      calc 1 / (m : ℝ) = H.adjMat i j0 * unif j0 := hterm.symm
        _ ≤ ∑ j : Fin m, H.adjMat i j * unif j :=
            Finset.single_le_sum (fun j _ => mul_nonneg (H.adjMat_nonneg i j) (by positivity))
              (Finset.mem_univ j0)
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    linarith [show (0 : ℝ) < 1 / (m : ℝ) by positivity]
  let B : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => H.adjMat i j - v
  rcases exists_dual_or_strict_primal hm B with ⟨lam0, hlam0_nn, hlam0_sum, hlam0_le⟩ | ⟨p, hp_nn, hp_sum, hp_pos⟩
  · refine ⟨1 / v, fun j => μ0 j / v, fun k => lam0 k / v, by positivity,
      fun j => div_nonneg (hμ0_mem.1 j) hv_pos.le,
      fun k => div_nonneg (hlam0_nn k) hv_pos.le,
      by rw [← Finset.sum_div, hμ0_mem.2],
      by rw [← Finset.sum_div, hlam0_sum], ?_, ?_⟩
    · intro i
      have hi : v ≤ ∑ j : Fin m, H.adjMat i j * μ0 j := Finset.inf'_le _ (Finset.mem_univ i)
      have hrw : ∑ j : Fin m, H.adjMat i j * (μ0 j / v) = (∑ j : Fin m, H.adjMat i j * μ0 j) / v := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [hrw, one_le_div hv_pos]; exact hi
    · intro j
      have hj := hlam0_le j
      dsimp [B, Matrix.mulVec, dotProduct] at hj
      simp only [sub_mul, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hlam0_sum, mul_one] at hj
      have hrw : ∑ k : Fin m, H.adjMat k j * (lam0 k / v) = (∑ k : Fin m, H.adjMat k j * lam0 k) / v := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by ring
      rw [hrw, div_le_one hv_pos]; linarith
  · exfalso
    have hp_mem : p ∈ Δ := ⟨hp_nn, hp_sum⟩
    have hgt : v < f p := by
      rw [Finset.lt_inf'_iff]
      intro i _
      have hi := hp_pos i
      dsimp [B, Matrix.mulVec, dotProduct] at hi
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hp_sum, mul_one] at hi
      linarith
    have hle : f p ≤ v := hμ0_max hp_mem
    linarith

/-- **Construction A Closing Unrestricted Gate 2 (`MasterDNN`) on ALL Sinkless Shortcut-Free Digraphs (`DATG 108` Thm 2):**
    For EVERY `q ≥ 2` and EVERY finite nonempty sinkless `QFree(q)` digraph `H` with
    `IsArcShortcutFreeUpTo H (⌈q/2⌉ + 1)` (allowing arbitrary sources and unbounded junction
    diameter!), the incidence-packing difference-square Gram `(Q = R + b T, P = 2 K_b)`
    unconditionally certifies **`HasMasterDNNCert H q 1`** (Gate 2 at exact level `c = 1`),
    and yields `UnifTwinQ` & `q * d + 1 ≤ m`! -/
theorem masterDNN_constructionA_sinkless_shortcutFree_allQ {m q : ℕ} (hm : 0 < m) (hq : 2 ≤ q)
    (H : OrientedDigraph m) (hfree : ¬H.hasDirectedCycleLe q)
    (hsink : ∀ i : Fin m, (H.outNbrs i).Nonempty)
    (hsf : IsArcShortcutFreeUpTo H ((q + 1) / 2 + 1)) :
    HasMasterDNNCert H q 1 ∧
    (∀ d : ℕ, (∀ i : Fin m, d ≤ H.outDeg i) →
      (((q * d + 1) * m : ℕ) : ℝ) ≤ ∑ i : Fin m, ∑ j : Fin m, omegaTwin H q i j ∧
      q * d + 1 ≤ m) := by
  let s := (q + 1) / 2
  let p0 := walkBudgetCoeff q 0
  let α := 1 - p0
  let b := α / ((q : ℝ) + 1)
  obtain ⟨_, _, _, hp0_bd, _⟩ := walkBudget_properties hq
  obtain ⟨R, hR_nn, hR_row, hR_diag, hRM_diag, hRM_off⟩ :=
    walkBudget_matrix_core_bound hq H hfree hsink hsf
  obtain ⟨τ, μ, lam, hτ_pos, hμ_nn, hlam_nn, hμ_sum, hlam_sum, hcov, hpack⟩ :=
    fractional_packing_covering_duality hm H hsink
  have hτ_ne : τ ≠ 0 := ne_of_gt hτ_pos
  have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by exact_mod_cast (by omega : 0 < q + 1)
  have hα_nn : 0 ≤ α := sub_nonneg.mpr hp0_bd.2
  have hb_nn : 0 ≤ b := div_nonneg hα_nn hq1_pos.le
  -- Normalized cover vectors `h j x = A_{x j} / (A μ)_x` and exit indicators `w k x = A_{k x}`
  let aVec : Fin m → ℝ := fun x => ∑ j : Fin m, H.adjMat x j * μ j
  have ha_ge1 : ∀ x : Fin m, 1 ≤ aVec x := hcov
  have ha_pos : ∀ x : Fin m, 0 < aVec x := fun x => lt_of_lt_of_le zero_lt_one (ha_ge1 x)
  let hVec : Fin m → Fin m → ℝ := fun j x => H.adjMat x j / aVec x
  let wVec : Fin m → Fin m → ℝ := fun k x => H.adjMat k x
  have hh_nn : ∀ j x, 0 ≤ hVec j x := fun j x => div_nonneg (H.adjMat_nonneg x j) (ha_pos x).le
  have hh_le1 : ∀ j x, hVec j x ≤ 1 := fun j x => by
    dsimp [hVec]
    rw [div_le_one (ha_pos x)]
    have hA : H.adjMat x j ≤ 1 := by dsimp [OrientedDigraph.adjMat]; split_ifs <;> norm_num
    linarith [ha_ge1 x]
  have hh_part : ∀ x : Fin m, ∑ j : Fin m, μ j * hVec j x = 1 := by
    intro x
    have h1 : ∑ j : Fin m, μ j * hVec j x = (∑ j : Fin m, H.adjMat x j * μ j) / aVec x := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by dsimp [hVec]; ring
    rw [h1, div_self (ne_of_gt (ha_pos x))]
  have hlam_le1 : ∀ k : Fin m, lam k ≤ 1 := by
    intro k
    obtain ⟨j0, hj0⟩ := hsink k
    have hA : H.adjMat k j0 = 1 := by simp [OrientedDigraph.adjMat, (Finset.mem_filter.mp hj0).2]
    calc lam k = H.adjMat k j0 * lam k := by rw [hA, one_mul]
      _ ≤ ∑ r : Fin m, H.adjMat r j0 * lam r :=
          Finset.single_le_sum (fun r _ => mul_nonneg (H.adjMat_nonneg r j0) (hlam_nn r)) (Finset.mem_univ k)
      _ ≤ 1 := hpack j0
  let T : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun _ k => lam k / τ
  let Q : Matrix (Fin m) (Fin m) ℝ := R + b • T
  let P : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun x y =>
    (b / τ) * ∑ j : Fin m, ∑ k : Fin m, μ j * lam k *
      ((hVec j x - (if k = x then 1 else 0)) * (hVec j y - (if k = y then 1 else 0)) +
       (q : ℝ) * ((hVec j x - wVec k x) * (hVec j y - wVec k y)))
  have hP_psd : IsPsdQuad P := by
    constructor
    · ext x y; simp only [Matrix.transpose_apply, P, Matrix.of_apply]
      congr 1; refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    · intro z
      have hrew : ∑ x : Fin m, ∑ y : Fin m, z x * P x y * z y =
          (b / τ) * ∑ j : Fin m, ∑ k : Fin m, μ j * lam k *
            ((∑ x : Fin m, z x * (hVec j x - (if k = x then 1 else 0))) ^ 2 +
             (q : ℝ) * (∑ x : Fin m, z x * (hVec j x - wVec k x)) ^ 2) := by
        simp only [P, Matrix.of_apply]
        have h1 : ∀ x y : Fin m,
            z x * ((b / τ) * ∑ j : Fin m, ∑ k : Fin m, μ j * lam k *
              ((hVec j x - (if k = x then 1 else 0)) * (hVec j y - (if k = y then 1 else 0)) +
               (q : ℝ) * ((hVec j x - wVec k x) * (hVec j y - wVec k y)))) * z y =
            (b / τ) * ∑ j : Fin m, ∑ k : Fin m, μ j * lam k *
              ((z x * (hVec j x - (if k = x then 1 else 0))) * (z y * (hVec j y - (if k = y then 1 else 0))) +
               (q : ℝ) * ((z x * (hVec j x - wVec k x)) * (z y * (hVec j y - wVec k y)))) := fun x y => by
          have hpull : ∀ S : ℝ, z x * ((b / τ) * S) * z y = (b / τ) * (z x * S * z y) := fun S => by ring
          rw [hpull]
          congr 1
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by ring
        simp_rw [h1, ← Finset.mul_sum]
        congr 1
        calc ∑ x : Fin m, ∑ y : Fin m, ∑ j : Fin m, ∑ k : Fin m, μ j * lam k *
              ((z x * (hVec j x - (if k = x then 1 else 0))) * (z y * (hVec j y - (if k = y then 1 else 0))) +
               (q : ℝ) * ((z x * (hVec j x - wVec k x)) * (z y * (hVec j y - wVec k y))))
            = ∑ x : Fin m, ∑ j : Fin m, ∑ y : Fin m, ∑ k : Fin m, μ j * lam k *
              ((z x * (hVec j x - (if k = x then 1 else 0))) * (z y * (hVec j y - (if k = y then 1 else 0))) +
               (q : ℝ) * ((z x * (hVec j x - wVec k x)) * (z y * (hVec j y - wVec k y)))) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ j : Fin m, ∑ x : Fin m, ∑ y : Fin m, ∑ k : Fin m, μ j * lam k *
              ((z x * (hVec j x - (if k = x then 1 else 0))) * (z y * (hVec j y - (if k = y then 1 else 0))) +
               (q : ℝ) * ((z x * (hVec j x - wVec k x)) * (z y * (hVec j y - wVec k y)))) := Finset.sum_comm
          _ = ∑ j : Fin m, ∑ x : Fin m, ∑ k : Fin m, ∑ y : Fin m, μ j * lam k *
              ((z x * (hVec j x - (if k = x then 1 else 0))) * (z y * (hVec j y - (if k = y then 1 else 0))) +
               (q : ℝ) * ((z x * (hVec j x - wVec k x)) * (z y * (hVec j y - wVec k y)))) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ j : Fin m, ∑ k : Fin m, ∑ x : Fin m, ∑ y : Fin m, μ j * lam k *
              ((z x * (hVec j x - (if k = x then 1 else 0))) * (z y * (hVec j y - (if k = y then 1 else 0))) +
               (q : ℝ) * ((z x * (hVec j x - wVec k x)) * (z y * (hVec j y - wVec k y)))) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ j : Fin m, ∑ k : Fin m, μ j * lam k *
              ((∑ x : Fin m, z x * (hVec j x - (if k = x then 1 else 0))) ^ 2 +
               (q : ℝ) * (∑ x : Fin m, z x * (hVec j x - wVec k x)) ^ 2) := by
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
              simp_rw [← Finset.mul_sum]
              congr 1
              simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← sq]
      rw [hrew]
      refine mul_nonneg (div_nonneg hb_nn hτ_pos.le) (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => ?_)
      exact mul_nonneg (mul_nonneg (hμ_nn j) (hlam_nn k))
        (add_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg q) (sq_nonneg _)))
  -- Exact identity (7) of `DATG 108 §3.1`:
  -- `(b T M)_{xy} + (b T M)_{yx} + P_{xy} = b * ((q + 1) ∑ μ_j h_j(x) h_j(y) + δ_{xy} lam_x + q ∑ lam_k w_k(x) w_k(y))`
  have hid7 : ∀ x y : Fin m,
      ((b • T) * ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat)) x y +
      ((b • T) * ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat)) y x + P x y =
      b * (((q : ℝ) + 1) * (∑ j : Fin m, μ j * hVec j x * hVec j y) +
           (if x = y then lam x else 0) +
           (q : ℝ) * (∑ k : Fin m, lam k * wVec k x * wVec k y)) := by
    intro x y
    have hbTM : ∀ u v : Fin m,
        ((b • T) * ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat)) u v =
        (b / τ) * ∑ k : Fin m, lam k * ((if k = v then 1 else 0) + (q : ℝ) * wVec k v) := by
      intro u v
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Matrix.smul_apply, T, Matrix.of_apply, smul_eq_mul, Matrix.add_apply,
        Matrix.one_apply, wVec]
      ring
    have hP_exp : P x y =
        b * (((q : ℝ) + 1) * (∑ j : Fin m, μ j * hVec j x * hVec j y) +
             (if x = y then lam x else 0) +
             (q : ℝ) * (∑ k : Fin m, lam k * wVec k x * wVec k y)) -
        ((b / τ) * ∑ k : Fin m, lam k * ((if k = y then 1 else 0) + (q : ℝ) * wVec k y)) -
        ((b / τ) * ∑ k : Fin m, lam k * ((if k = x then 1 else 0) + (q : ℝ) * wVec k x)) := by
      dsimp [P, Matrix.of_apply]
      have hterm : ∀ j k : Fin m,
          μ j * lam k *
            ((hVec j x - (if k = x then 1 else 0)) * (hVec j y - (if k = y then 1 else 0)) +
             (q : ℝ) * ((hVec j x - wVec k x) * (hVec j y - wVec k y))) =
          ((q : ℝ) + 1) * (μ j * hVec j x * hVec j y) * lam k +
          μ j * (lam k * ((if k = x then 1 else 0) * (if k = y then 1 else 0))) +
          (q : ℝ) * μ j * (lam k * wVec k x * wVec k y) -
          (μ j * hVec j x) * (lam k * ((if k = y then 1 else 0) + (q : ℝ) * wVec k y)) -
          (μ j * hVec j y) * (lam k * ((if k = x then 1 else 0) + (q : ℝ) * wVec k x)) :=
        fun j k => by ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hS1 : ∑ j : Fin m, ∑ k : Fin m, ((q : ℝ) + 1) * (μ j * hVec j x * hVec j y) * lam k =
          τ * (((q : ℝ) + 1) * ∑ j : Fin m, μ j * hVec j x * hVec j y) := by
        simp_rw [← Finset.mul_sum, hlam_sum, ← Finset.sum_mul, ← Finset.mul_sum]; ring
      have hS2 : ∑ j : Fin m, ∑ k : Fin m, μ j * (lam k * ((if k = x then (1 : ℝ) else 0) * (if k = y then 1 else 0))) =
          τ * (if x = y then lam x else 0) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hμ_sum]
        congr 1
        by_cases hxy : x = y
        · subst hxy; simp
        · rw [ite_eq_right hxy]
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hkx : k = x
          · subst hkx; simp [hxy]
          · simp [hkx]
      have hS3 : ∑ j : Fin m, ∑ k : Fin m, (q : ℝ) * μ j * (lam k * wVec k x * wVec k y) =
          τ * ((q : ℝ) * ∑ k : Fin m, lam k * wVec k x * wVec k y) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, hμ_sum]; ring
      have hS4 : ∑ j : Fin m, ∑ k : Fin m,
            (μ j * hVec j x) * (lam k * ((if k = y then 1 else 0) + (q : ℝ) * wVec k y)) =
          ∑ k : Fin m, lam k * ((if k = y then 1 else 0) + (q : ℝ) * wVec k y) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hh_part x, one_mul]
      have hS5 : ∑ j : Fin m, ∑ k : Fin m,
            (μ j * hVec j y) * (lam k * ((if k = x then 1 else 0) + (q : ℝ) * wVec k x)) =
          ∑ k : Fin m, lam k * ((if k = x then 1 else 0) + (q : ℝ) * wVec k x) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hh_part y, one_mul]
      rw [hS1, hS2, hS3, hS4, hS5]
      field_simp [hτ_ne]
    rw [hbTM x y, hbTM y x, hP_exp]; ring
  have hcert : HasMasterDNNCert H q 1 := by
    refine ⟨Q, P, ?_, ?_, hP_psd, ?_⟩
    · intro i j
      dsimp [Q, T, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      exact add_nonneg (hR_nn i j) (mul_nonneg hb_nn (div_nonneg (hlam_nn j) hτ_pos.le))
    · intro i
      dsimp [Q, T, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      rw [Finset.sum_add_distrib, hR_row i, ← Finset.mul_sum, ← Finset.sum_div, hlam_sum,
        div_self hτ_ne, mul_one]; ring
    · intro x y
      have hQsplit : ∀ u v : Fin m,
          (Q * ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat)) u v =
          (R * ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat)) u v +
          ((b • T) * ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat)) u v := fun u v => by
        dsimp [Q]; rw [Matrix.add_mul, Matrix.add_apply]
      rw [hQsplit x y, hQsplit y x]
      have hsum_eq :
          ((R * ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat)) x y +
           ((b • T) * ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat)) x y) +
          ((R * ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat)) y x +
           ((b • T) * ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat)) y x) + P x y =
          ((R * ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat)) x y +
           (R * ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat)) y x) +
          b * (((q : ℝ) + 1) * (∑ j : Fin m, μ j * hVec j x * hVec j y) +
               (if x = y then lam x else 0) +
               (q : ℝ) * (∑ k : Fin m, lam k * wVec k x * wVec k y)) := by
        linarith [hid7 x y]
      rw [hsum_eq]
      have hcov_bd : ∑ j : Fin m, μ j * hVec j x * hVec j y ≤ 1 := by
        calc ∑ j : Fin m, μ j * hVec j x * hVec j y
            ≤ ∑ j : Fin m, μ j * hVec j x := Finset.sum_le_sum fun j _ =>
              mul_le_of_le_one_right (mul_nonneg (hμ_nn j) (hh_nn j x)) (hh_le1 j y)
          _ = 1 := hh_part x
      have hpack_bd : ∑ k : Fin m, lam k * wVec k x * wVec k y ≤ 1 := by
        calc ∑ k : Fin m, lam k * wVec k x * wVec k y
            ≤ ∑ k : Fin m, H.adjMat k x * lam k := Finset.sum_le_sum fun k _ => by
              have hA : wVec k y ≤ 1 := by dsimp [wVec, OrientedDigraph.adjMat]; split_ifs <;> norm_num
              have hAx : 0 ≤ H.adjMat k x := H.adjMat_nonneg k x
              dsimp [wVec]
              exact (mul_le_of_le_one_right (mul_nonneg (hlam_nn k) hAx) hA).trans_eq (mul_comm _ _)
          _ ≤ 1 := hpack x
      by_cases hxy : x = y
      · subst hxy
        rw [hRM_diag x, ite_eq_left rfl]
        have hom : omegaTwin H q x x = 1 := by simp [omegaTwin]
        rw [hom]
        have hb_eq : b * (2 * ((q : ℝ) + 1)) = 2 * α := by
          dsimp [b]; field_simp [hq1_pos.ne']
        have h1 : ((q : ℝ) + 1) * (∑ j : Fin m, μ j * hVec j x * hVec j x) + lam x +
            (q : ℝ) * (∑ k : Fin m, lam k * wVec k x * wVec k x) ≤ 2 * ((q : ℝ) + 1) := by
          nlinarith [hcov_bd, hlam_le1 x, hpack_bd, hq1_pos]
        have h2 := mul_le_mul_of_nonneg_left h1 hb_nn
        dsimp [α, p0] at hb_eq h2 ⊢
        linarith
      · rw [ite_eq_right hxy, add_zero]
        by_cases htw : hasOutTwin H x y ∨ hasInTwin H x y
        · have htw' : hasOutTwin H y x ∨ hasInTwin H y x := by
            rcases htw with ⟨w, h1, h2⟩ | ⟨u, h1, h2⟩
            · exact Or.inl ⟨w, h2, h1⟩
            · exact Or.inr ⟨u, h2, h1⟩
          have hRM_xy0 : (R * ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat)) x y = 0 := by
            by_contra hne
            have hc := (hRM_off x y hxy).1 hne
            obtain ⟨k, hk1, hks, hwk⟩ := (H.cumBall_eq_true_iff s x y).mp hc
            exact arcShortcutFree_twins_no_short_walk hsf htw hk1 hks hwk
          have hRM_yx0 : (R * ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat)) y x = 0 := by
            by_contra hne
            have hc := (hRM_off y x (Ne.symm hxy)).1 hne
            obtain ⟨k, hk1, hks, hwk⟩ := (H.cumBall_eq_true_iff s y x).mp hc
            exact arcShortcutFree_twins_no_short_walk hsf htw' hk1 hks hwk
          have hom1 : omegaTwin H q x y = 1 := by simp [omegaTwin]; tauto
          have hom2 : omegaTwin H q y x = 1 := by simp [omegaTwin]; tauto
          rw [hRM_xy0, hRM_yx0, zero_add, hom1, hom2]
          have h1 : ((q : ℝ) + 1) * (∑ j : Fin m, μ j * hVec j x * hVec j y) +
              (q : ℝ) * (∑ k : Fin m, lam k * wVec k x * wVec k y) ≤ 2 * ((q : ℝ) + 1) := by
            nlinarith [hcov_bd, hpack_bd, hq1_pos]
          have h2 := mul_le_mul_of_nonneg_left h1 hb_nn
          have hb_eq : b * (2 * ((q : ℝ) + 1)) = 2 * α := by
            dsimp [b]; field_simp [hq1_pos.ne']
          have hα_le1 : α ≤ 1 := by dsimp [α, p0]; linarith [hp0_bd.1, show (0 : ℝ) < 1 / (q : ℝ) by positivity]
          linarith
        · rw [not_or] at htw
          have hcov0 : ∑ j : Fin m, μ j * hVec j x * hVec j y = 0 := by
            refine Finset.sum_eq_zero fun j _ => ?_
            by_cases h1 : H.adj x j = true
            · have h2 : H.adj y j = false := Bool.eq_false_iff.mpr fun h => htw.1 ⟨j, h1, h⟩
              simp [hVec, OrientedDigraph.adjMat, h2]
            · simp [hVec, OrientedDigraph.adjMat, h1]
          have hpack0 : ∑ k : Fin m, lam k * wVec k x * wVec k y = 0 := by
            refine Finset.sum_eq_zero fun k _ => ?_
            by_cases h1 : H.adj k x = true
            · have h2 : H.adj k y = false := Bool.eq_false_iff.mpr fun h => htw.2 ⟨k, h1, h⟩
              simp [wVec, OrientedDigraph.adjMat, h2]
            · simp [wVec, OrientedDigraph.adjMat, h1]
          rw [hcov0, hpack0, mul_zero, mul_zero, add_zero, mul_zero, add_zero]
          have hcore := (hRM_off x y hxy).2
          have h1 : ∀ u v : Fin m,
              (if H.cumBall s u v = true ∨ H.cumBall (q / 2) v u = true then (1 : ℝ) else 0) ≤
              omegaTwin H q u v := fun u v => by
            dsimp [omegaTwin, Matrix.of_apply, s]
            split_ifs with h1 h2
            · exact le_rfl
            · exfalso; exact h2 (Or.inr (h1.elim Or.inl (fun h => Or.inr (Or.inl h))))
            · norm_num
            · exact le_rfl
          linarith [hcore, h1 x y, h1 y x]
  refine ⟨hcert, ?_⟩
  intro d hdeg
  have h1 := masterDNN_implies_unifTwinQ_and_literalAllQCH.1 hcert (fun _ => 1)
    (fun _ => zero_le_one) ((q * d + 1 : ℕ) : ℝ) (fun i => by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
      have hd : (d : ℝ) ≤ ((H.outNbrs i).card : ℝ) := by exact_mod_cast hdeg i
      nlinarith [Nat.cast_nonneg (α := ℝ) q])
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    one_mul] at h1
  have hsum_le : (((q * d + 1) * m : ℕ) : ℝ) ≤ ∑ i : Fin m, ∑ j : Fin m, omegaTwin H q i j := by
    push_cast at h1 ⊢; linarith
  refine ⟨hsum_le, ?_⟩
  have htop : ∑ i : Fin m, ∑ j : Fin m, omegaTwin H q i j ≤ (m : ℝ) * (m : ℝ) := by
    calc ∑ i : Fin m, ∑ j : Fin m, omegaTwin H q i j
        ≤ ∑ _i : Fin m, ∑ _j : Fin m, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            (omegaTwin_bounds_rev_and_bhg_dom (q := q) H).1 i j |>.2.2
      _ = (m : ℝ) * (m : ℝ) := by simp
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hqd_le : ((q * d + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
    push_cast at hsum_le ⊢; nlinarith
  exact_mod_cast hqd_le

/-! ==========================================================================
    Part 2 — Exact Equivalence of Unrestricted All-`q` CH to `B1` Rigidity (`DATG 109` Thm 8)
    ========================================================================== -/

/-- Digraph obtained by inserting a single non-loop anti-absent arc `a → b`. -/
def addArcDigraph {n : ℕ} (D : OrientedDigraph n) (a b : Fin n)
    (hab : a ≠ b) (hba : D.adj b a = false) : OrientedDigraph n where
  adj i j := if i = a ∧ j = b then true else D.adj i j
  irrefl i := by
    split_ifs with h
    · exact absurd (h.1.symm.trans h.2) hab
    · exact D.irrefl i
  antisymm i j hij := by
    split_ifs at hij with h
    · rcases h with ⟨rfl, rfl⟩
      rw [ite_eq_right (by intro ⟨h1, _⟩; exact hab h1.symm), hba]
    · split_ifs with h2
      · rcases h2 with ⟨rfl, rfl⟩; rw [hba] at hij; cases hij
      · exact D.antisymm i j hij

/-- `D` is unsaturated at cutoff `q`: there is a missing non-loop arc whose insertion preserves `QFree(q)`. -/
def HasSafeArc (q : ℕ) {n : ℕ} (D : OrientedDigraph n) : Prop :=
  ∃ (a b : Fin n) (hab : a ≠ b) (hba : D.adj b a = false),
    D.adj a b = false ∧ ¬(addArcDigraph D a b hab hba).hasDirectedCycleLe q

/-- Connectivity of the undirected common-successor (`hasOutTwin`) graph on `V(D)`. -/
def CommonSuccConnected {n : ℕ} (D : OrientedDigraph n) : Prop :=
  ∀ u v : Fin n, Relation.ReflTransGen (hasOutTwin D) u v

/-- Equal-share condition `(13)` of `DATG 109 §4`: `p_i = p_k` whenever `O_i ∩ O_k ≠ ∅`. -/
def SatisfiesEqualShare {n : ℕ} (D : OrientedDigraph n) (p : Fin n → ℝ) : Prop :=
  ∀ i k : Fin n, hasOutTwin D i k → p i = p k

/-- A `B1` equal-share exception: strong, `n ≥ 2`, `QFree(q)`, positive tight pair `(w, p)`
    with `p` satisfying equal-share `(13)`, and NOT doubly regular. -/
def IsB1EqualShareException (q : ℕ) {n : ℕ} (D : OrientedDigraph n) : Prop :=
  2 ≤ n ∧ DATGStrong D ∧ ¬D.hasDirectedCycleLe q ∧
  (∃ w p : Fin n → ℝ,
    PositiveBinaryEqualizer q D w ∧ PositiveBinaryEqualizer q (binaryReverse D) p ∧
    ∑ i : Fin n, w i = 1 ∧ SatisfiesEqualShare D p) ∧
  (¬∃ d : ℕ, D.DoublyRegular d)

/-- An unsaturated, prime, connected-common-successor, constant-indegree, nonconstant-outdegree
    `B1` equal-share exception (`DATG 109` Thm 8(3)). -/
def IsUnsaturatedPrimeConnectedConstInDegB1Exception (q : ℕ) {n : ℕ} (D : OrientedDigraph n) : Prop :=
  IsB1EqualShareException q D ∧ HasSafeArc q D ∧ BinaryPrime D ∧
  CommonSuccConnected D ∧ (∃ d : ℕ, ∀ i : Fin n, D.inDeg i = d) ∧ (¬∃ d : ℕ, D.Outregular d)

/-- First-crossing lemma (`DATG 109 §4.1`): a minimal `QFree(q)` failure `G` admits
    `c0 ∈ (0, 1)` and strictly positive probability laws `w, p > 0` with `K(c0) w = 1`,
    `K(c0)ᵀ p = 1`, and `det K(c0) ≠ 0`, where `K(c) = I + (q * c) • A_G`. -/
private lemma minimalFailure_firstCrossing {r q : ℕ} (hq : 2 ≤ q) {G : OrientedDigraph r}
    (hF : MinimalBinaryFailure q G) :
    ∃ (c0 : ℝ) (w p : Fin r → ℝ),
      0 < c0 ∧ c0 < 1 ∧
      (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
      (∀ i, 0 < p i) ∧ ∑ i, p i = 1 ∧
      (∀ i, w i + (q : ℝ) * c0 * ∑ j ∈ G.outNbrs i, w j = 1) ∧
      (∀ j, p j + (q : ℝ) * c0 * ∑ i ∈ G.inNbrs j, p i = 1) ∧
      ((1 : Matrix (Fin r) (Fin r) ℝ) + ((q : ℝ) * c0) • G.adjMat).det ≠ 0 := by
  have hr_pos : 0 < r := hF.pos
  have hstrong : DATGStrong G := minimalBinaryFailure_strong hF
  have hG_ne_out : ∀ i : Fin r, (G.outNbrs i).Nonempty := by
    intro i
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hF.bad
    intro w hw
    refine ⟨i, ?_⟩
    rw [hempty, Finset.sum_empty, mul_zero, add_zero]
    exact Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ i)
  have hr_gt : q < r := by
    by_contra hle; push Not at hle
    choose g hg using hG_ne_out
    have hg_adj : ∀ u, G.adj u (g u) = true := fun u => (Finset.mem_filter.mp (hg u)).2
    have hwalk_it : ∀ (k : ℕ) (u : Fin r), G.hasWalk k u (g^[k] u) := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro u; refine hasWalk_snoc' (ih u) ?_
        rw [Function.iterate_succ_apply']; exact hg_adj _
    let u0 : Fin r := ⟨0, hr_pos⟩
    have hnotinj : ¬Function.Injective (fun k : Fin (r + 1) => g^[k.val] u0) := by
      intro hinj; have := Fintype.card_le_of_injective _ hinj; simp at this
    simp only [Function.Injective, not_forall] at hnotinj
    obtain ⟨i, j, hij, hne⟩ := hnotinj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have hw := hwalk_it (j.val - i.val) (g^[i.val] u0)
      rw [← Function.iterate_add_apply, show j.val - i.val + i.val = j.val by omega, ← hij] at hw
      exact hF.free ⟨j.val - i.val, by omega, by omega, g^[i.val] u0, hw⟩
    · have hw := hwalk_it (i.val - j.val) (g^[j.val] u0)
      rw [← Function.iterate_add_apply, show i.val - j.val + j.val = i.val by omega, hij] at hw
      exact hF.free ⟨i.val - j.val, by omega, by omega, g^[j.val] u0, hw⟩
  have hG_ne_in : ∀ j : Fin r, (G.inNbrs j).Nonempty := by
    intro j
    let i : Fin r := ⟨(j.val + 1) % r, Nat.mod_lt _ hr_pos⟩
    have hij : i ≠ j := by
      intro h; have := congrArg Fin.val h; dsimp [i] at this
      by_cases hj : j.val + 1 < r
      · rw [Nat.mod_eq_of_lt hj] at this; omega
      · rw [show j.val + 1 = r by omega, Nat.mod_self] at this; omega
    obtain ⟨k, hwk⟩ := hstrong i j
    cases k with
    | zero => exact absurd hwk hij
    | succ k' =>
      have hlast : ∀ (t : ℕ) (a b : Fin r), G.hasWalk (t + 1) a b → ∃ u, G.adj u b = true := by
        intro t; induction t with
        | zero => intro a b ⟨z, haz, hzb⟩; exact ⟨a, by rwa [show z = b from hzb] at haz⟩
        | succ t ih => intro a b ⟨z, _, hzb⟩; exact ih z b hzb
      obtain ⟨u, huj⟩ := hlast k' i j hwk
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huj⟩⟩
  let K : ℝ → Matrix (Fin r) (Fin r) ℝ := fun c =>
    (1 : Matrix (Fin r) (Fin r) ℝ) + ((q : ℝ) * c) • G.adjMat
  have hK_mulVec : ∀ (c : ℝ) (v : Fin r → ℝ) (i : Fin r),
      (K c).mulVec v i = v i + (q : ℝ) * c * ∑ j ∈ G.outNbrs i, v j := by
    intro c v i
    exact allQ_op_mulVec_apply ((q : ℝ) * c) G v i
  have hKT_mulVec : ∀ (c : ℝ) (v : Fin r → ℝ) (j : Fin r),
      (K c)ᵀ.mulVec v j = v j + (q : ℝ) * c * ∑ i ∈ G.inNbrs j, v i := by
    intro c v j
    dsimp [K, Matrix.mulVec, dotProduct]
    simp only [Matrix.one_apply, add_mul, Finset.sum_add_distrib]
    have h1 : ∑ i : Fin r, (if i = j then (1 : ℝ) else 0) * v i = v j := by simp
    have h2 : ∑ i : Fin r, (q : ℝ) * c * G.adjMat i j * v i = (q : ℝ) * c * ∑ i ∈ G.inNbrs j, v i := by
      rw [Finset.mul_sum]
      simp only [OrientedDigraph.inNbrs, Finset.sum_filter, OrientedDigraph.adjMat, Matrix.of_apply]
      exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    rw [h1, h2]
  -- Simplex compactness
  let Δ : Set (Fin r → ℝ) := {u | (∀ i, 0 ≤ u i) ∧ ∑ i, u i = 1}
  have hΔ_ne : Δ.Nonempty := ⟨fun _ => 1 / (r : ℝ), fun _ => by positivity, by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
    field_simp [hrR]⟩
  have hΔ_comp : IsCompact Δ := by
    have hcl : IsClosed Δ := by
      have heq : Δ = (⋂ i : Fin r, {u : Fin r → ℝ | 0 ≤ u i}) ∩ {u | ∑ i, u i = 1} := by
        ext u; simp [Δ]
      rw [heq]
      exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
    have hbd : Bornology.IsBounded Δ := by
      rw [Metric.isBounded_iff_subset_closedBall (0 : Fin r → ℝ)]
      refine ⟨1, fun u hu => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i; rw [Real.norm_of_nonneg (hu.1 i)]
      calc u i ≤ ∑ j, u j := Finset.single_le_sum (fun j _ => hu.1 j) (Finset.mem_univ i)
        _ = 1 := hu.2
    exact Metric.isCompact_of_isClosed_isBounded hcl hbd
  have hneU : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr_pos⟩, Finset.mem_univ _⟩
  let valAt : ℝ → (Fin r → ℝ) → ℝ := fun c u => Finset.univ.inf' hneU fun i => (K c).mulVec u i
  have hval_att : ∀ c : ℝ, ∃ u ∈ Δ, IsMaxOn (valAt c) Δ u := fun c => by
    have hcont : Continuous (valAt c) := continuous_finset_inf' hneU fun i _ => by
      have : (fun u : Fin r → ℝ => (K c).mulVec u i) = fun u => u i + (q : ℝ) * c * ∑ j ∈ G.outNbrs i, u j :=
        funext fun u => hK_mulVec c u i
      rw [this]
      exact (continuous_apply i).add (continuous_const.mul (continuous_finsetSum _ fun j _ => continuous_apply j))
    exact hΔ_comp.exists_isMaxOn hΔ_ne hcont.continuousOn
  choose optW hoptW_mem hoptW_max using hval_att
  let V : ℝ → ℝ := fun c => valAt c (optW c)
  have hV_lip : ∀ c1 c2 : ℝ, |V c1 - V c2| ≤ (q : ℝ) * |c1 - c2| := by
    have hdiff : ∀ c1 c2 : ℝ, V c1 - V c2 ≤ (q : ℝ) * |c1 - c2| := by
      intro c1 c2
      have h1 : valAt c2 (optW c1) ≤ V c2 := hoptW_max c2 (hoptW_mem c1)
      have h2 : valAt c1 (optW c1) - valAt c2 (optW c1) ≤ (q : ℝ) * |c1 - c2| := by
        obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_inf' hneU (fun i => (K c2).mulVec (optW c1) i)
        have hle1 : valAt c1 (optW c1) ≤ (K c1).mulVec (optW c1) i0 := Finset.inf'_le _ (Finset.mem_univ i0)
        rw [hK_mulVec c1] at hle1
        rw [hK_mulVec c2] at hi0
        have hsum_le : ∑ j ∈ G.outNbrs i0, optW c1 j ≤ 1 := by
          calc ∑ j ∈ G.outNbrs i0, optW c1 j ≤ ∑ j : Fin r, optW c1 j :=
                Finset.sum_le_univ_sum_of_nonneg (hoptW_mem c1).1
            _ = 1 := (hoptW_mem c1).2
        have hsum_nn : 0 ≤ ∑ j ∈ G.outNbrs i0, optW c1 j := Finset.sum_nonneg fun j _ => (hoptW_mem c1).1 j
        have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
        have hcd : c1 - c2 ≤ |c1 - c2| := le_abs_self _
        have hprod : (q : ℝ) * (c1 - c2) * ∑ j ∈ G.outNbrs i0, optW c1 j ≤ (q : ℝ) * |c1 - c2| := by
          calc (q : ℝ) * (c1 - c2) * ∑ j ∈ G.outNbrs i0, optW c1 j
              ≤ (q : ℝ) * |c1 - c2| * ∑ j ∈ G.outNbrs i0, optW c1 j :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcd hq_nn) hsum_nn
            _ ≤ (q : ℝ) * |c1 - c2| * 1 :=
                mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hq_nn (abs_nonneg _))
            _ = (q : ℝ) * |c1 - c2| := mul_one _
        linarith [hle1, hi0, hprod]
      linarith
    intro c1 c2
    rw [abs_le]
    exact ⟨by have := hdiff c2 c1; rw [abs_sub_comm] at this; linarith, hdiff c1 c2⟩
  have hV_cont : Continuous V := by
    rw [Metric.continuous_iff]
    intro c ε hε
    refine ⟨ε / ((q : ℝ) + 1), div_pos hε (by exact_mod_cast (by omega : 0 < q + 1)), fun x hx => ?_⟩
    rw [Real.dist_eq] at hx ⊢
    calc |V x - V c| ≤ (q : ℝ) * |x - c| := hV_lip x c
      _ < (q : ℝ) * (ε / ((q : ℝ) + 1)) := mul_lt_mul_of_pos_left hx (by exact_mod_cast (by omega : 0 < q))
      _ < ε := by
        have hq1 : (0 : ℝ) < (q : ℝ) + 1 := by exact_mod_cast (by omega : 0 < q + 1)
        rw [mul_div_assoc', div_lt_iff₀ hq1]; linarith
  have hV0_lt : V 0 < 1 := by
    have hsum : ∑ i : Fin r, (K 0).mulVec (optW 0) i = 1 := by
      simp_rw [hK_mulVec 0, mul_zero, zero_mul, add_zero]; exact (hoptW_mem 0).2
    have hle : (r : ℝ) * V 0 ≤ 1 := by
      calc (r : ℝ) * V 0 = ∑ _i : Fin r, V 0 := by simp
        _ ≤ ∑ i : Fin r, (K 0).mulVec (optW 0) i :=
            Finset.sum_le_sum fun i _ => Finset.inf'_le _ (Finset.mem_univ i)
        _ = 1 := hsum
    have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 3 ≤ r)
    nlinarith
  have hV1_gt : 1 < V 1 := by
    obtain ⟨w, hw_pos, hw_eq, hw_sum⟩ := minimalBinaryFailure_equalizer hF
    have hsum_pos : 0 < ∑ i, w i := Finset.sum_pos (fun i _ => hw_pos i) hneU
    let u : Fin r → ℝ := fun i => w i / ∑ j, w j
    have hu_mem : u ∈ Δ := ⟨fun i => div_nonneg (hw_pos i).le hsum_pos.le,
      by rw [← Finset.sum_div, div_self hsum_pos.ne']⟩
    have hval_u : 1 < valAt 1 u := by
      rw [Finset.lt_inf'_iff]
      intro i _
      rw [hK_mulVec 1]
      have h1 : u i + (q : ℝ) * 1 * ∑ j ∈ G.outNbrs i, u j = 1 / ∑ j, w j := by
        dsimp [u]; rw [mul_one, ← Finset.sum_div, ← mul_div_assoc, ← add_div, hw_eq i]
      rw [h1, one_lt_div hsum_pos]; exact hw_sum
    exact lt_of_lt_of_le hval_u (hoptW_max 1 hu_mem)
  let S_cross : Set ℝ := {c ∈ Set.Icc (0 : ℝ) 1 | 1 ≤ V c}
  have hS_ne : S_cross.Nonempty := ⟨1, ⟨⟨zero_le_one, le_rfl⟩, hV1_gt.le⟩⟩
  have hS_bdd : BddBelow S_cross := ⟨0, fun _ hc => hc.1.1⟩
  let c0 := sInf S_cross
  have hc0_mem : c0 ∈ S_cross := by
    have hcl : IsClosed S_cross := isClosed_Icc.inter (isClosed_le continuous_const hV_cont)
    exact hcl.csInf_mem hS_ne hS_bdd
  have hc0_pos : 0 < c0 := by
    rcases eq_or_lt_of_le hc0_mem.1.1 with h0 | hpos
    · exfalso; rw [← h0] at hc0_mem; linarith [hc0_mem.2, hV0_lt]
    · exact hpos
  have hc0_lt1 : c0 < 1 := by
    have hmem : (1 : ℝ) ∈ Set.Icc (V 0) (V 1) := ⟨hV0_lt.le, hV1_gt.le⟩
    obtain ⟨c', hc'I, hc'eq⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hV_cont.continuousOn hmem
    have hc'lt1 : c' < 1 := lt_of_le_of_ne hc'I.2 (fun h => by rw [h] at hc'eq; linarith)
    exact lt_of_le_of_lt (csInf_le hS_bdd ⟨hc'I, hc'eq.ge⟩) hc'lt1
  have hVc0_eq : V c0 = 1 := by
    refine le_antisymm ?_ hc0_mem.2
    by_contra hgt; push Not at hgt
    have hmem : (1 : ℝ) ∈ Set.Icc (V 0) (V c0) := ⟨hV0_lt.le, hgt.le⟩
    obtain ⟨c', hc'I, hc'eq⟩ := intermediate_value_Icc hc0_pos.le hV_cont.continuousOn hmem
    have hc'lt : c' < c0 := lt_of_le_of_ne hc'I.2 (fun h => by rw [h] at hc'eq; linarith)
    have hge := csInf_le hS_bdd ⟨⟨hc'I.1, hc'I.2.trans hc0_mem.1.2⟩, hc'eq.ge⟩
    linarith
  have hfull_supp : ∀ {H : OrientedDigraph r}, MinimalBinaryFailure q H →
      ∀ {c : ℝ}, 0 < c → c < 1 → ∀ u : Fin r → ℝ, (∀ i, 0 ≤ u i) → ∑ i, u i = 1 →
      (∀ i, 1 ≤ u i + (q : ℝ) * c * ∑ j ∈ H.outNbrs i, u j) → ∀ i, 0 < u i := by
    intro H hHF c hc0 hc1 u hu_nn hu_sum hu_ge
    let supp : Finset (Fin r) := Finset.univ.filter fun i => 0 < u i
    have hsupp_ne : supp.Nonempty := by
      obtain ⟨i0, hi0⟩ : ∃ i0, 0 < u i0 := by
        by_contra h0; push Not at h0
        have := Finset.sum_nonpos (s := Finset.univ) fun i _ => h0 i; linarith
      exact ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩⟩
    have hsupp_gt1 : 2 ≤ supp.card := by
      by_contra hlt
      have hcard1 : supp.card = 1 := by have := Finset.card_pos.mpr hsupp_ne; omega
      obtain ⟨i0, hseq⟩ := Finset.card_eq_one.mp hcard1
      have hu_zero : ∀ j ≠ i0, u j = 0 := fun j hj => by
        by_contra hnz
        have hpos : 0 < u j := lt_of_le_of_ne (hu_nn j) (Ne.symm hnz)
        have : j ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
        rw [hseq, Finset.mem_singleton] at this; exact hj this
      have hHstr := minimalBinaryFailure_strong hHF
      let j1 : Fin r := ⟨(i0.val + 1) % r, Nat.mod_lt _ hHF.pos⟩
      have hj1_ne : i0 ≠ j1 := by
        intro h; have := congrArg Fin.val h; dsimp [j1] at this
        by_cases hi : i0.val + 1 < r
        · rw [Nat.mod_eq_of_lt hi] at this; omega
        · rw [show i0.val + 1 = r by omega, Nat.mod_self] at this; omega
      obtain ⟨k, hwk⟩ := hHstr i0 j1
      cases k with
      | zero => exact absurd hwk hj1_ne
      | succ _ =>
        obtain ⟨z, hiz, _⟩ := hwk
        have hzi_ne : z ≠ i0 := fun h => by subst h; rw [H.irrefl] at hiz; cases hiz
        have hzi_f : H.adj z i0 = false := H.antisymm i0 z hiz
        have hsum_z : ∑ y ∈ H.outNbrs z, u y = 0 := by
          refine Finset.sum_eq_zero fun y hy => ?_
          apply hu_zero y
          intro hyi; subst hyi; have := (Finset.mem_filter.mp hy).2; rw [hzi_f] at this; cases this
        have hgz := hu_ge z
        rw [hu_zero z hzi_ne, hsum_z] at hgz
        linarith
    by_contra hnotall; push Not at hnotall
    obtain ⟨i_bad, hi_bad⟩ := hnotall
    have hlt_card : supp.card < r := by
      have : supp ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq => by
        have : i_bad ∈ supp := by rw [heq]; exact Finset.mem_univ i_bad
        linarith [(Finset.mem_filter.mp this).2]⟩
      simpa using Finset.card_lt_card this
    let eS : Fin supp.card ≃ {x // x ∈ supp} := (Fintype.equivFinOfCardEq (by simp)).symm
    let Hsub := binaryInduce H (fun a => (eS a).1)
    have hW := hHF.smaller supp.card (by omega) hlt_card Hsub (binaryInduce_qfree hHF.free _)
    let uS : Fin supp.card → ℝ := fun a => u (eS a).1
    have huS_sum : ∑ a : Fin supp.card, uS a = 1 := by
      have h1 : ∑ a : Fin supp.card, uS a = ∑ x ∈ supp, u x := by
        refine Finset.sum_bij (fun a _ => (eS a).1) (fun a _ => (eS a).2)
          (fun a1 _ a2 _ h => eS.injective (Subtype.ext h))
          (fun x hx => ⟨eS.symm ⟨x, hx⟩, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)
      rw [h1, ← hu_sum]
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
      have : ¬0 < u x := fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      linarith [hu_nn x]
    obtain ⟨a0, ha0⟩ := hW uS (fun a => hu_nn (eS a).1)
    rw [huS_sum] at ha0
    have hout_eq : ∑ b ∈ Hsub.outNbrs a0, uS b = ∑ j ∈ H.outNbrs (eS a0).1, u j := by
      have h1 : ∑ b ∈ Hsub.outNbrs a0, uS b = ∑ j ∈ H.outNbrs (eS a0).1 ∩ supp, u j := by
        refine Finset.sum_bij (fun b _ => (eS b).1) ?_
          (fun b1 _ b2 _ h => eS.injective (Subtype.ext h)) ?_ (fun _ _ => rfl)
        · intro b hb
          exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩, (eS b).2⟩
        · intro j hj
          obtain ⟨hj1, hj2⟩ := Finset.mem_inter.mp hj
          refine ⟨eS.symm ⟨j, hj2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
          dsimp [Hsub, binaryInduce]; simp [(Finset.mem_filter.mp hj1).2]
      rw [h1]
      refine Finset.sum_subset Finset.inter_subset_left fun j hj hjnot => ?_
      have : j ∉ supp := fun h => hjnot (Finset.mem_inter.mpr ⟨hj, h⟩)
      have : ¬0 < u j := fun h => this (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      linarith [hu_nn j]
    have hu_lt1 : u (eS a0).1 < 1 := by
      obtain ⟨x1, hx1, x2, hx2, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < supp.card)
      have hother : ∃ y ∈ supp, y ≠ (eS a0).1 := by
        by_cases h1 : x1 = (eS a0).1
        · exact ⟨x2, hx2, fun h => hne12 (h1.trans h.symm)⟩
        · exact ⟨x1, hx1, h1⟩
      obtain ⟨y, hy, hyne⟩ := hother
      have hle : u (eS a0).1 + u y ≤ ∑ x : Fin r, u x := by
        have := Finset.sum_le_sum_of_subset_of_nonneg (show ({(eS a0).1, y} : Finset (Fin r)) ⊆ Finset.univ from
          Finset.subset_univ _) (fun x _ _ => hu_nn x)
        rwa [Finset.sum_pair (Ne.symm hyne)] at this
      linarith [(Finset.mem_filter.mp hy).2, hu_sum]
    have hge_a0 := hu_ge (eS a0).1
    have hout_pos : 0 < ∑ j ∈ H.outNbrs (eS a0).1, u j := by
      by_contra hle; push Not at hle
      have h0 : ∑ j ∈ H.outNbrs (eS a0).1, u j = 0 :=
        le_antisymm hle (Finset.sum_nonneg fun j _ => hu_nn j)
      rw [h0, mul_zero, add_zero] at hge_a0; linarith
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    rw [hout_eq] at ha0
    dsimp [uS] at ha0
    nlinarith [ha0, hge_a0, hc1, hout_pos, hq_pos]
  have hstrict_pos : ∀ c : ℝ, c0 < c → c < 1 →
      ∃ (wc pc : Fin r → ℝ) (vc : ℝ),
        wc ∈ Δ ∧ pc ∈ Δ ∧ 1 < vc ∧
        (∀ i, (K c).mulVec wc i = vc) ∧ (∀ j, (K c)ᵀ.mulVec pc j = vc) := by
    intro c hc_gt hc_lt1
    have hw0_pos : ∀ i, 0 < optW c0 i := hfull_supp hF hc0_pos hc0_lt1 (optW c0) (hoptW_mem c0).1
      (hoptW_mem c0).2 (fun i => by rw [← hK_mulVec]; exact hVc0_eq ▸ Finset.inf'_le _ (Finset.mem_univ i))
    have hN_strict : ∀ i : Fin r, 0 < ((K c - Matrix.of (fun _ _ => (1 : ℝ))).mulVec (optW c0)) i := by
      intro i
      have heval : ((K c - Matrix.of (fun _ _ => (1 : ℝ))).mulVec (optW c0)) i =
          (K c).mulVec (optW c0) i - 1 := by
        rw [Matrix.sub_mulVec, Pi.sub_apply]; congr 1
        simp [Matrix.mulVec, dotProduct, (hoptW_mem c0).2]
      rw [heval, hK_mulVec c]
      have h1 : 1 ≤ optW c0 i + (q : ℝ) * c0 * ∑ j ∈ G.outNbrs i, optW c0 j := by
        rw [← hK_mulVec c0]; exact hVc0_eq ▸ Finset.inf'_le _ (Finset.mem_univ i)
      obtain ⟨j0, hj0⟩ := hG_ne_out i
      have hout_pos : 0 < ∑ j ∈ G.outNbrs i, optW c0 j :=
        lt_of_lt_of_le (hw0_pos j0) (Finset.single_le_sum (fun j _ => (hw0_pos j).le) hj0)
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
      have hdiff : 0 < (q : ℝ) * (c - c0) * ∑ j ∈ G.outNbrs i, optW c0 j :=
        mul_pos (mul_pos hq_pos (sub_pos.mpr hc_gt)) hout_pos
      linarith
    let N := K c - Matrix.of (fun _ _ => (1 : ℝ))
    have hN_cone : ∀ z : Fin r → ℝ, (∀ i, 0 ≤ N.mulVec z i) → ∀ i, 0 ≤ z i := by
      intro z hz
      by_contra hneg; push Not at hneg
      let negSet : Finset (Fin r) := Finset.univ.filter fun i => z i < 0
      have hneg_ne : negSet.Nonempty := by
        obtain ⟨i0, hi0⟩ := hneg; exact ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩⟩
      let t := negSet.inf' hneg_ne (fun i => -(optW c0 i) / z i)
      obtain ⟨i_min, hi_min_mem, hi_min_eq⟩ := Finset.exists_mem_eq_inf' hneg_ne (fun i => -(optW c0 i) / z i)
      have hzi_neg : z i_min < 0 := (Finset.mem_filter.mp hi_min_mem).2
      have ht_pos : 0 < t := by
        dsimp [t]; rw [hi_min_eq]; exact div_pos_of_neg_of_neg (neg_lt_zero.mpr (hw0_pos i_min)) hzi_neg
      let u := optW c0 + t • z
      have hu_nn : ∀ i, 0 ≤ u i := by
        intro i; dsimp [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hzi : z i < 0
        · have hle : t ≤ -(optW c0 i) / z i :=
            Finset.inf'_le (f := fun j => -(optW c0 j) / z j) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hzi⟩)
          have hmul := mul_le_mul_of_nonpos_right hle hzi.le
          rw [div_mul_cancel₀ _ hzi.ne] at hmul; linarith
        · push Not at hzi; linarith [hw0_pos i, mul_nonneg ht_pos.le hzi]
      have hu_zero : u i_min = 0 := by
        dsimp [u, t, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hi_min_eq, div_mul_cancel₀ _ hzi_neg.ne]; ring
      have hNu_pos : ∀ i, 0 < N.mulVec u i := fun i => by
        dsimp [u]; rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith [hN_strict i, mul_nonneg ht_pos.le (hz i)]
      have hu_sum_pos : 0 < ∑ i, u i := by
        by_contra hle; push Not at hle
        have hu0 : u = 0 := funext fun i => by
          show u i = 0
          have := Finset.single_le_sum (fun j _ => hu_nn j) (Finset.mem_univ i)
          linarith [hu_nn i]
        have := hNu_pos ⟨0, hr_pos⟩
        rw [hu0, Matrix.mulVec_zero] at this; exact lt_irrefl _ this
      let uN : Fin r → ℝ := fun i => u i / ∑ j, u j
      have huN_ge : ∀ i, 1 ≤ uN i + (q : ℝ) * c * ∑ j ∈ G.outNbrs i, uN j := by
        intro i
        have hpos := hNu_pos i
        dsimp [N] at hpos
        rw [Matrix.sub_mulVec, Pi.sub_apply, hK_mulVec c] at hpos
        have hJ : (Matrix.of (fun _ _ => (1 : ℝ))).mulVec u i = ∑ j, u j := by simp [Matrix.mulVec, dotProduct]
        rw [hJ] at hpos
        have hrw : uN i + (q : ℝ) * c * ∑ j ∈ G.outNbrs i, uN j =
            (u i + (q : ℝ) * c * ∑ j ∈ G.outNbrs i, u j) / ∑ j, u j := by
          dsimp [uN]; rw [← Finset.sum_div, ← mul_div_assoc, ← add_div]
        rw [hrw, one_le_div hu_sum_pos]; linarith
      have huN_pos := hfull_supp hF (lt_trans hc0_pos hc_gt) hc_lt1 uN
        (fun i => div_nonneg (hu_nn i) hu_sum_pos.le) (by rw [← Finset.sum_div, div_self hu_sum_pos.ne']) huN_ge i_min
      dsimp [uN] at huN_pos; rw [hu_zero, zero_div] at huN_pos; exact lt_irrefl _ huN_pos
    have hN_det : N.det ≠ 0 := by
      intro h0
      obtain ⟨z, hz_ne, hz_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
      have hz_nn : ∀ i, 0 ≤ z i := hN_cone z (fun i => by rw [hz_ker]; exact le_rfl)
      have hz_np : ∀ i, 0 ≤ -z i := hN_cone (-z) (fun i => by rw [Matrix.mulVec_neg, hz_ker]; simp)
      exact hz_ne (funext fun i => by show z i = 0; linarith [hz_nn i, hz_np i])
    let Tmat := N⁻¹
    have hT_nn : ∀ i j, 0 ≤ Tmat i j := fun i j => by
      have hcol : N.mulVec (fun k => Tmat k j) = fun k => if k = j then 1 else 0 := by
        have hmul := Matrix.mul_nonsing_inv N (isUnit_iff_ne_zero.mpr hN_det)
        funext k
        have := congrFun (congrFun hmul k) j
        simpa [Tmat, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply] using this
      exact hN_cone (fun k => Tmat k j) (fun k => by rw [hcol]; dsimp only; split_ifs <;> norm_num) i
    let X : Fin r → ℝ := Tmat.mulVec (fun _ => 1)
    let Y : Fin r → ℝ := Tmatᵀ.mulVec (fun _ => 1)
    have hX_nn : ∀ i, 0 ≤ X i := fun i => by
      dsimp [X, Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hT_nn i j) zero_le_one
    have hY_nn : ∀ j, 0 ≤ Y j := fun j => by
      dsimp [Y, Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (hT_nn i j) zero_le_one
    have hNX : N.mulVec X = fun _ => 1 := by
      dsimp [X, Tmat]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv N (isUnit_iff_ne_zero.mpr hN_det), Matrix.one_mulVec]
    have hNY : Nᵀ.mulVec Y = fun _ => 1 := by
      dsimp [Y, Tmat]
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
        Matrix.nonsing_inv_mul N (isUnit_iff_ne_zero.mpr hN_det), Matrix.transpose_one, Matrix.one_mulVec]
    have hX_sum_pos : 0 < ∑ i, X i := by
      by_contra hle; push Not at hle
      have hX0 : X = 0 := funext fun i => by
        show X i = 0
        have := Finset.single_le_sum (fun j _ => hX_nn j) (Finset.mem_univ i)
        linarith [hX_nn i]
      have := congrFun hNX ⟨0, hr_pos⟩
      rw [hX0, Matrix.mulVec_zero] at this; norm_num at this
    have hXY_sum : ∑ i, X i = ∑ j, Y j := by
      dsimp [X, Y, Matrix.mulVec, dotProduct]
      simp only [mul_one]
      exact Finset.sum_comm
    let L := ∑ i, X i
    refine ⟨fun i => X i / L, fun j => Y j / L, 1 + 1 / L,
      ⟨fun i => div_nonneg (hX_nn i) hX_sum_pos.le, by rw [← Finset.sum_div, div_self hX_sum_pos.ne']⟩,
      ⟨fun j => div_nonneg (hY_nn j) hX_sum_pos.le, by rw [← Finset.sum_div, ← hXY_sum, div_self hX_sum_pos.ne']⟩,
      by linarith [div_pos one_pos hX_sum_pos], ?_, ?_⟩
    · intro i
      have hi := congrFun hNX i
      dsimp [N] at hi
      rw [Matrix.sub_mulVec, Pi.sub_apply] at hi
      have hJ : (Matrix.of (fun _ _ => (1 : ℝ))).mulVec X i = L := by simp [Matrix.mulVec, dotProduct, L]
      rw [hJ] at hi
      have hrw : (K c).mulVec (fun j => X j / L) i = (K c).mulVec X i / L := by
        rw [hK_mulVec c, hK_mulVec c, ← Finset.sum_div, ← mul_div_assoc, ← add_div]
      rw [hrw]
      have hLne : L ≠ 0 := hX_sum_pos.ne'
      field_simp [hLne]; linarith
    · intro j
      have hj := congrFun hNY j
      dsimp [N] at hj
      rw [Matrix.transpose_sub, Matrix.sub_mulVec, Pi.sub_apply] at hj
      have hJ : (Matrix.of (fun _ _ => (1 : ℝ)))ᵀ.mulVec Y j = L := by
        simp [Matrix.mulVec, dotProduct, L, hXY_sum]
      rw [hJ] at hj
      have hrw : (K c)ᵀ.mulVec (fun i => Y i / L) j = (K c)ᵀ.mulVec Y j / L := by
        rw [hKT_mulVec c, hKT_mulVec c, ← Finset.sum_div, ← mul_div_assoc, ← add_div]
      rw [hrw]
      have hLne : L ≠ 0 := hX_sum_pos.ne'
      field_simp [hLne]; linarith
  let cSeq : ℕ → ℝ := fun m => c0 + (1 - c0) / ((m : ℝ) + 2)
  have hcSeq_bd : ∀ m : ℕ, c0 < cSeq m ∧ cSeq m < 1 := fun m => by
    dsimp [cSeq]
    have hm2 : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hpos : 0 < (1 - c0) / ((m : ℝ) + 2) := div_pos (by linarith) (by linarith)
    have hlt : (1 - c0) / ((m : ℝ) + 2) < 1 - c0 := by
      rw [div_lt_iff₀ (by linarith)]; nlinarith
    exact ⟨by linarith, by linarith⟩
  choose wSeq pSeq vSeq hwSeq hpSeq hvSeq hKwSeq hKpSeq using fun m =>
    hstrict_pos (cSeq m) (hcSeq_bd m).1 (hcSeq_bd m).2
  have hcomp_prod : IsCompact (Δ ×ˢ Δ) := hΔ_comp.prod hΔ_comp
  obtain ⟨⟨w, p⟩, ⟨hw_mem, hp_mem⟩, φ, hφ_mono, hφ_lim⟩ :=
    hcomp_prod.tendsto_subseq (x := fun m => (wSeq m, pSeq m)) (fun m => ⟨hwSeq m, hpSeq m⟩)
  have hc_lim : Filter.Tendsto (fun m => cSeq (φ m)) Filter.atTop (nhds c0) := by
    have h1 : Filter.Tendsto (fun m : ℕ => c0 + (1 - c0) / ((m : ℝ) + 2)) Filter.atTop (nhds (c0 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
        (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds))
    rw [add_zero] at h1
    exact h1.comp hφ_mono.tendsto_atTop
  have hw_lim : Filter.Tendsto (fun m => wSeq (φ m)) Filter.atTop (nhds w) :=
    (continuous_fst.tendsto _).comp hφ_lim
  have hp_lim : Filter.Tendsto (fun m => pSeq (φ m)) Filter.atTop (nhds p) :=
    (continuous_snd.tendsto _).comp hφ_lim
  have hv_eq_V : ∀ m : ℕ, vSeq m = V (cSeq m) := by
    intro m
    refine le_antisymm ?_ ?_
    · have h1 : valAt (cSeq m) (wSeq m) = vSeq m := by dsimp [valAt]; simp [hKwSeq m]
      exact h1 ▸ hoptW_max (cSeq m) (hwSeq m)
    · have hpair : ∑ i : Fin r, pSeq m i * (K (cSeq m)).mulVec (optW (cSeq m)) i =
          ∑ j : Fin r, (K (cSeq m))ᵀ.mulVec (pSeq m) j * optW (cSeq m) j := by
        simp_rw [hK_mulVec, hKT_mulVec, mul_add, add_mul, Finset.sum_add_distrib]
        congr 1
        simp_rw [← mul_assoc, Finset.mul_sum, Finset.sum_mul, OrientedDigraph.outNbrs,
          OrientedDigraph.inNbrs, Finset.sum_filter]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
      have hlo : V (cSeq m) ≤ ∑ i : Fin r, pSeq m i * (K (cSeq m)).mulVec (optW (cSeq m)) i := by
        calc V (cSeq m) = ∑ i : Fin r, pSeq m i * V (cSeq m) := by rw [← Finset.sum_mul, (hpSeq m).2, one_mul]
          _ ≤ _ := Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ i)) ((hpSeq m).1 i)
      have hhi : ∑ j : Fin r, (K (cSeq m))ᵀ.mulVec (pSeq m) j * optW (cSeq m) j = vSeq m := by
        simp_rw [hKpSeq m, ← Finset.mul_sum, (hoptW_mem (cSeq m)).2, mul_one]
      linarith
  have hv_lim : Filter.Tendsto (fun m => vSeq (φ m)) Filter.atTop (nhds 1) := by
    simp_rw [hv_eq_V, ← hVc0_eq]; exact (hV_cont.tendsto c0).comp hc_lim
  have hKw_eq : ∀ i : Fin r, w i + (q : ℝ) * c0 * ∑ j ∈ G.outNbrs i, w j = 1 := by
    intro i
    have hL : Filter.Tendsto (fun m => (K (cSeq (φ m))).mulVec (wSeq (φ m)) i) Filter.atTop
        (nhds (w i + (q : ℝ) * c0 * ∑ j ∈ G.outNbrs i, w j)) := by
      simp_rw [hK_mulVec]
      exact ((continuous_apply i).tendsto _ |>.comp hw_lim).add
        ((tendsto_const_nhds.mul hc_lim).mul
          (tendsto_finsetSum _ fun j _ => (continuous_apply j).tendsto _ |>.comp hw_lim))
    have hR : Filter.Tendsto (fun m => (K (cSeq (φ m))).mulVec (wSeq (φ m)) i) Filter.atTop (nhds 1) := by
      simp_rw [hKwSeq]; exact hv_lim
    exact tendsto_nhds_unique hL hR
  have hKp_eq : ∀ j : Fin r, p j + (q : ℝ) * c0 * ∑ i ∈ G.inNbrs j, p i = 1 := by
    intro j
    have hL : Filter.Tendsto (fun m => (K (cSeq (φ m)))ᵀ.mulVec (pSeq (φ m)) j) Filter.atTop
        (nhds (p j + (q : ℝ) * c0 * ∑ i ∈ G.inNbrs j, p i)) := by
      simp_rw [hKT_mulVec]
      exact ((continuous_apply j).tendsto _ |>.comp hp_lim).add
        ((tendsto_const_nhds.mul hc_lim).mul
          (tendsto_finsetSum _ fun i _ => (continuous_apply i).tendsto _ |>.comp hp_lim))
    have hR : Filter.Tendsto (fun m => (K (cSeq (φ m)))ᵀ.mulVec (pSeq (φ m)) j) Filter.atTop (nhds 1) := by
      simp_rw [hKpSeq]; exact hv_lim
    exact tendsto_nhds_unique hL hR
  have hw_pos : ∀ i, 0 < w i := hfull_supp hF hc0_pos hc0_lt1 w hw_mem.1 hw_mem.2 (fun i => (hKw_eq i).ge)
  have hp_pos : ∀ j, 0 < p j := hfull_supp (minimalBinaryFailure_reverse hF) hc0_pos hc0_lt1 p
    hp_mem.1 hp_mem.2 (fun j => (hKp_eq j).ge)
  have hdet : (K c0).det ≠ 0 := by
    intro h0
    obtain ⟨z, hz_ne, hz_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hz_sum0 : ∑ i, z i = 0 := by
      have hpair : ∑ i : Fin r, p i * (K c0).mulVec z i = ∑ j : Fin r, (K c0)ᵀ.mulVec p j * z j := by
        simp_rw [hK_mulVec, hKT_mulVec, mul_add, add_mul, Finset.sum_add_distrib]
        congr 1
        simp_rw [← mul_assoc, Finset.mul_sum, Finset.sum_mul, OrientedDigraph.outNbrs,
          OrientedDigraph.inNbrs, Finset.sum_filter]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
      have hL : ∑ i : Fin r, p i * (K c0).mulVec z i = 0 := by simp [hz_ker]
      have hR : ∑ j : Fin r, (K c0)ᵀ.mulVec p j * z j = ∑ j, z j := by
        refine Finset.sum_congr rfl fun j _ => ?_; rw [hKT_mulVec, hKp_eq j, one_mul]
      linarith
    have hneg : ∃ i, z i < 0 := by
      by_contra hall; push Not at hall
      have hz0 : z = 0 := funext fun i => by
        show z i = 0
        have := Finset.single_le_sum (fun j _ => hall j) (Finset.mem_univ i)
        linarith [hall i]
      exact hz_ne hz0
    let negSet : Finset (Fin r) := Finset.univ.filter fun i => z i < 0
    have hneg_ne : negSet.Nonempty := by
      obtain ⟨i0, hi0⟩ := hneg; exact ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩⟩
    let t := negSet.inf' hneg_ne (fun i => -w i / z i)
    obtain ⟨i_min, hi_min_mem, hi_min_eq⟩ := Finset.exists_mem_eq_inf' hneg_ne (fun i => -w i / z i)
    have hzi_neg : z i_min < 0 := (Finset.mem_filter.mp hi_min_mem).2
    have ht_pos : 0 < t := by
      dsimp [t]; rw [hi_min_eq]; exact div_pos_of_neg_of_neg (neg_lt_zero.mpr (hw_pos i_min)) hzi_neg
    let w' := w + t • z
    have hw'_nn : ∀ i, 0 ≤ w' i := fun i => by
      dsimp [w', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hzi : z i < 0
      · have hle : t ≤ -w i / z i :=
          Finset.inf'_le (f := fun j => -w j / z j) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hzi⟩)
        have hmul := mul_le_mul_of_nonpos_right hle hzi.le
        rw [div_mul_cancel₀ _ hzi.ne] at hmul; linarith
      · push Not at hzi; linarith [hw_pos i, mul_nonneg ht_pos.le hzi]
    have hw'_sum : ∑ i, w' i = 1 := by
      change ∑ i : Fin r, (w i + t * z i) = 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw_mem.2, hz_sum0, mul_zero, add_zero]
    have hw'_eq : ∀ i, 1 ≤ w' i + (q : ℝ) * c0 * ∑ j ∈ G.outNbrs i, w' j := fun i => by
      rw [← hK_mulVec c0]; dsimp [w']
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hz_ker, smul_zero, add_zero, hK_mulVec c0, hKw_eq i]
    have hpos_min := hfull_supp hF hc0_pos hc0_lt1 w' hw'_nn hw'_sum hw'_eq i_min
    have hw'_0 : w' i_min = 0 := by
      dsimp [w', t, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hi_min_eq, div_mul_cancel₀ _ hzi_neg.ne]; ring
    linarith
  exact ⟨c0, w, p, hc0_pos, hc0_lt1, hw_pos, hw_mem.2, hp_pos, hp_mem.2, hKw_eq, hKp_eq, hdet⟩

/-- Cyclic-interval partial-join design from `DATG 109 §4.1` (`Rounding with an interior margin`). -/
private abbrev roundedDesignVertex (r k : ℕ) (s : Fin r → ℕ) := Σ i : Fin r, Fin k × Fin (s i)

private def rdIdx {r k : ℕ} {s : Fin r → ℕ} (u : roundedDesignVertex r k s) : ℕ :=
  u.2.1.val * s u.1 + u.2.2.val

private lemma rdIdx_lt {r k : ℕ} {s : Fin r → ℕ} (u : roundedDesignVertex r k s) :
    rdIdx u < k * s u.1 := by
  dsimp [rdIdx]
  have h1 : (u.2.1.val + 1) * s u.1 ≤ k * s u.1 := Nat.mul_le_mul_right (s u.1) u.2.1.isLt
  have h2 : u.2.2.val < s u.1 := u.2.2.isLt
  nlinarith

private lemma rdIdx_inj {r k : ℕ} {s : Fin r → ℕ} (hs_pos : ∀ i, 1 ≤ s i)
    (u v : roundedDesignVertex r k s) (huv : u.1 = v.1) (hidx : rdIdx u = rdIdx v) : u = v := by
  rcases u with ⟨i, l1, t1⟩; rcases v with ⟨j, l2, t2⟩
  dsimp at huv; subst huv; dsimp [rdIdx] at hidx
  have hsi : 0 < s i := hs_pos i
  have hl : l1.val = l2.val := by
    have h1 : (l1.val * s i + t1.val) / s i = l1.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hsi, Nat.div_eq_of_lt t1.isLt, zero_add]
    have h2 : (l2.val * s i + t2.val) / s i = l2.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hsi, Nat.div_eq_of_lt t2.isLt, zero_add]
    rw [← h1, hidx, h2]
  have ht : t1.val = t2.val := by nlinarith
  exact Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext hl) (Fin.ext ht)))

private def rdMk {r k : ℕ} (s : Fin r → ℕ) (hs_pos : ∀ i, 1 ≤ s i)
    (i : Fin r) (a : ℕ) (ha : a < k * s i) : roundedDesignVertex r k s :=
  ⟨i, (⟨a / s i, (Nat.div_lt_iff_lt_mul (hs_pos i)).mpr ha⟩, ⟨a % s i, Nat.mod_lt a (hs_pos i)⟩)⟩

private lemma rdMk_fst {r k : ℕ} {s : Fin r → ℕ} (hs_pos : ∀ i, 1 ≤ s i)
    (i : Fin r) (a : ℕ) (ha : a < k * s i) : (rdMk s hs_pos i a ha).1 = i := rfl

private lemma rdIdx_mk {r k : ℕ} {s : Fin r → ℕ} (hs_pos : ∀ i, 1 ≤ s i)
    (i : Fin r) (a : ℕ) (ha : a < k * s i) : rdIdx (rdMk s hs_pos i a ha) = a := by
  dsimp [rdIdx, rdMk]; rw [mul_comm]; exact Nat.div_add_mod a (s i)

private def rdAdj {r : ℕ} (G : OrientedDigraph r) (s : Fin r → ℕ) (k : ℕ)
    (mMat : Fin r → Fin r → ℕ) (dCell : Fin r → ℕ)
    (u v : roundedDesignVertex r k s) : Bool :=
  if u.1 = v.1 then
    let len := k * s u.1
    let diff := (rdIdx v + len - rdIdx u) % len
    decide (1 ≤ diff ∧ diff ≤ dCell u.1)
  else if G.adj u.1 v.1 = true then
    decide ((v.2.1.val + k - u.2.1.val) % k < mMat u.1 v.1)
  else false

private lemma rdAdj_irrefl {r : ℕ} (G : OrientedDigraph r) (s : Fin r → ℕ) (k : ℕ)
    (mMat : Fin r → Fin r → ℕ) (dCell : Fin r → ℕ) (u : roundedDesignVertex r k s) :
    rdAdj G s k mMat dCell u u = false := by
  dsimp [rdAdj]; rw [ite_eq_left rfl]
  simp only [decide_eq_false_iff_not, not_and]
  intro h1
  have hlt := rdIdx_lt u
  rw [show rdIdx u + k * s u.1 - rdIdx u = k * s u.1 by omega, Nat.mod_self] at h1
  omega

private lemma rdAdj_antisymm {r q : ℕ} (hq : 2 ≤ q) (G : OrientedDigraph r) (s : Fin r → ℕ) (k : ℕ)
    (mMat : Fin r → Fin r → ℕ) (dCell : Fin r → ℕ)
    (hdCell_le : ∀ j, q * dCell j + 1 ≤ k * s j)
    (u v : roundedDesignVertex r k s) (huv : rdAdj G s k mMat dCell u v = true) :
    rdAdj G s k mMat dCell v u = false := by
  dsimp [rdAdj] at huv ⊢
  by_cases h : u.1 = v.1
  · rw [ite_eq_left h] at huv; rw [ite_eq_left h.symm]
    simp only [decide_eq_true_eq] at huv
    simp only [decide_eq_false_iff_not, not_and]
    intro h1 h2
    rw [← h] at h1 h2
    have hu := rdIdx_lt u; have hv := rdIdx_lt v; rw [← h] at hv
    have hne : rdIdx u ≠ rdIdx v := by
      intro heq; rw [heq, show rdIdx v + k * s u.1 - rdIdx v = k * s u.1 by omega, Nat.mod_self] at huv
      omega
    have hcomp : (rdIdx v + k * s u.1 - rdIdx u) % (k * s u.1) +
        (rdIdx u + k * s u.1 - rdIdx v) % (k * s u.1) = k * s u.1 := by
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · rw [show rdIdx v + k * s u.1 - rdIdx u = (rdIdx v - rdIdx u) + k * s u.1 by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      · rw [show rdIdx u + k * s u.1 - rdIdx v = (rdIdx u - rdIdx v) + k * s u.1 by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have h2d : 2 * dCell u.1 < k * s u.1 := by nlinarith [hdCell_le u.1, hq]
    omega
  · rw [ite_eq_right h] at huv; rw [ite_eq_right (Ne.symm h)]
    by_cases hG : G.adj u.1 v.1 = true
    · rw [G.antisymm u.1 v.1 hG]; rfl
    · rw [ite_eq_right hG] at huv; cases huv

private noncomputable abbrev rdEquiv (r k : ℕ) (s : Fin r → ℕ) :
    roundedDesignVertex r k s ≃ Fin (Fintype.card (roundedDesignVertex r k s)) :=
  Fintype.equivFin (roundedDesignVertex r k s)

private noncomputable def rdDigraph {r q : ℕ} (hq : 2 ≤ q) (G : OrientedDigraph r)
    (s : Fin r → ℕ) (k : ℕ) (mMat : Fin r → Fin r → ℕ) (dCell : Fin r → ℕ)
    (hdCell_le : ∀ j, q * dCell j + 1 ≤ k * s j) :
    OrientedDigraph (Fintype.card (roundedDesignVertex r k s)) :=
  { adj := fun x y => rdAdj G s k mMat dCell ((rdEquiv r k s).symm x) ((rdEquiv r k s).symm y)
    irrefl := fun x => rdAdj_irrefl G s k mMat dCell ((rdEquiv r k s).symm x)
    antisymm := fun x y h =>
      rdAdj_antisymm hq G s k mMat dCell hdCell_le ((rdEquiv r k s).symm x) ((rdEquiv r k s).symm y) h }

private lemma rdCellStep {r q : ℕ} (hq : 2 ≤ q) (G : OrientedDigraph r)
    (s : Fin r → ℕ) (hs_pos : ∀ i, 1 ≤ s i) (k : ℕ) (hk : 2 ≤ k)
    (mMat : Fin r → Fin r → ℕ) (dCell : Fin r → ℕ)
    (hdCell_ge2 : ∀ j, 2 ≤ dCell j) (hdCell_le : ∀ j, q * dCell j + 1 ≤ k * s j)
    (i : Fin r) (a : ℕ) (ha : a < k * s i) :
    (rdDigraph hq G s k mMat dCell hdCell_le).adj
      (rdEquiv r k s (rdMk s hs_pos i a ha))
      (rdEquiv r k s (rdMk s hs_pos i ((a + 1) % (k * s i)) (Nat.mod_lt _ (Nat.mul_pos (by omega) (hs_pos i))))) = true := by
  dsimp [rdDigraph]; simp only [Equiv.symm_apply_apply]
  dsimp only [rdAdj]; simp only [rdMk_fst, rdIdx_mk, ↓reduceIte, decide_eq_true_eq]
  have hlen : 2 < k * s i := by have := hdCell_ge2 i; have := hdCell_le i; nlinarith
  have hdiff : ((a + 1) % (k * s i) + k * s i - a) % (k * s i) = 1 := by
    by_cases hlt : a + 1 < k * s i
    · rw [Nat.mod_eq_of_lt hlt, show a + 1 + k * s i - a = 1 + k * s i by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [show a + 1 = k * s i by omega, Nat.mod_self, zero_add,
        show k * s i - a = 1 by omega, Nat.mod_eq_of_lt (by omega)]
  rw [hdiff]; exact ⟨le_rfl, by have := hdCell_ge2 i; omega⟩

private lemma roundedDesign_part1 {r q : ℕ} (hq : 2 ≤ q) (G : OrientedDigraph r)
    (hGfree : ¬G.hasDirectedCycleLe q) (hGstr : DATGStrong G) (hr2 : 2 ≤ r)
    (s : Fin r → ℕ) (hs_pos : ∀ i, 1 ≤ s i) (k : ℕ) (hk : 2 ≤ k)
    (mMat : Fin r → Fin r → ℕ) (dCell : Fin r → ℕ)
    (hm_pos : ∀ i j, G.adj i j = true → 1 ≤ mMat i j ∧ mMat i j < k)
    (hdCell_ge2 : ∀ j, 2 ≤ dCell j) (hdCell_le : ∀ j, q * dCell j + 1 ≤ k * s j) :
    let H := rdDigraph hq G s k mMat dCell hdCell_le
    DATGStrong H ∧ ¬H.hasDirectedCycleLe q ∧ HasSafeArc q H ∧ CommonSuccConnected H := by
  intro H
  let V := roundedDesignVertex r k s
  let N := Fintype.card V
  let eV : V ≃ Fin N := rdEquiv r k s
  let vIdx : V → ℕ := rdIdx
  let hvIdx_lt : ∀ u : V, vIdx u < k * s u.1 := rdIdx_lt
  let hvIdx_inj : ∀ u v : V, u.1 = v.1 → vIdx u = vIdx v → u = v := rdIdx_inj hs_pos
  let mkCellV : ∀ (i : Fin r) (a : ℕ), a < k * s i → V := rdMk s hs_pos
  let adjV : V → V → Bool := rdAdj G s k mMat dCell
  have hproj_qfree : ∀ (extra : V → V → Bool),
      (∀ u v : V, extra u v = true → u.1 ≠ v.1 ∧ G.adj u.1 v.1 = true) →
      ∀ (klen : ℕ), 1 ≤ klen → klen ≤ q → ∀ u : V,
        ¬HasWalkRel (fun a c => adjV a c = true ∨ extra a c = true) klen u u := by
    intro extra hextra klen hk1 hkq u hw
    have hsplit : ∀ (t : ℕ) (a c : V),
        HasWalkRel (fun x y => adjV x y = true ∨ extra x y = true) t a c →
        (∃ m : ℕ, 1 ≤ m ∧ m ≤ t ∧ G.hasWalk m a.1 c.1) ∨
        (a.1 = c.1 ∧ ∃ adv : ℕ, t ≤ adv ∧ adv ≤ t * dCell a.1 ∧
          vIdx c = (vIdx a + adv) % (k * s a.1)) := by
      intro t
      induction t with
      | zero =>
        intro a c h; subst h
        exact Or.inr ⟨rfl, 0, le_rfl, Nat.zero_le _, by rw [add_zero, Nat.mod_eq_of_lt (hvIdx_lt a)]⟩
      | succ t ih =>
        intro a c ⟨z, haz, hzc⟩
        by_cases hcell : a.1 = z.1
        · have hadj_az : adjV a z = true := haz.elim id (fun he => absurd hcell (hextra a z he).1)
          dsimp [adjV, rdAdj] at hadj_az; rw [ite_eq_left hcell, decide_eq_true_eq] at hadj_az
          have hva_lt : vIdx a < k * s a.1 := hvIdx_lt a
          have hvz_lt : vIdx z < k * s a.1 := by rw [hcell]; exact hvIdx_lt z
          have hvz_eq : vIdx z = (vIdx a + (vIdx z + k * s a.1 - vIdx a) % (k * s a.1)) % (k * s a.1) := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              show vIdx a + (vIdx z + k * s a.1 - vIdx a) = vIdx z + k * s a.1 by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hvz_lt]
          rcases ih z c hzc with ⟨m, hm1, hmt, hwm⟩ | ⟨hzc_cell, adv, hadv1, hadv2, hvc_eq⟩
          · exact Or.inl ⟨m, hm1, by omega, hcell ▸ hwm⟩
          · right
            refine ⟨hcell.trans hzc_cell, (vIdx z + k * s a.1 - vIdx a) % (k * s a.1) + adv,
              by have := hadj_az.1; dsimp [vIdx]; omega, ?_, ?_⟩
            · rw [Nat.succ_mul]; have := hadj_az.2; rw [← hcell] at hadv2; dsimp [vIdx]; omega
            · rw [← hcell] at hvc_eq
              conv_lhs => rw [hvc_eq, hvz_eq]
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        · have hG_az : G.adj a.1 z.1 = true := by
            rcases haz with h1 | h2
            · dsimp [adjV, rdAdj] at h1; rw [ite_eq_right hcell] at h1
              by_cases hG : G.adj a.1 z.1 = true
              · exact hG
              · rw [ite_eq_right hG] at h1; cases h1
            · exact (hextra a z h2).2
          rcases ih z c hzc with ⟨m, hm1, hmt, hwm⟩ | ⟨hzc_cell, _, _, _, _⟩
          · exact Or.inl ⟨m + 1, by omega, by omega, ⟨z.1, hG_az, hwm⟩⟩
          · exact Or.inl ⟨1, le_rfl, by omega, ⟨z.1, hG_az, hzc_cell⟩⟩
    rcases hsplit klen u u hw with ⟨m, hm1, hmk, hwm⟩ | ⟨_, adv, hadv1, hadv2, hvu_eq⟩
    · exact hGfree ⟨m, hm1, by omega, u.1, hwm⟩
    · have hadv_lt : adv < k * s u.1 := by
        have h1 : klen * dCell u.1 ≤ q * dCell u.1 := Nat.mul_le_mul_right _ hkq
        have h2 := hdCell_le u.1; omega
      have hdvd : (k * s u.1) ∣ adv := by
        have hme : vIdx u + adv ≡ vIdx u [MOD k * s u.1] := by
          change (vIdx u + adv) % (k * s u.1) = vIdx u % (k * s u.1)
          rw [← hvu_eq, Nat.mod_eq_of_lt (hvIdx_lt u)]
        have := (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mp hme.symm
        simpa using this
      exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  have hH_free : ¬H.hasDirectedCycleLe q := by
    rintro ⟨klen, hk1, hkq, x, hwx⟩
    have hrel : HasWalkRel (fun a c => adjV a c = true ∨ (fun _ _ => false) a c = true)
        klen (eV.symm x) (eV.symm x) := by
      have hconv : ∀ (t : ℕ) (a c : Fin N), H.hasWalk t a c →
          HasWalkRel (fun u v => adjV u v = true ∨ (fun _ _ => false) u v = true)
            t (eV.symm a) (eV.symm c) := by
        intro t; induction t with
        | zero => intro a c h; exact congrArg eV.symm h
        | succ t ih => intro a c ⟨z, haz, hzc⟩; exact ⟨eV.symm z, Or.inl haz, ih z c hzc⟩
      exact hconv klen x x hwx
    exact hproj_qfree (fun _ _ => false) (fun _ _ h => by cases h) klen hk1 hkq (eV.symm x) hrel
  have hcell_step := rdCellStep hq G s hs_pos k hk mMat dCell hdCell_ge2 hdCell_le
  have hcell_reach : ∀ u v : V, u.1 = v.1 → ∃ t : ℕ, H.hasWalk t (eV u) (eV v) := by
    intro u v huv
    have hlen_pos : 0 < k * s u.1 := Nat.mul_pos (by omega) (hs_pos u.1)
    have hstep : ∀ d0 : ℕ, ∀ a : ℕ, (ha : a < k * s u.1) →
        H.hasWalk d0 (eV (mkCellV u.1 a ha))
          (eV (mkCellV u.1 ((a + d0) % (k * s u.1)) (Nat.mod_lt _ hlen_pos))) := by
      intro d0
      induction d0 with
      | zero =>
        intro a ha
        have : mkCellV u.1 ((a + 0) % (k * s u.1)) (Nat.mod_lt _ hlen_pos) = mkCellV u.1 a ha :=
          hvIdx_inj _ _ rfl (by dsimp [vIdx, mkCellV]; simp only [rdIdx_mk, Nat.mod_eq_of_lt ha])
        rw [this]; rfl
      | succ d0 ih =>
        intro a ha
        have h1 := ih a ha
        have h2 := hcell_step u.1 ((a + d0) % (k * s u.1)) (Nat.mod_lt _ hlen_pos)
        have heq : rdMk s hs_pos u.1 (((a + d0) % (k * s u.1) + 1) % (k * s u.1)) (Nat.mod_lt _ hlen_pos) =
            rdMk s hs_pos u.1 ((a + (d0 + 1)) % (k * s u.1)) (Nat.mod_lt _ hlen_pos) :=
          hvIdx_inj _ _ rfl (by
            dsimp [vIdx]; simp only [rdIdx_mk]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc])
        rw [heq] at h2
        exact hasWalk_snoc' h1 h2
    have hu_eq : u = mkCellV u.1 (vIdx u) (hvIdx_lt u) :=
      hvIdx_inj _ _ rfl (rdIdx_mk hs_pos u.1 (vIdx u) (hvIdx_lt u)).symm
    have hv_lt : vIdx v < k * s u.1 := huv ▸ hvIdx_lt v
    have hv_eq : v = mkCellV u.1 ((vIdx u + (vIdx v + k * s u.1 - vIdx u) % (k * s u.1)) % (k * s u.1))
        (Nat.mod_lt _ hlen_pos) := hvIdx_inj _ _ huv.symm (by
      have hvu_lt : rdIdx u < k * s u.1 := hvIdx_lt u
      dsimp [vIdx, mkCellV]; simp only [rdIdx_mk]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show rdIdx u + (rdIdx v + k * s u.1 - rdIdx u) = rdIdx v + k * s u.1 by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hv_lt])
    rw [hu_eq, hv_eq]
    exact ⟨_, hstep _ (vIdx u) (hvIdx_lt u)⟩
  have hH_strong : DATGStrong H := by
    intro x y
    have hreach : ∀ (m : ℕ) (u v : V), G.hasWalk m u.1 v.1 → ∃ t, H.hasWalk t (eV u) (eV v) := by
      intro m
      induction m with
      | zero => intro u v hwm; exact hcell_reach u v hwm
      | succ m ih =>
        intro u v ⟨j, huj, hjv⟩
        let u0 : V := ⟨u.1, ⟨0, by omega⟩, ⟨0, hs_pos u.1⟩⟩
        let j0 : V := ⟨j, ⟨0, by omega⟩, ⟨0, hs_pos j⟩⟩
        obtain ⟨t1, hw1⟩ := hcell_reach u u0 rfl
        have hne_uj : u.1 ≠ j := fun h => by subst h; rw [G.irrefl] at huj; cases huj
        have hedge : H.adj (eV u0) (eV j0) = true := by
          dsimp [H, rdDigraph, eV]; simp only [Equiv.symm_apply_apply]
          dsimp [rdAdj, u0, j0]; rw [ite_eq_right hne_uj, ite_eq_left huj, decide_eq_true_eq]
          simp [show 0 < mMat u.1 j from (hm_pos u.1 j huj).1]
        obtain ⟨t2, hw2⟩ := ih j0 v hjv
        exact ⟨t1 + 1 + t2, H.hasWalk_trans (hasWalk_snoc' hw1 hedge) hw2⟩
    obtain ⟨m, hwm⟩ := hGstr (eV.symm x).1 (eV.symm y).1
    simpa using hreach m (eV.symm x) (eV.symm y) hwm
  have hG_has_arc : ∃ a0 b0 : Fin r, G.adj a0 b0 = true := by
    let i0 : Fin r := ⟨0, by omega⟩
    let i1 : Fin r := ⟨1, by omega⟩
    obtain ⟨m, hwm⟩ := hGstr i0 i1
    cases m with
    | zero => exact absurd (congrArg Fin.val hwm) (by simp [i0, i1])
    | succ _ => obtain ⟨z, hiz, _⟩ := hwm; exact ⟨i0, z, hiz⟩
  have hH_safe : HasSafeArc q H := by
    obtain ⟨a0, b0, hab0⟩ := hG_has_arc
    have hne_ab : a0 ≠ b0 := fun h => by subst h; rw [G.irrefl] at hab0; cases hab0
    have hm_lt : mMat a0 b0 < k := (hm_pos a0 b0 hab0).2
    let u0 : V := ⟨a0, ⟨0, by omega⟩, ⟨0, hs_pos a0⟩⟩
    let v0 : V := ⟨b0, ⟨mMat a0 b0, hm_lt⟩, ⟨0, hs_pos b0⟩⟩
    have huv_ne : eV u0 ≠ eV v0 := fun h => hne_ab (congrArg Sigma.fst (eV.injective h))
    have hba_f : H.adj (eV v0) (eV u0) = false := by
      dsimp [H, rdDigraph, eV]; simp only [Equiv.symm_apply_apply]
      dsimp [rdAdj, u0, v0]; rw [ite_eq_right hne_ab.symm, G.antisymm a0 b0 hab0]; rfl
    have hab_f : H.adj (eV u0) (eV v0) = false := by
      dsimp [H, rdDigraph, eV]; simp only [Equiv.symm_apply_apply]
      dsimp [rdAdj, u0, v0]; rw [ite_eq_right hne_ab, ite_eq_left hab0, decide_eq_false_iff_not]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hm_lt]; omega
    refine ⟨eV u0, eV v0, huv_ne, hba_f, hab_f, ?_⟩
    rintro ⟨klen, hk1, hkq, x, hwx⟩
    let extra : V → V → Bool := fun a c => decide (a = u0 ∧ c = v0)
    have hrel : HasWalkRel (fun a c => adjV a c = true ∨ extra a c = true)
        klen (eV.symm x) (eV.symm x) := by
      have hconv : ∀ (t : ℕ) (a c : Fin N), (addArcDigraph H (eV u0) (eV v0) huv_ne hba_f).hasWalk t a c →
          HasWalkRel (fun u v => adjV u v = true ∨ extra u v = true) t (eV.symm a) (eV.symm c) := by
        intro t; induction t with
        | zero => intro a c h; exact congrArg eV.symm h
        | succ t ih =>
          intro a c ⟨z, haz, hzc⟩
          refine ⟨eV.symm z, ?_, ih z c hzc⟩
          dsimp [addArcDigraph] at haz
          split_ifs at haz with heq
          · right; dsimp [extra]; simp [heq.1, heq.2]
          · left; exact haz
      exact hconv klen x x hwx
    exact hproj_qfree extra (fun a c h => by
      dsimp [extra] at h; rw [decide_eq_true_eq] at h
      rw [h.1, h.2]; exact ⟨hne_ab, hab0⟩) klen hk1 hkq (eV.symm x) hrel
  have hH_conn : CommonSuccConnected H := by
    have hcell_twin : ∀ (i : Fin r) (a : ℕ) (ha : a < k * s i),
        hasOutTwin H (eV (mkCellV i a ha))
          (eV (mkCellV i ((a + 1) % (k * s i)) (Nat.mod_lt _ (Nat.mul_pos (by omega) (hs_pos i))))) := by
      intro i a ha
      have hlen_pos : 0 < k * s i := Nat.mul_pos (by omega) (hs_pos i)
      have hlen_gt2 : 2 < k * s i := by have := hdCell_ge2 i; have := hdCell_le i; nlinarith
      let w := mkCellV i ((a + 2) % (k * s i)) (Nat.mod_lt _ hlen_pos)
      refine ⟨eV w, ?_, ?_⟩
      · dsimp [H, rdDigraph, eV]; simp only [Equiv.symm_apply_apply]
        dsimp only [rdAdj, w, mkCellV]; simp only [rdMk_fst, rdIdx_mk, ↓reduceIte, decide_eq_true_eq]
        have hd : ((a + 2) % (k * s i) + k * s i - a) % (k * s i) = 2 := by
          by_cases hlt : a + 2 < k * s i
          · rw [Nat.mod_eq_of_lt hlt, show a + 2 + k * s i - a = 2 + k * s i by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hlen_gt2]
          · rw [show a + 2 = (a + 2 - k * s i) + k * s i by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : a + 2 - k * s i < k * s i),
              show a + 2 - k * s i + k * s i - a = 2 by omega, Nat.mod_eq_of_lt hlen_gt2]
        rw [hd]; exact ⟨by omega, hdCell_ge2 i⟩
      · have h1 := hcell_step i ((a + 1) % (k * s i)) (Nat.mod_lt _ hlen_pos)
        have heq : rdMk s hs_pos i (((a + 1) % (k * s i) + 1) % (k * s i)) (Nat.mod_lt _ hlen_pos) = w :=
          hvIdx_inj _ _ rfl (by
            dsimp [vIdx, w, mkCellV]; simp only [rdIdx_mk]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc])
        rwa [heq] at h1
    have hcell_rtg : ∀ u v : V, u.1 = v.1 → Relation.ReflTransGen (hasOutTwin H) (eV u) (eV v) := by
      intro u v huv
      have hlen_pos : 0 < k * s u.1 := Nat.mul_pos (by omega) (hs_pos u.1)
      have hstep : ∀ d0 a : ℕ, (ha : a < k * s u.1) →
          Relation.ReflTransGen (hasOutTwin H) (eV (mkCellV u.1 a ha))
            (eV (mkCellV u.1 ((a + d0) % (k * s u.1)) (Nat.mod_lt _ hlen_pos))) := by
        intro d0; induction d0 with
        | zero =>
          intro a ha
          have : mkCellV u.1 ((a + 0) % (k * s u.1)) (Nat.mod_lt _ hlen_pos) = mkCellV u.1 a ha :=
            hvIdx_inj _ _ rfl (by dsimp [vIdx, mkCellV]; simp only [rdIdx_mk, Nat.mod_eq_of_lt ha])
          rw [this]
        | succ d0 ih =>
          intro a ha
          have h1 := ih a ha
          have h2 := hcell_twin u.1 ((a + d0) % (k * s u.1)) (Nat.mod_lt _ hlen_pos)
          have heq : mkCellV u.1 (((a + d0) % (k * s u.1) + 1) % (k * s u.1)) (Nat.mod_lt _ hlen_pos) =
              mkCellV u.1 ((a + (d0 + 1)) % (k * s u.1)) (Nat.mod_lt _ hlen_pos) :=
            hvIdx_inj _ _ rfl (by
              dsimp [vIdx, mkCellV]; simp only [rdIdx_mk]
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc])
          rw [heq] at h2
          exact Relation.ReflTransGen.tail h1 h2
      have hu_eq : u = mkCellV u.1 (vIdx u) (hvIdx_lt u) :=
        hvIdx_inj _ _ rfl (rdIdx_mk hs_pos u.1 (vIdx u) (hvIdx_lt u)).symm
      have hv_lt : vIdx v < k * s u.1 := huv ▸ hvIdx_lt v
      have hv_eq : v = mkCellV u.1 ((vIdx u + (vIdx v + k * s u.1 - vIdx u) % (k * s u.1)) % (k * s u.1))
          (Nat.mod_lt _ hlen_pos) := hvIdx_inj _ _ huv.symm (by
        have hvu_lt : rdIdx u < k * s u.1 := hvIdx_lt u
        dsimp [vIdx, mkCellV]; simp only [rdIdx_mk]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show rdIdx u + (rdIdx v + k * s u.1 - rdIdx u) = rdIdx v + k * s u.1 by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hv_lt])
      rw [hu_eq, hv_eq]
      exact hstep _ (vIdx u) (hvIdx_lt u)
    intro x y
    have hrtg : ∀ (m : ℕ) (u v : V), G.hasWalk m u.1 v.1 →
        Relation.ReflTransGen (hasOutTwin H) (eV u) (eV v) := by
      intro m
      induction m with
      | zero => intro u v hwm; exact hcell_rtg u v hwm
      | succ m ih =>
        intro u v ⟨j, huj, hjv⟩
        let u0 : V := ⟨u.1, ⟨0, by omega⟩, ⟨0, hs_pos u.1⟩⟩
        let j0 : V := ⟨j, ⟨0, by omega⟩, ⟨0, hs_pos j⟩⟩
        have hlen_j : 0 < k * s j := Nat.mul_pos (by omega) (hs_pos j)
        let jprev := mkCellV j (k * s j - 1) (by omega)
        have hne_uj : u.1 ≠ j := fun h => by subst h; rw [G.irrefl] at huj; cases huj
        have htw_cross : hasOutTwin H (eV u0) (eV jprev) := by
          refine ⟨eV j0, ?_, ?_⟩
          · dsimp [H, rdDigraph, eV]; simp only [Equiv.symm_apply_apply]
            dsimp [rdAdj, u0, j0]; rw [ite_eq_right hne_uj, ite_eq_left huj, decide_eq_true_eq]
            simp [show 0 < mMat u.1 j from (hm_pos u.1 j huj).1]
          · have h1 := hcell_step j (k * s j - 1) (by omega)
            have heq : rdMk s hs_pos j ((k * s j - 1 + 1) % (k * s j)) (Nat.mod_lt _ hlen_j) = j0 :=
              hvIdx_inj _ _ rfl (by
                dsimp [vIdx]; simp only [rdIdx_mk]
                rw [show k * s j - 1 + 1 = k * s j by omega, Nat.mod_self]
                simp [rdIdx, j0])
            rwa [heq] at h1
        exact (hcell_rtg u u0 rfl).trans ((Relation.ReflTransGen.single htw_cross).trans (ih jprev v hjv))
    obtain ⟨m, hwm⟩ := hGstr (eV.symm x).1 (eV.symm y).1
    simpa using hrtg m (eV.symm x) (eV.symm y) hwm
  exact ⟨hH_strong, hH_free, hH_safe, hH_conn⟩

private lemma roundedDesign_part2 {r q : ℕ} (hq : 2 ≤ q) (G : OrientedDigraph r)
    (hGstr : DATGStrong G) (s : Fin r → ℕ) (hs_pos : ∀ i, 1 ≤ s i) (k : ℕ) (hk : 2 ≤ k)
    (mMat : Fin r → Fin r → ℕ) (dCell : Fin r → ℕ)
    (hm_pos : ∀ i j, G.adj i j = true → 1 ≤ mMat i j ∧ mMat i j < k)
    (hdCell_ge2 : ∀ j, 2 ≤ dCell j) (hdCell_le : ∀ j, q * dCell j + 1 ≤ k * s j) :
    BinaryPrime (rdDigraph hq G s k mMat dCell hdCell_le) := by
  let V := roundedDesignVertex r k s
  let N := Fintype.card V
  let eV : V ≃ Fin N := rdEquiv r k s
  let vIdx : V → ℕ := rdIdx
  let hvIdx_lt : ∀ u : V, vIdx u < k * s u.1 := rdIdx_lt
  let hvIdx_inj : ∀ u v : V, u.1 = v.1 → vIdx u = vIdx v → u = v := rdIdx_inj hs_pos
  let mkCellV : ∀ (i : Fin r) (a : ℕ), a < k * s i → V := rdMk s hs_pos
  let adjV : V → V → Bool := rdAdj G s k mMat dCell
  let H := rdDigraph hq G s k mMat dCell hdCell_le
  have hcell_step := rdCellStep hq G s hs_pos k hk mMat dCell hdCell_ge2 hdCell_le
  intro U hU2 hUlt hmod
  let UV : Finset V := Finset.univ.filter fun u => eV u ∈ U
  have hmodV : ∀ x ∈ UV, ∀ y ∈ UV, ∀ z ∉ UV, adjV x z = adjV y z ∧ adjV z x = adjV z y := by
    intro x hx y hy z hz
    have h1 := hmod (eV x) (Finset.mem_filter.mp hx).2 (eV y) (Finset.mem_filter.mp hy).2
      (eV z) (fun h => hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    simpa [H, rdDigraph, adjV, eV] using h1
  have hUV_card : UV.card = U.card := by
    refine Finset.card_bij (fun u _ => eV u) (fun u hu => (Finset.mem_filter.mp hu).2)
      (fun a _ b _ h => eV.injective h) (fun y hy => ⟨eV.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hy⟩, by simp⟩)
  -- Step 1: inside each cell `i`, `UV ∩ cell(i)` has size `0`, `1`, or `k * s i`
  have hcell_dich : ∀ i : Fin r,
      let Ui := UV.filter fun u => u.1 = i
      Ui.card ≤ 1 ∨ Ui.card = k * s i := by
    intro i Ui
    by_contra hbad; rw [not_or] at hbad
    have hlen_pos : 0 < k * s i := Nat.mul_pos (by omega) (hs_pos i)
    have hUi_ge2 : 2 ≤ Ui.card := by omega
    have hUi_lt : Ui.card < k * s i := by
      have hle : Ui.card ≤ k * s i := by
        let toF : Fin (k * s i) → V := fun a => mkCellV i a.val a.isLt
        have hsub' : Ui ⊆ Finset.univ.image toF := fun u hu => by
          have hui : u.1 = i := (Finset.mem_filter.mp hu).2
          refine Finset.mem_image.mpr ⟨⟨vIdx u, hui ▸ hvIdx_lt u⟩, Finset.mem_univ _, ?_⟩
          dsimp [toF]
          exact hvIdx_inj _ _ hui.symm (rdIdx_mk hs_pos i (vIdx u) (hui ▸ hvIdx_lt u))
        exact (Finset.card_le_card hsub').trans (Finset.card_image_le.trans (by simp))
      omega
    -- Find `x ∈ Ui` whose immediate predecessor `p` in cell `i` is outside `Ui`
    have hex_bdry : ∃ a : Fin (k * s i),
        mkCellV i a.val a.isLt ∈ Ui ∧
        mkCellV i ((a.val + k * s i - 1) % (k * s i)) (Nat.mod_lt _ hlen_pos) ∉ Ui := by
      by_contra hall; push Not at hall
      obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < Ui.card)
      have hx0_cell : x0.1 = i := (Finset.mem_filter.mp hx0).2
      have hx0_mem : mkCellV i (vIdx x0) (hx0_cell ▸ hvIdx_lt x0) ∈ Ui := by
        have heq : mkCellV i (vIdx x0) (hx0_cell ▸ hvIdx_lt x0) = x0 :=
          hvIdx_inj _ _ hx0_cell.symm (rdIdx_mk hs_pos i (vIdx x0) (hx0_cell ▸ hvIdx_lt x0))
        rwa [heq]
      have hback : ∀ t : ℕ, mkCellV i ((vIdx x0 + t * (k * s i - 1)) % (k * s i)) (Nat.mod_lt _ hlen_pos) ∈ Ui := by
        intro t; induction t with
        | zero =>
          simpa [Nat.mod_eq_of_lt (hx0_cell ▸ hvIdx_lt x0)] using hx0_mem
        | succ t ih =>
          have hstep := hall ⟨(vIdx x0 + t * (k * s i - 1)) % (k * s i), Nat.mod_lt _ hlen_pos⟩ ih
          have heq : ((vIdx x0 + t * (k * s i - 1)) % (k * s i) + k * s i - 1) % (k * s i) =
              (vIdx x0 + (t + 1) * (k * s i - 1)) % (k * s i) := by
            have hlen1 : 1 ≤ k * s i := hlen_pos
            rw [show (vIdx x0 + t * (k * s i - 1)) % (k * s i) + k * s i - 1 =
                (vIdx x0 + t * (k * s i - 1)) % (k * s i) + (k * s i - 1) by omega,
              Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, ← Nat.add_one_mul]
          have hveq : mkCellV i (((vIdx x0 + t * (k * s i - 1)) % (k * s i) + k * s i - 1) % (k * s i)) (Nat.mod_lt _ hlen_pos) =
              mkCellV i ((vIdx x0 + (t + 1) * (k * s i - 1)) % (k * s i)) (Nat.mod_lt _ hlen_pos) :=
            hvIdx_inj _ _ rfl (by dsimp [vIdx, mkCellV]; simp only [rdIdx_mk]; exact heq)
          rwa [hveq] at hstep
      have hge : k * s i ≤ Ui.card := by
        let f : Fin (k * s i) → V := fun a => mkCellV i a.val a.isLt
        have hsub : Finset.univ.image f ⊆ Ui := by
          intro v hv; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hv
          let t := (vIdx x0 + k * s i - a.val) % (k * s i)
          have ht_mem := hback t
          have hmod : (vIdx x0 + t * (k * s i - 1)) % (k * s i) = a.val := by
            have h1 : (vIdx x0 + t * (k * s i - 1) + t) % (k * s i) = (vIdx x0 + t * (k * s i)) % (k * s i) := by
              congr 1; zify [hlen_pos]; ring
            have h2 : (a.val + t) % (k * s i) = vIdx x0 := by
              dsimp [t]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                show a.val + (vIdx x0 + k * s i - a.val) = vIdx x0 + k * s i by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (hx0_cell ▸ hvIdx_lt x0)]
            have h3 : (vIdx x0 + t * (k * s i - 1) + t) % (k * s i) = vIdx x0 := by
              rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hx0_cell ▸ hvIdx_lt x0)]
            have h4 : ((vIdx x0 + t * (k * s i - 1)) % (k * s i) + t) % (k * s i) = (a.val + t) % (k * s i) := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, h3, h2]
            set x := (vIdx x0 + t * (k * s i - 1)) % (k * s i)
            have hxlt : x < k * s i := Nat.mod_lt _ hlen_pos
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hlt
            · have hsub1 : (a.val + t) - (x + t) = a.val - x := by omega
              have hdvd : (k * s i) ∣ a.val - x := by
                have := (Nat.modEq_iff_dvd' (by omega : x + t ≤ a.val + t)).mp h4
                rwa [hsub1] at this
              exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
            · have hsub1 : (x + t) - (a.val + t) = x - a.val := by omega
              have hdvd : (k * s i) ∣ x - a.val := by
                have := (Nat.modEq_iff_dvd' (by omega : a.val + t ≤ x + t)).mp h4.symm
                rwa [hsub1] at this
              exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
          have heq : mkCellV i ((vIdx x0 + t * (k * s i - 1)) % (k * s i)) (Nat.mod_lt _ hlen_pos) = f a :=
            hvIdx_inj _ _ rfl (by dsimp [vIdx, mkCellV, f]; simp only [rdIdx_mk]; exact hmod)
          rwa [heq] at ht_mem
        have hinj : Function.Injective f := fun a b h => Fin.ext (by
          have := congrArg vIdx h; dsimp [vIdx, f, mkCellV] at this; simp only [rdIdx_mk] at this; exact this)
        have hle := Finset.card_le_card hsub
        rwa [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hle
      omega
    obtain ⟨a0, hx_in, hp_out⟩ := hex_bdry
    let x := mkCellV i a0.val a0.isLt
    let p := mkCellV i ((a0.val + k * s i - 1) % (k * s i)) (Nat.mod_lt _ hlen_pos)
    have hp_notUV : p ∉ UV := fun hm => hp_out (Finset.mem_filter.mpr ⟨hm, rfl⟩)
    have hpx : adjV p x = true := by
      dsimp only [adjV, rdAdj, p, x, mkCellV]; simp only [rdMk_fst, rdIdx_mk, ↓reduceIte, decide_eq_true_eq]
      have hlen2 : 2 < k * s i := by have := hdCell_ge2 i; have := hdCell_le i; nlinarith
      have hd : (a0.val + k * s i - (a0.val + k * s i - 1) % (k * s i)) % (k * s i) = 1 := by
        by_cases ha0 : a0.val = 0
        · rw [ha0, zero_add, Nat.mod_eq_of_lt (by omega : k * s i - 1 < k * s i),
            show k * s i - (k * s i - 1) = 1 by omega, Nat.mod_eq_of_lt (by omega)]
        · rw [show a0.val + k * s i - 1 = (a0.val - 1) + k * s i by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : a0.val - 1 < k * s i),
            show a0.val + k * s i - (a0.val - 1) = 1 + k * s i by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
      rw [hd]; exact ⟨le_rfl, by have := hdCell_ge2 i; omega⟩
    have hUi_range : ∀ y ∈ Ui, (vIdx y + k * s i - a0.val) % (k * s i) < dCell i := by
      intro y hy
      have hyi : y.1 = i := (Finset.mem_filter.mp hy).2
      have hpy : adjV p y = true := by
        have := (hmodV x (Finset.mem_filter.mp hx_in).1 y (Finset.mem_filter.mp hy).1 p hp_notUV).2
        rw [← this, hpx]
      dsimp only [adjV, rdAdj, p, mkCellV] at hpy
      simp only [rdMk_fst, hyi, ↓reduceIte, rdIdx_mk, decide_eq_true_eq] at hpy
      have hvy_lt : vIdx y < k * s i := hyi ▸ hvIdx_lt y
      have hshift : (rdIdx y + k * s i - (a0.val + k * s i - 1) % (k * s i)) % (k * s i) =
          ((rdIdx y + k * s i - a0.val) % (k * s i) + 1) % (k * s i) := by
        have h1 : ∀ u v : ℕ, u < k * s i → v < k * s i →
            (u + k * s i - (v + k * s i - 1) % (k * s i)) % (k * s i) =
            ((u + k * s i - v) % (k * s i) + 1) % (k * s i) := by
          intro u v hu hv
          by_cases hv0 : v = 0
          · subst hv0; simp only [zero_add, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hu]
            rw [Nat.mod_eq_of_lt (by omega : k * s i - 1 < k * s i),
              show u + k * s i - (k * s i - 1) = u + 1 by omega]
          · rw [show v + k * s i - 1 = (v - 1) + k * s i by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : v - 1 < k * s i),
              show u + k * s i - (v - 1) = (u + k * s i - v) + 1 by omega]
            simp [Nat.add_mod]
        exact h1 (rdIdx y) a0.val hvy_lt a0.isLt
      rw [hshift] at hpy
      have hmod_lt : (rdIdx y + k * s i - a0.val) % (k * s i) < k * s i := Nat.mod_lt _ hlen_pos
      by_cases htop : (rdIdx y + k * s i - a0.val) % (k * s i) + 1 < k * s i
      · rw [Nat.mod_eq_of_lt htop] at hpy; dsimp [vIdx]; omega
      · rw [show (rdIdx y + k * s i - a0.val) % (k * s i) + 1 = k * s i by omega, Nat.mod_self] at hpy
        omega
    obtain ⟨y1, hy1, y2, hy2, hy12⟩ := Finset.one_lt_card.mp (by omega : 1 < Ui.card)
    obtain ⟨y, hyUi, hyx⟩ : ∃ y ∈ Ui, y ≠ x := by
      by_cases h1 : y1 = x
      · exact ⟨y2, hy2, fun h => hy12 (h1.trans h.symm)⟩
      · exact ⟨y1, hy1, h1⟩
    have hyi : y.1 = i := (Finset.mem_filter.mp hyUi).2
    have hvy_lt : vIdx y < k * s i := hyi ▸ hvIdx_lt y
    let t := (vIdx y + k * s i - a0.val) % (k * s i)
    have ht_pos : 1 ≤ t := by
      by_contra h0
      have ht0 : t = 0 := by omega
      have hvyeq : vIdx y = a0.val := by
        dsimp [t] at ht0
        rcases lt_or_ge (vIdx y) a0.val with hlt | hge
        · rw [Nat.mod_eq_of_lt (by omega)] at ht0; omega
        · rw [show vIdx y + k * s i - a0.val = (vIdx y - a0.val) + k * s i by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at ht0; omega
      exact hyx (hvIdx_inj y x hyi (by dsimp [vIdx, x, mkCellV]; simp only [rdIdx_mk]; exact hvyeq))
    have ht_lt : t < dCell i := hUi_range y hyUi
    let z := mkCellV i ((vIdx y + dCell i) % (k * s i)) (Nat.mod_lt _ hlen_pos)
    have h2d_lt : 2 * dCell i < k * s i := by nlinarith [hdCell_le i, hq]
    have hz_off : (vIdx z + k * s i - a0.val) % (k * s i) = t + dCell i := by
      dsimp [vIdx, z, mkCellV]; simp only [rdIdx_mk]
      have hvy_eq : rdIdx y = (a0.val + t) % (k * s i) := by
        dsimp [t, vIdx]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show a0.val + (rdIdx y + k * s i - a0.val) = rdIdx y + k * s i by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hvy_lt]
      have hstep1 : ((rdIdx y + dCell i) % (k * s i) + k * s i - a0.val) % (k * s i) =
          (t + dCell i) % (k * s i) := by
        have h1 : (rdIdx y + dCell i) % (k * s i) = (a0.val + (t + dCell i)) % (k * s i) := by
          rw [hvy_eq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        rw [h1]
        by_cases hsum : a0.val + (t + dCell i) < k * s i
        · rw [Nat.mod_eq_of_lt hsum, show a0.val + (t + dCell i) + k * s i - a0.val = (t + dCell i) + k * s i by omega,
            Nat.add_mod_right]
        · rw [show a0.val + (t + dCell i) = (a0.val + (t + dCell i) - k * s i) + k * s i by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : a0.val + (t + dCell i) - k * s i < k * s i),
            show a0.val + (t + dCell i) - k * s i + k * s i - a0.val = t + dCell i by omega]
      rw [hstep1, Nat.mod_eq_of_lt (by omega)]
    have hz_notUV : z ∉ UV := fun hm => by
      have := hUi_range z (Finset.mem_filter.mpr ⟨hm, rfl⟩); omega
    have hyz : adjV y z = true := by
      dsimp only [adjV, rdAdj, z, mkCellV]
      simp only [rdMk_fst, hyi, ↓reduceIte, rdIdx_mk, decide_eq_true_eq]
      have hvy_lt' : rdIdx y < k * s i := hvy_lt
      have hdiff : ((rdIdx y + dCell i) % (k * s i) + k * s i - rdIdx y) % (k * s i) = dCell i := by
        by_cases hsum : rdIdx y + dCell i < k * s i
        · rw [Nat.mod_eq_of_lt hsum, show rdIdx y + dCell i + k * s i - rdIdx y = dCell i + k * s i by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · rw [show rdIdx y + dCell i = (rdIdx y + dCell i - k * s i) + k * s i by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : rdIdx y + dCell i - k * s i < k * s i),
            show rdIdx y + dCell i - k * s i + k * s i - rdIdx y = dCell i by omega,
            Nat.mod_eq_of_lt (by omega)]
      rw [hdiff]; exact ⟨by have := hdCell_ge2 i; omega, le_rfl⟩
    have hxz : adjV x z = false := by
      dsimp only [adjV, rdAdj, x, z, mkCellV]
      simp only [rdMk_fst, ↓reduceIte, rdIdx_mk]
      have hz_idx : ((rdIdx y + dCell i) % (k * s i) + k * s i - a0.val) % (k * s i) = t + dCell i := by
        simpa [vIdx, z, mkCellV, rdIdx_mk] using hz_off
      rw [hz_idx, decide_eq_false_iff_not]; omega
    have hmod_eq := (hmodV x (Finset.mem_filter.mp hx_in).1 y (Finset.mem_filter.mp hyUi).1 z hz_notUV).1
    rw [hxz, hyz] at hmod_eq; cases hmod_eq
  -- Step 2: no singleton cell intersection inside a mixed module
  have hno_sing : ∀ u ∈ UV, ∀ v ∈ UV, u.1 ≠ v.1 →
      (UV.filter fun w => w.1 = u.1).card = k * s u.1 := by
    intro u hu v hv huv
    rcases hcell_dich u.1 with hle1 | hfull
    · exfalso
      have hlen_pos : 0 < k * s u.1 := Nat.mul_pos (by omega) (hs_pos u.1)
      have hlen_gt2 : 2 < k * s u.1 := by have := hdCell_ge2 u.1; have := hdCell_le u.1; nlinarith
      have honly : ∀ w ∈ UV, w.1 = u.1 → w = u := by
        intro w hw hwu
        have h1 : u ∈ UV.filter (fun z => z.1 = u.1) := Finset.mem_filter.mpr ⟨hu, rfl⟩
        have h2 : w ∈ UV.filter (fun z => z.1 = u.1) := Finset.mem_filter.mpr ⟨hw, hwu⟩
        by_contra hne
        have := Finset.one_lt_card.mpr ⟨w, h2, u, h1, hne⟩; omega
      let p := mkCellV u.1 ((vIdx u + k * s u.1 - 1) % (k * s u.1)) (Nat.mod_lt _ hlen_pos)
      let qv := mkCellV u.1 ((vIdx u + 1) % (k * s u.1)) (Nat.mod_lt _ hlen_pos)
      have hp_ne : p ≠ u := fun h => by
        have := congrArg vIdx h; dsimp [vIdx, p, mkCellV] at this; simp only [rdIdx_mk] at this
        have hu_lt : rdIdx u < k * s u.1 := hvIdx_lt u
        by_cases h0 : rdIdx u = 0
        · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : k * s u.1 - 1 < k * s u.1)] at this; omega
        · rw [show rdIdx u + k * s u.1 - 1 = (rdIdx u - 1) + k * s u.1 by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : rdIdx u - 1 < k * s u.1)] at this; omega
      have hq_ne : qv ≠ u := fun h => by
        have := congrArg vIdx h; dsimp [vIdx, qv, mkCellV] at this; simp only [rdIdx_mk] at this
        have hu_lt : rdIdx u < k * s u.1 := hvIdx_lt u
        by_cases ht : rdIdx u + 1 < k * s u.1
        · rw [Nat.mod_eq_of_lt ht] at this; omega
        · rw [show rdIdx u + 1 = k * s u.1 by omega, Nat.mod_self] at this; omega
      have hp_out : p ∉ UV := fun hm => hp_ne (honly p hm rfl)
      have hq_out : qv ∉ UV := fun hm => hq_ne (honly qv hm rfl)
      have hpu : adjV p u = true := by
        dsimp only [adjV, rdAdj, p, mkCellV]; simp only [rdMk_fst, rdIdx_mk, ↓reduceIte, decide_eq_true_eq]
        have hu_lt : rdIdx u < k * s u.1 := hvIdx_lt u
        have hd : (rdIdx u + k * s u.1 - (rdIdx u + k * s u.1 - 1) % (k * s u.1)) % (k * s u.1) = 1 := by
          by_cases h0 : rdIdx u = 0
          · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : k * s u.1 - 1 < k * s u.1),
              show k * s u.1 - (k * s u.1 - 1) = 1 by omega, Nat.mod_eq_of_lt (by omega)]
          · rw [show rdIdx u + k * s u.1 - 1 = (rdIdx u - 1) + k * s u.1 by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : rdIdx u - 1 < k * s u.1),
              show rdIdx u + k * s u.1 - (rdIdx u - 1) = 1 + k * s u.1 by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
        rw [hd]; exact ⟨le_rfl, by have := hdCell_ge2 u.1; omega⟩
      have huq : adjV u qv = true := by
        have h1 := hcell_step u.1 (vIdx u) (hvIdx_lt u)
        have heq : mkCellV u.1 (vIdx u) (hvIdx_lt u) = u :=
          hvIdx_inj _ _ rfl (rdIdx_mk hs_pos u.1 (vIdx u) (hvIdx_lt u))
        dsimp [rdDigraph] at h1; simp only [Equiv.symm_apply_apply] at h1
        change adjV (mkCellV u.1 (vIdx u) (hvIdx_lt u)) qv = true at h1
        rwa [heq] at h1
      have hpv : adjV p v = true := by rw [← (hmodV u hu v hv p hp_out).2, hpu]
      have hvq : adjV v qv = true := by rw [← (hmodV u hu v hv qv hq_out).1, huq]
      have hG1 : G.adj u.1 v.1 = true := by
        dsimp only [adjV, rdAdj, p, mkCellV] at hpv; simp only [rdMk_fst, huv, ↓reduceIte] at hpv
        by_cases h : G.adj u.1 v.1 = true
        · exact h
        · simp only [h] at hpv; cases hpv
      have hG2 : G.adj v.1 u.1 = true := by
        dsimp only [adjV, rdAdj, qv, mkCellV] at hvq; simp only [rdMk_fst, huv.symm, ↓reduceIte] at hvq
        by_cases h : G.adj v.1 u.1 = true
        · exact h
        · simp only [h] at hvq; cases hvq
      rw [G.antisymm u.1 v.1 hG1] at hG2; cases hG2
    · exact hfull
  -- Step 3: `UV` is a union of whole cells; strong connectivity of `G` gives a crossing arc that splits a cell!
  have hwhole : ∀ u ∈ UV, ∀ w : V, w.1 = u.1 → w ∈ UV := by
    intro u hu w hwu
    have hcard_full : (UV.filter fun z => z.1 = u.1).card = k * s u.1 := by
      obtain ⟨x1, hx1, x2, hx2, hx12⟩ := Finset.one_lt_card.mp (by omega : 1 < UV.card)
      by_cases hsame : x1.1 = u.1 ∧ x2.1 = u.1
      · rcases hcell_dich u.1 with hle1 | hfull
        · have : 1 < (UV.filter fun z => z.1 = u.1).card :=
            Finset.one_lt_card.mpr ⟨x1, Finset.mem_filter.mpr ⟨hx1, hsame.1⟩,
              x2, Finset.mem_filter.mpr ⟨hx2, hsame.2⟩, hx12⟩
          omega
        · exact hfull
      · by_cases h1 : x1.1 = u.1
        · exact hno_sing u hu x2 hx2 (fun h => hsame ⟨h1, h.symm⟩)
        · exact hno_sing u hu x1 hx1 (Ne.symm h1)
    let cellSet : Finset V := Finset.univ.filter fun z => z.1 = u.1
    have hcell_card : cellSet.card = k * s u.1 := by
      refine Finset.card_bij (fun z _ => (⟨vIdx z, by have := (Finset.mem_filter.mp (by assumption)).2; rw [← this]; exact hvIdx_lt z⟩ : Fin (k * s u.1)))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ |>.trans (by simp)
      · intro z1 hz1 z2 hz2 h
        exact hvIdx_inj z1 z2 ((Finset.mem_filter.mp hz1).2.trans (Finset.mem_filter.mp hz2).2.symm) (congrArg Fin.val h)
      · intro a _
        exact ⟨mkCellV u.1 a.val a.isLt, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
          Fin.ext (rdIdx_mk hs_pos u.1 a.val a.isLt)⟩
    have heq_set : UV.filter (fun z => z.1 = u.1) = cellSet :=
      Finset.eq_of_subset_of_card_le (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩)
        (by rw [hcell_card, hcard_full])
    have hw_mem : w ∈ UV.filter (fun z => z.1 = u.1) := by rw [heq_set]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwu⟩
    exact (Finset.mem_filter.mp hw_mem).1
  have hUV_ne : UV.Nonempty := Finset.card_pos.mp (by omega)
  have hUV_notUniv : ∃ v : V, v ∉ UV := by
    by_contra hall; push Not at hall
    have : UV = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    have hcard := congrArg Finset.card this
    rw [hUV_card, Finset.card_univ] at hcard; dsimp [V] at hcard; omega
  obtain ⟨u_in, hu_in⟩ := hUV_ne
  obtain ⟨u_out, hu_out⟩ := hUV_notUniv
  obtain ⟨m, hwm⟩ := hGstr u_out.1 u_in.1
  have hex_arc : ∃ a b : Fin r, G.adj a b = true ∧
      (∀ x : V, x.1 = a → x ∉ UV) ∧ (∀ y : V, y.1 = b → y ∈ UV) := by
    have hin_all : ∀ y : V, y.1 = u_in.1 → y ∈ UV := hwhole u_in hu_in
    have hout_all : ∀ x : V, x.1 = u_out.1 → x ∉ UV := fun x hx hm => hu_out (hwhole x hm u_out hx.symm)
    clear hu_in hu_out
    induction m generalizing u_out with
    | zero =>
      exfalso; exact hout_all u_in hwm.symm (hin_all u_in rfl)
    | succ m ih =>
      obtain ⟨z, huz, hzi⟩ := hwm
      let vz : V := ⟨z, ⟨0, by omega⟩, ⟨0, hs_pos z⟩⟩
      by_cases hz_in : vz ∈ UV
      · exact ⟨u_out.1, z, huz, hout_all, hwhole vz hz_in⟩
      · exact ih vz hzi (fun x hx hm => hz_in (hwhole x hm vz hx.symm))
  obtain ⟨a, b, hab, ha_out, hb_in⟩ := hex_arc
  have hne_ab : a ≠ b := fun h => by subst h; rw [G.irrefl] at hab; cases hab
  obtain ⟨hm1, hmk⟩ := hm_pos a b hab
  let x : V := ⟨a, ⟨0, by omega⟩, ⟨0, hs_pos a⟩⟩
  let y1 : V := ⟨b, ⟨0, by omega⟩, ⟨0, hs_pos b⟩⟩
  let y2 : V := ⟨b, ⟨mMat a b, hmk⟩, ⟨0, hs_pos b⟩⟩
  have hmod_ab := (hmodV y1 (hb_in y1 rfl) y2 (hb_in y2 rfl) x (ha_out x rfl)).2
  have hxy1 : adjV x y1 = true := by
    dsimp [adjV, rdAdj, x, y1]; rw [ite_eq_right hne_ab, ite_eq_left hab, decide_eq_true_eq]; simp; omega
  have hxy2 : adjV x y2 = false := by
    dsimp [adjV, rdAdj, x, y2]; rw [ite_eq_right hne_ab, ite_eq_left hab, decide_eq_false_iff_not]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hmk]; omega
  rw [hxy1, hxy2] at hmod_ab; cases hmod_ab

private lemma roundedDesign_part3 {r q : ℕ} (hq : 2 ≤ q) (G : OrientedDigraph r)
    (hr2 : 2 ≤ r) (s : Fin r → ℕ) (hs_pos : ∀ i, 1 ≤ s i) (k : ℕ) (hk : 2 ≤ k)
    (d : ℕ) (mMat : Fin r → Fin r → ℕ) (dCell : Fin r → ℕ)
    (hm_pos : ∀ i j, G.adj i j = true → 1 ≤ mMat i j ∧ mMat i j < k)
    (hdCell_le : ∀ j, q * dCell j + 1 ≤ k * s j)
    (hdCell_eq : ∀ j, dCell j + ∑ i ∈ G.inNbrs j, mMat i j * s i = d)
    (hd_tot : q * d + 1 = k * ∑ i : Fin r, s i)
    (W : Fin r → ℝ) (hW_pos : ∀ i, 0 < W i)
    (hBW : ∀ i : Fin r,
      ((1 + (q : ℝ) * (dCell i : ℝ)) / ((k * s i : ℕ) : ℝ)) * W i +
      ∑ j ∈ G.outNbrs i, ((q : ℝ) * (mMat i j : ℝ) / (k : ℝ)) * W j = 1) :
    let V := roundedDesignVertex r k s
    let N := Fintype.card V
    let H := rdDigraph hq G s k mMat dCell hdCell_le
    N = k * ∑ i : Fin r, s i ∧
    2 ≤ N ∧
    (∀ v : Fin N, H.inDeg v = d) ∧
    (∃ w p : Fin N → ℝ,
      PositiveBinaryEqualizer q H w ∧ PositiveBinaryEqualizer q (binaryReverse H) p ∧
      ∑ v : Fin N, w v = 1 ∧ SatisfiesEqualShare H p) ∧
    (∀ i1 i2 : Fin r,
      dCell i1 + ∑ j ∈ G.outNbrs i1, mMat i1 j * s j ≠
      dCell i2 + ∑ j ∈ G.outNbrs i2, mMat i2 j * s j →
      ¬∃ d0 : ℕ, H.Outregular d0) := by
  intro V N H
  have hN_eq : N = k * ∑ i : Fin r, s i := by
    dsimp [N, V, roundedDesignVertex]
    rw [Fintype.card_sigma]
    simp only [Fintype.card_prod, Fintype.card_fin, ← Finset.mul_sum]
  have hsum_s_pos : 2 ≤ ∑ i : Fin r, s i := by
    calc 2 ≤ r := hr2
      _ = ∑ _i : Fin r, 1 := by simp
      _ ≤ ∑ i : Fin r, s i := Finset.sum_le_sum fun i _ => hs_pos i
  have hN2 : 2 ≤ N := by rw [hN_eq]; nlinarith
  let eV : V ≃ Fin N := rdEquiv r k s
  let vIdx : V → ℕ := rdIdx
  let hvIdx_lt : ∀ u : V, vIdx u < k * s u.1 := rdIdx_lt
  let hvIdx_inj : ∀ u v : V, u.1 = v.1 → vIdx u = vIdx v → u = v := rdIdx_inj hs_pos
  let mkCellV : ∀ (i : Fin r) (a : ℕ), a < k * s i → V := rdMk s hs_pos
  let adjV : V → V → Bool := rdAdj G s k mMat dCell
  have hin_cell_cnt : ∀ (v : V) (i : Fin r),
      (Finset.univ.filter fun u : V => u.1 = i ∧ adjV u v = true).card =
      if i = v.1 then dCell v.1 else if G.adj i v.1 = true then mMat i v.1 * s i else 0 := by
    intro v i
    by_cases hiv : i = v.1
    · subst hiv; rw [ite_eq_left rfl]
      have hlen_pos : 0 < k * s v.1 := Nat.mul_pos (by omega) (hs_pos v.1)
      have hdl : dCell v.1 < k * s v.1 := by nlinarith [hdCell_le v.1, hq]
      have hvv_lt : vIdx v < k * s v.1 := hvIdx_lt v
      refine Finset.card_bij
        (fun u hu => (⟨(vIdx v + k * s v.1 - vIdx u) % (k * s v.1) - 1, by
          obtain ⟨huc, hua⟩ := (Finset.mem_filter.mp hu).2
          dsimp [adjV, rdAdj] at hua; rw [ite_eq_left huc, huc, decide_eq_true_eq] at hua
          dsimp [vIdx]; omega⟩ : Fin (dCell v.1)))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ |>.trans (by simp)
      · intro u1 hu1 u2 hu2 heq
        obtain ⟨h1c, h1a⟩ := (Finset.mem_filter.mp hu1).2
        obtain ⟨h2c, h2a⟩ := (Finset.mem_filter.mp hu2).2
        dsimp [adjV, rdAdj] at h1a h2a
        rw [ite_eq_left h1c, h1c, decide_eq_true_eq] at h1a
        rw [ite_eq_left h2c, h2c, decide_eq_true_eq] at h2a
        have hval := congrArg Fin.val heq; dsimp at hval
        have hmod_eq : (vIdx v + k * s v.1 - vIdx u1) % (k * s v.1) = (vIdx v + k * s v.1 - vIdx u2) % (k * s v.1) := by
          dsimp [vIdx] at *; omega
        have hu1_lt : vIdx u1 < k * s v.1 := h1c ▸ hvIdx_lt u1
        have hu2_lt : vIdx u2 < k * s v.1 := h2c ▸ hvIdx_lt u2
        have hidx_eq : vIdx u1 = vIdx u2 := by
          have hrec : ∀ a : ℕ, a < k * s v.1 →
              (vIdx v + k * s v.1 - (vIdx v + k * s v.1 - a) % (k * s v.1)) % (k * s v.1) = a := by
            intro a ha
            by_cases hle : a ≤ vIdx v
            · rw [show vIdx v + k * s v.1 - a = (vIdx v - a) + k * s v.1 by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega : vIdx v - a < k * s v.1),
                show vIdx v + k * s v.1 - (vIdx v - a) = a + k * s v.1 by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt ha]
            · rw [Nat.mod_eq_of_lt (by omega : vIdx v + k * s v.1 - a < k * s v.1),
                show vIdx v + k * s v.1 - (vIdx v + k * s v.1 - a) = a by omega, Nat.mod_eq_of_lt ha]
          rw [← hrec (vIdx u1) hu1_lt, hmod_eq, hrec (vIdx u2) hu2_lt]
        exact hvIdx_inj u1 u2 (h1c.trans h2c.symm) hidx_eq
      · intro a _
        let d0 := a.val + 1
        let u := mkCellV v.1 ((vIdx v + k * s v.1 - d0) % (k * s v.1)) (Nat.mod_lt _ hlen_pos)
        have hd0_lt : d0 < k * s v.1 := by dsimp [d0]; omega
        have hdiff : (vIdx v + k * s v.1 - vIdx u) % (k * s v.1) = d0 := by
          have hvv_lt' : rdIdx v < k * s v.1 := hvv_lt
          dsimp [vIdx, u, mkCellV]; simp only [rdIdx_mk]
          by_cases hle : d0 ≤ rdIdx v
          · rw [show rdIdx v + k * s v.1 - d0 = (rdIdx v - d0) + k * s v.1 by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : rdIdx v - d0 < k * s v.1),
              show rdIdx v + k * s v.1 - (rdIdx v - d0) = d0 + k * s v.1 by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hd0_lt]
          · rw [Nat.mod_eq_of_lt (by omega : rdIdx v + k * s v.1 - d0 < k * s v.1),
              show rdIdx v + k * s v.1 - (rdIdx v + k * s v.1 - d0) = d0 by omega,
              Nat.mod_eq_of_lt hd0_lt]
        refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, ?_⟩, Fin.ext (by dsimp; rw [hdiff]; rfl)⟩
        have hu1 : u.1 = v.1 := rfl
        dsimp only [adjV, rdAdj]; rw [ite_eq_left hu1, hu1, decide_eq_true_eq]
        change 1 ≤ (vIdx v + k * s v.1 - vIdx u) % (k * s v.1) ∧ (vIdx v + k * s v.1 - vIdx u) % (k * s v.1) ≤ dCell v.1
        rw [hdiff]; dsimp [d0]; omega
    · rw [ite_eq_right hiv]
      by_cases hG : G.adj i v.1 = true
      · rw [ite_eq_left hG]
        have hmk : mMat i v.1 < k := (hm_pos i v.1 hG).2
        have hrec_k : ∀ a : ℕ, a < k → (v.2.1.val + k - (v.2.1.val + k - a) % k) % k = a := by
          intro a ha
          by_cases hle : a ≤ v.2.1.val
          · rw [show v.2.1.val + k - a = (v.2.1.val - a) + k by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : v.2.1.val - a < k),
              show v.2.1.val + k - (v.2.1.val - a) = a + k by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt ha]
          · rw [Nat.mod_eq_of_lt (by omega : v.2.1.val + k - a < k),
              show v.2.1.val + k - (v.2.1.val + k - a) = a by omega, Nat.mod_eq_of_lt ha]
        refine (Finset.card_bij
          (fun u hu =>
            ((⟨(v.2.1.val + k - u.2.1.val) % k, by
              rcases u with ⟨ui, ul, ut⟩
              obtain ⟨rfl, hua⟩ := (Finset.mem_filter.mp hu).2
              dsimp [adjV, rdAdj] at hua; rw [ite_eq_right hiv, ite_eq_left hG, decide_eq_true_eq] at hua
              exact hua⟩ : Fin (mMat i v.1)),
             (⟨u.2.2.val, (Finset.mem_filter.mp hu).2.1 ▸ u.2.2.isLt⟩ : Fin (s i))))
          (fun _ _ => Finset.mem_univ _) ?_ ?_).trans (by simp)
        · rintro ⟨i1, l1, t1⟩ hu1 ⟨i2, l2, t2⟩ hu2 heq
          obtain ⟨rfl, _⟩ := (Finset.mem_filter.mp hu1).2
          obtain ⟨rfl, _⟩ := (Finset.mem_filter.mp hu2).2
          have hmod_eq : (v.2.1.val + k - l1.val) % k = (v.2.1.val + k - l2.val) % k :=
            congrArg (fun p => p.1.val) heq
          have ht_eq : t1.val = t2.val := congrArg (fun p => p.2.val) heq
          have hl_eq : l1.val = l2.val := by
            rw [← hrec_k l1.val l1.isLt, hmod_eq, hrec_k l2.val l2.isLt]
          exact Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext hl_eq) (Fin.ext ht_eq)))
        · rintro ⟨a, b⟩ _
          let u : V := ⟨i, ⟨(v.2.1.val + k - a.val) % k, Nat.mod_lt _ (by omega)⟩, b⟩
          have hdiff : (v.2.1.val + k - u.2.1.val) % k = a.val := hrec_k a.val (lt_trans a.isLt hmk)
          refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, ?_⟩, Prod.ext (Fin.ext hdiff) (Fin.ext rfl)⟩
          dsimp [adjV, rdAdj, u]; rw [ite_eq_right hiv, ite_eq_left hG, decide_eq_true_eq]
          change (v.2.1.val + k - u.2.1.val) % k < mMat i v.1
          rw [hdiff]; exact a.isLt
      · rw [ite_eq_right hG, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        rintro ⟨ui, ul, ut⟩ hu
        obtain ⟨rfl, hua⟩ := (Finset.mem_filter.mp hu).2
        dsimp [adjV, rdAdj] at hua; rw [ite_eq_right hiv, ite_eq_right hG] at hua; cases hua
  have hout_cell_cnt : ∀ (u : V) (j : Fin r),
      (Finset.univ.filter fun v : V => v.1 = j ∧ adjV u v = true).card =
      if u.1 = j then dCell u.1 else if G.adj u.1 j = true then mMat u.1 j * s j else 0 := by
    intro u j
    by_cases huj : u.1 = j
    · subst huj; rw [ite_eq_left rfl]
      have hlen_pos : 0 < k * s u.1 := Nat.mul_pos (by omega) (hs_pos u.1)
      have hdl : dCell u.1 < k * s u.1 := by nlinarith [hdCell_le u.1, hq]
      have huu_lt : vIdx u < k * s u.1 := hvIdx_lt u
      refine (Finset.card_bij
        (fun v hv => (⟨(vIdx v + k * s u.1 - vIdx u) % (k * s u.1) - 1, by
          obtain ⟨hvc, hva⟩ := (Finset.mem_filter.mp hv).2
          dsimp [adjV, rdAdj] at hva; rw [ite_eq_left hvc.symm, decide_eq_true_eq] at hva
          dsimp [vIdx]; omega⟩ : Fin (dCell u.1)))
        (fun _ _ => Finset.mem_univ _) ?_ ?_).trans (by simp)
      · intro v1 hv1 v2 hv2 heq
        obtain ⟨h1c, h1a⟩ := (Finset.mem_filter.mp hv1).2
        obtain ⟨h2c, h2a⟩ := (Finset.mem_filter.mp hv2).2
        dsimp [adjV, rdAdj] at h1a h2a
        rw [ite_eq_left h1c.symm, decide_eq_true_eq] at h1a
        rw [ite_eq_left h2c.symm, decide_eq_true_eq] at h2a
        have hval := congrArg Fin.val heq; dsimp at hval
        have hmod_eq : (vIdx v1 + k * s u.1 - vIdx u) % (k * s u.1) =
            (vIdx v2 + k * s u.1 - vIdx u) % (k * s u.1) := by dsimp [vIdx] at *; omega
        have hv1_lt : vIdx v1 < k * s u.1 := h1c ▸ hvIdx_lt v1
        have hv2_lt : vIdx v2 < k * s u.1 := h2c ▸ hvIdx_lt v2
        have hrec : ∀ a : ℕ, a < k * s u.1 →
            (vIdx u + (a + k * s u.1 - vIdx u) % (k * s u.1)) % (k * s u.1) = a := fun a ha => by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show vIdx u + (a + k * s u.1 - vIdx u) = a + k * s u.1 by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt ha]
        have hidx_eq : vIdx v1 = vIdx v2 := by
          rw [← hrec (vIdx v1) hv1_lt, hmod_eq, hrec (vIdx v2) hv2_lt]
        exact hvIdx_inj v1 v2 (h1c.trans h2c.symm) hidx_eq
      · intro a _
        let d0 := a.val + 1
        let v := mkCellV u.1 ((vIdx u + d0) % (k * s u.1)) (Nat.mod_lt _ hlen_pos)
        have hd0_lt : d0 < k * s u.1 := by dsimp [d0]; omega
        have hdiff : (vIdx v + k * s u.1 - vIdx u) % (k * s u.1) = d0 := by
          have huu_lt' : rdIdx u < k * s u.1 := huu_lt
          dsimp [vIdx, v, mkCellV]; simp only [rdIdx_mk]
          by_cases hsum : rdIdx u + d0 < k * s u.1
          · rw [Nat.mod_eq_of_lt hsum, show rdIdx u + d0 + k * s u.1 - rdIdx u = d0 + k * s u.1 by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hd0_lt]
          · rw [show rdIdx u + d0 = (rdIdx u + d0 - k * s u.1) + k * s u.1 by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : rdIdx u + d0 - k * s u.1 < k * s u.1),
              show rdIdx u + d0 - k * s u.1 + k * s u.1 - rdIdx u = d0 by omega,
              Nat.mod_eq_of_lt hd0_lt]
        refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, ?_⟩, Fin.ext (by dsimp; rw [hdiff]; rfl)⟩
        dsimp only [adjV, rdAdj, v, mkCellV]; simp only [rdMk_fst, ↓reduceIte, decide_eq_true_eq]
        change 1 ≤ (vIdx v + k * s u.1 - vIdx u) % (k * s u.1) ∧ (vIdx v + k * s u.1 - vIdx u) % (k * s u.1) ≤ dCell u.1
        rw [hdiff]; dsimp [d0]; omega
    · rw [ite_eq_right huj]
      by_cases hG : G.adj u.1 j = true
      · rw [ite_eq_left hG]
        have hmk : mMat u.1 j < k := (hm_pos u.1 j hG).2
        have hrec_k : ∀ a : ℕ, a < k → (u.2.1.val + (a + k - u.2.1.val) % k) % k = a := fun a ha => by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show u.2.1.val + (a + k - u.2.1.val) = a + k by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt ha]
        refine (Finset.card_bij
          (fun v hv =>
            ((⟨(v.2.1.val + k - u.2.1.val) % k, by
              rcases v with ⟨vj, vl, vt⟩
              obtain ⟨rfl, hva⟩ := (Finset.mem_filter.mp hv).2
              dsimp [adjV, rdAdj] at hva; rw [ite_eq_right huj, ite_eq_left hG, decide_eq_true_eq] at hva
              exact hva⟩ : Fin (mMat u.1 j)),
             (⟨v.2.2.val, (Finset.mem_filter.mp hv).2.1 ▸ v.2.2.isLt⟩ : Fin (s j))))
          (fun _ _ => Finset.mem_univ _) ?_ ?_).trans (by simp)
        · rintro ⟨j1, l1, t1⟩ hv1 ⟨j2, l2, t2⟩ hv2 heq
          obtain ⟨rfl, _⟩ := (Finset.mem_filter.mp hv1).2
          obtain ⟨rfl, _⟩ := (Finset.mem_filter.mp hv2).2
          have hmod_eq : (l1.val + k - u.2.1.val) % k = (l2.val + k - u.2.1.val) % k :=
            congrArg (fun p => p.1.val) heq
          have ht_eq : t1.val = t2.val := congrArg (fun p => p.2.val) heq
          have hl_eq : l1.val = l2.val := by
            rw [← hrec_k l1.val l1.isLt, hmod_eq, hrec_k l2.val l2.isLt]
          exact Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext hl_eq) (Fin.ext ht_eq)))
        · rintro ⟨a, b⟩ _
          let v : V := ⟨j, ⟨(u.2.1.val + a.val) % k, Nat.mod_lt _ (by omega)⟩, b⟩
          have hdiff : (v.2.1.val + k - u.2.1.val) % k = a.val := by
            dsimp [v]
            have ha_lt : a.val < k := lt_trans a.isLt hmk
            by_cases hsum : u.2.1.val + a.val < k
            · rw [Nat.mod_eq_of_lt hsum, show u.2.1.val + a.val + k - u.2.1.val = a.val + k by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt ha_lt]
            · rw [show u.2.1.val + a.val = (u.2.1.val + a.val - k) + k by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega : u.2.1.val + a.val - k < k),
                show u.2.1.val + a.val - k + k - u.2.1.val = a.val by omega, Nat.mod_eq_of_lt ha_lt]
          refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, ?_⟩, Prod.ext (Fin.ext hdiff) (Fin.ext rfl)⟩
          dsimp [adjV, rdAdj, v]; rw [ite_eq_right huj, ite_eq_left hG, decide_eq_true_eq]
          change (v.2.1.val + k - u.2.1.val) % k < mMat u.1 j
          rw [hdiff]; exact a.isLt
      · rw [ite_eq_right hG, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        rintro ⟨vj, vl, vt⟩ hv
        obtain ⟨rfl, hva⟩ := (Finset.mem_filter.mp hv).2
        dsimp [adjV, rdAdj] at hva; rw [ite_eq_right huj, ite_eq_right hG] at hva; cases hva
  have hH_inDeg : ∀ x : Fin N, H.inDeg x = d := by
    intro x
    let v := eV.symm x
    have hbij : H.inDeg x = (Finset.univ.filter fun u : V => adjV u v = true).card := by
      unfold OrientedDigraph.inDeg OrientedDigraph.inNbrs
      refine Finset.card_bij (fun y _ => eV.symm y)
        (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩)
        (fun y1 _ y2 _ h => eV.symm.injective h)
        (fun u hu => ⟨eV u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          dsimp [H, rdDigraph, eV]; simpa [v, adjV, eV] using (Finset.mem_filter.mp hu).2⟩, by simp⟩)
    have hpart : (Finset.univ.filter fun u : V => adjV u v = true) =
        Finset.univ.biUnion (fun i : Fin r => Finset.univ.filter fun u : V => u.1 = i ∧ adjV u v = true) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun h => ⟨u.1, rfl, h⟩, fun ⟨_, _, h⟩ => h⟩
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin r))
        (fun i => Finset.univ.filter fun u : V => u.1 = i ∧ adjV u v = true) := by
      intro i1 _ i2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      exact hne ((Finset.mem_filter.mp hu1).2.1.symm.trans (Finset.mem_filter.mp hu2).2.1)
    rw [hbij, hpart, Finset.card_biUnion hdisj]
    simp_rw [hin_cell_cnt v]
    have hsplit : (∑ i : Fin r, if i = v.1 then dCell v.1 else if G.adj i v.1 = true then mMat i v.1 * s i else 0) =
        dCell v.1 + ∑ i ∈ G.inNbrs v.1, mMat i v.1 * s i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v.1), ite_eq_left rfl]
      congr 1
      have hterm : ∀ i ∈ Finset.univ.erase v.1,
          (if i = v.1 then dCell v.1 else if G.adj i v.1 = true then mMat i v.1 * s i else 0) =
          if G.adj i v.1 = true then mMat i v.1 * s i else 0 := fun i hi => by
        rw [ite_eq_right (Finset.mem_erase.mp hi).1]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, OrientedDigraph.inNbrs, true_and]
      exact ⟨fun h => h.2, fun h => ⟨fun heq => (by subst heq; rw [G.irrefl] at h; cases h), h⟩⟩
    rw [hsplit, hdCell_eq v.1]
  have hH_outDeg : ∀ u : V, H.outDeg (eV u) = dCell u.1 + ∑ j ∈ G.outNbrs u.1, mMat u.1 j * s j := by
    intro u
    have hbij : H.outDeg (eV u) = (Finset.univ.filter fun v : V => adjV u v = true).card := by
      unfold OrientedDigraph.outDeg OrientedDigraph.outNbrs
      refine Finset.card_bij (fun y _ => eV.symm y)
        (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := (Finset.mem_filter.mp hy).2; dsimp [H, rdDigraph, eV] at this; simpa [adjV, eV] using this⟩)
        (fun y1 _ y2 _ h => eV.symm.injective h)
        (fun v hv => ⟨eV v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          dsimp [H, rdDigraph, eV]; simpa [adjV, eV] using (Finset.mem_filter.mp hv).2⟩, by simp⟩)
    have hpart : (Finset.univ.filter fun v : V => adjV u v = true) =
        Finset.univ.biUnion (fun j : Fin r => Finset.univ.filter fun v : V => v.1 = j ∧ adjV u v = true) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun h => ⟨v.1, rfl, h⟩, fun ⟨_, _, h⟩ => h⟩
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin r))
        (fun j => Finset.univ.filter fun v : V => v.1 = j ∧ adjV u v = true) := by
      intro j1 _ j2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact hne ((Finset.mem_filter.mp hv1).2.1.symm.trans (Finset.mem_filter.mp hv2).2.1)
    rw [hbij, hpart, Finset.card_biUnion hdisj]
    simp_rw [hout_cell_cnt u]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u.1), ite_eq_left rfl]
    congr 1
    have hterm : ∀ j ∈ Finset.univ.erase u.1,
        (if u.1 = j then dCell u.1 else if G.adj u.1 j = true then mMat u.1 j * s j else 0) =
        if G.adj u.1 j = true then mMat u.1 j * s j else 0 := fun j hj => by
      rw [ite_eq_right (Ne.symm (Finset.mem_erase.mp hj).1)]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, OrientedDigraph.outNbrs, true_and]
    exact ⟨fun h => h.2, fun h => ⟨fun heq => (by subst heq; rw [G.irrefl] at h; cases h), h⟩⟩
  let p : Fin N → ℝ := fun _ => 1 / (N : ℝ)
  let w : Fin N → ℝ := fun x => W (eV.symm x).1 / ((k * s (eV.symm x).1 : ℕ) : ℝ)
  have hN_posR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hp_eq : PositiveBinaryEqualizer q (binaryReverse H) p := by
    refine ⟨fun _ => div_pos one_pos hN_posR, fun x => ?_⟩
    unfold binaryRowScore
    change p x + (q : ℝ) * ∑ y ∈ H.inNbrs x, p y = 1
    simp only [p, Finset.sum_const, nsmul_eq_mul]
    have hin_eq : (H.inNbrs x).card = d := hH_inDeg x
    rw [hin_eq]
    have hNR : (1 : ℝ) + (q : ℝ) * (d : ℝ) = (N : ℝ) := by
      have : 1 + q * d = N := by omega
      exact_mod_cast this
    have hNne : (N : ℝ) ≠ 0 := hN_posR.ne'
    field_simp [hNne]; linarith
  have hw_eq : PositiveBinaryEqualizer q H w := by
    refine ⟨fun x => div_pos (hW_pos _) (by exact_mod_cast Nat.mul_pos (by omega) (hs_pos _)), fun x => ?_⟩
    unfold binaryRowScore
    let u := eV.symm x
    have hsum_out : ∑ y ∈ H.outNbrs x, w y =
        (dCell u.1 : ℝ) * (W u.1 / ((k * s u.1 : ℕ) : ℝ)) +
        ∑ j ∈ G.outNbrs u.1, ((mMat u.1 j : ℝ) / (k : ℝ)) * W j := by
      have hbij : ∑ y ∈ H.outNbrs x, w y =
          ∑ v ∈ Finset.univ.filter (fun v : V => adjV u v = true), W v.1 / ((k * s v.1 : ℕ) : ℝ) := by
        refine Finset.sum_bij (fun y _ => eV.symm y)
          (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩)
          (fun y1 _ y2 _ h => eV.symm.injective h)
          (fun v hv => ⟨eV v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            dsimp [H, rdDigraph, eV]; simpa [u, adjV, eV] using (Finset.mem_filter.mp hv).2⟩, by simp⟩)
          (fun _ _ => rfl)
      have hpart : (Finset.univ.filter fun v : V => adjV u v = true) =
          Finset.univ.biUnion (fun j : Fin r => Finset.univ.filter fun v : V => v.1 = j ∧ adjV u v = true) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        exact ⟨fun h => ⟨v.1, rfl, h⟩, fun ⟨_, _, h⟩ => h⟩
      have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin r))
          (fun j => Finset.univ.filter fun v : V => v.1 = j ∧ adjV u v = true) := by
        intro j1 _ j2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        exact hne ((Finset.mem_filter.mp hv1).2.1.symm.trans (Finset.mem_filter.mp hv2).2.1)
      rw [hbij, hpart, Finset.sum_biUnion hdisj]
      have hfib : ∀ j : Fin r,
          ∑ v ∈ Finset.univ.filter (fun v : V => v.1 = j ∧ adjV u v = true), W v.1 / ((k * s v.1 : ℕ) : ℝ) =
          ((Finset.univ.filter fun v : V => v.1 = j ∧ adjV u v = true).card : ℝ) * (W j / ((k * s j : ℕ) : ℝ)) := by
        intro j
        have hcongr : ∑ v ∈ Finset.univ.filter (fun v : V => v.1 = j ∧ adjV u v = true), W v.1 / ((k * s v.1 : ℕ) : ℝ) =
            ∑ _v ∈ Finset.univ.filter (fun v : V => v.1 = j ∧ adjV u v = true), W j / ((k * s j : ℕ) : ℝ) :=
          Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2.1]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      simp_rw [hfib, hout_cell_cnt u]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u.1), ite_eq_left rfl]
      congr 1
      have hterm : ∀ j ∈ Finset.univ.erase u.1,
          ((if u.1 = j then dCell u.1 else if G.adj u.1 j = true then mMat u.1 j * s j else 0 : ℕ) : ℝ) *
            (W j / ((k * s j : ℕ) : ℝ)) =
          if G.adj u.1 j = true then ((mMat u.1 j : ℝ) / (k : ℝ)) * W j else 0 := by
        intro j hj
        rw [ite_eq_right (Ne.symm (Finset.mem_erase.mp hj).1)]
        by_cases hG : G.adj u.1 j = true
        · rw [ite_eq_left hG, ite_eq_left hG]
          push_cast
          have hsj : (s j : ℝ) ≠ 0 := by exact_mod_cast (show s j ≠ 0 by have := hs_pos j; omega)
          have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
          field_simp [hsj, hkR]
        · rw [ite_eq_right hG, ite_eq_right hG]; simp
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, OrientedDigraph.outNbrs, true_and]
      exact ⟨fun h => h.2, fun h => ⟨fun heq => (by subst heq; rw [G.irrefl] at h; cases h), h⟩⟩
    rw [hsum_out]
    have hks : ((k * s u.1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.mul_pos (by omega) (hs_pos u.1)).ne'
    have hmul_sum : (q : ℝ) * ∑ j ∈ G.outNbrs u.1, ((mMat u.1 j : ℝ) / (k : ℝ)) * W j =
        ∑ j ∈ G.outNbrs u.1, ((q : ℝ) * (mMat u.1 j : ℝ) / (k : ℝ)) * W j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    have hhead : w x + (q : ℝ) * ((dCell u.1 : ℝ) * (W u.1 / ((k * s u.1 : ℕ) : ℝ))) =
        ((1 + (q : ℝ) * (dCell u.1 : ℝ)) / ((k * s u.1 : ℕ) : ℝ)) * W u.1 := by
      dsimp [w, u]; field_simp [hks]
    rw [mul_add, ← add_assoc, hhead, hmul_sum, hBW u.1]
  have hw_sum : ∑ x : Fin N, w x = 1 := by
    have hmass := binaryEqualizer_mass hw_eq hp_eq
    have hp_sum : ∑ x : Fin N, p x = 1 := by
      simp only [p, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hNne : (N : ℝ) ≠ 0 := hN_posR.ne'
      field_simp [hNne]
    exact hmass.trans hp_sum
  refine ⟨hN_eq, hN2, hH_inDeg, ⟨w, p, hw_eq, hp_eq, hw_sum, fun _ _ _ => rfl⟩, ?_⟩
  intro i1 i2 hne ⟨d0, hreg⟩
  let u1 : V := ⟨i1, ⟨0, by omega⟩, ⟨0, hs_pos i1⟩⟩
  let u2 : V := ⟨i2, ⟨0, by omega⟩, ⟨0, hs_pos i2⟩⟩
  have h1 : H.outDeg (eV u1) = d0 := hreg (eV u1)
  have h2 : H.outDeg (eV u2) = d0 := hreg (eV u2)
  rw [hH_outDeg u1] at h1; rw [hH_outDeg u2] at h2
  exact hne (h1.trans h2.symm)

private lemma roundedDesign_properties {r q : ℕ} (hq : 2 ≤ q) (G : OrientedDigraph r)
    (hGfree : ¬G.hasDirectedCycleLe q) (hGstr : DATGStrong G) (hr2 : 2 ≤ r)
    (s : Fin r → ℕ) (hs_pos : ∀ i, 1 ≤ s i) (k : ℕ) (hk : 2 ≤ k)
    (d : ℕ) (mMat : Fin r → Fin r → ℕ) (dCell : Fin r → ℕ)
    (hm_pos : ∀ i j, G.adj i j = true → 1 ≤ mMat i j ∧ mMat i j < k)
    (hdCell_ge2 : ∀ j, 2 ≤ dCell j)
    (hdCell_le : ∀ j, q * dCell j + 1 ≤ k * s j)
    (hdCell_eq : ∀ j, dCell j + ∑ i ∈ G.inNbrs j, mMat i j * s i = d)
    (hd_tot : q * d + 1 = k * ∑ i : Fin r, s i)
    (W : Fin r → ℝ) (hW_pos : ∀ i, 0 < W i)
    (hBW : ∀ i : Fin r,
      ((1 + (q : ℝ) * (dCell i : ℝ)) / ((k * s i : ℕ) : ℝ)) * W i +
      ∑ j ∈ G.outNbrs i, ((q : ℝ) * (mMat i j : ℝ) / (k : ℝ)) * W j = 1) :
    let V := roundedDesignVertex r k s
    let N := Fintype.card V
    ∃ H : OrientedDigraph N,
      N = k * ∑ i : Fin r, s i ∧
      2 ≤ N ∧ DATGStrong H ∧ ¬H.hasDirectedCycleLe q ∧
      HasSafeArc q H ∧ BinaryPrime H ∧ CommonSuccConnected H ∧
      (∀ v : Fin N, H.inDeg v = d) ∧
      (∃ w p : Fin N → ℝ,
        PositiveBinaryEqualizer q H w ∧ PositiveBinaryEqualizer q (binaryReverse H) p ∧
        ∑ v : Fin N, w v = 1 ∧ SatisfiesEqualShare H p) ∧
      (∀ i1 i2 : Fin r,
        dCell i1 + ∑ j ∈ G.outNbrs i1, mMat i1 j * s j ≠
        dCell i2 + ∑ j ∈ G.outNbrs i2, mMat i2 j * s j →
        ¬∃ d0 : ℕ, H.Outregular d0) := by
  intro V N
  obtain ⟨hstr, hfree, hsafe, hconn⟩ :=
    roundedDesign_part1 hq G hGfree hGstr hr2 s hs_pos k hk mMat dCell hm_pos hdCell_ge2 hdCell_le
  have hprime :=
    roundedDesign_part2 hq G hGstr s hs_pos k hk mMat dCell hm_pos hdCell_ge2 hdCell_le
  obtain ⟨hN_eq, hN2, hinDeg, hpair, hnonreg⟩ :=
    roundedDesign_part3 hq G hr2 s hs_pos k hk d mMat dCell hm_pos hdCell_le hdCell_eq hd_tot W hW_pos hBW
  exact ⟨rdDigraph hq G s k mMat dCell hdCell_le,
    hN_eq, hN2, hstr, hfree, hsafe, hprime, hconn, hinDeg, hpair, hnonreg⟩

private lemma matrix_inv_pos_open_ball {r : ℕ} (_hr : 0 < r) (A : Matrix (Fin r) (Fin r) ℝ)
    (hdet : A.det ≠ 0) (hw : ∀ i : Fin r, 0 < (A⁻¹.mulVec (fun _ => 1)) i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ B : Matrix (Fin r) (Fin r) ℝ,
      (∀ i j : Fin r, |B i j - A i j| < ε) →
      B.det ≠ 0 ∧ ∀ i : Fin r, 0 < (B⁻¹.mulVec (fun _ => 1)) i := by
  let toM : (Fin r × Fin r → ℝ) → Matrix (Fin r) (Fin r) ℝ := fun f => Matrix.of fun i j => f (i, j)
  have htoM_cont : Continuous toM := continuous_matrix fun i j => continuous_apply (i, j)
  have hdet_cont : Continuous (fun B : Matrix (Fin r) (Fin r) ℝ => B.det) := by
    have hdef : (fun B : Matrix (Fin r) (Fin r) ℝ => B.det) =
        fun B => ∑ σ : Equiv.Perm (Fin r), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin r, B (σ i) i := by
      funext B; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    rw [hdef]
    exact continuous_finsetSum _ fun σ _ => continuous_const.mul
      (continuous_finsetProd _ fun i _ => (continuous_apply i).comp (continuous_apply (σ i)))
  have hadj_cont : ∀ i j : Fin r, Continuous (fun B : Matrix (Fin r) (Fin r) ℝ => B.adjugate i j) := by
    intro i j
    have hdef : (fun B : Matrix (Fin r) (Fin r) ℝ => B.adjugate i j) =
        fun B => (B.updateRow j (Pi.single i (1 : ℝ))).det := by
      funext B; exact Matrix.adjugate_apply B i j
    rw [hdef]
    refine hdet_cont.comp (continuous_matrix fun a b => ?_)
    by_cases haj : a = j
    · subst haj; simp [Matrix.updateRow_self]; exact continuous_const
    · simp [Matrix.updateRow_ne haj]; exact (continuous_apply b).comp (continuous_apply a)
  have hopen : IsOpen {B : Matrix (Fin r) (Fin r) ℝ |
      B.det ≠ 0 ∧ ∀ i : Fin r, 0 < (B⁻¹.mulVec (fun _ => 1)) i} := by
    have h1 : IsOpen {B : Matrix (Fin r) (Fin r) ℝ | B.det ≠ 0} :=
      isOpen_ne.preimage hdet_cont
    have h2 : ∀ i : Fin r, ∀ B ∈ {B : Matrix (Fin r) (Fin r) ℝ |
        B.det ≠ 0 ∧ ∀ i : Fin r, 0 < (B⁻¹.mulVec (fun _ => 1)) i},
        ∀ᶠ C in nhds B, 0 < (C⁻¹.mulVec (fun _ => 1)) i := by
      intro i B hB
      have hcontB : ContinuousAt (fun C : Matrix (Fin r) (Fin r) ℝ => (C⁻¹.mulVec (fun _ => 1)) i) B := by
        have hdef : (fun C : Matrix (Fin r) (Fin r) ℝ => (C⁻¹.mulVec (fun _ => 1)) i) =
            fun C => (C.det)⁻¹ * ∑ j : Fin r, C.adjugate i j := by
          funext C; rw [Matrix.inv_def, Matrix.mulVec, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by simp [Ring.inverse_eq_inv', smul_eq_mul]
        rw [hdef]
        exact (hdet_cont.continuousAt.inv₀ hB.1).mul
          (continuous_finsetSum _ fun j _ => hadj_cont i j).continuousAt
      exact hcontB.eventually (Ioi_mem_nhds (hB.2 i))
    rw [isOpen_iff_eventually]
    intro B hB
    have hev1 : ∀ᶠ C in nhds B, C.det ≠ 0 := h1.mem_nhds hB.1
    have hev2 : ∀ᶠ C in nhds B, ∀ i : Fin r, 0 < (C⁻¹.mulVec (fun _ => 1)) i :=
      Filter.eventually_all.mpr fun i => h2 i B hB
    exact hev1.and hev2
  have hopen_fn : IsOpen (toM ⁻¹' {B : Matrix (Fin r) (Fin r) ℝ |
      B.det ≠ 0 ∧ ∀ i : Fin r, 0 < (B⁻¹.mulVec (fun _ => 1)) i}) := hopen.preimage htoM_cont
  have hmem : (fun p : Fin r × Fin r => A p.1 p.2) ∈ toM ⁻¹' {B : Matrix (Fin r) (Fin r) ℝ |
      B.det ≠ 0 ∧ ∀ i : Fin r, 0 < (B⁻¹.mulVec (fun _ => 1)) i} := ⟨hdet, hw⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen_fn _ hmem
  refine ⟨ε, hε, fun B hB => hball (a := fun p : Fin r × Fin r => B p.1 p.2) ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hε]
  rintro ⟨i, j⟩
  simpa [Real.norm_eq_abs] using hB i j

private lemma minimalFailure_good_mMat {r q : ℕ} (hq : 2 ≤ q) (G : OrientedDigraph r)
    (hr_pos : 0 < r) (c0 δc c1 : ℝ) (hc1_eq : c1 = c0 + δc)
    (hδc_pos : 0 < δc) (hc1_pos : 0 < c1) (hc1_lt1 : c1 < 1)
    (p : Fin r → ℝ) (_hp_pos : ∀ i, 0 < p i)
    (hKp_eq : ∀ j : Fin r, p j + (q : ℝ) * c0 * ∑ i ∈ G.inNbrs j, p i = 1)
    (pMin inMin η ε thresh_ρ thresh_k : ℝ)
    (hpMin_pos : 0 < pMin) (hpMin_le : ∀ i, pMin ≤ p i) (hpMin_le1 : pMin ≤ 1)
    (hin_pos : ∀ j, 0 < ∑ i ∈ G.inNbrs j, p i) (hin_le1 : ∀ j, ∑ i ∈ G.inNbrs j, p i ≤ 1)
    (hinMin_le : ∀ j, inMin ≤ ∑ i ∈ G.inNbrs j, p i)
    (hη_eq : η = (q : ℝ) * δc * inMin) (hη_pos : 0 < η) (hε_pos : 0 < ε)
    (hqδc_p : (q : ℝ) * δc ≤ pMin / 4) (hqδc_ε : (q : ℝ) * δc ≤ pMin * ε / 8)
    (hthresh_ρ_eq : thresh_ρ = min (pMin / 4) (min (η / (2 * (1 + (q : ℝ) * (r : ℝ))))
      (pMin ^ 2 * ε / (16 * (1 + (q : ℝ) * (r : ℝ))))))
    (hthresh_k_eq : thresh_k = min (c1 / 4) (min ((1 - c1) / 4) (min (η / (2 * (q : ℝ) * (r : ℝ)))
      (min (pMin / (4 * (q : ℝ) * (r : ℝ))) (min (ε / (4 * (q : ℝ))) (pMin ^ 2 * ε / (16 * (q : ℝ) * (r : ℝ))))))))
    (hthresh_ρ_pos : 0 < thresh_ρ) (hthresh_k_pos : 0 < thresh_k)
    (hball : ∀ B : Matrix (Fin r) (Fin r) ℝ,
      (∀ i j : Fin r, |B i j - ((1 : Matrix (Fin r) (Fin r) ℝ) + ((q : ℝ) * c0) • G.adjMat) i j| < ε) →
      B.det ≠ 0 ∧ ∀ i : Fin r, 0 < (B⁻¹.mulVec (fun _ => 1)) i)
    (s : Fin r → ℕ) (S : ℕ) (hS_def : S = ∑ i : Fin r, s i)
    (hs_pos : ∀ i, 1 ≤ s i) (hS_posR : (0 : ℝ) < (S : ℝ))
    (hs_approx : ∀ i : Fin r, |(s i : ℝ) / (S : ℝ) - p i| < thresh_ρ)
    (k d m0 : ℕ) (hk_posR : (0 : ℝ) < (k : ℝ))
    (h2_div_k : 2 / (k : ℝ) < thresh_k)
    (hk_N_big : 12 * (q : ℝ) / pMin < (k : ℝ) * (S : ℝ))
    (hd_tot : q * d + 1 = k * S)
    (hm0_bounds : c1 * (k : ℝ) - 1 < (m0 : ℝ) ∧ (m0 : ℝ) ≤ c1 * (k : ℝ))
    (hm0_ge1 : 1 ≤ m0) (hm0_lt : m0 + 1 < k)
    (mMat : Fin r → Fin r → ℕ) (hm_rng : ∀ i j, m0 ≤ mMat i j ∧ mMat i j ≤ m0 + 1) :
    let dCell : Fin r → ℕ := fun j => d - ∑ i ∈ G.inNbrs j, mMat i j * s i
    (∀ i j, G.adj i j = true → 1 ≤ mMat i j ∧ mMat i j < k) ∧
    (∀ j, 2 ≤ dCell j) ∧
    (∀ j, q * dCell j + 1 ≤ k * s j) ∧
    (∀ j, dCell j + ∑ i ∈ G.inNbrs j, mMat i j * s i = d) ∧
    (∃ W : Fin r → ℝ, (∀ i, 0 < W i) ∧
      ∀ i : Fin r,
        ((1 + (q : ℝ) * (dCell i : ℝ)) / ((k * s i : ℕ) : ℝ)) * W i +
        ∑ j ∈ G.outNbrs i, ((q : ℝ) * (mMat i j : ℝ) / (k : ℝ)) * W j = 1) := by
  intro dCell
  let K0 : Matrix (Fin r) (Fin r) ℝ := (1 : Matrix (Fin r) (Fin r) ℝ) + ((q : ℝ) * c0) • G.adjMat
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hm_pos : ∀ i j, G.adj i j = true → 1 ≤ mMat i j ∧ mMat i j < k := fun i j _ => by
    have := hm_rng i j; omega
  have hm_approx : ∀ i j : Fin r, |(mMat i j : ℝ) / (k : ℝ) - c1| < thresh_k := fun i j => by
    have ⟨h1, h2⟩ := hm_rng i j
    have h1R : (m0 : ℝ) ≤ (mMat i j : ℝ) := Nat.cast_le.mpr h1
    have h2R : (mMat i j : ℝ) ≤ (m0 : ℝ) + 1 := by exact_mod_cast h2
    have hdiff : |(mMat i j : ℝ) / (k : ℝ) - c1| ≤ 1 / (k : ℝ) := by
      have heq : (mMat i j : ℝ) / (k : ℝ) - c1 = ((mMat i j : ℝ) - c1 * (k : ℝ)) / (k : ℝ) := by
        field_simp [hk_posR.ne']
      rw [heq, abs_div, abs_of_pos hk_posR, div_le_div_iff_of_pos_right hk_posR, abs_le]
      exact ⟨by linarith, by linarith⟩
    have hlt : 1 / (k : ℝ) < 2 / (k : ℝ) := by
      rw [div_lt_div_iff_of_pos_right hk_posR]; norm_num
    exact lt_of_le_of_lt (hdiff.trans hlt.le) h2_div_k
  have hterm_approx : ∀ (j : Fin r) (i : Fin r),
      |((mMat i j : ℝ) / (k : ℝ)) * ((s i : ℝ) / (S : ℝ)) - c1 * p i| < thresh_k + thresh_ρ := by
    intro j i
    have htri : ((mMat i j : ℝ) / (k : ℝ)) * ((s i : ℝ) / (S : ℝ)) - c1 * p i =
        ((mMat i j : ℝ) / (k : ℝ) - c1) * ((s i : ℝ) / (S : ℝ)) + c1 * ((s i : ℝ) / (S : ℝ) - p i) := by ring
    rw [htri]
    have hs_le1 : (s i : ℝ) / (S : ℝ) ≤ 1 := by
      rw [div_le_one hS_posR]
      have : s i ≤ S := by rw [hS_def]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      exact_mod_cast this
    have hs_nn : 0 ≤ (s i : ℝ) / (S : ℝ) := div_nonneg (Nat.cast_nonneg _) hS_posR.le
    have h1 : |((mMat i j : ℝ) / (k : ℝ) - c1) * ((s i : ℝ) / (S : ℝ))| < thresh_k := by
      rw [abs_mul, abs_of_nonneg hs_nn]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) hs_le1) (hm_approx i j)
    have h2 : |c1 * ((s i : ℝ) / (S : ℝ) - p i)| < thresh_ρ := by
      rw [abs_mul, abs_of_pos hc1_pos]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hc1_lt1.le) (hs_approx i)
    calc |((mMat i j : ℝ) / (k : ℝ) - c1) * ((s i : ℝ) / (S : ℝ)) + c1 * ((s i : ℝ) / (S : ℝ) - p i)|
        ≤ |((mMat i j : ℝ) / (k : ℝ) - c1) * ((s i : ℝ) / (S : ℝ))| + |c1 * ((s i : ℝ) / (S : ℝ) - p i)| := abs_add_le _ _
      _ < thresh_k + thresh_ρ := add_lt_add h1 h2
  have hsum_approx : ∀ j : Fin r,
      |∑ i ∈ G.inNbrs j, ((mMat i j : ℝ) / (k : ℝ)) * ((s i : ℝ) / (S : ℝ)) -
        c1 * ∑ i ∈ G.inNbrs j, p i| ≤ (r : ℝ) * (thresh_k + thresh_ρ) := by
    intro j
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc |∑ i ∈ G.inNbrs j, (((mMat i j : ℝ) / (k : ℝ)) * ((s i : ℝ) / (S : ℝ)) - c1 * p i)|
        ≤ ∑ i ∈ G.inNbrs j, |((mMat i j : ℝ) / (k : ℝ)) * ((s i : ℝ) / (S : ℝ)) - c1 * p i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ G.inNbrs j, (thresh_k + thresh_ρ) := Finset.sum_le_sum fun i _ => (hterm_approx j i).le
      _ = ((G.inNbrs j).card : ℝ) * (thresh_k + thresh_ρ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (r : ℝ) * (thresh_k + thresh_ρ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          have : (G.inNbrs j).card ≤ r := by
            have := Finset.card_le_univ (G.inNbrs j); simpa using this
          exact_mod_cast this
  have hqr_err_p : (q : ℝ) * (r : ℝ) * (thresh_k + thresh_ρ) ≤ pMin / 2 := by
    have hk1 : thresh_k ≤ pMin / (4 * (q : ℝ) * (r : ℝ)) := by
      rw [hthresh_k_eq]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hη_le : η ≤ pMin / 4 := by
      have hin1 : inMin ≤ 1 := (hinMin_le ⟨0, hr_pos⟩).trans (hin_le1 _)
      rw [hη_eq]; exact (mul_le_of_le_one_right (mul_nonneg hq_pos.le hδc_pos.le) hin1).trans hqδc_p
    have hρ2 : thresh_ρ ≤ η / (2 * (1 + (q : ℝ) * (r : ℝ))) := by
      rw [hthresh_ρ_eq]; exact (min_le_right _ _).trans (min_le_left _ _)
    have hqr_pos : (0 : ℝ) < (q : ℝ) * (r : ℝ) := by positivity
    have h1 : (q : ℝ) * (r : ℝ) * thresh_k ≤ pMin / 4 := by
      have hmul := mul_le_mul_of_nonneg_left hk1 hqr_pos.le
      have hne : (q : ℝ) * (r : ℝ) ≠ 0 := hqr_pos.ne'
      have heq : (q : ℝ) * (r : ℝ) * (pMin / (4 * (q : ℝ) * (r : ℝ))) = pMin / 4 := by field_simp [hne]
      linarith only [hmul, heq]
    have h2 : (q : ℝ) * (r : ℝ) * thresh_ρ ≤ pMin / 4 := by
      have hdenom_pos : (0 : ℝ) < 2 * (1 + (q : ℝ) * (r : ℝ)) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hρ2 hqr_pos.le
      have hle1 : (q : ℝ) * (r : ℝ) * (η / (2 * (1 + (q : ℝ) * (r : ℝ)))) ≤ η / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ hdenom_pos (by norm_num : (0 : ℝ) < 2)]
        nlinarith only [hη_pos]
      linarith only [hmul, hle1, hη_le, hη_pos]
    linarith only [h1, h2]
  have hsum_in_le : ∀ j : Fin r, 2 + ∑ i ∈ G.inNbrs j, mMat i j * s i ≤ d := by
    intro j
    have hR : ((2 + ∑ i ∈ G.inNbrs j, mMat i j * s i : ℕ) : ℝ) ≤ (d : ℝ) := by
      have hqN : (q : ℝ) * (d : ℝ) + 1 = (k : ℝ) * (S : ℝ) := by exact_mod_cast hd_tot
      have hsum_cast : (∑ i ∈ G.inNbrs j, (mMat i j * s i : ℕ) : ℝ) / ((k : ℝ) * (S : ℝ)) =
          ∑ i ∈ G.inNbrs j, ((mMat i j : ℝ) / (k : ℝ)) * ((s i : ℝ) / (S : ℝ)) := by
        push_cast; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by ring
      have h1 := (abs_le.mp (hsum_approx j)).2
      have h2 : (q : ℝ) * (c1 * ∑ i ∈ G.inNbrs j, p i) ≤ 1 - 3 * pMin / 4 := by
        have hK := hKp_eq j
        have hc1_exp : (q : ℝ) * (c1 * ∑ i ∈ G.inNbrs j, p i) =
            (1 - p j) + (q : ℝ) * δc * ∑ i ∈ G.inNbrs j, p i := by rw [hc1_eq]; linarith only [hK]
        have hpj := hpMin_le j
        have hinj := hin_le1 j
        have hprod : (q : ℝ) * δc * ∑ i ∈ G.inNbrs j, p i ≤ pMin / 4 :=
          (mul_le_of_le_one_right (mul_nonneg hq_pos.le hδc_pos.le) hinj).trans hqδc_p
        linarith only [hc1_exp, hpj, hprod]
      have h3 : (q : ℝ) * ((∑ i ∈ G.inNbrs j, (mMat i j * s i : ℕ) : ℝ) / ((k : ℝ) * (S : ℝ))) ≤
          1 - pMin / 4 := by
        rw [hsum_cast]
        have h1q := mul_le_mul_of_nonneg_left h1 hq_pos.le
        linarith only [h1q, h2, hqr_err_p]
      have hkS_pos : (0 : ℝ) < (k : ℝ) * (S : ℝ) := mul_pos hk_posR hS_posR
      have h4 : (q : ℝ) * (∑ i ∈ G.inNbrs j, (mMat i j * s i : ℕ) : ℝ) ≤
          (1 - pMin / 4) * ((k : ℝ) * (S : ℝ)) := by
        have := mul_le_mul_of_nonneg_right h3 hkS_pos.le
        rwa [mul_assoc, div_mul_cancel₀ _ hkS_pos.ne'] at this
      have h5 : (2 : ℝ) * (q : ℝ) + 1 ≤ (pMin / 4) * ((k : ℝ) * (S : ℝ)) := by
        have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        have hlt := (div_lt_iff₀ hpMin_pos).mp hk_N_big
        linarith only [hq2, hlt]
      have h6 : (q : ℝ) * ((2 : ℝ) + (∑ i ∈ G.inNbrs j, (mMat i j * s i : ℕ) : ℝ)) ≤ (q : ℝ) * (d : ℝ) := by
        linarith only [hqN, h4, h5]
      have h7 := le_of_mul_le_mul_left h6 hq_pos
      simpa [Nat.cast_add, Nat.cast_sum, Nat.cast_mul] using h7
    exact_mod_cast hR
  have hdCell_ge2 : ∀ j : Fin r, 2 ≤ dCell j := fun j => by dsimp [dCell]; have := hsum_in_le j; omega
  have hdCell_eq : ∀ j : Fin r, dCell j + ∑ i ∈ G.inNbrs j, mMat i j * s i = d := fun j => by
    dsimp [dCell]; have := hsum_in_le j; omega
  have hdCell_le : ∀ j : Fin r, q * dCell j + 1 ≤ k * s j := by
    intro j
    have hR : ((q * dCell j + 1 : ℕ) : ℝ) ≤ ((k * s j : ℕ) : ℝ) := by
      have hqN : (q : ℝ) * (d : ℝ) + 1 = (k : ℝ) * (S : ℝ) := by exact_mod_cast hd_tot
      have hd_sub : (dCell j : ℝ) + ∑ i ∈ G.inNbrs j, (mMat i j : ℝ) * (s i : ℝ) = (d : ℝ) := by
        have := hdCell_eq j; exact_mod_cast this
      have hsum_cast : (∑ i ∈ G.inNbrs j, (mMat i j : ℝ) * (s i : ℝ)) / ((k : ℝ) * (S : ℝ)) =
          ∑ i ∈ G.inNbrs j, ((mMat i j : ℝ) / (k : ℝ)) * ((s i : ℝ) / (S : ℝ)) := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by ring
      have h1 := (abs_le.mp (hsum_approx j)).1
      have h2 := (abs_le.mp (hs_approx j).le).1
      have h3 : 1 + η ≤ p j + (q : ℝ) * c1 * ∑ i ∈ G.inNbrs j, p i := by
        have hK := hKp_eq j
        have hinj := hinMin_le j
        have hmul := mul_le_mul_of_nonneg_left hinj (mul_nonneg hq_pos.le hδc_pos.le)
        rw [hc1_eq, hη_eq]; linarith only [hK, hmul]
      have h4 : thresh_ρ + (q : ℝ) * (r : ℝ) * (thresh_k + thresh_ρ) ≤ η := by
        have hk_η : thresh_k ≤ η / (2 * (q : ℝ) * (r : ℝ)) := by
          rw [hthresh_k_eq]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
        have hρ_η : thresh_ρ ≤ η / (2 * (1 + (q : ℝ) * (r : ℝ))) := by
          rw [hthresh_ρ_eq]; exact (min_le_right _ _).trans (min_le_left _ _)
        have hqr_pos : (0 : ℝ) < (q : ℝ) * (r : ℝ) := by positivity
        have ha : (q : ℝ) * (r : ℝ) * thresh_k ≤ η / 2 := by
          have hmul := mul_le_mul_of_nonneg_left hk_η hqr_pos.le
          have heq : (q : ℝ) * (r : ℝ) * (η / (2 * (q : ℝ) * (r : ℝ))) = η / 2 := by
            have hne : (q : ℝ) * (r : ℝ) ≠ 0 := hqr_pos.ne'; field_simp [hne]
          linarith only [hmul, heq]
        have hb : (1 + (q : ℝ) * (r : ℝ)) * thresh_ρ ≤ η / 2 := by
          have hpos1 : (0 : ℝ) < 1 + (q : ℝ) * (r : ℝ) := by positivity
          have hmul := mul_le_mul_of_nonneg_left hρ_η hpos1.le
          have heq : (1 + (q : ℝ) * (r : ℝ)) * (η / (2 * (1 + (q : ℝ) * (r : ℝ)))) = η / 2 := by
            field_simp [hpos1.ne']
          linarith only [hmul, heq]
        linarith only [ha, hb]
      have h5 : 1 ≤ (s j : ℝ) / (S : ℝ) +
          (q : ℝ) * ((∑ i ∈ G.inNbrs j, (mMat i j : ℝ) * (s i : ℝ)) / ((k : ℝ) * (S : ℝ))) := by
        rw [hsum_cast]
        have h1q := mul_le_mul_of_nonneg_left h1 hq_pos.le
        linarith only [h1q, h2, h3, h4]
      have hkS_pos : (0 : ℝ) < (k : ℝ) * (S : ℝ) := mul_pos hk_posR hS_posR
      have h6 := mul_le_mul_of_nonneg_right h5 hkS_pos.le
      have h7 : ((s j : ℝ) / (S : ℝ) +
          (q : ℝ) * ((∑ i ∈ G.inNbrs j, (mMat i j : ℝ) * (s i : ℝ)) / ((k : ℝ) * (S : ℝ)))) *
          ((k : ℝ) * (S : ℝ)) =
          (k : ℝ) * (s j : ℝ) + (q : ℝ) * ∑ i ∈ G.inNbrs j, (mMat i j : ℝ) * (s i : ℝ) := by
        field_simp [hS_posR.ne', hk_posR.ne']
      rw [one_mul, h7] at h6
      push_cast; nlinarith only [hqN, hd_sub, h6]
    exact_mod_cast hR
  let B : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i j =>
    if i = j then (1 + (q : ℝ) * (dCell i : ℝ)) / ((k * s i : ℕ) : ℝ)
    else if G.adj i j = true then (q : ℝ) * (mMat i j : ℝ) / (k : ℝ)
    else 0
  have hB_close : ∀ i j : Fin r, |B i j - K0 i j| < ε := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have hK_ii : K0 i i = 1 := by
        dsimp [K0, OrientedDigraph.adjMat]; simp [G.irrefl i]
      have hB_ii : B i i = (1 - (q : ℝ) * ∑ a ∈ G.inNbrs i,
          ((mMat a i : ℝ) / (k : ℝ)) * ((s a : ℝ) / (S : ℝ))) / ((s i : ℝ) / (S : ℝ)) := by
        dsimp [B]; rw [ite_eq_left rfl]
        have hqN : (q : ℝ) * (d : ℝ) + 1 = (k : ℝ) * (S : ℝ) := by exact_mod_cast hd_tot
        have hd_sub : (dCell i : ℝ) + ∑ a ∈ G.inNbrs i, (mMat a i : ℝ) * (s a : ℝ) = (d : ℝ) := by
          have := hdCell_eq i; exact_mod_cast this
        have hnum : 1 + (q : ℝ) * (dCell i : ℝ) =
            (k : ℝ) * (S : ℝ) - (q : ℝ) * ∑ a ∈ G.inNbrs i, (mMat a i : ℝ) * (s a : ℝ) := by
          linear_combination hqN + (q : ℝ) * hd_sub
        rw [hnum]
        have hsi_pos : (0 : ℝ) < (s i : ℝ) := by exact_mod_cast (hs_pos i)
        push_cast
        have hsum_r : (q : ℝ) * ∑ a ∈ G.inNbrs i, ((mMat a i : ℝ) / (k : ℝ)) * ((s a : ℝ) / (S : ℝ)) =
            ((q : ℝ) * ∑ a ∈ G.inNbrs i, (mMat a i : ℝ) * (s a : ℝ)) / ((k : ℝ) * (S : ℝ)) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun a _ => by ring
        rw [hsum_r]
        field_simp [hk_posR.ne', hS_posR.ne', hsi_pos.ne']
      rw [hB_ii, hK_ii]
      have hsi_ge : pMin / 2 ≤ (s i : ℝ) / (S : ℝ) := by
        have h1 := (abs_le.mp (hs_approx i).le).1
        have h2 : thresh_ρ ≤ pMin / 4 := by rw [hthresh_ρ_eq]; exact min_le_left _ _
        have h3 := hpMin_le i
        linarith only [h1, h2, h3, hpMin_pos]
      have hsi_pos : 0 < (s i : ℝ) / (S : ℝ) := lt_of_lt_of_le (by linarith only [hpMin_pos]) hsi_ge
      have hsub_eq : (1 - (q : ℝ) * ∑ a ∈ G.inNbrs i, ((mMat a i : ℝ) / (k : ℝ)) * ((s a : ℝ) / (S : ℝ))) /
            ((s i : ℝ) / (S : ℝ)) - 1 =
          ((p i - (s i : ℝ) / (S : ℝ)) +
            ((q : ℝ) * (c1 * ∑ a ∈ G.inNbrs i, p a - ∑ a ∈ G.inNbrs i, ((mMat a i : ℝ) / (k : ℝ)) * ((s a : ℝ) / (S : ℝ)))) -
            (q : ℝ) * δc * ∑ a ∈ G.inNbrs i, p a) / ((s i : ℝ) / (S : ℝ)) := by
        have hK := hKp_eq i
        rw [div_sub_one hsi_pos.ne']
        congr 1
        rw [hc1_eq]; linear_combination -hK
      rw [hsub_eq, abs_div, abs_of_pos hsi_pos]
      have hnum_lt : |(p i - (s i : ℝ) / (S : ℝ)) +
          ((q : ℝ) * (c1 * ∑ a ∈ G.inNbrs i, p a - ∑ a ∈ G.inNbrs i, ((mMat a i : ℝ) / (k : ℝ)) * ((s a : ℝ) / (S : ℝ)))) -
          (q : ℝ) * δc * ∑ a ∈ G.inNbrs i, p a| < (pMin / 2) * ε := by
        have hA : |p i - (s i : ℝ) / (S : ℝ)| < thresh_ρ := by rw [abs_sub_comm]; exact hs_approx i
        have hB' : |(q : ℝ) * (c1 * ∑ a ∈ G.inNbrs i, p a -
            ∑ a ∈ G.inNbrs i, ((mMat a i : ℝ) / (k : ℝ)) * ((s a : ℝ) / (S : ℝ)))| ≤
            (q : ℝ) * (r : ℝ) * (thresh_k + thresh_ρ) := by
          rw [abs_mul, abs_of_pos hq_pos, abs_sub_comm]
          have := mul_le_mul_of_nonneg_left (hsum_approx i) hq_pos.le
          linarith only [this]
        have hC' : |(q : ℝ) * δc * ∑ a ∈ G.inNbrs i, p a| ≤ pMin * ε / 8 := by
          rw [abs_of_nonneg (mul_nonneg (mul_nonneg hq_pos.le hδc_pos.le) (hin_pos i).le)]
          exact (mul_le_of_le_one_right (mul_nonneg hq_pos.le hδc_pos.le) (hin_le1 i)).trans hqδc_ε
        have hρ_ε : (1 + (q : ℝ) * (r : ℝ)) * thresh_ρ ≤ pMin * ε / 16 := by
          have hρ_b : thresh_ρ ≤ pMin ^ 2 * ε / (16 * (1 + (q : ℝ) * (r : ℝ))) := by
            rw [hthresh_ρ_eq]; exact (min_le_right _ _).trans (min_le_right _ _)
          have hpos1 : (0 : ℝ) < 1 + (q : ℝ) * (r : ℝ) := by positivity
          have hmul := mul_le_mul_of_nonneg_left hρ_b hpos1.le
          have heq : (1 + (q : ℝ) * (r : ℝ)) * (pMin ^ 2 * ε / (16 * (1 + (q : ℝ) * (r : ℝ)))) =
              pMin ^ 2 * ε / 16 := by field_simp [hpos1.ne']
          have hp2 : pMin ^ 2 ≤ pMin := by nlinarith only [hpMin_pos, hpMin_le1]
          have hp2ε : pMin ^ 2 * ε / 16 ≤ pMin * ε / 16 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hp2 hε_pos.le) (by norm_num)
          linarith only [hmul, heq, hp2ε]
        have hk_ε : (q : ℝ) * (r : ℝ) * thresh_k ≤ pMin * ε / 16 := by
          have hk_b : thresh_k ≤ pMin ^ 2 * ε / (16 * (q : ℝ) * (r : ℝ)) := by
            rw [hthresh_k_eq]
            exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
              ((min_le_right _ _).trans (min_le_right _ _))))
          have hqr_pos : (0 : ℝ) < (q : ℝ) * (r : ℝ) := by positivity
          have hmul := mul_le_mul_of_nonneg_left hk_b hqr_pos.le
          have heq : (q : ℝ) * (r : ℝ) * (pMin ^ 2 * ε / (16 * (q : ℝ) * (r : ℝ))) =
              pMin ^ 2 * ε / 16 := by field_simp [hqr_pos.ne']
          have hp2 : pMin ^ 2 ≤ pMin := by nlinarith only [hpMin_pos, hpMin_le1]
          have hp2ε : pMin ^ 2 * ε / 16 ≤ pMin * ε / 16 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hp2 hε_pos.le) (by norm_num)
          linarith only [hmul, heq, hp2ε]
        have htri1 : |(p i - (s i : ℝ) / (S : ℝ)) +
            ((q : ℝ) * (c1 * ∑ a ∈ G.inNbrs i, p a - ∑ a ∈ G.inNbrs i, ((mMat a i : ℝ) / (k : ℝ)) * ((s a : ℝ) / (S : ℝ)))) -
            (q : ℝ) * δc * ∑ a ∈ G.inNbrs i, p a| ≤
            |p i - (s i : ℝ) / (S : ℝ)| +
            |(q : ℝ) * (c1 * ∑ a ∈ G.inNbrs i, p a - ∑ a ∈ G.inNbrs i, ((mMat a i : ℝ) / (k : ℝ)) * ((s a : ℝ) / (S : ℝ)))| +
            |(q : ℝ) * δc * ∑ a ∈ G.inNbrs i, p a| := by
          calc _ ≤ |(p i - (s i : ℝ) / (S : ℝ)) +
                ((q : ℝ) * (c1 * ∑ a ∈ G.inNbrs i, p a - ∑ a ∈ G.inNbrs i, ((mMat a i : ℝ) / (k : ℝ)) * ((s a : ℝ) / (S : ℝ))))| +
                |(q : ℝ) * δc * ∑ a ∈ G.inNbrs i, p a| := abs_sub _ _
            _ ≤ _ := add_le_add (abs_add_le _ _) le_rfl
        have hpε_pos : 0 < pMin * ε := mul_pos hpMin_pos hε_pos
        linarith only [htri1, hA, hB', hC', hρ_ε, hk_ε, hpε_pos]
      rw [div_lt_iff₀ hsi_pos]
      have hmul_ε : (pMin / 2) * ε ≤ ((s i : ℝ) / (S : ℝ)) * ε :=
        mul_le_mul_of_nonneg_right hsi_ge hε_pos.le
      linarith only [hnum_lt, hmul_ε]
    · dsimp [B, K0, OrientedDigraph.adjMat]
      rw [ite_eq_right hij]
      simp only [Matrix.one_apply, hij, ↓reduceIte, zero_add]
      by_cases hG : G.adj i j = true
      · rw [ite_eq_left hG, ite_eq_left hG, mul_one]
        have h1 : (q : ℝ) * (mMat i j : ℝ) / (k : ℝ) - (q : ℝ) * c0 =
            (q : ℝ) * ((mMat i j : ℝ) / (k : ℝ) - c1) + (q : ℝ) * δc := by rw [hc1_eq]; ring
        rw [h1]
        have h2 : |(q : ℝ) * ((mMat i j : ℝ) / (k : ℝ) - c1)| < (q : ℝ) * thresh_k := by
          rw [abs_mul, abs_of_pos hq_pos]
          exact mul_lt_mul_of_pos_left (hm_approx i j) hq_pos
        have hk_ε2 : (q : ℝ) * thresh_k ≤ ε / 4 := by
          have hk_b : thresh_k ≤ ε / (4 * (q : ℝ)) := by
            rw [hthresh_k_eq]
            exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
              ((min_le_right _ _).trans (min_le_left _ _))))
          have := mul_le_mul_of_nonneg_left hk_b hq_pos.le
          have heq : (q : ℝ) * (ε / (4 * (q : ℝ))) = ε / 4 := by field_simp [hq_pos.ne']
          linarith only [this, heq]
        have hqδc_ε2 : |(q : ℝ) * δc| ≤ ε / 8 := by
          rw [abs_of_pos (mul_pos hq_pos hδc_pos)]
          have hpε : pMin * ε / 8 ≤ ε / 8 :=
            div_le_div_of_nonneg_right (mul_le_of_le_one_left hε_pos.le hpMin_le1) (by norm_num)
          linarith only [hqδc_ε, hpε]
        calc |(q : ℝ) * ((mMat i j : ℝ) / (k : ℝ) - c1) + (q : ℝ) * δc|
            ≤ |(q : ℝ) * ((mMat i j : ℝ) / (k : ℝ) - c1)| + |(q : ℝ) * δc| := abs_add_le _ _
          _ < ε := by linarith only [h2, hk_ε2, hqδc_ε2, hε_pos]
      · rw [ite_eq_right hG, ite_eq_right hG]; simpa using hε_pos
  obtain ⟨hBdet, hBW_pos⟩ := hball B hB_close
  let W : Fin r → ℝ := B⁻¹.mulVec (fun _ => 1)
  have hBW_eq : B.mulVec W = fun _ => 1 := by
    dsimp [W]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hBdet), Matrix.one_mulVec]
  refine ⟨hm_pos, hdCell_ge2, hdCell_le, hdCell_eq, W, hBW_pos, fun i => ?_⟩
  have hi := congrFun hBW_eq i
  conv_rhs => rw [← hi]
  dsimp [Matrix.mulVec, dotProduct, B]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left rfl]
  congr 1
  have hterm : ∀ j ∈ Finset.univ.erase i,
      (if i = j then (1 + (q : ℝ) * (dCell i : ℝ)) / ((k * s i : ℕ) : ℝ)
       else if G.adj i j = true then (q : ℝ) * (mMat i j : ℝ) / (k : ℝ) else 0) * W j =
      if G.adj i j = true then ((q : ℝ) * (mMat i j : ℝ) / (k : ℝ)) * W j else 0 := fun j hj => by
    rw [ite_eq_right (Ne.symm (Finset.mem_erase.mp hj).1)]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext j
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, OrientedDigraph.outNbrs, true_and]
  exact ⟨fun h => ⟨fun heq => (by subst heq; rw [G.irrefl] at h; cases h), h⟩, fun h => h.2⟩

private lemma minimalFailure_exists_large_B1_exception {q : ℕ} (hq : 2 ≤ q)
    (hnot : ¬LiteralAllQCH q) (N0 : ℕ) :
    ∃ (n : ℕ) (D : OrientedDigraph n),
      N0 ≤ n ∧ IsUnsaturatedPrimeConnectedConstInDegB1Exception q D := by
  obtain ⟨r, G, hF, _, _⟩ := exists_irregular_minimalBinaryFailure hq hnot
  have hr_pos : 0 < r := hF.pos
  have hGstr : DATGStrong G := minimalBinaryFailure_strong hF
  obtain ⟨c0, w, p, hc0_pos, hc0_lt1, hw_pos, _hw_sum, hp_pos, hp_sum, hKw_eq, hKp_eq, hKdet⟩ :=
    minimalFailure_firstCrossing hq hF
  have hr2 : 2 ≤ r := by
    by_contra hlt
    have hr1 : r = 1 := by omega
    obtain ⟨w1, _hw1_pos, hw1_eq, hw1_sum⟩ := minimalBinaryFailure_equalizer hF
    have hout0 : G.outNbrs ⟨0, hr_pos⟩ = ∅ := by
      ext i; have : i = ⟨0, hr_pos⟩ := Fin.ext (by omega)
      subst this; simp [OrientedDigraph.outNbrs, G.irrefl]
    have he1 := hw1_eq ⟨0, hr_pos⟩
    rw [hout0, Finset.sum_empty, mul_zero, add_zero] at he1
    have hsum1 : ∑ i : Fin r, w1 i = w1 ⟨0, hr_pos⟩ := by
      have hu : (Finset.univ : Finset (Fin r)) = {⟨0, hr_pos⟩} := by
        ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Fin.ext (by omega)
      rw [hu, Finset.sum_singleton]
    linarith
  have hG_has_arc : ∃ a0 b0 : Fin r, G.adj a0 b0 = true := by
    obtain ⟨m, hwm⟩ := hGstr ⟨0, by omega⟩ ⟨1, by omega⟩
    cases m with
    | zero => exact absurd (congrArg Fin.val hwm) (by simp)
    | succ _ => obtain ⟨z, h0z, _⟩ := hwm; exact ⟨⟨0, by omega⟩, z, h0z⟩
  obtain ⟨a0, b0, ha0b0⟩ := hG_has_arc
  have hab0_ne : a0 ≠ b0 := fun h => by subst h; rw [G.irrefl] at ha0b0; cases ha0b0
  have hG_ne_in : ∀ j : Fin r, (G.inNbrs j).Nonempty := by
    intro j
    let i : Fin r := ⟨(j.val + 1) % r, Nat.mod_lt _ hr_pos⟩
    have hij : i ≠ j := by
      intro h; have hval := congrArg Fin.val h; dsimp [i] at hval
      by_cases hj : j.val + 1 < r
      · rw [Nat.mod_eq_of_lt hj] at hval; omega
      · have heq : j.val + 1 = r := by omega
        rw [heq, Nat.mod_self] at hval; omega
    obtain ⟨m, hwm⟩ := hGstr i j
    cases m with
    | zero => exact absurd hwm hij
    | succ m' =>
      have hlast : ∀ (t : ℕ) (a b : Fin r), G.hasWalk (t + 1) a b → ∃ u, G.adj u b = true := by
        intro t; induction t with
        | zero => intro a b ⟨z, haz, hzb⟩; exact ⟨a, by rwa [show z = b from hzb] at haz⟩
        | succ t ih => intro a b ⟨z, _, hzb⟩; exact ih z b hzb
      obtain ⟨u, huj⟩ := hlast m' i j hwm
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huj⟩⟩
  let K0 : Matrix (Fin r) (Fin r) ℝ := (1 : Matrix (Fin r) (Fin r) ℝ) + ((q : ℝ) * c0) • G.adjMat
  have hK0w : K0⁻¹.mulVec (fun _ => 1) = w := by
    have hK0_eq : K0.mulVec w = fun _ => 1 := funext fun i => by
      rw [allQ_op_mulVec_apply]; exact hKw_eq i
    have hmul := congrArg (K0⁻¹.mulVec) hK0_eq
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hKdet),
      Matrix.one_mulVec] at hmul
    exact hmul.symm
  obtain ⟨ε, hε_pos, hball⟩ := matrix_inv_pos_open_ball hr_pos K0 hKdet (by rw [hK0w]; exact hw_pos)
  have hneU : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr_pos⟩, Finset.mem_univ _⟩
  let pMin : ℝ := Finset.univ.inf' hneU p
  have hpMin_pos : 0 < pMin := (Finset.lt_inf'_iff hneU).mpr fun i _ => hp_pos i
  have hpMin_le : ∀ i : Fin r, pMin ≤ p i := fun i => Finset.inf'_le p (Finset.mem_univ i)
  have hpMin_le1 : pMin ≤ 1 := by
    calc pMin ≤ p ⟨0, hr_pos⟩ := hpMin_le ⟨0, hr_pos⟩
      _ ≤ ∑ i, p i := Finset.single_le_sum (fun i _ => (hp_pos i).le) (Finset.mem_univ _)
      _ = 1 := hp_sum
  have hin_pos : ∀ j : Fin r, 0 < ∑ i ∈ G.inNbrs j, p i := fun j => by
    obtain ⟨i, hi⟩ := hG_ne_in j
    exact lt_of_lt_of_le (hp_pos i) (Finset.single_le_sum (fun a _ => (hp_pos a).le) hi)
  have hin_le1 : ∀ j : Fin r, ∑ i ∈ G.inNbrs j, p i ≤ 1 := fun j =>
    (Finset.sum_le_univ_sum_of_nonneg (fun a => (hp_pos a).le)).trans hp_sum.le
  let inMin : ℝ := Finset.univ.inf' hneU (fun j => ∑ i ∈ G.inNbrs j, p i)
  have hinMin_pos : 0 < inMin := (Finset.lt_inf'_iff hneU).mpr fun j _ => hin_pos j
  have hinMin_le : ∀ j : Fin r, inMin ≤ ∑ i ∈ G.inNbrs j, p i :=
    fun j => Finset.inf'_le (fun j => ∑ i ∈ G.inNbrs j, p i) (Finset.mem_univ j)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  let δc : ℝ := min ((1 - c0) / 2) (min (pMin / (4 * (q : ℝ))) (pMin * ε / (8 * (q : ℝ))))
  have hδc_pos : 0 < δc := lt_min (by linarith) (lt_min (by positivity) (by positivity))
  have hδc_1 : δc ≤ (1 - c0) / 2 := min_le_left _ _
  have hδc_p : δc ≤ pMin / (4 * (q : ℝ)) := (min_le_right _ _).trans (min_le_left _ _)
  have hδc_ε : δc ≤ pMin * ε / (8 * (q : ℝ)) := (min_le_right _ _).trans (min_le_right _ _)
  let c1 : ℝ := c0 + δc
  have hc1_pos : 0 < c1 := by linarith
  have hc1_lt1 : c1 < 1 := by linarith
  have hqδc_p : (q : ℝ) * δc ≤ pMin / 4 := by
    have := mul_le_mul_of_nonneg_left hδc_p hq_pos.le
    have hqne : (q : ℝ) ≠ 0 := hq_pos.ne'
    have heq : (q : ℝ) * (pMin / (4 * (q : ℝ))) = pMin / 4 := by field_simp [hqne]
    linarith
  have hqδc_ε : (q : ℝ) * δc ≤ pMin * ε / 8 := by
    have := mul_le_mul_of_nonneg_left hδc_ε hq_pos.le
    have hqne : (q : ℝ) ≠ 0 := hq_pos.ne'
    have heq : (q : ℝ) * (pMin * ε / (8 * (q : ℝ))) = pMin * ε / 8 := by field_simp [hqne]
    linarith
  let η : ℝ := (q : ℝ) * δc * inMin
  have hη_pos : 0 < η := by positivity
  let thresh_ρ : ℝ := min (pMin / 4) (min (η / (2 * (1 + (q : ℝ) * (r : ℝ))))
    (pMin ^ 2 * ε / (16 * (1 + (q : ℝ) * (r : ℝ)))))
  have hthresh_ρ_pos : 0 < thresh_ρ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (((r : ℝ) * (q : ℝ) + (q : ℝ)) / thresh_ρ + 1)
  have hM_pos : 1 ≤ M := by
    have hpos_div : (0 : ℝ) < ((r : ℝ) * (q : ℝ) + (q : ℝ)) / thresh_ρ := by positivity
    have : (1 : ℝ) < (M : ℝ) := lt_trans (lt_add_of_pos_left 1 hpos_div) hM_gt
    exact_mod_cast this.le
  have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  let sRaw : Fin r → ℕ := fun i => Nat.floor ((M : ℝ) * p i) + 1
  let SRaw : ℕ := ∑ i : Fin r, sRaw i
  let rem : ℕ := (q + 1 - SRaw % q) % q
  let s : Fin r → ℕ := fun i => if i = ⟨0, hr_pos⟩ then sRaw i + rem else sRaw i
  let S : ℕ := ∑ i : Fin r, s i
  have hs_pos : ∀ i : Fin r, 1 ≤ s i := fun i => by dsimp [s, sRaw]; split_ifs <;> omega
  have hrem_lt : rem < q := Nat.mod_lt _ (by omega)
  have hS_eq : S = SRaw + rem := by
    dsimp [S, SRaw, s]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hr_pos⟩ : Fin r)), ite_eq_left rfl]
    have hrest : ∑ i ∈ Finset.univ.erase (⟨0, hr_pos⟩ : Fin r),
        (if i = ⟨0, hr_pos⟩ then sRaw i + rem else sRaw i) =
        ∑ i ∈ Finset.univ.erase (⟨0, hr_pos⟩ : Fin r), sRaw i :=
      Finset.sum_congr rfl fun i hi => ite_eq_right (Finset.mem_erase.mp hi).1
    rw [hrest]
    have hSR : SRaw = sRaw ⟨0, hr_pos⟩ + ∑ i ∈ Finset.univ.erase (⟨0, hr_pos⟩ : Fin r), sRaw i :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hr_pos⟩ : Fin r))).symm
    omega
  have hS_mod : S % q = 1 := by
    rw [hS_eq]; dsimp [rem]
    have hlt : SRaw % q < q := Nat.mod_lt _ (by omega)
    have hdiv := Nat.div_add_mod SRaw q
    have hadd : SRaw + (q + 1 - SRaw % q) = 1 + q * (SRaw / q + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    rw [Nat.add_mod_mod, hadd, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 1 < q)]
  let A : ℕ := S / q
  have hS_qA : S = q * A + 1 := by
    have := Nat.div_add_mod S q; rw [hS_mod] at this; dsimp [A]; omega
  have hs_bounds : ∀ i : Fin r, (M : ℝ) * p i ≤ (s i : ℝ) ∧ (s i : ℝ) ≤ (M : ℝ) * p i + (q : ℝ) := by
    intro i
    have hfl1 : (Nat.floor ((M : ℝ) * p i) : ℝ) ≤ (M : ℝ) * p i :=
      Nat.floor_le (mul_nonneg hM_posR.le (hp_pos i).le)
    have hfl2 : (M : ℝ) * p i < (Nat.floor ((M : ℝ) * p i) : ℝ) + 1 := Nat.lt_floor_add_one _
    dsimp [s, sRaw]
    split_ifs
    · push_cast
      have hremR : (rem : ℝ) ≤ (q : ℝ) - 1 := by
        have : rem + 1 ≤ q := by omega
        have h1 : ((rem + 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast this
        push_cast at h1; linarith
      exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) rem], by linarith⟩
    · push_cast
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
      exact ⟨by linarith, by linarith⟩
  have hS_bounds : (M : ℝ) ≤ (S : ℝ) ∧ (S : ℝ) ≤ (M : ℝ) + (r : ℝ) * (q : ℝ) := by
    have hcastS : (S : ℝ) = ∑ i : Fin r, (s i : ℝ) := by dsimp [S]; push_cast; rfl
    rw [hcastS]
    constructor
    · calc (M : ℝ) = ∑ i : Fin r, (M : ℝ) * p i := by rw [← Finset.mul_sum, hp_sum, mul_one]
        _ ≤ ∑ i : Fin r, (s i : ℝ) := Finset.sum_le_sum fun i _ => (hs_bounds i).1
    · calc ∑ i : Fin r, (s i : ℝ) ≤ ∑ i : Fin r, ((M : ℝ) * p i + (q : ℝ)) :=
            Finset.sum_le_sum fun i _ => (hs_bounds i).2
        _ = (M : ℝ) + (r : ℝ) * (q : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, hp_sum, mul_one,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hS_posR : (0 : ℝ) < (S : ℝ) := by linarith
  have hs_approx : ∀ i : Fin r, |(s i : ℝ) / (S : ℝ) - p i| < thresh_ρ := by
    intro i
    have hdiff_le : |(s i : ℝ) / (S : ℝ) - p i| ≤ ((r : ℝ) * (q : ℝ) + (q : ℝ)) / (M : ℝ) := by
      have h1 : (s i : ℝ) / (S : ℝ) - p i = ((s i : ℝ) - (S : ℝ) * p i) / (S : ℝ) := by
        field_simp [hS_posR.ne']
      rw [h1, abs_div, abs_of_pos hS_posR]
      have hnum : |(s i : ℝ) - (S : ℝ) * p i| ≤ (r : ℝ) * (q : ℝ) + (q : ℝ) := by
        rw [abs_le]
        have hpi_le1 : p i ≤ 1 := (Finset.single_le_sum (fun j _ => (hp_pos j).le) (Finset.mem_univ i)).trans hp_sum.le
        have h1' := (hs_bounds i).1; have h2' := (hs_bounds i).2
        have hS1 := hS_bounds.1; have hS2 := hS_bounds.2
        constructor
        · nlinarith [hp_pos i]
        · nlinarith [hp_pos i]
      calc |(s i : ℝ) - (S : ℝ) * p i| / (S : ℝ)
          ≤ ((r : ℝ) * (q : ℝ) + (q : ℝ)) / (S : ℝ) := div_le_div_of_nonneg_right hnum hS_posR.le
        _ ≤ ((r : ℝ) * (q : ℝ) + (q : ℝ)) / (M : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hM_posR hS_bounds.1
    have hlt_ρ : ((r : ℝ) * (q : ℝ) + (q : ℝ)) / (M : ℝ) < thresh_ρ := by
      rw [div_lt_iff₀ hM_posR]
      have := (div_lt_iff₀ hthresh_ρ_pos).mp (show ((r : ℝ) * (q : ℝ) + (q : ℝ)) / thresh_ρ < (M : ℝ) by linarith)
      linarith
    exact lt_of_le_of_lt hdiff_le hlt_ρ
  let thresh_k : ℝ := min (c1 / 4) (min ((1 - c1) / 4) (min (η / (2 * (q : ℝ) * (r : ℝ)))
    (min (pMin / (4 * (q : ℝ) * (r : ℝ))) (min (ε / (4 * (q : ℝ))) (pMin ^ 2 * ε / (16 * (q : ℝ) * (r : ℝ)))))))
  have hthresh_k_pos : 0 < thresh_k :=
    lt_min (by positivity) (lt_min (by linarith) (lt_min (by positivity)
      (lt_min (by positivity) (lt_min (by positivity) (by positivity)))))
  obtain ⟨L, hL_gt⟩ := exists_nat_gt (max (N0 : ℝ) (max (2 / thresh_k) (12 * (q : ℝ) / pMin)) + 2)
  have hL_pos : 1 ≤ L := by
    have h1 : (2 : ℝ) < (L : ℝ) := lt_of_le_of_lt
      (by linarith [le_max_left (N0 : ℝ) (max (2 / thresh_k) (12 * (q : ℝ) / pMin)), Nat.cast_nonneg (α := ℝ) N0]) hL_gt
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (L : ℝ))
  have hL_ge_N0 : N0 ≤ L := by
    have h1 : (N0 : ℝ) < (L : ℝ) := lt_of_le_of_lt
      (by linarith [le_max_left (N0 : ℝ) (max (2 / thresh_k) (12 * (q : ℝ) / pMin))]) hL_gt
    exact_mod_cast h1.le
  let k : ℕ := q * L + 1
  have hk2 : 2 ≤ k := by
    dsimp [k]; have : 1 ≤ q * L := Nat.mul_pos (by omega) hL_pos; omega
  have hk_posR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_gt_L : (L : ℝ) < (k : ℝ) := by
    have : L < k := by
      dsimp [k]; have : L ≤ q * L := Nat.le_mul_of_pos_left L (by omega); omega
    exact_mod_cast this
  have h2_div_k : 2 / (k : ℝ) < thresh_k := by
    rw [div_lt_iff₀ hk_posR]
    have h1 : 2 / thresh_k < (k : ℝ) := lt_trans (lt_of_le_of_lt
      (by linarith only [le_max_right (N0 : ℝ) (max (2 / thresh_k) (12 * (q : ℝ) / pMin)),
        le_max_left (2 / thresh_k) (12 * (q : ℝ) / pMin)]) hL_gt) hk_gt_L
    have := (div_lt_iff₀ hthresh_k_pos).mp h1
    linarith only [this]
  have hk_N_big : 12 * (q : ℝ) / pMin < (k : ℝ) * (S : ℝ) := by
    have h1 : 12 * (q : ℝ) / pMin < (k : ℝ) := lt_trans (lt_of_le_of_lt
      (by linarith only [le_max_right (N0 : ℝ) (max (2 / thresh_k) (12 * (q : ℝ) / pMin)),
        le_max_right (2 / thresh_k) (12 * (q : ℝ) / pMin)]) hL_gt) hk_gt_L
    have hS1 : (1 : ℝ) ≤ (S : ℝ) := by
      linarith only [hS_bounds.1, show (1 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM_pos]
    calc 12 * (q : ℝ) / pMin < (k : ℝ) := h1
      _ = (k : ℝ) * 1 := (mul_one _).symm
      _ ≤ (k : ℝ) * (S : ℝ) := mul_le_mul_of_nonneg_left hS1 hk_posR.le
  have hkS_ge_N0 : N0 ≤ k * S := by
    have hS1 : 1 ≤ S := by
      exact_mod_cast (by linarith only [hS_bounds.1, show (1 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM_pos] : (1 : ℝ) ≤ (S : ℝ))
    have hk_ge : N0 ≤ k := le_trans hL_ge_N0 (by
      dsimp [k]; have : L ≤ q * L := Nat.le_mul_of_pos_left L (by omega); omega)
    exact le_trans hk_ge (Nat.le_mul_of_pos_right k hS1)
  let d : ℕ := q * L * A + L + A
  have hd_tot : q * d + 1 = k * S := by dsimp [d, k]; rw [hS_qA]; ring
  let m0 : ℕ := Nat.floor (c1 * (k : ℝ))
  have hm0_bounds : c1 * (k : ℝ) - 1 < (m0 : ℝ) ∧ (m0 : ℝ) ≤ c1 * (k : ℝ) :=
    ⟨by linarith [Nat.lt_floor_add_one (c1 * (k : ℝ))], Nat.floor_le (by positivity)⟩
  have hm0_ge1 : 1 ≤ m0 := by
    have h1 : 2 / (k : ℝ) < c1 / 4 := lt_of_lt_of_le h2_div_k (min_le_left _ _)
    have h2 : (8 : ℝ) < c1 * (k : ℝ) := by have := (div_lt_iff₀ hk_posR).mp h1; linarith
    have : (1 : ℝ) < (m0 : ℝ) := by linarith
    exact_mod_cast this.le
  have hm0_lt : m0 + 1 < k := by
    have h1 : 2 / (k : ℝ) < (1 - c1) / 4 := lt_of_lt_of_le h2_div_k ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : (8 : ℝ) < (1 - c1) * (k : ℝ) := by have := (div_lt_iff₀ hk_posR).mp h1; linarith
    have : ((m0 + 1 : ℕ) : ℝ) < (k : ℝ) := by push_cast; linarith
    exact_mod_cast this
  let mMat0 : Fin r → Fin r → ℕ := fun _ _ => m0
  let mMat1 : Fin r → Fin r → ℕ := fun i j => if i = a0 ∧ j = b0 then m0 + 1 else m0
  have hgood_mMat := minimalFailure_good_mMat hq G hr_pos c0 δc c1 rfl hδc_pos hc1_pos hc1_lt1
    p hp_pos hKp_eq pMin inMin η ε thresh_ρ thresh_k hpMin_pos hpMin_le hpMin_le1
    hin_pos hin_le1 hinMin_le rfl hη_pos hε_pos hqδc_p hqδc_ε rfl rfl
    hthresh_ρ_pos hthresh_k_pos hball s S rfl hs_pos hS_posR hs_approx
    k d m0 hk_posR h2_div_k hk_N_big hd_tot hm0_bounds hm0_ge1 hm0_lt
  let dCell0 : Fin r → ℕ := fun j => d - ∑ i ∈ G.inNbrs j, mMat0 i j * s i
  let dCell1 : Fin r → ℕ := fun j => d - ∑ i ∈ G.inNbrs j, mMat1 i j * s i
  let out0 : Fin r → ℕ := fun i => dCell0 i + ∑ j ∈ G.outNbrs i, mMat0 i j * s j
  let out1 : Fin r → ℕ := fun i => dCell1 i + ∑ j ∈ G.outNbrs i, mMat1 i j * s j
  have hm0_rng : ∀ i j, m0 ≤ mMat0 i j ∧ mMat0 i j ≤ m0 + 1 := fun _ _ => ⟨le_rfl, Nat.le_succ _⟩
  have hm1_rng : ∀ i j, m0 ≤ mMat1 i j ∧ mMat1 i j ≤ m0 + 1 := fun i j => by
    dsimp [mMat1]; split_ifs <;> omega
  have hnot_both_eq : out0 a0 ≠ out0 b0 ∨ out1 a0 ≠ out1 b0 := by
    by_contra hboth; rw [not_or] at hboth; push Not at hboth
    obtain ⟨h0_eq, h1_eq⟩ := hboth
    have hg0 := hgood_mMat mMat0 hm0_rng
    have hg1 := hgood_mMat mMat1 hm1_rng
    have hd1_a0 : dCell1 a0 = dCell0 a0 := by
      dsimp [dCell1, dCell0]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [mMat1, mMat0]; rw [ite_eq_right (fun h => hab0_ne h.2)]
    have hd1_b0 : dCell1 b0 + s a0 = dCell0 b0 := by
      have hsum1 : ∑ i ∈ G.inNbrs b0, mMat1 i b0 * s i =
          (∑ i ∈ G.inNbrs b0, mMat0 i b0 * s i) + s a0 := by
        have ha0_in : a0 ∈ G.inNbrs b0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha0b0⟩
        rw [← Finset.add_sum_erase _ _ ha0_in, ← Finset.add_sum_erase _ _ ha0_in]
        have hrest : ∑ i ∈ (G.inNbrs b0).erase a0, mMat1 i b0 * s i =
            ∑ i ∈ (G.inNbrs b0).erase a0, mMat0 i b0 * s i :=
          Finset.sum_congr rfl fun i hi => by
            dsimp [mMat1, mMat0]; rw [ite_eq_right (fun h => (Finset.mem_erase.mp hi).1 h.1)]
        rw [hrest]; dsimp [mMat1, mMat0]; rw [ite_eq_left ⟨rfl, rfl⟩]; ring
      have h1 := hg1.2.2.2.1 b0; have h0 := hg0.2.2.2.1 b0
      dsimp [dCell1, dCell0] at h1 h0 ⊢; omega
    have hout1_a0 : out1 a0 = out0 a0 + s b0 := by
      dsimp [out1, out0]; rw [hd1_a0]
      have hb0_out : b0 ∈ G.outNbrs a0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha0b0⟩
      rw [← Finset.add_sum_erase _ _ hb0_out, ← Finset.add_sum_erase _ _ hb0_out]
      have hrest : ∑ j ∈ (G.outNbrs a0).erase b0, mMat1 a0 j * s j =
          ∑ j ∈ (G.outNbrs a0).erase b0, mMat0 a0 j * s j :=
        Finset.sum_congr rfl fun j hj => by
          dsimp [mMat1, mMat0]; rw [ite_eq_right (fun h => (Finset.mem_erase.mp hj).1 h.2)]
      rw [hrest]; dsimp [mMat1, mMat0]; rw [ite_eq_left ⟨rfl, rfl⟩]; ring
    have hout1_b0 : out1 b0 + s a0 = out0 b0 := by
      dsimp [out1, out0]
      have hrest : ∑ j ∈ G.outNbrs b0, mMat1 b0 j * s j = ∑ j ∈ G.outNbrs b0, mMat0 b0 j * s j :=
        Finset.sum_congr rfl fun j _ => by
          dsimp [mMat1, mMat0]; rw [ite_eq_right (fun h => hab0_ne h.1.symm)]
      rw [hrest]; omega
    have hsa0 := hs_pos a0; have hsb0 := hs_pos b0; omega
  rcases hnot_both_eq with hne0 | hne1
  · obtain ⟨hm_pos, hdCell_ge2, hdCell_le, hdCell_eq, W, hW_pos, hBW⟩ := hgood_mMat mMat0 hm0_rng
    obtain ⟨H, hNeq, hN2, hHstr, hHfree, hHsafe, hHprime, hHconn, hHinDeg, hHpair, hHnonreg⟩ :=
      roundedDesign_properties hq G hF.free hGstr hr2 s hs_pos k hk2 d mMat0 dCell0
        hm_pos hdCell_ge2 hdCell_le hdCell_eq hd_tot W hW_pos hBW
    have hnot_outreg : ¬∃ d0 : ℕ, H.Outregular d0 := hHnonreg a0 b0 hne0
    have hnot_dbl : ¬∃ d0 : ℕ, H.DoublyRegular d0 := fun ⟨d0, hd0⟩ => hnot_outreg ⟨d0, hd0.1⟩
    exact ⟨_, H, by rw [hNeq]; exact hkS_ge_N0,
      ⟨hN2, hHstr, hHfree, hHpair, hnot_dbl⟩, hHsafe, hHprime, hHconn, ⟨d, hHinDeg⟩, hnot_outreg⟩
  · obtain ⟨hm_pos, hdCell_ge2, hdCell_le, hdCell_eq, W, hW_pos, hBW⟩ := hgood_mMat mMat1 hm1_rng
    obtain ⟨H, hNeq, hN2, hHstr, hHfree, hHsafe, hHprime, hHconn, hHinDeg, hHpair, hHnonreg⟩ :=
      roundedDesign_properties hq G hF.free hGstr hr2 s hs_pos k hk2 d mMat1 dCell1
        hm_pos hdCell_ge2 hdCell_le hdCell_eq hd_tot W hW_pos hBW
    have hnot_outreg : ¬∃ d0 : ℕ, H.Outregular d0 := hHnonreg a0 b0 hne1
    have hnot_dbl : ¬∃ d0 : ℕ, H.DoublyRegular d0 := fun ⟨d0, hd0⟩ => hnot_outreg ⟨d0, hd0.1⟩
    exact ⟨_, H, by rw [hNeq]; exact hkS_ge_N0,
      ⟨hN2, hHstr, hHfree, hHpair, hnot_dbl⟩, hHsafe, hHprime, hHconn, ⟨d, hHinDeg⟩, hnot_outreg⟩

/-- **Exact Equivalence of Unrestricted All-`q` CH to `B1` Equal-Share Rigidity (`DATG 109` Thm 8):**
    For every integer `q ≥ 2`:
    1. `LiteralAllQCH q` holds if and only if there is no unsaturated `B1` equal-share exception.
    2. `LiteralAllQCH q` holds if and only if there are not arbitrarily large unsaturated, prime,
       common-successor-connected, constant-indegree, non-outregular `B1` equal-share exceptions. -/
theorem literalAllQCH_iff_no_unsaturated_B1_exception {q : ℕ} (hq : 2 ≤ q) :
    (LiteralAllQCH q ↔ ∀ (n : ℕ) (D : OrientedDigraph n), ¬(IsB1EqualShareException q D ∧ HasSafeArc q D)) ∧
    (LiteralAllQCH q ↔ ¬∀ (N0 : ℕ), ∃ (n : ℕ) (D : OrientedDigraph n),
      N0 ≤ n ∧ IsUnsaturatedPrimeConnectedConstInDegB1Exception q D) := by
  have hAB : LiteralAllQCH q →
      ∀ (n : ℕ) (D : OrientedDigraph n), ¬(IsB1EqualShareException q D ∧ HasSafeArc q D) := by
    intro hCH n D ⟨⟨hn2, _, hfree, ⟨w, p, hw, hp, hsum, _⟩, _⟩, ⟨a, b, hab, hba, hab_f, hD'free⟩⟩
    let D' := addArcDigraph D a b hab hba
    have hW' : WeightedBinaryCH q D' :=
      (literalAllQCH_iff_weightedBinaryCH hq).mp hCH n (by omega) D' hD'free
    obtain ⟨p', hp'_nn, hp'_sum, hp'_col⟩ := weightedBinaryCH_iff_hasCHDualCert.mp hW'
    have hp'_D : ∀ j : Fin n, p' j + (q : ℝ) * ∑ i ∈ D.inNbrs j, p' i ≤ 1 := by
      intro j
      have hsub : D.inNbrs j ⊆ D'.inNbrs j := by
        intro i hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp [D', addArcDigraph]
        split_ifs
        · rfl
        · exact (Finset.mem_filter.mp hi).2
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hp'_nn i)
      linarith [hp'_col j, mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg q)]
    have hsum_zero : ∑ j : Fin n, (1 - (p' j + (q : ℝ) * ∑ i ∈ D.inNbrs j, p' i)) * w j = 0 := by
      have hpair := binary_score_pairing D q p' w
      have h1 : ∑ i : Fin n, p' i * (w i + (q : ℝ) * ∑ j ∈ D.outNbrs i, w j) = 1 := by
        have hrow : ∀ i : Fin n, w i + (q : ℝ) * ∑ j ∈ D.outNbrs i, w j = 1 := hw.2
        simp_rw [hrow, mul_one]; exact hp'_sum
      simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib, hsum, ← hpair, h1, sub_self]
    have hbind : ∀ j : Fin n, p' j + (q : ℝ) * ∑ i ∈ D.inNbrs j, p' i = 1 := by
      intro j
      have hterm_nn : ∀ k : Fin n, 0 ≤ (1 - (p' k + (q : ℝ) * ∑ i ∈ D.inNbrs k, p' i)) * w k :=
        fun k => mul_nonneg (sub_nonneg.mpr (hp'_D k)) (hw.1 k).le
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hterm_nn k)).mp hsum_zero j (Finset.mem_univ j)
      rcases mul_eq_zero.mp h0 with h1 | h2
      · linarith
      · exact absurd h2 (ne_of_gt (hw.1 j))
    let M : Matrix (Fin n) (Fin n) ℝ := (1 : Matrix (Fin n) (Fin n) ℝ) + (q : ℝ) • D.adjMat
    have hdet : Mᵀ.det ≠ 0 := by rw [Matrix.det_transpose]; exact det_one_add_m_adjMat_ne_zero hq D
    have hdiff : Mᵀ.mulVec (p' - p) = 0 := by
      funext j
      have heval : ∀ v : Fin n → ℝ, (Mᵀ.mulVec v) j = v j + (q : ℝ) * ∑ i ∈ D.inNbrs j, v i := by
        intro v
        dsimp [M, Matrix.mulVec, dotProduct]
        simp only [Matrix.one_apply, add_mul, Finset.sum_add_distrib]
        have h1 : ∑ i : Fin n, (if i = j then (1 : ℝ) else 0) * v i = v j := by simp
        have h2 : ∑ i : Fin n, (q : ℝ) * D.adjMat i j * v i = (q : ℝ) * ∑ i ∈ D.inNbrs j, v i := by
          rw [Finset.mul_sum]
          simp only [OrientedDigraph.inNbrs, Finset.sum_filter, OrientedDigraph.adjMat, Matrix.of_apply]
          exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
        rw [h1, h2]
      have hpj : p j + (q : ℝ) * ∑ i ∈ D.inNbrs j, p i = 1 := hp.2 j
      rw [Matrix.mulVec_sub, Pi.sub_apply, heval p', heval p, hbind j, hpj, sub_self]; rfl
    have hp_eq : p' = p := by
      have hmul := congrArg (Mᵀ⁻¹.mulVec) hdiff
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
        Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
      exact sub_eq_zero.mp hmul
    have ha_notin : a ∉ D.inNbrs b := by simp [OrientedDigraph.inNbrs, hab_f]
    have hin_eq : D'.inNbrs b = insert a (D.inNbrs b) := by
      ext i
      simp only [OrientedDigraph.inNbrs, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, D', addArcDigraph]
      by_cases hi : i = a
      · subst hi; simp
      · simp [hi]
    have hcolb := hp'_col b
    rw [hp_eq, hin_eq, Finset.sum_insert ha_notin] at hcolb
    have hpb : p b + (q : ℝ) * ∑ i ∈ D.inNbrs b, p i = 1 := hp.2 b
    have hqpa : 0 < (q : ℝ) * p a := mul_pos (by exact_mod_cast (by omega : 0 < q)) (hp.1 a)
    linarith
  have hBC : (∀ (n : ℕ) (D : OrientedDigraph n), ¬(IsB1EqualShareException q D ∧ HasSafeArc q D)) →
      (¬∀ (N0 : ℕ), ∃ (n : ℕ) (D : OrientedDigraph n),
        N0 ≤ n ∧ IsUnsaturatedPrimeConnectedConstInDegB1Exception q D) := by
    intro hB hall
    obtain ⟨n, D, _, hE, hS, _⟩ := hall 0
    exact hB n D ⟨hE, hS⟩
  have hCA : (¬∀ (N0 : ℕ), ∃ (n : ℕ) (D : OrientedDigraph n),
        N0 ≤ n ∧ IsUnsaturatedPrimeConnectedConstInDegB1Exception q D) → LiteralAllQCH q := by
    intro hC
    by_contra hnot
    exact hC (minimalFailure_exists_large_B1_exception hq hnot)
  exact ⟨⟨hAB, fun hB => hCA (hBC hB)⟩, ⟨fun hA => hBC (hAB hA), hCA⟩⟩

/-! ==========================================================================
    Part 3 — Exact Rim-Trace Cancellation on `J_q` (`Carbon #5` Prop 1.1)
    ========================================================================== -/

/-- `ρ = (-1 / q)^q`. -/
noncomputable def jqRho (q : ℕ) : ℝ := (-1 / (q : ℝ)) ^ q

/-- `C_1 = 1 - ρ + ((q + 1) / q) (-1 / q)^{q - 1}`. -/
noncomputable def jqC1 (q : ℕ) : ℝ :=
  1 - jqRho q + (((q : ℝ) + 1) / (q : ℝ)) * (-1 / (q : ℝ)) ^ (q - 1)

/-- `C_q = 1 - ρ + (q + 1) / q`. -/
noncomputable def jqCq (q : ℕ) : ℝ :=
  1 - jqRho q + ((q : ℝ) + 1) / (q : ℝ)

/-- `α_q = (q - 1) - (q + ρ) / C_q`. -/
noncomputable def jqAlpha (q : ℕ) : ℝ :=
  ((q : ℝ) - 1) - ((q : ℝ) + jqRho q) / jqCq q

/-- `β_q = 1 - C_1 / C_q`. -/
noncomputable def jqBeta (q : ℕ) : ℝ :=
  1 - jqC1 q / jqCq q

/-- **Exact Rim-Trace Cancellation on `J_q` (`Carbon #5` Prop 1.1):**
    For every integer `q ≥ 2`:
    1. `C_1 = 1 - (q + 2) ρ`, `C_q = (2q + 1 - q ρ) / q`, and `2(q + ρ) + C_1 = q C_q`.
    2. `0 < C_q` and `0 < β_q`.
    3. For every `S, d, M1 : ℝ`, `d = Z_B(U)` cancels identically from `R_*(B)`:
       `D(B) = q C_q d - (q + ρ) S - C_1 M1` and `R_*(B) = α_q S + β_q M1`! -/
theorem jq_exact_rim_cancellation_allQ {q : ℕ} (hq : 2 ≤ q) :
    jqC1 q = 1 - ((q : ℝ) + 2) * jqRho q ∧
    jqCq q = (2 * (q : ℝ) + 1 - (q : ℝ) * jqRho q) / (q : ℝ) ∧
    2 * ((q : ℝ) + jqRho q) + jqC1 q = (q : ℝ) * jqCq q ∧
    0 < jqCq q ∧ 0 < jqBeta q ∧
    ∀ S d M1 : ℝ,
      let t := S - d
      let δ := M1 - d
      let Dval := ((q : ℝ) + jqRho q) * (d - t) - jqC1 q * δ
      let Rstar := ((q : ℝ) - 1) * t + δ + Dval / jqCq q
      Dval = (q : ℝ) * jqCq q * d - ((q : ℝ) + jqRho q) * S - jqC1 q * M1 ∧
      Rstar = jqAlpha q * S + jqBeta q * M1 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  have hpow : (-1 / (q : ℝ)) ^ (q - 1) = -(q : ℝ) * jqRho q := by
    unfold jqRho
    have hpow_q : (-1 / (q : ℝ)) ^ q = (-1 / (q : ℝ)) ^ (q - 1) * (-1 / (q : ℝ)) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q)]
    rw [hpow_q]; field_simp [hq_ne]
  have hC1 : jqC1 q = 1 - ((q : ℝ) + 2) * jqRho q := by
    unfold jqC1; rw [hpow]; field_simp [hq_ne]; ring
  have hCq : jqCq q = (2 * (q : ℝ) + 1 - (q : ℝ) * jqRho q) / (q : ℝ) := by
    unfold jqCq; field_simp [hq_ne]; ring
  have hid : 2 * ((q : ℝ) + jqRho q) + jqC1 q = (q : ℝ) * jqCq q := by
    rw [hC1, hCq]; field_simp [hq_ne]; ring
  have hqrho_abs : |(q : ℝ) * jqRho q| ≤ 1 / 2 := by
    unfold jqRho
    rw [abs_mul, abs_of_pos hq_pos, abs_pow, abs_div, abs_neg, abs_one, abs_of_pos hq_pos, one_div,
      inv_pow]
    have hpow_q : (q : ℝ) ^ q = (q : ℝ) ^ (q - 1) * (q : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q)]
    rw [hpow_q, mul_inv, mul_comm ((q : ℝ) ^ (q - 1))⁻¹, ← mul_assoc, mul_inv_cancel₀ hq_ne, one_mul]
    have hge : (2 : ℝ) ≤ (q : ℝ) ^ (q - 1) := by
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have h1 : (q : ℝ) ^ 1 ≤ (q : ℝ) ^ (q - 1) := pow_le_pow_right₀ (by linarith) (by omega)
      exact hq2.trans (by simpa [pow_one] using h1)
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  have hqrho_le : (q : ℝ) * jqRho q ≤ 1 / 2 := (abs_le.mp hqrho_abs).2
  have hqrho_ge : -(1 / 2 : ℝ) ≤ (q : ℝ) * jqRho q := (abs_le.mp hqrho_abs).1
  have hCq_pos : 0 < jqCq q := by
    rw [hCq]
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    exact div_pos (by linarith) hq_pos
  have hβ_pos : 0 < jqBeta q := by
    unfold jqBeta
    rw [sub_pos, div_lt_one hCq_pos, hC1, hCq]
    rw [lt_div_iff₀ hq_pos]
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    nlinarith
  refine ⟨hC1, hCq, hid, hCq_pos, hβ_pos, ?_⟩
  intro S d M1
  dsimp only
  have hD : ((q : ℝ) + jqRho q) * (d - (S - d)) - jqC1 q * (M1 - d) =
      (q : ℝ) * jqCq q * d - ((q : ℝ) + jqRho q) * S - jqC1 q * M1 := by
    linear_combination d * hid
  refine ⟨hD, ?_⟩
  rw [hD]
  unfold jqAlpha jqBeta
  have hCq_ne : jqCq q ≠ 0 := ne_of_gt hCq_pos
  field_simp [hCq_ne]; ring

/-! ==========================================================================
    Part 4 — Pairwise Mode-Locking Quotient Homomorphism `G_* → G` (`Carbon #5` Thm 2.1)
    ========================================================================== -/

/-- Canonical embedding `ι : Fin (n - 1) → Fin n` omitting `b` (`a ≠ b`), where the glued
    coordinate `w_*` maps to `a`. -/
def modeLockLift {n : ℕ} (a b : Fin n) (_hab : a ≠ b) (x : Fin (n - 1)) : Fin n :=
  if h : x.val < b.val then ⟨x.val, by omega⟩ else ⟨x.val + 1, by omega⟩

private lemma modeLockLift_inj {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    Function.Injective (modeLockLift a b hab) := by
  intro x y hxy
  dsimp [modeLockLift] at hxy
  split_ifs at hxy with hx hy hy
  · have h := congrArg Fin.val hxy; dsimp at h; exact Fin.ext h
  · have h := congrArg Fin.val hxy; dsimp at h; omega
  · have h := congrArg Fin.val hxy; dsimp at h; omega
  · have h := congrArg Fin.val hxy; dsimp at h; exact Fin.ext (by omega)

private lemma modeLockLift_ne_b {n : ℕ} (a b : Fin n) (hab : a ≠ b) (x : Fin (n - 1)) :
    modeLockLift a b hab x ≠ b := by
  dsimp [modeLockLift]
  split_ifs with hx
  · intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
  · intro h; have hv := congrArg Fin.val h; dsimp at hv; omega

private lemma modeLockLift_surj_ne_b {n : ℕ} (a b : Fin n) (hab : a ≠ b) (v : Fin n) (hvb : v ≠ b) :
    ∃ x : Fin (n - 1), modeLockLift a b hab x = v := by
  have hn : 2 ≤ n := by
    have h1 := a.isLt; have h2 := b.isLt
    by_contra hlt
    have : a.val = b.val := by omega
    exact hab (Fin.ext this)
  by_cases hlt : v.val < b.val
  · refine ⟨⟨v.val, by omega⟩, ?_⟩
    dsimp [modeLockLift]; simp [hlt]
  · have hgt : b.val < v.val := lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Fin.val_ne_of_ne hvb.symm)
    refine ⟨⟨v.val - 1, by omega⟩, ?_⟩
    dsimp [modeLockLift]; rw [dite_eq_right (by omega : ¬(v.val - 1 < b.val))]
    exact Fin.ext (by dsimp; omega)

/-- The glued mode-locking vertex `w_* ∈ Fin (n - 1)` corresponding to `a` under `modeLockLift`. -/
noncomputable def modeLockStar {n : ℕ} (a b : Fin n) (hab : a ≠ b) : Fin (n - 1) :=
  (modeLockLift_surj_ne_b a b hab a hab).choose

lemma modeLockLift_star {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    modeLockLift a b hab (modeLockStar a b hab) = a :=
  (modeLockLift_surj_ne_b a b hab a hab).choose_spec

/-- Subset contraction `φ(S) = (S \ {a, b}) ∪ ({w_*} if {a, b} ⊆ S)` (`Carbon #5 (2.1)`). -/
noncomputable def modeLockPhi {n : ℕ} (a b : Fin n) (hab : a ≠ b) (S : Finset (Fin n)) : Finset (Fin (n - 1)) :=
  Finset.univ.filter fun y : Fin (n - 1) =>
    if y = modeLockStar a b hab then a ∈ S ∧ b ∈ S else modeLockLift a b hab y ∈ S

/-- Pairwise mode-locking quotient digraph `G_*` on `n - 1` vertices (`Carbon #5 Thm 2.1`). -/
noncomputable def modeLockQuotient {n : ℕ} (G : OrientedDigraph n) (a b : Fin n) (hab : a ≠ b) :
    OrientedDigraph (n - 1) where
  adj x y :=
    if y = modeLockStar a b hab then
      G.adj (modeLockLift a b hab x) a && G.adj (modeLockLift a b hab x) b
    else G.adj (modeLockLift a b hab x) (modeLockLift a b hab y)
  irrefl x := by
    split_ifs with hx
    · subst hx; rw [modeLockLift_star, G.irrefl]; rfl
    · exact G.irrefl _
  antisymm x y hxy := by
    have hhom : G.adj (modeLockLift a b hab x) (modeLockLift a b hab y) = true := by
      split_ifs at hxy with hy
      · subst hy; rw [modeLockLift_star]; exact (Bool.and_eq_true _ _).mp hxy |>.1
      · exact hxy
    have hrev : G.adj (modeLockLift a b hab y) (modeLockLift a b hab x) = false :=
      G.antisymm _ _ hhom
    split_ifs with hx
    · subst hx; rw [modeLockLift_star] at hrev; rw [hrev]; rfl
    · exact hrev

/-- **Pairwise Mode-Locking Quotient Homomorphism Theorem (`Carbon #5` Thm 2.1):**
    For every `q ≥ 1`, every digraph `G : OrientedDigraph n`, and any distinct vertices `a ≠ b`:
    1. `modeLockLift` is a digraph homomorphism `G_* → G`.
    2. `G_*` preserves `QFree(q)` (`¬G.hasDirectedCycleLe q → ¬G_*.hasDirectedCycleLe q`).
    3. Exact out-neighborhood contraction: `O_{G_*}(x) = φ(O_G(ι(x)))`.
    4. Exact deletion alignment: `φ(V \ {ι(x)}) = V_* \ {x}` for every `x ∈ V_*`.
    5. Exact hyperplane-coordinate support bijection over any field `𝕜`: for any `u : Fin n → 𝕜`
       with support `{a, b}` (`u a ≠ 0`, `u b ≠ 0`, `u v = 0` outside `{a, b}`) and any `S ⊆ V`,
       `{x : ∑ v, u v * x v = 0 ∧ ∀ v ∉ S, x v = 0}` is in exact linear bijection with `φ(S) → 𝕜`! -/
theorem modeLockQuotient_homomorphism_qfree_and_deletion {n q : ℕ}
    (G : OrientedDigraph n) (a b : Fin n) (hab : a ≠ b) :
    let Gstar := modeLockQuotient G a b hab
    let ι := modeLockLift a b hab
    let φ := modeLockPhi a b hab
    (∀ x y : Fin (n - 1), Gstar.adj x y = true → G.adj (ι x) (ι y) = true) ∧
    (¬G.hasDirectedCycleLe q → ¬Gstar.hasDirectedCycleLe q) ∧
    (∀ x : Fin (n - 1), Gstar.outNbrs x = φ (G.outNbrs (ι x))) ∧
    (∀ x : Fin (n - 1), φ (Finset.univ.erase (ι x)) = Finset.univ.erase x) ∧
    (∀ {𝕜 : Type*} [Field 𝕜] (u : Fin n → 𝕜),
      u a ≠ 0 → u b ≠ 0 → (∀ v : Fin n, v ≠ a → v ≠ b → u v = 0) →
      ∀ (S : Finset (Fin n)),
        Nonempty ({ x : Fin n → 𝕜 // (∑ v : Fin n, u v * x v = 0) ∧ (∀ v : Fin n, v ∉ S → x v = 0) } ≃
          (φ S → 𝕜))) := by
  intro Gstar ι φ
  have hhom : ∀ x y : Fin (n - 1), Gstar.adj x y = true → G.adj (ι x) (ι y) = true := by
    intro x y hxy
    dsimp [Gstar, modeLockQuotient] at hxy
    split_ifs at hxy with hy
    · subst hy; dsimp [ι]; rw [modeLockLift_star]; exact (Bool.and_eq_true _ _).mp hxy |>.1
    · exact hxy
  have hqfree : ¬G.hasDirectedCycleLe q → ¬Gstar.hasDirectedCycleLe q := by
    intro hfree ⟨k, hk1, hkq, x, hwx⟩
    exact hfree ⟨k, hk1, hkq, ι x, binaryWalkMap ι hhom hwx⟩
  have hout : ∀ x : Fin (n - 1), Gstar.outNbrs x = φ (G.outNbrs (ι x)) := by
    intro x; ext y
    simp only [OrientedDigraph.outNbrs, φ, modeLockPhi, Gstar, modeLockQuotient, ι,
      Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> simp [Bool.and_eq_true]
  have hdel : ∀ x : Fin (n - 1), φ (Finset.univ.erase (ι x)) = Finset.univ.erase x := by
    intro x; ext y
    simp only [φ, modeLockPhi, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    by_cases hy : y = modeLockStar a b hab
    · rw [ite_eq_left hy]
      have hιy : ι y = a := hy ▸ modeLockLift_star a b hab
      have hne_b : b ≠ ι x := (modeLockLift_ne_b a b hab x).symm
      constructor
      · rintro ⟨ha_ne, _⟩ heq; subst heq; exact ha_ne hιy.symm
      · intro hyx
        exact ⟨fun h => hyx (modeLockLift_inj a b hab (hιy.trans h)), hne_b⟩
    · rw [ite_eq_right hy]
      exact ⟨fun h heq => h (congrArg ι heq), fun h heq => h (modeLockLift_inj a b hab heq)⟩
  refine ⟨hhom, hqfree, hout, hdel, ?_⟩
  intro 𝕜 _ u hua hub hu0 S
  -- Explicit bijection: restrict `x` to `φ S` via `x (ι y)`!
  let toF : { x : Fin n → 𝕜 // (∑ v : Fin n, u v * x v = 0) ∧ (∀ v : Fin n, v ∉ S → x v = 0) } →
      (φ S → 𝕜) := fun x y => x.1 (ι y.1)
  let invF : (φ S → 𝕜) →
      { x : Fin n → 𝕜 // (∑ v : Fin n, u v * x v = 0) ∧ (∀ v : Fin n, v ∉ S → x v = 0) } := fun f =>
    ⟨fun v =>
      if hvb : v = b then
        if hstar : modeLockStar a b hab ∈ φ S then -(u a / u b) * f ⟨modeLockStar a b hab, hstar⟩ else 0
      else
        let y := (modeLockLift_surj_ne_b a b hab v hvb).choose
        if hy : y ∈ φ S then f ⟨y, hy⟩ else 0,
     by
       have hsum2 : ∀ g : Fin n → 𝕜, ∑ v : Fin n, u v * g v = u a * g a + u b * g b := fun g => by
         have hsub : ({a, b} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
         rw [← Finset.sum_subset hsub (fun v _ hv => by
           simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
           rw [hu0 v hv.1 hv.2, zero_mul]), Finset.sum_pair hab]
       rw [hsum2]
       have hchoose_a : (modeLockLift_surj_ne_b a b hab a hab).choose = modeLockStar a b hab := rfl
       rw [dite_eq_right hab, dite_eq_left rfl, hchoose_a]
       by_cases hstar : modeLockStar a b hab ∈ φ S
       · rw [dite_eq_left hstar, dite_eq_left hstar]; field_simp [hub]; ring
       · rw [dite_eq_right hstar, dite_eq_right hstar]; ring,
     by
       intro v hvS
       dsimp only
       by_cases hvb : v = b
       · subst v; rw [dite_eq_left rfl, dite_eq_right]
         intro hstar
         have h := (Finset.mem_filter.mp hstar).2
         rw [ite_eq_left rfl] at h
         exact hvS h.2
       · rw [dite_eq_right hvb, dite_eq_right]
         intro hy
         have h := (Finset.mem_filter.mp hy).2
         have hιy : ι (modeLockLift_surj_ne_b a b hab v hvb).choose = v :=
           (modeLockLift_surj_ne_b a b hab v hvb).choose_spec
         split_ifs at h with hst
         · have hveq : v = a := hιy.symm.trans (hst ▸ modeLockLift_star a b hab)
           exact hvS (hveq ▸ h.1)
         · dsimp [ι] at hιy; rw [hιy] at h; exact hvS h⟩
  refine ⟨⟨toF, invF, ?_, ?_⟩⟩
  · -- `invF (toF x) = x`
    intro ⟨x, hx_sum, hx_supp⟩
    apply Subtype.ext
    funext v
    have hsum2 : u a * x a + u b * x b = 0 := by
      have hsub : ({a, b} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_pair (f := fun w => u w * x w) hab, Finset.sum_subset hsub (fun w _ hw => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
        rw [hu0 w hw.1 hw.2, zero_mul])]
      exact hx_sum
    dsimp [invF, toF]
    by_cases hvb : v = b
    · subst v; rw [dite_eq_left rfl]
      by_cases hstar : modeLockStar a b hab ∈ φ S
      · rw [ite_eq_left hstar]; dsimp [ι]; rw [modeLockLift_star]
        have h1 : u b * x b = -(u a * x a) := eq_neg_of_add_eq_zero_right hsum2
        field_simp [hub]; linear_combination -h1
      · rw [ite_eq_right hstar]
        have hab_not : ¬(a ∈ S ∧ b ∈ S) := fun h => hstar (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [ite_eq_left rfl]; exact h⟩)
        by_cases hbS : b ∈ S
        · have haS : a ∉ S := fun ha => hab_not ⟨ha, hbS⟩
          have hxa0 : x a = 0 := hx_supp a haS
          rw [hxa0, mul_zero, zero_add] at hsum2
          exact (mul_eq_zero.mp hsum2).resolve_left hub |>.symm
        · exact (hx_supp b hbS).symm
    · rw [dite_eq_right hvb]
      have hιy : ι (modeLockLift_surj_ne_b a b hab v hvb).choose = v :=
        (modeLockLift_surj_ne_b a b hab v hvb).choose_spec
      by_cases hy : (modeLockLift_surj_ne_b a b hab v hvb).choose ∈ φ S
      · rw [ite_eq_left hy, hιy]
      · rw [ite_eq_right hy]
        by_cases hst : (modeLockLift_surj_ne_b a b hab v hvb).choose = modeLockStar a b hab
        · have hva : v = a := hιy.symm.trans (hst ▸ modeLockLift_star a b hab)
          subst v
          have hab_not : ¬(a ∈ S ∧ b ∈ S) := fun h =>
            hy (hst ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [ite_eq_left rfl]; exact h⟩)
          by_cases haS : a ∈ S
          · have hbS : b ∉ S := fun hb => hab_not ⟨haS, hb⟩
            have hxb0 : x b = 0 := hx_supp b hbS
            rw [hxb0, mul_zero, add_zero] at hsum2
            exact (mul_eq_zero.mp hsum2).resolve_left hua |>.symm
          · exact (hx_supp a haS).symm
        · have hvS : v ∉ S := fun hv => by
            dsimp [ι] at hιy
            exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [ite_eq_right hst, hιy]; exact hv⟩)
          exact (hx_supp v hvS).symm
  · -- `toF (invF f) = f`
    intro f
    funext ⟨y, hy⟩
    dsimp [toF, invF]
    have hne_b : ι y ≠ b := modeLockLift_ne_b a b hab y
    rw [dite_eq_right hne_b]
    have hch : (modeLockLift_surj_ne_b a b hab (ι y) hne_b).choose = y :=
      modeLockLift_inj a b hab (modeLockLift_surj_ne_b a b hab (ι y) hne_b).choose_spec
    simp [hch, hy]

end DATG.Capstone
