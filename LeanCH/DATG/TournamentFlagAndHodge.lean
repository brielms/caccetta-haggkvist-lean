/-
  LeanCH/DATG/TournamentFlagAndHodge.lean
  Stage `§5.23` Modular Leaf Module #1 (Module 25) — Directed Flag-Complex,
  Simplicial Hodge, Universal `2 / √3` Weighted-Eulerian `CH(4)`, Variational
  Huber-Tilt Identity, Fractional Cyclic Balance Lift, and Sharp Circulation-Span
  Theory for ALL Finite Tournaments (`Ext #2` Thms 1(3), 2(3), 3, 4, 6(1)):

  - **Part 1 — Directed Flag-Complex & Simplicial Hodge (`Ext #2 Thm 3`):**
    `transHypCount`, `cyc3Count`, `IsCirculation`,
    `tournament_simplicial_hodge_split`,
    `tournament_hypotenuse_cycle_balance`,
    `tournament_subtournament_hyp_sum`,
    `tournament_circulation_conservation`,
    `tournament_moon_three_cycle_identity`,
    `tournament_c3Total_le`,
    `eulerian_dtm_master_conservation`.
  - **Part 2 — Unconditional All-`n` `2 / √3` Bound & Exact `n ≤ 7` Closure (`Ext #2 Thm 4`):**
    `IsFractionalDTM`,
    `fractional_dtm_circulation_real_t_bound`,
    `fractional_dtm_circulation_int_t_bound`,
    `fractional_dtm_circulation_sqrt_bound`,
    `fractional_dtm_circulation_two_div_sqrt3_bound`,
    `fractional_dtm_circulation_closed_le_7`,
    `unweighted_eulerian_qfree4_two_div_sqrt3`,
    `weightedEulerianCH4_unconditional_two_div_sqrt3`.
  - **Part 3 — Huber-Tilt Identity, Fractional Cyclic Lift & Circulation Span (`Ext #2 Thms 1(3), 2(3), 6(1)`):**
    `huberPenalty`, `huberTiltFunctional`, `transitiveTournament`,
    `huberTilt_transitive_tournament_eq_half`,
    `fractional_dtm_eulerian_iff_unbalanced`,
    `discrete_circulation_span_ineq`.

  Part of the modularized `DATG.Capstone` theorem catalog.
-/
import LeanCH.DATG.GeneralReductionsAndTransfer

open scoped BigOperators
open Finset

namespace DATG.Capstone

/-! ==========================================================================
    §5.23A. Directed Flag-Complex, Hodge Split, Universal `2 / √3` Bound,
            Huber-Tilt Identity, Fractional Lift & Circulation Span
    ========================================================================== -/

/-! ### Part 1 — Flag-Complex & Simplicial Hodge (`Ext #2 Thm 3`) -/

/-- Number of transitive triangles in `T` with hypotenuse `(u, v)`:
    `h_T(u, v) = |O_T(u) ∩ I_T(v)|`. -/
def transHypCount {n : ℕ} (T : OrientedDigraph n) (u v : Fin n) : ℕ :=
  (T.outNbrs u ∩ T.inNbrs v).card

/-- Number of directed 3-cycles in `T` containing the arc `(u, v)`:
    `c_3(u, v) = |I_T(u) ∩ O_T(v)|`. -/
def cyc3Count {n : ℕ} (T : OrientedDigraph n) (u v : Fin n) : ℕ :=
  (T.inNbrs u ∩ T.outNbrs v).card

/-- A real edge function `x : Fin n → Fin n → ℝ` is a circulation if in-flow equals out-flow
    at every vertex. -/
def IsCirculation {n : ℕ} (x : Fin n → Fin n → ℝ) : Prop :=
  ∀ v : Fin n, ∑ u : Fin n, x u v = ∑ w : Fin n, x v w

private lemma tournament_adj_or_rev {n : ℕ} {T : OrientedDigraph n} (hT : IsTournament T)
    {u v : Fin n} (huv : u ≠ v) : T.adj u v = true ∨ T.adj v u = true :=
  hT u v huv

private lemma tournament_sum_outDeg {n : ℕ} {T : OrientedDigraph n} (hT : IsTournament T) :
    2 * ∑ u : Fin n, T.outDeg u = n * (n - 1) := by
  have hswap : ∑ u : Fin n, T.outDeg u = ∑ u : Fin n, T.inDeg u := by
    simp only [OrientedDigraph.outDeg, OrientedDigraph.inDeg, OrientedDigraph.outNbrs,
      OrientedDigraph.inNbrs, Finset.card_filter]
    exact Finset.sum_comm
  have hsum : ∑ u : Fin n, (T.outDeg u + T.inDeg u) = n * (n - 1) := by
    calc ∑ u : Fin n, (T.outDeg u + T.inDeg u)
        = ∑ u : Fin n, (Finset.univ.erase u).card := Finset.sum_congr rfl fun u _ => by
            have hdj : Disjoint (T.outNbrs u) (T.inNbrs u) :=
              Finset.disjoint_left.mpr fun v h1 h2 => by
                have := T.antisymm u v (Finset.mem_filter.mp h1).2
                rw [(Finset.mem_filter.mp h2).2] at this; cases this
            change (T.outNbrs u).card + (T.inNbrs u).card = _
            rw [← Finset.card_union_of_disjoint hdj]
            congr 1; ext v
            simp only [Finset.mem_union, OrientedDigraph.outNbrs, OrientedDigraph.inNbrs,
              Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
            constructor
            · rintro (h | h)
              · exact ⟨(fun heq => by subst heq; rw [T.irrefl] at h; cases h), trivial⟩
              · exact ⟨(fun heq => by subst heq; rw [T.irrefl] at h; cases h), trivial⟩
            · rintro ⟨hne, _⟩; exact hT u v (Ne.symm hne)
      _ = ∑ _u : Fin n, (n - 1) := Finset.sum_congr rfl fun u _ => by
            rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin]
      _ = n * (n - 1) := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
  rw [Finset.sum_add_distrib, ← hswap] at hsum
  omega

/-- Helper: general skew-symmetric simplicial Hodge identity on `K_n` (unweighted). -/
lemma skew_simplicial_hodge_identity {n : ℕ} (ω : Fin n → Fin n → ℝ)
    (hskew : ∀ u v : Fin n, ω v u = -ω u v) :
    (1 / 6 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, (ω u v + ω v w + ω w u) ^ 2 +
      ∑ v : Fin n, (∑ u : Fin n, ω u v) ^ 2 =
    ((n : ℝ) / 2) * ∑ u : Fin n, ∑ v : Fin n, (ω u v) ^ 2 := by
  have hsq1 : ∑ u : Fin n, ∑ v : Fin n, ∑ _w : Fin n, (ω u v) ^ 2 =
      (n : ℝ) * ∑ u : Fin n, ∑ v : Fin n, (ω u v) ^ 2 := by
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Finset.mul_sum]
  have hsq2 : ∑ _u : Fin n, ∑ v : Fin n, ∑ w : Fin n, (ω v w) ^ 2 =
      (n : ℝ) * ∑ u : Fin n, ∑ v : Fin n, (ω u v) ^ 2 := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hsq3 : ∑ u : Fin n, ∑ _v : Fin n, ∑ w : Fin n, (ω w u) ^ 2 =
      (n : ℝ) * ∑ u : Fin n, ∑ v : Fin n, (ω u v) ^ 2 := by
    calc ∑ u : Fin n, ∑ _v : Fin n, ∑ w : Fin n, (ω w u) ^ 2
        = ∑ u : Fin n, (n : ℝ) * ∑ w : Fin n, (ω w u) ^ 2 :=
            Finset.sum_congr rfl fun u _ => by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ = (n : ℝ) * ∑ u : Fin n, ∑ w : Fin n, (ω w u) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = (n : ℝ) * ∑ w : Fin n, ∑ u : Fin n, (ω w u) ^ 2 := by rw [Finset.sum_comm]
  have hcr1 : ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ω u v * ω v w =
      -∑ v : Fin n, (∑ u : Fin n, ω u v) ^ 2 := by
    calc ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ω u v * ω v w
        = ∑ v : Fin n, ∑ u : Fin n, ∑ w : Fin n, ω u v * ω v w := Finset.sum_comm
      _ = ∑ v : Fin n, (∑ u : Fin n, ω u v) * (∑ w : Fin n, ω v w) :=
            Finset.sum_congr rfl fun v _ => by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ v : Fin n, (∑ u : Fin n, ω u v) * (-(∑ w : Fin n, ω w v)) :=
            Finset.sum_congr rfl fun v _ => by
              congr 1; rw [← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun w _ => hskew w v
      _ = -∑ v : Fin n, (∑ u : Fin n, ω u v) ^ 2 := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun v _ => by ring
  have hcr2 : ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ω v w * ω w u =
      ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ω u v * ω v w := by
    calc ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ω v w * ω w u
        = ∑ v : Fin n, ∑ u : Fin n, ∑ w : Fin n, ω v w * ω w u := Finset.sum_comm
      _ = ∑ v : Fin n, ∑ w : Fin n, ∑ u : Fin n, ω v w * ω w u :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hcr3 : ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ω w u * ω u v =
      ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ω u v * ω v w := by
    calc ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ω w u * ω u v
        = ∑ u : Fin n, ∑ w : Fin n, ∑ v : Fin n, ω w u * ω u v :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ w : Fin n, ∑ u : Fin n, ∑ v : Fin n, ω w u * ω u v := Finset.sum_comm
  have hmul2 : ∀ (g : Fin n → Fin n → Fin n → ℝ),
      ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, 2 * g u v w =
      2 * ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, g u v w := fun g => by
    simp only [← Finset.mul_sum]
  have h1 : ∀ u v w : Fin n, (ω u v + ω v w + ω w u) ^ 2 =
      ((ω u v) ^ 2 + (ω v w) ^ 2 + (ω w u) ^ 2) +
        (2 * (ω u v * ω v w) + 2 * (ω v w * ω w u) + 2 * (ω w u * ω u v)) :=
    fun u v w => by ring
  simp_rw [h1]
  simp only [Finset.sum_add_distrib]
  rw [hmul2, hmul2, hmul2, hsq1, hsq2, hsq3, hcr2, hcr3, hcr1]
  ring

/-- **Theorem 3(1) (`Ext #2` Eq. 3.1) — Exact Simplicial Hodge 1-Laplacian Split:**
    For any tournament `T` and any 1-cochain `x` supported on `T.adj`,
    `n * ‖x‖² = ‖∂₁ x‖² + ‖d₁^tr x‖² + ‖d₁^cyc x‖²`. -/
theorem tournament_simplicial_hodge_split {n : ℕ} (T : OrientedDigraph n) (hT : IsTournament T)
    (x : Fin n → Fin n → ℝ) (hsupp : ∀ u v : Fin n, T.adj u v = false → x u v = 0) :
    (n : ℝ) * ∑ u : Fin n, ∑ v : Fin n, (x u v) ^ 2 =
      (∑ v : Fin n, (∑ u : Fin n, x u v - ∑ w : Fin n, x v w) ^ 2) +
      (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
        if T.adj u v = true ∧ T.adj v w = true ∧ T.adj u w = true then
          (x u v + x v w - x u w) ^ 2 else 0) +
      (1 / 3 : ℝ) * (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
        if T.adj u v = true ∧ T.adj v w = true ∧ T.adj w u = true then
          (x u v + x v w + x w u) ^ 2 else 0) := by
  let ω : Fin n → Fin n → ℝ := fun u v => x u v - x v u
  have hskew : ∀ u v, ω v u = -ω u v := fun u v => by dsimp [ω]; ring
  have hdiag : ∀ u, ω u u = 0 := fun u => by dsimp [ω]; ring
  have hnorm : ∑ u : Fin n, ∑ v : Fin n, (ω u v) ^ 2 =
      2 * ∑ u : Fin n, ∑ v : Fin n, (x u v) ^ 2 := by
    have hpt : ∀ u v : Fin n, (ω u v) ^ 2 = (x u v) ^ 2 + (x v u) ^ 2 := fun u v => by
      have h0 : x u v * x v u = 0 := by
        by_cases h : T.adj u v = true
        · rw [hsupp v u (T.antisymm u v h), mul_zero]
        · rw [hsupp u v (Bool.eq_false_iff.mpr h), zero_mul]
      dsimp [ω]; nlinarith
    simp_rw [hpt, Finset.sum_add_distrib]
    have hsw : ∑ u : Fin n, ∑ v : Fin n, (x v u) ^ 2 = ∑ u : Fin n, ∑ v : Fin n, (x u v) ^ 2 :=
      Finset.sum_comm
    linarith
  have hbdry : ∀ v : Fin n, ∑ u : Fin n, ω u v = ∑ u : Fin n, x u v - ∑ w : Fin n, x v w :=
    fun v => by simp only [ω, Finset.sum_sub_distrib]
  -- Partition ordered triples `(u, v, w)` into the 6 permutations of each transitive triple
  -- and the 6 permutations of each cyclic triple (repeated vertices contribute 0).
  let f : Fin n → Fin n → Fin n → ℝ := fun u v w => (ω u v + ω v w + ω w u) ^ 2
  have hf_swap12 : ∀ u v w, f v u w = f u v w := fun u v w => by
    dsimp [f]; rw [hskew u v, hskew w u, hskew v w]; ring
  have hf_cyc : ∀ u v w, f v w u = f u v w := fun u v w => by dsimp [f]; ring
  have hf_swap13 : ∀ u v w, f w v u = f u v w := fun u v w => by
    dsimp [f]; rw [hskew u v, hskew v w, hskew w u]; ring
  have hf_swap23 : ∀ u v w, f u w v = f u v w := fun u v w => by
    dsimp [f]; rw [hskew v w, hskew w u, hskew u v]; ring
  have hf_diag12 : ∀ u w, f u u w = 0 := fun u w => by
    dsimp [f]; rw [hdiag u, hskew u w]; ring
  have hf_diag13 : ∀ u v, f u v u = 0 := fun u v => by
    rw [hf_swap23, hf_diag12]
  have hf_diag23 : ∀ u v, f u v v = 0 := fun u v => by
    dsimp [f]; rw [hdiag v, hskew v u]; ring
  let TR : Fin n → Fin n → Fin n → Prop :=
    fun u v w => T.adj u v = true ∧ T.adj v w = true ∧ T.adj u w = true
  let CY : Fin n → Fin n → Fin n → Prop :=
    fun u v w => T.adj u v = true ∧ T.adj v w = true ∧ T.adj w u = true
  have : DecidablePred fun p : Fin n × Fin n × Fin n => TR p.1 p.2.1 p.2.2 :=
    fun _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))
  have : DecidablePred fun p : Fin n × Fin n × Fin n => CY p.1 p.2.1 p.2.2 :=
    fun _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))
  have htriple_sum :
      ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, f u v w =
        6 * (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, if TR u v w then f u v w else 0) +
        2 * (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, if CY u v w then f u v w else 0) := by
    let pTR : Fin n → Fin n → Fin n → ℝ := fun u v w => if TR u v w then f u v w else 0
    let pCY : Fin n → Fin n → Fin n → ℝ := fun u v w => if CY u v w then f u v w else 0
    have hpt : ∀ u v w : Fin n, f u v w =
        (pTR u v w + pTR u w v + pTR v u w + pTR v w u + pTR w u v + pTR w v u) +
        (pCY u v w + pCY w v u) := fun u v w => by
      by_cases h12 : u = v
      · subst h12
        simp only [hf_diag12, pTR, pCY, TR, CY, T.irrefl, Bool.false_eq_true, false_and,
          and_false, ↓reduceIte, add_zero]
      by_cases h23 : v = w
      · subst h23
        simp only [hf_diag23, pTR, pCY, TR, CY, T.irrefl, Bool.false_eq_true, false_and,
          and_false, ↓reduceIte, add_zero]
      by_cases h13 : u = w
      · subst h13
        simp only [hf_diag13, pTR, pCY, TR, CY, T.irrefl, Bool.false_eq_true, false_and,
          and_false, ↓reduceIte, add_zero]
      have hne21 : v ≠ u := Ne.symm h12
      have hne32 : w ≠ v := Ne.symm h23
      have hne31 : w ≠ u := Ne.symm h13
      rcases hT u v h12 with huv | hvu <;>
      rcases hT v w h23 with hvw | hwv <;>
      rcases hT u w h13 with huw | hwu
      · simp [pTR, pCY, TR, CY, huv, hvw, huw,
          T.antisymm u v huv, T.antisymm v w hvw, T.antisymm u w huw]
      · simp [pTR, pCY, TR, CY, huv, hvw, hwu,
          T.antisymm u v huv, T.antisymm v w hvw, T.antisymm w u hwu]
      · simp [pTR, pCY, TR, CY, huv, hwv, huw,
          T.antisymm u v huv, T.antisymm w v hwv, T.antisymm u w huw, hf_swap23 u v w]
      · simp [pTR, pCY, TR, CY, huv, hwv, hwu,
          T.antisymm u v huv, T.antisymm w v hwv, T.antisymm w u hwu]
        exact hf_cyc w u v
      · simp [pTR, pCY, TR, CY, hvu, hvw, huw,
          T.antisymm v u hvu, T.antisymm v w hvw, T.antisymm u w huw, hf_swap12 u v w]
      · simp [pTR, pCY, TR, CY, hvu, hvw, hwu,
          T.antisymm v u hvu, T.antisymm v w hvw, T.antisymm w u hwu]
        exact (hf_cyc u v w).symm
      · simp [pTR, pCY, TR, CY, hvu, hwv, huw,
          T.antisymm v u hvu, T.antisymm w v hwv, T.antisymm u w huw, hf_swap13 u v w]
      · simp [pTR, pCY, TR, CY, hvu, hwv, hwu,
          T.antisymm v u hvu, T.antisymm w v hwv, T.antisymm w u hwu, hf_swap13 u v w]
    have hsplit_sum : ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, f u v w =
        ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
          ((pTR u v w + pTR u w v + pTR v u w + pTR v w u + pTR w u v + pTR w v u) +
           (pCY u v w + pCY w v u)) :=
      Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
        Finset.sum_congr rfl fun w _ => hpt u v w
    rw [hsplit_sum]
    simp only [Finset.sum_add_distrib]
    have htr1 : ∑ u, ∑ v, ∑ w, pTR u w v = ∑ u, ∑ v, ∑ w, pTR u v w :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have htr2 : ∑ u, ∑ v, ∑ w, pTR v u w = ∑ u, ∑ v, ∑ w, pTR u v w := Finset.sum_comm
    have htr3 : ∑ u, ∑ v, ∑ w, pTR v w u = ∑ u, ∑ v, ∑ w, pTR u v w := by
      calc ∑ u, ∑ v, ∑ w, pTR v w u = ∑ v, ∑ u, ∑ w, pTR v w u := Finset.sum_comm
        _ = ∑ v, ∑ w, ∑ u, pTR v w u := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have htr4 : ∑ u, ∑ v, ∑ w, pTR w u v = ∑ u, ∑ v, ∑ w, pTR u v w := by
      calc ∑ u, ∑ v, ∑ w, pTR w u v = ∑ u, ∑ w, ∑ v, pTR w u v :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ w, ∑ u, ∑ v, pTR w u v := Finset.sum_comm
    have htr5 : ∑ u, ∑ v, ∑ w, pTR w v u = ∑ u, ∑ v, ∑ w, pTR u v w := by
      calc ∑ u, ∑ v, ∑ w, pTR w v u = ∑ u, ∑ w, ∑ v, pTR w v u :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ w, ∑ u, ∑ v, pTR w v u := Finset.sum_comm
        _ = ∑ w, ∑ v, ∑ u, pTR w v u := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have hcy1 : ∑ u, ∑ v, ∑ w, pCY w v u = ∑ u, ∑ v, ∑ w, pCY u v w := by
      calc ∑ u, ∑ v, ∑ w, pCY w v u = ∑ u, ∑ w, ∑ v, pCY w v u :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ w, ∑ u, ∑ v, pCY w v u := Finset.sum_comm
        _ = ∑ w, ∑ v, ∑ u, pCY w v u := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [htr1, htr2, htr3, htr4, htr5, hcy1]
    ring
  have hf_tr : ∑ u, ∑ v, ∑ w, (if TR u v w then f u v w else 0) =
      ∑ u, ∑ v, ∑ w, (if TR u v w then (x u v + x v w - x u w) ^ 2 else 0) :=
    Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun w _ => by
        by_cases h : TR u v w
        · rcases h with ⟨h1, h2, h3⟩
          simp only [ite_eq_left (show TR u v w from ⟨h1, h2, h3⟩), f, ω]
          rw [hsupp v u (T.antisymm u v h1), hsupp w v (T.antisymm v w h2),
            hsupp w u (T.antisymm u w h3)]; ring
        · simp [h]
  have hf_cy : ∑ u, ∑ v, ∑ w, (if CY u v w then f u v w else 0) =
      ∑ u, ∑ v, ∑ w, (if CY u v w then (x u v + x v w + x w u) ^ 2 else 0) :=
    Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun w _ => by
        by_cases h : CY u v w
        · rcases h with ⟨h1, h2, h3⟩
          simp only [ite_eq_left (show CY u v w from ⟨h1, h2, h3⟩), f, ω]
          rw [hsupp v u (T.antisymm u v h1), hsupp w v (T.antisymm v w h2),
            hsupp u w (T.antisymm w u h3)]; ring
        · simp [h]
  have hhodge := skew_simplicial_hodge_identity ω hskew
  rw [hnorm] at hhodge
  simp_rw [hbdry] at hhodge
  change (1 / 6 : ℝ) * (∑ u, ∑ v, ∑ w, f u v w) + _ = _ at hhodge
  rw [htriple_sum, hf_tr, hf_cy] at hhodge
  linarith

/-- **Theorem 3(2) (`Ext #2` Eq. 3.2) — Hypotenuse-Cycle Balance Law:**
    For every arc `(u, v)` of a tournament `T`,
    `c_3(u, v) - h_T(u, v) = 1 + d_T^+(v) - d_T^+(u)`. -/
theorem tournament_hypotenuse_cycle_balance {n : ℕ} (T : OrientedDigraph n) (hT : IsTournament T)
    {u v : Fin n} (huv : T.adj u v = true) :
    (cyc3Count T u v : ℤ) - (transHypCount T u v : ℤ) =
      1 + (T.outDeg v : ℤ) - (T.outDeg u : ℤ) := by
  have huv_ne : u ≠ v := by rintro rfl; rw [T.irrefl] at huv; cases huv
  have hOu : T.outNbrs u = insert v ((T.outNbrs u ∩ T.outNbrs v) ∪ (T.outNbrs u ∩ T.inNbrs v)) := by
    ext w
    simp only [OrientedDigraph.outNbrs, OrientedDigraph.inNbrs, Finset.mem_insert,
      Finset.mem_union, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro huw
      by_cases hwv : w = v
      · exact Or.inl hwv
      · rcases hT v w (Ne.symm hwv) with hvw | hwv'
        · exact Or.inr (Or.inl ⟨huw, hvw⟩)
        · exact Or.inr (Or.inr ⟨huw, hwv'⟩)
    · rintro (rfl | ⟨h, _⟩ | ⟨h, _⟩) <;> assumption
  have hOv : T.outNbrs v = (T.outNbrs u ∩ T.outNbrs v) ∪ (T.inNbrs u ∩ T.outNbrs v) := by
    ext w
    simp only [OrientedDigraph.outNbrs, OrientedDigraph.inNbrs,
      Finset.mem_union, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hvw
      have hwu_ne : w ≠ u := by intro h; rw [h] at hvw; rw [T.antisymm u v huv] at hvw; cases hvw
      rcases hT u w (Ne.symm hwu_ne) with huw | hwu
      · exact Or.inl ⟨huw, hvw⟩
      · exact Or.inr ⟨hwu, hvw⟩
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> assumption
  have hd_u : Disjoint (T.outNbrs u ∩ T.outNbrs v) (T.outNbrs u ∩ T.inNbrs v) :=
    Finset.disjoint_left.mpr fun w h1 h2 => by
      have hvw := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
      have hwv := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2
      rw [T.antisymm v w hvw] at hwv; cases hwv
  have hnot_v : v ∉ (T.outNbrs u ∩ T.outNbrs v) ∪ (T.outNbrs u ∩ T.inNbrs v) := fun hm => by
    rcases Finset.mem_union.mp hm with h1 | h2
    · have := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2; rw [T.irrefl] at this; cases this
    · have := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2; rw [T.irrefl] at this; cases this
  have hd_v : Disjoint (T.outNbrs u ∩ T.outNbrs v) (T.inNbrs u ∩ T.outNbrs v) :=
    Finset.disjoint_left.mpr fun w h1 h2 => by
      have huw := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).1).2
      have hwu := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).1).2
      rw [T.antisymm u w huw] at hwu; cases hwu
  have hcu : T.outDeg u = 1 + (T.outNbrs u ∩ T.outNbrs v).card + transHypCount T u v := by
    change (T.outNbrs u).card = _
    conv_lhs => rw [hOu]
    rw [Finset.card_insert_of_notMem hnot_v, Finset.card_union_of_disjoint hd_u]
    dsimp [transHypCount]; omega
  have hcv : T.outDeg v = (T.outNbrs u ∩ T.outNbrs v).card + cyc3Count T u v := by
    change (T.outNbrs v).card = _
    conv_lhs => rw [hOv]
    rw [Finset.card_union_of_disjoint hd_v]
    dsimp [cyc3Count]
  omega

/-- **Theorem 3(2) (`Ext #2` Landau Subtournament Arc-Counting):**
    For every vertex `u` of a tournament `T` and every subset `S ⊆ O_T(u)`,
    `S.card * (S.card - 1) ≤ 2 * ∑ v ∈ S, transHypCount T u v`. -/
theorem tournament_subtournament_hyp_sum {n : ℕ} (T : OrientedDigraph n) (hT : IsTournament T)
    (u : Fin n) (S : Finset (Fin n)) (hS : S ⊆ T.outNbrs u) :
    S.card * (S.card - 1) ≤ 2 * ∑ v ∈ S, transHypCount T u v := by
  have hsub : 2 * ∑ v ∈ S, (S ∩ T.inNbrs v).card = S.card * (S.card - 1) := by
    have hsum : ∑ v ∈ S, ((S ∩ T.inNbrs v).card + (S ∩ T.outNbrs v).card) =
        S.card * (S.card - 1) := by
      calc ∑ v ∈ S, ((S ∩ T.inNbrs v).card + (S ∩ T.outNbrs v).card)
          = ∑ v ∈ S, (S.erase v).card := Finset.sum_congr rfl fun v _ => by
              have hdj : Disjoint (S ∩ T.inNbrs v) (S ∩ T.outNbrs v) :=
                Finset.disjoint_left.mpr fun w h1 h2 => by
                  have := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
                  have h2' := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2
                  rw [T.antisymm w v this] at h2'; cases h2'
              rw [← Finset.card_union_of_disjoint hdj]
              congr 1; ext w
              simp only [Finset.mem_union, Finset.mem_inter, OrientedDigraph.inNbrs,
                OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_erase]
              constructor
              · rintro (⟨hwS, hwv⟩ | ⟨hwS, hvw⟩)
                · exact ⟨(fun heq => by subst heq; rw [T.irrefl] at hwv; cases hwv), hwS⟩
                · exact ⟨(fun heq => by subst heq; rw [T.irrefl] at hvw; cases hvw), hwS⟩
              · rintro ⟨hne, hwS⟩
                rcases hT w v hne with h | h
                · exact Or.inl ⟨hwS, h⟩
                · exact Or.inr ⟨hwS, h⟩
        _ = ∑ _v ∈ S, (S.card - 1) := Finset.sum_congr rfl fun v hv => Finset.card_erase_of_mem hv
        _ = S.card * (S.card - 1) := by rw [Finset.sum_const, smul_eq_mul]
    have hsw : ∑ v ∈ S, (S ∩ T.outNbrs v).card = ∑ v ∈ S, (S ∩ T.inNbrs v).card := by
      calc ∑ v ∈ S, (S ∩ T.outNbrs v).card
          = ∑ v ∈ S, ∑ w ∈ S, if T.adj v w = true then 1 else 0 :=
              Finset.sum_congr rfl fun v _ => by
                rw [← Finset.card_filter]; congr 1; ext w
                simp [OrientedDigraph.outNbrs]
        _ = ∑ w ∈ S, ∑ v ∈ S, if T.adj v w = true then 1 else 0 := Finset.sum_comm
        _ = ∑ w ∈ S, (S ∩ T.inNbrs w).card :=
              Finset.sum_congr rfl fun w _ => by
                rw [← Finset.card_filter]; congr 1; ext v
                simp [OrientedDigraph.inNbrs]
    rw [Finset.sum_add_distrib, hsw] at hsum
    omega
  rw [← hsub]
  refine Nat.mul_le_mul_left 2 (Finset.sum_le_sum fun v _ => ?_)
  exact Finset.card_le_card (Finset.inter_subset_inter_right hS)

/-- **Theorem 3(3) (`Ext #2` Eq. 3.3) — Universal Circulation Conservation Law:**
    For every circulation `x` supported on `T.adj`,
    `∑ u, ∑ v, x u v * c_3(u, v) = ∑ u, ∑ v, x u v * h_T(u, v) + ∑ u, ∑ v, x u v`. -/
theorem tournament_circulation_conservation {n : ℕ} (T : OrientedDigraph n) (hT : IsTournament T)
    (x : Fin n → Fin n → ℝ) (hsupp : ∀ u v : Fin n, T.adj u v = false → x u v = 0)
    (hcirc : IsCirculation x) :
    ∑ u : Fin n, ∑ v : Fin n, x u v * (cyc3Count T u v : ℝ) =
      (∑ u : Fin n, ∑ v : Fin n, x u v * (transHypCount T u v : ℝ)) +
      (∑ u : Fin n, ∑ v : Fin n, x u v) := by
  have hdiff : ∑ u : Fin n, ∑ v : Fin n, x u v * ((T.outDeg v : ℝ) - (T.outDeg u : ℝ)) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ u : Fin n, ∑ v : Fin n, x u v * (T.outDeg v : ℝ) =
        ∑ v : Fin n, (∑ u : Fin n, x u v) * (T.outDeg v : ℝ) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ => (Finset.sum_mul _ _ _).symm
    have h2 : ∑ u : Fin n, ∑ v : Fin n, x u v * (T.outDeg u : ℝ) =
        ∑ u : Fin n, (∑ v : Fin n, x u v) * (T.outDeg u : ℝ) :=
      Finset.sum_congr rfl fun u _ => (Finset.sum_mul _ _ _).symm
    rw [h1, h2, sub_eq_zero]
    exact Finset.sum_congr rfl fun v _ => by rw [hcirc v]
  have hpt : ∀ u v : Fin n, x u v * (cyc3Count T u v : ℝ) =
      x u v * (transHypCount T u v : ℝ) + x u v +
        x u v * ((T.outDeg v : ℝ) - (T.outDeg u : ℝ)) := fun u v => by
    by_cases h : T.adj u v = true
    · have hb : (cyc3Count T u v : ℝ) - (transHypCount T u v : ℝ) =
          1 + (T.outDeg v : ℝ) - (T.outDeg u : ℝ) := by
        exact_mod_cast tournament_hypotenuse_cycle_balance T hT h
      linear_combination x u v * hb
    · rw [hsupp u v (Bool.eq_false_iff.mpr h)]; ring
  simp_rw [hpt, Finset.sum_add_distrib, hdiff, add_zero]

/-- **Moon's Exact 3-Cycle Identity:**
    For every tournament `T` on `n` vertices, writing `c3Total = ∑_{u→v} c_3(u, v) = 3 |C_3(T)|`,
    `8 * c3Total + 3 * ∑ u, (2 * d_T^+(u) - (n - 1))² = n * (n - 1) * (n + 1)`. -/
theorem tournament_moon_three_cycle_identity {n : ℕ} (T : OrientedDigraph n) (hT : IsTournament T) :
    8 * (∑ u : Fin n, ∑ v ∈ T.outNbrs u, (cyc3Count T u v : ℤ)) +
      3 * (∑ u : Fin n, (2 * (T.outDeg u : ℤ) - ((n : ℤ) - 1)) ^ 2) =
    (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) + 1) := by
  have hsum_d_nat := tournament_sum_outDeg hT
  have hsum_d : 2 * ∑ u : Fin n, (T.outDeg u : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have hZ : ((2 * ∑ u : Fin n, T.outDeg u : ℕ) : ℤ) = ((n * (n - 1) : ℕ) : ℤ) := by
        exact_mod_cast hsum_d_nat
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, Nat.cast_mul, Nat.cast_sub hn1,
        Nat.cast_one] at hZ
      exact hZ
  have hsum_h : 2 * (∑ u : Fin n, ∑ v ∈ T.outNbrs u, (transHypCount T u v : ℤ)) =
      ∑ u : Fin n, (T.outDeg u : ℤ) * ((T.outDeg u : ℤ) - 1) := by
    have hpt : ∀ u : Fin n, 2 * ∑ v ∈ T.outNbrs u, (transHypCount T u v : ℤ) =
        (T.outDeg u : ℤ) * ((T.outDeg u : ℤ) - 1) := fun u => by
      have hsub : 2 * ∑ v ∈ T.outNbrs u, ((T.outNbrs u ∩ T.inNbrs v).card) =
          (T.outDeg u) * (T.outDeg u - 1) := by
        have h1 := tournament_subtournament_hyp_sum T hT u (T.outNbrs u) Subset.rfl
        have hsum : ∑ v ∈ T.outNbrs u, ((T.outNbrs u ∩ T.inNbrs v).card + (T.outNbrs u ∩ T.outNbrs v).card) =
            (T.outDeg u) * (T.outDeg u - 1) := by
          calc ∑ v ∈ T.outNbrs u, ((T.outNbrs u ∩ T.inNbrs v).card + (T.outNbrs u ∩ T.outNbrs v).card)
              = ∑ v ∈ T.outNbrs u, ((T.outNbrs u).erase v).card :=
                  Finset.sum_congr rfl fun v _ => by
                    have hdj : Disjoint (T.outNbrs u ∩ T.inNbrs v) (T.outNbrs u ∩ T.outNbrs v) :=
                      Finset.disjoint_left.mpr fun w h1 h2 => by
                        have := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
                        have h2' := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2
                        rw [T.antisymm w v this] at h2'; cases h2'
                    rw [← Finset.card_union_of_disjoint hdj]
                    congr 1; ext w
                    simp only [Finset.mem_union, Finset.mem_inter, OrientedDigraph.inNbrs,
                      OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and,
                      Finset.mem_erase]
                    constructor
                    · rintro (⟨hw, hwv⟩ | ⟨hw, hvw⟩)
                      · exact ⟨(fun h => by subst h; rw [T.irrefl] at hwv; cases hwv), hw⟩
                      · exact ⟨(fun h => by subst h; rw [T.irrefl] at hvw; cases hvw), hw⟩
                    · rintro ⟨hne, hw⟩
                      rcases hT w v hne with h | h
                      · exact Or.inl ⟨hw, h⟩
                      · exact Or.inr ⟨hw, h⟩
            _ = ∑ _v ∈ T.outNbrs u, ((T.outNbrs u).card - 1) :=
                  Finset.sum_congr rfl fun v hv => Finset.card_erase_of_mem hv
            _ = T.outDeg u * (T.outDeg u - 1) := by
                  rw [Finset.sum_const, smul_eq_mul]; rfl
        have hsw : ∑ v ∈ T.outNbrs u, (T.outNbrs u ∩ T.outNbrs v).card =
            ∑ v ∈ T.outNbrs u, (T.outNbrs u ∩ T.inNbrs v).card := by
          calc ∑ v ∈ T.outNbrs u, (T.outNbrs u ∩ T.outNbrs v).card
              = ∑ v ∈ T.outNbrs u, ∑ w ∈ T.outNbrs u, if T.adj v w = true then 1 else 0 :=
                  Finset.sum_congr rfl fun v _ => by
                    rw [← Finset.card_filter]; congr 1; ext w; simp [OrientedDigraph.outNbrs]
            _ = ∑ w ∈ T.outNbrs u, ∑ v ∈ T.outNbrs u, if T.adj v w = true then 1 else 0 :=
                  Finset.sum_comm
            _ = ∑ w ∈ T.outNbrs u, (T.outNbrs u ∩ T.inNbrs w).card :=
                  Finset.sum_congr rfl fun w _ => by
                    rw [← Finset.card_filter]; congr 1; ext v; simp [OrientedDigraph.inNbrs]
        rw [Finset.sum_add_distrib, hsw] at hsum; omega
      by_cases hd0 : T.outDeg u = 0
      · have hemp : T.outNbrs u = ∅ := Finset.card_eq_zero.mp hd0
        simp [hemp, hd0]
      · have hd1 : 1 ≤ T.outDeg u := Nat.pos_of_ne_zero hd0
        have hZ : ((2 * ∑ v ∈ T.outNbrs u, transHypCount T u v : ℕ) : ℤ) =
            ((T.outDeg u * (T.outDeg u - 1) : ℕ) : ℤ) := by
          exact_mod_cast hsub
        rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, Nat.cast_mul, Nat.cast_sub hd1,
          Nat.cast_one] at hZ
        exact hZ
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => hpt u
  have hbal : (∑ u : Fin n, ∑ v ∈ T.outNbrs u, (cyc3Count T u v : ℤ)) -
      (∑ u : Fin n, ∑ v ∈ T.outNbrs u, (transHypCount T u v : ℤ)) =
      (∑ u : Fin n, (T.outDeg u : ℤ)) +
      (∑ v : Fin n, (T.inDeg v : ℤ) * (T.outDeg v : ℤ)) -
      (∑ u : Fin n, (T.outDeg u : ℤ) ^ 2) := by
    have hL : (∑ u : Fin n, ∑ v ∈ T.outNbrs u, (cyc3Count T u v : ℤ)) -
        (∑ u : Fin n, ∑ v ∈ T.outNbrs u, (transHypCount T u v : ℤ)) =
        ∑ u : Fin n, ∑ v ∈ T.outNbrs u, (1 + (T.outDeg v : ℤ) - (T.outDeg u : ℤ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v hv =>
        tournament_hypotenuse_cycle_balance T hT (Finset.mem_filter.mp hv).2
    rw [hL]
    have hL_exp : ∑ u : Fin n, ∑ v ∈ T.outNbrs u, (1 + (T.outDeg v : ℤ) - (T.outDeg u : ℤ)) =
        (∑ u : Fin n, (T.outDeg u : ℤ)) +
        (∑ u : Fin n, ∑ v ∈ T.outNbrs u, (T.outDeg v : ℤ)) -
        (∑ u : Fin n, (T.outDeg u : ℤ) ^ 2) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_one]
      congr 1
      exact Finset.sum_congr rfl fun u _ => by
        change (T.outDeg u : ℤ) * (T.outDeg u : ℤ) = (T.outDeg u : ℤ) ^ 2; ring
    have hdv : ∑ u : Fin n, ∑ v ∈ T.outNbrs u, (T.outDeg v : ℤ) =
        ∑ v : Fin n, (T.inDeg v : ℤ) * (T.outDeg v : ℤ) := by
      calc ∑ u : Fin n, ∑ v ∈ T.outNbrs u, (T.outDeg v : ℤ)
          = ∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then (T.outDeg v : ℤ) else 0 :=
              Finset.sum_congr rfl fun u _ => Finset.sum_filter _ _
        _ = ∑ v : Fin n, ∑ u : Fin n, if T.adj u v = true then (T.outDeg v : ℤ) else 0 :=
              Finset.sum_comm
        _ = ∑ v : Fin n, (T.inDeg v : ℤ) * (T.outDeg v : ℤ) :=
              Finset.sum_congr rfl fun v _ => by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl
    rw [hL_exp, hdv]
  have hin_eq : ∀ v : Fin n, (T.inDeg v : ℤ) = ((n : ℤ) - 1) - (T.outDeg v : ℤ) := fun v => by
    have hpart : (T.outNbrs v).card + (T.inNbrs v).card = n - 1 := by
      have hdj : Disjoint (T.outNbrs v) (T.inNbrs v) :=
        Finset.disjoint_left.mpr fun w h1 h2 => by
          have := T.antisymm v w (Finset.mem_filter.mp h1).2
          rw [(Finset.mem_filter.mp h2).2] at this; cases this
      rw [← Finset.card_union_of_disjoint hdj]
      have heq : T.outNbrs v ∪ T.inNbrs v = Finset.univ.erase v := by
        ext w
        simp only [Finset.mem_union, OrientedDigraph.outNbrs, OrientedDigraph.inNbrs,
          Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        constructor
        · rintro (h | h)
          · exact ⟨(fun heq => by subst heq; rw [T.irrefl] at h; cases h), trivial⟩
          · exact ⟨(fun heq => by subst heq; rw [T.irrefl] at h; cases h), trivial⟩
        · rintro ⟨hne, _⟩; exact hT v w (Ne.symm hne)
      rw [heq, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin]
    have hv1 : 1 ≤ n := by have := v.isLt; omega
    have hZ : ((T.outDeg v + T.inDeg v : ℕ) : ℤ) = ((n - 1 : ℕ) : ℤ) := by exact_mod_cast hpart
    rw [Nat.cast_add, Nat.cast_sub hv1, Nat.cast_one] at hZ
    linarith
  have hsq_exp : ∑ u : Fin n, (2 * (T.outDeg u : ℤ) - ((n : ℤ) - 1)) ^ 2 =
      4 * (∑ u : Fin n, (T.outDeg u : ℤ) ^ 2) -
        4 * ((n : ℤ) - 1) * (∑ u : Fin n, (T.outDeg u : ℤ)) +
        (n : ℤ) * ((n : ℤ) - 1) ^ 2 := by
    have hpt : ∀ u : Fin n, (2 * (T.outDeg u : ℤ) - ((n : ℤ) - 1)) ^ 2 =
        4 * (T.outDeg u : ℤ) ^ 2 - 4 * ((n : ℤ) - 1) * (T.outDeg u : ℤ) + ((n : ℤ) - 1) ^ 2 :=
      fun u => by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hinv_exp : ∑ v : Fin n, (T.inDeg v : ℤ) * (T.outDeg v : ℤ) =
      ((n : ℤ) - 1) * (∑ v : Fin n, (T.outDeg v : ℤ)) - ∑ v : Fin n, (T.outDeg v : ℤ) ^ 2 := by
    simp_rw [hin_eq, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ← sq]
  have hhh_exp : ∑ u : Fin n, (T.outDeg u : ℤ) * ((T.outDeg u : ℤ) - 1) =
      (∑ u : Fin n, (T.outDeg u : ℤ) ^ 2) - ∑ u : Fin n, (T.outDeg u : ℤ) := by
    simp_rw [mul_sub, mul_one, ← sq, Finset.sum_sub_distrib]
  linear_combination 8 * hbal + 4 * hsum_h + 4 * hhh_exp + 8 * hinv_exp + 3 * hsq_exp +
    (2 - 2 * ((n : ℤ) - 1)) * hsum_d

/-- Immediate Moon corollary: `8 * ∑_{u→v} c_3(u, v) ≤ n * (n - 1) * (n + 1)`
    (i.e. `|C_3(T)| ≤ n(n² - 1) / 24`). -/
theorem tournament_c3Total_le {n : ℕ} (T : OrientedDigraph n) (hT : IsTournament T) :
    8 * (∑ u : Fin n, ∑ v ∈ T.outNbrs u, (cyc3Count T u v : ℝ)) ≤
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) + 1) := by
  have hm := tournament_moon_three_cycle_identity T hT
  have hmR : 8 * (∑ u : Fin n, ∑ v ∈ T.outNbrs u, (cyc3Count T u v : ℝ)) +
      3 * (∑ u : Fin n, (2 * (T.outDeg u : ℝ) - ((n : ℝ) - 1)) ^ 2) =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) + 1) := by
    exact_mod_cast hm
  have hnn : 0 ≤ ∑ u : Fin n, (2 * (T.outDeg u : ℝ) - ((n : ℝ) - 1)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- **Theorem 3(4) (`Ext #2` Eq. 3.4) — Master Conservation Identity for Eulerian Binary DTMs:**
    For every Eulerian binary DTM `(T, A)`, `n(n-1)(n+1)/24` splits identically into the exact
    four nonnegative terms. -/
theorem eulerian_dtm_master_conservation {n : ℕ} (T A : OrientedDigraph n)
    (hM : IsTriangleFreeMarking T A) (hEul : A.IsEulerian) :
    let unmarkedCyc3 : ℝ := (1 / 3 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
      if (T.adj u v = true ∧ A.adj u v = false) ∧
         (T.adj v w = true ∧ A.adj v w = false) ∧
         (T.adj w u = true ∧ A.adj w u = false)
      then (1 : ℝ) else 0
    (∑ u : Fin n, ((A.outDeg u : ℝ) * ((A.outDeg u : ℝ) + 1)) / 2) +
    (∑ u : Fin n, ∑ v ∈ A.outNbrs u, (((T.outNbrs u \ A.outNbrs u) ∩ T.inNbrs v).card : ℝ)) +
    unmarkedCyc3 +
    (1 / 2 : ℝ) * (∑ u : Fin n, ((T.outDeg u : ℝ) - ((n : ℝ) - 1) / 2) ^ 2) =
    (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) + 1) / 24 := by
  intro unmarkedCyc3
  have hT : IsTournament T := hM.1
  have hsub : ∀ u v, A.adj u v = true → T.adj u v = true := hM.2.1
  have hno2 : ∀ u v w, T.adj u v = true → T.adj v w = true → T.adj w u = true →
      ¬(A.adj u v = true ∧ A.adj v w = true) := hM.2.2
  -- Step 1: `∑_{u→v} c_3(u, v) = 3 * ∑_{(u,v)∈A} c_3(u, v) + 3 * unmarkedCyc3`.
  have hc3_split : (∑ u : Fin n, ∑ v ∈ T.outNbrs u, (cyc3Count T u v : ℝ)) =
      3 * (∑ u : Fin n, ∑ v ∈ A.outNbrs u, (cyc3Count T u v : ℝ)) + 3 * unmarkedCyc3 := by
    let cyc : Fin n → Fin n → Fin n → Prop :=
      fun u v w => T.adj u v = true ∧ T.adj v w = true ∧ T.adj w u = true
    have : DecidablePred fun p : Fin n × Fin n × Fin n => cyc p.1 p.2.1 p.2.2 :=
      fun _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))
    have hL : (∑ u : Fin n, ∑ v ∈ T.outNbrs u, (cyc3Count T u v : ℝ)) =
        ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, if cyc u v w then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      calc ∑ v ∈ T.outNbrs u, (cyc3Count T u v : ℝ)
          = ∑ v : Fin n, if T.adj u v = true then (cyc3Count T u v : ℝ) else 0 :=
              Finset.sum_filter _ _
        _ = ∑ v : Fin n, ∑ w : Fin n, if cyc u v w then (1 : ℝ) else 0 :=
              Finset.sum_congr rfl fun v _ => by
                by_cases huv : T.adj u v = true
                · simp only [ite_eq_left huv, cyc3Count]
                  have hset : T.inNbrs u ∩ T.outNbrs v =
                      Finset.univ.filter fun w => T.adj w u = true ∧ T.adj v w = true := by
                    ext w; simp [OrientedDigraph.inNbrs, OrientedDigraph.outNbrs]
                  rw [hset, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
                  exact Finset.sum_congr rfl fun w _ => by
                    simp [cyc, huv, and_comm]
                · simp [huv, cyc]
    have hA_term : (∑ u : Fin n, ∑ v ∈ A.outNbrs u, (cyc3Count T u v : ℝ)) =
        ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
          if cyc u v w ∧ A.adj u v = true then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      calc ∑ v ∈ A.outNbrs u, (cyc3Count T u v : ℝ)
          = ∑ v : Fin n, if A.adj u v = true then (cyc3Count T u v : ℝ) else 0 :=
              Finset.sum_filter _ _
        _ = ∑ v : Fin n, ∑ w : Fin n,
              if cyc u v w ∧ A.adj u v = true then (1 : ℝ) else 0 :=
              Finset.sum_congr rfl fun v _ => by
                by_cases huv : A.adj u v = true
                · have hTuv := hsub u v huv
                  simp only [ite_eq_left huv, cyc3Count]
                  have hset : T.inNbrs u ∩ T.outNbrs v =
                      Finset.univ.filter fun w => T.adj w u = true ∧ T.adj v w = true := by
                    ext w; simp [OrientedDigraph.inNbrs, OrientedDigraph.outNbrs]
                  rw [hset, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
                  exact Finset.sum_congr rfl fun w _ => by
                    simp [cyc, hTuv, huv, and_comm]
                · simp [huv]
    have hpt : ∀ u v w : Fin n,
        (if cyc u v w then (1 : ℝ) else 0) =
        (if cyc u v w ∧ A.adj u v = true then (1 : ℝ) else 0) +
        (if cyc u v w ∧ A.adj v w = true then (1 : ℝ) else 0) +
        (if cyc u v w ∧ A.adj w u = true then (1 : ℝ) else 0) +
        (if (T.adj u v = true ∧ A.adj u v = false) ∧
            (T.adj v w = true ∧ A.adj v w = false) ∧
            (T.adj w u = true ∧ A.adj w u = false) then (1 : ℝ) else 0) := fun u v w => by
      by_cases h1 : T.adj u v = true <;> by_cases h2 : T.adj v w = true <;>
        by_cases h3 : T.adj w u = true
      · cases ha1 : A.adj u v <;> cases ha2 : A.adj v w <;> cases ha3 : A.adj w u
        · simp [cyc, h1, h2, h3]
        · simp [cyc, h1, h2, h3]
        · simp [cyc, h1, h2, h3]
        · exact absurd ⟨ha2, ha3⟩ (hno2 v w u h2 h3 h1)
        · simp [cyc, h1, h2, h3]
        · exact absurd ⟨ha3, ha1⟩ (hno2 w u v h3 h1 h2)
        · exact absurd ⟨ha1, ha2⟩ (hno2 u v w h1 h2 h3)
        · exact absurd ⟨ha1, ha2⟩ (hno2 u v w h1 h2 h3)
      · simp [cyc, h3]
      · simp [cyc, h2]
      · simp [cyc, h2]
      · simp [cyc, h1]
      · simp [cyc, h1]
      · simp [cyc, h1]
      · simp [cyc, h1]
    have hrot1 : ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
          (if cyc u v w ∧ A.adj v w = true then (1 : ℝ) else 0) =
        ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
          (if cyc u v w ∧ A.adj u v = true then (1 : ℝ) else 0) := by
      calc ∑ u, ∑ v, ∑ w, (if cyc u v w ∧ A.adj v w = true then (1 : ℝ) else 0)
          = ∑ v, ∑ u, ∑ w, (if cyc u v w ∧ A.adj v w = true then (1 : ℝ) else 0) := Finset.sum_comm
        _ = ∑ v, ∑ w, ∑ u, (if cyc u v w ∧ A.adj v w = true then (1 : ℝ) else 0) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ v, ∑ w, ∑ u, (if cyc v w u ∧ A.adj v w = true then (1 : ℝ) else 0) :=
              Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ =>
                Finset.sum_congr rfl fun u _ => by simp only [cyc, and_assoc, and_comm]
    have hrot2 : ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
          (if cyc u v w ∧ A.adj w u = true then (1 : ℝ) else 0) =
        ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
          (if cyc u v w ∧ A.adj u v = true then (1 : ℝ) else 0) := by
      calc ∑ u, ∑ v, ∑ w, (if cyc u v w ∧ A.adj w u = true then (1 : ℝ) else 0)
          = ∑ u, ∑ w, ∑ v, (if cyc u v w ∧ A.adj w u = true then (1 : ℝ) else 0) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ w, ∑ u, ∑ v, (if cyc u v w ∧ A.adj w u = true then (1 : ℝ) else 0) := Finset.sum_comm
        _ = ∑ w, ∑ u, ∑ v, (if cyc w u v ∧ A.adj w u = true then (1 : ℝ) else 0) :=
              Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u _ =>
                Finset.sum_congr rfl fun v _ => by simp only [cyc, and_assoc, and_comm, and_left_comm]
    rw [hL, hA_term]
    dsimp only [unmarkedCyc3]
    simp_rw [hpt, Finset.sum_add_distrib, hrot1, hrot2]
    ring
  -- Step 2: Apply circulation conservation to `x = 1_A`.
  let x : Fin n → Fin n → ℝ := fun u v => if A.adj u v = true then 1 else 0
  have hx_supp : ∀ u v, T.adj u v = false → x u v = 0 := fun u v hf => by
    dsimp [x]; split_ifs with ha
    · rw [hsub u v ha] at hf; cases hf
    · rfl
  have hx_circ : IsCirculation x := fun v => by
    have hL : ∑ u : Fin n, x u v = (A.inDeg v : ℝ) := by
      simp only [x, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
    have hR : ∑ w : Fin n, x v w = (A.outDeg v : ℝ) := by
      simp only [x, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
    rw [hL, hR]; exact_mod_cast (hEul v).symm
  have hcons := tournament_circulation_conservation T hT x hx_supp hx_circ
  have hcons_c3 : ∑ u : Fin n, ∑ v : Fin n, x u v * (cyc3Count T u v : ℝ) =
      ∑ u : Fin n, ∑ v ∈ A.outNbrs u, (cyc3Count T u v : ℝ) :=
    Finset.sum_congr rfl fun u _ => by
      simp only [x, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]; rfl
  have hcons_h : ∑ u : Fin n, ∑ v : Fin n, x u v * (transHypCount T u v : ℝ) =
      ∑ u : Fin n, ∑ v ∈ A.outNbrs u, (transHypCount T u v : ℝ) :=
    Finset.sum_congr rfl fun u _ => by
      simp only [x, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]; rfl
  have hcons_1 : ∑ u : Fin n, ∑ v : Fin n, x u v = ∑ u : Fin n, (A.outDeg u : ℝ) :=
    Finset.sum_congr rfl fun u _ => by
      simp only [x, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
  rw [hcons_c3, hcons_h, hcons_1] at hcons
  -- Step 3: Split `h_T(u, v)` on `v ∈ O_A(u)` into internal `O_A(u) ∩ I_T(v)` and cross `(O_T(u)\O_A(u)) ∩ I_T(v)`.
  have hhyp_split : ∀ u : Fin n,
      ∑ v ∈ A.outNbrs u, (transHypCount T u v : ℝ) =
        ((A.outDeg u : ℝ) * ((A.outDeg u : ℝ) - 1)) / 2 +
        ∑ v ∈ A.outNbrs u, (((T.outNbrs u \ A.outNbrs u) ∩ T.inNbrs v).card : ℝ) := by
    intro u
    have hAO_sub : A.outNbrs u ⊆ T.outNbrs u := fun v hv =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub u v (Finset.mem_filter.mp hv).2⟩
    have hpt : ∀ v : Fin n, (transHypCount T u v : ℝ) =
        ((A.outNbrs u ∩ T.inNbrs v).card : ℝ) +
        (((T.outNbrs u \ A.outNbrs u) ∩ T.inNbrs v).card : ℝ) := fun v => by
      have hun : T.outNbrs u ∩ T.inNbrs v =
          (A.outNbrs u ∩ T.inNbrs v) ∪ ((T.outNbrs u \ A.outNbrs u) ∩ T.inNbrs v) := by
        ext w; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
        exact ⟨fun ⟨hwT, hwI⟩ => by
          by_cases hwA : w ∈ A.outNbrs u
          · exact Or.inl ⟨hwA, hwI⟩
          · exact Or.inr ⟨⟨hwT, hwA⟩, hwI⟩,
          fun h => h.elim (fun ⟨h1, h2⟩ => ⟨hAO_sub h1, h2⟩) (fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩)⟩
      have hdj : Disjoint (A.outNbrs u ∩ T.inNbrs v) ((T.outNbrs u \ A.outNbrs u) ∩ T.inNbrs v) :=
        Finset.disjoint_left.mpr fun w h1 h2 =>
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2 (Finset.mem_inter.mp h1).1
      dsimp [transHypCount]
      rw [hun, Finset.card_union_of_disjoint hdj, Nat.cast_add]
    simp_rw [hpt, Finset.sum_add_distrib]
    congr 1
    have hsub_eq : 2 * ∑ v ∈ A.outNbrs u, (A.outNbrs u ∩ T.inNbrs v).card =
        A.outDeg u * (A.outDeg u - 1) := by
      have hsum : ∑ v ∈ A.outNbrs u,
          ((A.outNbrs u ∩ T.inNbrs v).card + (A.outNbrs u ∩ T.outNbrs v).card) =
          A.outDeg u * (A.outDeg u - 1) := by
        calc ∑ v ∈ A.outNbrs u, ((A.outNbrs u ∩ T.inNbrs v).card + (A.outNbrs u ∩ T.outNbrs v).card)
            = ∑ v ∈ A.outNbrs u, ((A.outNbrs u).erase v).card :=
                Finset.sum_congr rfl fun v _ => by
                  have hdj : Disjoint (A.outNbrs u ∩ T.inNbrs v) (A.outNbrs u ∩ T.outNbrs v) :=
                    Finset.disjoint_left.mpr fun w h1 h2 => by
                      have := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
                      have h2' := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2
                      rw [T.antisymm w v this] at h2'; cases h2'
                  rw [← Finset.card_union_of_disjoint hdj]
                  congr 1; ext w
                  simp only [Finset.mem_union, Finset.mem_inter, OrientedDigraph.inNbrs,
                    OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and,
                    Finset.mem_erase]
                  constructor
                  · rintro (⟨hw, hwv⟩ | ⟨hw, hvw⟩)
                    · exact ⟨(fun h => by subst h; rw [T.irrefl] at hwv; cases hwv), hw⟩
                    · exact ⟨(fun h => by subst h; rw [T.irrefl] at hvw; cases hvw), hw⟩
                  · rintro ⟨hne, hw⟩
                    rcases hT w v hne with h | h
                    · exact Or.inl ⟨hw, h⟩
                    · exact Or.inr ⟨hw, h⟩
          _ = ∑ _v ∈ A.outNbrs u, ((A.outNbrs u).card - 1) :=
                Finset.sum_congr rfl fun v hv => Finset.card_erase_of_mem hv
          _ = A.outDeg u * (A.outDeg u - 1) := by
                rw [Finset.sum_const, smul_eq_mul]; rfl
      have hsw : ∑ v ∈ A.outNbrs u, (A.outNbrs u ∩ T.outNbrs v).card =
          ∑ v ∈ A.outNbrs u, (A.outNbrs u ∩ T.inNbrs v).card := by
        calc ∑ v ∈ A.outNbrs u, (A.outNbrs u ∩ T.outNbrs v).card
            = ∑ v ∈ A.outNbrs u, ∑ w ∈ A.outNbrs u, if T.adj v w = true then 1 else 0 :=
                Finset.sum_congr rfl fun v _ => by
                  rw [← Finset.card_filter]; congr 1; ext w; simp [OrientedDigraph.outNbrs]
          _ = ∑ w ∈ A.outNbrs u, ∑ v ∈ A.outNbrs u, if T.adj v w = true then 1 else 0 :=
                Finset.sum_comm
          _ = ∑ w ∈ A.outNbrs u, (A.outNbrs u ∩ T.inNbrs w).card :=
                Finset.sum_congr rfl fun w _ => by
                  rw [← Finset.card_filter]; congr 1; ext v; simp [OrientedDigraph.inNbrs]
      rw [Finset.sum_add_distrib, hsw] at hsum; omega
    have hR : 2 * ∑ v ∈ A.outNbrs u, ((A.outNbrs u ∩ T.inNbrs v).card : ℝ) =
        (A.outDeg u : ℝ) * ((A.outDeg u : ℝ) - 1) := by
      by_cases hd0 : A.outDeg u = 0
      · have hemp : A.outNbrs u = ∅ := Finset.card_eq_zero.mp hd0
        simp [hemp, hd0]
      · have hd1 : 1 ≤ A.outDeg u := Nat.pos_of_ne_zero hd0
        have hZ : ((2 * ∑ v ∈ A.outNbrs u, (A.outNbrs u ∩ T.inNbrs v).card : ℕ) : ℝ) =
            ((A.outDeg u * (A.outDeg u - 1) : ℕ) : ℝ) := by exact_mod_cast hsub_eq
        rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, Nat.cast_mul, Nat.cast_sub hd1,
          Nat.cast_one] at hZ
        exact hZ
    linarith
  have hmoonR : 8 * (∑ u : Fin n, ∑ v ∈ T.outNbrs u, (cyc3Count T u v : ℝ)) +
      3 * (∑ u : Fin n, (2 * (T.outDeg u : ℝ) - ((n : ℝ) - 1)) ^ 2) =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) + 1) := by
    exact_mod_cast tournament_moon_three_cycle_identity T hT
  have hterm4 : ∑ u : Fin n, (2 * (T.outDeg u : ℝ) - ((n : ℝ) - 1)) ^ 2 =
      4 * ∑ u : Fin n, ((T.outDeg u : ℝ) - ((n : ℝ) - 1) / 2) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
  have hterm1 : (∑ u : Fin n, ((A.outDeg u : ℝ) * ((A.outDeg u : ℝ) + 1)) / 2) =
      (∑ u : Fin n, ((A.outDeg u : ℝ) * ((A.outDeg u : ℝ) - 1)) / 2) +
      (∑ u : Fin n, (A.outDeg u : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => by ring
  simp_rw [hhyp_split, Finset.sum_add_distrib] at hcons
  linarith [hc3_split, hcons, hmoonR, hterm4, hterm1]

/-! ### Part 2 — Unconditional All-`n` `2 / √3` Bound & Exact `n ≤ 7` Closure (`Ext #2 Thm 4`) -/

/-- Fractional Directed-Triangle-Marking polytope `P(T)`:
    `0 ≤ x ≤ 1`, supported on `T.adj`, and `x_uv + x_vw + x_wu ≤ 1` on every directed 3-cycle of `T`. -/
def IsFractionalDTM {n : ℕ} (T : OrientedDigraph n) (x : Fin n → Fin n → ℝ) : Prop :=
  (∀ u v : Fin n, 0 ≤ x u v ∧ x u v ≤ 1) ∧
  (∀ u v : Fin n, T.adj u v = false → x u v = 0) ∧
  (∀ u v w : Fin n, T.adj u v = true → T.adj v w = true → T.adj w u = true →
    x u v + x v w + x w u ≤ 1)

private lemma fractional_dtm_c3_sum_le {n : ℕ} (T : OrientedDigraph n)
    (x : Fin n → Fin n → ℝ) (hDTM : IsFractionalDTM T x) :
    3 * (∑ u : Fin n, ∑ v : Fin n, x u v * (cyc3Count T u v : ℝ)) ≤
      ∑ u : Fin n, ∑ v ∈ T.outNbrs u, (cyc3Count T u v : ℝ) := by
  let cyc : Fin n → Fin n → Fin n → Prop :=
    fun u v w => T.adj u v = true ∧ T.adj v w = true ∧ T.adj w u = true
  have : DecidablePred fun p : Fin n × Fin n × Fin n => cyc p.1 p.2.1 p.2.2 :=
    fun _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))
  have hL : ∑ u : Fin n, ∑ v : Fin n, x u v * (cyc3Count T u v : ℝ) =
      ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, if cyc u v w then x u v else 0 :=
    Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
      by_cases huv : T.adj u v = true
      · simp only [cyc3Count]
        have hset : T.inNbrs u ∩ T.outNbrs v =
            Finset.univ.filter fun w => T.adj w u = true ∧ T.adj v w = true := by
          ext w; simp [OrientedDigraph.inNbrs, OrientedDigraph.outNbrs]
        rw [hset, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        simp [cyc, huv, and_comm]
      · rw [hDTM.2.1 u v (Bool.eq_false_iff.mpr huv), zero_mul]
        exact (Finset.sum_eq_zero fun w _ => by simp [cyc, huv]).symm
  have hR : ∑ u : Fin n, ∑ v ∈ T.outNbrs u, (cyc3Count T u v : ℝ) =
      ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, if cyc u v w then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun u _ => by
      calc ∑ v ∈ T.outNbrs u, (cyc3Count T u v : ℝ)
          = ∑ v : Fin n, if T.adj u v = true then (cyc3Count T u v : ℝ) else 0 :=
              Finset.sum_filter _ _
        _ = ∑ v : Fin n, ∑ w : Fin n, if cyc u v w then (1 : ℝ) else 0 :=
              Finset.sum_congr rfl fun v _ => by
                by_cases huv : T.adj u v = true
                · simp only [ite_eq_left huv, cyc3Count]
                  have hset : T.inNbrs u ∩ T.outNbrs v =
                      Finset.univ.filter fun w => T.adj w u = true ∧ T.adj v w = true := by
                    ext w; simp [OrientedDigraph.inNbrs, OrientedDigraph.outNbrs]
                  rw [hset, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
                  exact Finset.sum_congr rfl fun w _ => by
                    simp [cyc, huv, and_comm]
                · simp [huv, cyc]
  have hrot1 : ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, (if cyc u v w then x v w else 0) =
      ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, (if cyc u v w then x u v else 0) := by
    calc ∑ u, ∑ v, ∑ w, (if cyc u v w then x v w else 0)
        = ∑ v, ∑ u, ∑ w, (if cyc u v w then x v w else 0) := Finset.sum_comm
      _ = ∑ v, ∑ w, ∑ u, (if cyc u v w then x v w else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ v, ∑ w, ∑ u, (if cyc v w u then x v w else 0) :=
            Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ =>
              Finset.sum_congr rfl fun u _ => by simp only [cyc, and_assoc, and_comm]
  have hrot2 : ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, (if cyc u v w then x w u else 0) =
      ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, (if cyc u v w then x u v else 0) := by
    calc ∑ u, ∑ v, ∑ w, (if cyc u v w then x w u else 0)
        = ∑ u, ∑ w, ∑ v, (if cyc u v w then x w u else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ w, ∑ u, ∑ v, (if cyc u v w then x w u else 0) := Finset.sum_comm
      _ = ∑ w, ∑ u, ∑ v, (if cyc w u v then x w u else 0) :=
            Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u _ =>
              Finset.sum_congr rfl fun v _ => by simp only [cyc, and_comm, and_left_comm]
  rw [hL, hR]
  have h3 : 3 * ∑ u, ∑ v, ∑ w, (if cyc u v w then x u v else 0) =
      ∑ u, ∑ v, ∑ w, (if cyc u v w then x u v + x v w + x w u else 0) := by
    simp_rw [show ∀ u v w, (if cyc u v w then x u v + x v w + x w u else 0) =
        (if cyc u v w then x u v else 0) + (if cyc u v w then x v w else 0) +
        (if cyc u v w then x w u else 0) from fun u v w => by split_ifs <;> ring,
      Finset.sum_add_distrib, hrot1, hrot2]
    ring
  rw [h3]
  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
    Finset.sum_le_sum fun w _ => ?_
  by_cases hc : cyc u v w
  · simp only [ite_eq_left hc]; exact hDTM.2.2 u v w hc.1 hc.2.1 hc.2.2
  · simp [hc]

/-- Real-parameter dual bound for Theorem 4 (`Ext #2` §4): for every `t > 0`,
    `2 * ∑ x ≤ n * ((n^2 - 1)/(12*t) + 1/(4*t) + t - 1)`. -/
lemma fractional_dtm_circulation_real_t_bound {n : ℕ} (T : OrientedDigraph n) (hT : IsTournament T)
    (x : Fin n → Fin n → ℝ) (hDTM : IsFractionalDTM T x) (hcirc : IsCirculation x)
    {t : ℝ} (ht : 0 < t) :
    2 * ∑ u : Fin n, ∑ v : Fin n, x u v ≤
      (n : ℝ) * (((n : ℝ) ^ 2 - 1) / (12 * t) + 1 / (4 * t) + t - 1) := by
  have hcons := tournament_circulation_conservation T hT x hDTM.2.1 hcirc
  have hc3_le := fractional_dtm_c3_sum_le T x hDTM
  have hmoon := tournament_c3Total_le T hT
  have hsum_id : 2 * ∑ u : Fin n, ∑ v : Fin n, x u v =
      (2 / t) * (∑ u : Fin n, ∑ v : Fin n, x u v * (cyc3Count T u v : ℝ)) +
      ∑ u : Fin n, ∑ v ∈ T.outNbrs u,
        x u v * (2 - (2 / t) * ((transHypCount T u v : ℝ) + 1)) := by
    have hpt : ∑ u : Fin n, ∑ v ∈ T.outNbrs u,
          x u v * (2 - (2 / t) * ((transHypCount T u v : ℝ) + 1)) =
        2 * (∑ u : Fin n, ∑ v : Fin n, x u v) -
        (2 / t) * ((∑ u : Fin n, ∑ v : Fin n, x u v * (transHypCount T u v : ℝ)) +
                   (∑ u : Fin n, ∑ v : Fin n, x u v)) := by
      have hfilt : ∀ (g : Fin n → Fin n → ℝ),
          ∑ u : Fin n, ∑ v ∈ T.outNbrs u, x u v * g u v =
          ∑ u : Fin n, ∑ v : Fin n, x u v * g u v := fun g =>
        Finset.sum_congr rfl fun u _ => by
          rw [OrientedDigraph.outNbrs, Finset.sum_filter]
          exact Finset.sum_congr rfl fun v _ => by
            by_cases h : T.adj u v = true
            · simp [h]
            · rw [hDTM.2.1 u v (Bool.eq_false_iff.mpr h)]; simp [h]
      rw [hfilt]
      simp_rw [mul_sub, Finset.sum_sub_distrib,
        show ∀ u v, x u v * (2 : ℝ) = 2 * x u v from fun _ _ => mul_comm _ _,
        show ∀ u v, x u v * (2 / t * ((transHypCount T u v : ℝ) + 1)) =
          (2 / t) * (x u v * (transHypCount T u v : ℝ) + x u v) from fun _ _ => by ring,
        ← Finset.mul_sum, Finset.sum_add_distrib]
    linear_combination -hpt - (2 / t) * hcons
  have hrow_le : ∀ u : Fin n,
      ∑ v ∈ T.outNbrs u, x u v * (2 - (2 / t) * ((transHypCount T u v : ℝ) + 1)) ≤
      t - 1 + 1 / (4 * t) := fun u => by
    let S : Finset (Fin n) := (T.outNbrs u).filter fun v => (transHypCount T u v : ℝ) + 1 < t
    have hstep1 : ∑ v ∈ T.outNbrs u, x u v * (2 - (2 / t) * ((transHypCount T u v : ℝ) + 1)) ≤
        ∑ v ∈ S, (2 - (2 / t) * ((transHypCount T u v : ℝ) + 1)) := by
      calc ∑ v ∈ T.outNbrs u, x u v * (2 - (2 / t) * ((transHypCount T u v : ℝ) + 1))
          ≤ ∑ v ∈ T.outNbrs u, if (transHypCount T u v : ℝ) + 1 < t then
              (2 - (2 / t) * ((transHypCount T u v : ℝ) + 1)) else 0 :=
              Finset.sum_le_sum fun v _ => by
                by_cases hlt : (transHypCount T u v : ℝ) + 1 < t
                · rw [ite_eq_left hlt]
                  have hpos : 0 ≤ 2 - (2 / t) * ((transHypCount T u v : ℝ) + 1) := by
                    have : ((transHypCount T u v : ℝ) + 1) / t ≤ 1 := (div_le_one ht).mpr hlt.le
                    have : (2 / t) * ((transHypCount T u v : ℝ) + 1) =
                        2 * (((transHypCount T u v : ℝ) + 1) / t) := by ring
                    linarith
                  nlinarith [(hDTM.1 u v).2]
                · rw [ite_eq_right hlt]
                  have hge : t ≤ (transHypCount T u v : ℝ) + 1 := not_lt.mp hlt
                  have hnp : 2 - (2 / t) * ((transHypCount T u v : ℝ) + 1) ≤ 0 := by
                    have : 1 ≤ ((transHypCount T u v : ℝ) + 1) / t := (one_le_div ht).mpr hge
                    have : (2 / t) * ((transHypCount T u v : ℝ) + 1) =
                        2 * (((transHypCount T u v : ℝ) + 1) / t) := by ring
                    linarith
                  exact mul_nonpos_of_nonneg_of_nonpos (hDTM.1 u v).1 hnp
        _ = ∑ v ∈ S, (2 - (2 / t) * ((transHypCount T u v : ℝ) + 1)) :=
              (Finset.sum_filter _ _).symm
    have hhyp_nat := tournament_subtournament_hyp_sum T hT u S (Finset.filter_subset _ _)
    have hhyp_R : (S.card : ℝ) * ((S.card : ℝ) - 1) ≤
        2 * ∑ v ∈ S, (transHypCount T u v : ℝ) := by
      by_cases hc0 : S.card = 0
      · have hemp : S = ∅ := Finset.card_eq_zero.mp hc0
        simp [hemp]
      · have hc1 : 1 ≤ S.card := Nat.pos_of_ne_zero hc0
        have hZ : ((S.card * (S.card - 1) : ℕ) : ℝ) ≤
            ((2 * ∑ v ∈ S, transHypCount T u v : ℕ) : ℝ) := by exact_mod_cast hhyp_nat
        rw [Nat.cast_mul, Nat.cast_sub hc1, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat,
          Nat.cast_sum] at hZ
        exact hZ
    have hcalc : ∑ v ∈ S, (2 - (2 / t) * ((transHypCount T u v : ℝ) + 1)) =
        2 * (S.card : ℝ) - (2 / t) * (S.card : ℝ) -
          (2 / t) * ∑ v ∈ S, (transHypCount T u v : ℝ) := by
      simp_rw [mul_add, mul_one, ← sub_sub, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum]
      ring
    have hquad : 2 * (S.card : ℝ) - (S.card : ℝ) * ((S.card : ℝ) + 1) / t ≤
        t - 1 + 1 / (4 * t) := by
      have hsq : 0 ≤ ((S.card : ℝ) - t + 1 / 2) ^ 2 := sq_nonneg _
      have hne : t ≠ 0 := ht.ne'
      have hdiff : (t - 1 + 1 / (4 * t)) - (2 * (S.card : ℝ) - (S.card : ℝ) * ((S.card : ℝ) + 1) / t) =
          ((S.card : ℝ) - t + 1 / 2) ^ 2 / t := by
        field_simp [hne]; ring
      have : 0 ≤ ((S.card : ℝ) - t + 1 / 2) ^ 2 / t := div_nonneg hsq ht.le
      linarith
    have hstep2 : 2 * (S.card : ℝ) - (2 / t) * (S.card : ℝ) -
          (2 / t) * ∑ v ∈ S, (transHypCount T u v : ℝ) ≤
        2 * (S.card : ℝ) - (S.card : ℝ) * ((S.card : ℝ) + 1) / t := by
      have hmul : (1 / t) * ((S.card : ℝ) * ((S.card : ℝ) - 1)) ≤
          (1 / t) * (2 * ∑ v ∈ S, (transHypCount T u v : ℝ)) :=
        mul_le_mul_of_nonneg_left hhyp_R (by positivity)
      have h1 : (2 / t) * ∑ v ∈ S, (transHypCount T u v : ℝ) =
          (1 / t) * (2 * ∑ v ∈ S, (transHypCount T u v : ℝ)) := by ring
      have h2 : (S.card : ℝ) * ((S.card : ℝ) + 1) / t =
          (2 / t) * (S.card : ℝ) + (1 / t) * ((S.card : ℝ) * ((S.card : ℝ) - 1)) := by
        field_simp [ht.ne']; ring
      linarith
    linarith [hstep1, hcalc, hstep2, hquad]
  have hc3_bound : (2 / t) * (∑ u : Fin n, ∑ v : Fin n, x u v * (cyc3Count T u v : ℝ)) ≤
      (n : ℝ) * (((n : ℝ) ^ 2 - 1) / (12 * t)) := by
    have h1 : (2 / t) * (∑ u : Fin n, ∑ v : Fin n, x u v * (cyc3Count T u v : ℝ)) ≤
        (1 / (12 * t)) * (8 * (∑ u : Fin n, ∑ v ∈ T.outNbrs u, (cyc3Count T u v : ℝ))) := by
      have hmul := mul_le_mul_of_nonneg_left hc3_le (show 0 ≤ 2 / (3 * t) by positivity)
      have hL : (2 / (3 * t)) * (3 * ∑ u, ∑ v, x u v * (cyc3Count T u v : ℝ)) =
          (2 / t) * ∑ u, ∑ v, x u v * (cyc3Count T u v : ℝ) := by field_simp [ht.ne']
      have hR : (2 / (3 * t)) * ∑ u, ∑ v ∈ T.outNbrs u, (cyc3Count T u v : ℝ) =
          (1 / (12 * t)) * (8 * ∑ u, ∑ v ∈ T.outNbrs u, (cyc3Count T u v : ℝ)) := by
        field_simp [ht.ne']; ring
      linarith
    have h2 : (1 / (12 * t)) * (8 * (∑ u : Fin n, ∑ v ∈ T.outNbrs u, (cyc3Count T u v : ℝ))) ≤
        (1 / (12 * t)) * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hmoon (by positivity)
    have h3 : (1 / (12 * t)) * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) + 1)) =
        (n : ℝ) * (((n : ℝ) ^ 2 - 1) / (12 * t)) := by field_simp [ht.ne']; ring
    linarith
  have hrows : ∑ u : Fin n, ∑ v ∈ T.outNbrs u,
        x u v * (2 - (2 / t) * ((transHypCount T u v : ℝ) + 1)) ≤
      (n : ℝ) * (t - 1 + 1 / (4 * t)) :=
    (Finset.sum_le_sum fun u _ => hrow_le u).trans_eq
      (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
  linarith [hsum_id, hc3_bound, hrows]

/-- **Theorem 4 (`Ext #2` Eq. 4.1, integer `t ≥ 1`):**
    For every tournament `T`, fractional DTM circulation `x`, and integer `t ≥ 1`,
    `2 * ∑ x ≤ n * ((n^2 - 1) / (12 * t) + t - 1)`. -/
theorem fractional_dtm_circulation_int_t_bound {n : ℕ} (T : OrientedDigraph n) (hT : IsTournament T)
    (x : Fin n → Fin n → ℝ) (hDTM : IsFractionalDTM T x) (hcirc : IsCirculation x)
    {t : ℕ} (ht : 1 ≤ t) :
    2 * ∑ u : Fin n, ∑ v : Fin n, x u v ≤
      (n : ℝ) * (((n : ℝ) ^ 2 - 1) / (12 * (t : ℝ)) + (t : ℝ) - 1) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hcons := tournament_circulation_conservation T hT x hDTM.2.1 hcirc
  have hc3_le := fractional_dtm_c3_sum_le T x hDTM
  have hmoon := tournament_c3Total_le T hT
  have hsum_id : 2 * ∑ u : Fin n, ∑ v : Fin n, x u v =
      (2 / (t : ℝ)) * (∑ u : Fin n, ∑ v : Fin n, x u v * (cyc3Count T u v : ℝ)) +
      ∑ u : Fin n, ∑ v ∈ T.outNbrs u,
        x u v * (2 - (2 / (t : ℝ)) * ((transHypCount T u v : ℝ) + 1)) := by
    have hpt : ∑ u : Fin n, ∑ v ∈ T.outNbrs u,
          x u v * (2 - (2 / (t : ℝ)) * ((transHypCount T u v : ℝ) + 1)) =
        2 * (∑ u : Fin n, ∑ v : Fin n, x u v) -
        (2 / (t : ℝ)) * ((∑ u : Fin n, ∑ v : Fin n, x u v * (transHypCount T u v : ℝ)) +
                         (∑ u : Fin n, ∑ v : Fin n, x u v)) := by
      have hfilt : ∀ (g : Fin n → Fin n → ℝ),
          ∑ u : Fin n, ∑ v ∈ T.outNbrs u, x u v * g u v =
          ∑ u : Fin n, ∑ v : Fin n, x u v * g u v := fun g =>
        Finset.sum_congr rfl fun u _ => by
          rw [OrientedDigraph.outNbrs, Finset.sum_filter]
          exact Finset.sum_congr rfl fun v _ => by
            by_cases h : T.adj u v = true
            · simp [h]
            · rw [hDTM.2.1 u v (Bool.eq_false_iff.mpr h)]; simp [h]
      rw [hfilt]
      simp_rw [mul_sub, Finset.sum_sub_distrib,
        show ∀ u v, x u v * (2 : ℝ) = 2 * x u v from fun _ _ => mul_comm _ _,
        show ∀ u v, x u v * (2 / (t : ℝ) * ((transHypCount T u v : ℝ) + 1)) =
          (2 / (t : ℝ)) * (x u v * (transHypCount T u v : ℝ) + x u v) from fun _ _ => by ring,
        ← Finset.mul_sum, Finset.sum_add_distrib]
    linear_combination -hpt - (2 / (t : ℝ)) * hcons
  have hrow_le : ∀ u : Fin n,
      ∑ v ∈ T.outNbrs u, x u v * (2 - (2 / (t : ℝ)) * ((transHypCount T u v : ℝ) + 1)) ≤
      (t : ℝ) - 1 := fun u => by
    let S : Finset (Fin n) := (T.outNbrs u).filter fun v => transHypCount T u v + 1 < t
    have hstep1 : ∑ v ∈ T.outNbrs u, x u v * (2 - (2 / (t : ℝ)) * ((transHypCount T u v : ℝ) + 1)) ≤
        ∑ v ∈ S, (2 - (2 / (t : ℝ)) * ((transHypCount T u v : ℝ) + 1)) := by
      calc ∑ v ∈ T.outNbrs u, x u v * (2 - (2 / (t : ℝ)) * ((transHypCount T u v : ℝ) + 1))
          ≤ ∑ v ∈ T.outNbrs u, if transHypCount T u v + 1 < t then
              (2 - (2 / (t : ℝ)) * ((transHypCount T u v : ℝ) + 1)) else 0 :=
              Finset.sum_le_sum fun v _ => by
                by_cases hlt : transHypCount T u v + 1 < t
                · rw [ite_eq_left hlt]
                  have hltR : (transHypCount T u v : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast hlt.le
                  have hpos : 0 ≤ 2 - (2 / (t : ℝ)) * ((transHypCount T u v : ℝ) + 1) := by
                    have : ((transHypCount T u v : ℝ) + 1) / (t : ℝ) ≤ 1 := (div_le_one ht_pos).mpr hltR
                    have : (2 / (t : ℝ)) * ((transHypCount T u v : ℝ) + 1) =
                        2 * (((transHypCount T u v : ℝ) + 1) / (t : ℝ)) := by ring
                    linarith
                  nlinarith [(hDTM.1 u v).2]
                · rw [ite_eq_right hlt]
                  have hgeR : (t : ℝ) ≤ (transHypCount T u v : ℝ) + 1 := by
                    exact_mod_cast not_lt.mp hlt
                  have hnp : 2 - (2 / (t : ℝ)) * ((transHypCount T u v : ℝ) + 1) ≤ 0 := by
                    have : 1 ≤ ((transHypCount T u v : ℝ) + 1) / (t : ℝ) := (one_le_div ht_pos).mpr hgeR
                    have : (2 / (t : ℝ)) * ((transHypCount T u v : ℝ) + 1) =
                        2 * (((transHypCount T u v : ℝ) + 1) / (t : ℝ)) := by ring
                    linarith
                  exact mul_nonpos_of_nonneg_of_nonpos (hDTM.1 u v).1 hnp
        _ = ∑ v ∈ S, (2 - (2 / (t : ℝ)) * ((transHypCount T u v : ℝ) + 1)) :=
              (Finset.sum_filter _ _).symm
    have hhyp_nat := tournament_subtournament_hyp_sum T hT u S (Finset.filter_subset _ _)
    have hhyp_R : (S.card : ℝ) * ((S.card : ℝ) - 1) ≤
        2 * ∑ v ∈ S, (transHypCount T u v : ℝ) := by
      by_cases hc0 : S.card = 0
      · simp [Finset.card_eq_zero.mp hc0]
      · have hc1 : 1 ≤ S.card := Nat.pos_of_ne_zero hc0
        have hZ : ((S.card * (S.card - 1) : ℕ) : ℝ) ≤
            ((2 * ∑ v ∈ S, transHypCount T u v : ℕ) : ℝ) := by exact_mod_cast hhyp_nat
        rw [Nat.cast_mul, Nat.cast_sub hc1, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat,
          Nat.cast_sum] at hZ
        exact hZ
    have hcalc : ∑ v ∈ S, (2 - (2 / (t : ℝ)) * ((transHypCount T u v : ℝ) + 1)) =
        2 * (S.card : ℝ) - (2 / (t : ℝ)) * (S.card : ℝ) -
          (2 / (t : ℝ)) * ∑ v ∈ S, (transHypCount T u v : ℝ) := by
      simp_rw [mul_add, mul_one, ← sub_sub, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum]
      ring
    have hint_sq : (0 : ℤ) ≤ ((S.card : ℤ) - (t : ℤ)) * ((S.card : ℤ) - (t : ℤ) + 1) := by
      by_cases h : (S.card : ℤ) ≤ (t : ℤ) - 1
      · nlinarith
      · nlinarith
    have hint_R : (0 : ℝ) ≤ ((S.card : ℝ) - (t : ℝ)) * ((S.card : ℝ) - (t : ℝ) + 1) := by
      exact_mod_cast hint_sq
    have hquad : 2 * (S.card : ℝ) - (S.card : ℝ) * ((S.card : ℝ) + 1) / (t : ℝ) ≤ (t : ℝ) - 1 := by
      have hdiff : ((t : ℝ) - 1) - (2 * (S.card : ℝ) - (S.card : ℝ) * ((S.card : ℝ) + 1) / (t : ℝ)) =
          ((S.card : ℝ) - (t : ℝ)) * ((S.card : ℝ) - (t : ℝ) + 1) / (t : ℝ) := by
        field_simp [ht_pos.ne']; ring
      have := div_nonneg hint_R ht_pos.le
      linarith
    have hstep2 : 2 * (S.card : ℝ) - (2 / (t : ℝ)) * (S.card : ℝ) -
          (2 / (t : ℝ)) * ∑ v ∈ S, (transHypCount T u v : ℝ) ≤
        2 * (S.card : ℝ) - (S.card : ℝ) * ((S.card : ℝ) + 1) / (t : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hhyp_R (show 0 ≤ 1 / (t : ℝ) by positivity)
      have h1 : (2 / (t : ℝ)) * ∑ v ∈ S, (transHypCount T u v : ℝ) =
          (1 / (t : ℝ)) * (2 * ∑ v ∈ S, (transHypCount T u v : ℝ)) := by ring
      have h2 : (S.card : ℝ) * ((S.card : ℝ) + 1) / (t : ℝ) =
          (2 / (t : ℝ)) * (S.card : ℝ) + (1 / (t : ℝ)) * ((S.card : ℝ) * ((S.card : ℝ) - 1)) := by
        field_simp [ht_pos.ne']; ring
      linarith
    linarith [hstep1, hcalc, hstep2, hquad]
  have hc3_bound : (2 / (t : ℝ)) * (∑ u : Fin n, ∑ v : Fin n, x u v * (cyc3Count T u v : ℝ)) ≤
      (n : ℝ) * (((n : ℝ) ^ 2 - 1) / (12 * (t : ℝ))) := by
    have h1 : (2 / (t : ℝ)) * (∑ u : Fin n, ∑ v : Fin n, x u v * (cyc3Count T u v : ℝ)) ≤
        (1 / (12 * (t : ℝ))) * (8 * (∑ u : Fin n, ∑ v ∈ T.outNbrs u, (cyc3Count T u v : ℝ))) := by
      have hmul := mul_le_mul_of_nonneg_left hc3_le (show 0 ≤ 2 / (3 * (t : ℝ)) by positivity)
      have hL : (2 / (3 * (t : ℝ))) * (3 * ∑ u, ∑ v, x u v * (cyc3Count T u v : ℝ)) =
          (2 / (t : ℝ)) * ∑ u, ∑ v, x u v * (cyc3Count T u v : ℝ) := by field_simp [ht_pos.ne']
      have hR : (2 / (3 * (t : ℝ))) * ∑ u, ∑ v ∈ T.outNbrs u, (cyc3Count T u v : ℝ) =
          (1 / (12 * (t : ℝ))) * (8 * ∑ u, ∑ v ∈ T.outNbrs u, (cyc3Count T u v : ℝ)) := by
        field_simp [ht_pos.ne']; ring
      linarith
    have h2 := mul_le_mul_of_nonneg_left hmoon (show 0 ≤ 1 / (12 * (t : ℝ)) by positivity)
    have h3 : (1 / (12 * (t : ℝ))) * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) + 1)) =
        (n : ℝ) * (((n : ℝ) ^ 2 - 1) / (12 * (t : ℝ))) := by field_simp [ht_pos.ne']; ring
    linarith
  have hrows : ∑ u : Fin n, ∑ v ∈ T.outNbrs u,
        x u v * (2 - (2 / (t : ℝ)) * ((transHypCount T u v : ℝ) + 1)) ≤
      (n : ℝ) * ((t : ℝ) - 1) :=
    (Finset.sum_le_sum fun u _ => hrow_le u).trans_eq
      (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
  linarith [hsum_id, hc3_bound, hrows]

/-- **Theorem 4 (`Ext #2` Eq. 4.1, sharp square-root bound):**
    For every tournament `T` and every fractional DTM circulation `x`,
    `2 * ∑ x ≤ n * (√((n^2 + 2) / 3) - 1)`. -/
theorem fractional_dtm_circulation_sqrt_bound {n : ℕ} (T : OrientedDigraph n) (hT : IsTournament T)
    (x : Fin n → Fin n → ℝ) (hDTM : IsFractionalDTM T x) (hcirc : IsCirculation x) :
    2 * ∑ u : Fin n, ∑ v : Fin n, x u v ≤
      (n : ℝ) * (Real.sqrt (((n : ℝ) ^ 2 + 2) / 3) - 1) := by
  let t : ℝ := Real.sqrt (((n : ℝ) ^ 2 + 2) / 12)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have hbd := fractional_dtm_circulation_real_t_bound T hT x hDTM hcirc ht_pos
  have heq : ((n : ℝ) ^ 2 - 1) / (12 * t) + 1 / (4 * t) + t - 1 =
      Real.sqrt (((n : ℝ) ^ 2 + 2) / 3) - 1 := by
    have hsq : t ^ 2 = ((n : ℝ) ^ 2 + 2) / 12 := Real.sq_sqrt (by positivity)
    have h1 : ((n : ℝ) ^ 2 - 1) / (12 * t) + 1 / (4 * t) + t = 2 * t := by
      field_simp [ht_pos.ne']; linarith [hsq]
    have h2 : 2 * t = Real.sqrt (((n : ℝ) ^ 2 + 2) / 3) := by
      have : (2 * t) ^ 2 = ((n : ℝ) ^ 2 + 2) / 3 := by nlinarith [hsq]
      rw [← this, Real.sqrt_sq (by positivity)]
    linarith
  rwa [heq] at hbd

/-- **Theorem 4 (`Ext #2` Eq. 4.1, universal `2 / √3` bound):**
    For every tournament `T` of order `n ≥ 2` and every fractional DTM circulation `x`,
    `2 * ∑ x < (2 / √3) * (n * (n - 1) / 2)`. -/
theorem fractional_dtm_circulation_two_div_sqrt3_bound {n : ℕ} (hn : 2 ≤ n)
    (T : OrientedDigraph n) (hT : IsTournament T)
    (x : Fin n → Fin n → ℝ) (hDTM : IsFractionalDTM T x) (hcirc : IsCirculation x) :
    2 * ∑ u : Fin n, ∑ v : Fin n, x u v <
      (2 / Real.sqrt 3) * ((n : ℝ) * ((n : ℝ) - 1) / 2) := by
  have hbd := fractional_dtm_circulation_sqrt_bound T hT x hDTM hcirc
  have hsq3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3_gt1 : (1 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlt_inner : Real.sqrt (((n : ℝ) ^ 2 + 2) / 3) - 1 < ((n : ℝ) - 1) / Real.sqrt 3 := by
    have hlt_sq : (n : ℝ) ^ 2 + 2 < ((n : ℝ) - 1 + Real.sqrt 3) ^ 2 := by
      have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith [hsq3_gt1, h3, hnR]
    have hlt_rt : Real.sqrt ((n : ℝ) ^ 2 + 2) < (n : ℝ) - 1 + Real.sqrt 3 := by
      rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ (n : ℝ) - 1 + Real.sqrt 3)]
      exact Real.sqrt_lt_sqrt (by positivity) hlt_sq
    rw [Real.sqrt_div (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2 + 2)]
    rw [show ((n : ℝ) - 1) / Real.sqrt 3 = (((n : ℝ) - 1 + Real.sqrt 3) / Real.sqrt 3) - 1 by
      field_simp [hsq3_pos.ne']; ring]
    linarith [div_lt_div_of_pos_right hlt_rt hsq3_pos]
  have hmul : (n : ℝ) * (Real.sqrt (((n : ℝ) ^ 2 + 2) / 3) - 1) <
      (n : ℝ) * (((n : ℝ) - 1) / Real.sqrt 3) :=
    mul_lt_mul_of_pos_left hlt_inner (by linarith)
  have hR : (n : ℝ) * (((n : ℝ) - 1) / Real.sqrt 3) =
      (2 / Real.sqrt 3) * ((n : ℝ) * ((n : ℝ) - 1) / 2) := by field_simp [hsq3_pos.ne']
  linarith

/-- **Theorem 4(1) (`Ext #2` §4) — Exact Closure for ALL Tournaments on `2 ≤ n ≤ 7`:**
    Every fractional DTM circulation `x ∈ P(T)` on `2 ≤ n ≤ 7` obeys `4 * ∑ x ≤ n * (n - 1)`. -/
theorem fractional_dtm_circulation_closed_le_7 {n : ℕ} (hn2 : 2 ≤ n) (hn7 : n ≤ 7)
    (T : OrientedDigraph n) (hT : IsTournament T)
    (x : Fin n → Fin n → ℝ) (hDTM : IsFractionalDTM T x) (hcirc : IsCirculation x) :
    4 * ∑ u : Fin n, ∑ v : Fin n, x u v ≤ (n : ℝ) * ((n : ℝ) - 1) := by
  interval_cases n
  · have h := fractional_dtm_circulation_int_t_bound T hT x hDTM hcirc (t := 1) le_rfl
    norm_num at h ⊢; linarith
  · have h := fractional_dtm_circulation_int_t_bound T hT x hDTM hcirc (t := 1) le_rfl
    norm_num at h ⊢; linarith
  · have h := fractional_dtm_circulation_int_t_bound T hT x hDTM hcirc (t := 1) le_rfl
    norm_num at h ⊢; linarith
  · have h := fractional_dtm_circulation_int_t_bound T hT x hDTM hcirc (t := 1) le_rfl
    norm_num at h ⊢; linarith
  · have h := fractional_dtm_circulation_int_t_bound T hT x hDTM hcirc (t := 2) (by omega)
    norm_num at h ⊢; linarith
  · have h := fractional_dtm_circulation_int_t_bound T hT x hDTM hcirc (t := 2) (by omega)
    norm_num at h ⊢; linarith

/-- **Theorem 4(3) (Unweighted `2 / √3` bound for ALL Eulerian `QFree(4)` digraphs):** -/
theorem unweighted_eulerian_qfree4_two_div_sqrt3 {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 4) (hEul : D.IsEulerian) :
    4 * (arcCount D : ℝ) ≤ (2 / Real.sqrt 3) * (n : ℝ) * ((n : ℝ) - 1) := by
  by_cases hn2 : n < 2
  · interval_cases n
    · simp [arcCount_eq_sum_ite]
    · have h0 : arcCount D = 0 := by
        rw [arcCount_eq_sum_ite]
        refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
        have : u = v := Subsingleton.elim u v; subst this; simp [D.irrefl]
      simp [h0]
  · obtain ⟨T, hM⟩ := qfree4_exists_host_tournament D hfree
    let x : Fin n → Fin n → ℝ := fun u v => if D.adj u v = true then 1 else 0
    have hDTM : IsFractionalDTM T x := by
      refine ⟨fun u v => by dsimp [x]; split_ifs <;> norm_num,
        fun u v hf => by
          dsimp [x]; split_ifs with ha
          · rw [hM.2.1 u v ha] at hf; cases hf
          · rfl,
        fun u v w huv hvw hwu => by
          dsimp [x]
          by_cases h1 : D.adj u v = true <;> by_cases h2 : D.adj v w = true <;>
            by_cases h3 : D.adj w u = true
          · exact absurd ⟨h1, h2⟩ (hM.2.2 u v w huv hvw hwu)
          · exact absurd ⟨h1, h2⟩ (hM.2.2 u v w huv hvw hwu)
          · exact absurd ⟨h3, h1⟩ (hM.2.2 w u v hwu huv hvw)
          · simp [h1, h2, h3]
          · exact absurd ⟨h2, h3⟩ (hM.2.2 v w u hvw hwu huv)
          · simp [h1, h2, h3]
          · simp [h1, h2, h3]
          · simp [h1, h2, h3]⟩
    have hcirc : IsCirculation x := fun v => by
      have hL : ∑ u : Fin n, x u v = (D.inDeg v : ℝ) := by
        simp only [x, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
      have hR : ∑ w : Fin n, x v w = (D.outDeg v : ℝ) := by
        simp only [x, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
      rw [hL, hR]; exact_mod_cast (hEul v).symm
    have hlt := fractional_dtm_circulation_two_div_sqrt3_bound (by omega : 2 ≤ n) T hM.1 x hDTM hcirc
    have hsum : ∑ u : Fin n, ∑ v : Fin n, x u v = (arcCount D : ℝ) := by
      rw [arcCount_eq_sum_ite]; push_cast
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
        rfl
    rw [hsum] at hlt; linarith

/-- **Theorem 4(3) (`Ext #2` Eq. 4.2) — Unconditional All-`n` `2 / √3` Bound for
    ALL Weighted-Eulerian `QFree(4)` Digraphs!** -/
theorem weightedEulerianCH4_unconditional_two_div_sqrt3 {n : ℕ} (hn : 0 < n)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe 4)
    (w : Fin n → ℝ) (hw_nn : ∀ i : Fin n, 0 ≤ w i) (hw_sum : ∑ i : Fin n, w i = 1)
    (heul : ∀ i : Fin n, ∑ j ∈ D.outNbrs i, w j = ∑ j ∈ D.inNbrs i, w j) :
    (∑ i : Fin n, (w i) ^ 2) +
      4 * (∑ i : Fin n, ∑ j : Fin n, w i * D.adjMat i j * w j) ≤ 2 / Real.sqrt 3 := by
  let α : ℝ := 2 / Real.sqrt 3
  have hα_ge1 : (1 : ℝ) ≤ α := by
    dsimp [α]; rw [one_le_div (Real.sqrt_pos.mpr (by norm_num))]
    calc Real.sqrt 3 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  by_contra hgt
  push Not at hgt
  have heul' : ∀ i : Fin n, ∑ j : Fin n, D.adjMat i j * w j = ∑ j : Fin n, D.adjMat j i * w j :=
    fun i => by rw [D.adjMat_mulVec_eq_sum_outNbrs, D.adjMat_transpose_mulVec_eq_sum_inNbrs, heul i]
  let gap : ℝ := (∑ i : Fin n, (w i) ^ 2) +
    4 * (∑ i : Fin n, ∑ j : Fin n, w i * D.adjMat i j * w j) - α
  have hgap_pos : 0 < gap := by dsimp [gap]; linarith
  let ε : ℝ := gap / (20 * (n : ℝ) ^ 2 + 1)
  have hε_pos : 0 < ε := div_pos hgap_pos (by positivity)
  obtain ⟨q, hq_nn, hq_sum, hq_eul, hq_close⟩ :=
    rat_eulerian_dense_in_real_eulerian D w hw_nn hw_sum heul' hε_pos
  have hdiff_diag : |(∑ i : Fin n, (w i) ^ 2) - (∑ i : Fin n, ((q i : ℝ)) ^ 2)| ≤ 2 * (n : ℝ) * ε := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ i : Fin n, ((w i) ^ 2 - (q i : ℝ) ^ 2)|
        ≤ ∑ i : Fin n, |(w i) ^ 2 - (q i : ℝ) ^ 2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, (2 * ε) := Finset.sum_le_sum fun i _ => by
          have hwi1 : w i ≤ 1 := by
            rw [← hw_sum]; exact Finset.single_le_sum (fun j _ => hw_nn j) (Finset.mem_univ i)
          have hqR : ∑ j : Fin n, (q j : ℝ) = 1 := by exact_mod_cast hq_sum
          have hqi1 : (q i : ℝ) ≤ 1 := by
            rw [← hqR]; exact Finset.single_le_sum (fun j _ => Rat.cast_nonneg.mpr (hq_nn j)) (Finset.mem_univ i)
          have hqi0 : 0 ≤ (q i : ℝ) := by exact_mod_cast hq_nn i
          have hc : |w i - (q i : ℝ)| ≤ ε := by rw [abs_sub_comm]; exact le_of_lt (hq_close i)
          calc |(w i) ^ 2 - (q i : ℝ) ^ 2|
              = |w i - (q i : ℝ)| * |w i + (q i : ℝ)| := by rw [← abs_mul]; ring_nf
            _ ≤ ε * 2 := mul_le_mul hc (by rw [abs_of_nonneg (by linarith [hw_nn i])]; linarith)
                (abs_nonneg _) hε_pos.le
            _ = 2 * ε := by ring
      _ = 2 * (n : ℝ) * ε := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hdiff_adj : |(∑ i : Fin n, ∑ j : Fin n, w i * D.adjMat i j * w j) -
      (∑ i : Fin n, ∑ j : Fin n, (q i : ℝ) * D.adjMat i j * (q j : ℝ))| ≤ 2 * (n : ℝ) ^ 2 * ε := by
    simp_rw [← Finset.sum_sub_distrib]
    calc |∑ i : Fin n, ∑ j : Fin n, (w i * D.adjMat i j * w j - (q i : ℝ) * D.adjMat i j * (q j : ℝ))|
        ≤ ∑ i : Fin n, |∑ j : Fin n, (w i * D.adjMat i j * w j - (q i : ℝ) * D.adjMat i j * (q j : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (2 * ε) := Finset.sum_le_sum fun i _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
              have hwi1 : w i ≤ 1 := by
                rw [← hw_sum]; exact Finset.single_le_sum (fun r _ => hw_nn r) (Finset.mem_univ i)
              have hqR : ∑ r : Fin n, (q r : ℝ) = 1 := by exact_mod_cast hq_sum
              have hqj1 : (q j : ℝ) ≤ 1 := by
                rw [← hqR]; exact Finset.single_le_sum (fun r _ => Rat.cast_nonneg.mpr (hq_nn r)) (Finset.mem_univ j)
              have hqj0 : 0 ≤ (q j : ℝ) := by exact_mod_cast hq_nn j
              have hci : |w i - (q i : ℝ)| ≤ ε := by rw [abs_sub_comm]; exact le_of_lt (hq_close i)
              have hcj : |w j - (q j : ℝ)| ≤ ε := by rw [abs_sub_comm]; exact le_of_lt (hq_close j)
              calc |w i * D.adjMat i j * w j - (q i : ℝ) * D.adjMat i j * (q j : ℝ)|
                  = |D.adjMat i j| * |(w i - (q i : ℝ)) * (q j : ℝ) + w i * (w j - (q j : ℝ))| := by
                      rw [← abs_mul]; ring_nf
                _ ≤ 1 * (|(w i - (q i : ℝ)) * (q j : ℝ)| + |w i * (w j - (q j : ℝ))|) :=
                      mul_le_mul (by rw [abs_of_nonneg (D.adjMat_nonneg i j)]; exact D.adjMat_le_one i j)
                        (abs_add_le _ _) (abs_nonneg _) zero_le_one
                _ = |w i - (q i : ℝ)| * (q j : ℝ) + w i * |w j - (q j : ℝ)| := by
                      rw [one_mul, abs_mul, abs_mul, abs_of_nonneg hqj0, abs_of_nonneg (hw_nn i)]
                _ ≤ ε * 1 + 1 * ε := add_le_add
                      (mul_le_mul hci hqj1 hqj0 hε_pos.le)
                      (mul_le_mul hwi1 hcj (abs_nonneg _) zero_le_one)
                _ = 2 * ε := by ring)
      _ = 2 * (n : ℝ) ^ 2 * ε := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  let δ : ℝ := (∑ i : Fin n, (q i : ℝ) ^ 2) +
    4 * (∑ i : Fin n, ∑ j : Fin n, (q i : ℝ) * D.adjMat i j * (q j : ℝ)) - α
  have hδ_pos : 0 < δ := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h10 : 10 * (n : ℝ) ^ 2 * ε < gap := by
      have hden_pos : (0 : ℝ) < 20 * (n : ℝ) ^ 2 + 1 := by positivity
      calc 10 * (n : ℝ) ^ 2 * ε = (10 * (n : ℝ) ^ 2) * (gap / (20 * (n : ℝ) ^ 2 + 1)) := rfl
        _ < (20 * (n : ℝ) ^ 2 + 1) * (gap / (20 * (n : ℝ) ^ 2 + 1)) :=
            mul_lt_mul_of_pos_right (by nlinarith) hε_pos
        _ = gap := mul_div_cancel₀ gap hden_pos.ne'
    nlinarith [(abs_le.mp hdiff_diag).2, (abs_le.mp hdiff_adj).2, hε_pos, hn1, hgap_pos, h10]
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun i => 0 < q i
  have hS_ne : S.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : ∑ i : Fin n, q i = 0 := Finset.sum_eq_zero fun i _ => by
      have hnot : ¬0 < q i := fun hlt => by
        have : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
        simp [hemp] at this
      exact le_antisymm (not_lt.mp hnot) (hq_nn i)
    linarith
  let s : ℕ := S.card
  let eS : Fin s ≃ S := (Fintype.equivFinOfCardEq (by simp [s])).symm
  let emb : Fin s → Fin n := fun i => (eS i).val
  let DS : OrientedDigraph s := inducedDigraph D emb
  have hDS_free : ¬DS.hasDirectedCycleLe 4 := inducedDigraph_not_hasDirectedCycleLe D emb hfree
  have hq_out : ∀ i : Fin n, i ∉ S → q i = 0 := fun i hi =>
    le_antisymm (by simpa [S] using hi) (hq_nn i)
  have hq_pos : ∀ i : Fin s, 0 < q (emb i) := fun i => (Finset.mem_filter.mp (eS i).property).2
  let M : ℕ := ∏ i : Fin s, (q (emb i)).den
  have hM_pos : 0 < M := Finset.prod_pos fun i _ => (q (emb i)).den_pos
  have hden_dvd : ∀ i : Fin s, ((q (emb i)).den : ℤ) ∣ (M : ℤ) := fun i => by
    exact_mod_cast Finset.dvd_prod_of_mem (fun j : Fin s => (q (emb j)).den) (Finset.mem_univ i)
  let a : Fin s → ℕ := fun i => (q (emb i) * (M : ℚ)).num.toNat
  have ha_eq : ∀ i : Fin s, (a i : ℚ) = q (emb i) * (M : ℚ) := fun i => by
    have hdvd := hden_dvd i
    have hmul_int : q (emb i) * (M : ℚ) =
        ((q (emb i)).num * ((M : ℤ) / ((q (emb i)).den : ℤ)) : ℤ) := by
      have hM_split : (M : ℤ) = ((q (emb i)).den : ℤ) * ((M : ℤ) / ((q (emb i)).den : ℤ)) :=
        (Int.mul_ediv_cancel' hdvd).symm
      have hM_q : (M : ℚ) = ((q (emb i)).den : ℚ) * (((M : ℤ) / ((q (emb i)).den : ℤ) : ℤ) : ℚ) := by
        exact_mod_cast hM_split
      conv_lhs => rw [← Rat.num_div_den (q (emb i))]
      rw [hM_q]
      have hdn : ((q (emb i)).den : ℚ) ≠ 0 := by exact_mod_cast (q (emb i)).den_ne_zero
      field_simp [hdn]; push_cast; rfl
    have hnn_rat : 0 ≤ q (emb i) * (M : ℚ) :=
      mul_nonneg (hq_pos i).le (by exact_mod_cast Nat.zero_le M)
    rw [hmul_int] at hnn_rat ⊢
    have hnn_int : 0 ≤ (q (emb i)).num * ((M : ℤ) / ((q (emb i)).den : ℤ)) := by
      exact_mod_cast hnn_rat
    simp only [a, hmul_int, Rat.num_intCast]
    exact_mod_cast Int.toNat_of_nonneg hnn_int
  have ha_pos : ∀ i : Fin s, 0 < a i := fun i => by
    have hpos_q : (0 : ℚ) < (a i : ℚ) := by
      rw [ha_eq i]; exact mul_pos (hq_pos i) (by exact_mod_cast hM_pos)
    exact_mod_cast hpos_q
  have hsum_a : ∑ i : Fin s, a i = M := by
    have hQ_sum_emb : ∑ i : Fin s, q (emb i) = 1 := by
      calc ∑ i : Fin s, q (emb i) = ∑ u : S, q u.val := Equiv.sum_comp eS (fun u : S => q u.val)
        _ = ∑ i ∈ S, q i := Finset.sum_coe_sort S q
        _ = ∑ i : Fin n, q i := Finset.sum_subset (Finset.subset_univ S) fun i _ hi => hq_out i hi
        _ = 1 := hq_sum
    have hQ : ((∑ i : Fin s, a i : ℕ) : ℚ) = (M : ℚ) := by
      push_cast; simp_rw [ha_eq, ← Finset.sum_mul, hQ_sum_emb, one_mul]
    exact_mod_cast hQ
  have ha_eul : ∀ i : Fin s,
      (∑ j : Fin s, if DS.adj i j = true then a j else 0) =
        ∑ j : Fin s, if DS.adj j i = true then a j else 0 := fun i => by
    have hi := hq_eul (emb i)
    have hL : (∑ j : Fin s, if DS.adj i j = true then (a j : ℚ) else 0) =
        (∑ j : Fin n, (if D.adj (emb i) j = true then (1 : ℚ) else 0) * q j) * (M : ℚ) := by
      calc _ = ∑ j : Fin s, (if D.adj (emb i) (emb j) = true then (1 : ℚ) else 0) * (q (emb j) * (M : ℚ)) :=
              Finset.sum_congr rfl fun j _ => by
                change (if D.adj (emb i) (emb j) = true then (a j : ℚ) else 0) = _
                rw [ha_eq j]; split_ifs <;> ring
        _ = (∑ j : Fin s, (if D.adj (emb i) (emb j) = true then (1 : ℚ) else 0) * q (emb j)) * (M : ℚ) := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
        _ = (∑ j : Fin n, (if D.adj (emb i) j = true then (1 : ℚ) else 0) * q j) * (M : ℚ) := by
              congr 1
              calc _ = ∑ u : S, (if D.adj (emb i) u.val = true then (1 : ℚ) else 0) * q u.val :=
                      Equiv.sum_comp eS (fun u : S => (if D.adj (emb i) u.val = true then (1 : ℚ) else 0) * q u.val)
                _ = ∑ j ∈ S, (if D.adj (emb i) j = true then (1 : ℚ) else 0) * q j :=
                      Finset.sum_coe_sort S (fun j => (if D.adj (emb i) j = true then (1 : ℚ) else 0) * q j)
                _ = ∑ j : Fin n, (if D.adj (emb i) j = true then (1 : ℚ) else 0) * q j :=
                      Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by simp [hq_out j hj]
    have hR : (∑ j : Fin s, if DS.adj j i = true then (a j : ℚ) else 0) =
        (∑ j : Fin n, (if D.adj j (emb i) = true then (1 : ℚ) else 0) * q j) * (M : ℚ) := by
      calc _ = ∑ j : Fin s, (if D.adj (emb j) (emb i) = true then (1 : ℚ) else 0) * (q (emb j) * (M : ℚ)) :=
              Finset.sum_congr rfl fun j _ => by
                change (if D.adj (emb j) (emb i) = true then (a j : ℚ) else 0) = _
                rw [ha_eq j]; split_ifs <;> ring
        _ = (∑ j : Fin s, (if D.adj (emb j) (emb i) = true then (1 : ℚ) else 0) * q (emb j)) * (M : ℚ) := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
        _ = (∑ j : Fin n, (if D.adj j (emb i) = true then (1 : ℚ) else 0) * q j) * (M : ℚ) := by
              congr 1
              calc _ = ∑ u : S, (if D.adj u.val (emb i) = true then (1 : ℚ) else 0) * q u.val :=
                      Equiv.sum_comp eS (fun u : S => (if D.adj u.val (emb i) = true then (1 : ℚ) else 0) * q u.val)
                _ = ∑ j ∈ S, (if D.adj j (emb i) = true then (1 : ℚ) else 0) * q j :=
                      Finset.sum_coe_sort S (fun j => (if D.adj j (emb i) = true then (1 : ℚ) else 0) * q j)
                _ = ∑ j : Fin n, (if D.adj j (emb i) = true then (1 : ℚ) else 0) * q j :=
                      Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by simp [hq_out j hj]
    have hQ : ((∑ j : Fin s, if DS.adj i j = true then a j else 0 : ℕ) : ℚ) =
        ((∑ j : Fin s, if DS.adj j i = true then a j else 0 : ℕ) : ℚ) := by
      push_cast; rw [hL, hR, hi]
    exact_mod_cast hQ
  have hsum_a_eq : (∑ i : Fin s, (a i : ℝ) ^ 2) +
      4 * (∑ i : Fin s, ∑ j : Fin s, if DS.adj i j = true then (a i : ℝ) * (a j : ℝ) else 0) =
      (α + δ) * (M : ℝ) ^ 2 := by
    have haR : ∀ i : Fin s, (a i : ℝ) = (q (emb i) : ℝ) * (M : ℝ) := fun i => by
      exact_mod_cast ha_eq i
    have hdiag : ∑ i : Fin s, (a i : ℝ) ^ 2 = (M : ℝ) ^ 2 * ∑ i : Fin n, (q i : ℝ) ^ 2 := by
      simp_rw [haR, mul_pow, ← Finset.sum_mul]; rw [mul_comm]; congr 1
      calc ∑ i : Fin s, (q (emb i) : ℝ) ^ 2 = ∑ u : S, (q u.val : ℝ) ^ 2 :=
              Equiv.sum_comp eS (fun u : S => (q u.val : ℝ) ^ 2)
        _ = ∑ i ∈ S, (q i : ℝ) ^ 2 := Finset.sum_coe_sort S (fun i => (q i : ℝ) ^ 2)
        _ = ∑ i : Fin n, (q i : ℝ) ^ 2 :=
              Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by simp [hq_out i hi]
    have hcross : (∑ i : Fin s, ∑ j : Fin s, if DS.adj i j = true then (a i : ℝ) * (a j : ℝ) else 0) =
        (M : ℝ) ^ 2 * ∑ i : Fin n, ∑ j : Fin n, (q i : ℝ) * D.adjMat i j * (q j : ℝ) := by
      have hterm : ∀ i j : Fin s,
          (if DS.adj i j = true then (a i : ℝ) * (a j : ℝ) else 0) =
          (M : ℝ) ^ 2 * ((q (emb i) : ℝ) * D.adjMat (emb i) (emb j) * (q (emb j) : ℝ)) := fun i j => by
        rw [haR i, haR j]
        change (if D.adj (emb i) (emb j) = true then _ else _) = _
        simp only [OrientedDigraph.adjMat, Matrix.of_apply]; split_ifs <;> ring
      simp_rw [hterm, ← Finset.mul_sum]; congr 1
      calc ∑ i : Fin s, ∑ j : Fin s, (q (emb i) : ℝ) * D.adjMat (emb i) (emb j) * (q (emb j) : ℝ)
          = ∑ i : Fin s, ∑ j : Fin n, (q (emb i) : ℝ) * D.adjMat (emb i) j * (q j : ℝ) :=
              Finset.sum_congr rfl fun i _ => by
                calc _ = ∑ u : S, (q (emb i) : ℝ) * D.adjMat (emb i) u.val * (q u.val : ℝ) :=
                        Equiv.sum_comp eS (fun u : S => (q (emb i) : ℝ) * D.adjMat (emb i) u.val * (q u.val : ℝ))
                  _ = ∑ j ∈ S, (q (emb i) : ℝ) * D.adjMat (emb i) j * (q j : ℝ) :=
                        Finset.sum_coe_sort S (fun j => (q (emb i) : ℝ) * D.adjMat (emb i) j * (q j : ℝ))
                  _ = ∑ j : Fin n, (q (emb i) : ℝ) * D.adjMat (emb i) j * (q j : ℝ) :=
                        Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by simp [hq_out j hj]
        _ = ∑ j : Fin n, ∑ i : Fin s, (q (emb i) : ℝ) * D.adjMat (emb i) j * (q j : ℝ) :=
              Finset.sum_comm
        _ = ∑ j : Fin n, ∑ i : Fin n, (q i : ℝ) * D.adjMat i j * (q j : ℝ) :=
              Finset.sum_congr rfl fun j _ => by
                calc _ = ∑ u : S, (q u.val : ℝ) * D.adjMat u.val j * (q j : ℝ) :=
                        Equiv.sum_comp eS (fun u : S => (q u.val : ℝ) * D.adjMat u.val j * (q j : ℝ))
                  _ = ∑ i ∈ S, (q i : ℝ) * D.adjMat i j * (q j : ℝ) :=
                        Finset.sum_coe_sort S (fun i => (q i : ℝ) * D.adjMat i j * (q j : ℝ))
                  _ = ∑ i : Fin n, (q i : ℝ) * D.adjMat i j * (q j : ℝ) :=
                        Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by simp [hq_out i hi]
        _ = ∑ i : Fin n, ∑ j : Fin n, (q i : ℝ) * D.adjMat i j * (q j : ℝ) := Finset.sum_comm
    rw [hdiag, hcross]; dsimp [δ]; ring
  obtain ⟨k, hk⟩ := exists_nat_gt (1 + 1 / (δ * (M : ℝ)))
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) < (k : ℝ) := by linarith [show (0 : ℝ) < 1 / (δ * (M : ℝ)) by positivity]
    exact_mod_cast le_of_lt this
  let m : Fin s → ℕ := fun i => 4 * k * a i
  let d : Fin s → ℕ := fun i => k * a i - 1
  have hbd : ∀ i : Fin s, 4 * d i < m i := fun i => by
    have hka : 1 ≤ k * a i := Nat.mul_pos hk1 (ha_pos i)
    dsimp [m, d]
    calc 4 * (k * a i - 1) < 4 * (k * a i) := by omega
      _ = 4 * k * a i := (mul_assoc 4 k (a i)).symm
  have hord : ∑ i : Fin s, m i = 4 * k * M := by simp only [m, ← Finset.mul_sum, hsum_a]
  let B0 := circulantBlowup DS m d hbd
  have hB0_free : ¬B0.hasDirectedCycleLe 4 := circulantBlowup_not_hasDirectedCycleLe_four DS m d hbd hDS_free
  have hB0_eul : B0.IsEulerian := fun u => by
    change B0.outDeg u = B0.inDeg u
    rw [circulantBlowup_outDeg DS m d hbd u, circulantBlowup_inDeg DS m d hbd u]
    congr 1
    have hL : ∀ i0 : Fin s, (∑ j : Fin s, if DS.adj i0 j = true then m j else 0) =
        4 * k * ∑ j : Fin s, if DS.adj i0 j = true then a j else 0 := fun i0 => by
      simp only [m, Finset.mul_sum, mul_ite, mul_zero]
    have hR : ∀ i0 : Fin s, (∑ j : Fin s, if DS.adj j i0 = true then m j else 0) =
        4 * k * ∑ j : Fin s, if DS.adj j i0 = true then a j else 0 := fun i0 => by
      simp only [m, Finset.mul_sum, mul_ite, mul_zero]
    rw [hL, hR, ha_eul]
  have hB0_bd := unweighted_eulerian_qfree4_two_div_sqrt3 B0 hB0_free hB0_eul
  have hB0_eq : 4 * (arcCount B0 : ℝ) =
      (α + δ) * ((4 * k * M : ℕ) : ℝ) ^ 2 - 4 * ((4 * k * M : ℕ) : ℝ) := by
    rw [circulantBlowup_arcCount DS m d hbd]; push_cast
    have h1 : ∑ i : Fin s, (m i : ℝ) * (d i : ℝ) =
        (4 * (k : ℝ)) ^ 2 / 4 * (∑ i : Fin s, (a i : ℝ) ^ 2) - ((4 * k * M : ℕ) : ℝ) := by
      have hterm : ∀ i : Fin s, (m i : ℝ) * (d i : ℝ) =
          4 * (k : ℝ) ^ 2 * (a i : ℝ) ^ 2 - 4 * (k : ℝ) * (a i : ℝ) := fun i => by
        have hka : 1 ≤ k * a i := Nat.mul_pos hk1 (ha_pos i)
        have hdR : (d i : ℝ) = (k : ℝ) * (a i : ℝ) - 1 := by
          dsimp [d]; rw [Nat.cast_sub hka, Nat.cast_mul, Nat.cast_one]
        have hmR : (m i : ℝ) = 4 * (k : ℝ) * (a i : ℝ) := by dsimp [m]; push_cast; ring
        rw [hmR, hdR]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hsumR : ∑ i : Fin s, (a i : ℝ) = (M : ℝ) := by exact_mod_cast hsum_a
      rw [hsumR]; push_cast; ring
    have h2 : (∑ i : Fin s, ∑ j : Fin s, if DS.adj i j = true then (m i : ℝ) * (m j : ℝ) else 0) =
        (4 * (k : ℝ)) ^ 2 *
          ∑ i : Fin s, ∑ j : Fin s, if DS.adj i j = true then (a i : ℝ) * (a j : ℝ) else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [m]; push_cast; split_ifs <;> ring
    rw [h1, h2]
    have hscale : 4 * ((4 * (k : ℝ)) ^ 2 / 4 * (∑ i : Fin s, (a i : ℝ) ^ 2) - ((4 * k * M : ℕ) : ℝ) +
        (4 * (k : ℝ)) ^ 2 *
          ∑ i : Fin s, ∑ j : Fin s, if DS.adj i j = true then (a i : ℝ) * (a j : ℝ) else 0) =
        (4 * (k : ℝ)) ^ 2 * ((∑ i : Fin s, (a i : ℝ) ^ 2) +
          4 * ∑ i : Fin s, ∑ j : Fin s, if DS.adj i j = true then (a i : ℝ) * (a j : ℝ) else 0) -
        4 * ((4 * k * M : ℕ) : ℝ) := by ring
    rw [hscale, hsum_a_eq]; push_cast; ring
  have hordR : ((∑ i : Fin s, m i : ℕ) : ℝ) = ((4 * k * M : ℕ) : ℝ) := by exact_mod_cast hord
  have hNR_pos : (0 : ℝ) < ((4 * k * M : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (by omega : 0 < 4) hk1) hM_pos
  have h4 : 4 < δ * ((4 * k * M : ℕ) : ℝ) := by
    have hgt' : 1 / (δ * (M : ℝ)) < (k : ℝ) := by linarith
    have hmul : 1 < (k : ℝ) * (δ * (M : ℝ)) := (div_lt_iff₀ (by positivity)).mp hgt'
    push_cast; linarith
  have hB0_bd' : 4 * (arcCount B0 : ℝ) ≤ α * ((4 * k * M : ℕ) : ℝ) * (((4 * k * M : ℕ) : ℝ) - 1) := by
    calc 4 * (arcCount B0 : ℝ)
        ≤ (2 / Real.sqrt 3) * ((∑ i : Fin s, m i : ℕ) : ℝ) * (((∑ i : Fin s, m i : ℕ) : ℝ) - 1) := hB0_bd
      _ = α * ((4 * k * M : ℕ) : ℝ) * (((4 * k * M : ℕ) : ℝ) - 1) := by rw [hordR]
  nlinarith [hB0_eq, hB0_bd', h4, hNR_pos, hα_ge1]

/-! ### Part 3 — Huber-Tilt Identity, Fractional Cyclic Lift & Circulation Span
    (`Ext #2` Thms 1(3), 2(3), 6(1)) -/

/-- Scale-`w` Huber penalty `H_w(u)`. -/
noncomputable def huberPenalty (w u : ℝ) : ℝ :=
  if |u| ≤ w then u ^ 2 / 2 else w * |u| - w ^ 2 / 2

/-- Huber-Tilt functional `Ψ(T, X, w) = 2 wᵀ X w + (1/2) ‖w‖₂² - ∑ H_{w_v}((S_X w)_v)`. -/
noncomputable def huberTiltFunctional {n : ℕ} (_T : OrientedDigraph n)
    (X : Fin n → Fin n → ℝ) (w : Fin n → ℝ) : ℝ :=
  2 * (∑ u : Fin n, ∑ v : Fin n, w u * X u v * w v) +
  (1 / 2 : ℝ) * (∑ u : Fin n, (w u) ^ 2) -
  ∑ v : Fin n, huberPenalty (w v) (∑ u : Fin n, (X v u - X u v) * w u)

/-- Canonical transitive tournament `TT_n` on `Fin n` (`i → j ↔ i < j`). -/
def transitiveTournament (n : ℕ) : OrientedDigraph n where
  adj := fun i j => decide (i.val < j.val)
  irrefl := fun i => by simp
  antisymm := fun i j h => by
    simp only [decide_eq_true_eq] at h
    simp only [decide_eq_false_iff_not]; omega

/-- **Theorem 1(3) (`Ext #2` Eq. 1.4) — Exact Polynomial Identity on `TT_n`:**
    For every `n ≥ 1` and every probability vector `w ∈ Δ_n`,
    `Ψ(TT_n, TT_n, w) = 1 / 2`. -/
theorem huberTilt_transitive_tournament_eq_half {n : ℕ} (hn : 1 ≤ n)
    (w : Fin n → ℝ) (hw_nn : ∀ i : Fin n, 0 ≤ w i) (hw_sum : ∑ i : Fin n, w i = 1) :
    huberTiltFunctional (transitiveTournament n)
      (fun u v => if u.val < v.val then 1 else 0) w = 1 / 2 := by
  let X : Fin n → Fin n → ℝ := fun u v => if u.val < v.val then 1 else 0
  let L : Fin n → ℝ := fun i => ∑ j : Fin n, if j.val < i.val then w j else 0
  let R : Fin n → ℝ := fun i => ∑ j : Fin n, if i.val < j.val then w j else 0
  have hLR_sum : ∀ i : Fin n, L i + w i + R i = 1 := fun i => by
    have hpt : ∀ j : Fin n,
        (if j.val < i.val then w j else 0) + (if j = i then w j else 0) +
          (if i.val < j.val then w j else 0) = w j := fun j => by
      rcases lt_trichotomy j.val i.val with h | h | h
      · have hne : j ≠ i := fun heq => by rw [heq] at h; omega
        simp [h, hne, show ¬i.val < j.val by omega]
      · have heq : j = i := Fin.ext h
        simp [heq]
      · have hne : j ≠ i := fun heq => by rw [heq] at h; omega
        simp [h, hne, show ¬j.val < i.val by omega]
    calc L i + w i + R i
        = (∑ j : Fin n, if j.val < i.val then w j else 0) +
          (∑ j : Fin n, if j = i then w j else 0) +
          (∑ j : Fin n, if i.val < j.val then w j else 0) := by simp [L, R]
      _ = ∑ j : Fin n, w j := by
          simp_rw [← Finset.sum_add_distrib, hpt]
      _ = 1 := hw_sum
  have hS_eq : ∀ i : Fin n, ∑ j : Fin n, (X i j - X j i) * w j = R i - L i := fun i => by
    simp only [X, sub_mul, Finset.sum_sub_distrib, L, R]
    congr 1 <;> exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  have hquad : 2 * (∑ u : Fin n, ∑ v : Fin n, w u * X u v * w v) + ∑ u : Fin n, (w u) ^ 2 = 1 := by
    have hsw : ∑ u : Fin n, ∑ v : Fin n, w u * X u v * w v =
        ∑ u : Fin n, ∑ v : Fin n, w u * X v u * w v := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    have hpt : ∀ u v : Fin n, w u * X u v * w v + w u * X v u * w v +
        (if u = v then (w u) ^ 2 else 0) = w u * w v := fun u v => by
      dsimp [X]
      rcases lt_trichotomy u.val v.val with h | h | h
      · have hne : u ≠ v := fun heq => by rw [heq] at h; omega
        simp [h, hne, show ¬v.val < u.val by omega]
      · have heq : u = v := Fin.ext h
        simp [heq]; ring
      · have hne : u ≠ v := fun heq => by rw [heq] at h; omega
        simp [h, hne, show ¬u.val < v.val by omega]
    calc 2 * (∑ u : Fin n, ∑ v : Fin n, w u * X u v * w v) + ∑ u : Fin n, (w u) ^ 2
        = (∑ u : Fin n, ∑ v : Fin n, w u * X u v * w v) +
          (∑ u : Fin n, ∑ v : Fin n, w u * X v u * w v) +
          (∑ u : Fin n, ∑ v : Fin n, if u = v then (w u) ^ 2 else 0) := by
            rw [← hsw]; simp; ring
      _ = ∑ u : Fin n, ∑ v : Fin n, w u * w v := by
            simp_rw [← Finset.sum_add_distrib, hpt]
      _ = (∑ u : Fin n, w u) * (∑ v : Fin n, w v) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
      _ = 1 := by rw [hw_sum, one_mul]
  -- Pick the median index `k`: smallest `k` with `1/2 ≤ L k + w k`.
  let cand : Finset (Fin n) := Finset.univ.filter fun i => 1 / 2 ≤ L i + w i
  have hcand_ne : cand.Nonempty := by
    let last : Fin n := ⟨n - 1, by omega⟩
    have hR0 : R last = 0 := Finset.sum_eq_zero fun j _ => by
      have := j.isLt; simp [last, show ¬n - 1 < j.val by omega]
    have hsum := hLR_sum last
    rw [hR0, add_zero] at hsum
    exact ⟨last, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩⟩
  let k : Fin n := cand.min' hcand_ne
  have hk_ge : 1 / 2 ≤ L k + w k := (Finset.mem_filter.mp (cand.min'_mem hcand_ne)).2
  have hk_lt_half : ∀ i : Fin n, i.val < k.val → L i + w i ≤ 1 / 2 := fun i hi => by
    have hnot : i ∉ cand := fun hm => by
      have hle : k ≤ i := cand.min'_le i hm
      exact absurd hle (not_le.mpr (Fin.mk_lt_mk.mpr hi))
    have : ¬(1 / 2 ≤ L i + w i) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    linarith
  have hL_le : L k ≤ 1 / 2 := by
    by_cases hk0 : k.val = 0
    · have : L k = 0 := Finset.sum_eq_zero fun j _ => by simp [hk0]
      linarith
    · let prev : Fin n := ⟨k.val - 1, by omega⟩
      have hprev := hk_lt_half prev (by dsimp [prev]; omega)
      have heq : L prev + w prev = L k := by
        have hpt : ∀ j : Fin n,
            (if j.val < prev.val then w j else 0) + (if j = prev then w j else 0) =
            (if j.val < k.val then w j else 0) := fun j => by
          by_cases h1 : j.val < k.val - 1
          · have hne : j ≠ prev := fun heq => by rw [heq] at h1; dsimp [prev] at h1; omega
            simp [prev, h1, hne, show j.val < k.val by omega]
          · by_cases h2 : j.val = k.val - 1
            · have heqj : j = prev := Fin.ext h2
              simp [prev, heqj, show k.val - 1 < k.val by omega]
            · have hne : j ≠ prev := fun heq => h2 (congrArg Fin.val heq)
              simp [prev, h1, hne, show ¬j.val < k.val by omega]
        calc L prev + w prev
            = (∑ j : Fin n, if j.val < prev.val then w j else 0) +
              (∑ j : Fin n, if j = prev then w j else 0) := by simp [L]
          _ = ∑ j : Fin n, ((if j.val < prev.val then w j else 0) +
              (if j = prev then w j else 0)) := (Finset.sum_add_distrib).symm
          _ = L k := Finset.sum_congr rfl fun j _ => hpt j
      linarith
  have hprefix_sq : ∀ (S : Finset (Fin n)),
      2 * (∑ i ∈ S, w i * (∑ j ∈ S, if j.val < i.val then w j else 0)) +
      (∑ i ∈ S, (w i) ^ 2) = (∑ i ∈ S, w i) ^ 2 := fun S => by
    have hsw : ∑ i ∈ S, ∑ j ∈ S, (if j.val < i.val then w i * w j else 0) =
        ∑ i ∈ S, ∑ j ∈ S, (if i.val < j.val then w i * w j else 0) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    have hL : ∑ i ∈ S, w i * (∑ j ∈ S, if j.val < i.val then w j else 0) =
        ∑ i ∈ S, ∑ j ∈ S, (if j.val < i.val then w i * w j else 0) :=
      Finset.sum_congr rfl fun i _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    have hpt : ∀ i ∈ S, ∀ j ∈ S,
        (if j.val < i.val then w i * w j else 0) +
        (if i.val < j.val then w i * w j else 0) +
        (if i = j then (w i) ^ 2 else 0) = w i * w j := fun i _ j _ => by
      rcases lt_trichotomy j.val i.val with h | h | h
      · have hne : i ≠ j := fun heq => by rw [heq] at h; omega
        simp [h, hne, show ¬i.val < j.val by omega]
      · have heq : i = j := Fin.ext h.symm
        simp [heq]; ring
      · have hne : i ≠ j := fun heq => by rw [heq] at h; omega
        simp [h, hne, show ¬j.val < i.val by omega]
    calc 2 * (∑ i ∈ S, w i * (∑ j ∈ S, if j.val < i.val then w j else 0)) + ∑ i ∈ S, (w i) ^ 2
        = (∑ i ∈ S, ∑ j ∈ S, if j.val < i.val then w i * w j else 0) +
          (∑ i ∈ S, ∑ j ∈ S, if i.val < j.val then w i * w j else 0) +
          (∑ i ∈ S, ∑ j ∈ S, if i = j then (w i) ^ 2 else 0) := by
            rw [hL, ← hsw]
            have hd : ∑ i ∈ S, ∑ j ∈ S, (if i = j then (w i) ^ 2 else 0) = ∑ i ∈ S, (w i) ^ 2 :=
              Finset.sum_congr rfl fun i hi => by simp [hi]
            rw [hd]; ring
      _ = ∑ i ∈ S, ∑ j ∈ S, w i * w j := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j hj => hpt i hi j hj
      _ = (∑ i ∈ S, w i) ^ 2 := by
            rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  have hsuffix_sq : ∀ (S : Finset (Fin n)),
      2 * (∑ i ∈ S, w i * (∑ j ∈ S, if i.val < j.val then w j else 0)) +
      (∑ i ∈ S, (w i) ^ 2) = (∑ i ∈ S, w i) ^ 2 := fun S => by
    have hsw : ∑ i ∈ S, ∑ j ∈ S, (if i.val < j.val then w i * w j else 0) =
        ∑ i ∈ S, ∑ j ∈ S, (if j.val < i.val then w i * w j else 0) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    have hL : ∑ i ∈ S, w i * (∑ j ∈ S, if i.val < j.val then w j else 0) =
        ∑ i ∈ S, ∑ j ∈ S, (if j.val < i.val then w i * w j else 0) := by
      rw [← hsw]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [hL, ← hprefix_sq S]
    congr 2; exact Finset.sum_congr rfl fun i _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  let SL : Finset (Fin n) := Finset.univ.filter fun i => i.val < k.val
  let SR : Finset (Fin n) := Finset.univ.filter fun i => k.val < i.val
  have hsumL : ∑ i ∈ SL, huberPenalty (w i) (R i - L i) =
      L k - (L k) ^ 2 - (1 / 2 : ℝ) * ∑ i ∈ SL, (w i) ^ 2 := by
    have hterm : ∀ i ∈ SL, huberPenalty (w i) (R i - L i) =
        w i - (3 / 2 : ℝ) * (w i) ^ 2 - 2 * w i * (∑ j ∈ SL, if j.val < i.val then w j else 0) := by
      intro i hi
      have hik : i.val < k.val := (Finset.mem_filter.mp hi).2
      have hge : w i ≤ R i - L i := by linarith [hLR_sum i, hk_lt_half i hik]
      have hnn : 0 ≤ R i - L i := le_trans (hw_nn i) hge
      have hnot : ¬|R i - L i| ≤ w i ∨ |R i - L i| = w i := by
        rw [abs_of_nonneg hnn]
        rcases eq_or_lt_of_le hge with h | h
        · exact Or.inr h.symm
        · exact Or.inl (not_le.mpr h)
      have hLi : L i = ∑ j ∈ SL, if j.val < i.val then w j else 0 := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
        have : ¬j.val < k.val := by simpa [SL] using hj
        simp [show ¬j.val < i.val by omega]
      dsimp [huberPenalty]
      rcases hnot with hgt | heq
      · rw [ite_eq_right hgt, abs_of_nonneg hnn, show R i - L i = 1 - w i - 2 * L i by linarith [hLR_sum i], hLi]
        ring
      · rw [ite_eq_left heq.le]
        rw [abs_of_nonneg hnn] at heq
        have h1 : w i = 1 - w i - 2 * L i := by linarith [hLR_sum i, heq]
        have h2 : L i = 1 / 2 - w i := by linarith
        rw [heq, ← hLi, h2]; ring
    have hSL_sum : ∑ i ∈ SL, w i = L k := Finset.sum_filter _ _
    have hsq := hprefix_sq SL
    rw [hSL_sum] at hsq
    rw [Finset.sum_congr rfl hterm]
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, mul_assoc, ← Finset.mul_sum, hSL_sum]
    linarith
  have hsumR : ∑ i ∈ SR, huberPenalty (w i) (R i - L i) =
      R k - (R k) ^ 2 - (1 / 2 : ℝ) * ∑ i ∈ SR, (w i) ^ 2 := by
    have hk_gt_half : ∀ i : Fin n, k.val < i.val → R i + w i ≤ 1 / 2 := fun i hi => by
      have hLk_le : L k + w k ≤ L i := by
        have hpt : ∀ j : Fin n,
            (if j.val < k.val then w j else 0) + (if j = k then w j else 0) ≤
            (if j.val < i.val then w j else 0) := fun j => by
          by_cases h1 : j.val < k.val
          · have hne : j ≠ k := fun heq => by rw [heq] at h1; omega
            simp [h1, hne, show j.val < i.val by omega]
          · by_cases h2 : j = k
            · subst h2; simp [hi]
            · simp [h1, h2]; split_ifs; exact hw_nn j; exact le_rfl
        calc L k + w k = (∑ j : Fin n, if j.val < k.val then w j else 0) +
                (∑ j : Fin n, if j = k then w j else 0) := by simp [L]
          _ = ∑ j : Fin n, ((if j.val < k.val then w j else 0) +
                (if j = k then w j else 0)) := (Finset.sum_add_distrib).symm
          _ ≤ L i := Finset.sum_le_sum fun j _ => hpt j
      linarith [hLR_sum i, hk_ge]
    have hterm : ∀ i ∈ SR, huberPenalty (w i) (R i - L i) =
        w i - (3 / 2 : ℝ) * (w i) ^ 2 - 2 * w i * (∑ j ∈ SR, if i.val < j.val then w j else 0) := by
      intro i hi
      have hki : k.val < i.val := (Finset.mem_filter.mp hi).2
      have hge : w i ≤ L i - R i := by linarith [hLR_sum i, hk_gt_half i hki]
      have hnp : R i - L i ≤ 0 := by linarith [hw_nn i]
      have hnot : ¬|R i - L i| ≤ w i ∨ |R i - L i| = w i := by
        rw [abs_of_nonpos hnp]
        rcases eq_or_lt_of_le hge with h | h
        · exact Or.inr (by linarith)
        · exact Or.inl (not_le.mpr (by linarith))
      have hRi : R i = ∑ j ∈ SR, if i.val < j.val then w j else 0 := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
        have : ¬k.val < j.val := by simpa [SR] using hj
        simp [show ¬i.val < j.val by omega]
      dsimp [huberPenalty]
      rcases hnot with hgt | heq
      · rw [ite_eq_right hgt, abs_of_nonpos hnp, show -(R i - L i) = 1 - w i - 2 * R i by linarith [hLR_sum i], hRi]
        ring
      · rw [ite_eq_left heq.le]
        rw [abs_of_nonpos hnp] at heq
        have h1 : w i = 1 - w i - 2 * R i := by linarith [hLR_sum i, heq]
        have h2 : (R i - L i) ^ 2 = (w i) ^ 2 := by nlinarith
        have h3 : R i = 1 / 2 - w i := by linarith
        rw [h2, ← hRi, h3]; ring
    have hSR_sum : ∑ i ∈ SR, w i = R k := Finset.sum_filter _ _
    have hsq := hsuffix_sq SR
    rw [hSR_sum] at hsq
    rw [Finset.sum_congr rfl hterm]
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, mul_assoc, ← Finset.mul_sum, hSR_sum]
    linarith
  have hk_term : huberPenalty (w k) (R k - L k) = (R k - L k) ^ 2 / 2 := by
    have habs : |R k - L k| ≤ w k := abs_le.mpr ⟨by linarith [hLR_sum k, hk_ge],
      by linarith [hLR_sum k, hL_le]⟩
    simp [huberPenalty, habs]
  have hpart_all : ∀ (g : Fin n → ℝ),
      ∑ i : Fin n, g i = (∑ i ∈ SL, g i) + g k + (∑ i ∈ SR, g i) := fun g => by
    have hd1 : Disjoint SL SR := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hnot : k ∉ SL ∪ SR := fun hm => by
      rcases Finset.mem_union.mp hm with h | h <;> (have := (Finset.mem_filter.mp h).2; omega)
    have hun : insert k (SL ∪ SR) = Finset.univ := by
      ext i; simp only [Finset.mem_insert, Finset.mem_union, SL, SR, Finset.mem_filter,
        Finset.mem_univ, true_and, iff_true]
      rcases lt_trichotomy i.val k.val with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inr h)
    calc ∑ i : Fin n, g i = ∑ i ∈ insert k (SL ∪ SR), g i := by rw [hun]
      _ = g k + ∑ i ∈ SL ∪ SR, g i := Finset.sum_insert hnot
      _ = g k + ((∑ i ∈ SL, g i) + (∑ i ∈ SR, g i)) := by rw [Finset.sum_union hd1]
      _ = (∑ i ∈ SL, g i) + g k + (∑ i ∈ SR, g i) := by ring
  have hH_total : ∑ i : Fin n, huberPenalty (w i) (R i - L i) =
      (1 / 2 : ℝ) * (1 - ∑ i : Fin n, (w i) ^ 2) := by
    rw [hpart_all (fun i => huberPenalty (w i) (R i - L i)), hsumL, hk_term, hsumR]
    have hsq_all := hpart_all (fun i => (w i) ^ 2)
    have hLR := hLR_sum k
    nlinarith [hsq_all, hLR]
  unfold huberTiltFunctional
  change 2 * (∑ u : Fin n, ∑ v : Fin n, w u * X u v * w v) +
    (1 / 2 : ℝ) * (∑ u : Fin n, (w u) ^ 2) -
    ∑ v : Fin n, huberPenalty (w v) (∑ u : Fin n, (X v u - X u v) * w u) = 1 / 2
  simp_rw [hS_eq]
  rw [hH_total]
  linarith [hquad]

/-- **Theorem 2(3) (`Ext #2` §2) — Fractional Cyclic Balancing Lift Equivalence:**
    For fractional DTMs across all finite tournaments, the Eulerian circulation bound
    `4 * ∑ x ≤ n(n - 1)` is EXACTLY equivalent to the unbalanced semidegree bound
    `4 * ∑ min(d_x^+, d_x^-) ≤ n(n - 1)`. -/
theorem fractional_dtm_eulerian_iff_unbalanced :
    (∀ (n : ℕ) (T : OrientedDigraph n) (x : Fin n → Fin n → ℝ),
      IsTournament T → IsFractionalDTM T x → IsCirculation x →
      4 * ∑ u : Fin n, ∑ v : Fin n, x u v ≤ (n : ℝ) * ((n : ℝ) - 1)) ↔
    (∀ (n : ℕ) (T : OrientedDigraph n) (x : Fin n → Fin n → ℝ),
      IsTournament T → IsFractionalDTM T x →
      4 * ∑ i : Fin n, min (∑ j : Fin n, x i j) (∑ j : Fin n, x j i) ≤
        (n : ℝ) * ((n : ℝ) - 1)) := by
  constructor
  · intro hEul n T x hT hDTM
    by_cases hn0 : n = 0
    · subst hn0; simp
    let dout : Fin n → ℝ := fun i => ∑ j : Fin n, x i j
    let din : Fin n → ℝ := fun i => ∑ j : Fin n, x j i
    let posU : Fin n → ℝ := fun i => max (dout i - din i) 0
    let negU : Fin n → ℝ := fun i => max (din i - dout i) 0
    let P : ℝ := ∑ i : Fin n, posU i
    have hP_eq_neg : P = ∑ i : Fin n, negU i := by
      have hsum0 : ∑ i : Fin n, (dout i - din i) = 0 := by
        rw [Finset.sum_sub_distrib]
        have : ∑ i : Fin n, dout i = ∑ i : Fin n, din i := Finset.sum_comm
        linarith
      have hpt : ∀ i : Fin n, posU i - negU i = dout i - din i := fun i => by
        dsimp [posU, negU]
        rcases le_total (din i) (dout i) with h | h
        · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
        · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      have : ∑ i : Fin n, posU i - ∑ i : Fin n, negU i = 0 := by
        rw [← Finset.sum_sub_distrib]; simp_rw [hpt]; exact hsum0
      linarith
    have hP_nn : 0 ≤ P := Finset.sum_nonneg fun i _ => le_max_right _ _
    let M : ℕ := Nat.ceil P + 1
    have hM_ge1 : 1 ≤ M := by dsimp [M]; omega
    have hP_lt_M : P ≤ (M : ℝ) := by
      have h1 : P ≤ (Nat.ceil P : ℝ) := Nat.le_ceil P
      have h2 : (M : ℝ) = (Nat.ceil P : ℝ) + 1 := by dsimp [M]; push_cast; rfl
      linarith
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_ge1
    let f : Fin n → Fin n → ℝ := fun i j => if P = 0 then 0 else posU i * negU j / P
    have hf_nn : ∀ i j, 0 ≤ f i j := fun i j => by
      dsimp [f]; split_ifs
      · exact le_rfl
      · exact div_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _)) hP_nn
    have hf_le_M : ∀ i j, f i j ≤ (M : ℝ) := fun i j => by
      dsimp [f]; split_ifs with h0
      · exact hM_pos.le
      · have hp : 0 < P := lt_of_le_of_ne hP_nn (Ne.symm h0)
        have h1 : posU i ≤ P := by
          dsimp only [P]
          exact Finset.single_le_sum (fun k _ => le_max_right (dout k - din k) 0) (Finset.mem_univ i)
        have h2 : negU j ≤ P := by
          rw [hP_eq_neg]
          exact Finset.single_le_sum (fun k _ => le_max_right (din k - dout k) 0) (Finset.mem_univ j)
        have : posU i * negU j / P ≤ P := by
          rw [div_le_iff₀ hp]; nlinarith [le_max_right (dout i - din i) 0, le_max_right (din j - dout j) 0]
        linarith
    have hf_row : ∀ i : Fin n, ∑ j : Fin n, f i j = posU i := fun i => by
      dsimp [f]; split_ifs with h0
      · have : posU i = 0 := by
          have hall := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => le_max_right (dout k - din k) 0).mp h0
          exact hall i (Finset.mem_univ i)
        simp [this]
      · simp_rw [← Finset.sum_div, ← Finset.mul_sum, ← hP_eq_neg]
        field_simp [h0]
    have hf_col : ∀ j : Fin n, ∑ i : Fin n, f i j = negU j := fun j => by
      dsimp [f]; split_ifs with h0
      · have : negU j = 0 := by
          rw [h0] at hP_eq_neg
          have hall := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => le_max_right (din k - dout k) 0).mp hP_eq_neg.symm
          exact hall j (Finset.mem_univ j)
        simp [this]
      · simp_rw [← Finset.sum_div, ← Finset.sum_mul]
        change P * negU j / P = negU j
        field_simp [h0]
    -- Lift to `h = 4 * M + 1` layers.
    let h : ℕ := 4 * M + 1
    have hh_pos : 0 < h := by omega
    let shift : Fin h → Fin h → ℕ := fun a b => (b.val + h - a.val) % h
    have hshift_self : ∀ a : Fin h, shift a a = 0 := fun a => by
      dsimp [shift]; rw [show a.val + h - a.val = h by omega, Nat.mod_self]
    have hshift_eq_zero : ∀ a b : Fin h, shift a b = 0 ↔ a = b := fun a b => by
      have ha := a.isLt; have hb := b.isLt; dsimp [shift]
      constructor
      · intro h0
        by_cases hle : a.val ≤ b.val
        · rw [show b.val + h - a.val = (b.val - a.val) + h by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)] at h0; exact Fin.ext (by omega)
        · rw [Nat.mod_eq_of_lt (by omega)] at h0; omega
      · rintro rfl; rw [show a.val + h - a.val = h by omega, Nat.mod_self]
    have hshift_symm : ∀ a b : Fin h, a ≠ b → shift a b + shift b a = h := fun a b hne => by
      have ha := a.isLt; have hb := b.isLt; have hne' := Fin.val_ne_of_ne hne
      dsimp [shift]
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · rw [show b.val + h - a.val = (b.val - a.val) + h by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : b.val - a.val < h),
          Nat.mod_eq_of_lt (by omega : a.val + h - b.val < h)]; omega
      · rw [Nat.mod_eq_of_lt (by omega : b.val + h - a.val < h),
          show a.val + h - b.val = (a.val - b.val) + h by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : a.val - b.val < h)]; omega
    have hshift_add : ∀ a b c : Fin h, shift a c = (shift a b + shift b c) % h := fun a b c => by
      have ha := a.isLt; have hb := b.isLt; have hc := c.isLt; dsimp [shift]
      rw [Nat.mod_add_mod, Nat.add_mod_mod]
      have h1 : (b.val + h - a.val) + (c.val + h - b.val) = (c.val + h - a.val) + h := by omega
      rw [h1, Nat.add_mod_right]
    let eV : Fin (h * n) ≃ Fin h × Fin n := finProdFinEquiv.symm
    let That : OrientedDigraph (h * n) :=
      { adj := fun p q =>
          let s := shift (eV p).1 (eV q).1
          if s = 0 then T.adj (eV p).2 (eV q).2
          else decide (1 ≤ s ∧ s ≤ 2 * M)
        irrefl := fun p => by simp [hshift_self, T.irrefl]
        antisymm := fun p q hpq => by
          by_cases hs0 : shift (eV p).1 (eV q).1 = 0
          · have heq := (hshift_eq_zero _ _).mp hs0
            have hr0 : shift (eV q).1 (eV p).1 = 0 := by rw [heq, hshift_self]
            simp only [hs0, ↓reduceIte] at hpq
            simp only [hr0, ↓reduceIte]; exact T.antisymm _ _ hpq
          · have hne : (eV p).1 ≠ (eV q).1 := fun heq => hs0 ((hshift_eq_zero _ _).mpr heq)
            simp only [hs0, ↓reduceIte, decide_eq_true_eq] at hpq
            have hsum := hshift_symm _ _ hne
            have hr0 : shift (eV q).1 (eV p).1 ≠ 0 := by omega
            have hrn : ¬(1 ≤ shift (eV q).1 (eV p).1 ∧ shift (eV q).1 (eV p).1 ≤ 2 * M) := by omega
            simp [hr0, hrn] }
    have hThat : IsTournament That := fun p q hne => by
      by_cases hs0 : shift (eV p).1 (eV q).1 = 0
      · have heq := (hshift_eq_zero _ _).mp hs0
        have hr0 : shift (eV q).1 (eV p).1 = 0 := by rw [heq, hshift_self]
        have hne2 : (eV p).2 ≠ (eV q).2 := fun h2 => hne (eV.injective (Prod.ext heq h2))
        rcases hT _ _ hne2 with h1 | h2
        · left; change (if shift (eV p).1 (eV q).1 = 0 then _ else _) = true; simp [hs0, h1]
        · right; change (if shift (eV q).1 (eV p).1 = 0 then _ else _) = true; simp [hr0, h2]
      · have hne1 : (eV p).1 ≠ (eV q).1 := fun heq => hs0 ((hshift_eq_zero _ _).mpr heq)
        have hsum := hshift_symm _ _ hne1
        have hr0 : shift (eV q).1 (eV p).1 ≠ 0 := fun hr => by
          have := (hshift_eq_zero _ _).mp hr; exact hne1 this.symm
        by_cases hle : shift (eV p).1 (eV q).1 ≤ 2 * M
        · left; change (if shift (eV p).1 (eV q).1 = 0 then _ else _) = true
          simp [hs0, show 1 ≤ shift (eV p).1 (eV q).1 by omega, hle]
        · right; change (if shift (eV q).1 (eV p).1 = 0 then _ else _) = true
          simp [hr0, show 1 ≤ shift (eV q).1 (eV p).1 by omega, show shift (eV q).1 (eV p).1 ≤ 2 * M by omega]
    let xhat : Fin (h * n) → Fin (h * n) → ℝ := fun p q =>
      let s := shift (eV p).1 (eV q).1
      if s = 0 then x (eV p).2 (eV q).2
      else if 1 ≤ s ∧ s ≤ M then 1 - f (eV p).2 (eV q).2 / (M : ℝ)
      else 0
    have hxhat_DTM : IsFractionalDTM That xhat := by
      refine ⟨fun p q => ?_, fun p q hf => ?_, fun p q r hpq hqr hrp => ?_⟩
      · dsimp [xhat]; split_ifs
        · exact hDTM.1 _ _
        · have h1 := div_nonneg (hf_nn (eV p).2 (eV q).2) hM_pos.le
          have h2 := (div_le_one hM_pos).mpr (hf_le_M (eV p).2 (eV q).2)
          constructor <;> linarith
        · norm_num
      · change (if shift (eV p).1 (eV q).1 = 0 then _ else _) = false at hf
        dsimp [xhat]
        by_cases hs0 : shift (eV p).1 (eV q).1 = 0
        · simp only [hs0, ↓reduceIte] at hf ⊢; exact hDTM.2.1 _ _ hf
        · simp only [hs0, ↓reduceIte, decide_eq_false_iff_not] at hf
          simp only [hs0, ↓reduceIte]
          have : ¬(1 ≤ shift (eV p).1 (eV q).1 ∧ shift (eV p).1 (eV q).1 ≤ M) := fun ⟨a, b⟩ =>
            hf ⟨a, by omega⟩
          simp [this]
      · set s1 := shift (eV p).1 (eV q).1
        set s2 := shift (eV q).1 (eV r).1
        set s3 := shift (eV r).1 (eV p).1
        have hs1_le : s1 ≤ 2 * M := by
          change (if s1 = 0 then _ else _) = true at hpq
          split_ifs at hpq with h0; omega
          exact (of_decide_eq_true hpq).2
        have hs2_le : s2 ≤ 2 * M := by
          change (if s2 = 0 then _ else _) = true at hqr
          split_ifs at hqr with h0; omega
          exact (of_decide_eq_true hqr).2
        have hs3_le : s3 ≤ 2 * M := by
          change (if s3 = 0 then _ else _) = true at hrp
          split_ifs at hrp with h0; omega
          exact (of_decide_eq_true hrp).2
        have hsum_mod : (s1 + s2 + s3) % h = 0 := by
          have h1 := hshift_add (eV p).1 (eV q).1 (eV r).1
          have h2 := hshift_add (eV p).1 (eV r).1 (eV p).1
          rw [hshift_self] at h2
          rw [h1, Nat.mod_add_mod] at h2; exact h2.symm
        by_cases hall0 : s1 = 0 ∧ s2 = 0 ∧ s3 = 0
        · rcases hall0 with ⟨h1, h2, h3⟩
          change (if s1 = 0 then _ else _) = true at hpq
          change (if s2 = 0 then _ else _) = true at hqr
          change (if s3 = 0 then _ else _) = true at hrp
          simp only [h1, ↓reduceIte] at hpq
          simp only [h2, ↓reduceIte] at hqr
          simp only [h3, ↓reduceIte] at hrp
          dsimp [xhat]
          simp only [s1, s2, s3] at h1 h2 h3
          simp only [h1, h2, h3, ↓reduceIte]
          exact hDTM.2.2 _ _ _ hpq hqr hrp
        · have hsum_eq : s1 + s2 + s3 = h := by
            have hpos : 0 < s1 + s2 + s3 := by omega
            have hlt2 : s1 + s2 + s3 < 2 * h := by omega
            have hdvd : h ∣ (s1 + s2 + s3) := Nat.dvd_of_mod_eq_zero hsum_mod
            rcases hdvd with ⟨c, hc⟩
            have hc1 : c = 1 := by nlinarith
            rw [hc, hc1, mul_one]
          have hbd1 : ∀ (a b : Fin (h * n)), 1 ≤ shift (eV a).1 (eV b).1 →
              shift (eV a).1 (eV b).1 ≤ M → xhat a b ≤ 1 := fun a b h1 h2 => by
            dsimp [xhat]; simp only [show shift (eV a).1 (eV b).1 ≠ 0 by omega, ↓reduceIte, h1, h2, and_self]
            have := div_nonneg (hf_nn (eV a).2 (eV b).2) hM_pos.le; linarith
          have hbd0 : ∀ (a b : Fin (h * n)), M < shift (eV a).1 (eV b).1 → xhat a b = 0 :=
            fun a b hgt => by
              dsimp [xhat]; simp [show shift (eV a).1 (eV b).1 ≠ 0 by omega,
                show ¬(1 ≤ shift (eV a).1 (eV b).1 ∧ shift (eV a).1 (eV b).1 ≤ M) by omega]
          have hxle1 : ∀ a b, xhat a b ≤ 1 := fun a b => by
            dsimp [xhat]; split_ifs
            · exact (hDTM.1 _ _).2
            · have := div_nonneg (hf_nn (eV a).2 (eV b).2) hM_pos.le; linarith
            · norm_num
          by_cases h1 : s1 ≤ M
          · by_cases h2 : s2 ≤ M
            · omega
            · rw [hbd0 q r (by omega)]
              by_cases h3 : s3 ≤ M
              · omega
              · rw [hbd0 r p (by omega)]; linarith [hxle1 p q]
          · rw [hbd0 p q (by omega)]
            by_cases h2 : s2 ≤ M
            · by_cases h3 : s3 ≤ M
              · omega
              · rw [hbd0 r p (by omega)]; linarith [hxle1 q r]
            · rw [hbd0 q r (by omega)]; linarith [hxle1 r p]
    have hcard_shift : ∀ a : Fin h,
        ∑ b : Fin h, (if 1 ≤ shift a b ∧ shift a b ≤ M then (1 : ℝ) else 0) = (M : ℝ) := fun a => by
      let φ : Fin h ≃ Fin h :=
        { toFun := fun b => ⟨shift a b, Nat.mod_lt _ hh_pos⟩
          invFun := fun s => ⟨(a.val + s.val) % h, Nat.mod_lt _ hh_pos⟩
          left_inv := fun b => Fin.ext (by
            have ha := a.isLt; have hb := b.isLt; dsimp [shift]
            by_cases hle : a.val ≤ b.val
            · rw [show b.val + h - a.val = (b.val - a.val) + h by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega : b.val - a.val < h),
                show a.val + (b.val - a.val) = b.val by omega, Nat.mod_eq_of_lt hb]
            · rw [Nat.mod_eq_of_lt (by omega : b.val + h - a.val < h),
                show a.val + (b.val + h - a.val) = b.val + h by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hb])
          right_inv := fun s => Fin.ext (by
            have ha := a.isLt; have hs := s.isLt; dsimp [shift]
            by_cases hlt : a.val + s.val < h
            · rw [Nat.mod_eq_of_lt hlt, show a.val + s.val + h - a.val = s.val + h by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hs]
            · rw [show a.val + s.val = (a.val + s.val - h) + h by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega : a.val + s.val - h < h),
                show a.val + s.val - h + h - a.val = s.val by omega, Nat.mod_eq_of_lt hs]) }
      calc ∑ b : Fin h, (if 1 ≤ shift a b ∧ shift a b ≤ M then (1 : ℝ) else 0)
          = ∑ s : Fin h, (if 1 ≤ s.val ∧ s.val ≤ M then (1 : ℝ) else 0) :=
              Equiv.sum_comp φ (fun s : Fin h => if 1 ≤ s.val ∧ s.val ≤ M then (1 : ℝ) else 0)
        _ = (Finset.Icc 1 M).card := by
              rw [Fin.sum_univ_eq_sum_range (fun s => if 1 ≤ s ∧ s ≤ M then (1 : ℝ) else 0),
                ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
              congr 2; ext s; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
        _ = (M : ℝ) := by simp [Nat.card_Icc]
    have hcard_shift_in : ∀ b : Fin h,
        ∑ a : Fin h, (if 1 ≤ shift a b ∧ shift a b ≤ M then (1 : ℝ) else 0) = (M : ℝ) := fun b => by
      let φ : Fin h ≃ Fin h :=
        { toFun := fun a => ⟨shift a b, Nat.mod_lt _ hh_pos⟩
          invFun := fun s => ⟨(b.val + h - s.val) % h, Nat.mod_lt _ hh_pos⟩
          left_inv := fun a => Fin.ext (by
            have ha := a.isLt; have hb := b.isLt; dsimp [shift]
            by_cases hle : a.val ≤ b.val
            · rw [show b.val + h - a.val = (b.val - a.val) + h by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega : b.val - a.val < h),
                show b.val + h - (b.val - a.val) = a.val + h by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt ha]
            · rw [Nat.mod_eq_of_lt (by omega : b.val + h - a.val < h),
                show b.val + h - (b.val + h - a.val) = a.val by omega, Nat.mod_eq_of_lt ha])
          right_inv := fun s => Fin.ext (by
            have hb := b.isLt; have hs := s.isLt; dsimp [shift]
            by_cases hle : s.val ≤ b.val
            · rw [show b.val + h - s.val = (b.val - s.val) + h by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega : b.val - s.val < h),
                show b.val + h - (b.val - s.val) = s.val + h by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hs]
            · rw [Nat.mod_eq_of_lt (by omega : b.val + h - s.val < h),
                show b.val + h - (b.val + h - s.val) = s.val by omega, Nat.mod_eq_of_lt hs]) }
      calc ∑ a : Fin h, (if 1 ≤ shift a b ∧ shift a b ≤ M then (1 : ℝ) else 0)
          = ∑ s : Fin h, (if 1 ≤ s.val ∧ s.val ≤ M then (1 : ℝ) else 0) :=
              Equiv.sum_comp φ (fun s : Fin h => if 1 ≤ s.val ∧ s.val ≤ M then (1 : ℝ) else 0)
        _ = (Finset.Icc 1 M).card := by
              rw [Fin.sum_univ_eq_sum_range (fun s => if 1 ≤ s ∧ s ≤ M then (1 : ℝ) else 0),
                ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
              congr 2; ext s; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
        _ = (M : ℝ) := by simp [Nat.card_Icc]
    have hxhat_out : ∀ p : Fin (h * n),
        ∑ q : Fin (h * n), xhat p q = (M : ℝ) * (n : ℝ) + min (dout (eV p).2) (din (eV p).2) := by
      intro p; set a := (eV p).1; set i := (eV p).2
      calc ∑ q : Fin (h * n), xhat p q
          = ∑ r : Fin h × Fin n,
              (if shift a r.1 = 0 then x i r.2
               else if 1 ≤ shift a r.1 ∧ shift a r.1 ≤ M then 1 - f i r.2 / (M : ℝ) else 0) :=
              Equiv.sum_comp eV (fun r : Fin h × Fin n =>
                if shift a r.1 = 0 then x i r.2
                else if 1 ≤ shift a r.1 ∧ shift a r.1 ≤ M then 1 - f i r.2 / (M : ℝ) else 0)
        _ = ∑ b : Fin h, ∑ j : Fin n,
              (if shift a b = 0 then x i j
               else if 1 ≤ shift a b ∧ shift a b ≤ M then 1 - f i j / (M : ℝ) else 0) :=
              Fintype.sum_prod_type _
        _ = ∑ b : Fin h, ((if b = a then dout i else 0) +
              (if 1 ≤ shift a b ∧ shift a b ≤ M then (1 : ℝ) else 0) * ((n : ℝ) - posU i / (M : ℝ))) :=
              Finset.sum_congr rfl fun b _ => by
                by_cases h0 : shift a b = 0
                · have hba : b = a := ((hshift_eq_zero a b).mp h0).symm
                  simp [hba, hshift_self, dout]
                · have hba : b ≠ a := fun heq => h0 ((hshift_eq_zero a b).mpr heq.symm)
                  by_cases hm : 1 ≤ shift a b ∧ shift a b ≤ M
                  · simp only [h0, hba, hm, and_self, ↓reduceIte, zero_add, one_mul]
                    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
                      mul_one, ← Finset.sum_div, hf_row i]
                  · simp [h0, hba, hm]
        _ = dout i + (M : ℝ) * ((n : ℝ) - posU i / (M : ℝ)) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul, hcard_shift a]; simp
        _ = (M : ℝ) * (n : ℝ) + min (dout i) (din i) := by
              have hmin : dout i - posU i = min (dout i) (din i) := by
                dsimp [posU]; rcases le_total (din i) (dout i) with h1 | h1
                · rw [max_eq_left (by linarith), min_eq_right h1]; ring
                · rw [max_eq_right (by linarith), min_eq_left h1]; ring
              field_simp [hM_pos.ne']; linarith [hmin]
    have hxhat_in : ∀ q : Fin (h * n),
        ∑ p : Fin (h * n), xhat p q = (M : ℝ) * (n : ℝ) + min (dout (eV q).2) (din (eV q).2) := by
      intro q; set b := (eV q).1; set j := (eV q).2
      calc ∑ p : Fin (h * n), xhat p q
          = ∑ r : Fin h × Fin n,
              (if shift r.1 b = 0 then x r.2 j
               else if 1 ≤ shift r.1 b ∧ shift r.1 b ≤ M then 1 - f r.2 j / (M : ℝ) else 0) :=
              Equiv.sum_comp eV (fun r : Fin h × Fin n =>
                if shift r.1 b = 0 then x r.2 j
                else if 1 ≤ shift r.1 b ∧ shift r.1 b ≤ M then 1 - f r.2 j / (M : ℝ) else 0)
        _ = ∑ a : Fin h, ∑ i : Fin n,
              (if shift a b = 0 then x i j
               else if 1 ≤ shift a b ∧ shift a b ≤ M then 1 - f i j / (M : ℝ) else 0) :=
              Fintype.sum_prod_type _
        _ = ∑ a : Fin h, ((if a = b then din j else 0) +
              (if 1 ≤ shift a b ∧ shift a b ≤ M then (1 : ℝ) else 0) * ((n : ℝ) - negU j / (M : ℝ))) :=
              Finset.sum_congr rfl fun a _ => by
                by_cases h0 : shift a b = 0
                · have hab : a = b := (hshift_eq_zero a b).mp h0
                  simp [hab, hshift_self, din]
                · have hab : a ≠ b := fun heq => h0 ((hshift_eq_zero a b).mpr heq)
                  by_cases hm : 1 ≤ shift a b ∧ shift a b ≤ M
                  · simp only [h0, hab, hm, and_self, ↓reduceIte, zero_add, one_mul]
                    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
                      mul_one, ← Finset.sum_div, hf_col j]
                  · simp [h0, hab, hm]
        _ = din j + (M : ℝ) * ((n : ℝ) - negU j / (M : ℝ)) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul, hcard_shift_in b]; simp
        _ = (M : ℝ) * (n : ℝ) + min (dout j) (din j) := by
              have hmin : din j - negU j = min (dout j) (din j) := by
                dsimp [negU]; rcases le_total (din j) (dout j) with h1 | h1
                · rw [max_eq_right (by linarith), min_eq_right h1]; ring
                · rw [max_eq_left (by linarith), min_eq_left h1]; ring
              field_simp [hM_pos.ne']; linarith [hmin]
    have hxhat_circ : IsCirculation xhat := fun v => by rw [hxhat_in v, hxhat_out v]
    have hbd := hEul (h * n) That xhat hThat hxhat_DTM hxhat_circ
    have hsum_hat : ∑ p : Fin (h * n), ∑ q : Fin (h * n), xhat p q =
        (h : ℝ) * ((M : ℝ) * (n : ℝ) ^ 2 + ∑ i : Fin n, min (dout i) (din i)) := by
      calc ∑ p : Fin (h * n), ∑ q : Fin (h * n), xhat p q
          = ∑ p : Fin (h * n), ((M : ℝ) * (n : ℝ) + min (dout (eV p).2) (din (eV p).2)) :=
              Finset.sum_congr rfl fun p _ => hxhat_out p
        _ = ∑ r : Fin h × Fin n, ((M : ℝ) * (n : ℝ) + min (dout r.2) (din r.2)) :=
              Equiv.sum_comp eV (fun r : Fin h × Fin n => (M : ℝ) * (n : ℝ) + min (dout r.2) (din r.2))
        _ = ∑ _a : Fin h, ∑ i : Fin n, ((M : ℝ) * (n : ℝ) + min (dout i) (din i)) :=
              Fintype.sum_prod_type _
        _ = (h : ℝ) * ((M : ℝ) * (n : ℝ) ^ 2 + ∑ i : Fin n, min (dout i) (din i)) := by
              simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
              ring
    rw [hsum_hat] at hbd
    have hhR : (h : ℝ) = 4 * (M : ℝ) + 1 := by dsimp [h]; push_cast; rfl
    have hh_posR : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh_pos
    have hfac : (h : ℝ) * (4 * (∑ i : Fin n, min (dout i) (din i)) - (n : ℝ) * ((n : ℝ) - 1)) ≤ 0 := by
      push_cast at hbd
      have hsub : (h : ℝ) * (4 * (∑ i : Fin n, min (dout i) (din i)) - (n : ℝ) * ((n : ℝ) - 1)) =
          4 * ((h : ℝ) * ((M : ℝ) * (n : ℝ) ^ 2 + ∑ i : Fin n, min (dout i) (din i))) -
          (h : ℝ) * (n : ℝ) * ((h : ℝ) * (n : ℝ) - 1) := by
        rw [hhR]; ring
      linarith [hsub, hbd]
    have := nonpos_of_mul_nonpos_right hfac hh_posR
    linarith
  · intro hUnb n T x hT hDTM hcirc
    have h := hUnb n T x hT hDTM
    have hmin : ∑ i : Fin n, min (∑ j : Fin n, x i j) (∑ j : Fin n, x j i) =
        ∑ i : Fin n, ∑ j : Fin n, x i j :=
      Finset.sum_congr rfl fun i _ => by rw [hcirc i, min_self]
    rwa [hmin] at h

/-- **Theorem 6(1) (`Ext #2` Eq. 6.1) — Sharp Discrete Circulation-Span Inequality:**
    For every fractional circulation `x` on `Fin n` (`0 ≤ x ≤ 1`, zero diagonal),
    every vertex ordering `π : Equiv.Perm (Fin n)`, and every `1 ≤ s < n`,
    `∑ x ≤ n * (s - 1) / 2 + (n / s) * ∑_{π(v) < π(u)} x u v`. -/
theorem discrete_circulation_span_ineq {n : ℕ} (x : Fin n → Fin n → ℝ)
    (hx_bd : ∀ u v : Fin n, 0 ≤ x u v ∧ x u v ≤ 1)
    (hx_diag : ∀ u : Fin n, x u u = 0)
    (hcirc : IsCirculation x)
    (π : Equiv.Perm (Fin n)) {s : ℕ} (hs1 : 1 ≤ s) (hsn : s < n) :
    ∑ u : Fin n, ∑ v : Fin n, x u v ≤
      (n : ℝ) * ((s : ℝ) - 1) / 2 +
      ((n : ℝ) / (s : ℝ)) * ∑ u : Fin n, ∑ v : Fin n, if (π v).val < (π u).val then x u v else 0 := by
  -- Reduce to standard order `π = Equiv.refl _` via relabeling `y i j = x (π.symm i) (π.symm j)`.
  suffices hstd : ∀ (y : Fin n → Fin n → ℝ),
      (∀ u v, 0 ≤ y u v ∧ y u v ≤ 1) → (∀ u, y u u = 0) → IsCirculation y →
      ∑ u : Fin n, ∑ v : Fin n, y u v ≤
        (n : ℝ) * ((s : ℝ) - 1) / 2 +
        ((n : ℝ) / (s : ℝ)) * ∑ u : Fin n, ∑ v : Fin n, if v.val < u.val then y u v else 0 by
    let y : Fin n → Fin n → ℝ := fun i j => x (π.symm i) (π.symm j)
    have h := hstd y (fun u v => hx_bd _ _) (fun u => hx_diag _) (fun v => by
      have h1 : ∑ u : Fin n, y u v = ∑ u : Fin n, x u (π.symm v) :=
        Equiv.sum_comp π.symm (fun u => x u (π.symm v))
      have h2 : ∑ w : Fin n, y v w = ∑ w : Fin n, x (π.symm v) w :=
        Equiv.sum_comp π.symm (fun w => x (π.symm v) w)
      rw [h1, h2, hcirc])
    have htot : ∑ i : Fin n, ∑ j : Fin n, y i j = ∑ u : Fin n, ∑ v : Fin n, x u v := by
      calc ∑ i, ∑ j, x (π.symm i) (π.symm j)
          = ∑ i, ∑ v, x (π.symm i) v :=
              Finset.sum_congr rfl fun i _ => Equiv.sum_comp π.symm (fun v => x (π.symm i) v)
        _ = ∑ u, ∑ v, x u v := Equiv.sum_comp π.symm (fun u => ∑ v, x u v)
    have hback : ∑ i : Fin n, ∑ j : Fin n, (if j.val < i.val then y i j else 0) =
        ∑ u : Fin n, ∑ v : Fin n, (if (π v).val < (π u).val then x u v else 0) := by
      calc ∑ i, ∑ j, (if j.val < i.val then x (π.symm i) (π.symm j) else 0)
          = ∑ u, ∑ j, (if j.val < (π u).val then x u (π.symm j) else 0) := by
              rw [← Equiv.sum_comp π (fun i => ∑ j, if j.val < i.val then x (π.symm i) (π.symm j) else 0)]
              exact Finset.sum_congr rfl fun u _ => by simp
        _ = ∑ u, ∑ v, (if (π v).val < (π u).val then x u v else 0) :=
              Finset.sum_congr rfl fun u _ => by
                rw [← Equiv.sum_comp π (fun j => if j.val < (π u).val then x u (π.symm j) else 0)]
                exact Finset.sum_congr rfl fun v _ => by simp
    rwa [htot, hback] at h
  intro y hy_bd hy_diag hy_circ
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
  -- Signed span sum telescopes to 0 by `IsCirculation`.
  have hspan0 : ∑ u : Fin n, ∑ v : Fin n, y u v * (((v.val : ℝ) - (u.val : ℝ)) / (s : ℝ)) = 0 := by
    have h1 : ∑ u : Fin n, ∑ v : Fin n, y u v * ((v.val : ℝ) - (u.val : ℝ)) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have hA : ∑ u : Fin n, ∑ v : Fin n, y u v * (v.val : ℝ) =
          ∑ v : Fin n, (∑ u : Fin n, y u v) * (v.val : ℝ) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun v _ => (Finset.sum_mul _ _ _).symm
      have hB : ∑ u : Fin n, ∑ v : Fin n, y u v * (u.val : ℝ) =
          ∑ u : Fin n, (∑ v : Fin n, y u v) * (u.val : ℝ) :=
        Finset.sum_congr rfl fun u _ => (Finset.sum_mul _ _ _).symm
      rw [hA, hB, sub_eq_zero]
      exact Finset.sum_congr rfl fun v _ => by rw [hy_circ v]
    simp_rw [mul_div_assoc', ← Finset.sum_div, h1, zero_div]
  have hsplit : ∑ u : Fin n, ∑ v : Fin n, y u v =
      (∑ u : Fin n, ∑ v : Fin n, if u.val < v.val then
        y u v * (1 - ((v.val : ℝ) - (u.val : ℝ)) / (s : ℝ)) else 0) +
      (∑ u : Fin n, ∑ v : Fin n, if v.val < u.val then
        y u v * (1 + ((u.val : ℝ) - (v.val : ℝ)) / (s : ℝ)) else 0) := by
    have hsub : ∑ u : Fin n, ∑ v : Fin n, y u v =
        ∑ u : Fin n, ∑ v : Fin n, y u v * (1 - ((v.val : ℝ) - (u.val : ℝ)) / (s : ℝ)) := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hspan0, sub_zero]
    rw [hsub, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rcases lt_trichotomy u.val v.val with h | h | h
    · simp [h, show ¬v.val < u.val by omega]
    · have heq : u = v := Fin.ext h; subst heq; simp [hy_diag]
    · simp [h, show ¬u.val < v.val by omega]; left; ring
  -- Forward sum bound: `∑_{u < v} y_{uv} (1 - (v-u)/s) ≤ ∑_{k=1}^{s-1} (n-k)(1-k/s) = n(s-1)/2 - (s^2-1)/6`.
  have hfwd_sum : ∑ u : Fin n, ∑ v : Fin n,
        (if u.val < v.val ∧ v.val - u.val < s then (1 - ((v.val - u.val : ℕ) : ℝ) / (s : ℝ)) else 0) =
      (n : ℝ) * ((s : ℝ) - 1) / 2 - ((s : ℝ) ^ 2 - 1) / 6 := by
    have hreidx : ∀ (k : ℕ), 1 ≤ k → k < s →
        ∑ u : Fin n, ∑ v : Fin n, (if u.val < v.val ∧ v.val - u.val = k then (1 : ℝ) else 0) =
        ((n - k : ℕ) : ℝ) := fun k hk1 hks => by
      have hcard : (Finset.univ.filter fun u : Fin n => u.val + k < n).card = n - k := by
        have heq : (Finset.univ.filter fun u : Fin n => u.val + k < n) =
            (Finset.univ.filter fun u : Fin n => u.val < n - k) := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [heq]
        calc (Finset.univ.filter fun u : Fin n => u.val < n - k).card
            = (Finset.univ : Finset (Fin (n - k))).card :=
                Finset.card_bij (fun u hu => ⟨u.val, (Finset.mem_filter.mp hu).2⟩)
                  (fun _ _ => Finset.mem_univ _)
                  (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                  (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
          _ = n - k := Finset.card_fin _
      calc ∑ u : Fin n, ∑ v : Fin n, (if u.val < v.val ∧ v.val - u.val = k then (1 : ℝ) else 0)
          = ∑ u : Fin n, (if u.val + k < n then (1 : ℝ) else 0) :=
              Finset.sum_congr rfl fun u _ => by
                by_cases huk : u.val + k < n
                · rw [ite_eq_left huk]
                  have hv0 : ∑ v : Fin n, (if u.val < v.val ∧ v.val - u.val = k then (1 : ℝ) else 0) =
                      ∑ v : Fin n, (if v = ⟨u.val + k, huk⟩ then (1 : ℝ) else 0) :=
                    Finset.sum_congr rfl fun v _ => by
                      have hiff : (u.val < v.val ∧ v.val - u.val = k) ↔ v = ⟨u.val + k, huk⟩ := by
                        constructor
                        · rintro ⟨h1, h2⟩; exact Fin.ext (by dsimp; omega)
                        · rintro rfl; dsimp; omega
                      rw [if_congr hiff rfl rfl]
                  rw [hv0]; simp
                · rw [ite_eq_right huk]
                  exact Finset.sum_eq_zero fun v _ => by
                    have := v.isLt; exact ite_eq_right (by omega)
        _ = ((n - k : ℕ) : ℝ) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
    have hsplit_k : ∑ u : Fin n, ∑ v : Fin n,
          (if u.val < v.val ∧ v.val - u.val < s then (1 - ((v.val - u.val : ℕ) : ℝ) / (s : ℝ)) else 0) =
        ∑ k ∈ Finset.Ico 1 s, ((n : ℝ) - (k : ℝ)) * (1 - (k : ℝ) / (s : ℝ)) := by
      have hpt : ∀ u v : Fin n,
          (if u.val < v.val ∧ v.val - u.val < s then (1 - ((v.val - u.val : ℕ) : ℝ) / (s : ℝ)) else 0) =
          ∑ k ∈ Finset.Ico 1 s,
            (if u.val < v.val ∧ v.val - u.val = k then (1 : ℝ) else 0) * (1 - (k : ℝ) / (s : ℝ)) :=
        fun u v => by
          by_cases h : u.val < v.val ∧ v.val - u.val < s
          · rw [ite_eq_left h, Finset.sum_eq_single (v.val - u.val)]
            · simp [h.1]
            · intro k _ hne; simp [hne.symm]
            · intro hn'; exact absurd (Finset.mem_Ico.mpr ⟨by omega, h.2⟩) hn'
          · rw [ite_eq_right h]; symm
            exact Finset.sum_eq_zero fun k hk => by
              have := Finset.mem_Ico.mp hk
              rw [ite_eq_right (by omega), zero_mul]
      calc ∑ u : Fin n, ∑ v : Fin n, _
          = ∑ u : Fin n, ∑ v : Fin n, ∑ k ∈ Finset.Ico 1 s,
              (if u.val < v.val ∧ v.val - u.val = k then (1 : ℝ) else 0) * (1 - (k : ℝ) / (s : ℝ)) :=
              Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hpt u v
        _ = ∑ k ∈ Finset.Ico 1 s,
              (∑ u : Fin n, ∑ v : Fin n, if u.val < v.val ∧ v.val - u.val = k then (1 : ℝ) else 0) *
              (1 - (k : ℝ) / (s : ℝ)) := by
              refine (Finset.sum_congr rfl fun u _ => Finset.sum_comm).trans ?_
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun k _ => by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun u _ => (Finset.sum_mul _ _ _).symm
        _ = ∑ k ∈ Finset.Ico 1 s, ((n : ℝ) - (k : ℝ)) * (1 - (k : ℝ) / (s : ℝ)) :=
              Finset.sum_congr rfl fun k hk => by
                have hk' := Finset.mem_Ico.mp hk
                rw [hreidx k hk'.1 hk'.2, Nat.cast_sub (by omega : k ≤ n)]
    rw [hsplit_k]
    have hpoly : ∀ m : ℕ, 1 ≤ m →
        ∑ k ∈ Finset.Ico 1 m, ((n : ℝ) - (k : ℝ)) * ((m : ℝ) - (k : ℝ)) =
        (n : ℝ) * (m : ℝ) * ((m : ℝ) - 1) / 2 - (m : ℝ) * ((m : ℝ) ^ 2 - 1) / 6 := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
          cases m with
          | zero => simp
          | succ m' =>
              have hIco : Finset.Ico 1 (m' + 2) = insert (m' + 1) (Finset.Ico 1 (m' + 1)) := by
                ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
              have hnot : m' + 1 ∉ Finset.Ico 1 (m' + 1) := by simp
              have hdiff : ∑ k ∈ Finset.Ico 1 (m' + 1),
                    (((n : ℝ) - (k : ℝ)) * (((m' + 2 : ℕ) : ℝ) - (k : ℝ)) -
                     ((n : ℝ) - (k : ℝ)) * (((m' + 1 : ℕ) : ℝ) - (k : ℝ))) =
                  ∑ k ∈ Finset.Ico 1 (m' + 1), ((n : ℝ) - (k : ℝ)) :=
                Finset.sum_congr rfl fun k _ => by push_cast; ring
              have hlin : ∑ k ∈ Finset.Ico 1 (m' + 1), ((n : ℝ) - (k : ℝ)) =
                  (m' : ℝ) * (n : ℝ) - (m' : ℝ) * ((m' : ℝ) + 1) / 2 := by
                have hsum_k : ∑ k ∈ Finset.Ico 1 (m' + 1), (k : ℝ) =
                    (m' : ℝ) * ((m' : ℝ) + 1) / 2 := by
                  clear hIco hnot hdiff ih hm
                  induction m' with
                  | zero => simp
                  | succ r ihr =>
                      have hI : Finset.Ico 1 (r + 2) = insert (r + 1) (Finset.Ico 1 (r + 1)) := by
                        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
                      rw [hI, Finset.sum_insert (by simp), ihr]; push_cast; ring
                rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, hsum_k]
                have : m' + 1 - 1 = m' := by omega
                rw [this]
              rw [hIco, Finset.sum_insert hnot]
              have hrew : ∑ k ∈ Finset.Ico 1 (m' + 1),
                    ((n : ℝ) - (k : ℝ)) * (((m' + 2 : ℕ) : ℝ) - (k : ℝ)) =
                  (∑ k ∈ Finset.Ico 1 (m' + 1),
                    ((n : ℝ) - (k : ℝ)) * (((m' + 1 : ℕ) : ℝ) - (k : ℝ))) +
                  (∑ k ∈ Finset.Ico 1 (m' + 1), ((n : ℝ) - (k : ℝ))) := by
                rw [← hdiff, ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun k _ => by ring
              rw [hrew, ih (by omega), hlin]; push_cast; ring
    have hdiv := hpoly s hs1
    calc ∑ k ∈ Finset.Ico 1 s, ((n : ℝ) - (k : ℝ)) * (1 - (k : ℝ) / (s : ℝ))
        = (∑ k ∈ Finset.Ico 1 s, ((n : ℝ) - (k : ℝ)) * ((s : ℝ) - (k : ℝ))) / (s : ℝ) := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun k _ => by field_simp [hs_pos.ne']
      _ = (n : ℝ) * ((s : ℝ) - 1) / 2 - ((s : ℝ) ^ 2 - 1) / 6 := by
            rw [hdiv]; field_simp [hs_pos.ne']
  have hfwd_le : ∑ u : Fin n, ∑ v : Fin n,
        (if u.val < v.val then y u v * (1 - ((v.val : ℝ) - (u.val : ℝ)) / (s : ℝ)) else 0) ≤
      (n : ℝ) * ((s : ℝ) - 1) / 2 - ((s : ℝ) ^ 2 - 1) / 6 := by
    rw [← hfwd_sum]
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    by_cases h1 : u.val < v.val
    · rw [ite_eq_left h1]
      by_cases h2 : v.val - u.val < s
      · rw [ite_eq_left ⟨h1, h2⟩]
        have hsub : ((v.val - u.val : ℕ) : ℝ) = (v.val : ℝ) - (u.val : ℝ) := Nat.cast_sub h1.le
        rw [hsub]
        have hpos : 0 ≤ 1 - ((v.val : ℝ) - (u.val : ℝ)) / (s : ℝ) := by
          have : ((v.val : ℝ) - (u.val : ℝ)) / (s : ℝ) ≤ 1 := by
            rw [div_le_one hs_pos, ← hsub]; exact_mod_cast h2.le
          linarith
        nlinarith [(hy_bd u v).2]
      · rw [ite_eq_right (fun ⟨_, h⟩ => h2 h)]
        have hge : s ≤ v.val - u.val := not_lt.mp h2
        have hnp : 1 - ((v.val : ℝ) - (u.val : ℝ)) / (s : ℝ) ≤ 0 := by
          have : 1 ≤ ((v.val : ℝ) - (u.val : ℝ)) / (s : ℝ) := by
            rw [one_le_div hs_pos, ← Nat.cast_sub h1.le]; exact_mod_cast hge
          linarith
        exact mul_nonpos_of_nonneg_of_nonpos (hy_bd u v).1 hnp
    · rw [ite_eq_right h1, ite_eq_right (fun ⟨h, _⟩ => h1 h)]
  -- Backward excess sum: `∑_{v < u, u - v > n - s} ((u - v) - (n - s)) / s = (s^2 - 1) / 6`.
  have hbwd_sum : ∑ u : Fin n, ∑ v : Fin n,
        (if v.val < u.val ∧ n - s < u.val - v.val then
          (((u.val - v.val : ℕ) : ℝ) - ((n - s : ℕ) : ℝ)) / (s : ℝ) else 0) =
      ((s : ℝ) ^ 2 - 1) / 6 := by
    have hreidx : ∀ (q : ℕ), 1 ≤ q → q < s →
        ∑ u : Fin n, ∑ v : Fin n, (if v.val < u.val ∧ u.val - v.val = n - q then (1 : ℝ) else 0) =
        (q : ℝ) := fun q hq1 hqs => by
      have hcard : (Finset.univ.filter fun v : Fin n => v.val < q).card = q := by
        calc (Finset.univ.filter fun v : Fin n => v.val < q).card
            = (Finset.univ : Finset (Fin q)).card :=
                Finset.card_bij (fun v hv => ⟨v.val, (Finset.mem_filter.mp hv).2⟩)
                  (fun _ _ => Finset.mem_univ _)
                  (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                  (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
          _ = q := Finset.card_fin q
      rw [Finset.sum_comm]
      calc ∑ v : Fin n, ∑ u : Fin n, (if v.val < u.val ∧ u.val - v.val = n - q then (1 : ℝ) else 0)
          = ∑ v : Fin n, (if v.val < q then (1 : ℝ) else 0) :=
              Finset.sum_congr rfl fun v _ => by
                by_cases hvq : v.val < q
                · rw [ite_eq_left hvq]
                  have hu0 : ∑ u : Fin n, (if v.val < u.val ∧ u.val - v.val = n - q then (1 : ℝ) else 0) =
                      ∑ u : Fin n, (if u = ⟨v.val + (n - q), by omega⟩ then (1 : ℝ) else 0) :=
                    Finset.sum_congr rfl fun u _ => by
                      have hiff : (v.val < u.val ∧ u.val - v.val = n - q) ↔
                          u = ⟨v.val + (n - q), by omega⟩ := by
                        constructor
                        · rintro ⟨h1, h2⟩; exact Fin.ext (by dsimp; omega)
                        · rintro rfl; dsimp; omega
                      rw [if_congr hiff rfl rfl]
                  rw [hu0]; simp
                · rw [ite_eq_right hvq]
                  exact Finset.sum_eq_zero fun u _ => by
                    have := u.isLt; exact ite_eq_right (by omega)
        _ = (q : ℝ) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
    have hsplit_q : ∑ u : Fin n, ∑ v : Fin n,
          (if v.val < u.val ∧ n - s < u.val - v.val then
            (((u.val - v.val : ℕ) : ℝ) - ((n - s : ℕ) : ℝ)) / (s : ℝ) else 0) =
        (∑ q ∈ Finset.Ico 1 s, (q : ℝ) * ((s : ℝ) - (q : ℝ))) / (s : ℝ) := by
      have hpt : ∀ u v : Fin n,
          (if v.val < u.val ∧ n - s < u.val - v.val then
            (((u.val - v.val : ℕ) : ℝ) - ((n - s : ℕ) : ℝ)) / (s : ℝ) else 0) =
          ∑ q ∈ Finset.Ico 1 s,
            (if v.val < u.val ∧ u.val - v.val = n - q then (1 : ℝ) else 0) *
            (((s : ℝ) - (q : ℝ)) / (s : ℝ)) := fun u v => by
        by_cases h : v.val < u.val ∧ n - s < u.val - v.val
        · have hu := u.isLt; have hv := v.isLt
          let q0 := n - (u.val - v.val)
          rw [ite_eq_left h, Finset.sum_eq_single q0]
          · have heq : u.val - v.val = n - q0 := by dsimp [q0]; omega
            simp only [h.1, heq, and_self, ↓reduceIte, one_mul]
            congr 1
            have h1 : ((n - q0 : ℕ) : ℝ) = (n : ℝ) - (q0 : ℝ) := Nat.cast_sub (by omega)
            have h2 : ((n - s : ℕ) : ℝ) = (n : ℝ) - (s : ℝ) := Nat.cast_sub hsn.le
            linarith
          · intro q _ hne
            have hneq : u.val - v.val ≠ n - q := by dsimp [q0] at hne; omega
            simp [hneq]
          · intro hn'; exact absurd (Finset.mem_Ico.mpr ⟨by dsimp [q0]; omega, by dsimp [q0]; omega⟩) hn'
        · rw [ite_eq_right h]; symm
          exact Finset.sum_eq_zero fun q hq => by
            have := Finset.mem_Ico.mp hq
            rw [ite_eq_right (by omega), zero_mul]
      calc ∑ u : Fin n, ∑ v : Fin n, _
          = ∑ u : Fin n, ∑ v : Fin n, ∑ q ∈ Finset.Ico 1 s,
              (if v.val < u.val ∧ u.val - v.val = n - q then (1 : ℝ) else 0) *
              (((s : ℝ) - (q : ℝ)) / (s : ℝ)) :=
              Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hpt u v
        _ = ∑ q ∈ Finset.Ico 1 s,
              (∑ u : Fin n, ∑ v : Fin n, if v.val < u.val ∧ u.val - v.val = n - q then (1 : ℝ) else 0) *
              (((s : ℝ) - (q : ℝ)) / (s : ℝ)) := by
              refine (Finset.sum_congr rfl fun u _ => Finset.sum_comm).trans ?_
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun q _ => by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun u _ => (Finset.sum_mul _ _ _).symm
        _ = (∑ q ∈ Finset.Ico 1 s, (q : ℝ) * ((s : ℝ) - (q : ℝ))) / (s : ℝ) := by
              rw [Finset.sum_div]
              exact Finset.sum_congr rfl fun q hq => by
                have hq' := Finset.mem_Ico.mp hq
                rw [hreidx q hq'.1 hq'.2]; ring
    rw [hsplit_q]
    have hpoly : ∀ m : ℕ, 1 ≤ m →
        ∑ q ∈ Finset.Ico 1 m, (q : ℝ) * ((m : ℝ) - (q : ℝ)) =
        (m : ℝ) * ((m : ℝ) ^ 2 - 1) / 6 := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
          cases m with
          | zero => simp
          | succ m' =>
              have hIco : Finset.Ico 1 (m' + 2) = insert (m' + 1) (Finset.Ico 1 (m' + 1)) := by
                ext q; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
              have hsum_q : ∑ q ∈ Finset.Ico 1 (m' + 1), (q : ℝ) =
                  (m' : ℝ) * ((m' : ℝ) + 1) / 2 := by
                clear hIco ih hm
                induction m' with
                | zero => simp
                | succ r ihr =>
                    have hI : Finset.Ico 1 (r + 2) = insert (r + 1) (Finset.Ico 1 (r + 1)) := by
                      ext q; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
                    rw [hI, Finset.sum_insert (by simp), ihr]; push_cast; ring
              rw [hIco, Finset.sum_insert (by simp)]
              have hrew : ∑ q ∈ Finset.Ico 1 (m' + 1), (q : ℝ) * (((m' + 2 : ℕ) : ℝ) - (q : ℝ)) =
                  (∑ q ∈ Finset.Ico 1 (m' + 1), (q : ℝ) * (((m' + 1 : ℕ) : ℝ) - (q : ℝ))) +
                  (∑ q ∈ Finset.Ico 1 (m' + 1), (q : ℝ)) := by
                rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun q _ => by push_cast; ring
              rw [hrew, ih (by omega), hsum_q]; push_cast; ring
    rw [hpoly s hs1]; field_simp [hs_pos.ne']
  have hbwd_le : ∑ u : Fin n, ∑ v : Fin n,
        (if v.val < u.val then y u v * (1 + ((u.val : ℝ) - (v.val : ℝ)) / (s : ℝ)) else 0) ≤
      ((n : ℝ) / (s : ℝ)) * (∑ u : Fin n, ∑ v : Fin n, if v.val < u.val then y u v else 0) +
      ((s : ℝ) ^ 2 - 1) / 6 := by
    rw [← hbwd_sum, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases h1 : v.val < u.val
    · rw [ite_eq_left h1, ite_eq_left h1]
      have hdecomp : 1 + ((u.val : ℝ) - (v.val : ℝ)) / (s : ℝ) =
          (n : ℝ) / (s : ℝ) + (((u.val - v.val : ℕ) : ℝ) - ((n - s : ℕ) : ℝ)) / (s : ℝ) := by
        rw [Nat.cast_sub h1.le, Nat.cast_sub hsn.le]; field_simp [hs_pos.ne']; ring
      rw [hdecomp, mul_add]
      have hrem : y u v * ((((u.val - v.val : ℕ) : ℝ) - ((n - s : ℕ) : ℝ)) / (s : ℝ)) ≤
          if v.val < u.val ∧ n - s < u.val - v.val then
            (((u.val - v.val : ℕ) : ℝ) - ((n - s : ℕ) : ℝ)) / (s : ℝ) else 0 := by
        by_cases h2 : n - s < u.val - v.val
        · rw [ite_eq_left ⟨h1, h2⟩]
          have hpos : 0 ≤ (((u.val - v.val : ℕ) : ℝ) - ((n - s : ℕ) : ℝ)) / (s : ℝ) :=
            div_nonneg (sub_nonneg.mpr (by exact_mod_cast h2.le)) hs_pos.le
          nlinarith [(hy_bd u v).2]
        · rw [ite_eq_right (fun ⟨_, h⟩ => h2 h)]
          have hnp : (((u.val - v.val : ℕ) : ℝ) - ((n - s : ℕ) : ℝ)) / (s : ℝ) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg
              (sub_nonpos.mpr (by exact_mod_cast not_lt.mp h2)) hs_pos.le
          exact mul_nonpos_of_nonneg_of_nonpos (hy_bd u v).1 hnp
      linarith
    · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right (fun ⟨h, _⟩ => h1 h), mul_zero, add_zero]
  linarith [hsplit, hfwd_le, hbwd_le]

end DATG.Capstone
